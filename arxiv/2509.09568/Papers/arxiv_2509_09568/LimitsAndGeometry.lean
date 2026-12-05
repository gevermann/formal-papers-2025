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
public import Papers.arxiv_2509_09568.CanonicalAnsatz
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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Flat Snyder Limit, Beltrami Momentum Hyperboloid, and Variational Dynamics

This module formalizes the flat limit (`α → 0`, Snyder model) of Section 3 of `arXiv:2509.09568v1`
together with the shared first-order Poincaré-Cartan variational bridge under standard Lean axioms:
1. **Ambient 4D/5D splitting and momentum hyperboloid (`α → 0`)**: curved 5D momentum hyperboloid
   `ξ̄_A ξ̄^A = 1 / β^2` bridged to `TauCeti.Hyperboloid.deSitterSpace`, and two-sheeted
   fifth-coordinate characterization `β ξ̄_4 = ± √(1 - β^2 ξ̄^2)`.
2. **Beltrami coordinates and repaired reduced Snyder action**: ambient constrained Snyder action,
   Beltrami coordinate and inverse projections coinciding with the `v`-dependent realization at
   `α = 0`, and the repaired reduced Snyder phase-space Lagrangian and kinetic reduction identity.
3. **Poincaré-Cartan variational bridge and Snyder free-fall dynamics**: public first-order
   `poincareCartanLagrangian` and Euler-Lagrange characterization
   `isActionStationary_poincareCartan_iff` via `TauCeti.isActionStationary_iff_eulerLagrange`,
   the Snyder Poisson algebra of Beltrami coordinates, equivalence of reduced Snyder action
   stationarity with Snyder Hamiltonian equations, and straight-line free-fall trajectories.

## Main declarations

- `Papers.arxiv_2509_09568.slice4Ambient5`, `Papers.arxiv_2509_09568.embedAmbient5`,
  `Papers.arxiv_2509_09568.mem_deSitterHyperboloid5_inv_iff_mem_deSitterSpace`,
  `Papers.arxiv_2509_09568.mem_deSitterHyperboloid5_inv_iff_fifth_coord`: 4D/5D ambient
  splitting, bridge to `TauCeti.Hyperboloid.deSitterSpace`, and fifth-coordinate sheet equation.
- `Papers.arxiv_2509_09568.snyderAmbientLagrangian`, `Papers.arxiv_2509_09568.snyderBeltramiP`,
  `Papers.arxiv_2509_09568.snyderBeltramiX`, `Papers.arxiv_2509_09568.snyderBeltramiInvXi`,
  `Papers.arxiv_2509_09568.snyderBeltramiInvYCon`,
  `Papers.arxiv_2509_09568.snyderReconstructAmbientXi`: ambient Snyder action, Beltrami
  projections, two-sided inverses, and 5D hyperboloid reconstruction.
- `Papers.arxiv_2509_09568.snyderReducedLagrangian`,
  `Papers.arxiv_2509_09568.snyder_kinetic_change_of_variables`,
  `Papers.arxiv_2509_09568.snyderAmbientLagrangian_eq_snyderReducedLagrangian`: repaired
  reduced Snyder Lagrangian and kinetic reduction identity.
- `Papers.arxiv_2509_09568.poincareCartanLagrangian`,
  `Papers.arxiv_2509_09568.isActionStationary_poincareCartan_iff`: first-order phase-space
  Poincaré-Cartan Lagrangian and Euler-Lagrange stationarity equivalence.
- `Papers.arxiv_2509_09568.isSnyderBrackets_snyderBeltrami`,
  `Papers.arxiv_2509_09568.snyderPhaseBracket`,
  `Papers.arxiv_2509_09568.isActionStationary_snyderReducedLagrangian_iff`,
  `Papers.arxiv_2509_09568.freeParticleHam`, `Papers.arxiv_2509_09568.snyderStraightLine`,
  `Papers.arxiv_2509_09568.snyder_freeFall_solution_iff`,
  `Papers.arxiv_2509_09568.isActionStationary_snyderStraightLine`: Snyder Poisson brackets,
  variational stationarity equivalence, and straight-line free-fall dynamics.

## Source correspondence

- Section 3, Eqs.– (lines 950–956):
  `mem_deSitterHyperboloid5_inv_iff_mem_deSitterSpace`,
  `mem_deSitterHyperboloid5_inv_iff_fifth_coord`.
- Section 3, Eqs.,, and line 971 (lines 958–972):
  `snyderAmbientLagrangian`, `snyderAmbientAction`, `snyderBeltramiP`, `snyderBeltramiX`,
  `snyderBeltramiP_eq_vDepP_zero`, `snyderBeltramiX_eq_vDepX`, `snyderBeltrami_leftInv_xi`,
  `snyderBeltrami_leftInv_yCon`, `snyderBeltrami_rightInv_p`, `snyderBeltrami_rightInv_xCon`,
  `snyderReconstructAmbientXi_mem_deSitterHyperboloid5`.
- Section 3, Eq. and lines 977–981 (lines 974–981): `snyderReducedLagrangian`,
  `snyder_kinetic_change_of_variables`, `snyderAmbientLagrangian_eq_snyderReducedLagrangian`,
  `poincareCartanLagrangian`, `isActionStationary_poincareCartan_iff`,
  `isSnyderBrackets_snyderBeltrami`, `isActionStationary_snyderReducedLagrangian_iff`,
  `freeParticleHam`, `snyderPhaseBracket_coordY_freeParticleHam`,
  `snyderPhaseBracket_coordXi_freeParticleHam`,
  `IsSnyderBrackets.canonicalBracket_xCon_freeParticleHam`,
  `IsSnyderBrackets.canonicalBracket_p_freeParticleHam`, `snyderStraightLine`,
  `snyder_freeFall_solution_iff`, `isActionStationary_snyderStraightLine`.

## Formalization Notes

- In Section 3, Eq. (`\label{aSn1}`, line 975), the printed reduced Snyder Lagrangian
  `p_μ ẋ^μ + (p · x) p_μ ṗ^μ / (1 + β^2 p^2) - H` omits the factor `β^2` in the numerator of
  the second kinetic term (at `β = 0`, `ȳ^μ = x^μ` and `ξ̄_μ = p_μ`, so `ξ̄_μ ẏ^μ = p_μ ẋ^μ`).
  Substituting `ξ̄_μ = p_μ / √(1 + β^2 p^2)` and `ȳ^μ = x^μ √(1 + β^2 p^2)` yields the exact
  identity `∑_μ ξ̄_μ ẏ^μ = p_μ ẋ^μ + β^2 (p · x) p_μ ṗ^μ / (1 + β^2 p^2)`, formalized in
  `snyderReducedLagrangian` and `snyder_kinetic_change_of_variables` (and contrasted with a
  concrete 4D counterexample in `Papers.arxiv_2509_09568.Errata`). By contrast, Section 3,
  Eq. (`\label{Haction}`, line 997) retains the analogous `α^2` factor and holds verbatim.
-/

public section

namespace Papers.arxiv_2509_09568

open scoped BigOperators ContDiff InnerProductSpace Interval

/-! ### 1. Ambient 4D/5D Splitting and Hyperboloid Sheet Characterizations -/

/-- Projection onto the first four coordinates `μ.castSucc` (`μ : Fin 4`) of `Fin 5 → ℝ`. -/
def slice4Ambient5 (v : Fin 5 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun μ : Fin 4 ↦ v μ.castSucc

theorem slice4Ambient5_def (v : Fin 5 → ℝ) :
    slice4Ambient5 v = WithLp.toLp 2 fun μ : Fin 4 ↦ v μ.castSucc := by rw [slice4Ambient5]

@[simp, grind =] theorem slice4Ambient5_apply (v : Fin 5 → ℝ) (μ : Fin 4) :
    slice4Ambient5 v μ = v μ.castSucc := by rw [slice4Ambient5_def]

/-- Embedding of `v4 : EuclideanSpace ℝ (Fin 4)` and `vLast : ℝ` into ambient `Fin 5 → ℝ`. -/
def embedAmbient5 (v4 : EuclideanSpace ℝ (Fin 4)) (vLast : ℝ) : Fin 5 → ℝ :=
  Fin.snoc (fun μ : Fin 4 ↦ v4 μ) vLast

theorem embedAmbient5_def (v4 : EuclideanSpace ℝ (Fin 4)) (vLast : ℝ) :
    embedAmbient5 v4 vLast = Fin.snoc (fun μ : Fin 4 ↦ v4 μ) vLast := by rw [embedAmbient5]

@[simp, grind =] theorem embedAmbient5_castSucc (v4 : EuclideanSpace ℝ (Fin 4)) (vLast : ℝ)
    (μ : Fin 4) : embedAmbient5 v4 vLast μ.castSucc = v4 μ := by
  rw [embedAmbient5_def, Fin.snoc_castSucc]

@[simp, grind =] theorem embedAmbient5_four (v4 : EuclideanSpace ℝ (Fin 4)) (vLast : ℝ) :
    embedAmbient5 v4 vLast 4 = vLast := by
  rw [embedAmbient5_def]; exact Fin.snoc_last (α := fun _ ↦ ℝ) vLast (fun μ : Fin 4 ↦ v4 μ)

@[simp] theorem slice4Ambient5_embedAmbient5 (v4 : EuclideanSpace ℝ (Fin 4)) (vLast : ℝ) :
    slice4Ambient5 (embedAmbient5 v4 vLast) = v4 := by ext μ; simp

/-- Decomposition of the 5D Minkowski bilinear pairing into the 4D pairing plus `v 4 * w 4`. -/
theorem sum_minkowskiMetric5_eq_slice4 (v w : Fin 5 → ℝ) :
    (∑ A : Fin 5, ∑ B : Fin 5, minkowskiMetric5 A B * v A * w B) =
      minkowskiInner minkowskiMetric4 (slice4Ambient5 v) (slice4Ambient5 w) + v 4 * w 4 := by
  rw [minkowskiInner_def]
  simp only [Fin.sum_univ_five, Fin.sum_univ_four, minkowskiMetric5_apply,
    minkowskiMetric4_apply, slice4Ambient5_apply]; norm_num

/-- Characterization of `deSitterHyperboloid5 R` via the 4D Minkowski norm and `v 4`. -/
theorem mem_deSitterHyperboloid5_iff_slice4 (R : ℝ) (v : Fin 5 → ℝ) :
    v ∈ deSitterHyperboloid5 R ↔
      minkowskiNormSq minkowskiMetric4 (slice4Ambient5 v) + (v 4) ^ 2 = R ^ 2 := by
  rw [deSitterHyperboloid5_def, Set.mem_ofPred_eq, sum_minkowskiMetric5_eq_slice4,
    minkowskiNormSq_def]; constructor <;> intro h <;> linarith

/-- Equivalence between `deSitterHyperboloid5 (1 / κ)` and `TauCeti.Hyperboloid.deSitterSpace`
via `splitAmbient5 (κ • v)` when `κ ≠ 0`. -/
theorem mem_deSitterHyperboloid5_inv_iff_mem_deSitterSpace {κ : ℝ} (hκ : κ ≠ 0) (v : Fin 5 → ℝ) :
    v ∈ deSitterHyperboloid5 (1 / κ) ↔
      splitAmbient5 (κ • v) ∈ TauCeti.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin 4)) := by
  rw [smul_mem_deSitterHyperboloid5_iff_mem_deSitterSpace (one_div_ne_zero hκ), one_div, inv_inv]

/-- Equivalence between `ξ̄_A ξ̄^A = 1 / β^2` and `β ξ̄_4 = ± √(1 - β^2 ξ̄^2)` when `β ≠ 0`. -/
theorem mem_deSitterHyperboloid5_inv_iff_fifth_coord {β : ℝ} (hβ : β ≠ 0) (ξAmb : Fin 5 → ℝ) :
    ξAmb ∈ deSitterHyperboloid5 (1 / β) ↔
      0 ≤ 1 - β ^ 2 * minkowskiNormSq minkowskiMetric4 (slice4Ambient5 ξAmb) ∧
        (β * ξAmb 4 =
            Real.sqrt (1 - β ^ 2 * minkowskiNormSq minkowskiMetric4 (slice4Ambient5 ξAmb)) ∨
          β * ξAmb 4 =
            -Real.sqrt (1 - β ^ 2 * minkowskiNormSq minkowskiMetric4 (slice4Ambient5 ξAmb))) := by
  rw [mem_deSitterHyperboloid5_iff_slice4]
  set q := minkowskiNormSq minkowskiMetric4 (slice4Ambient5 ξAmb)
  have hb : β ^ 2 * (1 / β) ^ 2 = 1 := by field_simp
  constructor
  · intro h
    have hsq : (β * ξAmb 4) ^ 2 = 1 - β ^ 2 * q := by linarith [congr_arg (fun t ↦ β ^ 2 * t) h]
    refine ⟨by linarith [sq_nonneg (β * ξAmb 4)], ?_⟩
    have habs : |β * ξAmb 4| = Real.sqrt (1 - β ^ 2 * q) := by rw [← hsq, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (β * ξAmb 4) with hge | hlt
    · left; rwa [abs_of_nonneg hge] at habs
    · right; rw [abs_of_neg hlt] at habs; linarith
  · rintro ⟨hnonneg, hpm⟩
    have hsq : (β * ξAmb 4) ^ 2 = 1 - β ^ 2 * q := by
      rcases hpm with h | h <;> rw [h] <;> simp [Real.sq_sqrt hnonneg]
    exact mul_left_cancel₀ (sq_pos_of_ne_zero hβ).ne' (by linarith)

/-! ### 2. Flat Limit `α → 0`: Ambient Snyder Action and Beltrami Coordinates -/

/-- Ambient 5D phase-space Lagrangian `ξ̄_A ẏ^A - H(ȳ, ξ̄) + λ (ξ̄_A ξ̄^A - β⁻²)`. -/
noncomputable def snyderAmbientLagrangian (β : ℝ) (H : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (yAmb ydAmb ξAmb : Fin 5 → ℝ) (lam : ℝ) : ℝ :=
  (∑ A : Fin 5, ξAmb A * ydAmb A) - H yAmb ξAmb +
    lam * ((∑ A, ∑ B, minkowskiMetric5 A B * ξAmb A * ξAmb B) - β⁻¹ ^ 2)

theorem snyderAmbientLagrangian_def (β : ℝ) (H : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (yAmb ydAmb ξAmb : Fin 5 → ℝ) (lam : ℝ) :
    snyderAmbientLagrangian β H yAmb ydAmb ξAmb lam =
      (∑ A : Fin 5, ξAmb A * ydAmb A) - H yAmb ξAmb +
        lam * ((∑ A, ∑ B, minkowskiMetric5 A B * ξAmb A * ξAmb B) - β⁻¹ ^ 2) := by
  rw [snyderAmbientLagrangian]

/-- On `deSitterHyperboloid5 (1 / β)`, the constraint term in `snyderAmbientLagrangian` vanishes. -/
theorem snyderAmbientLagrangian_of_mem_deSitterHyperboloid5 {β : ℝ}
    (H : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (yAmb ydAmb : Fin 5 → ℝ) {ξAmb : Fin 5 → ℝ}
    (hξ : ξAmb ∈ deSitterHyperboloid5 (1 / β)) (lam : ℝ) :
    snyderAmbientLagrangian β H yAmb ydAmb ξAmb lam =
      (∑ A : Fin 5, ξAmb A * ydAmb A) - H yAmb ξAmb := by
  rw [deSitterHyperboloid5_def, Set.mem_ofPred_eq, one_div] at hξ
  rw [snyderAmbientLagrangian_def, hξ, sub_self, mul_zero, add_zero]

/-- Integrated ambient 5D Snyder action functional on `[a, b]`. -/
noncomputable def snyderAmbientAction (β : ℝ) (H : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (yAmb ξAmb : ℝ → Fin 5 → ℝ) (lam : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ τ in a..b, snyderAmbientLagrangian β H (yAmb τ) (deriv yAmb τ) (ξAmb τ) (lam τ)

theorem snyderAmbientAction_def (β : ℝ) (H : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (yAmb ξAmb : ℝ → Fin 5 → ℝ) (lam : ℝ → ℝ) (a b : ℝ) :
    snyderAmbientAction β H yAmb ξAmb lam a b =
      ∫ τ in a..b, snyderAmbientLagrangian β H (yAmb τ) (deriv yAmb τ) (ξAmb τ) (lam τ) := by
  rw [snyderAmbientAction]

section SnyderBeltrami

variable {ι : Type*} [Fintype ι]

/-- Beltrami covariant physical momentum `p_μ = ξ̄_μ / √(1 - β^2 ξ̄^2)`. -/
noncomputable def snyderBeltramiP (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)

theorem snyderBeltramiP_def (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    snyderBeltramiP η β μ = fun w ↦ coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) :=
  funext fun w ↦ by rw [snyderBeltramiP]

@[simp, grind =] theorem snyderBeltramiP_apply (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι)
    (w : PhaseSpace ι) : snyderBeltramiP η β μ w =
      coordXi μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by rw [snyderBeltramiP_def]

/-- Beltrami contravariant physical momentum `p^μ = ξ̄^μ / √(1 - β^2 ξ̄^2)`. -/
noncomputable def snyderBeltramiPCon (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordXiCon η μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)

theorem snyderBeltramiPCon_def (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    snyderBeltramiPCon η β μ =
      fun w ↦ coordXiCon η μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) :=
  funext fun w ↦ by rw [snyderBeltramiPCon]

@[simp, grind =] theorem snyderBeltramiPCon_apply (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι)
    (w : PhaseSpace ι) : snyderBeltramiPCon η β μ w =
      coordXiCon η μ w / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by
  rw [snyderBeltramiPCon_def]

/-- Beltrami covariant physical position `x_μ = ȳ_μ √(1 - β^2 ξ̄^2)`. -/
noncomputable def snyderBeltramiX (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)

theorem snyderBeltramiX_def (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    snyderBeltramiX η β μ =
      fun w ↦ coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) :=
  funext fun w ↦ by rw [snyderBeltramiX]

@[simp, grind =] theorem snyderBeltramiX_apply (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι)
    (w : PhaseSpace ι) : snyderBeltramiX η β μ w =
      coordYCov η μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by rw [snyderBeltramiX_def]

/-- Beltrami contravariant physical position `x^μ = ȳ^μ √(1 - β^2 ξ̄^2)`. -/
noncomputable def snyderBeltramiXCon (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (w : PhaseSpace ι) : ℝ :=
  coordY μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)

theorem snyderBeltramiXCon_def (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    snyderBeltramiXCon η β μ = fun w ↦ coordY μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) :=
  funext fun w ↦ by rw [snyderBeltramiXCon]

@[simp, grind =] theorem snyderBeltramiXCon_apply (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι)
    (w : PhaseSpace ι) : snyderBeltramiXCon η β μ w =
      coordY μ w * Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by rw [snyderBeltramiXCon_def]

/-- Coincidence of `snyderBeltramiP` with `vDepP` at `α = 0`. -/
theorem snyderBeltramiP_eq_vDepP_zero (η : Matrix ι ι ℝ) (β : ℝ) :
    snyderBeltramiP η β = vDepP η 0 β := by ext μ w; simp

/-- Coincidence of `snyderBeltramiPCon` with `vDepPCon` at `α = 0`. -/
theorem snyderBeltramiPCon_eq_vDepPCon_zero (η : Matrix ι ι ℝ) (β : ℝ) :
    snyderBeltramiPCon η β = vDepPCon η 0 β := by ext μ w; simp

/-- Coincidence of `snyderBeltramiX` with `vDepX`. -/
theorem snyderBeltramiX_eq_vDepX (η : Matrix ι ι ℝ) (β : ℝ) :
    snyderBeltramiX η β = vDepX η β := by ext μ w; simp

/-- Coincidence of `snyderBeltramiXCon` with `vDepXCon`. -/
theorem snyderBeltramiXCon_eq_vDepXCon (η : Matrix ι ι ℝ) (β : ℝ) :
    snyderBeltramiXCon η β = vDepXCon η β := by ext μ w; simp

private theorem upper_sheet_fifth_eq {β : ℝ} (hβ : β ≠ 0) {ξAmb : Fin 5 → ℝ}
    (hξ : ξAmb ∈ deSitterHyperboloid5 (1 / β)) (hpos : 0 ≤ β * ξAmb 4) :
    β * ξAmb 4 =
      Real.sqrt (1 - β ^ 2 * minkowskiNormSq minkowskiMetric4 (slice4Ambient5 ξAmb)) := by
  rcases (mem_deSitterHyperboloid5_inv_iff_fifth_coord hβ ξAmb).mp hξ with ⟨_, h1 | h2⟩
  · exact h1
  · have h0 : Real.sqrt (1 - β ^ 2 * minkowskiNormSq minkowskiMetric4 (slice4Ambient5 ξAmb)) = 0 :=
      le_antisymm (by linarith) (Real.sqrt_nonneg _)
    rw [h0] at h2 ⊢; linarith

/-- On the upper sheet `0 ≤ β * ξAmb 4`, `snyderBeltramiP` equals `ξ̄_μ / (β ξ̄_4)`. -/
theorem snyderBeltramiP_eq_fifth_div {β : ℝ} (hβ : β ≠ 0) (yAmb : Fin 5 → ℝ) {ξAmb : Fin 5 → ℝ}
    (hξ : ξAmb ∈ deSitterHyperboloid5 (1 / β)) (hpos : 0 ≤ β * ξAmb 4) (μ : Fin 4) :
    snyderBeltramiP minkowskiMetric4 β μ (slice4Ambient5 yAmb, slice4Ambient5 ξAmb) =
      ξAmb μ.castSucc / (β * ξAmb 4) := by
  rw [snyderBeltramiP_apply, coordXi_apply, slice4Ambient5_apply, upper_sheet_fifth_eq hβ hξ hpos]

/-- On the upper sheet `0 ≤ β * ξAmb 4`, `snyderBeltramiX` equals `ȳ_μ (β ξ̄_4)`. -/
theorem snyderBeltramiX_eq_fifth_mul {β : ℝ} (hβ : β ≠ 0) (yAmb : Fin 5 → ℝ) {ξAmb : Fin 5 → ℝ}
    (hξ : ξAmb ∈ deSitterHyperboloid5 (1 / β)) (hpos : 0 ≤ β * ξAmb 4) (μ : Fin 4) :
    snyderBeltramiX minkowskiMetric4 β μ (slice4Ambient5 yAmb, slice4Ambient5 ξAmb) =
      lowerVec minkowskiMetric4 (slice4Ambient5 yAmb) μ * (β * ξAmb 4) := by
  rw [snyderBeltramiX_apply, coordYCov_apply, upper_sheet_fifth_eq hβ hξ hpos]

/-- Inverse Beltrami covariant momentum map `ξ̄_μ = p_μ / √(1 + β^2 p^2)`. -/
noncomputable def snyderBeltramiInvXi (η : Matrix ι ι ℝ) (β : ℝ)
    (pCov : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ pCov μ / Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov)

theorem snyderBeltramiInvXi_def (η : Matrix ι ι ℝ) (β : ℝ) (pCov : EuclideanSpace ℝ ι) :
    snyderBeltramiInvXi η β pCov =
      WithLp.toLp 2 fun μ ↦ pCov μ / Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov) := by
  rw [snyderBeltramiInvXi]

@[simp, grind =] theorem snyderBeltramiInvXi_apply (η : Matrix ι ι ℝ) (β : ℝ)
    (pCov : EuclideanSpace ℝ ι) (μ : ι) : snyderBeltramiInvXi η β pCov μ =
      pCov μ / Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov) := by rw [snyderBeltramiInvXi_def]

/-- Reconstructed fifth ambient momentum component `ξ̄_4 = 1 / (β √(1 + β^2 p^2))`. -/
noncomputable def snyderBeltramiInvXiLast (η : Matrix ι ι ℝ) (β : ℝ)
    (pCov : EuclideanSpace ℝ ι) : ℝ :=
  1 / (β * Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov))

theorem snyderBeltramiInvXiLast_def (η : Matrix ι ι ℝ) (β : ℝ) (pCov : EuclideanSpace ℝ ι) :
    snyderBeltramiInvXiLast η β pCov =
      1 / (β * Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov)) := by rw [snyderBeltramiInvXiLast]

/-- Relation `β ξ̄_4 = 1 / √(1 + β^2 p^2)` for `snyderBeltramiInvXiLast`. -/
theorem mul_snyderBeltramiInvXiLast (η : Matrix ι ι ℝ) {β : ℝ} (hβ : β ≠ 0)
    (pCov : EuclideanSpace ℝ ι) :
    β * snyderBeltramiInvXiLast η β pCov = 1 / Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov) := by
  rw [snyderBeltramiInvXiLast_def]; field_simp

/-- Inverse Beltrami contravariant position map `ȳ^μ = x^μ √(1 + β^2 p^2)`. -/
noncomputable def snyderBeltramiInvYCon (η : Matrix ι ι ℝ) (β : ℝ)
    (xCon pCov : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ xCon μ * Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov)

theorem snyderBeltramiInvYCon_def (η : Matrix ι ι ℝ) (β : ℝ) (xCon pCov : EuclideanSpace ℝ ι) :
    snyderBeltramiInvYCon η β xCon pCov =
      WithLp.toLp 2 fun μ ↦ xCon μ * Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov) := by
  rw [snyderBeltramiInvYCon]

@[simp, grind =] theorem snyderBeltramiInvYCon_apply (η : Matrix ι ι ℝ) (β : ℝ)
    (xCon pCov : EuclideanSpace ℝ ι) (μ : ι) : snyderBeltramiInvYCon η β xCon pCov μ =
      xCon μ * Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov) := by rw [snyderBeltramiInvYCon_def]

/-- Inverse Beltrami covariant position map `ȳ_μ = x_μ √(1 + β^2 p^2)`. -/
noncomputable def snyderBeltramiInvYCov (η : Matrix ι ι ℝ) (β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ xCov μ * Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov)

theorem snyderBeltramiInvYCov_def (η : Matrix ι ι ℝ) (β : ℝ) (xCov pCov : EuclideanSpace ℝ ι) :
    snyderBeltramiInvYCov η β xCov pCov =
      WithLp.toLp 2 fun μ ↦ xCov μ * Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov) := by
  rw [snyderBeltramiInvYCov]

@[simp, grind =] theorem snyderBeltramiInvYCov_apply (η : Matrix ι ι ℝ) (β : ℝ)
    (xCov pCov : EuclideanSpace ℝ ι) (μ : ι) : snyderBeltramiInvYCov η β xCov pCov μ =
      xCov μ * Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov) := by rw [snyderBeltramiInvYCov_def]

private theorem minkowskiNormSq_smul_vec (η : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    minkowskiNormSq η (c • v) = c ^ 2 * minkowskiNormSq η v := by
  simp only [minkowskiNormSq_def, minkowskiInner_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Coincidence of `snyderBeltramiInvYCon` with `vDepInvYCon` at `α = 0`. -/
theorem snyderBeltramiInvYCon_eq_vDepInvYCon_zero (η : Matrix ι ι ℝ) (β : ℝ)
    (xCon pCov : EuclideanSpace ℝ ι) :
    snyderBeltramiInvYCon η β xCon pCov = vDepInvYCon η 0 β xCon pCov := by
  ext μ; simp [minkowskiNormSq_smul_vec]

/-- Coincidence of `snyderBeltramiInvXi` with `vDepInvXi` at `α = 0` when `β ≠ 0`. -/
theorem snyderBeltramiInvXi_eq_vDepInvXi_zero (η : Matrix ι ι ℝ) {β : ℝ} (hβ : β ≠ 0)
    (xCov pCov : EuclideanSpace ℝ ι) :
    snyderBeltramiInvXi η β pCov = vDepInvXi η 0 β xCov pCov := by
  ext μ; simp only [snyderBeltramiInvXi_apply, vDepInvXi_apply, zero_mul, add_zero, zero_smul,
    minkowskiNormSq_smul_vec]; field_simp

private theorem sqrt_one_add_beltramiP (η : Matrix ι ι ℝ) (β : ℝ) {w : PhaseSpace ι}
    (hw : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    Real.sqrt (1 + β ^ 2 * minkowskiNormSq η (WithLp.toLp 2 fun μ ↦ snyderBeltramiP η β μ w)) =
      1 / Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) := by
  set s := Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2)
  have hs : 0 < s := Real.sqrt_pos.mpr hw
  have hs2 : s ^ 2 = 1 - β ^ 2 * minkowskiNormSq η w.2 := Real.sq_sqrt hw.le
  have hp_eq : (WithLp.toLp 2 fun μ ↦ snyderBeltramiP η β μ w) = s⁻¹ • w.2 := by
    ext μ; simp [s, coordXi_apply, div_eq_inv_mul]
  have h1p : 1 + β ^ 2 * minkowskiNormSq η (WithLp.toLp 2 fun μ ↦ snyderBeltramiP η β μ w) =
      1 / s ^ 2 := by rw [hp_eq, minkowskiNormSq_smul_vec]; field_simp; linarith
  rw [h1p, one_div, Real.sqrt_inv, Real.sqrt_sq hs.le, one_div]

/-- Left-inverse recovery of `ξ̄` from Beltrami momenta on `0 < 1 - β^2 ξ̄^2`. -/
theorem snyderBeltrami_leftInv_xi (η : Matrix ι ι ℝ) (β : ℝ) {w : PhaseSpace ι}
    (hw : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    snyderBeltramiInvXi η β (WithLp.toLp 2 fun μ ↦ snyderBeltramiP η β μ w) = w.2 := by
  have hs : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  ext μ; rw [snyderBeltramiInvXi_apply, sqrt_one_add_beltramiP η β hw]
  simp only [snyderBeltramiP_apply, coordXi_apply]; change (w.2 μ / _) / (1 / _) = w.2 μ; field_simp

/-- Left-inverse recovery of `ȳ^μ` from Beltrami coordinates on `0 < 1 - β^2 ξ̄^2`. -/
theorem snyderBeltrami_leftInv_yCon (η : Matrix ι ι ℝ) (β : ℝ) {w : PhaseSpace ι}
    (hw : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    snyderBeltramiInvYCon η β (WithLp.toLp 2 fun μ ↦ snyderBeltramiXCon η β μ w)
      (WithLp.toLp 2 fun μ ↦ snyderBeltramiP η β μ w) = w.1 := by
  have hs : Real.sqrt (1 - β ^ 2 * minkowskiNormSq η w.2) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  ext μ; rw [snyderBeltramiInvYCon_apply, sqrt_one_add_beltramiP η β hw]
  simp only [snyderBeltramiXCon_apply, coordY_apply]; change (w.1 μ * _) * (1 / _) = w.1 μ
  field_simp

private theorem one_sub_beltramiInvXi (η : Matrix ι ι ℝ) (β : ℝ) {pCov : EuclideanSpace ℝ ι}
    (hp : 0 < 1 + β ^ 2 * minkowskiNormSq η pCov) :
    1 - β ^ 2 * minkowskiNormSq η (snyderBeltramiInvXi η β pCov) =
      1 / Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov) ^ 2 := by
  set S := Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov)
  have hS : 0 < S := Real.sqrt_pos.mpr hp
  have hS2 : S ^ 2 = 1 + β ^ 2 * minkowskiNormSq η pCov := Real.sq_sqrt hp.le
  have hxi_eq : snyderBeltramiInvXi η β pCov = S⁻¹ • pCov := by ext μ; simp [S, div_eq_inv_mul]
  rw [hxi_eq, minkowskiNormSq_smul_vec]; field_simp; linarith

/-- Right-inverse domain positivity: `0 < 1 + β^2 p^2` implies `0 < 1 - β^2 ξ̄^2`. -/
theorem snyderBeltramiInvXi_domain (η : Matrix ι ι ℝ) (β : ℝ) {pCov : EuclideanSpace ℝ ι}
    (hp : 0 < 1 + β ^ 2 * minkowskiNormSq η pCov) :
    0 < 1 - β ^ 2 * minkowskiNormSq η (snyderBeltramiInvXi η β pCov) := by
  have hS : 0 < Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov) := Real.sqrt_pos.mpr hp
  rw [one_sub_beltramiInvXi η β hp]; positivity

/-- Right-inverse recovery of Beltrami momentum `p_μ` on `0 < 1 + β^2 p^2`. -/
theorem snyderBeltrami_rightInv_p (η : Matrix ι ι ℝ) (β : ℝ) (xCon : EuclideanSpace ℝ ι)
    {pCov : EuclideanSpace ℝ ι} (hp : 0 < 1 + β ^ 2 * minkowskiNormSq η pCov) (μ : ι) :
    snyderBeltramiP η β μ
      (snyderBeltramiInvYCon η β xCon pCov, snyderBeltramiInvXi η β pCov) = pCov μ := by
  set S := Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov)
  have hS : 0 < S := Real.sqrt_pos.mpr hp
  rw [snyderBeltramiP_apply, coordXi_apply, one_sub_beltramiInvXi η β hp, one_div, Real.sqrt_inv,
    Real.sqrt_sq hS.le, snyderBeltramiInvXi_apply]
  change (pCov μ / S) / S⁻¹ = pCov μ; field_simp

/-- Right-inverse recovery of Beltrami position `x^μ` on `0 < 1 + β^2 p^2`. -/
theorem snyderBeltrami_rightInv_xCon (η : Matrix ι ι ℝ) (β : ℝ) (xCon : EuclideanSpace ℝ ι)
    {pCov : EuclideanSpace ℝ ι} (hp : 0 < 1 + β ^ 2 * minkowskiNormSq η pCov) (μ : ι) :
    snyderBeltramiXCon η β μ
      (snyderBeltramiInvYCon η β xCon pCov, snyderBeltramiInvXi η β pCov) = xCon μ := by
  set S := Real.sqrt (1 + β ^ 2 * minkowskiNormSq η pCov)
  have hS : 0 < S := Real.sqrt_pos.mpr hp
  rw [snyderBeltramiXCon_apply, coordY_apply, one_sub_beltramiInvXi η β hp, one_div, Real.sqrt_inv,
    Real.sqrt_sq hS.le, snyderBeltramiInvYCon_apply]
  change (xCon μ * S) * S⁻¹ = xCon μ; field_simp

end SnyderBeltrami

/-- Reconstructed 5D ambient momentum `(p_μ / √(1 + β^2 p^2), 1 / (β √(1 + β^2 p^2)))`. -/
noncomputable def snyderReconstructAmbientXi (β : ℝ)
    (pCov : EuclideanSpace ℝ (Fin 4)) : Fin 5 → ℝ :=
  embedAmbient5 (snyderBeltramiInvXi minkowskiMetric4 β pCov)
    (snyderBeltramiInvXiLast minkowskiMetric4 β pCov)

theorem snyderReconstructAmbientXi_def (β : ℝ) (pCov : EuclideanSpace ℝ (Fin 4)) :
    snyderReconstructAmbientXi β pCov = embedAmbient5 (snyderBeltramiInvXi minkowskiMetric4 β pCov)
      (snyderBeltramiInvXiLast minkowskiMetric4 β pCov) := by rw [snyderReconstructAmbientXi]

/-- For `β ≠ 0` and `0 < 1 + β^2 p^2`, `snyderReconstructAmbientXi β pCov` lies on
`deSitterHyperboloid5 (1 / β)`. -/
theorem snyderReconstructAmbientXi_mem_deSitterHyperboloid5 {β : ℝ} (hβ : β ≠ 0)
    {pCov : EuclideanSpace ℝ (Fin 4)}
    (hp : 0 < 1 + β ^ 2 * minkowskiNormSq minkowskiMetric4 pCov) :
    snyderReconstructAmbientXi β pCov ∈ deSitterHyperboloid5 (1 / β) := by
  rw [mem_deSitterHyperboloid5_iff_slice4, snyderReconstructAmbientXi_def,
    slice4Ambient5_embedAmbient5, embedAmbient5_four, snyderBeltramiInvXiLast_def]
  have h1 := one_sub_beltramiInvXi minkowskiMetric4 β hp
  set S := Real.sqrt (1 + β ^ 2 * minkowskiNormSq minkowskiMetric4 pCov)
  have hS : 0 < S := Real.sqrt_pos.mpr hp
  change minkowskiNormSq _ _ + (1 / (β * S)) ^ 2 = (1 / β) ^ 2
  have hmul : β ^ 2 *
      (minkowskiNormSq minkowskiMetric4 (snyderBeltramiInvXi minkowskiMetric4 β pCov) +
        (1 / (β * S)) ^ 2) = β ^ 2 * (1 / β) ^ 2 := by field_simp at h1 ⊢; linarith
  exact mul_left_cancel₀ (sq_pos_of_ne_zero hβ).ne' hmul

/-- For `β ≠ 0` and `0 < 1 + β^2 p^2`, the rescaled reconstructed 5D momentum lies in
`TauCeti.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin 4))`. -/
theorem snyderReconstructAmbientXi_mem_deSitterSpace {β : ℝ} (hβ : β ≠ 0)
    {pCov : EuclideanSpace ℝ (Fin 4)}
    (hp : 0 < 1 + β ^ 2 * minkowskiNormSq minkowskiMetric4 pCov) :
    splitAmbient5 (β • snyderReconstructAmbientXi β pCov) ∈
      TauCeti.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin 4)) :=
  (mem_deSitterHyperboloid5_inv_iff_mem_deSitterSpace hβ _).mp
    (snyderReconstructAmbientXi_mem_deSitterHyperboloid5 hβ hp)

/-! ### 3. Repaired Reduced Snyder Action and Kinetic Reduction Identity -/

section SnyderReducedAction

variable {ι : Type*} [Fintype ι]

/-- Repaired reduced Snyder phase-space Lagrangian
`L((x, p), (ẋ, ṗ)) = p_μ ẋ^μ + β^2 (p · x) (p_μ ṗ^μ) / (1 + β^2 p^2) - H(x, p)` on
`PhaseSpace ι × PhaseSpace ι`, restoring the factor `β^2` omitted in the printed equation. -/
noncomputable def snyderReducedLagrangian (η : Matrix ι ι ℝ) (β : ℝ) (H : PhaseSpace ι → ℝ)
    (qv : PhaseSpace ι × PhaseSpace ι) : ℝ :=
  ⟪qv.1.2, qv.2.1⟫_ℝ +
    β ^ 2 * ⟪qv.1.2, qv.1.1⟫_ℝ * minkowskiInner η qv.1.2 qv.2.2 /
      (1 + β ^ 2 * minkowskiNormSq η qv.1.2) - H qv.1

theorem snyderReducedLagrangian_def (η : Matrix ι ι ℝ) (β : ℝ) (H : PhaseSpace ι → ℝ) :
    snyderReducedLagrangian η β H = fun qv ↦ ⟪qv.1.2, qv.2.1⟫_ℝ +
      β ^ 2 * ⟪qv.1.2, qv.1.1⟫_ℝ * minkowskiInner η qv.1.2 qv.2.2 /
        (1 + β ^ 2 * minkowskiNormSq η qv.1.2) - H qv.1 :=
  funext fun qv ↦ by rw [snyderReducedLagrangian]

@[simp, grind =] theorem snyderReducedLagrangian_apply (η : Matrix ι ι ℝ) (β : ℝ)
    (H : PhaseSpace ι → ℝ) (q v : PhaseSpace ι) :
    snyderReducedLagrangian η β H (q, v) = ⟪q.2, v.1⟫_ℝ +
      β ^ 2 * ⟪q.2, q.1⟫_ℝ * minkowskiInner η q.2 v.2 /
        (1 + β ^ 2 * minkowskiNormSq η q.2) - H q := by rw [snyderReducedLagrangian_def]

omit [Fintype ι] in
private theorem hasDerivAt_euclidean_apply [Finite ι] {v : ℝ → EuclideanSpace ℝ ι} {τ : ℝ}
    (hv : DifferentiableAt ℝ v τ) (μ : ι) : HasDerivAt (fun t ↦ v t μ) (deriv v τ μ) τ := by
  have := Fintype.ofFinite ι
  exact (EuclideanSpace.proj μ : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ
    hv.hasDerivAt

private theorem hasDerivAt_minkowskiNormSq [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) {v : ℝ → EuclideanSpace ℝ ι} {τ : ℝ}
    (hv : DifferentiableAt ℝ v τ) :
    HasDerivAt (fun t ↦ minkowskiNormSq η (v t)) (2 * minkowskiInner η (v τ) (deriv v τ)) τ := by
  have hsum : (fun t ↦ minkowskiNormSq η (v t)) = fun t ↦ ∑ μ, ∑ ν, η μ ν * (v t μ * v t ν) := by
    ext t; simp only [minkowskiNormSq_def, minkowskiInner_def]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [hsum]; refine (HasDerivAt.fun_sum fun μ _ ↦ HasDerivAt.fun_sum fun ν _ ↦
    ((hasDerivAt_euclidean_apply hv μ).fun_mul (hasDerivAt_euclidean_apply hv ν)).const_mul
      (η μ ν)).congr_deriv ?_
  have hsplit : (∑ μ, ∑ ν, η μ ν * (deriv v τ μ * v τ ν + v τ μ * deriv v τ ν)) =
      (∑ μ, ∑ ν, η μ ν * deriv v τ μ * v τ ν) + ∑ μ, ∑ ν, η μ ν * v τ μ * deriv v τ ν := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
  have hswap : (∑ μ, ∑ ν, η μ ν * deriv v τ μ * v τ ν) =
      ∑ ν, ∑ μ, η ν μ * v τ ν * deriv v τ μ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hη.apply_symm μ ν]; ring
  rw [hsplit, hswap, ← minkowskiInner_def]; ring

/-- Exact kinetic time-derivative identity along a differentiable phase-space curve `(x(t), p(t))`:
`∑ μ, ξ̄_μ(τ) (d/dτ ȳ^μ)(τ) = p_μ(τ) ẋ^μ(τ) + β^2 (p · x) (p_μ ṗ^μ) / (1 + β^2 p^2)`. -/
theorem snyder_kinetic_change_of_variables [DecidableEq ι] {η : Matrix ι ι ℝ}
    (hη : IsMinkowskiMetric η) (β : ℝ) {xCon pCov : ℝ → EuclideanSpace ℝ ι} {τ : ℝ}
    (hx : DifferentiableAt ℝ xCon τ) (hp : DifferentiableAt ℝ pCov τ)
    (hdom : 0 < 1 + β ^ 2 * minkowskiNormSq η (pCov τ)) :
    (∑ μ, snyderBeltramiInvXi η β (pCov τ) μ *
        deriv (fun t ↦ snyderBeltramiInvYCon η β (xCon t) (pCov t) μ) τ) =
      ⟪pCov τ, deriv xCon τ⟫_ℝ +
        β ^ 2 * ⟪pCov τ, xCon τ⟫_ℝ * minkowskiInner η (pCov τ) (deriv pCov τ) /
          (1 + β ^ 2 * minkowskiNormSq η (pCov τ)) := by
  set S : ℝ → ℝ := fun t ↦ Real.sqrt (1 + β ^ 2 * minkowskiNormSq η (pCov t))
  have hS_pos : 0 < S τ := Real.sqrt_pos.mpr hdom
  have hS_sq : S τ ^ 2 = 1 + β ^ 2 * minkowskiNormSq η (pCov τ) := Real.sq_sqrt hdom.le
  have hS_deriv : HasDerivAt S (β ^ 2 * minkowskiInner η (pCov τ) (deriv pCov τ) / S τ) τ := by
    refine ((((hasDerivAt_minkowskiNormSq hη hp).const_mul (β ^ 2)).const_add 1).sqrt
      hdom.ne').congr_deriv ?_
    change (β ^ 2 * (2 * minkowskiInner η (pCov τ) (deriv pCov τ))) / (2 * S τ) = _; field_simp
  have hy_deriv : ∀ μ, deriv (fun t ↦ snyderBeltramiInvYCon η β (xCon t) (pCov t) μ) τ =
      deriv xCon τ μ * S τ +
        xCon τ μ * (β ^ 2 * minkowskiInner η (pCov τ) (deriv pCov τ) / S τ) := fun μ ↦ by
    rw [show (fun t ↦ snyderBeltramiInvYCon η β (xCon t) (pCov t) μ) = fun t ↦ xCon t μ * S t
      from funext fun t ↦ snyderBeltramiInvYCon_apply η β _ _ μ]
    exact ((hasDerivAt_euclidean_apply hx μ).fun_mul hS_deriv).deriv
  simp_rw [hy_deriv, snyderBeltramiInvXi_apply]
  change (∑ μ, (pCov τ μ / S τ) * (deriv xCon τ μ * S τ +
      xCon τ μ * (β ^ 2 * minkowskiInner η (pCov τ) (deriv pCov τ) / S τ))) = _
  have hterm : ∀ μ, (pCov τ μ / S τ) * (deriv xCon τ μ * S τ +
        xCon τ μ * (β ^ 2 * minkowskiInner η (pCov τ) (deriv pCov τ) / S τ)) =
      pCov τ μ * deriv xCon τ μ +
        pCov τ μ * xCon τ μ * (β ^ 2 * minkowskiInner η (pCov τ) (deriv pCov τ) / S τ ^ 2) :=
    fun _ ↦ by field_simp
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hS_sq]
  rw [real_inner_comm (deriv xCon τ) (pCov τ), real_inner_comm (xCon τ) (pCov τ),
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]; ring

end SnyderReducedAction

/-- Along the 5D gauge-fixed hyperboloid lift `ȳ^4 = 0`, `ξ̄ = snyderReconstructAmbientXi β p`, the
ambient 5D Snyder Lagrangian equals the repaired 4D `snyderReducedLagrangian`. -/
theorem snyderAmbientLagrangian_eq_snyderReducedLagrangian {β : ℝ} (hβ : β ≠ 0)
    (H5 : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ) (H4 : PhaseSpace (Fin 4) → ℝ)
    {xCon pCov : ℝ → EuclideanSpace ℝ (Fin 4)} {τ : ℝ}
    (hx : DifferentiableAt ℝ xCon τ) (hp : DifferentiableAt ℝ pCov τ)
    (hdom : 0 < 1 + β ^ 2 * minkowskiNormSq minkowskiMetric4 (pCov τ)) (lam : ℝ)
    (hH : H5 (embedAmbient5 (snyderBeltramiInvYCon minkowskiMetric4 β (xCon τ) (pCov τ)) 0)
        (snyderReconstructAmbientXi β (pCov τ)) = H4 (xCon τ, pCov τ)) :
    let yAmb : ℝ → Fin 5 → ℝ := fun t ↦
      embedAmbient5 (snyderBeltramiInvYCon minkowskiMetric4 β (xCon t) (pCov t)) 0
    snyderAmbientLagrangian β H5 (yAmb τ) (deriv yAmb τ)
      (snyderReconstructAmbientXi β (pCov τ)) lam =
      snyderReducedLagrangian minkowskiMetric4 β H4
        ((xCon τ, pCov τ), (deriv xCon τ, deriv pCov τ)) := by
  intro yAmb; rw [snyderAmbientLagrangian_of_mem_deSitterHyperboloid5 H5 _ _
    (snyderReconstructAmbientXi_mem_deSitterHyperboloid5 hβ hdom) lam, hH]
  have hy_pi : HasDerivAt yAmb (Fin.snoc (fun μ : Fin 4 ↦
      deriv (fun t ↦ snyderBeltramiInvYCon minkowskiMetric4 β (xCon t) (pCov t) μ) τ) 0) τ := by
    rw [hasDerivAt_pi]; refine Fin.lastCases ?_ fun μ ↦ ?_
    · rw [show (fun t ↦ yAmb t (Fin.last 4)) = fun _ ↦ 0 from funext fun _ ↦ embedAmbient5_four _ 0,
        Fin.snoc_last]; exact hasDerivAt_const τ 0
    · rw [show (fun t ↦ yAmb t μ.castSucc) =
          fun t ↦ snyderBeltramiInvYCon minkowskiMetric4 β (xCon t) (pCov t) μ
          from funext fun _ ↦ embedAmbient5_castSucc _ 0 μ, Fin.snoc_castSucc,
        show (fun t ↦ snyderBeltramiInvYCon minkowskiMetric4 β (xCon t) (pCov t) μ) =
          fun t ↦ xCon t μ * Real.sqrt (1 + β ^ 2 * minkowskiNormSq minkowskiMetric4 (pCov t))
          from funext fun _ ↦ snyderBeltramiInvYCon_apply _ _ _ _ _]
      exact ((hasDerivAt_euclidean_apply hx μ).differentiableAt.mul
        ((((hasDerivAt_minkowskiNormSq isMinkowskiMetric_minkowskiMetric4 hp).const_mul
          (β ^ 2)).const_add 1).differentiableAt.sqrt hdom.ne')).hasDerivAt
  rw [hy_pi.deriv, Fin.sum_univ_castSucc]
  simp only [snyderReconstructAmbientXi_def, embedAmbient5_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  rw [mul_zero, add_zero,
    snyder_kinetic_change_of_variables isMinkowskiMetric_minkowskiMetric4 β hx hp hdom,
    snyderReducedLagrangian_apply]

/-! ### 4. Poincaré-Cartan Variational Bridge, Snyder Algebra, and Straight-Line Free Fall -/

section PoincareCartanVariational

variable {ι : Type*} [Fintype ι]

/-- First-order Poincaré-Cartan phase-space Lagrangian
`L((x, p), (ẋ, ṗ)) = (∑ μ, A_μ(x, p) ẋ^μ + ∑ μ, B_μ(x, p) ṗ_μ) - H(x, p)`. -/
noncomputable def poincareCartanLagrangian (A B : ι → PhaseSpace ι → ℝ)
    (H : PhaseSpace ι → ℝ) (qv : PhaseSpace ι × PhaseSpace ι) : ℝ :=
  (∑ μ, A μ qv.1 * qv.2.1 μ) + (∑ μ, B μ qv.1 * qv.2.2 μ) - H qv.1

theorem poincareCartanLagrangian_def (A B : ι → PhaseSpace ι → ℝ) (H : PhaseSpace ι → ℝ) :
    poincareCartanLagrangian A B H = fun qv ↦
      (∑ μ, A μ qv.1 * qv.2.1 μ) + (∑ μ, B μ qv.1 * qv.2.2 μ) - H qv.1 :=
  funext fun qv ↦ by rw [poincareCartanLagrangian]

@[simp, grind =] theorem poincareCartanLagrangian_apply (A B : ι → PhaseSpace ι → ℝ)
    (H : PhaseSpace ι → ℝ) (q v : PhaseSpace ι) :
    poincareCartanLagrangian A B H (q, v) =
      (∑ μ, A μ q * v.1 μ) + (∑ μ, B μ q * v.2 μ) - H q := by rw [poincareCartanLagrangian_def]

private noncomputable def velFormCLM (A B : ι → PhaseSpace ι → ℝ) (q : PhaseSpace ι) :
    PhaseSpace ι →L[ℝ] ℝ :=
  (∑ μ, A μ q • (EuclideanSpace.proj μ : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))) +
    (∑ μ, B μ q • (EuclideanSpace.proj μ : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)))

private theorem velFormCLM_apply (A B : ι → PhaseSpace ι → ℝ) (q v : PhaseSpace ι) :
    velFormCLM A B q v = (∑ μ, A μ q * v.1 μ) + ∑ μ, B μ q * v.2 μ := by
  simp [velFormCLM, smul_eq_mul]

private theorem fderiv_poincareCartan_vel (A B : ι → PhaseSpace ι → ℝ) (H : PhaseSpace ι → ℝ)
    (q v : PhaseSpace ι) :
    fderiv ℝ (fun u ↦ poincareCartanLagrangian A B H (q, u)) v = velFormCLM A B q := by
  have heq : (fun u ↦ poincareCartanLagrangian A B H (q, u)) = fun u ↦ velFormCLM A B q u - H q :=
    funext fun u ↦ by simp [velFormCLM_apply]
  rw [heq]
  simpa using (((velFormCLM A B q).hasFDerivAt).fun_sub (hasFDerivAt_const (H q) v)).fderiv

private theorem fderiv_poincareCartan_pos {A B : ι → PhaseSpace ι → ℝ} {H : PhaseSpace ι → ℝ}
    {q : PhaseSpace ι} (v : PhaseSpace ι) (hA : ∀ μ, DifferentiableAt ℝ (A μ) q)
    (hB : ∀ μ, DifferentiableAt ℝ (B μ) q) (hH : DifferentiableAt ℝ H q) (δq : PhaseSpace ι) :
    fderiv ℝ (fun y ↦ poincareCartanLagrangian A B H (y, v)) q δq =
      (∑ μ, fderiv ℝ (A μ) q δq * v.1 μ) + (∑ μ, fderiv ℝ (B μ) q δq * v.2 μ) -
        fderiv ℝ H q δq := by
  have h1 : HasFDerivAt (fun y ↦ ∑ μ, A μ y * v.1 μ) (∑ μ, v.1 μ • fderiv ℝ (A μ) q) q :=
    HasFDerivAt.fun_sum fun μ _ ↦ (hA μ).hasFDerivAt.mul_const (v.1 μ)
  have h2 : HasFDerivAt (fun y ↦ ∑ μ, B μ y * v.2 μ) (∑ μ, v.2 μ • fderiv ℝ (B μ) q) q :=
    HasFDerivAt.fun_sum fun μ _ ↦ (hB μ).hasFDerivAt.mul_const (v.2 μ)
  have htot : HasFDerivAt (fun y ↦ poincareCartanLagrangian A B H (y, v))
      ((∑ μ, v.1 μ • fderiv ℝ (A μ) q) + (∑ μ, v.2 μ • fderiv ℝ (B μ) q) - fderiv ℝ H q) q :=
    (h1.fun_add h2).fun_sub hH.hasFDerivAt
  rw [htot.fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.sub_apply,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1; congr 1 <;> exact Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _

private theorem contDiffAt_poincareCartan {A B : ι → PhaseSpace ι → ℝ} {H : PhaseSpace ι → ℝ}
    {t : ℝ} {q v : PhaseSpace ι} (hA : ∀ μ, ContDiffAt ℝ 2 (A μ) q)
    (hB : ∀ μ, ContDiffAt ℝ 2 (B μ) q) (hH : ContDiffAt ℝ 2 H q) :
    ContDiffAt ℝ 2 (Function.uncurry (fun _ : ℝ ↦ poincareCartanLagrangian A B H))
      (t, (q, v)) := by
  let pSnd := ContinuousLinearMap.snd ℝ ℝ (PhaseSpace ι × PhaseSpace ι)
  let projQ := (ContinuousLinearMap.fst ℝ (PhaseSpace ι) (PhaseSpace ι)).comp pSnd
  let projV := (ContinuousLinearMap.snd ℝ (PhaseSpace ι) (PhaseSpace ι)).comp pSnd
  let projV1 := fun μ ↦ (EuclideanSpace.proj μ : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp projV)
  let projV2 := fun μ ↦ (EuclideanSpace.proj μ : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).comp projV)
  rw [show Function.uncurry (fun _ : ℝ ↦ poincareCartanLagrangian A B H) =
      fun p ↦ (∑ μ, A μ (projQ p) * projV1 μ p) +
        (∑ μ, B μ (projQ p) * projV2 μ p) - H (projQ p) from funext fun ⟨_, _, _⟩ ↦ rfl]
  exact ((ContDiffAt.sum fun μ _ ↦
      ((hA μ).comp (t, (q, v)) projQ.contDiff.contDiffAt).mul (projV1 μ).contDiff.contDiffAt).add
    (ContDiffAt.sum fun μ _ ↦
      ((hB μ).comp (t, (q, v)) projQ.contDiff.contDiffAt).mul (projV2 μ).contDiff.contDiffAt)).sub
    (hH.comp (t, (q, v)) projQ.contDiff.contDiffAt)

variable [DecidableEq ι]

private theorem phaseSpace_decomp (v : PhaseSpace ι) :
    v = (∑ ρ, v.1 ρ • dirY ρ) + ∑ ρ, v.2 ρ • dirXi ρ := by
  ext ν <;> simp [Prod.fst_sum, Prod.snd_sum, WithLp.ofLp_sum, WithLp.ofLp_smul,
    dirY_fst, dirY_snd, dirXi_fst, dirXi_snd, Pi.single_apply]

private theorem fderiv_apply_eq_partials (F : PhaseSpace ι → ℝ) (q v : PhaseSpace ι) :
    fderiv ℝ F q v = (∑ ρ, partialY ρ F q * v.1 ρ) + ∑ ρ, partialXi ρ F q * v.2 ρ := by
  conv_lhs => rw [phaseSpace_decomp v]
  rw [map_add, map_sum, map_sum]; simp only [map_smul, smul_eq_mul, ← partialY_def, ← partialXi_def]
  congr 1 <;> exact Finset.sum_congr rfl fun ρ _ ↦ mul_comm _ _

/-- Equivalence between `TauCeti.IsActionStationary` for `poincareCartanLagrangian A B H` and the
first-order antisymmetrized Euler-Lagrange equations expressed via exterior derivatives of the
symplectic one-form `A_μ dx^μ + B_μ dp_μ`. -/
theorem isActionStationary_poincareCartan_iff {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {A B : ι → PhaseSpace ι → ℝ} {H : PhaseSpace ι → ℝ} {γ : ℝ → PhaseSpace ι} {a b : ℝ}
    (hγ : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ n γ t)
    (hA : ∀ t ∈ Set.uIcc a b, ∀ μ, ContDiffAt ℝ 2 (A μ) (γ t))
    (hB : ∀ t ∈ Set.uIcc a b, ∀ μ, ContDiffAt ℝ 2 (B μ) (γ t))
    (hH : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 H (γ t)) :
    TauCeti.IsActionStationary n (fun _ ↦ poincareCartanLagrangian A B H) γ a b ↔
      ∀ t ∈ Set.uIoo a b,
        (∀ ν, (∑ ρ, (partialY ν (A ρ) (γ t) - partialY ρ (A ν) (γ t)) * (deriv γ t).1 ρ) +
            (∑ ρ, (partialY ν (B ρ) (γ t) - partialXi ρ (A ν) (γ t)) * (deriv γ t).2 ρ) =
            partialY ν H (γ t)) ∧
        (∀ ν, (∑ ρ, (partialXi ν (A ρ) (γ t) - partialY ρ (B ν) (γ t)) * (deriv γ t).1 ρ) +
            (∑ ρ, (partialXi ν (B ρ) (γ t) - partialXi ρ (B ν) (γ t)) * (deriv γ t).2 ρ) =
            partialXi ν H (γ t)) := by
  have hL : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2
      (Function.uncurry (fun _ : ℝ ↦ poincareCartanLagrangian A B H)) (t, (γ t, deriv γ t)) :=
    fun t ht ↦ contDiffAt_poincareCartan (hA t ht) (hB t ht) (hH t ht)
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hγ hL]
  refine forall₂_congr fun t ht ↦ ?_
  have ht' : t ∈ Set.uIcc a b := Set.uIoo_subset_uIcc_self ht
  have hγ_diff : DifferentiableAt ℝ γ t :=
    ((hγ t ht').of_le (le_trans (by norm_num : (1 : WithTop ℕ∞) ≤ 2) hn)).differentiableAt
      one_ne_zero
  have hA_diff : ∀ μ, DifferentiableAt ℝ (A μ) (γ t) := fun μ ↦
    ((hA t ht' μ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hB_diff : ∀ μ, DifferentiableAt ℝ (B μ) (γ t) := fun μ ↦
    ((hB t ht' μ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hH_diff : DifferentiableAt ℝ H (γ t) :=
    ((hH t ht').of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  let dVel := velFormCLM (fun μ _ ↦ fderiv ℝ (A μ) (γ t) (deriv γ t))
    (fun μ _ ↦ fderiv ℝ (B μ) (γ t) (deriv γ t)) (γ t)
  have hdVel : HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ poincareCartanLagrangian A B H (γ s, u)) (deriv γ s)) dVel t := by
    rw [show (fun s ↦ fderiv ℝ (fun u ↦ poincareCartanLagrangian A B H (γ s, u)) (deriv γ s)) =
        fun s ↦ velFormCLM A B (γ s) from
      funext fun s ↦ fderiv_poincareCartan_vel A B H (γ s) (deriv γ s)]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦
        ((hA_diff μ).hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt).smul_const
          ((EuclideanSpace.proj μ : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)))).fun_add
      (HasDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦
        ((hB_diff μ).hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt).smul_const
          ((EuclideanSpace.proj μ : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))))
  have hclm_iff :
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ poincareCartanLagrangian A B H (γ s, u)) (deriv γ s))
        (fderiv ℝ (fun y ↦ poincareCartanLagrangian A B H (y, deriv γ t)) (γ t)) t ↔
      (∀ ν, dVel (dirY ν) =
        fderiv ℝ (fun y ↦ poincareCartanLagrangian A B H (y, deriv γ t)) (γ t) (dirY ν)) ∧
      (∀ ν, dVel (dirXi ν) =
        fderiv ℝ (fun y ↦ poincareCartanLagrangian A B H (y, deriv γ t)) (γ t) (dirXi ν)) := by
    refine ⟨fun h ↦ ⟨fun ν ↦ congr_arg (fun L ↦ L (dirY ν)) (hdVel.unique h),
      fun ν ↦ congr_arg (fun L ↦ L (dirXi ν)) (hdVel.unique h)⟩, fun ⟨hy, hxi⟩ ↦ ?_⟩
    refine hdVel.congr_deriv (ContinuousLinearMap.ext fun (v : PhaseSpace ι) ↦ ?_)
    rw [phaseSpace_decomp v, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun ν _ ↦ ?_
    · rw [map_smul, map_smul, hy ν]
    · rw [map_smul, map_smul, hxi ν]
  rw [hclm_iff]; apply and_congr <;> refine forall_congr' fun ν ↦ ?_
  · have hlhs : dVel (dirY ν) = (∑ ρ, partialY ρ (A ν) (γ t) * (deriv γ t).1 ρ) +
        ∑ ρ, partialXi ρ (A ν) (γ t) * (deriv γ t).2 ρ := by
      rw [← fderiv_apply_eq_partials (A ν) (γ t) (deriv γ t)]; simp [dVel, velFormCLM_apply]
    have hrhs : fderiv ℝ (fun y ↦ poincareCartanLagrangian A B H (y, deriv γ t)) (γ t) (dirY ν) =
        (∑ ρ, partialY ν (A ρ) (γ t) * (deriv γ t).1 ρ) +
          (∑ ρ, partialY ν (B ρ) (γ t) * (deriv γ t).2 ρ) - partialY ν H (γ t) := by
      rw [fderiv_poincareCartan_pos (deriv γ t) hA_diff hB_diff hH_diff (dirY ν)]
      simp only [← partialY_def]
    rw [hlhs, hrhs]; simp only [sub_mul, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  · have hlhs : dVel (dirXi ν) = (∑ ρ, partialY ρ (B ν) (γ t) * (deriv γ t).1 ρ) +
        ∑ ρ, partialXi ρ (B ν) (γ t) * (deriv γ t).2 ρ := by
      rw [← fderiv_apply_eq_partials (B ν) (γ t) (deriv γ t)]; simp [dVel, velFormCLM_apply]
    have hrhs : fderiv ℝ (fun y ↦ poincareCartanLagrangian A B H (y, deriv γ t)) (γ t) (dirXi ν) =
        (∑ ρ, partialXi ν (A ρ) (γ t) * (deriv γ t).1 ρ) +
          (∑ ρ, partialXi ν (B ρ) (γ t) * (deriv γ t).2 ρ) - partialXi ν H (γ t) := by
      rw [fderiv_poincareCartan_pos (deriv γ t) hA_diff hB_diff hH_diff (dirXi ν)]
      simp only [← partialXi_def]
    rw [hlhs, hrhs]; simp only [sub_mul, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith

end PoincareCartanVariational

section SnyderDynamics

variable {ι : Type*} [Fintype ι]

private noncomputable def snyderFormB (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) (q : PhaseSpace ι) : ℝ :=
  β ^ 2 * ⟪q.2, q.1⟫_ℝ * raiseVec η q.2 μ / (1 + β ^ 2 * minkowskiNormSq η q.2)

private theorem snyderFormB_eq_inv (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) :
    snyderFormB η β μ = fun q ↦
      (β ^ 2 * invZ q * coordXiCon η μ q) / (1 + 2 * β ^ 2 * invV η q) := by
  ext q; simp only [snyderFormB, invZ_eq_inner, real_inner_comm q.1 q.2, coordXiCon_apply,
    invV_eq_minkowskiNormSq]; ring_nf

private theorem contDiff_invZ_top : ContDiff ℝ ⊤ (invZ (ι := ι)) := by
  rw [invZ_def]; exact ContDiff.sum fun ρ _ ↦ (contDiff_coordY ρ).mul (contDiff_coordXi ρ)

private theorem contDiff_coordXiCon_top (η : Matrix ι ι ℝ) (μ : ι) :
    ContDiff ℝ ⊤ (coordXiCon η μ) := by
  rw [show coordXiCon η μ = fun q ↦ ∑ ρ, η μ ρ * coordXi ρ q from funext (coordXiCon_eq_sum η μ)]
  exact ContDiff.sum fun ρ _ ↦ contDiff_const.mul (contDiff_coordXi ρ)

private theorem contDiff_invV_top (η : Matrix ι ι ℝ) : ContDiff ℝ ⊤ (invV η) := by
  rw [invV_def]; exact contDiff_const.mul (ContDiff.sum fun ρ _ ↦
    (contDiff_coordXi ρ).mul (contDiff_coordXiCon_top η ρ))

private theorem contDiffAt_snyderFormB (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι) {q : PhaseSpace ι}
    (hdom : 1 + β ^ 2 * minkowskiNormSq η q.2 ≠ 0) :
    ContDiffAt ℝ 2 (snyderFormB η β μ) q := by
  rw [snyderFormB_eq_inv]
  have hnum : ContDiff ℝ ⊤ (fun w : PhaseSpace ι ↦ β ^ 2 * invZ w * coordXiCon η μ w) :=
    (contDiff_const.mul contDiff_invZ_top).mul (contDiff_coordXiCon_top η μ)
  have hden : ContDiff ℝ ⊤ (fun w : PhaseSpace ι ↦ 1 + 2 * β ^ 2 * invV η w) :=
    contDiff_const.add (contDiff_const.mul (contDiff_invV_top η))
  have hden_ne : 1 + 2 * β ^ 2 * invV η q ≠ 0 := by
    rw [invV_eq_minkowskiNormSq]; convert hdom using 1; ring
  exact (hnum.contDiffAt.div hden.contDiffAt hden_ne).of_le le_top

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- The Beltrami physical coordinates `(snyderBeltramiX η β, snyderBeltramiP η β)` satisfy the
flat Snyder Poisson algebra on the open ball `0 < 1 - β^2 ξ̄^2`. -/
theorem isSnyderBrackets_snyderBeltrami (hη : IsMinkowskiMetric η) (β : ℝ) {w : PhaseSpace ι}
    (hw : 0 < 1 - β ^ 2 * minkowskiNormSq η w.2) :
    IsSnyderBrackets η β (snyderBeltramiX η β) (snyderBeltramiP η β) w := by
  let f : PhaseSpace ι → ℝ := fun w' ↦ 1 - 2 * β ^ 2 * invV η w'
  let a : PhaseSpace ι → ℝ := fun w' ↦ Real.sqrt (f w')
  let z0 : PhaseSpace ι → ℝ := fun _ ↦ 0
  let d : PhaseSpace ι → ℝ := fun w' ↦ 1 / a w'
  have hf_pos : 0 < f w := by
    have hfw : f w = 1 - β ^ 2 * minkowskiNormSq η w.2 := by
      simp only [f, invV_eq_minkowskiNormSq]; ring
    exact hfw ▸ hw
  set s := a w; have hs_pos : 0 < s := Real.sqrt_pos.mpr hf_pos
  have hf_inv : HasInvariantPartials η f w 0 (-2 * β ^ 2) 0 := by
    have h1 := (hasInvariantPartials_const η 1 w).sub
      ((hasInvariantPartials_invV hη w).const_mul (2 * β ^ 2))
    exact ⟨h1.diff, fun μ ↦ by rw [h1.partialY_eq]; ring, fun μ ↦ by rw [h1.partialXi_eq]; ring⟩
  have ha : HasInvariantPartials η a w 0 (-β ^ 2 / s) 0 := by
    have h1 := hf_inv.sqrt hf_pos.ne'
    refine ⟨h1.diff, fun μ ↦ by rw [h1.partialY_eq]; simp, fun μ ↦ ?_⟩
    have hd0 : (-2 * β ^ 2) / (2 * a w) = -β ^ 2 / s := by change _ / (2 * s) = _; field_simp
    rw [h1.partialXi_eq]; simp only [zero_div]; rw [hd0]
  have hz0 : HasInvariantPartials η z0 w 0 0 0 := hasInvariantPartials_const η 0 w
  have hd : HasInvariantPartials η d w 0 (β ^ 2 / s ^ 3) 0 := by
    have h1 := (hasInvariantPartials_const η 1 w).div ha hs_pos.ne'
    refine ⟨h1.diff, fun μ ↦ by rw [h1.partialY_eq]; simp, fun μ ↦ ?_⟩
    have hd' : (0 * a w - 1 * (-β ^ 2 / s)) / a w ^ 2 = β ^ 2 / s ^ 3 := by
      change (0 * s - 1 * (-β ^ 2 / s)) / s ^ 2 = β ^ 2 / s ^ 3; field_simp; ring
    rw [h1.partialXi_eq, hd']; simp only [zero_mul, mul_zero, sub_self, zero_div]
  have hx_eq : snyderBeltramiX η β = ansatzX η a z0 := by
    ext μ w'; simp only [snyderBeltramiX_apply, ansatzX_apply, a, z0, f, invV_eq_minkowskiNormSq,
      zero_mul, add_zero]; ring_nf
  have hp_eq : snyderBeltramiP η β = ansatzP η z0 d := by
    ext μ w'; simp only [snyderBeltramiP_apply, ansatzP_apply, d, a, z0, f, invV_eq_minkowskiNormSq,
      zero_mul, zero_add, div_eq_inv_mul]; ring_nf
  have hcoeff : AreAnsatzCoefficients η 0 β a z0 z0 d w 0 (-β ^ 2 / s) 0 0 0 0 0 0 0 0
      (β ^ 2 / s ^ 3) 0 := by
    refine ⟨ha, hz0, hz0, hd, ?_, by ring, ?_⟩
    · change 2 * invU η w * (0 * 0 - 0 * 0) + 2 * invV η w * (0 * 0 - (-β ^ 2 / s) * 0) +
        invZ w * (0 * 0 - (-β ^ 2 / s) * 0) + (s * 0 + 0 * 0) - s * (-β ^ 2 / s) - 0 * 0 = β ^ 2
      field_simp; ring
    · change s * (1 / s) - 0 * 0 = 1; field_simp; ring
  rw [hx_eq, hp_eq]
  refine ⟨fun μ ν ↦ hcoeff.canonicalBracket_ansatzX_ansatzX hη μ ν,
    fun μ ν ↦ by rw [hcoeff.canonicalBracket_ansatzP_ansatzP hη μ ν]; ring, fun μ ν ↦ ?_⟩
  rw [canonicalBracket_ansatzX_ansatzP hη ha hz0 hz0 hd μ ν]
  have had_br : canonicalBracket a d w = 0 := by rw [ha.canonicalBracket_eq hη hd]; ring
  have hz0_br1 : canonicalBracket a z0 w = 0 := by rw [ha.canonicalBracket_eq hη hz0]; ring
  have hz0_br2 : canonicalBracket z0 z0 w = 0 := canonicalBracket_self z0 w
  have hz0_br3 : canonicalBracket z0 d w = 0 := by rw [hz0.canonicalBracket_eq hη hd]; ring
  rw [had_br, hz0_br1, hz0_br2, hz0_br3]; simp only [ansatzP_apply, z0, d]
  have haw : a w = s := rfl
  rw [haw]; field_simp; ring

/-- Intrinsic Snyder Poisson bracket on physical phase space `(x^μ, p_μ) : PhaseSpace ι`:
`{F, G}_Sn = ∑_{μ,ν} [β^2 (x^μ p^ν - x^ν p^μ) ∂F/∂x^μ ∂G/∂x^ν +
  (δ^μ_ν + β^2 p^μ p_ν) (∂F/∂x^μ ∂G/∂p_ν - ∂F/∂p_ν ∂G/∂x^μ)]`. -/
noncomputable def snyderPhaseBracket (η : Matrix ι ι ℝ) (β : ℝ)
    (F G : PhaseSpace ι → ℝ) (q : PhaseSpace ι) : ℝ :=
  ∑ μ, ∑ ν, (β ^ 2 * (q.1 μ * raiseVec η q.2 ν - q.1 ν * raiseVec η q.2 μ) *
      partialY μ F q * partialY ν G q +
    ((if μ = ν then 1 else 0) + β ^ 2 * raiseVec η q.2 μ * q.2 ν) *
      (partialY μ F q * partialXi ν G q - partialXi ν F q * partialY μ G q))

theorem snyderPhaseBracket_def (η : Matrix ι ι ℝ) (β : ℝ)
    (F G : PhaseSpace ι → ℝ) (q : PhaseSpace ι) :
    snyderPhaseBracket η β F G q =
      ∑ μ, ∑ ν, (β ^ 2 * (q.1 μ * raiseVec η q.2 ν - q.1 ν * raiseVec η q.2 μ) *
          partialY μ F q * partialY ν G q +
        ((if μ = ν then 1 else 0) + β ^ 2 * raiseVec η q.2 μ * q.2 ν) *
          (partialY μ F q * partialXi ν G q - partialXi ν F q * partialY μ G q)) := by
  rw [snyderPhaseBracket]

/-- Evaluation of `{x^μ, H}_Sn` in `snyderPhaseBracket`. -/
theorem snyderPhaseBracket_coordY_left (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι)
    (H : PhaseSpace ι → ℝ) (q : PhaseSpace ι) :
    snyderPhaseBracket η β (coordY μ) H q =
      partialXi μ H q + β ^ 2 * raiseVec η q.2 μ * (∑ ν, q.2 ν * partialXi ν H q) +
        β ^ 2 * ∑ ν, (q.1 μ * raiseVec η q.2 ν - q.1 ν * raiseVec η q.2 μ) * partialY ν H q := by
  rw [snyderPhaseBracket_def]; simp only [partialY_coordY, partialXi_coordY, zero_mul, sub_zero]
  have h1 : ∀ α_idx ν,
      β ^ 2 * (q.1 α_idx * raiseVec η q.2 ν - q.1 ν * raiseVec η q.2 α_idx) *
          (if μ = α_idx then 1 else 0) * partialY ν H q +
        ((if α_idx = ν then 1 else 0) + β ^ 2 * raiseVec η q.2 α_idx * q.2 ν) *
          ((if μ = α_idx then 1 else 0) * partialXi ν H q) =
      if α_idx = μ then
        β ^ 2 * (q.1 μ * raiseVec η q.2 ν - q.1 ν * raiseVec η q.2 μ) * partialY ν H q +
          ((if μ = ν then 1 else 0) + β ^ 2 * raiseVec η q.2 μ * q.2 ν) * partialXi ν H q
      else 0 := fun α_idx ν ↦ by
    by_cases hα : α_idx = μ
    · subst hα; simp
    · have hμ : μ ≠ α_idx := Ne.symm hα; simp [hα, hμ]
  simp_rw [h1]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib, add_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mul_sum]
  have h2 : (∑ x, β ^ 2 * raiseVec η q.2 μ * q.2 x * partialXi x H q) =
      ∑ x, β ^ 2 * raiseVec η q.2 μ * (q.2 x * partialXi x H q) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  have h3 : (∑ x, β ^ 2 * (q.1 μ * raiseVec η q.2 x - q.1 x * raiseVec η q.2 μ) * partialY x H q) =
      ∑ x, β ^ 2 * ((q.1 μ * raiseVec η q.2 x - q.1 x * raiseVec η q.2 μ) * partialY x H q) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h2, h3]; ring

/-- Evaluation of `{p_μ, H}_Sn` in `snyderPhaseBracket`. -/
theorem snyderPhaseBracket_coordXi_left (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι)
    (H : PhaseSpace ι → ℝ) (q : PhaseSpace ι) :
    snyderPhaseBracket η β (coordXi μ) H q =
      -partialY μ H q - β ^ 2 * q.2 μ * ∑ ν, raiseVec η q.2 ν * partialY ν H q := by
  rw [snyderPhaseBracket_def]
  have h1 : ∀ ρ ν,
      β ^ 2 * (q.1 ρ * raiseVec η q.2 ν - q.1 ν * raiseVec η q.2 ρ) *
          partialY ρ (coordXi μ) q * partialY ν H q +
        ((if ρ = ν then 1 else 0) + β ^ 2 * raiseVec η q.2 ρ * q.2 ν) *
          (partialY ρ (coordXi μ) q * partialXi ν H q -
            partialXi ν (coordXi μ) q * partialY ρ H q) =
      if ν = μ then
        -((if ρ = μ then 1 else 0) + β ^ 2 * raiseVec η q.2 ρ * q.2 μ) * partialY ρ H q
      else 0 := fun ρ ν ↦ by
    simp only [partialY_coordXi, partialXi_coordXi]
    by_cases hν : ν = μ
    · subst hν; simp; ring
    · have hμ : μ ≠ ν := Ne.symm hν; simp [hν, hμ]
  simp_rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ ρ, -((if ρ = μ then 1 else 0) + β ^ 2 * raiseVec η q.2 ρ * q.2 μ) *
        partialY ρ H q) =
      -(∑ ρ, (if ρ = μ then 1 else 0) * partialY ρ H q) -
        β ^ 2 * q.2 μ * ∑ ρ, raiseVec η q.2 ρ * partialY ρ H q := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [h2]; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem snyderReduced_eq_poincareCartan (hη : IsMinkowskiMetric η) (β : ℝ)
    (H : PhaseSpace ι → ℝ) :
    snyderReducedLagrangian η β H =
      poincareCartanLagrangian (fun μ ↦ coordXi μ) (snyderFormB η β) H := by
  ext ⟨q, v⟩; rw [snyderReducedLagrangian_apply, poincareCartanLagrangian_apply]
  simp only [coordXi_apply, snyderFormB]
  have h1 : (∑ μ, q.2 μ * v.1 μ) = ⟪q.2, v.1⟫_ℝ := by
    rw [real_inner_comm, PiLp.inner_apply]; simp [RCLike.inner_apply]
  have hm : minkowskiInner η q.2 v.2 = ∑ μ, raiseVec η q.2 μ * v.2 μ := by
    rw [← inner_raiseVec_left hη q.2 v.2, real_inner_comm, PiLp.inner_apply]
    simp [RCLike.inner_apply]
  have h2 : (∑ μ, β ^ 2 * ⟪q.2, q.1⟫_ℝ * raiseVec η q.2 μ /
      (1 + β ^ 2 * minkowskiNormSq η q.2) * v.2 μ) =
      β ^ 2 * ⟪q.2, q.1⟫_ℝ * minkowskiInner η q.2 v.2 / (1 + β ^ 2 * minkowskiNormSq η q.2) := by
    rw [hm, Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [h1, h2]

private theorem partialY_snyderFormB (η : Matrix ι ι ℝ) (β : ℝ) (ν ρ : ι) {q : PhaseSpace ι}
    (hdom : 1 + β ^ 2 * minkowskiNormSq η q.2 ≠ 0) :
    partialY ν (snyderFormB η β ρ) q =
      β ^ 2 * q.2 ν * raiseVec η q.2 ρ / (1 + β ^ 2 * minkowskiNormSq η q.2) := by
  have hD_eq : 1 + 2 * β ^ 2 * invV η q = 1 + β ^ 2 * minkowskiNormSq η q.2 := by
    rw [invV_eq_minkowskiNormSq]; ring
  rw [snyderFormB_eq_inv,
    partialY_div ν (((differentiableAt_const _).fun_mul (differentiableAt_invZ q)).fun_mul
      (differentiableAt_coordXiCon η ρ q)) ((differentiableAt_const _).fun_add
        ((differentiableAt_const _).fun_mul (differentiableAt_invV η q))) (hD_eq ▸ hdom),
    partialY_mul ν ((differentiableAt_const _).fun_mul (differentiableAt_invZ q))
      (differentiableAt_coordXiCon η ρ q), partialY_const_mul ν (β ^ 2) (differentiableAt_invZ q),
    partialY_add ν (differentiableAt_const _)
      ((differentiableAt_const _).fun_mul (differentiableAt_invV η q)),
    partialY_const_mul ν (2 * β ^ 2) (differentiableAt_invV η q)]
  simp only [partialY_coordXiCon, partialY_invZ, partialY_const, partialY_invV, coordXi_apply,
    coordXiCon_apply, hD_eq, mul_zero, zero_add, add_zero, sub_zero]; field_simp

private theorem partialXi_snyderFormB_sub (hη : IsMinkowskiMetric η) (β : ℝ) (ν ρ : ι)
    {q : PhaseSpace ι} (hdom : 1 + β ^ 2 * minkowskiNormSq η q.2 ≠ 0) :
    partialXi ν (snyderFormB η β ρ) q - partialXi ρ (snyderFormB η β ν) q =
      β ^ 2 * (q.1 ν * raiseVec η q.2 ρ - q.1 ρ * raiseVec η q.2 ν) /
        (1 + β ^ 2 * minkowskiNormSq η q.2) := by
  have hD_eq : 1 + 2 * β ^ 2 * invV η q = 1 + β ^ 2 * minkowskiNormSq η q.2 := by
    rw [invV_eq_minkowskiNormSq]; ring
  have hd : ∀ α_i γ_i, partialXi α_i (snyderFormB η β γ_i) q =
      (β ^ 2 * (q.1 α_i * raiseVec η q.2 γ_i + invZ q * η γ_i α_i) *
          (1 + β ^ 2 * minkowskiNormSq η q.2) -
        β ^ 2 * invZ q * raiseVec η q.2 γ_i * (2 * β ^ 2 * raiseVec η q.2 α_i)) /
        (1 + β ^ 2 * minkowskiNormSq η q.2) ^ 2 := fun α_i γ_i ↦ by
    rw [snyderFormB_eq_inv,
      partialXi_div α_i (((differentiableAt_const _).fun_mul (differentiableAt_invZ q)).fun_mul
        (differentiableAt_coordXiCon η γ_i q)) ((differentiableAt_const _).fun_add
          ((differentiableAt_const _).fun_mul (differentiableAt_invV η q))) (hD_eq ▸ hdom),
      partialXi_mul α_i ((differentiableAt_const _).fun_mul (differentiableAt_invZ q))
        (differentiableAt_coordXiCon η γ_i q),
      partialXi_const_mul α_i (β ^ 2) (differentiableAt_invZ q),
      partialXi_add α_i (differentiableAt_const _)
        ((differentiableAt_const _).fun_mul (differentiableAt_invV η q)),
      partialXi_const_mul α_i (2 * β ^ 2) (differentiableAt_invV η q)]
    simp only [partialXi_coordXiCon, partialXi_invZ, partialXi_const, partialXi_invV hη,
      coordY_apply, coordXiCon_apply, hD_eq, zero_add]; ring
  rw [hd ν ρ, hd ρ ν, hη.apply_symm ρ ν]; field_simp; ring

private theorem sherman_morrison_iff {a b u v : ι → ℝ} {β D : ℝ}
    (hD_eq : D = 1 + β ^ 2 * ∑ ρ, a ρ * b ρ) (hD : D ≠ 0) :
    (∀ ν, (∑ ρ, ((if ν = ρ then 1 else 0) - β ^ 2 * a ν * b ρ / D) * u ρ) = v ν) ↔
      ∀ μ, u μ = v μ + β ^ 2 * a μ * ∑ ν, b ν * v ν := by
  have hlhs : ∀ ν, (∑ ρ, ((if ν = ρ then 1 else 0) - β ^ 2 * a ν * b ρ / D) * u ρ) =
      u ν - β ^ 2 * a ν * (∑ ρ, b ρ * u ρ) / D := fun ν ↦ by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  simp_rw [hlhs]
  set Su := ∑ ρ, b ρ * u ρ; set Sv := ∑ ν, b ν * v ν; set Sab := ∑ ρ, a ρ * b ρ
  constructor
  · intro h
    have hu : ∀ ν, u ν = v ν + β ^ 2 * a ν * Su / D := fun ν ↦ by linarith [h ν]
    have hSu : Su = Sv + β ^ 2 * Sab * (Su / D) := by
      change (∑ ν, b ν * u ν) = Sv + β ^ 2 * (∑ ν, a ν * b ν) * (Su / D)
      simp only [hu, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun ν _ ↦ by ring
    have h1 : Su = Su / D + β ^ 2 * Sab * (Su / D) := by
      calc Su = D * (Su / D) := (mul_div_cancel₀ Su hD).symm
        _ = (1 + β ^ 2 * Sab) * (Su / D) := by rw [hD_eq]
        _ = Su / D + β ^ 2 * Sab * (Su / D) := by ring
    have hSuD : Su / D = Sv := by linarith
    intro μ; have hμ := hu μ; rw [mul_div_assoc, hSuD] at hμ; exact hμ
  · intro h
    have hSu : Su = D * Sv := by
      change (∑ μ, b μ * u μ) = _; simp_rw [h, mul_add, Finset.sum_add_distrib, hD_eq]
      have h2 : (∑ x, b x * (β ^ 2 * a x * Sv)) = β ^ 2 * Sab * Sv := by
        simp only [Sab, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h2]; ring
    intro ν; rw [hSu, h ν]; field_simp; ring

/-- Equivalence between `TauCeti.IsActionStationary` for `snyderReducedLagrangian η β H` and the
Snyder Hamiltonian equations `(ẋ^μ, ṗ_μ) = ({x^μ, H}_Sn, {p_μ, H}_Sn)` on `0 < 1 + β^2 p^2`. -/
theorem isActionStationary_snyderReducedLagrangian_iff (hη : IsMinkowskiMetric η) (β : ℝ)
    {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞) {H : PhaseSpace ι → ℝ}
    {γ : ℝ → PhaseSpace ι} {a b : ℝ} (hγ : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ n γ t)
    (hH : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 H (γ t))
    (hdom : ∀ t ∈ Set.uIcc a b, 0 < 1 + β ^ 2 * minkowskiNormSq η (γ t).2) :
    TauCeti.IsActionStationary n (fun _ ↦ snyderReducedLagrangian η β H) γ a b ↔
      ∀ t ∈ Set.uIoo a b,
        (∀ μ, (deriv γ t).1 μ = snyderPhaseBracket η β (coordY μ) H (γ t)) ∧
        (∀ μ, (deriv γ t).2 μ = snyderPhaseBracket η β (coordXi μ) H (γ t)) := by
  rw [snyderReduced_eq_poincareCartan hη β H, isActionStationary_poincareCartan_iff hn hn' hγ
    (fun _ _ μ ↦ (contDiff_coordXi μ).contDiffAt.of_le le_top)
    (fun t ht μ ↦ contDiffAt_snyderFormB η β μ (hdom t ht).ne') hH]
  refine forall₂_congr fun t ht ↦ ?_
  set q := γ t; set v := deriv γ t; set D := 1 + β ^ 2 * minkowskiNormSq η q.2
  have hD_ne : D ≠ 0 := (hdom t (Set.uIoo_subset_uIcc_self ht)).ne'
  have hP2_1 : minkowskiNormSq η q.2 = ∑ ρ, q.2 ρ * raiseVec η q.2 ρ := by
    rw [minkowskiNormSq_def, ← inner_raiseVec_right η q.2 q.2, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun ρ _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hD1 : D = 1 + β ^ 2 * ∑ ρ, q.2 ρ * raiseVec η q.2 ρ := by rw [← hP2_1]
  have hD2 : D = 1 + β ^ 2 * ∑ ρ, raiseVec η q.2 ρ * q.2 ρ := by
    rw [hD1]; congr 2; exact Finset.sum_congr rfl fun ρ _ ↦ mul_comm _ _
  have hel1 : (∀ ν, (∑ ρ, (partialY ν (coordXi ρ) q - partialY ρ (coordXi ν) q) * v.1 ρ) +
        (∑ ρ, (partialY ν (snyderFormB η β ρ) q - partialXi ρ (coordXi ν) q) * v.2 ρ) =
        partialY ν H q) ↔
      ∀ μ, v.2 μ = snyderPhaseBracket η β (coordXi μ) H q := by
    have hsimp : ∀ ν, ((∑ ρ, (partialY ν (coordXi ρ) q - partialY ρ (coordXi ν) q) * v.1 ρ) +
          (∑ ρ, (partialY ν (snyderFormB η β ρ) q - partialXi ρ (coordXi ν) q) * v.2 ρ) =
          partialY ν H q) ↔
        (∑ ρ, ((if ν = ρ then 1 else 0) - β ^ 2 * q.2 ν * raiseVec η q.2 ρ / D) * v.2 ρ) =
          -partialY ν H q := fun ν ↦ by
      simp only [partialY_coordXi, sub_self, zero_mul, Finset.sum_const_zero, zero_add,
        partialY_snyderFormB η β ν _ hD_ne, partialXi_coordXi]
      have hneg : (∑ ρ, (β ^ 2 * q.2 ν * raiseVec η q.2 ρ / D - (if ν = ρ then 1 else 0)) *
            v.2 ρ) =
          -(∑ ρ, ((if ν = ρ then 1 else 0) - β ^ 2 * q.2 ν * raiseVec η q.2 ρ / D) * v.2 ρ) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
      rw [hneg]; constructor <;> intro h <;> linarith
    simp_rw [hsimp]; rw [sherman_morrison_iff hD1 hD_ne]
    refine forall_congr' fun μ ↦ ?_
    rw [snyderPhaseBracket_coordXi_left]
    have hsum : (∑ ν, raiseVec η q.2 ν * -partialY ν H q) =
        -∑ ν, raiseVec η q.2 ν * partialY ν H q := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ν _ ↦ mul_neg _ _
    rw [hsum]; ring_nf
  have hel2 : (∀ μ, v.2 μ = snyderPhaseBracket η β (coordXi μ) H q) →
      ((∀ ν, (∑ ρ, (partialXi ν (coordXi ρ) q - partialY ρ (snyderFormB η β ν) q) * v.1 ρ) +
          (∑ ρ, (partialXi ν (snyderFormB η β ρ) q - partialXi ρ (snyderFormB η β ν) q) * v.2 ρ) =
          partialXi ν H q) ↔
        ∀ μ, v.1 μ = snyderPhaseBracket η β (coordY μ) H q) := by
    intro hp_eq
    set SY := ∑ α_i, raiseVec η q.2 α_i * partialY α_i H q
    set SX := ∑ α_i, q.1 α_i * partialY α_i H q
    set Z := ∑ α_i, q.2 α_i * q.1 α_i; set K := β ^ 2 * (SX + β ^ 2 * Z * SY) / D
    let C : ι → ℝ := fun ν ↦
      ∑ ρ, (β ^ 2 * (q.1 ν * raiseVec η q.2 ρ - q.1 ρ * raiseVec η q.2 ν) / D) * v.2 ρ
    have hsimp : ∀ ν, ((∑ ρ, (partialXi ν (coordXi ρ) q - partialY ρ (snyderFormB η β ν) q) *
            v.1 ρ) +
          (∑ ρ, (partialXi ν (snyderFormB η β ρ) q - partialXi ρ (snyderFormB η β ν) q) *
            v.2 ρ) = partialXi ν H q) ↔
        (∑ ρ, ((if ν = ρ then 1 else 0) - β ^ 2 * raiseVec η q.2 ν * q.2 ρ / D) * v.1 ρ) =
          partialXi ν H q - C ν := fun ν ↦ by
      simp only [partialXi_coordXi, partialY_snyderFormB η β _ ν hD_ne,
        partialXi_snyderFormB_sub hη β ν _ hD_ne]
      have h1 : (∑ ρ, ((if ρ = ν then 1 else 0) - β ^ 2 * q.2 ρ * raiseVec η q.2 ν / D) * v.1 ρ) =
          ∑ ρ, ((if ν = ρ then 1 else 0) - β ^ 2 * raiseVec η q.2 ν * q.2 ρ / D) * v.1 ρ :=
        Finset.sum_congr rfl fun ρ _ ↦ by simp only [eq_comm (a := ρ) (b := ν)]; ring
      rw [h1]; change _ + C ν = partialXi ν H q ↔ _; constructor <;> intro h <;> linarith
    simp_rw [hsimp]; rw [sherman_morrison_iff hD2 hD_ne]
    have hC : ∀ ν, C ν = -β ^ 2 * q.1 ν * SY + K * raiseVec η q.2 ν := fun ν ↦ by
      have hp_sub : ∀ ρ, v.2 ρ = -partialY ρ H q - β ^ 2 * q.2 ρ * SY := fun ρ ↦ by
        rw [hp_eq ρ, snyderPhaseBracket_coordXi_left]
      have hDC : D * C ν = β ^ 2 * ∑ ρ, (q.1 ν * raiseVec η q.2 ρ - q.1 ρ * raiseVec η q.2 ν) *
            (-partialY ρ H q - β ^ 2 * q.2 ρ * SY) := by
        simp only [C, hp_sub, Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ by field_simp
      have hexp : (∑ ρ, (q.1 ν * raiseVec η q.2 ρ - q.1 ρ * raiseVec η q.2 ν) *
            (-partialY ρ H q - β ^ 2 * q.2 ρ * SY)) =
          -q.1 ν * (∑ ρ, raiseVec η q.2 ρ * partialY ρ H q) +
            raiseVec η q.2 ν * (∑ ρ, q.1 ρ * partialY ρ H q) -
            β ^ 2 * q.1 ν * (∑ ρ, q.2 ρ * raiseVec η q.2 ρ) * SY +
            β ^ 2 * (∑ ρ, q.2 ρ * q.1 ρ) * raiseVec η q.2 ν * SY := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, sub_eq_add_neg,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ρ _ ↦ by ring
      change _ = -q.1 ν * SY + raiseVec η q.2 ν * SX -
        β ^ 2 * q.1 ν * (∑ ρ, q.2 ρ * raiseVec η q.2 ρ) * SY +
        β ^ 2 * Z * raiseVec η q.2 ν * SY at hexp
      have hDC2 : D * C ν =
          D * (-β ^ 2 * q.1 ν * SY) + β ^ 2 * (SX + β ^ 2 * Z * SY) * raiseVec η q.2 ν := by
        rw [hDC, hexp, hD1]; ring
      dsimp only [K]; field_simp; linarith
    have hsumC : (∑ ν, q.2 ν * C ν) =
        -β ^ 2 * Z * SY + K * ∑ ν, q.2 ν * raiseVec η q.2 ν := by
      have hZ : Z = ∑ ν, q.2 ν * q.1 ν := rfl
      conv_rhs => rw [hZ]
      simp only [hC, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun ν _ ↦ by ring
    refine forall_congr' fun μ ↦ ?_
    rw [snyderPhaseBracket_coordY_left]
    have hsub_sum : (∑ ν, q.2 ν * (partialXi ν H q - C ν)) =
        (∑ ν, q.2 ν * partialXi ν H q) - ∑ ν, q.2 ν * C ν := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have hbr_tail : (∑ ν, (q.1 μ * raiseVec η q.2 ν - q.1 ν * raiseVec η q.2 μ) * partialY ν H q) =
        q.1 μ * SY - raiseVec η q.2 μ * SX := by
      simp only [SY, SX, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hsub_sum, hsumC, hC μ, hbr_tail]
    have hcomb : -(-β ^ 2 * q.1 μ * SY + K * raiseVec η q.2 μ) -
          β ^ 2 * raiseVec η q.2 μ * (-β ^ 2 * Z * SY + K * ∑ ν, q.2 ν * raiseVec η q.2 ν) =
        β ^ 2 * (q.1 μ * SY - raiseVec η q.2 μ * SX) := by
      dsimp only [K]; rw [← hP2_1]; field_simp; dsimp only [D]; ring
    have hrhs_eq : partialXi μ H q - (-β ^ 2 * q.1 μ * SY + K * raiseVec η q.2 μ) +
          β ^ 2 * raiseVec η q.2 μ * ((∑ ν, q.2 ν * partialXi ν H q) -
            (-β ^ 2 * Z * SY + K * ∑ ν, q.2 ν * raiseVec η q.2 ν)) =
        partialXi μ H q + β ^ 2 * raiseVec η q.2 μ * (∑ ν, q.2 ν * partialXi ν H q) +
          β ^ 2 * (q.1 μ * SY - raiseVec η q.2 μ * SX) := by linarith [hcomb]
    rw [hrhs_eq]
  exact (and_congr_left' hel1).trans ((and_congr_right hel2).trans and_comm)

end SnyderDynamics

section SnyderFreeFall

variable {ι : Type*} [Fintype ι]

/-- Relativistic free-particle Hamiltonian `H(x, p) = (1 / 2) p^2` on `PhaseSpace ι`. -/
noncomputable def freeParticleHam (η : Matrix ι ι ℝ) (q : PhaseSpace ι) : ℝ :=
  (1 / 2 : ℝ) * minkowskiNormSq η q.2

theorem freeParticleHam_def (η : Matrix ι ι ℝ) :
    freeParticleHam η = fun q ↦ (1 / 2 : ℝ) * minkowskiNormSq η q.2 :=
  funext fun q ↦ by rw [freeParticleHam]

@[simp, grind =] theorem freeParticleHam_apply (η : Matrix ι ι ℝ) (q : PhaseSpace ι) :
    freeParticleHam η q = (1 / 2 : ℝ) * minkowskiNormSq η q.2 := by rw [freeParticleHam_def]

private theorem freeParticleHam_eq_invV (η : Matrix ι ι ℝ) : freeParticleHam η = invV η :=
  funext fun q ↦ by rw [freeParticleHam_apply, invV_eq_minkowskiNormSq]

/-- Smoothness of `freeParticleHam η` on `PhaseSpace ι`. -/
@[fun_prop] theorem contDiff_freeParticleHam (η : Matrix ι ι ℝ) :
    ContDiff ℝ ⊤ (freeParticleHam η) := by rw [freeParticleHam_eq_invV]; exact contDiff_invV_top η

private theorem canonicalBracket_sum_right {α : Type*} (F : PhaseSpace ι → ℝ) (s : Finset α)
    {G : α → PhaseSpace ι → ℝ} {w : PhaseSpace ι} (hG : ∀ a ∈ s, DifferentiableAt ℝ (G a) w) :
    canonicalBracket F (fun w' ↦ ∑ a ∈ s, G a w') w = ∑ a ∈ s, canonicalBracket F (G a) w := by
  classical
  simp only [canonicalBracket_eq_sum, partialY_finset_sum _ s hG, partialXi_finset_sum _ s hG,
    Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_comm

private theorem canonicalBracket_sum_left {α : Type*} (s : Finset α)
    {F : α → PhaseSpace ι → ℝ} (G : PhaseSpace ι → ℝ) {w : PhaseSpace ι}
    (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) w) :
    canonicalBracket (fun w' ↦ ∑ a ∈ s, F a w') G w = ∑ a ∈ s, canonicalBracket (F a) G w := by
  classical
  simp only [canonicalBracket_eq_sum, partialY_finset_sum _ s hF, partialXi_finset_sum _ s hF,
    Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_comm

private theorem canonicalBracket_freeParticleHam_pullback (η : Matrix ι ι ℝ)
    (F : PhaseSpace ι → ℝ) (x p : ι → PhaseSpace ι → ℝ) {w : PhaseSpace ι}
    (hp : ∀ ν, DifferentiableAt ℝ (p ν) w) :
    canonicalBracket F
      (fun w' ↦ freeParticleHam η
        (raiseVec η (WithLp.toLp 2 fun ν ↦ x ν w'), WithLp.toLp 2 fun ν ↦ p ν w')) w =
      (1 / 2 : ℝ) * ∑ α_i, ∑ ρ, η α_i ρ *
        (p α_i w * canonicalBracket F (p ρ) w + p ρ w * canonicalBracket F (p α_i) w) := by
  have hfun : (fun w' ↦ freeParticleHam η
      (raiseVec η (WithLp.toLp 2 fun ν ↦ x ν w'), WithLp.toLp 2 fun ν ↦ p ν w')) =
      fun w' ↦ (1 / 2 : ℝ) * ∑ α_i, ∑ ρ, η α_i ρ * (p α_i w' * p ρ w') := by
    ext w'; simp only [freeParticleHam_apply, minkowskiNormSq_def, minkowskiInner_def]
    congr 1; exact Finset.sum_congr rfl fun α_i _ ↦ Finset.sum_congr rfl fun ρ _ ↦ mul_assoc _ _ _
  have hd1 : ∀ α_i ∈ (Finset.univ : Finset ι),
      DifferentiableAt ℝ (fun w' ↦ ∑ ρ, η α_i ρ * (p α_i w' * p ρ w')) w :=
    fun α_i _ ↦ DifferentiableAt.fun_sum fun ρ _ ↦ ((hp α_i).fun_mul (hp ρ)).const_mul (η α_i ρ)
  have hd2 : ∀ α_i, ∀ ρ ∈ (Finset.univ : Finset ι),
      DifferentiableAt ℝ (fun w' ↦ η α_i ρ * (p α_i w' * p ρ w')) w :=
    fun α_i ρ _ ↦ ((hp α_i).fun_mul (hp ρ)).const_mul (η α_i ρ)
  rw [hfun, canonicalBracket_const_mul_right, canonicalBracket_sum_right F Finset.univ hd1]
  congr 1; refine Finset.sum_congr rfl fun α_i _ ↦ ?_
  rw [canonicalBracket_sum_right F Finset.univ (hd2 α_i)]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [canonicalBracket_const_mul_right, canonicalBracket_leibniz F (hp α_i) (hp ρ)]

/-- Under any canonical realization `(x, p)` of `IsSnyderBrackets η β`, the pulled-back
free-particle Hamiltonian commutes with every momentum component `p_μ`. -/
theorem IsSnyderBrackets.canonicalBracket_p_freeParticleHam {η : Matrix ι ι ℝ} {β : ℝ}
    {x p : ι → PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hs : IsSnyderBrackets η β x p w) (hp : ∀ ν, DifferentiableAt ℝ (p ν) w) (μ : ι) :
    canonicalBracket (p μ)
      (fun w' ↦ freeParticleHam η
        (raiseVec η (WithLp.toLp 2 fun ν ↦ x ν w'), WithLp.toLp 2 fun ν ↦ p ν w')) w = 0 := by
  rw [canonicalBracket_freeParticleHam_pullback η (p μ) x p hp]; simp [hs.pp]

/-- Straight-line free-fall trajectory `τ ↦ (x₀ + τ • ((1 + β^2 p₀^2) • p₀^μ), p₀)`. -/
noncomputable def snyderStraightLine (η : Matrix ι ι ℝ) (β : ℝ)
    (x₀ p₀ : EuclideanSpace ℝ ι) (τ : ℝ) : PhaseSpace ι :=
  (x₀ + τ • ((1 + β ^ 2 * minkowskiNormSq η p₀) • raiseVec η p₀), p₀)

theorem snyderStraightLine_def (η : Matrix ι ι ℝ) (β : ℝ) (x₀ p₀ : EuclideanSpace ℝ ι) :
    snyderStraightLine η β x₀ p₀ = fun τ ↦
      (x₀ + τ • ((1 + β ^ 2 * minkowskiNormSq η p₀) • raiseVec η p₀), p₀) :=
  funext fun τ ↦ by rw [snyderStraightLine]

@[simp, grind =] theorem snyderStraightLine_fst (η : Matrix ι ι ℝ) (β : ℝ)
    (x₀ p₀ : EuclideanSpace ℝ ι) (τ : ℝ) :
    (snyderStraightLine η β x₀ p₀ τ).1 =
      x₀ + τ • ((1 + β ^ 2 * minkowskiNormSq η p₀) • raiseVec η p₀) := by
  rw [snyderStraightLine_def]

@[simp, grind =] theorem snyderStraightLine_snd (η : Matrix ι ι ℝ) (β : ℝ)
    (x₀ p₀ : EuclideanSpace ℝ ι) (τ : ℝ) :
    (snyderStraightLine η β x₀ p₀ τ).2 = p₀ := by rw [snyderStraightLine_def]

private theorem eq_const_of_deriv_eq_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hfd : ∀ t ∈ Set.Ioo a b, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc a b, f t = f a := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hat
      (hfc.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ (hfd s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩).differentiableAt.differentiableWithinAt)
    rw [(hfd c ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩).deriv] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hat.ne')]

private theorem hasDerivAt_snyderStraightLine (η : Matrix ι ι ℝ) (β : ℝ)
    (x₀ p₀ : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (snyderStraightLine η β x₀ p₀)
      ((1 + β ^ 2 * minkowskiNormSq η p₀) • raiseVec η p₀, 0) t := by
  rw [snyderStraightLine_def]
  set v₀ : EuclideanSpace ℝ ι := (1 + β ^ 2 * minkowskiNormSq η p₀) • raiseVec η p₀
  exact (((hasDerivAt_const t x₀).fun_add ((hasDerivAt_id t).smul_const v₀)).congr_deriv
    (by simp)).prodMk (hasDerivAt_const t p₀)

/-- Characterization of all solutions to the Snyder free-fall ODE system
`ẋ^μ(t) = (1 + β^2 p(t)^2) p^μ(t)`, `ṗ_μ(t) = 0` on `[a, b]` as straight-line trajectories
`snyderStraightLine η β x₀ p₀` with constant momentum `p₀`. -/
theorem snyder_freeFall_solution_iff (η : Matrix ι ι ℝ) (β : ℝ) {γ : ℝ → PhaseSpace ι} {a b : ℝ}
    (hγc : ContinuousOn γ (Set.Icc a b)) (hγd : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ γ t) :
    (∀ t ∈ Set.Ioo a b,
      (∀ μ, (deriv γ t).1 μ =
        (1 + β ^ 2 * minkowskiNormSq η (γ t).2) * raiseVec η (γ t).2 μ) ∧
      (∀ μ, (deriv γ t).2 μ = 0)) ↔
    ∃ x₀ p₀ : EuclideanSpace ℝ ι,
      ∀ t ∈ Set.Icc a b, γ t = snyderStraightLine η β x₀ p₀ t := by
  let proj1 : ι → PhaseSpace ι →L[ℝ] ℝ := fun μ ↦ (EuclideanSpace.proj μ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
  let proj2 : ι → PhaseSpace ι →L[ℝ] ℝ := fun μ ↦ (EuclideanSpace.proj μ).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
  constructor
  · intro hode
    set p₀ : EuclideanSpace ℝ ι := (γ a).2
    set v₀ : EuclideanSpace ℝ ι := (1 + β ^ 2 * minkowskiNormSq η p₀) • raiseVec η p₀
    set x₀ : EuclideanSpace ℝ ι := (γ a).1 - a • v₀
    have hp_const : ∀ t ∈ Set.Icc a b, (γ t).2 = p₀ := fun t ht ↦ by
      ext μ; exact eq_const_of_deriv_eq_zero_on_Icc ((proj2 μ).continuous.comp_continuousOn hγc)
        (fun s hs ↦ ((proj2 μ).hasFDerivAt.comp_hasDerivAt s (hγd s hs).hasDerivAt).congr_deriv
          ((hode s hs).2 μ)) t ht
    refine ⟨x₀, p₀, fun t ht ↦ Prod.ext ?_ ?_⟩
    · ext μ
      have hlin := eq_const_of_deriv_eq_zero_on_Icc (f := fun s ↦ (γ s).1 μ - s * v₀ μ)
        (((proj1 μ).continuous.comp_continuousOn hγc).sub
          (continuousOn_id.mul continuousOn_const))
        (fun s hs ↦ by
          have hd1 : HasDerivAt (fun r ↦ (γ r).1 μ) ((deriv γ s).1 μ) s :=
            (proj1 μ).hasFDerivAt.comp_hasDerivAt s (hγd s hs).hasDerivAt
          have hd2 : HasDerivAt (fun r : ℝ ↦ r * v₀ μ) (v₀ μ) s :=
            ((hasDerivAt_id s).mul_const (v₀ μ)).congr_deriv (one_mul (v₀ μ))
          have hval : (deriv γ s).1 μ = v₀ μ := by
            rw [(hode s hs).1 μ, hp_const s (Set.Ioo_subset_Icc_self hs)]; simp [v₀]
          exact (hd1.fun_sub hd2).congr_deriv (by rw [hval, sub_self])) t ht
      simp only [snyderStraightLine_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x₀,
        PiLp.sub_apply]
      change (γ t).1 μ = ((γ a).1 μ - a * v₀ μ) + t * v₀ μ; linarith
    · rw [hp_const t ht, snyderStraightLine_snd]
  · rintro ⟨x₀, p₀, hγ_eq⟩ t ht
    have hev : γ =ᶠ[nhds t] snyderStraightLine η β x₀ p₀ :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        hγ_eq s (Set.Ioo_subset_Icc_self hs)
    have hderiv : deriv γ t = ((1 + β ^ 2 * minkowskiNormSq η p₀) • raiseVec η p₀, 0) :=
      ((hasDerivAt_snyderStraightLine η β x₀ p₀ t).congr_of_eventuallyEq hev).deriv
    have hp_t : (γ t).2 = p₀ := by
      rw [hγ_eq t (Set.Ioo_subset_Icc_self ht), snyderStraightLine_snd]
    rw [hderiv, hp_t]; exact ⟨fun μ ↦ by simp [smul_eq_mul], fun _ ↦ rfl⟩

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Vanishing position partial derivative `∂H/∂x^μ = 0` of `freeParticleHam η`. -/
@[simp] theorem partialY_freeParticleHam (η : Matrix ι ι ℝ) (μ : ι) (q : PhaseSpace ι) :
    partialY μ (freeParticleHam η) q = 0 := by rw [freeParticleHam_eq_invV, partialY_invV]

/-- Momentum partial derivative `∂H/∂p_μ = p^μ` of `freeParticleHam η`. -/
@[simp] theorem partialXi_freeParticleHam (hη : IsMinkowskiMetric η) (μ : ι) (q : PhaseSpace ι) :
    partialXi μ (freeParticleHam η) q = raiseVec η q.2 μ := by
  rw [freeParticleHam_eq_invV, partialXi_invV hη, coordXiCon_apply]

/-- Free-fall position bracket `{x^μ, H}_Sn = (1 + β^2 p^2) p^μ` in `snyderPhaseBracket`. -/
theorem snyderPhaseBracket_coordY_freeParticleHam (hη : IsMinkowskiMetric η) (β : ℝ) (μ : ι)
    (q : PhaseSpace ι) :
    snyderPhaseBracket η β (coordY μ) (freeParticleHam η) q =
      (1 + β ^ 2 * minkowskiNormSq η q.2) * raiseVec η q.2 μ := by
  rw [snyderPhaseBracket_coordY_left]
  simp only [partialXi_freeParticleHam hη, partialY_freeParticleHam, mul_zero,
    Finset.sum_const_zero, add_zero]
  have hp2 : (∑ ν, q.2 ν * raiseVec η q.2 ν) = minkowskiNormSq η q.2 := by
    rw [minkowskiNormSq_def, ← inner_raiseVec_right η q.2 q.2, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun ν _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hp2]; ring

/-- Free-fall momentum bracket `{p_μ, H}_Sn = 0` in `snyderPhaseBracket`. -/
theorem snyderPhaseBracket_coordXi_freeParticleHam (η : Matrix ι ι ℝ) (β : ℝ) (μ : ι)
    (q : PhaseSpace ι) :
    snyderPhaseBracket η β (coordXi μ) (freeParticleHam η) q = 0 := by
  rw [snyderPhaseBracket_coordXi_left]; simp

/-- Under any canonical realization `(x, p)` of `IsSnyderBrackets η β`, the contravariant
position bracket with the pulled-back free-particle Hamiltonian equals `(1 + β^2 p^2) p^μ`. -/
theorem IsSnyderBrackets.canonicalBracket_xCon_freeParticleHam (hη : IsMinkowskiMetric η)
    {β : ℝ} {x p : ι → PhaseSpace ι → ℝ} {w : PhaseSpace ι}
    (hs : IsSnyderBrackets η β x p w)
    (hx : ∀ ν, DifferentiableAt ℝ (x ν) w) (hp : ∀ ν, DifferentiableAt ℝ (p ν) w) (μ : ι) :
    canonicalBracket (fun w' ↦ raiseVec η (WithLp.toLp 2 fun ν ↦ x ν w') μ)
      (fun w' ↦ freeParticleHam η
        (raiseVec η (WithLp.toLp 2 fun ν ↦ x ν w'), WithLp.toLp 2 fun ν ↦ p ν w')) w =
      (1 + β ^ 2 * minkowskiNormSq η (WithLp.toLp 2 fun ν ↦ p ν w)) *
        raiseVec η (WithLp.toLp 2 fun ν ↦ p ν w) μ := by
  let Hpb : PhaseSpace ι → ℝ := fun w' ↦
    freeParticleHam η (raiseVec η (WithLp.toLp 2 fun ν ↦ x ν w'), WithLp.toLp 2 fun ν ↦ p ν w')
  let pVec : EuclideanSpace ℝ ι := WithLp.toLp 2 fun ν ↦ p ν w
  have hcov : ∀ ν, canonicalBracket (x ν) Hpb w =
      (1 + β ^ 2 * minkowskiNormSq η pVec) * pVec ν := fun ν ↦ by
    rw [canonicalBracket_freeParticleHam_pullback η (x ν) x p hp]; simp_rw [hs.xp]
    set T := ∑ α_i, (η ν α_i + β ^ 2 * p ν w * p α_i w) * ∑ ρ, η α_i ρ * p ρ w
    have h1 : (∑ α_i, ∑ ρ, η α_i ρ * p α_i w * (η ν ρ + β ^ 2 * p ν w * p ρ w)) = T := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α_i _ ↦ ?_
      rw [hη.apply_symm α_i ρ]; ring
    have h2 : (∑ α_i, ∑ ρ, η α_i ρ * p ρ w * (η ν α_i + β ^ 2 * p ν w * p α_i w)) = T := by
      refine Finset.sum_congr rfl fun α_i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ by ring
    have hs0 : (∑ α_i, ∑ ρ, η α_i ρ *
        (p α_i w * (η ν ρ + β ^ 2 * p ν w * p ρ w) +
          p ρ w * (η ν α_i + β ^ 2 * p ν w * p α_i w))) =
        (∑ α_i, ∑ ρ, η α_i ρ * p α_i w * (η ν ρ + β ^ 2 * p ν w * p ρ w)) +
          ∑ α_i, ∑ ρ, η α_i ρ * p ρ w * (η ν α_i + β ^ 2 * p ν w * p α_i w) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α_i _ ↦ Finset.sum_congr rfl fun ρ _ ↦ by ring
    have hT : T = (1 + β ^ 2 * minkowskiNormSq η pVec) * pVec ν := by
      have hraise : ∀ α_i, (∑ ρ, η α_i ρ * p ρ w) = raiseVec η pVec α_i :=
        fun α_i ↦ by rw [raiseVec_apply]
      change (∑ α_i, (η ν α_i + β ^ 2 * p ν w * p α_i w) * ∑ ρ, η α_i ρ * p ρ w) = _
      simp_rw [hraise, add_mul, Finset.sum_add_distrib]
      have hlow : (∑ α_i, η ν α_i * raiseVec η pVec α_i) = pVec ν := by
        rw [← lowerVec_apply, lowerVec_raiseVec_apply hη]
      have hnorm : (∑ α_i, β ^ 2 * p ν w * p α_i w * raiseVec η pVec α_i) =
          β ^ 2 * pVec ν * minkowskiNormSq η pVec := by
        have hm : minkowskiNormSq η pVec = ∑ α_i, p α_i w * raiseVec η pVec α_i := by
          rw [minkowskiNormSq_def, ← inner_raiseVec_right η pVec pVec, PiLp.inner_apply]
          exact Finset.sum_congr rfl fun α_i _ ↦ by simp [pVec, RCLike.inner_apply, mul_comm]
        rw [hm, Finset.mul_sum]; exact Finset.sum_congr rfl fun α_i _ ↦ by dsimp [pVec]; ring
      rw [hlow, hnorm]; ring
    rw [hs0, h1, h2, hT]; ring
  have hfn : (fun w' ↦ raiseVec η (WithLp.toLp 2 fun ν ↦ x ν w') μ) =
      fun w' ↦ ∑ ν, η μ ν * x ν w' := funext fun w' ↦ by rw [raiseVec_apply]
  have hd : ∀ ν ∈ (Finset.univ : Finset ι), DifferentiableAt ℝ (fun w' ↦ η μ ν * x ν w') w :=
    fun ν _ ↦ (hx ν).const_mul (η μ ν)
  change canonicalBracket _ Hpb w = _
  rw [hfn, canonicalBracket_sum_left Finset.univ Hpb hd]
  simp_rw [canonicalBracket_const_mul_left, hcov]
  change (∑ ν, η μ ν * ((1 + β ^ 2 * minkowskiNormSq η pVec) * pVec ν)) =
    (1 + β ^ 2 * minkowskiNormSq η pVec) * raiseVec η pVec μ
  rw [raiseVec_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Every straight-line free-fall trajectory `snyderStraightLine η β x₀ p₀` with
`0 < 1 + β^2 p₀^2` is a `C^∞` stationary path of
`snyderReducedLagrangian η β (freeParticleHam η)`. -/
theorem isActionStationary_snyderStraightLine (hη : IsMinkowskiMetric η) (β : ℝ)
    (x₀ p₀ : EuclideanSpace ℝ ι) (hp₀ : 0 < 1 + β ^ 2 * minkowskiNormSq η p₀) (a b : ℝ) :
    TauCeti.IsActionStationary ∞ (fun _ ↦ snyderReducedLagrangian η β (freeParticleHam η))
      (snyderStraightLine η β x₀ p₀) a b := by
  have hγ_smooth : ContDiff ℝ ⊤ (snyderStraightLine η β x₀ p₀) := by
    rw [snyderStraightLine_def]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const
  rw [isActionStationary_snyderReducedLagrangian_iff hη β (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
    le_rfl (fun _ _ ↦ hγ_smooth.contDiffAt.of_le le_top)
    (fun _ _ ↦ (contDiff_freeParticleHam η).contDiffAt.of_le le_top)
    (fun t _ ↦ by rw [snyderStraightLine_snd]; exact hp₀)]
  intro t _; rw [(hasDerivAt_snyderStraightLine η β x₀ p₀ t).deriv]
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [snyderPhaseBracket_coordY_freeParticleHam hη]; simp [smul_eq_mul]
  · rw [snyderPhaseBracket_coordXi_freeParticleHam]; rfl

end SnyderFreeFall

end Papers.arxiv_2509_09568
end
