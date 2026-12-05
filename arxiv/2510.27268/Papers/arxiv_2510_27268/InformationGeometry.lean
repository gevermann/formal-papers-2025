module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27268.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Bregman Divergences and Fisher-Riemannian Geometry on Flux and Force Fibers

This module formalizes the fiberwise Bregman divergences, Legendre anti-isometry, Fisher-Riemannian
Hessian metric identities, Legendre metric isometry, and second- and third-order Bregman-Fisher
Taylor asymptotics for `arXiv:2510.27268v2` under standard Lean axioms:

- **Bregman divergences (Section 3.1)**: explicit formulas (`fluxBregman_eq`, `forceBregman_eq`),
  nonnegativity and definiteness, asymmetry witness (`exists_fluxBregman_asymm`), Legendre
  anti-isometry (`fluxBregman_eq_forceBregman`, `forceBregman_eq_fluxBregman`), and mixed Bregman
  Young-Fenchel gap identities (`mixedBregman_forceMap_eq_fluxBregman`, `mixedBregman_nonneg`,
  `mixedBregman_eq_zero_iff`).
- **Fisher-Riemannian geometry (Section 3.2)**: Hessian equality with the rate function and
  dissipation rate (`hessianMetricBilin_dissipationRate`, `hessianMetricBilin_mixedBregman`),
  Legendre Hessian inversion and metric isometry (`hasFDerivAt_forceMap`,
  `fluxMetricForm_map_eq_forceMetricForm`, `forceMetricForm_symm_eq_fluxMetricForm`), and second-
  and third-order Bregman-Fisher Taylor asymptotics
  (`fluxBregman_sub_half_fluxMetricNormSq_isLittleO`,
  `fluxBregman_sub_half_fluxMetricNormSq_isBigO`).

## Main declarations

- `Papers.«arxiv-2510.27268».fluxBregman_eq`, `Papers.«arxiv-2510.27268».forceBregman_eq`
- `Papers.«arxiv-2510.27268».exists_fluxBregman_asymm`
- `Papers.«arxiv-2510.27268».IsDissipationPotential.fluxBregman_eq_forceBregman`,
  `Papers.«arxiv-2510.27268».IsDissipationPotential.mixedBregman_forceMap_eq_fluxBregman`
- `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.hessianMetricBilin_dissipationRate`,
  `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.hessianMetricBilin_mixedBregman`
- `Papers.«arxiv-2510.27268».IsDissipationPotential.hasFDerivAt_forceMap`,
  `Papers.«arxiv-2510.27268».IsDissipationPotential.fluxMetricForm_map_eq_forceMetricForm`
- `Papers.«arxiv-2510.27268».fluxBregman_sub_half_fluxMetricNormSq_isLittleO`,
  `Papers.«arxiv-2510.27268».fluxBregman_sub_half_fluxMetricNormSq_isBigO`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Sections 3.1--3.2 (Bregman divergences and
  Fisher-Riemannian metric structure).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Asymptotics Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 4. Section 3.1: Bregman Divergences and the Information-Geometric EDP -/

section BregmanIdentities

section Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Explicit flux-space Bregman formula `D^J[j ‖ j'] = Ψ(j) - Ψ(j') - ⟪j - j', D_j Ψ(j')⟫`. -/
theorem fluxBregman_eq (φ : E → ℝ) (j j' : E) :
    fluxBregman φ j j' = legendreDual φ j - legendreDual φ j' - ⟪j - j', forceMap φ j'⟫_ℝ := by
  rw [fluxBregman_def, TauCeti.Manifold.duallyFlatDivergence_def,
    TauCeti.Manifold.hessianDualPotential_def, TauCeti.Manifold.hessianDualCoord_def,
    ← forceMap_apply, inner_sub_left]
  ring

/-- Explicit force-space Bregman formula `D^F[f ‖ f'] = Ψ*(f) - Ψ*(f') - ⟪D_f Ψ*(f'), f - f'⟫`. -/
theorem forceBregman_eq (φ : E → ℝ) (f f' : E) :
    forceBregman φ f f' = φ f - φ f' - ⟪fluxMap φ f', f - f'⟫_ℝ := by
  rw [forceBregman_def, TauCeti.Manifold.duallyFlatDivergence_def,
    TauCeti.Manifold.hessianDualPotential_def, TauCeti.Manifold.hessianDualCoord_def,
    ← fluxMap_apply, real_inner_comm (fluxMap φ f') f', real_inner_comm (fluxMap φ f') f,
    inner_sub_right]
  ring

@[simp, grind =]
theorem fluxBregman_self (φ : E → ℝ) (j : E) : fluxBregman φ j j = 0 := by
  rw [fluxBregman_def, TauCeti.Manifold.duallyFlatDivergence_self]

@[simp, grind =]
theorem forceBregman_self (φ : E → ℝ) (f : E) : forceBregman φ f f = 0 := by
  rw [forceBregman_def, TauCeti.Manifold.duallyFlatDivergence_self]

/-- Symmetrized flux Bregman pairing `D^{J, sym}[j ‖ j'] = (1/2) * ⟪j - j', D_j Ψ(j) - D_j Ψ(j')⟫`.
-/
theorem symmFluxBregman_eq (φ : E → ℝ) (j j' : E) :
    symmFluxBregman φ j j' = (1 / 2 : ℝ) * ⟪j - j', forceMap φ j - forceMap φ j'⟫_ℝ := by
  rw [symmFluxBregman_def, fluxBregman_def, fluxBregman_def, add_comm,
    TauCeti.Manifold.duallyFlatDivergence_add_symm, TauCeti.Manifold.hessianDualCoord_def,
    TauCeti.Manifold.hessianDualCoord_def, ← forceMap_apply, ← forceMap_apply,
    ← neg_sub j j', ← neg_sub (forceMap φ j) (forceMap φ j'), inner_neg_left, inner_neg_right,
    neg_neg]

end Complete


namespace IsDissipationPotential

section Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Nonnegativity `0 ≤ D^F[f ‖ f']` of the force Bregman divergence. -/
theorem forceBregman_nonneg {φ : E → ℝ} (hφ : IsDissipationPotential φ) (f f' : E) :
    0 ≤ forceBregman φ f f' := by
  rw [forceBregman_def]
  exact TauCeti.Manifold.duallyFlatDivergence_nonneg hφ.strictConvex.convexOn
    (mem_univ f') (mem_univ f) (hφ.differentiable f')

/-- Definiteness `D^F[f ‖ f'] = 0 ↔ f = f'` of the force Bregman divergence. -/
theorem forceBregman_eq_zero_iff {φ : E → ℝ} (hφ : IsDissipationPotential φ) (f f' : E) :
    forceBregman φ f f' = 0 ↔ f = f' := by
  rw [forceBregman_def]
  exact (TauCeti.Manifold.duallyFlatDivergence_eq_zero_iff hφ.strictConvex
    (mem_univ f') (mem_univ f) (hφ.differentiable f')).trans eq_comm

/-- Reference-origin specialization `D^F[f ‖ 0] = Ψ*(f)`. -/
@[simp]
theorem forceBregman_zero_right {φ : E → ℝ} (hφ : IsDissipationPotential φ) (f : E) :
    forceBregman φ f 0 = φ f := by
  rw [forceBregman_eq, hφ.map_zero, hφ.fluxMap_zero, inner_zero_left, sub_zero, sub_zero]

end Complete

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Nonnegativity `0 ≤ D^J[j ‖ j']` of the flux Bregman divergence. -/
theorem fluxBregman_nonneg {φ : E → ℝ} (hφ : IsDissipationPotential φ) (j j' : E) :
    0 ≤ fluxBregman φ j j' := by
  rw [fluxBregman_def]
  exact TauCeti.Manifold.duallyFlatDivergence_nonneg hφ.strictConvexOn_legendreDual.convexOn
    (mem_univ j') (mem_univ j) (hφ.differentiable_legendreDual j')

/-- Definiteness `D^J[j ‖ j'] = 0 ↔ j = j'` of the flux Bregman divergence. -/
theorem fluxBregman_eq_zero_iff {φ : E → ℝ} (hφ : IsDissipationPotential φ) (j j' : E) :
    fluxBregman φ j j' = 0 ↔ j = j' := by
  rw [fluxBregman_def]
  exact (TauCeti.Manifold.duallyFlatDivergence_eq_zero_iff hφ.strictConvexOn_legendreDual
    (mem_univ j') (mem_univ j) (hφ.differentiable_legendreDual j')).trans eq_comm

/-- Reference-origin specialization `D^J[j ‖ 0] = Ψ(j)`. -/
@[simp]
theorem fluxBregman_zero_right {φ : E → ℝ} (hφ : IsDissipationPotential φ) (j : E) :
    fluxBregman φ j 0 = legendreDual φ j := by
  rw [fluxBregman_eq, hφ.legendreDual_zero, hφ.forceMap_zero, inner_zero_right, sub_zero, sub_zero]

/-- **Bregman Legendre anti-isometry**: `D^J[j ‖ j'] = D^F[D_j Ψ(j') ‖ D_j Ψ(j)]`. -/
theorem fluxBregman_eq_forceBregman {φ : E → ℝ} (hφ : IsDissipationPotential φ) (j j' : E) :
    fluxBregman φ j j' = forceBregman φ (forceMap φ j') (forceMap φ j) := by
  rw [fluxBregman_eq, forceBregman_eq, hφ.fluxMap_forceMap j, hφ.legendreDual_eq_inner_sub j,
    hφ.legendreDual_eq_inner_sub j', inner_sub_left, inner_sub_right]
  ring

/-- **Dual Bregman Legendre anti-isometry**: `D^F[f ‖ f'] = D^J[D_f Ψ*(f') ‖ D_f Ψ*(f)]`. -/
theorem forceBregman_eq_fluxBregman {φ : E → ℝ} (hφ : IsDissipationPotential φ) (f f' : E) :
    forceBregman φ f f' = fluxBregman φ (fluxMap φ f') (fluxMap φ f) := by
  rw [hφ.fluxBregman_eq_forceBregman, hφ.forceMap_fluxMap, hφ.forceMap_fluxMap]

/-- **Mixed Bregman representation**: `D[j ‖ D_j Ψ(j')] = D^J[j ‖ j']`. -/
theorem mixedBregman_forceMap_eq_fluxBregman {φ : E → ℝ} (hφ : IsDissipationPotential φ)
    (j j' : E) :
    mixedBregman φ j (forceMap φ j') = fluxBregman φ j j' := by
  rw [mixedBregman_apply, fluxBregman_eq, inner_sub_left]
  linarith [hφ.legendreDual_eq_inner_sub j']

/-- **Mixed Bregman dual representation**: `D[D_f Ψ*(f') ‖ f] = D^F[f ‖ f']`. -/
theorem mixedBregman_fluxMap_eq_forceBregman {φ : E → ℝ} (hφ : IsDissipationPotential φ)
    (f f' : E) :
    mixedBregman φ (fluxMap φ f') f = forceBregman φ f f' := by
  rw [mixedBregman_apply, forceBregman_eq, hφ.legendreDual_fluxMap f', inner_sub_right]
  ring

/-- Conversion of `mixedBregman` to `fluxBregman`: `D[j ‖ f'] = D^J[j ‖ D_f Ψ*(f')]`. -/
theorem mixedBregman_eq_fluxBregman {φ : E → ℝ} (hφ : IsDissipationPotential φ) (j f' : E) :
    mixedBregman φ j f' = fluxBregman φ j (fluxMap φ f') := by
  rw [← hφ.mixedBregman_forceMap_eq_fluxBregman, hφ.forceMap_fluxMap]

/-- Nonnegativity `0 ≤ D[j ‖ f']` of the mixed Bregman divergence. -/
theorem mixedBregman_nonneg {φ : E → ℝ} (hφ : IsDissipationPotential φ) (j f' : E) :
    0 ≤ mixedBregman φ j f' := by
  rw [hφ.mixedBregman_eq_fluxBregman]
  exact hφ.fluxBregman_nonneg j (fluxMap φ f')

/-- Definiteness `D[j ‖ f'] = 0 ↔ j = D_f Ψ*(f')` of the mixed Bregman divergence. -/
theorem mixedBregman_eq_zero_iff {φ : E → ℝ} (hφ : IsDissipationPotential φ) (j f' : E) :
    mixedBregman φ j f' = 0 ↔ j = fluxMap φ f' := by
  rw [hφ.mixedBregman_eq_fluxBregman]
  exact hφ.fluxBregman_eq_zero_iff j (fluxMap φ f')


end FiniteDim

end IsDissipationPotential


/-- Non-Onsager asymmetry witness: there exists a smooth 1D dissipation potential `φ` whose flux
Bregman divergence is asymmetric (`D^J[j ‖ j'] ≠ D^J[j' ‖ j]`). -/
theorem exists_fluxBregman_asymm :
    ∃ φ : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsDissipationPotential φ ∧ ∃ j j' : EuclideanSpace ℝ (Fin 1),
        fluxBregman φ j j' ≠ fluxBregman φ j' j := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let φ0 := onsagerPotential (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
  have hφ0 : IsDissipationPotential φ0 :=
    isDissipationPotential_onsagerPotential (fun _ _ ↦ rfl) fun μ hμ ↦
      (inner_self_ne_zero.mpr hμ).lt_of_le' real_inner_self_nonneg
  let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun f ↦ (1 / 4 : ℝ) * (f 0) ^ 4
  have hq_conv : ConvexOn ℝ Set.univ q := by
    refine ⟨convex_univ, fun f₁ _ f₂ _ a b ha hb hab ↦ ?_⟩
    set x := f₁ 0; set y := f₂ 0
    have hb' : b = 1 - a := by linarith
    have h1 : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        rw [hb']; ring
      have hnn : 0 ≤ a * b * (x - y) ^ 2 := by positivity
      linarith
    have h2 : (a * x ^ 2 + b * y ^ 2) ^ 2 ≤ a * x ^ 4 + b * y ^ 4 := by
      have hid : a * x ^ 4 + b * y ^ 4 - (a * x ^ 2 + b * y ^ 2) ^ 2 =
          a * b * (x ^ 2 - y ^ 2) ^ 2 := by rw [hb']; ring
      have hnn : 0 ≤ a * b * (x ^ 2 - y ^ 2) ^ 2 := by positivity
      linarith
    change (1 / 4 : ℝ) * (a * x + b * y) ^ 4 ≤ a * ((1 / 4 : ℝ) * x ^ 4) + b * ((1 / 4 : ℝ) * y ^ 4)
    nlinarith [sq_nonneg (a * x + b * y), show 0 ≤ a * x ^ 2 + b * y ^ 2 by positivity]
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun f ↦ φ0 f + q f
  have hφ_eval : ∀ f : EuclideanSpace ℝ (Fin 1),
      φ f = (1 / 2 : ℝ) * (f 0) ^ 2 + (1 / 4 : ℝ) * (f 0) ^ 4 := fun f ↦ by
    simp only [φ, φ0, q, onsagerPotential_apply, ContinuousLinearMap.id_apply, PiLp.inner_apply,
      Fin.sum_univ_one, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hφ_diss : IsDissipationPotential φ :=
    { strictConvex := hφ0.strictConvex.add_convexOn hq_conv
      oneCoercive := isOneCoercive_iff.mpr fun c ↦ by
        obtain ⟨R, hR⟩ := isOneCoercive_iff.mp hφ0.oneCoercive c
        exact ⟨R, fun f hf ↦ le_trans (hR f hf) (le_add_of_nonneg_right (by positivity))⟩
      even := fun f ↦ by dsimp [φ, q]; rw [hφ0.even f]; ring
      map_zero := by simp [φ, q, hφ0.map_zero]
      contDiff_one := hφ0.contDiff_one.add (contDiff_const.mul ((proj0.contDiff).pow 4)) }
  let f₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hf₁_0 : f₁ 0 = 1 := rfl
  have hflux_f₁ : fluxMap φ f₁ = WithLp.toLp 2 ![2] := by
    rw [fluxMap_apply]
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds f₁ (lt_min (div_pos hε four_pos) zero_lt_one)] with f hf
    rw [Metric.mem_ball, dist_eq_norm] at hf
    set u := f 0 - 1
    have hnorm : ‖f - f₁‖ = |u| := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq_eq_abs, PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hf₁_0]
    have hu_lt1 : |u| < 1 := hnorm ▸ lt_of_lt_of_le hf (min_le_right _ _)
    have hu_ltε : |u| < ε / 4 := hnorm ▸ lt_of_lt_of_le hf (min_le_left _ _)
    have hid : φ f - φ f₁ - ⟪WithLp.toLp 2 ![2], f - f₁⟫_ℝ =
        u ^ 2 * ((1 + u / 2) ^ 2 + 1) := by
      have hin : ⟪WithLp.toLp 2 ![2], f - f₁⟫_ℝ = 2 * u := by
        simp only [PiLp.inner_apply, PiLp.sub_apply, Fin.sum_univ_one, RCLike.inner_apply,
          RCLike.conj_to_real, hf₁_0]
        change (f 0 - 1) * 2 = 2 * u
        ring
      have hfx : f 0 = 1 + u := by simp [u]
      rw [hφ_eval f, hφ_eval f₁, hf₁_0, hin, hfx]
      ring
    have hpos_rhs : 0 ≤ u ^ 2 * ((1 + u / 2) ^ 2 + 1) := by positivity
    have hbd4 : (1 + u / 2) ^ 2 + 1 ≤ 4 := by
      rw [abs_lt] at hu_lt1
      nlinarith
    rw [hid, Real.norm_eq_abs, abs_of_nonneg hpos_rhs, hnorm]
    have hsq_abs : u ^ 2 = |u| * |u| := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg u]
  refine ⟨φ, hφ_diss, fluxMap φ 0, fluxMap φ f₁, ?_⟩
  rw [← hφ_diss.forceBregman_eq_fluxBregman f₁ 0, ← hφ_diss.forceBregman_eq_fluxBregman 0 f₁,
    hφ_diss.forceBregman_zero_right, forceBregman_eq, hφ_diss.map_zero, hflux_f₁]
  have hφ_f₁ : φ f₁ = 3 / 4 := by rw [hφ_eval f₁, hf₁_0]; norm_num
  have hinner : ⟪WithLp.toLp 2 ![2], (0 : EuclideanSpace ℝ (Fin 1)) - f₁⟫_ℝ = -2 := by
    simp [f₁, PiLp.inner_apply]
  rw [hφ_f₁, hinner]
  norm_num

end BregmanIdentities

/-! ### 5. Section 3.2: Fisher-Riemannian Metric Structure, Covariance, and Taylor Asymptotics -/

section RiemannianIG

namespace PerturbedHypergraphSystem

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Flux-space Hessian equality `(∂²σ/∂j²)(x, j) = (∂²Ψ/∂j²)(x, j)` (`g^J_{x, j}`). -/
theorem hessianMetricBilin_dissipationRate (P : PerturbedHypergraphSystem V E)
    (x : EuclideanSpace ℝ V) (j : EuclideanSpace ℝ E) :
    TauCeti.Manifold.hessianMetricBilin (P.dissipationRate x) j =
      fluxMetricBilin (P.dualPot x) j := by
  rw [TauCeti.Manifold.hessianMetricBilin_def, fluxMetricBilin_def,
    TauCeti.Manifold.hessianMetricBilin_def]
  have hfd : fderiv ℝ (P.dissipationRate x) = fderiv ℝ (legendreDual (P.dualPot x)) := by
    ext j'
    have heq : P.dissipationRate x = fun z ↦ legendreDual (P.dualPot x) z +
        P.dualPot x (P.totalForce x) := funext fun z ↦ by simp
    rw [heq, fderiv_add_const]
  rw [hfd]

/-- Flux-space Hessian equality `(∂²D_x[j ‖ f_x]/∂j²) = (∂²Ψ/∂j²)(x, j)` (`g^J_{x, j}`). -/
theorem hessianMetricBilin_mixedBregman (P : PerturbedHypergraphSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet) (j : EuclideanSpace ℝ E) :
    TauCeti.Manifold.hessianMetricBilin
        (fun j' ↦ mixedBregman (P.dualPot x) j' (P.totalForce x)) j =
      fluxMetricBilin (P.dualPot x) j := by
  rw [TauCeti.Manifold.hessianMetricBilin_def, fluxMetricBilin_def,
    TauCeti.Manifold.hessianMetricBilin_def]
  have hdiff := (P.isDissipation x hx).differentiable_legendreDual
  have hfd : fderiv ℝ (fun j' ↦ mixedBregman (P.dualPot x) j' (P.totalForce x)) =
      fun j' ↦ fderiv ℝ (legendreDual (P.dualPot x)) j' - innerSL ℝ (P.totalForce x) := by
    ext j' v
    have hmb : (fun z ↦ mixedBregman (P.dualPot x) z (P.totalForce x)) =
        fun z ↦ (legendreDual (P.dualPot x) z + P.dualPot x (P.totalForce x)) -
          innerSL ℝ (P.totalForce x) z := by
      ext z
      rw [mixedBregman_apply, real_inner_comm (P.totalForce x) z]
      rfl
    have hd : HasFDerivAt (fun z ↦ (legendreDual (P.dualPot x) z + P.dualPot x (P.totalForce x)) -
        innerSL ℝ (P.totalForce x) z)
        (fderiv ℝ (legendreDual (P.dualPot x)) j' - innerSL ℝ (P.totalForce x)) j' :=
      ((hdiff j').hasFDerivAt.add_const _).sub (innerSL ℝ (P.totalForce x)).hasFDerivAt
    rw [hmb, hd.fderiv]
  rw [hfd, fderiv_sub_const]

end PerturbedHypergraphSystem

namespace IsDissipationPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Legendre inverse-function differentiation**: if `fluxMap φ` has invertible derivative
`L : E ≃L[ℝ] E` at `f`, then `forceMap φ` has derivative `L.symm` at `fluxMap φ f`. -/
theorem hasFDerivAt_forceMap {φ : E → ℝ} (hφ : IsDissipationPotential φ) {L : E ≃L[ℝ] E} {f : E}
    (hL : HasFDerivAt (fluxMap φ) (L : E →L[ℝ] E) f) :
    HasFDerivAt (forceMap φ) (L.symm : E →L[ℝ] E) (fluxMap φ f) := by
  set j₀ := fluxMap φ f
  set g := forceMap φ
  have hg₀ : g j₀ = f := hφ.forceMap_fluxMap f
  have hfg : ∀ j, fluxMap φ (g j) = j := hφ.fluxMap_forceMap
  have hg_cont : ContinuousAt g j₀ := hφ.continuous_forceMap.continuousAt
  set K := max ‖(L.symm : E →L[ℝ] E)‖ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_ge : ‖(L.symm : E →L[ℝ] E)‖ ≤ K := le_max_left _ _
  have ho := hasFDerivAt_iff_isLittleO.mp hL
  have hlip_ev : ∀ᶠ y in 𝓝 f, ‖y - f‖ ≤ 2 * K * ‖fluxMap φ y - j₀‖ := by
    filter_upwards [Asymptotics.isLittleO_iff.mp ho (inv_pos.mpr (mul_pos two_pos hK_pos))]
      with y hy
    change ‖fluxMap φ y - j₀ - L (y - f)‖ ≤ (2 * K)⁻¹ * ‖y - f‖ at hy
    have hid : y - f = L.symm ((fluxMap φ y - j₀) - (fluxMap φ y - j₀ - L (y - f))) := by
      simp [j₀]
    have hle1 : ‖y - f‖ ≤ K * ‖(fluxMap φ y - j₀) - (fluxMap φ y - j₀ - L (y - f))‖ := by
      calc ‖y - f‖ = ‖(L.symm : E →L[ℝ] E) ((fluxMap φ y - j₀) -
              (fluxMap φ y - j₀ - L (y - f)))‖ := congrArg norm hid
        _ ≤ ‖(L.symm : E →L[ℝ] E)‖ * ‖(fluxMap φ y - j₀) - (fluxMap φ y - j₀ - L (y - f))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * ‖(fluxMap φ y - j₀) - (fluxMap φ y - j₀ - L (y - f))‖ :=
            mul_le_mul_of_nonneg_right hK_ge (norm_nonneg _)
    have htri := mul_le_mul_of_nonneg_left
      (norm_sub_le (fluxMap φ y - j₀) (fluxMap φ y - j₀ - L (y - f))) hK_pos.le
    rw [mul_add] at htri
    have hyK := mul_le_mul_of_nonneg_left hy hK_pos.le
    have hmulK : K * ((2 * K)⁻¹ * ‖y - f‖) = (1 / 2 : ℝ) * ‖y - f‖ := by
      field_simp [hK_pos.ne']
    linarith
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  set δ := ε / (2 * K ^ 2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hev_f : ∀ᶠ y in 𝓝 f, ‖fluxMap φ y - j₀ - L (y - f)‖ ≤ δ * ‖y - f‖ ∧
      ‖y - f‖ ≤ 2 * K * ‖fluxMap φ y - j₀‖ :=
    (Asymptotics.isLittleO_iff.mp ho hδ).and hlip_ev
  filter_upwards [hg_cont.preimage_mem_nhds (hg₀.symm ▸ hev_f)] with j hj
  rcases hj with ⟨hj1, hj2⟩
  rw [hg₀, hfg j] at hj1 hj2
  have hid : g j - g j₀ - L.symm (j - j₀) = -L.symm (j - j₀ - L (g j - f)) := by
    rw [hg₀, L.symm.map_sub (j - j₀), L.symm_apply_apply]
    abel
  calc ‖g j - g j₀ - L.symm (j - j₀)‖
      = ‖(L.symm : E →L[ℝ] E) (j - j₀ - L (g j - f))‖ := by rw [hid, norm_neg]; rfl
    _ ≤ K * ‖j - j₀ - L (g j - f)‖ := le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right hK_ge (norm_nonneg _))
    _ ≤ K * (δ * ‖g j - f‖) := mul_le_mul_of_nonneg_left hj1 hK_pos.le
    _ ≤ K * (δ * (2 * K * ‖j - j₀‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj2 hδ.le) hK_pos.le
    _ = ε * ‖j - j₀‖ := by simp only [δ]; field_simp [hK_pos.ne']

/-- Pairing representation `g^F_f(u, v) = ⟪L u, v⟫` of the force-space Fisher-Riemannian metric. -/
theorem forceMetricForm_eq_inner {φ : E → ℝ} {L : E →L[ℝ] E} {f : E}
    (hL : HasFDerivAt (fluxMap φ) L f) (u v : E) :
    forceMetricForm φ f u v = ⟪L u, v⟫_ℝ := by
  rw [forceMetricForm_def]
  have hcoord : TauCeti.Manifold.hessianDualCoord φ = fluxMap φ :=
    funext fun z ↦ (TauCeti.Manifold.hessianDualCoord_def φ z).trans (fluxMap_apply φ z).symm
  exact TauCeti.Manifold.hessianMetricForm_eq_inner_of_hasFDerivAt (hcoord.symm ▸ hL) u v

/-- Pairing representation `g^J_{fluxMap φ f}(u, v) = ⟪L.symm u, v⟫` of the flux-space metric. -/
theorem fluxMetricForm_fluxMap_eq_inner {φ : E → ℝ} (hφ : IsDissipationPotential φ)
    {L : E ≃L[ℝ] E} {f : E} (hL : HasFDerivAt (fluxMap φ) (L : E →L[ℝ] E) f) (u v : E) :
    fluxMetricForm φ (fluxMap φ f) u v = ⟪L.symm u, v⟫_ℝ := by
  rw [fluxMetricForm_def]
  have hcoord : TauCeti.Manifold.hessianDualCoord (legendreDual φ) = forceMap φ :=
    funext fun z ↦ (TauCeti.Manifold.hessianDualCoord_def _ z).trans (forceMap_apply φ z).symm
  exact TauCeti.Manifold.hessianMetricForm_eq_inner_of_hasFDerivAt
    (hcoord.symm ▸ hφ.hasFDerivAt_forceMap hL) u v

/-- **Fisher-Riemannian Legendre metric isometry** (`T_f F → T_j J`):
`g^J_{fluxMap φ f}(L w₁, L w₂) = g^F_f(w₁, w₂)`. -/
theorem fluxMetricForm_map_eq_forceMetricForm {φ : E → ℝ} (hφ : IsDissipationPotential φ)
    {L : E ≃L[ℝ] E} {f : E} (hL : HasFDerivAt (fluxMap φ) (L : E →L[ℝ] E) f)
    (hC2 : ContDiffAt ℝ 2 φ f) (w₁ w₂ : E) :
    fluxMetricForm φ (fluxMap φ f) (L w₁) (L w₂) = forceMetricForm φ f w₁ w₂ := by
  rw [hφ.fluxMetricForm_fluxMap_eq_inner hL, L.symm_apply_apply]
  have hcomm := TauCeti.Manifold.hessianMetricForm_comm hC2 w₂ w₁
  rw [← forceMetricForm_def, ← forceMetricForm_def, forceMetricForm_eq_inner hL] at hcomm
  rwa [real_inner_comm (L w₂) w₁]

/-- **Dual Fisher-Riemannian Legendre metric isometry** (`T_j J → T_f F`):
`g^F_f(L.symm u₁, L.symm u₂) = g^J_{fluxMap φ f}(u₁, u₂)`. -/
theorem forceMetricForm_symm_eq_fluxMetricForm {φ : E → ℝ} (hφ : IsDissipationPotential φ)
    {L : E ≃L[ℝ] E} {f : E} (hL : HasFDerivAt (fluxMap φ) (L : E →L[ℝ] E) f)
    (hC2 : ContDiffAt ℝ 2 φ f) (u₁ u₂ : E) :
    forceMetricForm φ f (L.symm u₁) (L.symm u₂) = fluxMetricForm φ (fluxMap φ f) u₁ u₂ := by
  have hiso := hφ.fluxMetricForm_map_eq_forceMetricForm hL hC2 (L.symm u₁) (L.symm u₂)
  rwa [L.apply_symm_apply, L.apply_symm_apply, eq_comm] at hiso

end IsDissipationPotential

section BregmanTaylor

private theorem bregman_taylor_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {x h : E} {r B : ℝ}
    (hdiff : ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ ψ y) (hh : ‖h‖ < r)
    (hΔG : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ ψ (x + t • h) - fderiv ℝ ψ x - fderiv ℝ (fderiv ℝ ψ) x (t • h)) h‖ ≤ B) :
    |ψ (x + h) - ψ x - fderiv ℝ ψ x h - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ψ) x h h| ≤ B := by
  let H2 : ℝ := fderiv ℝ (fderiv ℝ ψ) x h h
  let γ : ℝ → ℝ := fun t ↦ ψ (x + t • h) - t * fderiv ℝ ψ x h - 2⁻¹ * t ^ 2 * H2
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ
      ((fderiv ℝ ψ (x + t • h) - fderiv ℝ ψ x - fderiv ℝ (fderiv ℝ ψ) x (t • h)) h) t := by
    intro t ht
    have hmem : x + t • h ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) ht.2) hh
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h1 : HasDerivAt (fun s : ℝ ↦ ψ (x + s • h)) (fderiv ℝ ψ (x + t • h) h) t :=
      (hdiff _ hmem).hasFDerivAt.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ ψ x h) (fderiv ℝ ψ x h) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ ψ x h)
    have h3 : HasDerivAt (fun s : ℝ ↦ 2⁻¹ * s ^ 2 * H2) (t * H2) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (2⁻¹ : ℝ)).mul_const H2 using 1
      push_cast
      ring
    have htot : HasDerivAt γ (fderiv ℝ ψ (x + t • h) h - fderiv ℝ ψ x h - t * H2) t :=
      (h1.sub h2).sub h3
    have hval_eq : fderiv ℝ ψ (x + t • h) h - fderiv ℝ ψ x h - t * H2 =
        (fderiv ℝ ψ (x + t • h) - fderiv ℝ ψ x - fderiv ℝ (fderiv ℝ ψ) x (t • h)) h := by
      simp only [H2, sub_apply, map_smul, smul_apply, smul_eq_mul]
    rwa [hval_eq] at htot
  have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ) (s := Icc (0 : ℝ) 1)
    (fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt) hΔG (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hγ10 : γ 1 - γ 0 =
      ψ (x + h) - ψ x - fderiv ℝ ψ x h - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ψ) x h h := by
    simp [γ, H2]; ring
  rw [hγ10] at hsub
  simpa [Real.norm_eq_abs] using hsub

private theorem psi_remainders_isLittleO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {j : E} (hC2 : ContDiffAt ℝ 2 ψ j) :
    ((fun h ↦ ψ (j + h) - ψ j - fderiv ℝ ψ j h - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ψ) j h h)
        =o[𝓝 0] fun h ↦ ‖h‖ ^ 2) ∧
      ((fun h ↦ fderiv ℝ ψ (j + h) h - fderiv ℝ ψ j h - fderiv ℝ (fderiv ℝ ψ) j h h)
        =o[𝓝 0] fun h ↦ ‖h‖ ^ 2) := by
  obtain ⟨r₀, hr₀, hr₀_diff⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hC2.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by decide))
  have hoG := hasFDerivAt_iff_isLittleO.mp
    (((hC2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
  constructor
  · refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    obtain ⟨r₁, hr₁, hr₁G⟩ :=
      Metric.eventually_nhds_iff_ball.mp (Asymptotics.isLittleO_iff.mp hoG hε)
    filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hr₀ hr₁)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]
    refine bregman_taylor_step
      (fun y hy ↦ hr₀_diff y (Metric.ball_subset_ball (min_le_left _ _) hy))
      hh fun t ht ↦ ?_
    have hmem1 : j + t • h ∈ Metric.ball j r₁ := by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) ht.2)
        (lt_of_lt_of_le hh (min_le_right _ _))
    have hb := hr₁G (j + t • h) hmem1
    rw [add_sub_cancel_left] at hb
    calc ‖(fderiv ℝ ψ (j + t • h) - fderiv ℝ ψ j - fderiv ℝ (fderiv ℝ ψ) j (t • h)) h‖
        ≤ ‖fderiv ℝ ψ (j + t • h) - fderiv ℝ ψ j - fderiv ℝ (fderiv ℝ ψ) j (t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (ε * ‖t • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg h)
      _ ≤ ε * ‖h‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          have : t * ‖h‖ * ‖h‖ ≤ 1 * ‖h‖ * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h))
              (norm_nonneg h)
          nlinarith
  · refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    obtain ⟨r₁, hr₁, hr₁G⟩ :=
      Metric.eventually_nhds_iff_ball.mp (Asymptotics.isLittleO_iff.mp hoG hε)
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr₁] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hb := hr₁G (j + h) (by rwa [Metric.mem_ball, dist_self_add_left])
    rw [add_sub_cancel_left] at hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]
    calc |fderiv ℝ ψ (j + h) h - fderiv ℝ ψ j h - fderiv ℝ (fderiv ℝ ψ) j h h|
        = ‖(fderiv ℝ ψ (j + h) - fderiv ℝ ψ j - fderiv ℝ (fderiv ℝ ψ) j h) h‖ := by
          rw [Real.norm_eq_abs]; rfl
      _ ≤ (ε * ‖h‖) * ‖h‖ := le_trans (ContinuousLinearMap.le_opNorm _ h)
            (mul_le_mul_of_nonneg_right hb (norm_nonneg h))
      _ = ε * ‖h‖ ^ 2 := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Second-order Peano Taylor asymptotic of `fluxBregman` in the second argument:
`D^J[j ‖ j + δj] = (1/2) ‖δj‖²_{g^J_j} + o(‖δj‖²)` when `Ψ = legendreDual φ` is $C^2$ at `j`. -/
theorem fluxBregman_sub_half_fluxMetricNormSq_isLittleO {φ : E → ℝ} {j : E}
    (hC2 : ContDiffAt ℝ 2 (legendreDual φ) j) :
    (fun δj ↦ fluxBregman φ j (j + δj) - (1 / 2 : ℝ) * fluxMetricNormSq φ j δj) =o[𝓝 0]
      (fun δj ↦ ‖δj‖ ^ 2) := by
  obtain ⟨hR1, hR2⟩ := psi_remainders_isLittleO hC2
  refine (hR2.sub hR1).congr' (Filter.Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  dsimp
  rw [fluxBregman_def, TauCeti.Manifold.duallyFlatDivergence_eq_bregmanDivergence,
    bregmanDivergence_def, fluxMetricNormSq_def, fluxMetricForm_def,
    TauCeti.Manifold.hessianMetricForm_def, show j - (j + h) = -h by abel, map_neg]
  ring

/-- Second-order Peano Taylor asymptotic of `fluxBregman` in the first argument:
`D^J[j + δj ‖ j] = (1/2) ‖δj‖²_{g^J_j} + o(‖δj‖²)` when `Ψ = legendreDual φ` is $C^2$ at `j`. -/
theorem fluxBregman_first_sub_half_fluxMetricNormSq_isLittleO {φ : E → ℝ} {j : E}
    (hC2 : ContDiffAt ℝ 2 (legendreDual φ) j) :
    (fun δj ↦ fluxBregman φ (j + δj) j - (1 / 2 : ℝ) * fluxMetricNormSq φ j δj) =o[𝓝 0]
      (fun δj ↦ ‖δj‖ ^ 2) := by
  refine (psi_remainders_isLittleO hC2).1.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    EventuallyEq.rfl
  dsimp
  rw [fluxBregman_def, TauCeti.Manifold.duallyFlatDivergence_eq_bregmanDivergence,
    bregmanDivergence_def, fluxMetricNormSq_def, fluxMetricForm_def,
    TauCeti.Manifold.hessianMetricForm_def, add_sub_cancel_left]

/-- **Third-order Bregman-Fisher Taylor asymptotic**: when `Ψ = legendreDual φ` is $C^3$ at `j`,
`D^J[j ‖ j + δj] = (1/2) ‖δj‖²_{g^J_j} + O(‖δj‖³)`. -/
theorem fluxBregman_sub_half_fluxMetricNormSq_isBigO {φ : E → ℝ} {j : E}
    (hC3 : ContDiffAt ℝ 3 (legendreDual φ) j) :
    (fun δj ↦ fluxBregman φ j (j + δj) - (1 / 2 : ℝ) * fluxMetricNormSq φ j δj) =O[𝓝 0]
      (fun δj ↦ ‖δj‖ ^ 3) := by
  set ψ := legendreDual φ
  set G := fderiv ℝ ψ
  have hG_C2 : ContDiffAt ℝ 2 G j := hC3.fderiv_right (m := 2) le_rfl
  have hev : ∀ᶠ y in 𝓝 j, DifferentiableAt ℝ ψ y ∧ DifferentiableAt ℝ G y := by
    filter_upwards [hC3.eventually (by simp), hG_C2.eventually (by simp)] with y hyψ hyG
    exact ⟨hyψ.differentiableAt (by decide), hyG.differentiableAt (by decide)⟩
  obtain ⟨r₀, hr₀, hr₀_diff⟩ := Metric.eventually_nhds_iff_ball.mp hev
  obtain ⟨M, hM_pos, hM_ev⟩ :=
    ((hG_C2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).isBigO_sub.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hM_ev
  obtain ⟨r₁, hr₁, hr₁_lip⟩ := Metric.eventually_nhds_iff_ball.mp hM_ev
  set r := min r₀ r₁
  have hΔG_bound : ∀ u : E, ‖u‖ < r → ‖G (j + u) - G j - fderiv ℝ G j u‖ ≤ M * ‖u‖ ^ 2 :=
    fun u hu ↦ by
      let η : ℝ → E →L[ℝ] ℝ := fun s ↦ G (j + s • u) - s • fderiv ℝ G j u
      have hη_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivAt η ((fderiv ℝ G (j + s • u) - fderiv ℝ G j) u) s := fun s hs ↦ by
        have hmem0 : j + s • u ∈ Metric.ball j r₀ := by
          rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg u) hs.2)
            (lt_of_lt_of_le hu (min_le_left _ _))
        have hline : HasDerivAt (fun τ : ℝ ↦ j + τ • u) u s := by
          simpa using ((hasDerivAt_id s).smul_const u).const_add j
        exact ((hr₀_diff _ hmem0).2.hasFDerivAt.comp_hasDerivAt s hline).sub
          (by simpa using (hasDerivAt_id s).smul_const (fderiv ℝ G j u))
      have hη_le : ∀ s ∈ Icc (0 : ℝ) 1,
          ‖(fderiv ℝ G (j + s • u) - fderiv ℝ G j) u‖ ≤ M * ‖u‖ ^ 2 := fun s hs ↦ by
        have hmem1 : j + s • u ∈ Metric.ball j r₁ := by
          rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg u) hs.2)
            (lt_of_lt_of_le hu (min_le_right _ _))
        have hb := hr₁_lip (j + s • u) hmem1
        rw [add_sub_cancel_left] at hb
        calc ‖(fderiv ℝ G (j + s • u) - fderiv ℝ G j) u‖
            ≤ (M * ‖s • u‖) * ‖u‖ := le_trans (ContinuousLinearMap.le_opNorm _ u)
                (mul_le_mul_of_nonneg_right hb (norm_nonneg u))
          _ ≤ M * ‖u‖ ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
              have : s * ‖u‖ * ‖u‖ ≤ 1 * ‖u‖ * ‖u‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg u))
                  (norm_nonneg u)
              nlinarith
      have hsub := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := η) (s := Icc (0 : ℝ) 1)
        (fun s hs ↦ (hη_deriv s hs).hasDerivWithinAt) hη_le (convex_Icc 0 1)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hη10 : η 1 - η 0 = G (j + u) - G j - fderiv ℝ G j u := by simp [η]; abel
      rw [hη10] at hsub
      simpa using hsub
  refine Asymptotics.isBigO_iff.mpr ⟨2 * M, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hr₀ hr₁)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hR1 : |ψ (j + h) - ψ j - G j h - (1 / 2 : ℝ) * fderiv ℝ G j h h| ≤ M * ‖h‖ ^ 3 := by
    refine bregman_taylor_step
      (fun y hy ↦ (hr₀_diff y (Metric.ball_subset_ball (min_le_left _ _) hy)).1)
      hh fun t ht ↦ ?_
    have hth : ‖t • h‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg h) ht.2) hh
    calc ‖(G (j + t • h) - G j - fderiv ℝ G j (t • h)) h‖
        ≤ (M * ‖t • h‖ ^ 2) * ‖h‖ := le_trans (ContinuousLinearMap.le_opNorm _ h)
            (mul_le_mul_of_nonneg_right (hΔG_bound (t • h) hth) (norm_nonneg h))
      _ ≤ M * ‖h‖ ^ 3 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
            show M * (t * ‖h‖) ^ 2 * ‖h‖ = (M * t ^ 2) * ‖h‖ ^ 3 by ring]
          have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM_pos.le ht2)
            (pow_nonneg (norm_nonneg h) 3)
  have hR2 : |G (j + h) h - G j h - fderiv ℝ G j h h| ≤ M * ‖h‖ ^ 3 := by
    calc |G (j + h) h - G j h - fderiv ℝ G j h h|
        = ‖(G (j + h) - G j - fderiv ℝ G j h) h‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ (M * ‖h‖ ^ 2) * ‖h‖ := le_trans (ContinuousLinearMap.le_opNorm _ h)
            (mul_le_mul_of_nonneg_right (hΔG_bound h hh) (norm_nonneg h))
      _ = M * ‖h‖ ^ 3 := by ring
  have hid : fluxBregman φ j (j + h) - (1 / 2 : ℝ) * fluxMetricNormSq φ j h =
      (G (j + h) h - G j h - fderiv ℝ G j h h) -
        (ψ (j + h) - ψ j - G j h - (1 / 2 : ℝ) * fderiv ℝ G j h h) := by
    rw [fluxBregman_def, TauCeti.Manifold.duallyFlatDivergence_eq_bregmanDivergence,
      bregmanDivergence_def, fluxMetricNormSq_def, fluxMetricForm_def,
      TauCeti.Manifold.hessianMetricForm_def, show j - (j + h) = -h by abel, map_neg]
    ring
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg h) 3)]
  linarith [abs_sub (G (j + h) h - G j h - fderiv ℝ G j h h)
    (ψ (j + h) - ψ j - G j h - (1 / 2 : ℝ) * fderiv ℝ G j h h)]

end BregmanTaylor

end RiemannianIG

end Papers.arxiv_2510_27268
