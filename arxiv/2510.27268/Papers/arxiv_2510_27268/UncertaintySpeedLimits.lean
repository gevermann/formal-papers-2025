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

public import Papers.arxiv_2510_27268.InformationGeometry

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Strong

/-!
# Thermodynamic Uncertainty Relations and Speed Limits

This module formalizes the Riemannian information-geometric theory of thermodynamic uncertainty
relations (TURs) and thermodynamic speed limits for perturbed gradient flow systems on finite
oriented hypergraphs from `arXiv:2510.27268v2` under standard Lean axioms:

- **Thermodynamic uncertainty relations (Section 4.2.1)**: relative flux precision
  `relativePrecision`, exact symmetrized Bregman representation of the dissipation rate, Amari's
  straight-line ray integral representation of symmetrized Bregman divergences and the dissipation
  rate, nonnegativity of the Fisher-Riemannian metric norm squared on convex $C^2$ potentials, and
  the sharp ray-monotonicity thermodynamic uncertainty relation.
- **Thermodynamic speed limits (Section 4.2.2)**: double-integral representation of total
  dissipation, trajectory action `trajectoryAction`, iterated Cauchy-Schwarz inequality on
  `[0, T] × [0, 1]`, admissible state-flux curves `IsAdmissibleCurve`, `thermodynamicArea`, and the
  sharp information-geometric thermodynamic speed limit.

## Main declarations

- `Papers.«arxiv-2510.27268».relativePrecision`, `Papers.«arxiv-2510.27268».fluxMetricOp`
- `Papers.«arxiv-2510.27268».fluxBregman_add_symm_eq_integral`
- `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.dissipationRate_eq_two_mul_symmFluxBregman`
- `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.dissipationRate_eq_integral_fluxMetricNormSq`
- `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.relativePrecision_le_dissipationRate`
- `Papers.«arxiv-2510.27268».trajectoryAction`, `Papers.«arxiv-2510.27268».IsAdmissibleCurve`,
  `Papers.«arxiv-2510.27268».thermodynamicArea`
- `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.thermodynamicArea_sq_le_mul_totalDissipation`
- `Papers.«arxiv-2510.27268».PerturbedHypergraphSystem.thermodynamicArea_sq_div_totalDissipation_le`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`): Section 4.2.1 (Eq. (4.8), Eq. (4.9), Lemma 4.1 /
  Eq. (4.12)) and Section 4.2.2 (Thermodynamic speed limits and thermodynamic area, Eqs.
  (4.14)--(4.17)). Note that Lean defines `relativePrecision (P.dualPot x) j` as `‖j‖²_{g^J_{x,j}}`
  without the `1/2` factor in v2 Eq. (4.8), so `relativePrecision_le_dissipationRate`
  (`relativePrecision ≤ σ`) is mathematically equivalent to Lemma 4.1 (Eq. (4.12), `p_x(j) ≤
  (1/2) σ`),
  and makes explicit the `C^2` regularity hypothesis on `legendreDual (P.dualPot x)` (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Thermodynamic Uncertainty Relations (Section 4.2.1) -/

section TURGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Relative precision `p_x(j) = ‖j‖²_{g^J_{x, j}}` of an edge flux `j`. -/
def relativePrecision (φ : E → ℝ) (j : E) : ℝ := fluxMetricNormSq φ j j

theorem relativePrecision_def (φ : E → ℝ) :
    relativePrecision φ = fun j ↦ fluxMetricNormSq φ j j := by ext j; rw [relativePrecision]

@[simp, grind =]
theorem relativePrecision_apply (φ : E → ℝ) (j : E) :
    relativePrecision φ j = fluxMetricNormSq φ j j := by rw [relativePrecision]

theorem fluxMetricNorm_nonneg (φ : E → ℝ) (j u : E) : 0 ≤ fluxMetricNorm φ j u := by
  rw [fluxMetricNorm_def]; exact Real.sqrt_nonneg _

theorem fluxMetricForm_symm {φ : E → ℝ} (hψ : ContDiff ℝ 2 (legendreDual φ)) (j u v : E) :
    fluxMetricForm φ j u v = fluxMetricForm φ j v u := by
  rw [fluxMetricForm_def, fluxMetricForm_def]
  exact TauCeti.Manifold.hessianMetricForm_comm hψ.contDiffAt u v

end TURGeneral

section TURComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Continuous linear Hessian operator `G_j = D(forceMap φ)(j)` representing `g^J_j`. -/
def fluxMetricOp (φ : E → ℝ) (j : E) : E →L[ℝ] E := fderiv ℝ (forceMap φ) j

theorem fluxMetricOp_def (φ : E → ℝ) (j : E) : fluxMetricOp φ j = fderiv ℝ (forceMap φ) j := by
  rw [fluxMetricOp]

private theorem contDiff_one_gradient_of_contDiff_two {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (gradient ψ) := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) ψ := hψ
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (contDiff_succ_iff_fderiv.mp h2).2.2

theorem contDiff_one_forceMap {φ : E → ℝ} (hψ : ContDiff ℝ 2 (legendreDual φ)) :
    ContDiff ℝ 1 (forceMap φ) := by
  rw [forceMap_def]; exact contDiff_one_gradient_of_contDiff_two hψ

theorem continuous_fluxMetricOp {φ : E → ℝ} (hψ : ContDiff ℝ 2 (legendreDual φ)) :
    Continuous (fluxMetricOp φ) :=
  (contDiff_one_forceMap hψ).continuous_fderiv one_ne_zero

/-- Pairing identity `fluxMetricForm φ j u v = ⟪fluxMetricOp φ j u, v⟫` for $C^2$
`legendreDual φ`. -/
theorem fluxMetricForm_eq_inner_fluxMetricOp {φ : E → ℝ} (hψ : ContDiff ℝ 2 (legendreDual φ))
    (j u v : E) :
    fluxMetricForm φ j u v = ⟪fluxMetricOp φ j u, v⟫_ℝ := by
  have hcoord : TauCeti.Manifold.hessianDualCoord (legendreDual φ) = forceMap φ :=
    funext fun y ↦ by rw [TauCeti.Manifold.hessianDualCoord_def, forceMap_apply]
  have hL : HasFDerivAt (TauCeti.Manifold.hessianDualCoord (legendreDual φ))
      (fluxMetricOp φ j) j := by
    rw [hcoord, fluxMetricOp_def]
    exact ((contDiff_one_forceMap hψ).differentiable one_ne_zero j).hasFDerivAt
  rw [fluxMetricForm_def]
  exact TauCeti.Manifold.hessianMetricForm_eq_inner_of_hasFDerivAt hL u v

theorem fluxMetricNormSq_eq_inner_fluxMetricOp {φ : E → ℝ} (hψ : ContDiff ℝ 2 (legendreDual φ))
    (j u : E) :
    fluxMetricNormSq φ j u = ⟪fluxMetricOp φ j u, u⟫_ℝ := by
  rw [fluxMetricNormSq_def, fluxMetricForm_eq_inner_fluxMetricOp hψ]

theorem inner_fluxMetricOp_symm {φ : E → ℝ} (hψ : ContDiff ℝ 2 (legendreDual φ)) (j u v : E) :
    ⟪fluxMetricOp φ j u, v⟫_ℝ = ⟪u, fluxMetricOp φ j v⟫_ℝ := by
  rw [← fluxMetricForm_eq_inner_fluxMetricOp hψ, fluxMetricForm_symm hψ,
    fluxMetricForm_eq_inner_fluxMetricOp hψ, real_inner_comm]

private theorem hessianMetricForm_self_nonneg {ψ : E → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hψ : ContDiff ℝ 2 ψ) (j u : E) :
    0 ≤ TauCeti.Manifold.hessianMetricForm ψ j u u := by
  have hg_cont : ContDiff ℝ 1 (gradient ψ) := contDiff_one_gradient_of_contDiff_two hψ
  have hdiff_ψ : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  let β : ℝ → ℝ := fun t ↦ ⟪u, gradient ψ (j + t • u)⟫_ℝ
  have hmono : Monotone β := fun t₁ t₂ ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · set z₁ := j + t₁ • u; set z₂ := j + t₂ • u
      have h1 := (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt
        (mem_univ z₁) (mem_univ z₂) (hdiff_ψ z₁).hasFDerivAt.hasFDerivWithinAt
      have h2 := (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt
        (mem_univ z₂) (mem_univ z₁) (hdiff_ψ z₂).hasFDerivAt.hasFDerivWithinAt
      simp only [zero_div, zero_mul, add_zero, ← inner_gradient_left] at h1 h2
      have hz₁₂ : z₂ - z₁ = (t₂ - t₁) • u := by simp only [z₁, z₂]; module
      have hz₂₁ : z₁ - z₂ = -(t₂ - t₁) • u := by simp only [z₁, z₂]; module
      rw [hz₁₂, inner_smul_right, real_inner_comm] at h1
      rw [hz₂₁, neg_smul, inner_neg_right, inner_smul_right, real_inner_comm] at h2
      have hmul : 0 ≤ (t₂ - t₁) * (β t₂ - β t₁) := by simp only [β, z₁, z₂] at h1 h2 ⊢; linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hlt))
  have hline : HasDerivAt (fun t : ℝ ↦ j + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add j
  have hd_g : HasFDerivAt (gradient ψ) (fderiv ℝ (gradient ψ) j) (j + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]; exact ((hg_cont.differentiable one_ne_zero) j).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ gradient ψ (j + t • u)) (fderiv ℝ (gradient ψ) j u) 0 := by
    have hd := hd_g.comp_hasDerivAt 0 hline
    rwa [Function.comp_def] at hd
  have hβ_d : HasDerivAt β ⟪u, fderiv ℝ (gradient ψ) j u⟫_ℝ 0 :=
    (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hcoord : HasFDerivAt (TauCeti.Manifold.hessianDualCoord ψ) (fderiv ℝ (gradient ψ) j) j := by
    have heq : TauCeti.Manifold.hessianDualCoord ψ = gradient ψ :=
      funext fun y ↦ TauCeti.Manifold.hessianDualCoord_def ψ y
    rw [heq]; exact ((hg_cont.differentiable one_ne_zero) j).hasFDerivAt
  rw [TauCeti.Manifold.hessianMetricForm_eq_inner_of_hasFDerivAt hcoord, real_inner_comm,
    ← hβ_d.deriv]
  exact hmono.deriv_nonneg

/-- Nonnegativity `0 ≤ fluxMetricNormSq φ j u` when `legendreDual φ` is convex and $C^2$. -/
theorem fluxMetricNormSq_nonneg_of_convex {φ : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ (legendreDual φ)) (hψ : ContDiff ℝ 2 (legendreDual φ))
    (j u : E) : 0 ≤ fluxMetricNormSq φ j u := by
  rw [fluxMetricNormSq_def, fluxMetricForm_def]; exact hessianMetricForm_self_nonneg hconv hψ j u

theorem sq_fluxMetricNorm {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ (legendreDual φ))
    (hψ : ContDiff ℝ 2 (legendreDual φ)) (j u : E) :
    fluxMetricNorm φ j u ^ 2 = fluxMetricNormSq φ j u := by
  rw [fluxMetricNorm_def]; exact Real.sq_sqrt (fluxMetricNormSq_nonneg_of_convex hconv hψ j u)

theorem fluxMetricNorm_le_iff_fluxMetricNormSq_le {φ : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ (legendreDual φ)) (hψ : ContDiff ℝ 2 (legendreDual φ))
    (j₁ u₁ j₂ u₂ : E) :
    fluxMetricNorm φ j₁ u₁ ≤ fluxMetricNorm φ j₂ u₂ ↔
      fluxMetricNormSq φ j₁ u₁ ≤ fluxMetricNormSq φ j₂ u₂ := by
  rw [fluxMetricNorm_def, fluxMetricNorm_def]
  exact Real.sqrt_le_sqrt_iff (fluxMetricNormSq_nonneg_of_convex hconv hψ j₂ u₂)

theorem fluxBregman_add_symm (φ : E → ℝ) (j j' : E) :
    fluxBregman φ j j' + fluxBregman φ j' j = ⟪j - j', forceMap φ j - forceMap φ j'⟫_ℝ := by
  rw [fluxBregman_def, fluxBregman_def,
    TauCeti.Manifold.duallyFlatDivergence_add_symm (legendreDual φ) j' j,
    TauCeti.Manifold.hessianDualCoord_def, TauCeti.Manifold.hessianDualCoord_def,
    forceMap_apply, forceMap_apply]

/-- **Amari straight-line ray integral identity**: for $C^2$ `legendreDual φ`,
`fluxBregman φ j j' + fluxBregman φ j' j = ∫_0^1 ‖j - j'‖²_{g^J_{τ j + (1 - τ) j'}} dτ`. -/
theorem fluxBregman_add_symm_eq_integral {φ : E → ℝ} (hψ : ContDiff ℝ 2 (legendreDual φ))
    (j j' : E) :
    fluxBregman φ j j' + fluxBregman φ j' j =
      ∫ τ in (0 : ℝ)..1, fluxMetricNormSq φ (τ • j + (1 - τ) • j') (j - j') := by
  let γ : ℝ → E := fun τ ↦ τ • j + (1 - τ) • j'
  let F : ℝ → ℝ := fun τ ↦ ⟪j - j', forceMap φ (γ τ)⟫_ℝ
  have hforce : ContDiff ℝ 1 (forceMap φ) := contDiff_one_forceMap hψ
  have hγ_cont : Continuous γ :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (fluxMetricNormSq φ (γ τ) (j - j')) τ := fun τ _ ↦ by
    have hγ_d : HasDerivAt γ (j - j') τ := by
      have hd : HasDerivAt γ ((1 : ℝ) • j + ((0 : ℝ) - 1) • j') τ :=
        ((hasDerivAt_id τ).smul_const j).add
          (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).smul_const j')
      have heq : (1 : ℝ) • j + ((0 : ℝ) - 1) • j' = j - j' := by module
      rwa [heq] at hd
    have hcomp : HasDerivAt (fun s ↦ forceMap φ (γ s)) (fluxMetricOp φ (γ τ) (j - j')) τ := by
      have hd := ((hforce.differentiable one_ne_zero (γ τ)).hasFDerivAt).comp_hasDerivAt τ hγ_d
      rwa [Function.comp_def] at hd
    have hF_d : HasDerivAt F ⟪j - j', fluxMetricOp φ (γ τ) (j - j')⟫_ℝ τ := by
      have hd := (innerSL ℝ (j - j')).hasFDerivAt.comp_hasDerivAt τ hcomp
      rwa [Function.comp_def] at hd
    rwa [real_inner_comm, ← fluxMetricNormSq_eq_inner_fluxMetricOp hψ] at hF_d
  have hint_cont : Continuous (fun τ ↦ fluxMetricNormSq φ (γ τ) (j - j')) := by
    have heq : (fun τ ↦ fluxMetricNormSq φ (γ τ) (j - j')) =
        fun τ ↦ ⟪fluxMetricOp φ (γ τ) (j - j'), j - j'⟫_ℝ :=
      funext fun τ ↦ fluxMetricNormSq_eq_inner_fluxMetricOp hψ (γ τ) (j - j')
    rw [heq]
    exact (((continuous_fluxMetricOp hψ).comp hγ_cont).clm_apply
      continuous_const).inner continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hint_cont.intervalIntegrable 0 1)
  have hsub : F 1 - F 0 = ⟪j - j', forceMap φ j - forceMap φ j'⟫_ℝ := by
    simp [F, γ, inner_sub_right]
  rw [hftc, hsub, fluxBregman_add_symm]

/-- Symmetrized Bregman ray integral identity:
`symmFluxBregman φ j j' = (1 / 2) * ∫_0^1 ‖j - j'‖²_{g^J_{τ j + (1 - τ) j'}} dτ`. -/
theorem symmFluxBregman_eq_half_integral {φ : E → ℝ} (hψ : ContDiff ℝ 2 (legendreDual φ))
    (j j' : E) :
    symmFluxBregman φ j j' =
      (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..1, fluxMetricNormSq φ (τ • j + (1 - τ) • j') (j - j') := by
  rw [symmFluxBregman_def, fluxBregman_add_symm_eq_integral hψ]

end TURComplete

section TURFiniteDim

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsDissipationPotential.fluxMetricNormSq_nonneg {φ : F → ℝ}
    (hφ : IsDissipationPotential φ) (hψ : ContDiff ℝ 2 (legendreDual φ)) (j u : F) :
    0 ≤ fluxMetricNormSq φ j u :=
  fluxMetricNormSq_nonneg_of_convex hφ.strictConvexOn_legendreDual.convexOn hψ j u

theorem IsDissipationPotential.fluxBregman_zero_left {φ : F → ℝ}
    (hφ : IsDissipationPotential φ) (j : F) : fluxBregman φ 0 j = φ (forceMap φ j) := by
  rw [fluxBregman_def, TauCeti.Manifold.duallyFlatDivergence_def,
    TauCeti.Manifold.hessianDualPotential_def, TauCeti.Manifold.hessianDualCoord_def,
    ← forceMap_apply, hφ.legendreDual_zero, hφ.legendreDual_eq_inner_sub j]; simp

end TURFiniteDim

section TURSystem

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Exact representation `P.dissipationRate x j = 2 * symmFluxBregman (P.dualPot x) j 0` at
`j = P.constitutiveFlux x`. -/
theorem PerturbedHypergraphSystem.dissipationRate_eq_two_mul_symmFluxBregman
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    {j : EuclideanSpace ℝ E} (hj : j = P.constitutiveFlux x) :
    P.dissipationRate x j = 2 * symmFluxBregman (P.dualPot x) j 0 := by
  have hφ : IsDissipationPotential (P.dualPot x) := P.isDissipation x hx
  have hf_eq : forceMap (P.dualPot x) j = P.totalForce x := by
    rw [hj, P.constitutiveFlux_apply, hφ.forceMap_fluxMap]
  rw [symmFluxBregman_def, hφ.fluxBregman_zero_right j, hφ.fluxBregman_zero_left j, hf_eq,
    P.dissipationRate_apply, P.primalPot_apply]; ring

/-- Exact ray integral representation `P.dissipationRate x j = ∫_0^1 ‖j‖²_{g^J_{x, τ j}} dτ` at
`j = P.constitutiveFlux x`. -/
theorem PerturbedHypergraphSystem.dissipationRate_eq_integral_fluxMetricNormSq
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    (hψ : ContDiff ℝ 2 (legendreDual (P.dualPot x))) {j : EuclideanSpace ℝ E}
    (hj : j = P.constitutiveFlux x) :
    P.dissipationRate x j = ∫ τ in (0 : ℝ)..1, fluxMetricNormSq (P.dualPot x) (τ • j) j := by
  rw [P.dissipationRate_eq_two_mul_symmFluxBregman hx hj,
    symmFluxBregman_eq_half_integral hψ j 0]
  simp only [smul_zero, add_zero, sub_zero]; ring

/-- **Sharp Thermodynamic Uncertainty Relation**: if `j = P.constitutiveFlux x` and
`‖j‖_{g^J_{x, j}} ≤ ‖j‖_{g^J_{x, τ j}}` holds for all `τ ∈ [0, 1]`, then
`relativePrecision (P.dualPot x) j ≤ P.dissipationRate x j`. -/
theorem PerturbedHypergraphSystem.relativePrecision_le_dissipationRate
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    (hψ : ContDiff ℝ 2 (legendreDual (P.dualPot x))) {j : EuclideanSpace ℝ E}
    (hj : j = P.constitutiveFlux x)
    (hray : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      fluxMetricNorm (P.dualPot x) j j ≤ fluxMetricNorm (P.dualPot x) (τ • j) j) :
    relativePrecision (P.dualPot x) j ≤ P.dissipationRate x j := by
  have hconv : ConvexOn ℝ Set.univ (legendreDual (P.dualPot x)) :=
    (P.isDissipation x hx).strictConvexOn_legendreDual.convexOn
  have hcont_rhs : Continuous (fun τ : ℝ ↦ fluxMetricNormSq (P.dualPot x) (τ • j) j) := by
    have heq : (fun τ : ℝ ↦ fluxMetricNormSq (P.dualPot x) (τ • j) j) =
        fun τ ↦ ⟪fluxMetricOp (P.dualPot x) (τ • j) j, j⟫_ℝ :=
      funext fun τ ↦ fluxMetricNormSq_eq_inner_fluxMetricOp hψ (τ • j) j
    rw [heq]
    exact (((continuous_fluxMetricOp hψ).comp
      (continuous_id.smul continuous_const)).clm_apply continuous_const).inner continuous_const
  have hmono : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      fluxMetricNormSq (P.dualPot x) j j ≤ fluxMetricNormSq (P.dualPot x) (τ • j) j := fun τ hτ ↦
    (fluxMetricNorm_le_iff_fluxMetricNormSq_le hconv hψ j j (τ • j) j).mp (hray τ hτ)
  have hint := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_const (μ := volume)) (hcont_rhs.intervalIntegrable 0 1) hmono
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint
  rw [relativePrecision_apply, P.dissipationRate_eq_integral_fluxMetricNormSq hx hψ hj]
  exact hint

end TURSystem

/-! ### 2. Thermodynamic Speed Limits and Thermodynamic Area -/

section SpeedLimits

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Trajectory action `∫_0^T ∫_0^1 ‖j(t)‖_{g^J_{x(t), τ j(t)}} dτ dt` on `[0, T]`. -/
def trajectoryAction (P : PerturbedHypergraphSystem V E) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ V) (j : ℝ → EuclideanSpace ℝ E) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..1, fluxMetricNorm (P.dualPot (x t)) (τ • j t) (j t)

theorem trajectoryAction_def (P : PerturbedHypergraphSystem V E) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ V) (j : ℝ → EuclideanSpace ℝ E) :
    trajectoryAction P T x j =
      ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..1, fluxMetricNorm (P.dualPot (x t)) (τ • j t) (j t) := by
  rw [trajectoryAction]

/-- An admissible state-flux curve `(x, j)` connecting `x₀` to `xT` over `[0, T]` under the
hypergraph continuity equation `x'(t) = -div_H j(t)`. -/
structure IsAdmissibleCurve (P : PerturbedHypergraphSystem V E) (T : ℝ)
    (x₀ xT : EuclideanSpace ℝ V) (x : ℝ → EuclideanSpace ℝ V)
    (j : ℝ → EuclideanSpace ℝ E) : Prop where
  /-- Continuous differentiability ($C^1$) of the state curve `x`. -/
  contDiff_state : ContDiff ℝ 1 x
  /-- Continuity of the edge flux curve `j`. -/
  continuous_flux : Continuous j
  /-- Membership `x(t) ∈ P.stateSet` throughout `[0, T]`. -/
  mem_stateSet : ∀ t ∈ Set.Icc 0 T, x t ∈ P.stateSet
  /-- Initial state condition `x(0) = x₀`. -/
  init_eq : x 0 = x₀
  /-- Terminal state condition `x(T) = xT`. -/
  term_eq : x T = xT
  /-- Hypergraph continuity equation `x'(t) = -div_H j(t)` on `[0, T]`. -/
  continuity_eq : ∀ t ∈ Set.Icc 0 T, deriv x t = -P.hypergraph.divH (j t)
  /-- Joint continuity of `(t, τ) ↦ ‖j(t)‖²_{g^J_{x(t), τ j(t)}}` on `[0, T] × [0, 1]`. -/
  continuousOn_metricNormSq :
    ContinuousOn (fun p : ℝ × ℝ ↦ fluxMetricNormSq (P.dualPot (x p.1)) (p.2 • j p.1) (j p.1))
      (Set.Icc 0 T ×ˢ Set.Icc 0 1)

/-- Thermodynamic area `A_{x₀ : xT}` defined as the infimum of `trajectoryAction P T x j` over all
admissible curves connecting `x₀` to `xT` in time `T`. -/
def thermodynamicArea (P : PerturbedHypergraphSystem V E) (T : ℝ)
    (x₀ xT : EuclideanSpace ℝ V) : ℝ :=
  sInf {A : ℝ | ∃ x j, IsAdmissibleCurve P T x₀ xT x j ∧ A = trajectoryAction P T x j}

theorem thermodynamicArea_def (P : PerturbedHypergraphSystem V E) (T : ℝ)
    (x₀ xT : EuclideanSpace ℝ V) :
    thermodynamicArea P T x₀ xT =
      sInf {A : ℝ | ∃ x j, IsAdmissibleCurve P T x₀ xT x j ∧ A = trajectoryAction P T x j} := by
  rw [thermodynamicArea]

private theorem continuousOn_parametric_intervalIntegral {T : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..1, F (t, τ)) (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have huc : UniformContinuousOn F (Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
  have hslice : ∀ s ∈ Set.Icc 0 T, ContinuousOn (fun τ ↦ F (s, τ)) (Set.Icc 0 1) := fun s hs ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hs, hτ⟩
  have hint_t : IntervalIntegrable (fun τ ↦ F (t, τ)) volume 0 1 :=
    (hslice t ht).intervalIntegrable_of_Icc zero_le_one
  have hint_t₀ : IntervalIntegrable (fun τ ↦ F (t₀, τ)) volume 0 1 :=
    (hslice t₀ ht₀).intervalIntegrable_of_Icc zero_le_one
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_t hint_t₀]
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun τ ↦ F (t, τ) - F (t₀, τ)) (C := ε / 2) fun τ hτ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have hτ_cc : τ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hτ
      have hd_pair : dist (t, τ) (t₀, τ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact htd
      rw [← dist_eq_norm]
      exact (hdist (t, τ) ⟨ht, hτ_cc⟩ (t₀, τ) ⟨ht₀, hτ_cc⟩ hd_pair).le
  have hlen : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [hlen, mul_one] at hnorm_le
  exact lt_of_le_of_lt hnorm_le (half_lt_self hε)

private theorem sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ s in a..b, g s) ^ 2 ≤ (b - a) * ∫ s in a..b, g s ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  set I := ∫ s in a..b, g s; set c := I / (b - a)
  have hg_int : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hg2_int : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hnonneg : 0 ≤ ∫ s in a..b, (g s - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg (g s - c)
  have hexpand : (fun s ↦ (g s - c) ^ 2) = fun s ↦ (g s ^ 2 - (2 * c) * g s) + c ^ 2 := by
    ext s; ring
  rw [hexpand, intervalIntegral.integral_add (hg2_int.sub (hg_int.const_mul (2 * c)))
    (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_sub hg2_int (hg_int.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  have hsimp : (∫ s in a..b, g s ^ 2) - 2 * c * I + (b - a) * c ^ 2 =
      (∫ s in a..b, g s ^ 2) - I ^ 2 / (b - a) := by
    simp only [c]; field_simp [hba_pos.ne']; ring
  change 0 ≤ (∫ s in a..b, g s ^ 2) - 2 * c * I + (b - a) * c ^ 2 at hnonneg
  rw [hsimp, sub_nonneg, div_le_iff₀ hba_pos] at hnonneg; linarith

/-- Double-integral representation of total dissipation along `j(t) = P.constitutiveFlux (x(t))`. -/
theorem PerturbedHypergraphSystem.totalDissipation_eq_double_integral
    (P : PerturbedHypergraphSystem V E) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E}
    (hx : ∀ t ∈ Set.Icc 0 T, x t ∈ P.stateSet)
    (hj : ∀ t ∈ Set.Icc 0 T, j t = P.constitutiveFlux (x t))
    (hC2 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (legendreDual (P.dualPot (x t)))) :
    P.totalDissipation x j T =
      ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..1, fluxMetricNormSq (P.dualPot (x t)) (τ • j t) (j t) := by
  rw [P.totalDissipation_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT] at ht
  exact P.dissipationRate_eq_integral_fluxMetricNormSq (hx t ht) (hC2 t ht) (hj t ht)

theorem PerturbedHypergraphSystem.intervalIntegrable_dissipationRate_of_continuousOn
    (P : PerturbedHypergraphSystem V E) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E}
    (hx : ∀ t ∈ Set.Icc 0 T, x t ∈ P.stateSet)
    (hj : ∀ t ∈ Set.Icc 0 T, j t = P.constitutiveFlux (x t))
    (hC2 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (legendreDual (P.dualPot (x t))))
    (hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fluxMetricNormSq (P.dualPot (x p.1)) (p.2 • j p.1) (j p.1))
      (Set.Icc 0 T ×ˢ Set.Icc 0 1)) :
    IntervalIntegrable (fun t ↦ P.dissipationRate (x t) (j t)) volume 0 T := by
  have hparam : IntervalIntegrable
      (fun t ↦ ∫ τ in (0 : ℝ)..1, fluxMetricNormSq (P.dualPot (x t)) (τ • j t) (j t))
      volume 0 T :=
    (continuousOn_parametric_intervalIntegral hcont).intervalIntegrable_of_Icc hT
  refine hparam.congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hT] at ht
  have ht_cc : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
  exact (P.dissipationRate_eq_integral_fluxMetricNormSq
    (hx t ht_cc) (hC2 t ht_cc) (hj t ht_cc)).symm

/-- Iterated Cauchy-Schwarz bound on `[0, T] × [0, 1]`:
`trajectoryAction P T x j ^ 2 ≤ T * ∫_0^T ∫_0^1 ‖j(t)‖²_{g^J_{x(t), τ j(t)}} dτ dt`. -/
theorem trajectoryAction_sq_le (P : PerturbedHypergraphSystem V E) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E}
    (hx : ∀ t ∈ Set.Icc 0 T, x t ∈ P.stateSet)
    (hC2 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (legendreDual (P.dualPot (x t))))
    (hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fluxMetricNormSq (P.dualPot (x p.1)) (p.2 • j p.1) (j p.1))
      (Set.Icc 0 T ×ˢ Set.Icc 0 1)) :
    trajectoryAction P T x j ^ 2 ≤
      T * ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..1,
        fluxMetricNormSq (P.dualPot (x t)) (τ • j t) (j t) := by
  let Fsq : ℝ × ℝ → ℝ := fun p ↦ fluxMetricNormSq (P.dualPot (x p.1)) (p.2 • j p.1) (j p.1)
  let F : ℝ × ℝ → ℝ := fun p ↦ fluxMetricNorm (P.dualPot (x p.1)) (p.2 • j p.1) (j p.1)
  have hF_cont : ContinuousOn F (Set.Icc 0 T ×ˢ Set.Icc 0 1) := by
    have hF_eq : F = fun p ↦ Real.sqrt (Fsq p) := funext fun _ ↦ fluxMetricNorm_def _ _ _
    rw [hF_eq]; exact Real.continuous_sqrt.comp_continuousOn hcont
  have hg_cont : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..1, F (t, τ)) (Set.Icc 0 T) :=
    continuousOn_parametric_intervalIntegral hF_cont
  have hgsq_cont : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..1, Fsq (t, τ)) (Set.Icc 0 T) :=
    continuousOn_parametric_intervalIntegral hcont
  have houter := sq_intervalIntegral_le hT hg_cont; rw [sub_zero] at houter
  have hinner_le : ∀ t ∈ Set.Icc 0 T,
      (∫ τ in (0 : ℝ)..1, F (t, τ)) ^ 2 ≤ ∫ τ in (0 : ℝ)..1, Fsq (t, τ) := fun t ht ↦ by
    have hslice : ContinuousOn (fun τ ↦ F (t, τ)) (Set.Icc 0 1) :=
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨ht, hτ⟩
    have hcs1 := sq_intervalIntegral_le zero_le_one hslice; rw [sub_zero, one_mul] at hcs1
    have hconv : ConvexOn ℝ Set.univ (legendreDual (P.dualPot (x t))) :=
      (P.isDissipation (x t) (hx t ht)).strictConvexOn_legendreDual.convexOn
    have hsq_eq : Set.EqOn (fun τ ↦ F (t, τ) ^ 2) (fun τ ↦ Fsq (t, τ)) (Set.uIcc 0 1) :=
      fun τ _ ↦ sq_fluxMetricNorm hconv (hC2 t ht) (τ • j t) (j t)
    rwa [intervalIntegral.integral_congr hsq_eq] at hcs1
  have hint_g2 : IntervalIntegrable (fun t ↦ (∫ τ in (0 : ℝ)..1, F (t, τ)) ^ 2) volume 0 T :=
    (hg_cont.pow 2).intervalIntegrable_of_Icc hT
  have hint_gsq : IntervalIntegrable (fun t ↦ ∫ τ in (0 : ℝ)..1, Fsq (t, τ)) volume 0 T :=
    hgsq_cont.intervalIntegrable_of_Icc hT
  have hint_mono := intervalIntegral.integral_mono_on hT hint_g2 hint_gsq hinner_le
  rw [trajectoryAction_def]
  exact le_trans houter (mul_le_mul_of_nonneg_left hint_mono hT)

theorem trajectoryAction_nonneg (P : PerturbedHypergraphSystem V E) {T : ℝ} (hT : 0 ≤ T)
    (x : ℝ → EuclideanSpace ℝ V) (j : ℝ → EuclideanSpace ℝ E) :
    0 ≤ trajectoryAction P T x j := by
  rw [trajectoryAction_def]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ fluxMetricNorm_nonneg _ _ _

theorem bddBelow_trajectoryAction_set (P : PerturbedHypergraphSystem V E) {T : ℝ} (hT : 0 ≤ T)
    (x₀ xT : EuclideanSpace ℝ V) :
    BddBelow {A : ℝ | ∃ x j, IsAdmissibleCurve P T x₀ xT x j ∧ A = trajectoryAction P T x j} := by
  refine ⟨0, ?_⟩; rintro _ ⟨x, j, _, rfl⟩; exact trajectoryAction_nonneg P hT x j

theorem thermodynamicArea_nonneg (P : PerturbedHypergraphSystem V E) {T : ℝ} (hT : 0 ≤ T)
    (x₀ xT : EuclideanSpace ℝ V) : 0 ≤ thermodynamicArea P T x₀ xT := by
  rw [thermodynamicArea_def]
  set S := {A : ℝ | ∃ x j, IsAdmissibleCurve P T x₀ xT x j ∧ A = trajectoryAction P T x j}
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sInf_empty]
  · refine le_csInf hne ?_; rintro _ ⟨x, j, _, rfl⟩; exact trajectoryAction_nonneg P hT x j

theorem IsAdmissibleCurve.thermodynamicArea_le {P : PerturbedHypergraphSystem V E} {T : ℝ}
    (hT : 0 ≤ T) {x₀ xT : EuclideanSpace ℝ V} {x : ℝ → EuclideanSpace ℝ V}
    {j : ℝ → EuclideanSpace ℝ E} (hadm : IsAdmissibleCurve P T x₀ xT x j) :
    thermodynamicArea P T x₀ xT ≤ trajectoryAction P T x j := by
  rw [thermodynamicArea_def]
  exact csInf_le (bddBelow_trajectoryAction_set P hT x₀ xT) ⟨x, j, hadm, rfl⟩

/-- **Sharp Thermodynamic Speed Limit (product form)**:
`thermodynamicArea P T x₀ xT ^ 2 ≤ T * P.totalDissipation x j T`. -/
theorem PerturbedHypergraphSystem.thermodynamicArea_sq_le_mul_totalDissipation
    (P : PerturbedHypergraphSystem V E) {T : ℝ} (hT : 0 ≤ T) {x₀ xT : EuclideanSpace ℝ V}
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E}
    (hadm : IsAdmissibleCurve P T x₀ xT x j)
    (hj : ∀ t ∈ Set.Icc 0 T, j t = P.constitutiveFlux (x t))
    (hC2 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (legendreDual (P.dualPot (x t)))) :
    thermodynamicArea P T x₀ xT ^ 2 ≤ T * P.totalDissipation x j T := by
  have harea_le : thermodynamicArea P T x₀ xT ^ 2 ≤ trajectoryAction P T x j ^ 2 :=
    pow_le_pow_left₀ (thermodynamicArea_nonneg P hT x₀ xT) (hadm.thermodynamicArea_le hT) 2
  have hcs := trajectoryAction_sq_le P hT hadm.mem_stateSet hC2 hadm.continuousOn_metricNormSq
  rw [← P.totalDissipation_eq_double_integral hT hadm.mem_stateSet hj hC2] at hcs
  exact le_trans harea_le hcs

/-- **Sharp Thermodynamic Speed Limit (quotient form)**: when `0 < P.totalDissipation x j T`,
`thermodynamicArea P T x₀ xT ^ 2 / P.totalDissipation x j T ≤ T`. -/
theorem PerturbedHypergraphSystem.thermodynamicArea_sq_div_totalDissipation_le
    (P : PerturbedHypergraphSystem V E) {T : ℝ} (hT : 0 ≤ T) {x₀ xT : EuclideanSpace ℝ V}
    {x : ℝ → EuclideanSpace ℝ V} {j : ℝ → EuclideanSpace ℝ E}
    (hadm : IsAdmissibleCurve P T x₀ xT x j)
    (hj : ∀ t ∈ Set.Icc 0 T, j t = P.constitutiveFlux (x t))
    (hC2 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (legendreDual (P.dualPot (x t))))
    (hpos : 0 < P.totalDissipation x j T) :
    thermodynamicArea P T x₀ xT ^ 2 / P.totalDissipation x j T ≤ T := by
  rw [div_le_iff₀ hpos]
  exact P.thermodynamicArea_sq_le_mul_totalDissipation hT hadm hj hC2

end SpeedLimits

end Papers.arxiv_2510_27268
