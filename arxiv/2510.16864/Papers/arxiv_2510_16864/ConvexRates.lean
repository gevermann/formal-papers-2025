/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilard Csaba Laszlo, "Solving nonconvex optimization problems via a second order dynamical
system with unbounded damping", arXiv:2510.16864 (v1), https://arxiv.org/abs/2510.16864v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_16864.Rates

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

/-!
# Strongly Convex Superlinear Convergence Rates and Joint Domain Witnesses

Formalization of `Theorem \ref{ratestrconv}` (Section 5) of Szilárd Csaba László,
*Solving nonconvex optimization problems via a second order dynamical system with unbounded damping*
(`arXiv:2510.16864`), together with strong convexity prerequisites (coercivity, unique global
minimizer, unique critical point, Łojasiewicz exponent `1 / 2`) and concrete 2D intended-domain
joint non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2510_16864.coercive_of_strongConvexOn`: `μ`-strong convexity (`μ > 0`) implies
  coercivity (`Tendsto g (Bornology.cobounded H) atTop`).
* `Papers.arxiv_2510_16864.existsUnique_isMinOn_of_strongConvexOn`: existence and uniqueness of a
  global minimizer for any `μ`-strongly convex (`μ > 0`), `L`-smooth function on a
  finite-dimensional real Hilbert space.
* `Papers.arxiv_2510_16864.criticalPoints_eq_singleton_of_strongConvexOn`: `criticalPoints g`
  equals `{xStar}` when `xStar` is the global minimizer of a `μ`-strongly convex function.
* `Papers.arxiv_2510_16864.hasLojasiewiczExponentAt_half_of_strongConvexOn`: every `μ`-strongly
  convex (`μ > 0`), `L`-smooth function satisfies `HasLojasiewiczExponentAt g xStar (1 / 2)` at
  its minimizer `xStar`.
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.rate_of_strongConvexOn`,
  `Papers.arxiv_2510_16864.existsUnique_min_and_rate_of_strongConvexOn`:
  `Theorem \ref{ratestrconv}` proving the superlinear rate `‖x t - xStar‖ ≤ a₁ * exp (-a₂ * t ^ 2)`.
* `Papers.arxiv_2510_16864.joint_nonvacuity_euclidean2`: concrete non-degenerate 2D
  (`EuclideanSpace ℝ (Fin 2)`) joint satisfiability witness verifying all standing assumptions and
  conclusions simultaneously.

## Source correspondence

* `correctednewsys.tex`, Section 5:
  - `Theorem \ref{ratestrconv}` (lines 818–825):
    `IsStrongGlobalSolution.rate_of_strongConvexOn`,
    `existsUnique_min_and_rate_of_strongConvexOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_16864

section StrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Every `μ`-strongly convex (`μ > 0`), `L`-smooth function `g : H → ℝ` is coercive:
`g(u) → +∞` along `Bornology.cobounded H`. -/
theorem coercive_of_strongConvexOn {L μ : ℝ} {g : H → ℝ} {grad : H → H}
    (hμ : 0 < μ) (hsc : StrongConvexOn univ μ g) (hg : TauCeti.HasLipschitzGrad L g grad) :
    Tendsto g (Bornology.cobounded H) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let R : ℝ := max 1 ((|B - g 0| + ‖grad 0‖) / (μ / 2))
  filter_upwards [eventually_cobounded_le_norm (E := H) R] with u hu
  have h1_le : 1 ≤ ‖u‖ := (le_max_left _ _).trans hu
  have hdiv_le : (|B - g 0| + ‖grad 0‖) / (μ / 2) ≤ ‖u‖ := (le_max_right _ _).trans hu
  have hmul_le : |B - g 0| + ‖grad 0‖ ≤ (μ / 2) * ‖u‖ := by
    rwa [div_le_iff₀ (half_pos hμ), mul_comm] at hdiv_le
  have hdiff_ge : |B - g 0| ≤ (μ / 2) * ‖u‖ - ‖grad 0‖ := by linarith
  have hquad_ge : |B - g 0| ≤ ‖u‖ * ((μ / 2) * ‖u‖ - ‖grad 0‖) := by
    calc |B - g 0| = 1 * |B - g 0| := (one_mul _).symm
      _ ≤ ‖u‖ * |B - g 0| := mul_le_mul_of_nonneg_right h1_le (abs_nonneg _)
      _ ≤ ‖u‖ * ((μ / 2) * ‖u‖ - ‖grad 0‖) := mul_le_mul_of_nonneg_left hdiff_ge (norm_nonneg _)
  have hsc0 := hsc.add_inner_add_half_le_of_hasFDerivAt (hg.hasFDerivAt 0) u
  rw [sub_zero] at hsc0
  have hcs : -‖grad 0‖ * ‖u‖ ≤ ⟪grad 0, u⟫ := by
    have h1 := (abs_le.1 (abs_real_inner_le_norm (grad 0) u)).1
    linarith
  have hB_le : B - g 0 ≤ |B - g 0| := le_abs_self _
  nlinarith [show ‖u‖ * ((μ / 2) * ‖u‖ - ‖grad 0‖) = μ / 2 * ‖u‖ ^ 2 - ‖grad 0‖ * ‖u‖ by ring]

omit [CompleteSpace H] in
/-- Every `μ`-strongly convex (`μ > 0`), `L`-smooth function `g : H → ℝ` on a finite-dimensional
real Hilbert space `H` admits a unique global minimizer on `univ`. -/
theorem existsUnique_isMinOn_of_strongConvexOn [FiniteDimensional ℝ H]
    {L μ : ℝ} {g : H → ℝ} {grad : H → H}
    (hμ : 0 < μ) (hsc : StrongConvexOn univ μ g) (hg : TauCeti.HasLipschitzGrad L g grad) :
    ∃! xStar : H, IsMinOn g univ xStar := by
  have hcoerc := coercive_of_strongConvexOn hμ hsc hg
  let S : Set H := {u : H | g u ≤ g 0}
  have hS_bdd : Bornology.IsBounded S := by
    have hev : ∀ᶠ u in Bornology.cobounded H, g 0 < g u :=
      hcoerc.eventually (eventually_gt_atTop (g 0))
    rw [Metric.cobounded_eq_cocompact] at hev
    obtain ⟨K, hK_comp, hK⟩ := mem_cocompact.1 hev
    refine hK_comp.isBounded.subset fun u (hu : g u ≤ g 0) ↦ ?_
    by_contra huK
    exact (not_le_of_gt (hK huK)) hu
  have hS_comp : IsCompact S :=
    hS_bdd.isCompact_closure.of_isClosed_subset
      (isClosed_le hg.continuous continuous_const) subset_closure
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hS_comp.exists_isMinOn ⟨0, show g 0 ≤ g 0 from le_rfl⟩ hg.continuous.continuousOn
  have hxStar_univ : IsMinOn g univ xStar := fun y _ ↦ by
    by_cases hy : g y ≤ g 0
    · exact hxStar_min hy
    · have hx0 : g xStar ≤ g 0 := hxStar_mem
      exact hx0.trans (le_of_not_ge hy)
  refine ⟨xStar, hxStar_univ, fun y hy ↦ ?_⟩
  have hquad := hsc.half_mul_norm_sub_sq_le_of_isMin hxStar_univ y
  have hyx : g y ≤ g xStar := hy (mem_univ xStar)
  have hsq0 : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith [half_pos hμ]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))

/-- For a `μ`-strongly convex (`μ > 0`), `L`-smooth function `g : H → ℝ` with global minimizer
`xStar`, the critical-point set `criticalPoints g` is the singleton `{xStar}`. -/
theorem criticalPoints_eq_singleton_of_strongConvexOn {L μ : ℝ} {g : H → ℝ} {grad : H → H}
    (hμ : 0 < μ) (hsc : StrongConvexOn univ μ g) (hg : TauCeti.HasLipschitzGrad L g grad)
    {xStar : H} (hmin : IsMinOn g univ xStar) :
    criticalPoints g = {xStar} := by
  ext y
  rw [mem_criticalPoints_iff, mem_singleton_iff]
  constructor
  · intro hy
    rw [gradient_eq_of_hasLipschitzGrad hg] at hy
    have hsc_y := hsc.add_inner_add_half_le_of_hasFDerivAt (hg.hasFDerivAt y) xStar
    rw [hy, inner_zero_left, add_zero] at hsc_y
    have hmin_y : g xStar ≤ g y := hmin (mem_univ y)
    have hsq0 : ‖xStar - y‖ ^ 2 ≤ 0 := by nlinarith [half_pos hμ]
    exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))))).symm
  · rintro rfl
    rw [gradient_eq_of_hasLipschitzGrad hg]
    exact hg.grad_eq_zero_of_isMin hmin

/-- Every `μ`-strongly convex (`μ > 0`), `L`-smooth function `g : H → ℝ` satisfies the
Łojasiewicz property with exponent `θ = 1 / 2` at its global minimizer `xStar`. -/
theorem hasLojasiewiczExponentAt_half_of_strongConvexOn {L μ : ℝ} {g : H → ℝ} {grad : H → H}
    (hμ : 0 < μ) (hsc : StrongConvexOn univ μ g) (hg : TauCeti.HasLipschitzGrad L g grad)
    {xStar : H} (hmin : IsMinOn g univ xStar) :
    HasLojasiewiczExponentAt g xStar (1 / 2) := by
  let K : ℝ := Real.sqrt (1 / (2 * μ))
  have hK : 0 < K := Real.sqrt_pos.2 (by positivity)
  refine ⟨by norm_num, K, hK, 1, one_pos, fun u _ ↦ ?_⟩
  have hsc_u := hsc.add_inner_add_half_le_of_hasFDerivAt (hg.hasFDerivAt u) xStar
  have hmin_u : 0 ≤ g u - g xStar := sub_nonneg.2 (hmin (mem_univ u))
  have hinner_eq : -⟪grad u, xStar - u⟫ = ⟪grad u, u - xStar⟫ := by
    rw [← inner_neg_right, neg_sub]
  have hcs : ⟪grad u, u - xStar⟫ ≤ ‖grad u‖ * ‖u - xStar‖ := real_inner_le_norm _ _
  have hnorm_rev : ‖xStar - u‖ = ‖u - xStar‖ := norm_sub_rev _ _
  have hsq_comp : 0 ≤ (μ / 2) * (‖u - xStar‖ - ‖grad u‖ / μ) ^ 2 :=
    mul_nonneg (half_pos hμ).le (sq_nonneg _)
  have hexpand : (μ / 2) * (‖u - xStar‖ - ‖grad u‖ / μ) ^ 2 =
      (μ / 2) * ‖u - xStar‖ ^ 2 - ‖grad u‖ * ‖u - xStar‖ +
        (1 / (2 * μ)) * ‖grad u‖ ^ 2 := by
    field_simp [hμ.ne']
    ring
  have hquad_le : |g u - g xStar| ≤ (1 / (2 * μ)) * ‖grad u‖ ^ 2 := by
    rw [abs_of_nonneg hmin_u]
    rw [hnorm_rev] at hsc_u
    linarith
  have hrpow := Real.rpow_le_rpow (abs_nonneg _) hquad_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity : 0 ≤ 1 / (2 * μ)), Real.sqrt_sq (norm_nonneg _)] at hrpow
  rwa [← Real.sqrt_eq_rpow, gradient_eq_of_hasLipschitzGrad hg]

end StrongConvexity

section StronglyConvexRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Superlinear convergence rate for strongly convex objectives (`Theorem \ref{ratestrconv}`)**:
if `g : H → ℝ` is `μ`-strongly convex (`μ > 0`) and `L`-smooth on a finite-dimensional real
Hilbert space `H` with global minimizer `xStar`, then for every strong global solution `x` on
`[t₀, ∞)` (`t₀ > 0`, `λ > 0`, `γ > 0`), there exist `a₁, a₂, t' > 0` such that
`‖x t - xStar‖ ≤ a₁ * exp (-a₂ * t ^ 2)` for all `t ≥ t'`. -/
theorem IsStrongGlobalSolution.rate_of_strongConvexOn {L μ : ℝ} {g : H → ℝ} {grad : H → H}
    (hμ : 0 < μ) (hsc : StrongConvexOn univ μ g) (hg : TauCeti.HasLipschitzGrad L g grad)
    {xStar : H} (hmin : IsMinOn g univ xStar)
    {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    ∃ a₁ a₂ t' : ℝ,
      0 < a₁ ∧ 0 < a₂ ∧ 0 < t' ∧ ∀ t ≥ t', ‖x t - xStar‖ ≤ a₁ * Real.exp (-a₂ * t ^ 2) := by
  have hcoerc := coercive_of_strongConvexOn hμ hsc hg
  obtain ⟨hbdd_g, hbdd_x⟩ := hx.bddBelow_and_isBounded_of_coercive hg hcoerc ht₀ hlam hgamma
  obtain ⟨_, _, _, _, _, homega_crit⟩ := hx.asymptotic_regularity hg hbdd_g ht₀ hlam hgamma
  have hcrit_eq := criticalPoints_eq_singleton_of_strongConvexOn hμ hsc hg hmin
  have hω_sub : ODE.omegaLimitSet x ⊆ {xStar} := homega_crit.trans hcrit_eq.subset
  have hω_ne : (ODE.omegaLimitSet x).Nonempty := ODE.nonempty_omegaLimitSet_of_isBounded hbdd_x
  have hω_eq : ODE.omegaLimitSet x = {xStar} := by
    apply Subset.antisymm hω_sub
    obtain ⟨y, hy⟩ := hω_ne
    have hy_eq : y = xStar := hω_sub hy
    rwa [singleton_subset_iff, ← hy_eq]
  have hdist := ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd_x
  rw [hω_eq] at hdist
  have hx_lim : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact hdist.congr fun t ↦ Metric.infDist_singleton
  have hloj := hasLojasiewiczExponentAt_half_of_strongConvexOn hμ hsc hg hmin
  obtain ⟨a₁, a₂, _, _, t', ha₁, ha₂, _, _, ht', hb, _⟩ :=
    hx.rate_of_lojasiewicz hg hbdd_g ht₀ hlam hgamma hx_lim
      (by norm_num : (1 / 2 : ℝ) ∈ Ico (1 / 2) 1) hloj
  exact ⟨a₁, a₂, t', ha₁, ha₂, ht', hb rfl⟩

/-- Combined existence and uniqueness of both the global minimizer `xStar` and the strong global
trajectory `x`, together with the superlinear rate `‖x t - xStar‖ ≤ a₁ * exp (-a₂ * t ^ 2)`,
under strong convexity (`Theorem \ref{uniq}` + `Theorem \ref{ratestrconv}`). -/
theorem existsUnique_min_and_rate_of_strongConvexOn {L μ : ℝ} {g : H → ℝ} {grad : H → H}
    (hμ : 0 < μ) (hsc : StrongConvexOn univ μ g) (hg : TauCeti.HasLipschitzGrad L g grad)
    {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (u₀ v₀ : H) :
    ∃! xStar : H, IsMinOn g univ xStar ∧
      ∃ x : ℝ → H,
        IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x ∧
        (∀ y : ℝ → H, IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ y → EqOn y x (Ici t₀)) ∧
        ∃ a₁ a₂ t' : ℝ,
          0 < a₁ ∧ 0 < a₂ ∧ 0 < t' ∧ ∀ t ≥ t', ‖x t - xStar‖ ≤ a₁ * Real.exp (-a₂ * t ^ 2) := by
  obtain ⟨xStar, hmin, hmin_uniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hsc hg
  obtain ⟨x, hx_sol, hx_uniq⟩ := existsUnique_isStrongGlobalSolution hg ht₀ hlam hgamma u₀ v₀
  obtain ⟨a₁, a₂, t', ha₁, ha₂, ht', hrate⟩ :=
    hx_sol.rate_of_strongConvexOn hμ hsc hg hmin ht₀ hlam hgamma
  exact ⟨xStar, ⟨hmin, x, hx_sol, hx_uniq, a₁, a₂, t', ha₁, ha₂, ht', hrate⟩,
    fun y hy ↦ hmin_uniq y hy.1⟩

end StronglyConvexRates

section Witnesses

/-- The quadratic potential `x ↦ ‖x‖ ^ 2 / 2` on any inner product space is `1`-strongly convex on
`univ`. -/
theorem strongConvexOn_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    StrongConvexOn (univ : Set H) 1 (fun x : H ↦ ‖x‖ ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex]
  have hconst : (fun x : H ↦ ‖x‖ ^ 2 / 2 - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext x; ring
  rw [hconst]
  exact convexOn_const 0 convex_univ

/-- Coordinate semialgebraicity of `x ↦ ‖x‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isSemialgebraicMap_half_norm_sq (n : ℕ) :
    TauCeti.IsSemialgebraicMap
      (fun u : Fin n → ℝ ↦ fun (_ : Unit) ↦
        ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / 2) := by
  let P : Unit → MvPolynomial (Fin n) ℝ :=
    fun _ ↦ MvPolynomial.C (1 / 2 : ℝ) * ∑ i : Fin n, MvPolynomial.X i ^ 2
  convert TauCeti.isSemialgebraicMap_eval P using 1
  ext u _
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [P, map_mul, MvPolynomial.eval_C, map_sum, map_pow, MvPolynomial.eval_X]
  change (∑ i : Fin n, u i ^ 2) / 2 = 1 / 2 * ∑ i : Fin n, u i ^ 2
  ring

/-- Concrete non-degenerate 2D intended-domain joint non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)`: for `g(x) = ‖x‖ ^ 2 / 2` (`L = 1`, `μ = 1`), `t₀ = 1`, `λ = 1`,
`γ = 1`, and non-zero initial position/velocity `u₀ = (1, 0)`, `v₀ = (0, 1)`, the hypotheses of
every main theorem hold jointly on a non-stationary strong global trajectory `x`, yielding
uniqueness, regularity, finite-length `L¹` integrability, convergence `x(t) → 0`, and the
superlinear rate `‖x(t)‖ ≤ a₁ * exp (-a₂ * t ^ 2)`. -/
theorem joint_nonvacuity_euclidean2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let g : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let u₀ : E := WithLp.toLp 2 ![1, 0]
    let v₀ : E := WithLp.toLp 2 ![0, 1]
    u₀ ≠ 0 ∧ v₀ ≠ 0 ∧
      IsMinOn g univ 0 ∧ criticalPoints g = {0} ∧
      HasLojasiewiczExponentAt g 0 (1 / 2) ∧
      HasLojasiewiczExponentAt (regEnergy g) (WithLp.toLp 2 (0, 0)) (1 / 2) ∧
      ∃ x : ℝ → E,
        IsStrongGlobalSolution g 1 1 1 u₀ v₀ x ∧
        (∀ y : ℝ → E, IsStrongGlobalSolution g 1 1 1 u₀ v₀ y → EqOn y x (Ici 1)) ∧
        x 1 = u₀ ∧ deriv x 1 = v₀ ∧
        IntegrableOn (deriv x) (Ici 1) ∧
        IntegrableOn (fun t ↦ (1 / t) • deriv (deriv x) t) (Ici 1) ∧
        Tendsto x atTop (𝓝 0) ∧
        ∃ a₁ a₂ t' : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < t' ∧
          ∀ t ≥ t', ‖x t - 0‖ ≤ a₁ * Real.exp (-a₂ * t ^ 2) := by
  intro E g u₀ v₀
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun w : E ↦ w 0) h
    simp [u₀] at h0
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    have h1 := congrArg (fun w : E ↦ w 1) h
    simp [v₀] at h1
  have hg : TauCeti.HasLipschitzGrad (1 : ℝ) g id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hsc : StrongConvexOn (univ : Set E) 1 g := strongConvexOn_half_norm_sq
  have hmin0 : IsMinOn g univ 0 := fun x _ ↦ by
    change (‖(0 : E)‖ ^ 2 / 2 : ℝ) ≤ ‖x‖ ^ 2 / 2
    rw [norm_zero, zero_pow two_ne_zero, zero_div]
    positivity
  have hcrit0 : criticalPoints g = {0} :=
    criticalPoints_eq_singleton_of_strongConvexOn one_pos hsc hg hmin0
  have hloj0 : HasLojasiewiczExponentAt g 0 (1 / 2) :=
    hasLojasiewiczExponentAt_half_of_strongConvexOn one_pos hsc hg hmin0
  have hdiff0 : ∀ᶠ u in 𝓝 (0 : E), DifferentiableAt ℝ g u :=
    Eventually.of_forall fun u ↦ (hg.hasFDerivAt u).differentiableAt
  have hloj_reg0 : HasLojasiewiczExponentAt (regEnergy g) (WithLp.toLp 2 (0, 0)) (1 / 2) :=
    hloj0.regEnergy_diag hdiff0 (by norm_num)
  obtain ⟨x, hx_sol, hx_uniq⟩ :=
    existsUnique_isStrongGlobalSolution hg one_pos one_pos one_pos u₀ v₀
  have hcoerc : Tendsto g (Bornology.cobounded E) atTop :=
    coercive_of_strongConvexOn one_pos hsc hg
  obtain ⟨hbdd_g, hbdd_x⟩ :=
    hx_sol.bddBelow_and_isBounded_of_coercive hg hcoerc one_pos one_pos one_pos
  obtain ⟨hdx_L1, hddx_L1, ⟨xBar, hxBar_crit, hx_lim⟩⟩ :=
    hx_sol.converges_of_isSemialgebraic hg (isSemialgebraicMap_half_norm_sq 2) hbdd_g
      one_pos one_pos one_pos hbdd_x
  have hxBar0 : xBar = 0 := by rwa [hcrit0, mem_singleton_iff] at hxBar_crit
  rw [hxBar0] at hx_lim
  obtain ⟨a₁, a₂, t', ha₁, ha₂, ht', hrate⟩ :=
    hx_sol.rate_of_strongConvexOn one_pos hsc hg hmin0 one_pos one_pos one_pos
  exact ⟨hu₀_ne, hv₀_ne, hmin0, hcrit0, hloj0, hloj_reg0, x, hx_sol, hx_uniq,
    hx_sol.apply_t₀, hx_sol.deriv_t₀, hdx_L1, hddx_L1, hx_lim, a₁, a₂, t', ha₁, ha₂, ht', hrate⟩

end Witnesses

end Papers.arxiv_2510_16864

end
