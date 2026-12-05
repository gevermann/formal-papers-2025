module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08134.BalanceLaws
public import Papers.arxiv_2510_08134.ConsistencyTaylor
public import Papers.arxiv_2510_08134.StabilityAnalysis
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 3: Nessyahu–Tadmor Integral Derivation and CS-EBT2 Scheme (`arXiv:2510.08134`)

Formalization of Section 3 (Methodology) of S. Sahu, E. Macca, and R. Samala, *Semi-Implicit
Central scheme for Hyperbolic Systems of Balance Laws with Relaxed Source Term*
(`arXiv:2510.08134`, `manuscript.tex`), under standard Lean axioms.

## Main declarations

- **MinMod limiter & piecewise-linear reconstruction**: `discreteMinmodSlope`, `vecMinmod`,
  `vecMinmodGridSlope`, `piecewiseLinearInterp`, `piecewiseLinearInterp_affine`,
  `cellAverageInt_piecewiseLinearInterp`, `nt_staggered_reconstruction_integral`,
  `nt_staggered_reconstruction_integral_cells`.
- **Exact spacetime balance-law integration**: `classicalScalarBalance_spacetime_integral`,
  `classicalScalarBalance_spacetime_integral_of_contDiff`, `classicalScalarBalance_cell_integral`.
- **Backward semi-implicit Taylor source approximation & quadrature consistency**:
  `csEbt2SourceApprox`, `csEbt2SystemSourceApprox`, `trapezoidal_integral_isBigO`,
  `midpoint_time_integral_isBigO`, `midpoint_cell_average_isBigO`,
  `backwardTaylor_source_isBigO`, `csEbt2SourceApprox_time_consistency_isBigO`,
  `csEbt2SourceApprox_eq_integral_isBigO`, `csEbt2SourceApprox_spacetime_isBigO`.
- **CS-EBT2 predictor–corrector scheme**: `IsCsEbt2ScalarPredictor`, `IsCsEbt2ScalarCorrector`,
  `IsCsEbt2SystemPredictor`, `IsCsEbt2SystemCorrector`, `csEbt2Scalar_const_equilibrium`,
  `csEbt2System_const_equilibrium`, `jinXin_csEbt2System_equilibrium`,
  `isCsEbt2ScalarCorrector_zero_source_iff_conservativeUpdate`,
  `sum_Icc_csEbt2ScalarCorrector_zero_source`,
  `isCsEbt2SystemCorrector_zero_source_iff_conservativeUpdate`,
  `isCsEbt2ScalarPredictor_const_iff_ode`, `isCsEbt2ScalarCorrector_const_iff_odePde`,
  `isCsEbt2SystemPredictor_const_iff_ode`, `isCsEbt2SystemCorrector_const_iff_odePde`,
  `exists_nontrivial_csEbt2Scalar_step`.

## Source correspondence

- `manuscript.tex`, Section 3 (`\eqref{eq:minmod}`,
  `\eqref{eq:linint}`, `\eqref{eq:mainnum}`, `\eqref{eq:source}`, `\label{CSEBT2:scheme}`).
-/

public section

namespace Papers.arxiv_2510_08134

noncomputable section

open NumericalAnalysis.FiniteVolume MeasureTheory Set Filter Matrix
open scoped Asymptotics Topology

/-! ### 1. MinMod Grid Slopes, Piecewise-Linear Interpolant, and NT Staggered Integral -/

section Reconstruction

/-- Discrete MinMod slope $\mathrm{MM}(u_{i+1} - u_i, u_i - u_{i-1})$ on a 1D uniform grid. -/
def discreteMinmodSlope (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  minmod (u (i + 1) - u i) (u i - u (i - 1))

theorem discreteMinmodSlope_def (u : ℤ → ℝ) (i : ℤ) :
    discreteMinmodSlope u i = minmod (u (i + 1) - u i) (u i - u (i - 1)) := by rfl

@[simp] theorem discreteMinmodSlope_const (c : ℝ) (i : ℤ) :
    discreteMinmodSlope (fun _ ↦ c) i = 0 := by simp [discreteMinmodSlope_def]

/-- Relation between `discreteMinmodSlope` and `minmodSlope` for positive mesh width `dx`. -/
theorem discreteMinmodSlope_eq_dx_mul_minmodSlope {dx : ℝ} (hdx : 0 < dx) (u : ℤ → ℝ) (i : ℤ) :
    discreteMinmodSlope u i = dx * minmodSlope dx (u (i - 1)) (u i) (u (i + 1)) := by
  rw [discreteMinmodSlope_def, minmod_comm, dx_mul_minmodSlope hdx]

/-- Relation between `discreteMinmodSlope` and `forwardDiff` / `backwardDiff` for `0 < dx`. -/
theorem discreteMinmodSlope_eq_dx_mul_minmod_diffs {dx : ℝ} (hdx : 0 < dx) (u : ℤ → ℝ) (i : ℤ) :
    discreteMinmodSlope u i = dx * minmod (forwardDiff dx u i) (backwardDiff dx u i) := by
  rw [discreteMinmodSlope_def, forwardDiff_def, backwardDiff_def, smul_eq_mul, smul_eq_mul,
    show dx⁻¹ * (u (i + 1) - u i) = (u (i + 1) - u i) / dx by ring,
    show dx⁻¹ * (u i - u (i - 1)) = (u i - u (i - 1)) / dx by ring, minmod_div_of_pos hdx]
  field_simp [hdx.ne']

/-- Agreement of `discreteMinmodSlope` on `j ↦ u (cellCenter dx j)` with `minmodGridSlope`. -/
theorem discreteMinmodSlope_grid_eq (u : ℝ → ℝ) (dx : ℝ) (i : ℤ) :
    discreteMinmodSlope (fun j ↦ u (cellCenter dx j)) i =
      minmodGridSlope u dx (cellCenter dx i) := by
  rw [discreteMinmodSlope_def, minmodGridSlope_def, cellCenter_def, cellCenter_def,
    cellCenter_def, Int.cast_add, Int.cast_sub, Int.cast_one]
  congr 2 <;> ring_nf

/-- Componentwise MinMod limiter on `Fin d → ℝ`. -/
def vecMinmod {d : ℕ} (a b : Fin d → ℝ) (k : Fin d) : ℝ := minmod (a k) (b k)

section
variable {d : ℕ}
theorem vecMinmod_def (a b : Fin d → ℝ) : vecMinmod a b = fun k ↦ minmod (a k) (b k) := by rfl
@[simp, grind =] theorem vecMinmod_apply (a b : Fin d → ℝ) (k : Fin d) :
    vecMinmod a b k = minmod (a k) (b k) := by rfl
@[simp, grind =] theorem vecMinmod_self (a : Fin d → ℝ) : vecMinmod a a = a := by ext k; simp
@[simp, grind =] theorem vecMinmod_zero_left (b : Fin d → ℝ) : vecMinmod 0 b = 0 := by ext k; simp
@[simp, grind =] theorem vecMinmod_zero_right (a : Fin d → ℝ) :
    vecMinmod a 0 = 0 := by ext k; simp
theorem vecMinmod_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a b : Fin d → ℝ) :
    vecMinmod (c • a) (c • b) = c • vecMinmod a b := by
  ext k; simp [minmod_mul_of_nonneg hc]
end

/-- Componentwise MinMod grid slope for vector-valued spatial profiles `U : ℝ → Fin d → ℝ`. -/
def vecMinmodGridSlope {d : ℕ} (U : ℝ → Fin d → ℝ) (dx y : ℝ) (k : Fin d) : ℝ :=
  minmodGridSlope (fun z ↦ U z k) dx y

section
variable {d : ℕ}
theorem vecMinmodGridSlope_def (U : ℝ → Fin d → ℝ) (dx y : ℝ) :
    vecMinmodGridSlope U dx y = fun k ↦ minmodGridSlope (fun z ↦ U z k) dx y := by rfl
@[simp, grind =] theorem vecMinmodGridSlope_apply (U : ℝ → Fin d → ℝ) (dx y : ℝ) (k : Fin d) :
    vecMinmodGridSlope U dx y k = minmodGridSlope (fun z ↦ U z k) dx y := by rfl
@[simp, grind =] theorem vecMinmodGridSlope_zero_dx (U : ℝ → Fin d → ℝ) (y : ℝ) :
    vecMinmodGridSlope U 0 y = 0 := by ext k; simp
@[simp] theorem vecMinmodGridSlope_const (c : Fin d → ℝ) (dx y : ℝ) :
    vecMinmodGridSlope (fun _ ↦ c) dx y = 0 := by ext k; simp

/-- Exactness of `vecMinmodGridSlope` on vector affine profiles `z ↦ z • m + b`. -/
theorem vecMinmodGridSlope_affine (m b : Fin d → ℝ) (dx y : ℝ) :
    vecMinmodGridSlope (fun z ↦ z • m + b) dx y = dx • m := by
  ext k
  have hfun : (fun z : ℝ ↦ (z • m + b) k) = fun z ↦ m k * z + b k := by ext z; simp [mul_comm]
  rw [vecMinmodGridSlope_apply, hfun, minmodGridSlope_affine]; simp [mul_comm]
end

/-- Piecewise-linear cell interpolant $L_i(x) = u + (x - x_0) \frac{u'}{\Delta x}$ on a cell of
width `dx` centered at `x₀`. -/
def piecewiseLinearInterp (u u' dx x₀ x : ℝ) : ℝ := u + (x - x₀) * (u' / dx)

theorem piecewiseLinearInterp_def (u u' dx x₀ x : ℝ) :
    piecewiseLinearInterp u u' dx x₀ x = u + (x - x₀) * (u' / dx) := by rfl
@[simp, grind =] theorem piecewiseLinearInterp_at_center (u u' dx x₀ : ℝ) :
    piecewiseLinearInterp u u' dx x₀ x₀ = u := by simp [piecewiseLinearInterp_def]
@[simp] theorem piecewiseLinearInterp_zero_slope (u dx x₀ x : ℝ) :
    piecewiseLinearInterp u 0 dx x₀ x = u := by simp [piecewiseLinearInterp_def]

/-- Affine exactness of `piecewiseLinearInterp` when `dx ≠ 0`. -/
theorem piecewiseLinearInterp_affine {dx : ℝ} (hdx : dx ≠ 0) (m b x₀ x : ℝ) :
    piecewiseLinearInterp (m * x₀ + b) (m * dx) dx x₀ x = m * x + b := by
  rw [piecewiseLinearInterp_def]; field_simp [hdx]; ring

private lemma intervalIntegral_affine_sub (c s x₀ a b : ℝ) :
    (∫ x in a..b, c + (x - x₀) * s) =
      (c * b + (b - x₀) ^ 2 / 2 * s) - (c * a + (a - x₀) ^ 2 / 2 * s) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ ↦ c * y + (y - x₀) ^ 2 / 2 * s) (c + (x - x₀) * s) x := fun x _ ↦
    ((hasDerivAt_id' x).const_mul c).congr_deriv (by simp) |>.add <| by
      have hlin := (hasDerivAt_id' x).sub_const x₀
      simpa [sq, mul_assoc] using (((hlin.mul hlin).div_const 2).mul_const s).congr_deriv (by ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ c + (x - x₀) * s).intervalIntegrable a b)

/-- Cell-average conservation: for `dx ≠ 0`, the average of `piecewiseLinearInterp` over cell `i`
recovers the cell value `u i`. -/
theorem cellAverageInt_piecewiseLinearInterp (u u' : ℤ → ℝ) {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    cellAverageInt dx (piecewiseLinearInterp (u i) (u' i) dx (cellCenter dx i)) i = u i := by
  rw [cellAverageInt_def, smul_eq_mul]; simp_rw [piecewiseLinearInterp_def]
  rw [intervalIntegral_affine_sub, cellLeftEdge_def, cellRightEdge_def, cellCenter_def]
  field_simp [hdx]; ring

/-- Exact Nessyahu–Tadmor staggered cell reconstruction integral: averaging the piecewise-linear
reconstructions on `[i * dx, (i + 1 / 2) * dx]` and `[(i + 1 / 2) * dx, (i + 1) * dx]` yields
`(1 / 2) * (u i + u (i + 1)) + (1 / 8) * (u' i - u' (i + 1))`. -/
theorem nt_staggered_reconstruction_integral (u u' : ℤ → ℝ) {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    (1 / dx) * ((∫ x in (i : ℝ) * dx..((i : ℝ) + 1 / 2) * dx,
          piecewiseLinearInterp (u i) (u' i) dx ((i : ℝ) * dx) x) +
        (∫ x in ((i : ℝ) + 1 / 2) * dx..((i : ℝ) + 1) * dx,
          piecewiseLinearInterp (u (i + 1)) (u' (i + 1)) dx (((i : ℝ) + 1) * dx) x)) =
      (1 / 2) * (u i + u (i + 1)) + (1 / 8) * (u' i - u' (i + 1)) := by
  simp_rw [piecewiseLinearInterp_def]
  rw [intervalIntegral_affine_sub, intervalIntegral_affine_sub]; field_simp [hdx]; ring

/-- Cell-edge form of `nt_staggered_reconstruction_integral`. -/
theorem nt_staggered_reconstruction_integral_cells (u u' : ℤ → ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (i : ℤ) :
    (1 / dx) * ((∫ x in cellCenter dx i..cellRightEdge dx i,
          piecewiseLinearInterp (u i) (u' i) dx (cellCenter dx i) x) +
        (∫ x in cellRightEdge dx i..cellCenter dx (i + 1),
          piecewiseLinearInterp (u (i + 1)) (u' (i + 1)) dx (cellCenter dx (i + 1)) x)) =
      (1 / 2) * (u i + u (i + 1)) + (1 / 8) * (u' i - u' (i + 1)) := by
  simpa [cellCenter_def, cellRightEdge_def, Int.cast_add, Int.cast_one] using
    nt_staggered_reconstruction_integral u u' hdx i

end Reconstruction

/-! ### 2. Exact Spacetime Balance-Law Integration Identity -/

section SpacetimeBalanceIntegral

/-- Exact spacetime integral identity for a classical scalar balance-law solution
$\partial_t u + \partial_x (f(u)) = s(u)$ on `[t₀, t₁] × [x₀, x₁]`. -/
theorem classicalScalarBalance_spacetime_integral {f s : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {t₀ t₁ x₀ x₁ dx : ℝ}
    (hsol : IsClassicalScalarBalanceSolution f s (uIcc t₀ t₁) (uIcc x₀ x₁) u)
    (hu_cont : ContinuousOn u (uIcc t₀ t₁ ×ˢ uIcc x₀ x₁))
    (hfu_cont : ContinuousOn (fun p ↦ f (u p)) (uIcc t₀ t₁ ×ˢ uIcc x₀ x₁))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u (τ, p.2)) p.1)
      (uIcc t₀ t₁ ×ˢ uIcc x₀ x₁))
    (hfx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f (u (p.1, y))) p.2)
      (uIcc t₀ t₁ ×ˢ uIcc x₀ x₁)) :
    (1 / dx) * (∫ x in x₀..x₁, u (t₁, x)) =
      (1 / dx) * (∫ x in x₀..x₁, u (t₀, x)) +
        (1 / dx) * (∫ t in t₀..t₁, (f (u (t, x₀)) - f (u (t, x₁)))) +
        (1 / dx) * (∫ t in t₀..t₁, ∫ x in x₀..x₁, s (u (t, x))) := by
  have hsol' := isClassicalScalarBalanceSolution_iff.mp hsol
  have hut_t : ∀ x ∈ uIcc x₀ x₁,
      IntervalIntegrable (fun t ↦ deriv (fun τ ↦ u (τ, x)) t) volume t₀ t₁ := fun x hx ↦
    (hut_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ ht ↦ ⟨ht, hx⟩).intervalIntegrable
  have hfx_x : ∀ t ∈ uIcc t₀ t₁,
      IntervalIntegrable (fun x ↦ deriv (fun y ↦ f (u (t, y))) x) volume x₀ x₁ := fun t ht ↦
    (hfx_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨ht, hx⟩).intervalIntegrable
  have hft_int : IntervalIntegrable (fun t ↦ f (u (t, x₀)) - f (u (t, x₁))) volume t₀ t₁ :=
    ((hfu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, left_mem_uIcc⟩).sub
      (hfu_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ ht ↦ ⟨ht, right_mem_uIcc⟩)).intervalIntegrable
  have hu0_int : IntervalIntegrable (fun x ↦ u (t₀, x)) volume x₀ x₁ :=
    (hu_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨left_mem_uIcc, hx⟩).intervalIntegrable
  have hu1_int : IntervalIntegrable (fun x ↦ u (t₁, x)) volume x₀ x₁ :=
    (hu_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨right_mem_uIcc, hx⟩).intervalIntegrable
  have hLHS : (∫ x in x₀..x₁, u (t₁, x)) - (∫ x in x₀..x₁, u (t₀, x)) =
      ∫ x in x₀..x₁, ∫ t in t₀..t₁, deriv (fun τ ↦ u (τ, x)) t := by
    rw [← intervalIntegral.integral_sub hu1_int hu0_int]
    exact intervalIntegral.integral_congr fun x hx ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hsol' t ht x hx).1.hasDerivAt) (hut_t x hx)).symm
  have hut_swap : ContinuousOn (Function.uncurry fun x t ↦ deriv (fun τ ↦ u (τ, x)) t)
      (uIcc x₀ x₁ ×ˢ uIcc t₀ t₁) :=
    hut_cont.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hswap := intervalIntegral_intervalIntegral_swap
    ((hut_swap.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have hG_int : IntervalIntegrable (fun t ↦ ∫ x in x₀..x₁, deriv (fun τ ↦ u (τ, x)) t)
      volume t₀ t₁ := by
    have hprod : Integrable (Function.uncurry fun t x ↦ deriv (fun τ ↦ u (τ, x)) t)
        ((volume.restrict (uIoc t₀ t₁)).prod (volume.restrict (uIoc x₀ x₁))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn]
      exact (hut_cont.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    have h1 := intervalIntegrable_iff.mpr hprod.integral_prod_left
    by_cases hle : x₀ ≤ x₁
    · exact h1.congr fun t _ ↦ by rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; rfl
    · exact h1.neg.congr fun t _ ↦ by
        rw [intervalIntegral.integral_of_ge (le_of_not_ge hle), Set.uIoc_of_ge (le_of_not_ge hle)]
        rfl
  have hspace : ∀ t ∈ uIcc t₀ t₁, (∫ x in x₀..x₁, deriv (fun τ ↦ u (τ, x)) t) =
      (f (u (t, x₀)) - f (u (t, x₁))) + ∫ x in x₀..x₁, s (u (t, x)) := fun t ht ↦ by
    have hut_x : IntervalIntegrable (fun x ↦ deriv (fun τ ↦ u (τ, x)) t) volume x₀ x₁ :=
      (hut_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hx ↦ ⟨ht, hx⟩).intervalIntegrable
    have hfx_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ (hsol' t ht x hx).2.1.hasDerivAt) (hfx_x t ht)
    have hsum : (∫ x in x₀..x₁, deriv (fun τ ↦ u (τ, x)) t) +
        (∫ x in x₀..x₁, deriv (fun y ↦ f (u (t, y))) x) = ∫ x in x₀..x₁, s (u (t, x)) := by
      rw [← intervalIntegral.integral_add hut_x (hfx_x t ht)]
      exact intervalIntegral.integral_congr fun x hx ↦ (hsol' t ht x hx).2.2
    rw [hfx_sub] at hsum; linarith
  have hs_t_int : IntervalIntegrable (fun t ↦ ∫ x in x₀..x₁, s (u (t, x))) volume t₀ t₁ := by
    refine (hG_int.sub hft_int).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    linarith [hspace t (uIoc_subset_uIcc ht)]
  have hRHS : (∫ t in t₀..t₁, ∫ x in x₀..x₁, deriv (fun τ ↦ u (τ, x)) t) =
      (∫ t in t₀..t₁, (f (u (t, x₀)) - f (u (t, x₁)))) +
        (∫ t in t₀..t₁, ∫ x in x₀..x₁, s (u (t, x))) := by
    rw [← intervalIntegral.integral_add hft_int hs_t_int]
    exact intervalIntegral.integral_congr hspace
  have hunscaled : (∫ x in x₀..x₁, u (t₁, x)) =
      (∫ x in x₀..x₁, u (t₀, x)) + (∫ t in t₀..t₁, (f (u (t, x₀)) - f (u (t, x₁)))) +
        (∫ t in t₀..t₁, ∫ x in x₀..x₁, s (u (t, x))) := by linarith [hLHS, hswap, hRHS]
  calc (1 / dx) * (∫ x in x₀..x₁, u (t₁, x)) = (1 / dx) * _ := congrArg ((1 / dx) * ·) hunscaled
    _ = _ := by ring

/-- Smooth (`C¹`) specialization of `classicalScalarBalance_spacetime_integral`. -/
theorem classicalScalarBalance_spacetime_integral_of_contDiff {f s : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {t₀ t₁ x₀ x₁ dx : ℝ}
    (hsol : IsClassicalScalarBalanceSolution f s (uIcc t₀ t₁) (uIcc x₀ x₁) u)
    (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) :
    (1 / dx) * (∫ x in x₀..x₁, u (t₁, x)) =
      (1 / dx) * (∫ x in x₀..x₁, u (t₀, x)) +
        (1 / dx) * (∫ t in t₀..t₁, (f (u (t, x₀)) - f (u (t, x₁)))) +
        (1 / dx) * (∫ t in t₀..t₁, ∫ x in x₀..x₁, s (u (t, x))) := by
  have hut_eq : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u (τ, p.2)) p.1) =
      fun p ↦ fderiv ℝ u p (1, 0) := by
    ext p
    simpa [Function.comp_def] using ((hu.differentiable one_ne_zero p).hasFDerivAt.comp p.1
      ((hasDerivAt_id p.1).hasFDerivAt.prodMk
        (hasDerivAt_const p.1 p.2).hasFDerivAt)).hasDerivAt.deriv
  have hfx_eq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ f (u (p.1, y))) p.2) =
      fun p ↦ fderiv ℝ (fun q ↦ f (u q)) p (0, 1) := by
    ext p
    simpa [Function.comp_def] using (((hf.comp hu).differentiable one_ne_zero p).hasFDerivAt.comp
      p.2 ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
        (hasDerivAt_id p.2).hasFDerivAt)).hasDerivAt.deriv
  refine classicalScalarBalance_spacetime_integral hsol hu.continuous.continuousOn
    (hf.continuous.comp hu.continuous).continuousOn ?_ ?_
  · rw [hut_eq]; exact ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  · rw [hfx_eq]
    exact (((hf.comp hu).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn

/-- Uniform spacetime cell version of `classicalScalarBalance_spacetime_integral_of_contDiff`. -/
theorem classicalScalarBalance_cell_integral {f s : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {dt dx : ℝ} (n : ℕ) (i : ℤ)
    (hsol : IsClassicalScalarBalanceSolution f s
      (uIcc (timePoint dt n) (timePoint dt (n + 1)))
      (uIcc (cellCenter dx i) (cellCenter dx (i + 1))) u)
    (hu : ContDiff ℝ 1 u) (hf : ContDiff ℝ 1 f) :
    (1 / dx) * (∫ x in cellCenter dx i..cellCenter dx (i + 1), u (timePoint dt (n + 1), x)) =
      (1 / dx) * (∫ x in cellCenter dx i..cellCenter dx (i + 1), u (timePoint dt n, x)) +
        (1 / dx) * (∫ t in timePoint dt n..timePoint dt (n + 1),
          (f (u (t, cellCenter dx i)) - f (u (t, cellCenter dx (i + 1))))) +
        (1 / dx) * (∫ t in timePoint dt n..timePoint dt (n + 1),
          ∫ x in cellCenter dx i..cellCenter dx (i + 1), s (u (t, x))) :=
  classicalScalarBalance_spacetime_integral_of_contDiff hsol hu hf

end SpacetimeBalanceIntegral

/-! ### 3. Backward Semi-Implicit Taylor Source Approximation and Consistency -/

section SourceApproximation

/-- Scalar backward semi-implicit Taylor source approximation on `[x_i, x_{i+1}] × [t^n, t^{n+1}]`.
-/
def csEbt2SourceApprox (dt dx ε gVal gDerivL gDerivR fL fR : ℝ) : ℝ :=
  (dt / (2 * ε)) * (2 * gVal - (dt / 2) * (gDerivL + gDerivR) * (gVal / ε - (fR - fL) / dx))

section
variable (dt dx ε gVal gDerivL gDerivR fL fR f₀ : ℝ)
theorem csEbt2SourceApprox_def :
    csEbt2SourceApprox dt dx ε gVal gDerivL gDerivR fL fR = (dt / (2 * ε)) *
      (2 * gVal - (dt / 2) * (gDerivL + gDerivR) * (gVal / ε - (fR - fL) / dx)) := by rfl
@[simp, grind =] theorem csEbt2SourceApprox_zero_dt :
    csEbt2SourceApprox 0 dx ε gVal gDerivL gDerivR fL fR = 0 := by simp [csEbt2SourceApprox_def]
@[simp] theorem csEbt2SourceApprox_zero_source :
    csEbt2SourceApprox dt dx ε 0 0 0 fL fR = 0 := by simp [csEbt2SourceApprox_def]
theorem csEbt2SourceApprox_const_eq :
    csEbt2SourceApprox dt dx ε 0 gDerivL gDerivR f₀ f₀ = 0 := by simp [csEbt2SourceApprox_def]
end

/-- System backward semi-implicit Taylor source approximation on `Fin d → ℝ` using source
Jacobian matrices `gJacL` and `gJacR`. -/
def csEbt2SystemSourceApprox {d : ℕ} (dt dx ε : ℝ) (gVal : Fin d → ℝ)
    (gJacL gJacR : Matrix (Fin d) (Fin d) ℝ) (fL fR : Fin d → ℝ) : Fin d → ℝ :=
  (dt / (2 * ε)) •
    ((2 : ℝ) • gVal - (dt / 2) • ((gJacL + gJacR) *ᵥ (ε⁻¹ • gVal - dx⁻¹ • (fR - fL))))

section
variable {d : ℕ} (dt dx ε : ℝ) (gVal : Fin d → ℝ) (gJacL gJacR : Matrix (Fin d) (Fin d) ℝ)
  (fL fR f₀ : Fin d → ℝ)
theorem csEbt2SystemSourceApprox_def :
    csEbt2SystemSourceApprox dt dx ε gVal gJacL gJacR fL fR = (dt / (2 * ε)) • ((2 : ℝ) • gVal -
      (dt / 2) • ((gJacL + gJacR) *ᵥ (ε⁻¹ • gVal - dx⁻¹ • (fR - fL)))) := by rfl
@[simp, grind =] theorem csEbt2SystemSourceApprox_apply (k : Fin d) :
    csEbt2SystemSourceApprox dt dx ε gVal gJacL gJacR fL fR k = (dt / (2 * ε)) *
      (2 * gVal k - (dt / 2) * ((gJacL + gJacR) *ᵥ (ε⁻¹ • gVal - dx⁻¹ • (fR - fL))) k) := by
  simp [csEbt2SystemSourceApprox_def]
@[simp, grind =] theorem csEbt2SystemSourceApprox_zero_dt :
    csEbt2SystemSourceApprox 0 dx ε gVal gJacL gJacR fL fR = 0 := by
  simp [csEbt2SystemSourceApprox_def]
@[simp] theorem csEbt2SystemSourceApprox_zero_source :
    csEbt2SystemSourceApprox dt dx ε (0 : Fin d → ℝ) 0 0 fL fR = 0 := by
  simp [csEbt2SystemSourceApprox_def]
theorem csEbt2SystemSourceApprox_const_eq :
    csEbt2SystemSourceApprox dt dx ε (0 : Fin d → ℝ) gJacL gJacR f₀ f₀ = 0 := by
  simp [csEbt2SystemSourceApprox_def]
end

private lemma differentiableAt_shift_isBigO_zero {A : ℝ → ℝ} {x : ℝ}
    (hA : DifferentiableAt ℝ A x) :
    (fun dt : ℝ ↦ A (x + dt) - A x) =O[𝓝 0] (fun dt : ℝ ↦ dt) := by
  have htend : Tendsto (fun dt : ℝ ↦ x + dt) (𝓝 0) (𝓝 x) := by
    simpa using (by fun_prop : Continuous fun dt : ℝ ↦ x + dt).tendsto 0
  exact (hA.hasFDerivAt.isBigO_sub.comp_tendsto htend).congr (fun _ ↦ rfl)
    fun dt ↦ by simp [Function.comp_apply]

private lemma taylor_order2_integral_remainder_isBigO {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (t : ℝ) :
    (fun dt : ℝ ↦
        (∫ τ in t..(t + dt), φ τ) - (φ t * dt + (1 / 2 : ℝ) * deriv φ t * dt ^ 2))
      =O[𝓝 0] (fun dt : ℝ ↦ dt ^ 3) := by
  let R : ℝ → ℝ := fun s ↦ φ (t + s) - (φ t + deriv φ t * s)
  obtain ⟨C, hC_ev⟩ := ((taylor_order2_isBigO_zero hφ t).congr_left fun _ ↦ rfl :
    R =O[𝓝 0] (fun s : ℝ ↦ s ^ 2)).bound
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hC_ev
  refine Asymptotics.isBigO_iff.mpr ⟨max C 0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with dt hdt
  have hdt_abs : |dt| < δ := by simpa [Real.dist_eq] using hdt
  have hint_split : (∫ τ in t..(t + dt), φ τ) -
      (φ t * dt + (1 / 2 : ℝ) * deriv φ t * dt ^ 2) = ∫ s in (0 : ℝ)..dt, R s := by
    have hR_cont : Continuous R := (hφ.continuous.comp (continuous_const.add continuous_id)).sub
      (continuous_const.add (continuous_const.mul continuous_id))
    rw [show (∫ τ in t..(t + dt), φ τ) = ∫ τ in (t + 0)..(t + dt), φ τ by simp,
      ← intervalIntegral.integral_comp_add_left φ t]
    have hadd : (fun s : ℝ ↦ φ (t + s)) = fun s ↦ (φ t + deriv φ t * s) + R s := by
      ext s; dsimp [R]; ring
    have hlin_int : (∫ s in (0 : ℝ)..dt, φ t + deriv φ t * s) =
        φ t * dt + (1 / 2 : ℝ) * deriv φ t * dt ^ 2 := by
      rw [show (fun s : ℝ ↦ φ t + deriv φ t * s) = fun s ↦ φ t + (s - 0) * deriv φ t by
        ext s; ring, intervalIntegral_affine_sub]; ring
    rw [hadd, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s : ℝ ↦ φ t + deriv φ t * s).intervalIntegrable 0 dt)
      (hR_cont.intervalIntegrable 0 dt), hlin_int]; ring
  rw [hint_split]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := max C 0 * dt ^ 2)
    (a := 0) (b := dt) (f := R) fun s hs ↦ by
      have hs_le : |s| ≤ |dt| := by
        rw [Set.mem_uIoc] at hs; rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> rw [abs_le]
        · exact ⟨by linarith [abs_nonneg dt], h2.trans (le_abs_self dt)⟩
        · exact ⟨by linarith [neg_abs_le dt], by linarith [abs_nonneg dt]⟩
      have hRs := hball s (by simpa [Real.dist_eq] using hs_le.trans_lt hdt_abs)
      simp only [Real.norm_eq_abs, abs_pow, sq_abs] at hRs
      exact hRs.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg s)).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr hs_le) (le_max_right C 0)))
  rw [sub_zero] at h1
  calc ‖∫ s in (0 : ℝ)..dt, R s‖ ≤ (max C 0 * dt ^ 2) * |dt| := h1
    _ = max C 0 * ‖dt ^ 3‖ := by rw [← sq_abs dt, Real.norm_eq_abs, abs_pow]; ring

/-- Third-order accuracy of the trapezoidal quadrature rule for `C²` scalar functions as
`dt → 0`: `(dt / 2) * (φ (t + dt) + φ t) - ∫ τ in t..(t + dt), φ τ = O(dt ^ 3)`. -/
theorem trapezoidal_integral_isBigO {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (t : ℝ) :
    (fun dt : ℝ ↦ (dt / 2) * (φ (t + dt) + φ t) - ∫ τ in t..(t + dt), φ τ) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 3) := by
  have hmul : (fun dt : ℝ ↦ (dt / 2) * (φ (t + dt) - (φ t + deriv φ t * dt))) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 3) :=
    (((Asymptotics.isBigO_refl (fun dt : ℝ ↦ dt) (𝓝 0)).const_mul_left (1 / 2 : ℝ)).mul
      (taylor_order2_isBigO_zero hφ t)).congr (fun _ ↦ by ring) (fun _ ↦ by ring)
  exact (hmul.sub (taylor_order2_integral_remainder_isBigO hφ t)).congr_left fun _ ↦ by ring

/-- Second-order consistency of the semi-implicit backward Taylor expansion for `g (u t)` along
a `C²` solution of `u' + fx = ε⁻¹ * g u` as `dt → 0`. -/
theorem backwardTaylor_source_isBigO {u g fx : ℝ → ℝ} {t ε : ℝ}
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 2 g) (hfx : DifferentiableAt ℝ fx t)
    (hpde : ∀ᶠ τ in 𝓝 t, deriv u τ + fx τ = ε⁻¹ * g (u τ)) :
    (fun dt : ℝ ↦
        (g (u (t + dt)) - dt * deriv g (u t) * (ε⁻¹ * g (u (t + dt)) - fx t)) - g (u t))
      =O[𝓝 0] (fun dt : ℝ ↦ dt ^ 2) := by
  have htay := taylor_order2_isBigO_zero (hg.comp hu) t
  have hderiv_comp : deriv (fun τ ↦ g (u τ)) t = deriv g (u t) * deriv u t :=
    deriv_comp t (hg.differentiable two_ne_zero (u t)) (hu.differentiable two_ne_zero t)
  have hu' : DifferentiableAt ℝ (deriv u) t := (hu.deriv' (n := 1)).differentiable one_ne_zero t
  have hcomb : (fun dt : ℝ ↦
      dt * deriv g (u t) * ((deriv u (t + dt) - deriv u t) + (fx (t + dt) - fx t)))
      =O[𝓝 0] (fun dt : ℝ ↦ dt ^ 2) :=
    ((Asymptotics.isBigO_refl (fun dt : ℝ ↦ dt) (𝓝 0)).mul
      (((differentiableAt_shift_isBigO_zero hu').add
        (differentiableAt_shift_isBigO_zero hfx)).const_mul_left (deriv g (u t)))).congr
      (fun _ ↦ by ring) (fun _ ↦ by ring)
  have hev : ∀ᶠ dt : ℝ in 𝓝 (0 : ℝ),
      (g (u (t + dt)) - (g (u t) + deriv (fun τ ↦ g (u τ)) t * dt)) -
        dt * deriv g (u t) * ((deriv u (t + dt) - deriv u t) + (fx (t + dt) - fx t)) =
      (g (u (t + dt)) - dt * deriv g (u t) * (ε⁻¹ * g (u (t + dt)) - fx t)) - g (u t) := by
    have htend : Tendsto (fun dt : ℝ ↦ t + dt) (𝓝 0) (𝓝 t) := by
      simpa using (by fun_prop : Continuous fun dt : ℝ ↦ t + dt).tendsto 0
    filter_upwards [htend.eventually hpde] with dt hdt
    have hdt' : ε⁻¹ * g (u (t + dt)) = deriv u (t + dt) + fx (t + dt) := hdt.symm
    rw [hdt', hderiv_comp]; ring
  exact (htay.sub hcomb).congr' hev (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Third-order time consistency of the midpoint–trapezoidal–backward-Taylor source integral
approximation as `dt → 0`. -/
theorem csEbt2SourceApprox_time_consistency_isBigO {u g fx : ℝ → ℝ} {t ε : ℝ}
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 2 g) (hfx : DifferentiableAt ℝ fx t)
    (hpde : ∀ᶠ τ in 𝓝 t, deriv u τ + fx τ = ε⁻¹ * g (u τ)) :
    (fun dt : ℝ ↦
        (dt / 2) * (2 * g (u (t + dt)) - dt * deriv g (u t) * (ε⁻¹ * g (u (t + dt)) - fx t)) -
          ∫ τ in t..(t + dt), g (u τ))
      =O[𝓝 0] (fun dt : ℝ ↦ dt ^ 3) := by
  have htrap := trapezoidal_integral_isBigO (show ContDiff ℝ 2 fun τ ↦ g (u τ) from hg.comp hu) t
  have hbt_mul : (fun dt : ℝ ↦
      (dt / 2) * ((g (u (t + dt)) - dt * deriv g (u t) * (ε⁻¹ * g (u (t + dt)) - fx t)) -
        g (u t))) =O[𝓝 0] (fun dt : ℝ ↦ dt ^ 3) :=
    (((Asymptotics.isBigO_refl (fun dt : ℝ ↦ dt) (𝓝 0)).const_mul_left (1 / 2 : ℝ)).mul
      (backwardTaylor_source_isBigO hu hg hfx hpde)).congr (fun _ ↦ by ring) (fun _ ↦ by ring)
  exact (htrap.add hbt_mul).congr_left fun _ ↦ by ring

/-- Exact `csEbt2SourceApprox` third-order consistency corollary when `(fR - fL) / dx` equals the
constant spatial flux gradient `fx`. -/
theorem csEbt2SourceApprox_eq_integral_isBigO {u g : ℝ → ℝ} {t ε dx fx fL fR : ℝ}
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 2 g)
    (hpde : ∀ᶠ τ in 𝓝 t, deriv u τ + fx = ε⁻¹ * g (u τ)) (hflux : (fR - fL) / dx = fx) :
    (fun dt : ℝ ↦
        csEbt2SourceApprox dt dx ε (g (u (t + dt))) (deriv g (u t)) (deriv g (u t)) fL fR -
          ε⁻¹ * ∫ τ in t..(t + dt), g (u τ))
      =O[𝓝 0] (fun dt : ℝ ↦ dt ^ 3) := by
  refine ((csEbt2SourceApprox_time_consistency_isBigO hu hg (differentiableAt_const fx)
    hpde).const_mul_left ε⁻¹).congr_left fun dt ↦ ?_
  rw [csEbt2SourceApprox_def, hflux, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Third-order accuracy of the midpoint quadrature rule in time for `C²` scalar functions as
`dt → 0`: `dt * φ (t + dt / 2) - ∫ τ in t..(t + dt), φ τ = O(dt ^ 3)`. -/
theorem midpoint_time_integral_isBigO {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (t : ℝ) :
    (fun dt : ℝ ↦ dt * φ (t + dt / 2) - ∫ τ in t..(t + dt), φ τ) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 3) := by
  have htend : Tendsto (fun dt : ℝ ↦ dt / 2) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun dt : ℝ ↦ dt / 2).tendsto 0
  have hmid : (fun dt : ℝ ↦ φ (t + dt / 2) - (φ t + deriv φ t * (dt / 2))) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 2) :=
    ((taylor_order2_isBigO_zero hφ t).comp_tendsto htend).trans
      (((Asymptotics.isBigO_refl (fun dt : ℝ ↦ dt ^ 2) (𝓝 0)).const_mul_left
        (1 / 4 : ℝ)).congr_left fun dt ↦ by simp only [Function.comp_apply]; ring)
  have hmul : (fun dt : ℝ ↦ dt * (φ (t + dt / 2) - (φ t + deriv φ t * (dt / 2)))) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 3) :=
    ((Asymptotics.isBigO_refl (fun dt : ℝ ↦ dt) (𝓝 0)).mul hmid).congr
      (fun _ ↦ rfl) (fun _ ↦ by ring)
  exact (hmul.sub (taylor_order2_integral_remainder_isBigO hφ t)).congr_left fun _ ↦ by ring

private lemma tendsto_half_nhdsGT (c : ℝ) : Tendsto (fun dx : ℝ ↦ c * dx) (𝓝[>] 0) (𝓝 0) :=
  (by simpa using (by fun_prop : Continuous fun dx : ℝ ↦ c * dx).tendsto 0 :
    Tendsto (fun dx : ℝ ↦ c * dx) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds

/-- Second-order accuracy of the spatial midpoint rule on `[x - dx / 2, x + dx / 2]` for `C²`
scalar functions as `dx → 0⁺`. -/
theorem midpoint_cell_average_isBigO {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    (fun dx : ℝ ↦ (1 / dx) * (∫ y in (x - dx / 2)..(x + dx / 2), ψ y) - ψ x)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hR : (fun dx : ℝ ↦
      (∫ y in x..(x + dx / 2), ψ y) - (ψ x * (dx / 2) + (1 / 2 : ℝ) * deriv ψ x * (dx / 2) ^ 2))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) :=
    ((taylor_order2_integral_remainder_isBigO hψ x).comp_tendsto
      (tendsto_half_nhdsGT (1 / 2))).congr_left
        (fun dx ↦ by simp only [Function.comp_apply]; rw [show (1 / 2 : ℝ) * dx = dx / 2 by ring])
      |>.trans (((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 3) (𝓝[>] 0)).const_mul_left
        (1 / 8 : ℝ)).congr_left fun dx ↦ by simp only [Function.comp_apply]; ring)
  have hL : (fun dx : ℝ ↦
      (∫ y in x..(x - dx / 2), ψ y) -
        (ψ x * (-(dx / 2)) + (1 / 2 : ℝ) * deriv ψ x * (-(dx / 2)) ^ 2))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) :=
    ((taylor_order2_integral_remainder_isBigO hψ x).comp_tendsto
      (tendsto_half_nhdsGT (-(1 / 2)))).congr_left (fun dx ↦ by
        simp only [Function.comp_apply]
        rw [show -(1 / 2 : ℝ) * dx = -(dx / 2) by ring, ← sub_eq_add_neg])
      |>.trans (((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 3) (𝓝[>] 0)).const_mul_left
        (-(1 / 8 : ℝ))).congr_left fun dx ↦ by simp only [Function.comp_apply]; ring)
  have hsum : (fun dx : ℝ ↦ (∫ y in (x - dx / 2)..(x + dx / 2), ψ y) - ψ x * dx)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
    refine (hR.sub hL).congr_left fun dx ↦ ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hψ.continuous.intervalIntegrable (μ := volume) (x - dx / 2) x)
      (hψ.continuous.intervalIntegrable (μ := volume) x (x + dx / 2)),
      intervalIntegral.integral_symm x (x - dx / 2)]; ring
  refine (isBigO_div_dx_of_isBigO hsum).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx); field_simp [hdx.ne']

private lemma deriv_snd_slice_eq_fderiv {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (τ y : ℝ) :
    deriv (fun z ↦ G (τ, z)) y = fderiv ℝ G (τ, y) (0, 1) := by
  simpa [Function.comp_def] using ((hG.differentiable one_ne_zero (τ, y)).hasFDerivAt.comp y
    ((hasDerivAt_const y τ).hasFDerivAt.prodMk (hasDerivAt_id y).hasFDerivAt)).hasDerivAt.deriv

private lemma half_interval_integral_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) {x M₀ r : ℝ}
    (hr : 0 < r) (hM₀ : 0 ≤ M₀) (hC : ∀ z ∈ Icc x (x + r), ‖iteratedDeriv 2 ψ z‖ ≤ M₀) :
    ‖(∫ y in x..(x + r), ψ y) - (ψ x * r + (1 / 2 : ℝ) * deriv ψ x * r ^ 2)‖ ≤ M₀ * r ^ 3 := by
  have hlin : (∫ y in x..(x + r), ψ x + deriv ψ x * (y - x)) =
      ψ x * r + (1 / 2 : ℝ) * deriv ψ x * r ^ 2 := by
    rw [show (fun y : ℝ ↦ ψ x + deriv ψ x * (y - x)) = fun y ↦ ψ x + (y - x) * deriv ψ x by
      ext y; ring, intervalIntegral_affine_sub]; ring
  rw [show (∫ y in x..(x + r), ψ y) - (ψ x * r + (1 / 2 : ℝ) * deriv ψ x * r ^ 2) =
      ∫ y in x..(x + r), (ψ y - (ψ x + deriv ψ x * (y - x))) by
    rw [intervalIntegral.integral_sub (hψ.continuous.intervalIntegrable x (x + r))
      ((by fun_prop : Continuous fun y : ℝ ↦ ψ x + deriv ψ x * (y - x)).intervalIntegrable
        x (x + r)), hlin]]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₀ * r ^ 2) (f := fun y ↦
    ψ y - (ψ x + deriv ψ x * (y - x))) fun y hy ↦ by
    rw [uIoc_of_le (by linarith : x ≤ x + r)] at hy
    have hrem := taylor_mean_remainder_bound (n := 1)
      hψ.contDiffOn (Ioc_subset_Icc_self hy) fun z hz ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith : x < x + r))
          hψ.contDiffAt hz]; exact hC z hz
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one,
      iteratedDerivWithin_zero, iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_Icc (by linarith : x < x + r)) (hψ.of_le one_le_two).contDiffAt
        (left_mem_Icc.mpr (le_of_lt (by linarith : x < x + r))), iteratedDeriv_one] at hrem
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
      smul_eq_mul, one_mul, mul_one, Nat.reduceAdd, div_one] at hrem
    rw [show ψ x + (y - x) * deriv ψ x = ψ x + deriv ψ x * (y - x) by ring] at hrem
    refine hrem.trans (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) hM₀)
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le), abs_of_pos hr]; linarith [hy.2]
  rw [add_sub_cancel_left, abs_of_pos hr] at h1
  linarith [show M₀ * r ^ 2 * r = M₀ * r ^ 3 by ring]

private lemma uniform_midpoint_cell_average_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {x M₀ dx : ℝ} (hM₀ : 0 ≤ M₀) (hbound : ∀ y ∈ Icc (x - 1) (x + 1), ‖iteratedDeriv 2 ψ y‖ ≤ M₀)
    (hdx0 : 0 < dx) (hdx1 : dx < 1) :
    ‖(1 / dx) * (∫ y in (x - dx / 2)..(x + dx / 2), ψ y) - ψ x‖ ≤ M₀ * dx ^ 2 := by
  let r := dx / 2; have hr_pos : 0 < r := half_pos hdx0
  have hint_r := half_interval_integral_bound hψ hr_pos hM₀ fun z hz ↦
    hbound z ⟨by linarith [hz.1], by linarith [hz.2, show r < 1 by dsimp [r]; linarith]⟩
  let ψ_neg : ℝ → ℝ := fun z ↦ ψ (2 * x - z)
  have hψ_neg : ContDiff ℝ 2 ψ_neg := hψ.comp (contDiff_const.sub contDiff_id)
  have hderiv_neg : deriv ψ_neg x = -deriv ψ x := by
    have hd := (hψ.differentiable two_ne_zero (2 * x - x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_sub (2 * x))
    simpa [ψ_neg, Function.comp_def, two_mul] using hd.deriv
  have hint_l0 := half_interval_integral_bound hψ_neg hr_pos hM₀ fun w hw ↦ by
    rw [show iteratedDeriv 2 ψ_neg w = iteratedDeriv 2 ψ (2 * x - w) by
      simpa [ψ_neg, neg_one_pow_two] using congrFun (iteratedDeriv_comp_const_sub 2 ψ (2 * x)) w]
    exact hbound (2 * x - w)
      ⟨by linarith [hw.2, show r < 1 by dsimp [r]; linarith], by linarith [hw.1]⟩
  have hsub : (∫ y in (x - r)..x, ψ y) = ∫ z in x..(x + r), ψ_neg z := by
    have h := intervalIntegral.integral_comp_sub_left (fun y ↦ ψ y) (2 * x) (a := x) (b := x + r)
    simp only [show 2 * x - (x + r) = x - r by ring, show 2 * x - x = x by ring] at h; exact h.symm
  have hint_l : ‖(∫ y in (x - r)..x, ψ y) - (ψ x * r - (1 / 2 : ℝ) * deriv ψ x * r ^ 2)‖ ≤
      M₀ * r ^ 3 := by
    rw [show ψ_neg x = ψ x by simp [ψ_neg, two_mul], hderiv_neg, ← hsub] at hint_l0
    simpa [sub_eq_add_neg, neg_mul] using hint_l0
  have hsplit : (∫ y in (x - dx / 2)..(x + dx / 2), ψ y) - ψ x * dx =
      ((∫ y in (x - r)..x, ψ y) - (ψ x * r - (1 / 2 : ℝ) * deriv ψ x * r ^ 2)) +
      ((∫ y in x..(x + r), ψ y) - (ψ x * r + (1 / 2 : ℝ) * deriv ψ x * r ^ 2)) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hψ.continuous.intervalIntegrable (μ := volume) (x - r) x)
      (hψ.continuous.intervalIntegrable (μ := volume) x (x + r))
    dsimp [r] at hadj ⊢; rw [← hadj]; ring
  have htot := ((norm_add_le _ _).trans (add_le_add hint_l hint_r)).trans (by
    have h3 : M₀ * r ^ 3 + M₀ * r ^ 3 = (1 / 4 : ℝ) * (M₀ * dx ^ 3) := by dsimp [r]; ring
    linarith [show (0 : ℝ) ≤ M₀ * dx ^ 3 by positivity] : M₀ * r ^ 3 + M₀ * r ^ 3 ≤ M₀ * dx ^ 3)
  rw [← hsplit] at htot
  rw [show (1 / dx) * (∫ y in (x - dx / 2)..(x + dx / 2), ψ y) - ψ x =
      dx⁻¹ * ((∫ y in (x - dx / 2)..(x + dx / 2), ψ y) - ψ x * dx) by field_simp [hdx0.ne'],
    norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdx0)]
  calc dx⁻¹ * ‖(∫ y in (x - dx / 2)..(x + dx / 2), ψ y) - ψ x * dx‖
        ≤ dx⁻¹ * (M₀ * dx ^ 3) := mul_le_mul_of_nonneg_left htot (by positivity)
    _ = M₀ * dx ^ 2 := by field_simp [hdx0.ne']

/-- Full 2D spacetime double-integral consistency of the CS-EBT2 backward semi-implicit source
approximation `\eqref{eq:source}` as `dx → 0⁺` (`dt = lam * dx`) for `C²` classical solutions. -/
theorem csEbt2SourceApprox_spacetime_isBigO {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {t x ε lam : ℝ} (hε : ε ≠ 0) (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g)
    (hsol : IsClassicalScalarBalanceSolution f (fun z ↦ ε⁻¹ * g z) univ univ u) :
    (fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      csEbt2SourceApprox dt dx ε (g (u (t + dt, x)))
        (deriv g (u (t, xL))) (deriv g (u (t, xR))) (f (u (t, xL))) (f (u (t, xR))) -
      ε⁻¹ * (1 / dx) * ∫ τ in t..(t + dt), ∫ y in xL..xR, g (u (τ, y)))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  let ut : ℝ → ℝ := fun τ ↦ u (τ, x)
  let fx : ℝ → ℝ := fun τ ↦ deriv (fun y ↦ f (u (τ, y))) x
  have hut : ContDiff ℝ 2 ut := hu.comp (contDiff_id.prodMk contDiff_const)
  have hfx : DifferentiableAt ℝ fx t := by
    have hfg := hf.comp hu
    rw [show fx = fun τ ↦ fderiv ℝ (fun q ↦ f (u q)) (τ, x) (0, 1) from
      funext fun τ ↦ deriv_snd_slice_eq_fderiv (hfg.of_le one_le_two) τ x]
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp
      (hfg.fderiv_right (m := 1) le_rfl)).comp (contDiff_id.prodMk contDiff_const)).differentiable
      one_ne_zero t
  have hpde : ∀ᶠ τ in 𝓝 t, deriv ut τ + fx τ = ε⁻¹ * g (ut τ) :=
    Filter.Eventually.of_forall fun τ ↦ (isClassicalScalarBalanceSolution_iff.mp hsol τ
      (mem_univ τ) x (mem_univ x)).2.2
  have htime : (fun dx : ℝ ↦
      ε⁻¹ * ((lam * dx / 2) * (2 * g (ut (t + lam * dx)) -
        (lam * dx) * deriv g (ut t) * (ε⁻¹ * g (ut (t + lam * dx)) - fx t))) -
      ε⁻¹ * ∫ τ in t..(t + lam * dx), g (ut τ))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) :=
    (((csEbt2SourceApprox_time_consistency_isBigO hut hg hfx hpde).const_mul_left
      ε⁻¹).comp_tendsto (tendsto_half_nhdsGT lam)).congr_left
        (fun dx ↦ by simp only [Function.comp_apply]; rw [mul_sub]) |>.trans
      (((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 3) (𝓝[>] 0)).const_mul_left
        (lam ^ 3)).congr_left fun dx ↦ by simp only [Function.comp_apply]; ring)
  have hsp : (fun dx : ℝ ↦
      let dt := lam * dx; let xL := x - dx / 2; let xR := x + dx / 2
      csEbt2SourceApprox dt dx ε (g (u (t + dt, x)))
        (deriv g (u (t, xL))) (deriv g (u (t, xR))) (f (u (t, xL))) (f (u (t, xR))) -
      ε⁻¹ * ((dt / 2) * (2 * g (ut (t + dt)) -
        dt * deriv g (ut t) * (ε⁻¹ * g (ut (t + dt)) - fx t))))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
    let gu' : ℝ → ℝ := fun y ↦ deriv g (u (t, y))
    let fu : ℝ → ℝ := fun y ↦ f (u (t, y))
    have hgu' : DifferentiableAt ℝ gu' x := by
      simpa [gu', Function.comp_def] using
        (((hg.deriv' (n := 1)).differentiable one_ne_zero (u (t, x))).hasDerivAt.comp x
          (((hu.of_le one_le_two).differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
            ((hasDerivAt_const x t).hasFDerivAt.prodMk
              (hasDerivAt_id x).hasFDerivAt)).hasDerivAt).differentiableAt
    have hfu : ContDiff ℝ 2 fu := (hf.comp hu).comp (contDiff_const.prodMk contDiff_id)
    have hA : (fun dx : ℝ ↦ (1 / 2 : ℝ) * (gu' (x - dx / 2) + gu' (x + dx / 2)) - gu' x)
        =O[𝓝[>] 0] (fun dx : ℝ ↦ dx) := by
      have h1 : (fun dx : ℝ ↦ gu' (x + dx / 2) - gu' x) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx) :=
        (((differentiableAt_shift_isBigO_zero hgu').comp_tendsto
          (tendsto_half_nhdsGT (1 / 2))).trans ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx)
            (𝓝[>] 0)).const_mul_left (1 / 2 : ℝ))).congr (fun dx ↦ by
              simp only [Function.comp_apply]; rw [show (1 / 2 : ℝ) * dx = dx / 2 by ring])
            fun _ ↦ by ring
      have h2 : (fun dx : ℝ ↦ gu' (x - dx / 2) - gu' x) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx) :=
        (((differentiableAt_shift_isBigO_zero hgu').comp_tendsto
          (tendsto_half_nhdsGT (-(1 / 2)))).trans ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx)
            (𝓝[>] 0)).const_mul_left (-(1 / 2 : ℝ)))).congr (fun dx ↦ by
              simp only [Function.comp_apply]
              rw [show -(1 / 2 : ℝ) * dx = -(dx / 2) by ring, ← sub_eq_add_neg]) fun _ ↦ by ring
      exact ((h2.add h1).const_mul_left (1 / 2 : ℝ)).congr_left fun dx ↦ by ring
    have hB : (fun dx : ℝ ↦ (fu (x + dx / 2) - fu (x - dx / 2)) / dx - deriv fu x) =O[𝓝[>] 0]
        (fun dx : ℝ ↦ dx) := by
      have hR := (taylor_order2_shift_isBigO_nhdsWithin hfu x (1 / 2)).congr_left fun dx ↦ by
        rw [show x + (1 / 2 : ℝ) * dx = x + dx / 2 by ring]
      have hL := (taylor_order2_shift_isBigO_nhdsWithin hfu x (-(1 / 2))).congr_left fun dx ↦ by
        rw [show x + -(1 / 2 : ℝ) * dx = x - dx / 2 by ring]
      refine (isBigO_div_dx_of_isBigO (hR.sub hL)).congr' ?_
        (Filter.Eventually.of_forall fun _ ↦ pow_one _)
      filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx); field_simp [hdx.ne']; ring
    have hdx_one : (fun dx : ℝ ↦ dx) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with dx ⟨hdx0, hdx1⟩
      rw [Real.norm_eq_abs, abs_of_pos hdx0, norm_one, mul_one]; exact hdx1.le
    have hG : (fun dx : ℝ ↦ ε⁻¹ * g (u (t + lam * dx, x)) - deriv fu x) =O[𝓝[>] 0]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      let φ : ℝ → ℝ := fun dx ↦ ε⁻¹ * g (u (t + lam * dx, x)) - deriv fu x
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp
        ((by dsimp [φ]; fun_prop : Continuous φ).continuousAt.eventually
          (Metric.ball_mem_nhds (φ 0) zero_lt_one))
      refine Asymptotics.isBigO_iff.mpr ⟨‖φ 0‖ + 1, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos)] with dx hdx
      have h1 : ‖φ dx - φ 0‖ ≤ 1 := by simpa [Real.dist_eq] using (hball dx hdx).le
      calc ‖φ dx‖ = ‖(φ dx - φ 0) + φ 0‖ := by ring_nf
        _ ≤ ‖φ dx - φ 0‖ + ‖φ 0‖ := norm_add_le _ _
        _ ≤ (‖φ 0‖ + 1) * ‖(1 : ℝ)‖ := by simp only [norm_one, mul_one]; linarith
    have hprod : (fun dx : ℝ ↦
        ((1 / 2 : ℝ) * (gu' (x - dx / 2) + gu' (x + dx / 2)) - gu' x) *
          ((ε⁻¹ * g (u (t + lam * dx, x)) - deriv fu x) -
            ((fu (x + dx / 2) - fu (x - dx / 2)) / dx - deriv fu x)) -
        gu' x * ((fu (x + dx / 2) - fu (x - dx / 2)) / dx - deriv fu x)) =O[𝓝[>] 0]
        (fun dx : ℝ ↦ dx) :=
      ((hA.mul (hG.sub (hB.trans hdx_one))).congr_right fun _ ↦ mul_one _).sub
        (hB.const_mul_left (gu' x))
    have hprod3 := (isBigO_mul_dx_of_isBigO (k := 2) (isBigO_mul_dx_of_isBigO (k := 1)
      (hprod.congr_right fun _ ↦ (pow_one _).symm))).congr_right (g₂ := fun dx : ℝ ↦ dx ^ 3)
        fun _ ↦ by ring
    refine (hprod3.const_mul_left (-(lam ^ 2 / (2 * ε)))).congr_left fun dx ↦ ?_
    dsimp only [gu', fu, ut, fx]; rw [csEbt2SourceApprox_def]; field_simp [hε]; ring
  have hdbl : (fun dx : ℝ ↦
      ε⁻¹ * (1 / dx) *
          (∫ τ in t..(t + lam * dx), ∫ y in (x - dx / 2)..(x + dx / 2), g (u (τ, y))) -
        ε⁻¹ * ∫ τ in t..(t + lam * dx), g (u (τ, x)))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 3) := by
    let G : ℝ × ℝ → ℝ := fun p ↦ g (u p)
    have hG : ContDiff ℝ 2 G := hg.comp hu
    let G₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ G q (0, 1)
    have hG₁ : ContDiff ℝ 1 G₁ :=
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp
        (hG.fderiv_right (m := 1) le_rfl)
    have hcont2 : Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ G (p.1, y)) p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ G (p.1, y)) p.2) =
          fun p ↦ fderiv ℝ G₁ p (0, 1) from funext fun p ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (congrArg (fun f ↦ deriv f p.2) (funext fun y ↦
          deriv_snd_slice_eq_fderiv (hG.of_le one_le_two) p.1 y)).trans
          (deriv_snd_slice_eq_fderiv hG₁ p.1 p.2)]
      exact (hG₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t - |lam|) (b := t + |lam|)).prod
      (isCompact_Icc (a := x - 1) (b := x + 1))).exists_bound_of_continuousOn hcont2.continuousOn
    let M₀ := max M 0; refine Asymptotics.isBigO_iff.mpr ⟨|ε⁻¹| * (M₀ * |lam|), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with dx ⟨hdx0, hdx1⟩
    have hpull : (1 / dx) *
        (∫ τ in t..(t + lam * dx), ∫ y in (x - dx / 2)..(x + dx / 2), G (τ, y)) -
        ∫ τ in t..(t + lam * dx), G (τ, x) =
        ∫ τ in t..(t + lam * dx),
          ((1 / dx) * (∫ y in (x - dx / 2)..(x + dx / 2), G (τ, y)) - G (τ, x)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_sub ((continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := Function.curry G) (by simpa using hG.continuous) _ _)).intervalIntegrable _ _)
        ((hG.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
    have hint_norm : ‖∫ τ in t..(t + lam * dx),
        ((1 / dx) * (∫ y in (x - dx / 2)..(x + dx / 2), G (τ, y)) - G (τ, x))‖ ≤
        (M₀ * |lam|) * dx ^ 3 := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + lam * dx)
        (C := M₀ * dx ^ 2)
        (f := fun τ ↦ (1 / dx) * (∫ y in (x - dx / 2)..(x + dx / 2), G (τ, y)) - G (τ, x))
        fun τ hτ ↦ by
          have hτ_abs : |τ - t| ≤ |lam| := by
            have h1 : |τ - t| ≤ |(t + lam * dx) - t| := by
              rw [mem_uIoc] at hτ; rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le]
              · exact ⟨by linarith [abs_nonneg (t + lam * dx - t)],
                  by linarith [le_abs_self (t + lam * dx - t)]⟩
              · exact ⟨by linarith [neg_abs_le (t + lam * dx - t)],
                  by linarith [abs_nonneg (t + lam * dx - t)]⟩
            rw [add_sub_cancel_left, abs_mul, abs_of_pos hdx0] at h1; nlinarith [abs_nonneg lam]
          exact uniform_midpoint_cell_average_bound (hG.comp (contDiff_const.prodMk contDiff_id))
            (le_max_right M 0) (fun y hy ↦ (hM (τ, y) ⟨⟨by linarith [(abs_le.mp hτ_abs).1],
              by linarith [(abs_le.mp hτ_abs).2]⟩, hy⟩).trans (le_max_left M 0)) hdx0 hdx1
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hdx0] at h1
      calc ‖_‖ ≤ M₀ * dx ^ 2 * (|lam| * dx) := h1
        _ = (M₀ * |lam|) * dx ^ 3 := by ring
    rw [show ε⁻¹ * (1 / dx) *
        (∫ τ in t..(t + lam * dx), ∫ y in (x - dx / 2)..(x + dx / 2), g (u (τ, y))) -
        ε⁻¹ * ∫ τ in t..(t + lam * dx), g (u (τ, x)) =
        ε⁻¹ * ((1 / dx) * (∫ τ in t..(t + lam * dx), ∫ y in (x - dx / 2)..(x + dx / 2), G (τ, y)) -
          ∫ τ in t..(t + lam * dx), G (τ, x)) by dsimp [G]; ring,
      hpull, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
        abs_of_pos hdx0]
    calc |ε⁻¹| * ‖_‖ ≤ |ε⁻¹| * ((M₀ * |lam|) * dx ^ 3) :=
          mul_le_mul_of_nonneg_left hint_norm (abs_nonneg _)
      _ = |ε⁻¹| * (M₀ * |lam|) * dx ^ 3 := by ring
  exact ((hsp.add htime).sub hdbl).congr_left fun dx ↦ by dsimp only [ut, fx]; ring

end SourceApproximation

/-! ### 4. CS-EBT2 Predictor–Corrector Scheme and Structural Bridges -/

section CsEbt2Scheme

/-- Scalar CS-EBT2 predictor step for $u_t + f(u)_x = \varepsilon^{-1} g(u)$. -/
def IsCsEbt2ScalarPredictor (f g : ℝ → ℝ) (ε dt dx uL uC uR uPred : ℝ) : Prop :=
  uPred = uC + (dt / 2) * (g uPred / ε - minmod (f uR - f uC) (f uC - f uL) / dx)

/-- Scalar CS-EBT2 corrector step on the staggered cell `[x_i, x_{i+1}]`. -/
def IsCsEbt2ScalarCorrector (f g dg : ℝ → ℝ) (ε dt dx uL uR uL' uR' uPredL uPredR uNext : ℝ) :
    Prop :=
  uNext =
    (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') - (dt / dx) * (f uPredR - f uPredL) +
      csEbt2SourceApprox dt dx ε (g uNext) (dg uL) (dg uR) (f uL) (f uR)

/-- System CS-EBT2 predictor step on `Fin d → ℝ` for $U_t + F(U)_x = \varepsilon^{-1} g(U)$. -/
def IsCsEbt2SystemPredictor {d : ℕ} (F g : (Fin d → ℝ) → (Fin d → ℝ)) (ε dt dx : ℝ)
    (UL UC UR UPred : Fin d → ℝ) : Prop :=
  UPred = UC + (dt / 2) • (ε⁻¹ • g UPred - dx⁻¹ • vecMinmod (F UR - F UC) (F UC - F UL))

/-- System CS-EBT2 corrector step on `Fin d → ℝ` using matrix Jacobian `Dg`. -/
def IsCsEbt2SystemCorrector {d : ℕ} (F g : (Fin d → ℝ) → (Fin d → ℝ))
    (Dg : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (ε dt dx : ℝ)
    (UL UR UL' UR' UPredL UPredR UNext : Fin d → ℝ) : Prop :=
  UNext =
    (1 / 2 : ℝ) • (UL + UR) + (1 / 8 : ℝ) • (UL' - UR') - (dt / dx) • (F UPredR - F UPredL) +
      csEbt2SystemSourceApprox dt dx ε (g UNext) (Dg UL) (Dg UR) (F UL) (F UR)

section
variable {f g dg : ℝ → ℝ} {ε dt dx uL uC uR uL' uR' uPred uPredL uPredR uNext : ℝ}
theorem isCsEbt2ScalarPredictor_def :
    IsCsEbt2ScalarPredictor f g ε dt dx uL uC uR uPred = (uPred = uC +
      (dt / 2) * (g uPred / ε - minmod (f uR - f uC) (f uC - f uL) / dx)) := by rfl
@[simp, grind =] theorem isCsEbt2ScalarPredictor_iff :
    IsCsEbt2ScalarPredictor f g ε dt dx uL uC uR uPred ↔ uPred = uC +
      (dt / 2) * (g uPred / ε - minmod (f uR - f uC) (f uC - f uL) / dx) := Iff.rfl
theorem isCsEbt2ScalarCorrector_def :
    IsCsEbt2ScalarCorrector f g dg ε dt dx uL uR uL' uR' uPredL uPredR uNext =
      (uNext = (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
        (dt / dx) * (f uPredR - f uPredL) +
        csEbt2SourceApprox dt dx ε (g uNext) (dg uL) (dg uR) (f uL) (f uR)) := by rfl
@[simp, grind =] theorem isCsEbt2ScalarCorrector_iff :
    IsCsEbt2ScalarCorrector f g dg ε dt dx uL uR uL' uR' uPredL uPredR uNext ↔
      uNext = (1 / 2) * (uL + uR) + (1 / 8) * (uL' - uR') -
        (dt / dx) * (f uPredR - f uPredL) +
        csEbt2SourceApprox dt dx ε (g uNext) (dg uL) (dg uR) (f uL) (f uR) := Iff.rfl
end

section
variable {d : ℕ} {F g : (Fin d → ℝ) → (Fin d → ℝ)}
  {Dg : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {ε dt dx : ℝ}
  {UL UC UR UL' UR' UPred UPredL UPredR UNext : Fin d → ℝ}
theorem isCsEbt2SystemPredictor_def :
    IsCsEbt2SystemPredictor F g ε dt dx UL UC UR UPred = (UPred = UC +
      (dt / 2) • (ε⁻¹ • g UPred - dx⁻¹ • vecMinmod (F UR - F UC) (F UC - F UL))) := by rfl
@[simp, grind =] theorem isCsEbt2SystemPredictor_iff :
    IsCsEbt2SystemPredictor F g ε dt dx UL UC UR UPred ↔ UPred = UC +
      (dt / 2) • (ε⁻¹ • g UPred - dx⁻¹ • vecMinmod (F UR - F UC) (F UC - F UL)) := Iff.rfl
theorem isCsEbt2SystemCorrector_def :
    IsCsEbt2SystemCorrector F g Dg ε dt dx UL UR UL' UR' UPredL UPredR UNext =
      (UNext = (1 / 2 : ℝ) • (UL + UR) + (1 / 8 : ℝ) • (UL' - UR') -
        (dt / dx) • (F UPredR - F UPredL) +
        csEbt2SystemSourceApprox dt dx ε (g UNext) (Dg UL) (Dg UR) (F UL) (F UR)) := by rfl
@[simp, grind =] theorem isCsEbt2SystemCorrector_iff :
    IsCsEbt2SystemCorrector F g Dg ε dt dx UL UR UL' UR' UPredL UPredR UNext ↔
      UNext = (1 / 2 : ℝ) • (UL + UR) + (1 / 8 : ℝ) • (UL' - UR') -
        (dt / dx) • (F UPredR - F UPredL) +
        csEbt2SystemSourceApprox dt dx ε (g UNext) (Dg UL) (Dg UR) (F UL) (F UR) := Iff.rfl
end

/-- Constant-equilibrium preservation for the scalar CS-EBT2 scheme. -/
theorem csEbt2Scalar_const_equilibrium {f g : ℝ → ℝ} (dg : ℝ → ℝ) (ε dt dx : ℝ) {c : ℝ}
    (hc : g c = 0) :
    IsCsEbt2ScalarPredictor f g ε dt dx c c c c ∧
      IsCsEbt2ScalarCorrector f g dg ε dt dx c c 0 0 c c c := by
  refine ⟨by simp [hc], ?_⟩; simp [hc, csEbt2SourceApprox_const_eq]; ring

/-- Constant-equilibrium preservation for the system CS-EBT2 scheme. -/
theorem csEbt2System_const_equilibrium {d : ℕ} {F g : (Fin d → ℝ) → (Fin d → ℝ)}
    (Dg : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (ε dt dx : ℝ) {c : Fin d → ℝ}
    (hc : g c = 0) :
    IsCsEbt2SystemPredictor F g ε dt dx c c c c ∧
      IsCsEbt2SystemCorrector F g Dg ε dt dx c c 0 0 c c c := by
  refine ⟨by simp [hc], ?_⟩
  simp only [isCsEbt2SystemCorrector_iff, hc, sub_self, smul_zero, sub_zero,
    csEbt2SystemSourceApprox_const_eq, add_zero]
  rw [← two_smul ℝ c, smul_smul]; norm_num

/-- Non-degenerate 2-component Jin–Xin equilibrium preservation for the system CS-EBT2 scheme. -/
theorem jinXin_csEbt2System_equilibrium (a ε dt dx u₀ : ℝ) :
    let Dg : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 0], ![a, -1]]
    let c : Fin 2 → ℝ := ![u₀, a * u₀]
    IsCsEbt2SystemPredictor jinXinFlux (jinXinRelaxSource a) ε dt dx c c c c ∧
      IsCsEbt2SystemCorrector jinXinFlux (jinXinRelaxSource a) Dg ε dt dx c c 0 0 c c c := by
  intro Dg c; refine csEbt2System_const_equilibrium Dg ε dt dx ?_
  ext i; fin_cases i <;> simp [c]

/-- Bridge between zero-source scalar CS-EBT2 corrector and `conservativeUpdate` on the staggered
cell reconstruction average. -/
theorem isCsEbt2ScalarCorrector_zero_source_iff_conservativeUpdate (f : ℝ → ℝ) (ε dt dx : ℝ)
    (u u' uPred : ℤ → ℝ) (i : ℤ) (uNext : ℝ) :
    IsCsEbt2ScalarCorrector f 0 0 ε dt dx
        (u i) (u (i + 1)) (u' i) (u' (i + 1)) (uPred i) (uPred (i + 1)) uNext ↔
      uNext = conservativeUpdate dt dx
        (fun k ↦ (1 / 2) * (u k + u (k + 1)) + (1 / 8) * (u' k - u' (k + 1)))
        (fun k ↦ f (uPred (k + 1))) i := by simp [conservativeUpdate_def, sub_add_cancel]

/-- Exact discrete mass conservation over `[iMin, iMax]` for the zero-source scalar CS-EBT2
corrector, via `sum_Icc_conservativeUpdate`. -/
theorem sum_Icc_csEbt2ScalarCorrector_zero_source {f : ℝ → ℝ} {ε dt dx : ℝ}
    {u u' uPred uNext : ℤ → ℝ} {iMin iMax : ℤ} (h : iMin ≤ iMax)
    (hstep : ∀ i ∈ Finset.Icc iMin iMax, IsCsEbt2ScalarCorrector f 0 0 ε dt dx
      (u i) (u (i + 1)) (u' i) (u' (i + 1)) (uPred i) (uPred (i + 1)) (uNext i)) :
    ∑ i ∈ Finset.Icc iMin iMax, uNext i =
      (∑ i ∈ Finset.Icc iMin iMax,
        ((1 / 2) * (u i + u (i + 1)) + (1 / 8) * (u' i - u' (i + 1)))) -
        (dt / dx) * (f (uPred (iMax + 1)) - f (uPred iMin)) := by
  have heq : ∑ i ∈ Finset.Icc iMin iMax, uNext i = ∑ i ∈ Finset.Icc iMin iMax,
      conservativeUpdate dt dx (fun k ↦ (1 / 2) * (u k + u (k + 1)) +
        (1 / 8) * (u' k - u' (k + 1))) (fun k ↦ f (uPred (k + 1))) i :=
    Finset.sum_congr rfl fun i hi ↦ (isCsEbt2ScalarCorrector_zero_source_iff_conservativeUpdate
      f ε dt dx u u' uPred i (uNext i)).mp (hstep i hi)
  rw [heq, sum_Icc_conservativeUpdate dt dx _ _ h, smul_eq_mul, sub_add_cancel]

/-- Bridge between zero-source system CS-EBT2 corrector and `conservativeUpdate` on `Fin d → ℝ`. -/
theorem isCsEbt2SystemCorrector_zero_source_iff_conservativeUpdate {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (ε dt dx : ℝ)
    (U U' UPred : ℤ → Fin d → ℝ) (i : ℤ) (UNext : Fin d → ℝ) :
    IsCsEbt2SystemCorrector F 0 (fun _ ↦ 0) ε dt dx
        (U i) (U (i + 1)) (U' i) (U' (i + 1)) (UPred i) (UPred (i + 1)) UNext ↔
      UNext = conservativeUpdate dt dx
        (fun k ↦ (1 / 2 : ℝ) • (U k + U (k + 1)) + (1 / 8 : ℝ) • (U' k - U' (k + 1)))
        (fun k ↦ F (UPred (k + 1))) i := by simp [conservativeUpdate_def]

/-- Spatially homogeneous reduction of the scalar CS-EBT2 predictor step to
`IsCsEbt2OdePredictor`. -/
theorem isCsEbt2ScalarPredictor_const_iff_ode (f g : ℝ → ℝ) (ε dt dx y₀ yHalf : ℝ) :
    IsCsEbt2ScalarPredictor f g ε dt dx y₀ y₀ y₀ yHalf ↔
      IsCsEbt2OdePredictor (0 : ℝ → ℝ) (fun y ↦ ε⁻¹ * g y) dt y₀ yHalf := by
  simp only [isCsEbt2ScalarPredictor_iff, sub_self, minmod_zero_left, isCsEbt2OdePredictor_iff,
    Pi.zero_apply, smul_eq_mul, div_eq_mul_inv]; ring_nf

/-- Direct scalar formula for the spatially homogeneous CS-EBT2 predictor step. -/
theorem isCsEbt2ScalarPredictor_const_iff (f g : ℝ → ℝ) (ε dt dx y₀ yHalf : ℝ) :
    IsCsEbt2ScalarPredictor f g ε dt dx y₀ y₀ y₀ yHalf ↔
      yHalf = y₀ + (dt / 2) * (ε⁻¹ * g yHalf) := by
  rw [isCsEbt2ScalarPredictor_const_iff_ode, isCsEbt2OdePredictor_iff]; simp

/-- Direct scalar formula for the spatially homogeneous CS-EBT2 corrector step. -/
theorem isCsEbt2ScalarCorrector_const_iff (f g dg : ℝ → ℝ) (ε dt dx y₀ yHalf y₁ : ℝ) :
    IsCsEbt2ScalarCorrector f g dg ε dt dx y₀ y₀ 0 0 yHalf yHalf y₁ ↔
      y₁ = y₀ + dt * (ε⁻¹ * g y₁) - (dt ^ 2 / 2) * (ε⁻¹ * dg y₀) * (ε⁻¹ * g y₁) := by
  simp only [isCsEbt2ScalarCorrector_iff, sub_self, mul_zero, add_zero, sub_zero,
    csEbt2SourceApprox_def, zero_div]
  have heq : (1 / 2 : ℝ) * (y₀ + y₀) + (dt / (2 * ε)) * (2 * g y₁ -
      (dt / 2) * (dg y₀ + dg y₀) * (g y₁ / ε)) =
      y₀ + dt * (ε⁻¹ * g y₁) - (dt ^ 2 / 2) * (ε⁻¹ * dg y₀) * (ε⁻¹ * g y₁) := by
    simp only [div_eq_mul_inv]; ring
  rw [heq]

/-- Spatially homogeneous reduction of the scalar CS-EBT2 corrector step to
`IsCsEbt2OdeCorrectorPde`. -/
theorem isCsEbt2ScalarCorrector_const_iff_odePde (f : ℝ → ℝ) {g : ℝ → ℝ} (ε dt dx : ℝ)
    {y₀ yHalf y₁ : ℝ} (hg : DifferentiableAt ℝ g y₀) :
    IsCsEbt2ScalarCorrector f g (deriv g) ε dt dx y₀ y₀ 0 0 yHalf yHalf y₁ ↔
      IsCsEbt2OdeCorrectorPde (0 : ℝ → ℝ) (fun y ↦ ε⁻¹ * g y) dt y₀ yHalf y₁ := by
  rw [isCsEbt2ScalarCorrector_const_iff, isCsEbt2OdeCorrectorPde_iff]
  simp only [Pi.zero_apply, mul_zero, add_zero, smul_eq_mul, fderiv_eq_deriv_mul,
    deriv_const_mul _ hg, mul_assoc]

/-- Spatially homogeneous reduction of the system CS-EBT2 predictor step to
`IsCsEbt2OdePredictor`. -/
theorem isCsEbt2SystemPredictor_const_iff_ode {d : ℕ} (F g : (Fin d → ℝ) → (Fin d → ℝ))
    (ε dt dx : ℝ) (y₀ yHalf : Fin d → ℝ) :
    IsCsEbt2SystemPredictor F g ε dt dx y₀ y₀ y₀ yHalf ↔
      IsCsEbt2OdePredictor (0 : (Fin d → ℝ) → (Fin d → ℝ)) (fun y ↦ ε⁻¹ • g y) dt y₀ yHalf := by
  simp [isCsEbt2SystemPredictor_iff, isCsEbt2OdePredictor_iff]

/-- Spatially homogeneous reduction of the system CS-EBT2 corrector step to
`IsCsEbt2OdeCorrectorPde`. -/
theorem isCsEbt2SystemCorrector_const_iff_odePde {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ)) {g : (Fin d → ℝ) → (Fin d → ℝ)}
    {Dg : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (ε dt dx : ℝ) {y₀ yHalf y₁ : Fin d → ℝ}
    (hg : HasFDerivAt g (Matrix.toLin' (Dg y₀)).toContinuousLinearMap y₀) :
    IsCsEbt2SystemCorrector F g Dg ε dt dx y₀ y₀ 0 0 yHalf yHalf y₁ ↔
      IsCsEbt2OdeCorrectorPde (0 : (Fin d → ℝ) → (Fin d → ℝ))
        (fun y ↦ ε⁻¹ • g y) dt y₀ yHalf y₁ := by
  have hfd : fderiv ℝ (fun y ↦ ε⁻¹ • g y) y₀ =
      ε⁻¹ • (Matrix.toLin' (Dg y₀)).toContinuousLinearMap := (hg.const_smul ε⁻¹).fderiv
  rw [isCsEbt2SystemCorrector_iff, isCsEbt2OdeCorrectorPde_iff, hfd]
  simp only [sub_self, smul_zero, add_zero, sub_zero, Pi.zero_apply,
    csEbt2SystemSourceApprox_def, smul_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply]
  have h1 : (1 / 2 : ℝ) • (y₀ + y₀) = y₀ := by rw [← two_smul ℝ y₀, smul_smul]; norm_num
  have h2 : (dt / (2 * ε)) • ((2 : ℝ) • g y₁ - (dt / 2) • ((Dg y₀ + Dg y₀) *ᵥ (ε⁻¹ • g y₁))) =
      dt • (ε⁻¹ • g y₁) - (dt ^ 2 / 2) • (ε⁻¹ • (Dg y₀ *ᵥ (ε⁻¹ • g y₁))) := by
    rw [← two_smul ℝ (Dg y₀), Matrix.smul_mulVec, smul_smul]
    ext k; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [h1, h2, sub_eq_add_neg, sub_eq_add_neg, add_assoc]

/-- Non-vacuity and non-tautology witness on a spatially varying, non-equilibrium linear state. -/
theorem exists_nontrivial_csEbt2Scalar_step :
    let f : ℝ → ℝ := id
    let g : ℝ → ℝ := fun u ↦ -u
    let dg : ℝ → ℝ := fun _ ↦ -1
    IsCsEbt2ScalarPredictor f g 1 1 1 0 1 2 (1 / 3) ∧
      IsCsEbt2ScalarCorrector f g dg 1 1 1 1 2 1 1 (1 / 3) 1 (2 / 15) ∧
      ¬ IsCsEbt2ScalarCorrector f g dg 1 1 1 1 2 1 1 (1 / 3) 1 1 := by
  intro f g dg; refine ⟨?_, ?_, ?_⟩ <;> simp [f, g, dg, csEbt2SourceApprox_def] <;> norm_num

end CsEbt2Scheme

end

end Papers.arxiv_2510_08134
