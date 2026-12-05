module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Test Functions and Nonnegativity Localization for Cubed-Laplacian Systems

This module develops the measure-theoretic nonnegativity localization bridges and smooth compactly
supported bump test functions on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) used to derive
necessary conditions for the preservation of nonnegativity of solutions to parabolic reaction-
convection-diffusion systems with the cubed Laplacian $\Delta^3$.

Specifically, we establish:
1. Measure-theoretic and pointwise nonnegativity criteria for functions on $\mathbb{R}^d$ whose
   integral pairings against smooth compactly supported or square-integrable nonnegative test
   functions are nonnegative (`Papers.«arxiv-2509.19520».nonneg_of_ae_nonneg_of_continuous`,
   `Papers.«arxiv-2509.19520».nonneg_of_forall_integral_mul_bump_nonneg`,
   `Papers.«arxiv-2509.19520».ae_nonneg_of_forall_integral_mul_compactSupport_nonneg`,
   `Papers.«arxiv-2509.19520».ae_nonneg_of_forall_memLp_integral_mul_nonneg`,
   `Papers.«arxiv-2509.19520».nonneg_of_forall_memLp_integral_mul_nonneg`).
2. Smooth compactly supported nonnegative test functions localized near the origin with prescribed
   jets for the cubed Laplacian $\Delta^3$ and first-order coordinate derivatives:
   - `Papers.«arxiv-2509.19520».exists_cubedLaplacian_exp_bump` and
     `Papers.«arxiv-2509.19520».exists_cubedLaplacian_exp_bump_neg`: localizing
     $y \mapsto 2 - \exp(\sum_{m=1}^d y_m)$ so that $\varphi(0) = 1$,
     $\partial_{y_i} \varphi(0) = -1$, and $\Delta^3 \varphi(0) = -d^3$ ($< 0$ when $d \neq 0$);
   - `Papers.«arxiv-2509.19520».exists_convection_exp_bump`: localizing $y \mapsto \exp(-s y_{i_0})$
     so that
     $\psi(0) = 1$ and $\partial_{y_i} \psi(0) = -s \delta_{i, i_0}$;
   - `Papers.«arxiv-2509.19520».exists_plateau_bump`: a smooth compactly supported plateau cutoff
     equal to $1$ near $0$,
     with vanishing first derivatives and cubed Laplacian at $0$;
   - `Papers.«arxiv-2509.19520».exists_sixthOrder_neg_laplacian_bump`: localizing $y \mapsto y_0^2 -
     y_0^6$ on the unit
     ball when $d \neq 0$ to witness failure of the elliptic maximum principle for $\Delta^3$ at a
     global minimum ($\eta \ge 0$, $\eta(0) = 0$, $\nabla \eta(0) = 0$, and
     $\Delta^3 \eta(0) = -720 < 0$).

## Main declarations

* `Papers.«arxiv-2509.19520».nonneg_of_ae_nonneg_of_continuous`: a continuous function on
  $\mathbb{R}^d$ that is
  Lebesgue-almost-everywhere nonnegative is nonnegative everywhere.
* `Papers.«arxiv-2509.19520».nonneg_of_forall_integral_mul_bump_nonneg`: if a continuous function
  has nonnegative
  integral against every nonnegative $C_c^\infty(\mathbb{R}^d)$ test function, it is nonnegative
  everywhere.
* `Papers.«arxiv-2509.19520».ae_nonneg_of_forall_integral_mul_compactSupport_nonneg`:
  almost-everywhere nonnegativity
  from nonnegative pairings against nonnegative $C_c^\infty(\mathbb{R}^d)$ test functions.
* `Papers.«arxiv-2509.19520».ae_nonneg_of_forall_memLp_integral_mul_nonneg`: almost-everywhere
  nonnegativity of an
  $L^2(\mathbb{R}^d)$ function from nonnegative pairings against nonnegative $L^2(\mathbb{R}^d)$
  functions.
* `Papers.«arxiv-2509.19520».nonneg_of_forall_memLp_integral_mul_nonneg`: pointwise nonnegativity of
  a continuous
  $L^2(\mathbb{R}^d)$ function from nonnegative pairings against nonnegative $L^2(\mathbb{R}^d)$
  functions.
* `Papers.«arxiv-2509.19520».exists_cubedLaplacian_exp_bump`: smooth compactly supported nonnegative
  exponential bump
  with $\varphi(0) = 1$, $\partial_{y_i} \varphi(0) = -1$, and $\Delta^3 \varphi(0) = -d^3$.
* `Papers.«arxiv-2509.19520».exists_cubedLaplacian_exp_bump_neg`: positive-dimension specialization
  recording
  $\Delta^3 \varphi(0) < 0$.
* `Papers.«arxiv-2509.19520».exists_convection_exp_bump`: smooth compactly supported nonnegative
  convective bump with
  $\psi(0) = 1$ and $\partial_{y_i} \psi(0) = -s \delta_{i, i_0}$.
* `Papers.«arxiv-2509.19520».exists_plateau_bump`: smooth compactly supported nonnegative plateau
  bump equal to $1$ at
  $0$ with vanishing first derivatives and cubed Laplacian at $0$.
* `Papers.«arxiv-2509.19520».exists_sixthOrder_neg_laplacian_bump`: smooth compactly supported
  nonnegative polynomial
  bump achieving a global minimum $\eta(0) = 0$ while $\Delta^3 \eta(0) = -720$.

## Source correspondence

* `sc0` (`bioc.tex`, lines 377–388) — `Papers.«arxiv-2509.19520».nonneg_of_ae_nonneg_of_continuous`,
  `Papers.«arxiv-2509.19520».nonneg_of_forall_integral_mul_bump_nonneg`,
  `Papers.«arxiv-2509.19520».ae_nonneg_of_forall_integral_mul_compactSupport_nonneg`,
  `Papers.«arxiv-2509.19520».ae_nonneg_of_forall_memLp_integral_mul_nonneg`,
  `Papers.«arxiv-2509.19520».nonneg_of_forall_memLp_integral_mul_nonneg`.
* `sc` (`bioc.tex`, lines 405–415) — `Papers.«arxiv-2509.19520».exists_cubedLaplacian_exp_bump`,
  `Papers.«arxiv-2509.19520».exists_cubedLaplacian_exp_bump_neg`.
* `sc1` (`bioc.tex`, lines 431–445) — `Papers.«arxiv-2509.19520».exists_convection_exp_bump`.
* Spatially localized evaluation of the reaction term (`bioc.tex`, lines 446–452) —
  `Papers.«arxiv-2509.19520».exists_plateau_bump`.
* Failure of the maximum principle for the cubed Laplacian (`bioc.tex`, lines 155–156) —
  `Papers.«arxiv-2509.19520».exists_sixthOrder_neg_laplacian_bump`.
-/

public section

namespace Papers.arxiv_2509_19520

open Filter InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-!
### Measure-Theoretic Nonnegativity Bridges
-/

/-- If a continuous scalar function on `EuclideanSpace ℝ (Fin d)` is nonnegative almost everywhere
with respect to Lebesgue measure, then it is nonnegative at every point. -/
theorem nonneg_of_ae_nonneg_of_continuous {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Continuous g) (h_ae : 0 ≤ᵐ[volume] g) :
    ∀ x, 0 ≤ g x := by
  intro x
  have hd : Dense {y : EuclideanSpace ℝ (Fin d) | 0 ≤ g y} :=
    Measure.dense_of_ae (μ := volume) h_ae
  have hcl : closure {y : EuclideanSpace ℝ (Fin d) | 0 ≤ g y} = {y | 0 ≤ g y} :=
    (isClosed_le continuous_const hg).closure_eq
  exact Set.eq_univ_iff_forall.mp (hcl ▸ hd.closure_eq) x

/-- If a continuous scalar function `g` on `EuclideanSpace ℝ (Fin d)` satisfies
`0 ≤ ∫ x, g x * v x` for every smooth compactly supported nonnegative function `v`, then
`0 ≤ g x₀` for every `x₀`. -/
theorem nonneg_of_forall_integral_mul_bump_nonneg {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Continuous g)
    (h : ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ v → HasCompactSupport v → (∀ x, 0 ≤ v x) → 0 ≤ ∫ x, g x * v x) :
    ∀ x₀, 0 ≤ g x₀ := by
  intro x₀
  by_contra hgx₀
  have hg_neg : g x₀ < 0 := lt_of_not_ge hgx₀
  have h_nhds : {x : EuclideanSpace ℝ (Fin d) | g x < g x₀ / 2} ∈ 𝓝 x₀ :=
    (isOpen_lt hg continuous_const).mem_nhds (show g x₀ < g x₀ / 2 by linarith)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp h_nhds
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x₀ (r / 2)
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ r
  have hKU : K ⊆ U := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨v, hv_smooth, hv_range, hv_one, hv_cpt, hv_tsupp⟩ :=
    (isCompact_closedBall x₀ (r / 2)).exists_contDiff_cutoff Metric.isOpen_ball hKU
  have hv_nonneg : ∀ x, 0 ≤ v x := fun x ↦ (hv_range (Set.mem_range_self x)).1
  have hint_gv : Integrable (fun x ↦ g x * v x) volume :=
    (hg.mul hv_smooth.continuous).integrable_of_hasCompactSupport hv_cpt.mul_left
  have hint_ind : Integrable (K.indicator fun _ ↦ g x₀ / 2) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hpt : ∀ x, g x * v x ≤ K.indicator (fun _ ↦ g x₀ / 2) x := fun x ↦ by
    by_cases hxK : x ∈ K
    · have hv1 : v x = 1 := interior_subset (hv_one hxK)
      have hgx : g x ≤ g x₀ / 2 := (hr_sub (hKU hxK)).le
      rw [Set.indicator_of_mem hxK, hv1, mul_one]
      exact hgx
    · rw [Set.indicator_of_notMem hxK]
      by_cases hxv : x ∈ tsupport v
      · have hgx : g x < 0 := (hr_sub (hv_tsupp hxv)).trans (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg hgx.le (hv_nonneg x)
      · rw [image_eq_zero_of_notMem_tsupport hxv, mul_zero]
  have h_le : ∫ x, g x * v x ≤ volume.real K * (g x₀ / 2) := by
    calc ∫ x, g x * v x
        ≤ ∫ x, K.indicator (fun _ ↦ g x₀ / 2) x := integral_mono hint_gv hint_ind hpt
      _ = volume.real K * (g x₀ / 2) := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
  have hvol_pos : 0 < volume.real K :=
    ENNReal.toReal_pos
      (Metric.measure_closedBall_pos volume x₀ (half_pos hr)).ne'
      measure_closedBall_lt_top.ne
  have h_int_neg : ∫ x, g x * v x < 0 :=
    h_le.trans_lt (mul_neg_of_pos_of_neg hvol_pos (by linarith))
  exact h_int_neg.not_ge (h v hv_smooth hv_cpt hv_nonneg)

/-- If a continuous scalar function `g` on `EuclideanSpace ℝ (Fin d)` has nonnegative integral
against every smooth compactly supported nonnegative test function, then `g` is nonnegative
almost everywhere with respect to Lebesgue measure. -/
theorem ae_nonneg_of_forall_integral_mul_compactSupport_nonneg {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g)
    (h : ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ v → HasCompactSupport v → (∀ x, 0 ≤ v x) → 0 ≤ ∫ x, g x * v x) :
    0 ≤ᵐ[volume] g :=
  Eventually.of_forall (nonneg_of_forall_integral_mul_bump_nonneg hg h)

/-- If a square-integrable scalar function `g` on `EuclideanSpace ℝ (Fin d)` has nonnegative
integral against every square-integrable nonnegative function `v`, then `g` is nonnegative almost
everywhere with respect to Lebesgue measure. -/
theorem ae_nonneg_of_forall_memLp_integral_mul_nonneg {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_lp : MemLp g 2 volume)
    (h : ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp v 2 volume → (∀ x, 0 ≤ v x) → 0 ≤ ∫ x, g x * v x) :
    0 ≤ᵐ[volume] g := by
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-g x) 0
  have hv_meas : AEStronglyMeasurable v volume :=
    hg_lp.aestronglyMeasurable.neg.sup aestronglyMeasurable_const
  have hv_lp : MemLp v 2 volume := by
    refine hg_lp.of_le hv_meas (Eventually.of_forall fun x ↦ ?_)
    rcases le_total (-g x) 0 with hgx | hgx
    · simp [v, max_eq_right hgx]
    · simp [v, max_eq_left hgx]
  have hv_nonneg : ∀ x, 0 ≤ v x := fun x ↦ le_max_right _ _
  have hprod : (fun x ↦ g x * v x) = fun x ↦ -(v x ^ 2) := by
    funext x
    rcases le_total (-g x) 0 with hgx | hgx
    · simp [v, max_eq_right hgx]
    · simp only [v, max_eq_left hgx]
      ring
  have h_ge : 0 ≤ ∫ x, -(v x ^ 2) := hprod ▸ h v hv_lp hv_nonneg
  rw [integral_neg] at h_ge
  have h_int_nonneg : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun x ↦ sq_nonneg (v x)
  have h_int_zero : ∫ x, v x ^ 2 = 0 := le_antisymm (by linarith) h_int_nonneg
  have hv_sq_ae : (fun x ↦ v x ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (v x)) hv_lp.integrable_sq).mp h_int_zero
  filter_upwards [hv_sq_ae] with x hx
  have hvx : max (-g x) 0 = 0 := sq_eq_zero_iff.mp hx
  have hneg : -g x ≤ 0 := hvx ▸ le_max_left (-g x) 0
  simpa using neg_nonpos.mp hneg

/-- If a continuous square-integrable scalar function `g` on `EuclideanSpace ℝ (Fin d)` has
nonnegative integral against every square-integrable nonnegative function `v`, then `g` is
nonnegative at every point. -/
theorem nonneg_of_forall_memLp_integral_mul_nonneg {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (hg_lp : MemLp g 2 volume)
    (h : ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp v 2 volume → (∀ x, 0 ≤ v x) → 0 ≤ ∫ x, g x * v x) :
    ∀ x, 0 ≤ g x :=
  nonneg_of_ae_nonneg_of_continuous hg (ae_nonneg_of_forall_memLp_integral_mul_nonneg hg_lp h)

/-!
### Smooth Cutoff Localization and Linear-Profile Calculus Helpers
-/

/-- Localizes a smooth profile `p` that is nonnegative on an open neighborhood `U` of `0` by
multiplying by a smooth compactly supported `[0, 1]`-valued cutoff equal to `1` near `0`,
preserving `p 0`, all first coordinate derivatives at `0`, and all iterated Laplacians at `0`. -/
private lemma exists_localized_smooth_bump {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ U)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ ∞ p) (hp_nonneg : ∀ y ∈ U, 0 ≤ p y) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧
      (∀ y, 0 ≤ φ y) ∧
      φ 0 = p 0 ∧
      (∀ i : Fin d, TauCeti.coordinateDeriv [i] φ 0 = TauCeti.coordinateDeriv [i] p 0) ∧
      ∀ m : ℕ, iteratedLaplacian m φ 0 = iteratedLaplacian m p 0 := by
  have hcpt0 : IsCompact ({0} : Set (EuclideanSpace ℝ (Fin d))) := isCompact_singleton
  obtain ⟨χ, hχ, hχ_range, hχ_one, hχ_cpt, hχ_tsupp⟩ :=
    hcpt0.exists_contDiff_cutoff_eventuallyEq_one hU (Set.singleton_subset_iff.mpr h0)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ χ y * p y
  have hφp : φ =ᶠ[𝓝 0] p := by
    filter_upwards [hχ_one 0 rfl] with y hy
    simp [φ, hy]
  refine ⟨φ, hχ.mul hp, hχ_cpt.mul_right, fun y ↦ ?_, hφp.eq_of_nhds,
    fun i ↦ (hφp.coordinateDeriv [i]).eq_of_nhds,
    fun m ↦ (iteratedLaplacian_congr_nhds m hφp).eq_of_nhds⟩
  by_cases hy : y ∈ tsupport χ
  · exact mul_nonneg (hχ_range (Set.mem_range_self y)).1 (hp_nonneg y (hχ_tsupp hy))
  · simp [φ, image_eq_zero_of_notMem_tsupport hy]

/-- First-order coordinate derivative of a one-dimensional differentiable profile composed with a
continuous linear functional on `EuclideanSpace ℝ (Fin d)`. -/
private lemma coordinateDeriv_singleton_comp_clm {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.coordinateDeriv [i] (fun z ↦ F (L z)) y =
      deriv F (L y) * L (EuclideanSpace.single i 1) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hd : HasFDerivAt (fun z ↦ F (L z)) (deriv F (L y) • L) y :=
    (hF (L y)).hasDerivAt.comp_hasFDerivAt y L.hasFDerivAt
  rw [hd.fderiv, _root_.smul_apply, smul_eq_mul]

/-- Laplacian of a `C²` one-dimensional profile composed with a continuous linear functional on
`EuclideanSpace ℝ (Fin d)`. -/
private lemma laplacian_comp_clm {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Δ (fun y ↦ F (L y)) =
      fun y ↦ (∑ m : Fin d, L (EuclideanSpace.single m 1) ^ 2) * deriv (deriv F) (L y) := by
  funext y
  have hL2 : ContDiffAt ℝ 2 (⇑L) y := L.contDiff.contDiffAt
  have hF2 : ContDiffAt ℝ 2 F (L y) := hF.contDiffAt
  have hΔL : Δ (⇑L) y = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have hf : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [hf, fderiv_const_apply, map_zero]
  have hnorm : ‖∇ (⇑L) y‖ ^ 2 = ∑ m : Fin d, L (EuclideanSpace.single m 1) ^ 2 := by
    rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left (∇ (⇑L) y)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_gradient_left, L.fderiv, EuclideanSpace.basisFun_apply]
  change Δ (F ∘ ⇑L) y = _
  rw [hF2.laplacian_comp hL2, hΔL, hnorm, mul_zero, add_zero, mul_comm]

/-- `k`-fold iterated Laplacian of a smooth one-dimensional profile composed with a continuous
linear functional on `EuclideanSpace ℝ (Fin d)`. -/
private lemma iteratedLaplacian_comp_clm {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    iteratedLaplacian k (fun y ↦ F (L y)) =
      fun y ↦ (∑ m : Fin d, L (EuclideanSpace.single m 1) ^ 2) ^ k * (deriv^[2 * k] F) (L y) := by
  induction k generalizing F with
  | zero =>
    funext y
    simp
  | succ k ih =>
    have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
    have hF'' : ContDiff ℝ ∞ (deriv (deriv F)) := hF.iterate_deriv 2
    rw [iteratedLaplacian_succ' k, laplacian_comp_clm L hF2]
    let c : ℝ := ∑ m : Fin d, L (EuclideanSpace.single m 1) ^ 2
    have hsmul : (fun y ↦ c * deriv (deriv F) (L y)) = c • fun y ↦ deriv (deriv F) (L y) := rfl
    funext y
    have hlin : iteratedLaplacian k (c • fun z ↦ deriv (deriv F) (L z)) y =
        c * iteratedLaplacian k (fun z ↦ deriv (deriv F) (L z)) y := by
      have hcd : ContDiffAt ℝ (2 * k : ℕ) (fun z ↦ deriv (deriv F) (L z)) y :=
        (contDiff_infty.mp (hF''.comp L.contDiff) (2 * k)).contDiffAt
      exact (iteratedLaplacian_smul_nhds c hcd).eq_of_nhds
    rw [hsmul, hlin, congrFun (ih hF'') y]
    have hiter : (deriv^[2 * k] (deriv (deriv F))) (L y) = (deriv^[2 * (k + 1)] F) (L y) := by
      have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hstep, Function.iterate_add_apply]
      rfl
    rw [hiter]
    dsimp only [c]
    ring

/-!
### Cubed-Laplacian Exponential Bump Test Function
-/

/-- For every dimension `d`, there exists a smooth compactly supported nonnegative function
`φ : EuclideanSpace ℝ (Fin d) → ℝ` localizing `y ↦ 2 - exp (∑ m, y m)` near `0` such that
`φ 0 = 1`, `coordinateDeriv [i] φ 0 = -1` for every coordinate `i`, and
`iteratedLaplacian 3 φ 0 = -(d : ℝ) ^ 3`. -/
theorem exists_cubedLaplacian_exp_bump (d : ℕ) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧
      (∀ y, 0 ≤ φ y) ∧
      φ 0 = 1 ∧
      (∀ i : Fin d, TauCeti.coordinateDeriv [i] φ 0 = -1) ∧
      iteratedLaplacian 3 φ 0 = -((d : ℝ) ^ 3) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ m : Fin d, EuclideanSpace.proj m
  let F : ℝ → ℝ := fun t ↦ 2 - Real.exp t
  have hF : ContDiff ℝ ∞ F := contDiff_const.sub Real.contDiff_exp
  have hp : ContDiff ℝ ∞ (fun y ↦ F (L y)) := hF.comp L.contDiff
  have hL_single : ∀ i : Fin d, L (EuclideanSpace.single i 1) = 1 := fun i ↦ by
    simp [L, PiLp.single_apply]
  have hp0 : F (L 0) = 1 := by
    simp only [F, map_zero, Real.exp_zero]
    norm_num
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | 0 < F (L y)}
  have hU : IsOpen U := isOpen_lt continuous_const hp.continuous
  have h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U := by
    change 0 < F (L 0)
    rw [hp0]
    exact zero_lt_one
  obtain ⟨φ, hφ_smooth, hφ_cpt, hφ_nonneg, hφ0, hφ_deriv, hφ_lap⟩ :=
    exists_localized_smooth_bump hU h0U hp (fun _ hy ↦ le_of_lt hy)
  have hderivF : deriv F = -Real.exp := by
    funext t
    exact (((hasDerivAt_const t (2 : ℝ)).sub (Real.hasDerivAt_exp t)).congr_deriv
      (zero_sub _)).deriv
  have hderiv_neg_exp : deriv (-Real.exp) = -Real.exp := by
    funext t
    exact (Real.hasDerivAt_exp t).neg.deriv
  have hiter6 : deriv^[6] F = -Real.exp := by
    simp [Function.iterate_succ_apply', hderivF, hderiv_neg_exp]
  refine ⟨φ, hφ_smooth, hφ_cpt, hφ_nonneg, hφ0.trans hp0, fun i ↦ ?_, ?_⟩
  · rw [hφ_deriv i, coordinateDeriv_singleton_comp_clm L (hF.differentiable (by simp)) i 0,
      hL_single i, hderivF]
    simp
  · rw [hφ_lap 3, congrFun (iteratedLaplacian_comp_clm L hF 3) 0]
    have hsum : (∑ m : Fin d, L (EuclideanSpace.single m 1) ^ 2) = (d : ℝ) := by
      simp [hL_single]
    change (∑ m : Fin d, L (EuclideanSpace.single m 1) ^ 2) ^ 3 * (deriv^[6] F) (L 0) = _
    rw [hsum, hiter6]
    simp

/-- In positive spatial dimension `d ≠ 0`, the cubed-Laplacian exponential bump test function
satisfies `iteratedLaplacian 3 φ 0 = -(d : ℝ) ^ 3 < 0`. -/
theorem exists_cubedLaplacian_exp_bump_neg (d : ℕ) [NeZero d] :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧
      (∀ y, 0 ≤ φ y) ∧
      φ 0 = 1 ∧
      (∀ i : Fin d, TauCeti.coordinateDeriv [i] φ 0 = -1) ∧
      iteratedLaplacian 3 φ 0 = -((d : ℝ) ^ 3) ∧
      iteratedLaplacian 3 φ 0 < 0 := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := exists_cubedLaplacian_exp_bump d
  refine ⟨φ, h1, h2, h3, h4, h5, h6, ?_⟩
  rw [h6]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  exact neg_lt_zero.mpr (pow_pos hd_pos 3)

/-!
### Convective Exponential-Sign Bump Test Function
-/

/-- For every dimension `d`, coordinate `i₀ : Fin d`, and real parameter `s`, there exists a
smooth compactly supported nonnegative function `ψ : EuclideanSpace ℝ (Fin d) → ℝ` localizing
`y ↦ exp (-s * y i₀)` near `0` such that `ψ 0 = 1` and
`coordinateDeriv [i] ψ 0 = if i = i₀ then -s else 0` for every coordinate `i`. -/
theorem exists_convection_exp_bump (d : ℕ) (i₀ : Fin d) (s : ℝ) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ ∧
      HasCompactSupport ψ ∧
      (∀ y, 0 ≤ ψ y) ∧
      ψ 0 = 1 ∧
      ∀ i : Fin d, TauCeti.coordinateDeriv [i] ψ 0 = if i = i₀ then -s else 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  let F : ℝ → ℝ := fun t ↦ Real.exp (-s * t)
  have hF : ContDiff ℝ ∞ F := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hp : ContDiff ℝ ∞ (fun y ↦ F (L y)) := hF.comp L.contDiff
  obtain ⟨ψ, hψ_smooth, hψ_cpt, hψ_nonneg, hψ0, hψ_deriv, -⟩ :=
    exists_localized_smooth_bump isOpen_univ (Set.mem_univ 0) hp
      (fun y _ ↦ (Real.exp_pos _).le)
  have hF0 : F (L 0) = 1 := by
    simp [F]
  have hderivF0 : deriv F 0 = -s := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -s * t) (-s) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-s)
    have hd2 : HasDerivAt F (Real.exp (-s * 0) * (-s)) 0 :=
      (Real.hasDerivAt_exp (-s * 0)).comp 0 hd1
    simpa using hd2.deriv
  refine ⟨ψ, hψ_smooth, hψ_cpt, hψ_nonneg, hψ0.trans hF0, fun i ↦ ?_⟩
  rw [hψ_deriv i, coordinateDeriv_singleton_comp_clm L (hF.differentiable (by simp)) i 0,
    map_zero, hderivF0]
  by_cases hi : i = i₀
  · subst hi
    simp [L]
  · have hsingle : L (EuclideanSpace.single i 1) = 0 := by
      simp [L, Ne.symm hi]
    simp [hi, hsingle]

/-!
### Constant-Plateau Bump Test Function
-/

/-- For every dimension `d`, there exists a smooth compactly supported nonnegative plateau bump
`χ : EuclideanSpace ℝ (Fin d) → ℝ` with `χ 0 = 1`, vanishing first coordinate derivatives at `0`,
and `iteratedLaplacian 3 χ 0 = 0`. -/
theorem exists_plateau_bump (d : ℕ) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      (∀ y, 0 ≤ χ y) ∧
      χ 0 = 1 ∧
      (∀ i : Fin d, TauCeti.coordinateDeriv [i] χ 0 = 0) ∧
      iteratedLaplacian 3 χ 0 = 0 := by
  obtain ⟨χ, hχ_smooth, hχ_cpt, hχ_nonneg, hχ0, hχ_deriv, hχ_lap⟩ :=
    exists_localized_smooth_bump isOpen_univ (Set.mem_univ (0 : EuclideanSpace ℝ (Fin d)))
      (p := fun _ ↦ (1 : ℝ)) contDiff_const (fun _ _ ↦ zero_le_one)
  refine ⟨χ, hχ_smooth, hχ_cpt, hχ_nonneg, hχ0, fun i ↦ ?_, ?_⟩
  · rw [hχ_deriv i, TauCeti.coordinateDeriv_const (1 : ℝ) (List.cons_ne_nil i []), Pi.zero_apply]
  · rw [hχ_lap 3, iteratedLaplacian_const (by omega) (1 : ℝ), Pi.zero_apply]

/-!
### Sixth-Order Anti-Maximum-Principle Polynomial Bump
-/

/-- Helper computing `deriv (fun t ↦ c * t ^ (n + 1))` on `ℝ`. -/
private lemma deriv_const_mul_pow_succ (c : ℝ) (n : ℕ) :
    deriv (fun t : ℝ ↦ c * t ^ (n + 1)) = fun t ↦ (c * (n + 1 : ℝ)) * t ^ n := by
  funext t
  exact (((hasDerivAt_pow (n + 1) t).const_mul c).congr_deriv (by push_cast; ring)).deriv

/-- In positive spatial dimension `d ≠ 0`, there exists a smooth compactly supported nonnegative
function `η : EuclideanSpace ℝ (Fin d) → ℝ` achieving a global minimum `η 0 = 0` with vanishing
first-order coordinate derivatives at `0`, while `iteratedLaplacian 3 η 0 = -720 < 0`. -/
theorem exists_sixthOrder_neg_laplacian_bump (d : ℕ) [NeZero d] :
    ∃ η : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ η ∧
      HasCompactSupport η ∧
      (∀ y, 0 ≤ η y) ∧
      η 0 = 0 ∧
      (∀ i : Fin d, TauCeti.coordinateDeriv [i] η 0 = 0) ∧
      iteratedLaplacian 3 η 0 = -720 := by
  let i₀ : Fin d := 0
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  let F : ℝ → ℝ := fun t ↦ t ^ 2 - t ^ 6
  have hF : ContDiff ℝ ∞ F := (contDiff_id.pow 2).sub (contDiff_id.pow 6)
  have hp : ContDiff ℝ ∞ (fun y ↦ F (L y)) := hF.comp L.contDiff
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hp_nonneg : ∀ y ∈ U, 0 ≤ F (L y) := fun y hy ↦ by
    have hy_norm : ‖y‖ < 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using hy
    have hy0_abs : |y i₀| ≤ 1 := by
      calc |y i₀| = ‖y i₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖y‖ := PiLp.norm_apply_le y i₀
        _ ≤ 1 := hy_norm.le
    have hy0_sq : (y i₀) ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp hy0_abs]
    have hy0_pow4 : (y i₀) ^ 4 ≤ 1 := by
      nlinarith [sq_nonneg (y i₀), hy0_sq]
    change 0 ≤ (y i₀) ^ 2 - (y i₀) ^ 6
    have hfac : (y i₀) ^ 2 - (y i₀) ^ 6 = (y i₀) ^ 2 * (1 - (y i₀) ^ 4) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg (y i₀)) (by linarith)
  obtain ⟨η, hη_smooth, hη_cpt, hη_nonneg, hη0, hη_deriv, hη_lap⟩ :=
    exists_localized_smooth_bump Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one) hp hp_nonneg
  have hd1 : deriv F = fun t ↦ 2 * t ^ 1 - 6 * t ^ 5 := by
    funext t
    exact ((hasDerivAt_pow 2 t).sub (hasDerivAt_pow 6 t)).deriv
  have hd2 : deriv (deriv F) = fun t ↦ 2 - 30 * t ^ 4 := by
    rw [hd1]
    funext t
    have h_a : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 1) 2 t := by
      simpa using (hasDerivAt_pow 1 t).const_mul (2 : ℝ)
    have h_b : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 5) (30 * t ^ 4) t :=
      ((hasDerivAt_pow 5 t).const_mul (6 : ℝ)).congr_deriv (by ring)
    exact (h_a.sub h_b).deriv
  have hd3 : deriv^[3] F = fun t ↦ (-120 : ℝ) * t ^ 3 := by
    change deriv (deriv (deriv F)) = _
    rw [hd2]
    funext t
    have h_b : HasDerivAt (fun x : ℝ ↦ 30 * x ^ 4) (120 * t ^ 3) t :=
      ((hasDerivAt_pow 4 t).const_mul (30 : ℝ)).congr_deriv (by ring)
    exact (((hasDerivAt_const t (2 : ℝ)).sub h_b).congr_deriv (by ring)).deriv
  have hd4 : deriv^[4] F = fun t ↦ (-360 : ℝ) * t ^ 2 := by
    change deriv (deriv^[3] F) = _
    rw [hd3, deriv_const_mul_pow_succ]
    norm_num
  have hd5 : deriv^[5] F = fun t ↦ (-720 : ℝ) * t ^ 1 := by
    change deriv (deriv^[4] F) = _
    rw [hd4, deriv_const_mul_pow_succ]
    norm_num
  have hd6 : deriv^[6] F = fun _ ↦ (-720 : ℝ) := by
    change deriv (deriv^[5] F) = _
    rw [hd5, deriv_const_mul_pow_succ]
    funext t
    norm_num
  have hF0 : F (L 0) = 0 := by simp [F]
  refine ⟨η, hη_smooth, hη_cpt, hη_nonneg, hη0.trans hF0, fun i ↦ ?_, ?_⟩
  · rw [hη_deriv i, coordinateDeriv_singleton_comp_clm L (hF.differentiable (by simp)) i 0,
      map_zero, hd1]
    simp
  · rw [hη_lap 3, congrFun (iteratedLaplacian_comp_clm L hF 3) 0]
    have hsum : (∑ m : Fin d, L (EuclideanSpace.single m 1) ^ 2) = 1 := by
      have hterm : ∀ m : Fin d, L (EuclideanSpace.single m 1) ^ 2 = if m = i₀ then 1 else 0 := by
        intro m
        by_cases hm : m = i₀
        · subst hm
          simp [L]
        · simp [L, hm]
      simp [hterm]
    change (∑ m : Fin d, L (EuclideanSpace.single m 1) ^ 2) ^ 3 * (deriv^[6] F) (L 0) = -720
    rw [hsum, hd6]
    norm_num

end Papers.arxiv_2509_19520
