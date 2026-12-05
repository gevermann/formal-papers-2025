module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Stan, "Localization of critical points in annular conical sets via the method of Nehari
manifold", arXiv:2503.12371 (v1), https://arxiv.org/abs/2503.12371. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.Nehari
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Preliminaries: Hilbert Nehari Manifold, Ball Localization, Ekeland, and Implicit Function

This module formalizes the preliminary definitions, variational principles, and analytical tools of
Section 1 of Andrei Stan, *"Localization of critical points in annular conical sets via the method
of Nehari manifold"* (`arXiv:2503.12371v1`):

1. **Hilbert-space Nehari manifold (`Papers.«arxiv-2503.12371».hilbertNehariManifold`)**: the Riesz-
gradient
   formulation $\mathcal{M} = \{u \in H \setminus \{0\} : \langle \nabla E(u), u \rangle = 0\}$ on
   real Hilbert spaces and its identification with `TauCeti.nehariManifold`.
2. **Ball localization under Leray--Schauder boundary conditions**:
   - Concrete infinite-dimensional counterexample on $L^2(0, 1)$
     (`Papers.«arxiv-2503.12371».SchechterCounterexampleSpace`,
     `Papers.«arxiv-2503.12371».schechterCounterexampleOp`,
     `Papers.«arxiv-2503.12371».schechterCounterexampleEnergy`,
     `Papers.«arxiv-2503.12371».not_schechter_ball_unconditional`) showing that without compactness,
     the
     pointwise Leray--Schauder boundary condition does not yield a Palais--Smale minimizing sequence
     in infinite dimensions.
   - Unconditional Ekeland asymptotic dichotomy
     (`Papers.«arxiv-2503.12371».schechter_ball_asymptotic_dichotomy`), the compact-perturbation
     localization
     theorem of Precup
     (`Papers.«arxiv-2503.12371».schechter_ball_localization_of_compact_perturbation`), and
     the finite-dimensional / proper-space localization corollary
     (`Papers.«arxiv-2503.12371».schechter_ball_localization_of_properSpace`).
3. **Weak Ekeland variational principle (`Papers.«arxiv-2503.12371».ekeland_weak_ereal`,
   `Papers.«arxiv-2503.12371».ekeland_weak_real`)**: extended-real ($\mathbb{R} \cup \{+\infty\}$)
   and
   real-valued formulations on complete metric spaces.
4. **Scalar two-variable $C^1$ implicit function theorem
   (`Papers.«arxiv-2503.12371».implicit_function_scalar_c1`)**: local existence, global uniqueness
   on open
   interval neighborhoods $U_0 \times V_0$, $C^1$ regularity, nonvanishing vertical partial
   derivative, and explicit derivative formula $\xi'(x) = -\mathcal{F}_x(\xi(x), x) /
   \mathcal{F}_y(\xi(x), x)$.

## Main declarations

- `Papers.«arxiv-2503.12371».hilbertNehariManifold`,
  `Papers.«arxiv-2503.12371».hilbertNehariManifold_eq_nehariManifold`,
  `Papers.«arxiv-2503.12371».mem_hilbertNehariManifold_of_gradient_eq_zero`,
  `Papers.«arxiv-2503.12371».mem_hilbertNehariManifold_of_fderiv_eq_zero`.
- `Papers.«arxiv-2503.12371».SchechterCounterexampleSpace`,
  `Papers.«arxiv-2503.12371».schechterCounterexampleOp`,
  `Papers.«arxiv-2503.12371».schechterCounterexampleEnergy`,
  `Papers.«arxiv-2503.12371».contDiff_schechterCounterexampleEnergy`,
  `Papers.«arxiv-2503.12371».gradient_schechterCounterexampleEnergy`,
  `Papers.«arxiv-2503.12371».bddBelow_schechterCounterexampleEnergy`,
  `Papers.«arxiv-2503.12371».sInf_schechterCounterexampleEnergy_lt_zero`,
  `Papers.«arxiv-2503.12371».leraySchauder_schechterCounterexampleEnergy`,
  `Papers.«arxiv-2503.12371».not_exists_palaisSmale_schechterCounterexampleEnergy`,
  `Papers.«arxiv-2503.12371».not_schechter_ball_unconditional`.
- `Papers.«arxiv-2503.12371».schechter_ball_asymptotic_dichotomy`,
  `Papers.«arxiv-2503.12371».schechter_ball_localization_of_compact_perturbation`,
  `Papers.«arxiv-2503.12371».schechter_ball_localization_of_properSpace`.
- `Papers.«arxiv-2503.12371».ekeland_weak_ereal`, `Papers.«arxiv-2503.12371».ekeland_weak_real`.
- `Papers.«arxiv-2503.12371».implicit_function_scalar_c1`.

## Source correspondence

Corresponds to Section 1 (`main.tex`, lines 64--156) of `arXiv:2503.12371v1`:
- Subsection 1.1 (`\label{nehari}`, lines 79--84):
  `Papers.«arxiv-2503.12371».hilbertNehariManifold`,
  `Papers.«arxiv-2503.12371».hilbertNehariManifold_def`,
  `Papers.«arxiv-2503.12371».mem_hilbertNehariManifold_iff`,
  `Papers.«arxiv-2503.12371».hilbertNehariManifold_eq_nehariManifold`,
  `Papers.«arxiv-2503.12371».mem_hilbertNehariManifold_of_gradient_eq_zero`,
  `Papers.«arxiv-2503.12371».mem_hilbertNehariManifold_of_fderiv_eq_zero`.
- Subsection 1.2 (`\label{Schechter}`, lines 102--108):
  `Papers.«arxiv-2503.12371».SchechterCounterexampleSpace`,
  `Papers.«arxiv-2503.12371».schechterCounterexampleOp`,
  `Papers.«arxiv-2503.12371».schechterCounterexampleEnergy`,
  `Papers.«arxiv-2503.12371».not_schechter_ball_unconditional`,
  `Papers.«arxiv-2503.12371».schechter_ball_asymptotic_dichotomy`,
  `Papers.«arxiv-2503.12371».schechter_ball_localization_of_compact_perturbation`,
  `Papers.«arxiv-2503.12371».schechter_ball_localization_of_properSpace`.
- Subsection 1.3 (`\label{ekeland}`, lines 120--133):
  `Papers.«arxiv-2503.12371».ekeland_weak_ereal`,
  `Papers.«arxiv-2503.12371».ekeland_weak_real`.
- Subsection 1.4 (unlabelled implicit function theorem, lines 137--155):
  `Papers.«arxiv-2503.12371».implicit_function_scalar_c1`.

-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2503_12371

/-! ### 1.1 Nehari manifold on real Hilbert spaces -/

section HilbertNehariManifold

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The *Nehari manifold* `{u : H | u ≠ 0 ∧ ⟪gradient E u, u⟫_ℝ = 0}` of a scalar functional
`E : H → ℝ` on a real Hilbert space `H`, formulated via the Riesz gradient `gradient E u`. -/
@[expose] def hilbertNehariManifold (E : H → ℝ) : Set H :=
  {u : H | u ≠ 0 ∧ ⟪gradient E u, u⟫_ℝ = 0}

/-- Definitional equality for `Papers.«arxiv-2503.12371».hilbertNehariManifold`. -/
theorem hilbertNehariManifold_def (E : H → ℝ) :
    hilbertNehariManifold E = {u : H | u ≠ 0 ∧ ⟪gradient E u, u⟫_ℝ = 0} := rfl

/-- Membership characterization for `Papers.«arxiv-2503.12371».hilbertNehariManifold E`. -/
@[simp, grind =] theorem mem_hilbertNehariManifold_iff {E : H → ℝ} {u : H} :
    u ∈ hilbertNehariManifold E ↔ u ≠ 0 ∧ ⟪gradient E u, u⟫_ℝ = 0 := Iff.rfl

/-- On any real Hilbert space, `Papers.«arxiv-2503.12371».hilbertNehariManifold E` coincides with
the Banach
Nehari manifold `TauCeti.nehariManifold E`. -/
theorem hilbertNehariManifold_eq_nehariManifold (E : H → ℝ) :
    hilbertNehariManifold E = TauCeti.nehariManifold E := by
  ext u
  simp [TauCeti.mem_nehariManifold_iff]

/-- Every nonzero point with vanishing Riesz gradient belongs to
`Papers.«arxiv-2503.12371».hilbertNehariManifold E`. -/
theorem mem_hilbertNehariManifold_of_gradient_eq_zero {E : H → ℝ} {u : H} (hu : u ≠ 0)
    (hgrad : gradient E u = 0) : u ∈ hilbertNehariManifold E := by
  simp [hu, hgrad]

/-- Every nonzero critical point (`fderiv ℝ E u = 0`) belongs to
`Papers.«arxiv-2503.12371».hilbertNehariManifold E`. -/
theorem mem_hilbertNehariManifold_of_fderiv_eq_zero {E : H → ℝ} {u : H} (hu : u ≠ 0)
    (hfderiv : fderiv ℝ E u = 0) : u ∈ hilbertNehariManifold E := by
  simp [hu, hfderiv]

end HilbertNehariManifold

/-! ### 1.2 Ball localization: infinite-dimensional counterexample and repaired theorems -/

section SchechterCounterexample

/-- The real Hilbert space $L^2((0, 1), \mathrm{d}x)$ carrying the infinite-dimensional
counterexample to ball localization without compactness. -/
abbrev SchechterCounterexampleSpace : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

private lemma memLp_mul_three_add (u : SchechterCounterexampleSpace) :
    MemLp (fun x : ℝ ↦ (3 + x) * u x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine (Lp.memLp u).of_le_mul (c := 4)
    (((continuous_const.add continuous_id).measurable.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by linarith [hx.1])]
  exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) (norm_nonneg _)

/-- Bounded self-adjoint multiplication operator $(Au)(x) = (3 + x) u(x)$ on $L^2(0, 1)$. -/
noncomputable def schechterCounterexampleOp :
    SchechterCounterexampleSpace →L[ℝ] SchechterCounterexampleSpace :=
  LinearMap.mkContinuous
    { toFun u := (memLp_mul_three_add u).toLp _
      map_add' u v := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add u v] with x hx
        simp only [hx, Pi.add_apply, mul_add]
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    4 fun u ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [MemLp.coeFn_toLp (memLp_mul_three_add u),
        ae_restrict_mem measurableSet_Ioo] with x hx hmem
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx, norm_mul, Real.norm_eq_abs,
        abs_of_pos (by linarith [hmem.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [hmem.2]) (norm_nonneg _)

/-- Pointwise almost-everywhere action of `Papers.«arxiv-2503.12371».schechterCounterexampleOp` on
$(0, 1)$. -/
theorem coeFn_schechterCounterexampleOp (u : SchechterCounterexampleSpace) :
    schechterCounterexampleOp u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ (3 + x) * u x :=
  MemLp.coeFn_toLp (memLp_mul_three_add u)

private lemma inner_schechterCounterexampleOp_comm (u v : SchechterCounterexampleSpace) :
    ⟪schechterCounterexampleOp u, v⟫_ℝ = ⟪u, schechterCounterexampleOp v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_schechterCounterexampleOp u, coeFn_schechterCounterexampleOp v] with x hu hv
  simp only [hu, hv, RCLike.inner_apply, conj_trivial]
  ring

private lemma quadratic_bounds_schechterCounterexampleOp (u : SchechterCounterexampleSpace) :
    3 * ‖u‖ ^ 2 ≤ ⟪schechterCounterexampleOp u, u⟫_ℝ ∧
      ⟪schechterCounterexampleOp u, u⟫_ℝ ≤ 4 * ‖u‖ ^ 2 := by
  have hnorm_sq : ‖u‖ ^ 2 = ∫ x, ⟪u x, u x⟫_ℝ ∂volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint_uu : Integrable (fun x ↦ ⟪u x, u x⟫_ℝ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    L2.integrable_inner u u
  have hint_Au : Integrable (fun x ↦ ⟪schechterCounterexampleOp u x, u x⟫_ℝ)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    L2.integrable_inner (schechterCounterexampleOp u) u
  rw [hnorm_sq, L2.inner_def, ← integral_const_mul, ← integral_const_mul]
  refine ⟨integral_mono_ae (hint_uu.const_mul 3) hint_Au ?_,
    integral_mono_ae hint_Au (hint_uu.const_mul 4) ?_⟩
  · filter_upwards [coeFn_schechterCounterexampleOp u,
      ae_restrict_mem measurableSet_Ioo] with x hu hx
    simp only [hu, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (u x), hx.1]
  · filter_upwards [coeFn_schechterCounterexampleOp u,
      ae_restrict_mem measurableSet_Ioo] with x hu hx
    simp only [hu, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (u x), hx.2]

/-- Smooth quadratic energy functional $E(u) = -\frac{1}{2} \langle Au, u \rangle$ on $L^2(0, 1)$,
where $(Au)(x) = (3 + x) u(x)$. -/
@[expose] noncomputable def schechterCounterexampleEnergy (u : SchechterCounterexampleSpace) : ℝ :=
  -(1 / 2 : ℝ) * ⟪schechterCounterexampleOp u, u⟫_ℝ

/-- Definitional equality for `Papers.«arxiv-2503.12371».schechterCounterexampleEnergy`. -/
theorem schechterCounterexampleEnergy_def :
    schechterCounterexampleEnergy =
      fun u : SchechterCounterexampleSpace ↦ -(1 / 2 : ℝ) * ⟪schechterCounterexampleOp u, u⟫_ℝ :=
  rfl

/-- Evaluation formula for `Papers.«arxiv-2503.12371».schechterCounterexampleEnergy`. -/
@[simp, grind =] theorem schechterCounterexampleEnergy_apply (u : SchechterCounterexampleSpace) :
    schechterCounterexampleEnergy u = -(1 / 2 : ℝ) * ⟪schechterCounterexampleOp u, u⟫_ℝ := rfl

/-- The quadratic functional `Papers.«arxiv-2503.12371».schechterCounterexampleEnergy` is $C^\infty$
smooth. -/
theorem contDiff_schechterCounterexampleEnergy :
    ContDiff ℝ ∞ schechterCounterexampleEnergy :=
  contDiff_const.mul (schechterCounterexampleOp.contDiff.inner ℝ contDiff_id)

/-- The Riesz gradient of `Papers.«arxiv-2503.12371».schechterCounterexampleEnergy` at `u` is
`-schechterCounterexampleOp u`. -/
theorem gradient_schechterCounterexampleEnergy (u : SchechterCounterexampleSpace) :
    gradient schechterCounterexampleEnergy u = -schechterCounterexampleOp u := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have hbil := schechterCounterexampleOp.hasFDerivAt.inner ℝ (hasFDerivAt_id u)
  refine (hbil.const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, inner_neg_left, smul_eq_mul, id_eq]
  have hsym : ⟪schechterCounterexampleOp w, u⟫_ℝ = ⟪schechterCounterexampleOp u, w⟫_ℝ := by
    rw [inner_schechterCounterexampleOp_comm, real_inner_comm]
  linarith

/-- On the closed unit ball of $L^2(0, 1)$,
`Papers.«arxiv-2503.12371».schechterCounterexampleEnergy` is
bounded from below. -/
theorem bddBelow_schechterCounterexampleEnergy :
    BddBelow (schechterCounterexampleEnergy '' Metric.closedBall 0 1) := by
  refine ⟨-2, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hupper := (quadratic_bounds_schechterCounterexampleOp u).2
  rw [schechterCounterexampleEnergy_apply]
  linarith

/-- The infimum of `Papers.«arxiv-2503.12371».schechterCounterexampleEnergy` over the closed unit
ball of
$L^2(0, 1)$ is strictly negative. -/
theorem sInf_schechterCounterexampleEnergy_lt_zero :
    sInf (schechterCounterexampleEnergy '' Metric.closedBall 0 1) < 0 := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ_univ : μ univ = 1 := by
    simp [μ, Real.volume_Ioo]
  have hμ_fin : μ univ ≠ ⊤ := by
    rw [hμ_univ]
    exact ENNReal.one_ne_top
  let u₁ : SchechterCounterexampleSpace := indicatorConstLp 2 MeasurableSet.univ hμ_fin (1 : ℝ)
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul, Measure.real, hμ_univ,
      ENNReal.toReal_one, Real.one_rpow]
  have hu₁_ball : u₁ ∈ Metric.closedBall (0 : SchechterCounterexampleSpace) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hu₁_norm]
  have hu₁_energy : schechterCounterexampleEnergy u₁ ≤ -(3 / 2 : ℝ) := by
    have hlow := (quadratic_bounds_schechterCounterexampleOp u₁).1
    rw [hu₁_norm, one_pow, mul_one] at hlow
    rw [schechterCounterexampleEnergy_apply]
    linarith
  exact (csInf_le bddBelow_schechterCounterexampleEnergy
    (mem_image_of_mem _ hu₁_ball)).trans_lt (by linarith)

/-- Pointwise Leray--Schauder boundary condition for
`Papers.«arxiv-2503.12371».schechterCounterexampleEnergy`
on the unit sphere of $L^2(0, 1)$: because multiplication by $3 + x$ has empty point spectrum,
$\nabla E(u) + \mu u \neq 0$ for all $u \in \partial B_1$ and all $\mu > 0$. -/
theorem leraySchauder_schechterCounterexampleEnergy :
    ∀ u ∈ Metric.sphere (0 : SchechterCounterexampleSpace) 1, ∀ μ > (0 : ℝ),
      gradient schechterCounterexampleEnergy u + μ • u ≠ 0 := by
  intro u hu μ _ hzero
  rw [Metric.mem_sphere, dist_zero_right] at hu
  rw [gradient_schechterCounterexampleEnergy] at hzero
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  have hae_ne : ∀ᵐ x ∂ν, x ≠ μ - 3 := by
    refine ae_mono (Measure.restrict_le_self : ν ≤ volume) (mem_ae_iff.mpr ?_)
    have hc : ({x : ℝ | x ≠ μ - 3})ᶜ = {μ - 3} := by ext x; simp
    rw [hc]
    exact (measure_singleton (μ - 3) : volume {μ - 3} = 0)
  have hu_zero_ae : u =ᵐ[ν] (0 : SchechterCounterexampleSpace) := by
    filter_upwards [Lp.coeFn_add (-schechterCounterexampleOp u) (μ • u),
      Lp.coeFn_neg (schechterCounterexampleOp u), coeFn_schechterCounterexampleOp u,
      Lp.coeFn_smul μ u, Lp.coeFn_zero ℝ 2 ν, hae_ne] with x hadd hneg hop hsmul h0 hxne
    have hpt : (-(schechterCounterexampleOp u) + μ • u) x = 0 := by
      rw [hzero]
      exact h0
    rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hop, hsmul, Pi.smul_apply, smul_eq_mul] at hpt
    have hfac : (μ - 3 - x) * u x = 0 := by linarith
    have hcoeff : μ - 3 - x ≠ 0 := fun hsub ↦ hxne (by linarith)
    rw [h0, Pi.zero_apply]
    exact (mul_eq_zero.mp hfac).resolve_left hcoeff
  have hu_eq_zero : u = 0 := Lp.ext hu_zero_ae
  simp [hu_eq_zero] at hu

/-- No sequence in the closed unit ball of $L^2(0, 1)$ can simultaneously minimize
`Papers.«arxiv-2503.12371».schechterCounterexampleEnergy` and have $\nabla E(u_n) \to 0$. -/
theorem not_exists_palaisSmale_schechterCounterexampleEnergy :
    ¬ ∃ u : ℕ → SchechterCounterexampleSpace,
      (∀ n, u n ∈ Metric.closedBall 0 1) ∧
      Tendsto (schechterCounterexampleEnergy ∘ u) atTop
        (𝓝 (sInf (schechterCounterexampleEnergy '' Metric.closedBall 0 1))) ∧
      Tendsto (fun n ↦ gradient schechterCounterexampleEnergy (u n)) atTop (𝓝 0) := by
  rintro ⟨u, -, hE_lim, hgrad_lim⟩
  have hcoercive (w : SchechterCounterexampleSpace) :
      ‖w‖ ≤ (1 / 3 : ℝ) * ‖gradient schechterCounterexampleEnergy w‖ := by
    have hlow := (quadratic_bounds_schechterCounterexampleOp w).1
    have hcs : ⟪schechterCounterexampleOp w, w⟫_ℝ ≤ ‖schechterCounterexampleOp w‖ * ‖w‖ :=
      real_inner_le_norm _ _
    have hgnorm : ‖gradient schechterCounterexampleEnergy w‖ = ‖schechterCounterexampleOp w‖ := by
      rw [gradient_schechterCounterexampleEnergy, norm_neg]
    rw [hgnorm]
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · rw [← hw0]
      positivity
    · have h3 : 3 * ‖w‖ ≤ ‖schechterCounterexampleOp w‖ :=
        le_of_mul_le_mul_right (by nlinarith) hw_pos
      linarith
  have hnorm_zero : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hcoercive (u n)) ?_
    simpa using hgrad_lim.norm.const_mul (1 / 3 : ℝ)
  have hu_zero : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  have hE0 : schechterCounterexampleEnergy 0 = 0 := by simp
  have hE_zero : Tendsto (schechterCounterexampleEnergy ∘ u) atTop (𝓝 0) :=
    hE0 ▸ (contDiff_schechterCounterexampleEnergy.continuous.tendsto 0).comp hu_zero
  have hinf_eq_zero : sInf (schechterCounterexampleEnergy '' Metric.closedBall 0 1) = 0 :=
    tendsto_nhds_unique hE_lim hE_zero
  exact sInf_schechterCounterexampleEnergy_lt_zero.ne hinf_eq_zero

/-- Refutation of the unconditional infinite-dimensional ball localization statement when
compactness hypotheses are omitted: there exists a real Hilbert space, a $C^1$ energy functional
bounded from below on $B_R$ ($R > 0$), and satisfying the pointwise Leray--Schauder boundary
condition on $\partial B_R$, that admits no minimizing sequence in $B_R$ with
$\nabla E(u_n) \to 0$. -/
theorem not_schechter_ball_unconditional :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (E : H → ℝ) (R : ℝ),
      0 < R → ContDiff ℝ 1 E → BddBelow (E '' Metric.closedBall 0 R) →
      (∀ u ∈ Metric.sphere (0 : H) R, ∀ μ > (0 : ℝ), gradient E u + μ • u ≠ 0) →
      ∃ u : ℕ → H, (∀ n, u n ∈ Metric.closedBall 0 R) ∧
        Tendsto (E ∘ u) atTop (𝓝 (sInf (E '' Metric.closedBall 0 R))) ∧
        Tendsto (fun n ↦ gradient E (u n)) atTop (𝓝 0) := by
  intro hall
  exact not_exists_palaisSmale_schechterCounterexampleEnergy <|
    hall SchechterCounterexampleSpace schechterCounterexampleEnergy 1 zero_lt_one
      (contDiff_schechterCounterexampleEnergy.of_le (by simp))
      bddBelow_schechterCounterexampleEnergy leraySchauder_schechterCounterexampleEnergy

end SchechterCounterexample

section SchechterRepaired

section GeneralHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma neg_inner_gradient_le_of_eventually_mem {E : H → ℝ} {B : Set H} {v w : H} {ε : ℝ}
    (hd : DifferentiableAt ℝ E v) (hmin : ∀ z ∈ B, E v ≤ E z + ε * dist z v)
    (hray : ∀ᶠ t : ℝ in 𝓝[>] 0, v + t • w ∈ B) :
    -⟪gradient E v, w⟫_ℝ ≤ ε * ‖w‖ := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ E (v + t • w)) ⟪gradient E v, w⟫_ℝ 0 := by
    have hstep : HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • w) ((1 : ℝ) • w) 0 :=
        (hasDerivAt_id' (0 : ℝ)).smul_const w
      rw [one_smul] at h1
      exact h1.const_add v
    have hd0 : HasFDerivAt E (fderiv ℝ E v) (v + (0 : ℝ) • w) := by
      simpa using hd.hasFDerivAt
    rw [inner_gradient_left]
    exact hd0.comp_hasDerivAt 0 hstep
  have hslope_lim : Tendsto (slope (fun t : ℝ ↦ E (v + t • w)) 0) (𝓝[>] 0)
      (𝓝 ⟪gradient E v, w⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun t (ht : (0 : ℝ) < t) ↦ ht.ne')
  have hslope_ge : ∀ᶠ t : ℝ in 𝓝[>] 0, -(ε * ‖w‖) ≤ slope (fun s : ℝ ↦ E (v + s • w)) 0 t := by
    filter_upwards [hray, self_mem_nhdsWithin] with t htB (ht_pos : 0 < t)
    have hE := hmin (v + t • w) htB
    have hdist : dist (v + t • w) v = t * ‖w‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    rw [hdist] at hE
    rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff₀ ht_pos]
    linarith
  have hlim_le : -(ε * ‖w‖) ≤ ⟪gradient E v, w⟫_ℝ := ge_of_tendsto hslope_lim hslope_ge
  linarith

/-- **Asymptotic Ekeland dichotomy on a Hilbert-space ball.** Let `E : H → ℝ` be $C^1$ and bounded
from below on the closed ball `Metric.closedBall (0 : H) R` (`R > 0`). For every `n : ℕ`, there
exist `u ∈ Metric.closedBall (0 : H) R` and `μ > 0` such that
`E u ≤ sInf (E '' Metric.closedBall 0 R) + 1 / (n + 1)` and either
`‖gradient E u‖ ≤ 3 / (n + 1)` or `‖u‖ = R` with `‖gradient E u + μ • u‖ ≤ 1 / (n + 1)`. -/
theorem schechter_ball_asymptotic_dichotomy {E : H → ℝ} {R : ℝ} (hR : 0 < R)
    (hE : ContDiff ℝ 1 E) (hbdd : BddBelow (E '' Metric.closedBall 0 R)) (n : ℕ) :
    ∃ u ∈ Metric.closedBall (0 : H) R, ∃ μ > (0 : ℝ),
      E u ≤ sInf (E '' Metric.closedBall 0 R) + 1 / (n + 1 : ℝ) ∧
      (‖gradient E u‖ ≤ 3 / (n + 1 : ℝ) ∨
        (‖u‖ = R ∧ ‖gradient E u + μ • u‖ ≤ 1 / (n + 1 : ℝ))) := by
  let B : Set H := Metric.closedBall (0 : H) R
  let ε : ℝ := 1 / (n + 1 : ℝ)
  have hε : 0 < ε := by positivity
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨x₀, hx₀_approx, -⟩ := TauCeti.exists_isApproxMinOn hB_ne hbdd hε
  obtain ⟨v, hvB, hv_le, -, hv_strict⟩ :=
    TauCeti.ekeland_on_isClosed Metric.isClosed_closedBall
      hE.continuous.continuousOn.lowerSemicontinuousOn hbdd hε zero_lt_one hx₀_approx.1 hx₀_approx.2
  rw [div_one] at hv_le hv_strict
  have hv_val : E v ≤ sInf (E '' B) + ε := by
    linarith [hx₀_approx.2, mul_nonneg hε.le (dist_nonneg (x := v) (y := x₀))]
  have hv_min : ∀ z ∈ B, E v ≤ E z + ε * dist z v := fun z hz ↦ by
    rcases eq_or_ne z v with rfl | hzv
    · simp
    · exact (hv_strict z hz hzv).le
  have hdv : DifferentiableAt ℝ E v := (hE.differentiable one_ne_zero) v
  have hv_norm_le : ‖v‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hvB
  rcases lt_or_eq_of_le hv_norm_le with hv_lt | hv_eq
  · -- Interior point `‖v‖ < R`: unconstrained directional derivatives bound `‖gradient E v‖ ≤ ε`.
    have hv_open : v ∈ Metric.ball (0 : H) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hv_lt
    let w : H := -gradient E v
    have hcont_ray : ContinuousAt (fun t : ℝ ↦ v + t • w) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hball_nhds : ∀ᶠ t : ℝ in 𝓝 0, v + t • w ∈ Metric.ball (0 : H) R :=
      hcont_ray.preimage_mem_nhds <| Metric.isOpen_ball.mem_nhds (by simpa using hv_open)
    have hray : ∀ᶠ t : ℝ in 𝓝[>] 0, v + t • w ∈ B :=
      (hball_nhds.filter_mono nhdsWithin_le_nhds).mono fun _ ht ↦ Metric.ball_subset_closedBall ht
    have hdir := neg_inner_gradient_le_of_eventually_mem hdv hv_min hray
    simp only [w, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, norm_neg] at hdir
    have hgrad_le_eps : ‖gradient E v‖ ≤ ε := by
      rcases eq_or_lt_of_le (norm_nonneg (gradient E v)) with hg0 | hg_pos
      · rw [← hg0]
        exact hε.le
      · exact le_of_mul_le_mul_right (by nlinarith) hg_pos
    refine ⟨v, hvB, 1, zero_lt_one, hv_val, Or.inl ?_⟩
    have h3 : ε ≤ 3 / (n + 1 : ℝ) := by
      change 1 / (n + 1 : ℝ) ≤ 3 / (n + 1 : ℝ)
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact hgrad_le_eps.trans h3
  · -- Boundary point `‖v‖ = R`: inward half-space analysis.
    have hinward_strict : ∀ w : H, ⟪v, w⟫_ℝ < 0 → -⟪gradient E v, w⟫_ℝ ≤ ε * ‖w‖ := by
      intro w hvw
      have hneg_at_zero : 2 * ⟪v, w⟫_ℝ + (0 : ℝ) * ‖w‖ ^ 2 < 0 := by linarith
      have hcont_q : ContinuousAt (fun t : ℝ ↦ 2 * ⟪v, w⟫_ℝ + t * ‖w‖ ^ 2) 0 :=
        continuousAt_const.add (continuousAt_id.mul continuousAt_const)
      have hq_neg : ∀ᶠ t : ℝ in 𝓝 0, 2 * ⟪v, w⟫_ℝ + t * ‖w‖ ^ 2 < 0 :=
        hcont_q.eventually (gt_mem_nhds hneg_at_zero)
      have hray : ∀ᶠ t : ℝ in 𝓝[>] 0, v + t • w ∈ B := by
        filter_upwards [hq_neg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with t hqt (ht_pos : 0 < t)
        rw [show B = Metric.closedBall 0 R from rfl, Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖v + t • w‖ ^ 2 ≤ R ^ 2 := by
          rw [norm_add_sq_real, hv_eq, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht_pos]
          have hprod : t * (2 * ⟪v, w⟫_ℝ + t * ‖w‖ ^ 2) < 0 := mul_neg_of_pos_of_neg ht_pos hqt
          nlinarith
        nlinarith [norm_nonneg (v + t • w)]
      exact neg_inner_gradient_le_of_eventually_mem hdv hv_min hray
    have hinward_le : ∀ w : H, ⟪v, w⟫_ℝ ≤ 0 → -⟪gradient E v, w⟫_ℝ ≤ ε * ‖w‖ := by
      intro w hvw
      let wk : ℕ → H := fun k ↦ w - (1 / (k + 1 : ℝ)) • v
      have hwk_strict (k : ℕ) : -⟪gradient E v, wk k⟫_ℝ ≤ ε * ‖wk k‖ := by
        refine hinward_strict (wk k) ?_
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_eq]
        have hk_pos : 0 < (1 / (k + 1 : ℝ)) * R ^ 2 := by positivity
        linarith
      have hwk_lim : Tendsto wk atTop (𝓝 w) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hsub := (tendsto_const_nhds (x := w)).sub (hinv.smul_const v)
        rwa [zero_smul, sub_zero] at hsub
      have hlhs : Tendsto (fun k ↦ -⟪gradient E v, wk k⟫_ℝ) atTop (𝓝 (-⟪gradient E v, w⟫_ℝ)) :=
        (((innerSL ℝ (gradient E v)).continuous.tendsto w).comp hwk_lim).neg
      have hrhs : Tendsto (fun k ↦ ε * ‖wk k‖) atTop (𝓝 (ε * ‖w‖)) :=
        hwk_lim.norm.const_mul ε
      exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hwk_strict)
    have hgv_le : ⟪gradient E v, v⟫_ℝ ≤ ε * R := by
      have hmv : ⟪v, -v⟫_ℝ ≤ 0 := by
        rw [inner_neg_right, real_inner_self_eq_norm_sq, hv_eq]
        nlinarith
      have h := hinward_le (-v) hmv
      simpa [hv_eq] using h
    have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
    let α : ℝ := -⟪gradient E v, v⟫_ℝ / R ^ 2
    let p : H := gradient E v + α • v
    have hvp_orth : ⟪v, p⟫_ℝ = 0 := by
      simp only [p, α, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_eq,
        real_inner_comm v (gradient E v)]
      field_simp [hR2_pos.ne']
      ring
    have hp_le : ‖p‖ ≤ ε := by
      have hmp := hinward_le (-p) (by simp [hvp_orth])
      simp only [inner_neg_right, neg_neg, norm_neg] at hmp
      have hp_sq : ‖p‖ ^ 2 = ⟪gradient E v, p⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        nth_rw 1 [show p = gradient E v + α • v from rfl]
        rw [inner_add_left, real_inner_smul_left, hvp_orth, mul_zero, add_zero]
      rcases eq_or_lt_of_le (norm_nonneg p) with hp0 | hp_pos
      · rw [← hp0]
        exact hε.le
      · exact le_of_mul_le_mul_right (by linarith [hp_sq]) hp_pos
    rcases lt_or_ge 0 α with hα_pos | hα_nonpos
    · exact ⟨v, hvB, α, hα_pos, hv_val, Or.inr ⟨hv_eq, hp_le⟩⟩
    · have hαR_le : ‖α • v‖ ≤ ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hα_nonpos, hv_eq]
        have hneg_α : -α * R = ⟪gradient E v, v⟫_ℝ / R := by
          dsimp only [α]
          field_simp [hR.ne']
        rw [hneg_α, div_le_iff₀ hR]
        exact hgv_le
      have hgrad_le : ‖gradient E v‖ ≤ 3 / (n + 1 : ℝ) := by
        have htri : ‖gradient E v‖ ≤ ‖p‖ + ‖α • v‖ := by
          simpa [p] using norm_sub_le p (α • v)
        have h23 : 2 * ε ≤ 3 / (n + 1 : ℝ) := by
          dsimp only [ε]
          rw [show (2 : ℝ) * (1 / (n + 1 : ℝ)) = 2 / (n + 1 : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      exact ⟨v, hvB, 1, zero_lt_one, hv_val, Or.inl hgrad_le⟩

/-- **Ball localization theorem under complete continuity of $I - \nabla E$.** Let `E : H → ℝ` be
$C^1$ and bounded from below on `Metric.closedBall (0 : H) R` (`R > 0`), satisfying the
Leray--Schauder boundary condition `gradient E u + μ • u ≠ 0` for all `u ∈ Metric.sphere 0 R` and
`μ > 0`. If `u ↦ u - gradient E u` sends bounded subsets of `H` to relatively compact sets, then
there exists a sequence in `Metric.closedBall 0 R` along which
`E (u n) → sInf (E '' closedBall 0 R)` and `gradient E (u n) → 0`. -/
theorem schechter_ball_localization_of_compact_perturbation {E : H → ℝ} {R : ℝ} (hR : 0 < R)
    (hE : ContDiff ℝ 1 E) (hbdd : BddBelow (E '' Metric.closedBall 0 R))
    (hls : ∀ u ∈ Metric.sphere (0 : H) R, ∀ μ > (0 : ℝ), gradient E u + μ • u ≠ 0)
    (hcomp : ∀ S : Set H, Bornology.IsBounded S →
      IsCompact (closure ((fun u ↦ u - gradient E u) '' S))) :
    ∃ u : ℕ → H, (∀ n, u n ∈ Metric.closedBall 0 R) ∧
      Tendsto (E ∘ u) atTop (𝓝 (sInf (E '' Metric.closedBall 0 R))) ∧
      Tendsto (fun n ↦ gradient E (u n)) atTop (𝓝 0) := by
  let B : Set H := Metric.closedBall (0 : H) R
  choose u huB μ hμ_pos hu_val hu_dich using
    fun n : ℕ ↦ schechter_ball_asymptotic_dichotomy hR hE hbdd n
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hE_lim : Tendsto (E ∘ u) atTop (𝓝 (sInf (E '' B))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := sInf (E '' B))).add hinv)
      (fun n ↦ csInf_le hbdd (mem_image_of_mem E (huB n))) hu_val
  by_cases hev : ∀ᶠ n : ℕ in atTop, ‖gradient E (u n)‖ ≤ 3 / (n + 1 : ℝ)
  · refine ⟨u, huB, hE_lim, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    have h3 : Tendsto (fun n : ℕ ↦ 3 / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul 3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hev
  · obtain ⟨φ, hφ_mono, hφ_bad⟩ :=
      extraction_of_frequently_atTop (Filter.not_eventually.mp hev)
    let v : ℕ → H := u ∘ φ
    let ν : ℕ → ℝ := μ ∘ φ
    have hv_branch (k : ℕ) : ‖v k‖ = R ∧ ‖gradient E (v k) + ν k • v k‖ ≤ 1 / (φ k + 1 : ℝ) :=
      (hu_dich (φ k)).resolve_left (hφ_bad k)
    let r : ℕ → H := fun k ↦ gradient E (v k) + ν k • v k
    have hr_norm_lim : Tendsto (fun k ↦ ‖r k‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hv_branch k).2.trans ?_) hinv
      have hk_le : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1
      exact one_div_le_one_div_of_le (by positivity) hk_le
    have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hr_norm_lim
    let T : H → H := fun w ↦ w - gradient E w
    have hK_compact : IsCompact (closure (T '' B)) := hcomp B Metric.isBounded_closedBall
    obtain ⟨y, -, ψ, hψ_mono, hT_lim⟩ := hK_compact.tendsto_subseq fun k ↦
      subset_closure (mem_image_of_mem T (huB (φ k)))
    let w : ℕ → H := fun m ↦ (1 + ν (ψ m)) • v (ψ m)
    have hw_eq (m : ℕ) : w m = T (v (ψ m)) + r (ψ m) := by
      dsimp only [w, T, r]
      rw [add_smul, one_smul]
      abel
    have hw_lim : Tendsto w atTop (𝓝 y) := by
      have hsum : Tendsto (fun m ↦ T (v (ψ m)) + r (ψ m)) atTop (𝓝 (y + 0)) :=
        hT_lim.add (hr_lim.comp hψ_mono.tendsto_atTop)
      rw [add_zero] at hsum
      exact hsum.congr fun m ↦ (hw_eq m).symm
    have hw_norm (m : ℕ) : ‖w m‖ = (1 + ν (ψ m)) * R := by
      have hpos : 0 < 1 + ν (ψ m) := by
        dsimp only [ν, Function.comp_apply]
        linarith [hμ_pos (φ (ψ m))]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, (hv_branch (ψ m)).1]
    have h1ν_lim : Tendsto (fun m ↦ 1 + ν (ψ m)) atTop (𝓝 (‖y‖ / R)) := by
      have hdiv : Tendsto (fun m ↦ ‖w m‖ / R) atTop (𝓝 (‖y‖ / R)) := hw_lim.norm.div_const R
      exact hdiv.congr fun m ↦ by rw [hw_norm m, mul_div_cancel_right₀ _ hR.ne']
    have h1_le : 1 ≤ ‖y‖ / R :=
      ge_of_tendsto' h1ν_lim fun m ↦ by
        dsimp only [ν, Function.comp_apply]
        linarith [hμ_pos (φ (ψ m))]
    let μ₀ : ℝ := ‖y‖ / R - 1
    have hμ₀_nonneg : 0 ≤ μ₀ := sub_nonneg.mpr h1_le
    have h1μ₀_pos : 0 < 1 + μ₀ := by linarith
    have h1ν_lim' : Tendsto (fun m ↦ 1 + ν (ψ m)) atTop (𝓝 (1 + μ₀)) := by
      simpa [μ₀] using h1ν_lim
    have hν_lim : Tendsto (fun m ↦ ν (ψ m)) atTop (𝓝 μ₀) := by
      simpa using h1ν_lim'.sub_const 1
    let u_star : H := (1 + μ₀)⁻¹ • y
    have hv_sub_lim : Tendsto (fun m ↦ v (ψ m)) atTop (𝓝 u_star) := by
      have hinv_lim : Tendsto (fun m ↦ (1 + ν (ψ m))⁻¹) atTop (𝓝 (1 + μ₀)⁻¹) :=
        h1ν_lim'.inv₀ h1μ₀_pos.ne'
      refine (hinv_lim.smul hw_lim).congr fun m ↦ ?_
      have hpos : 1 + ν (ψ m) ≠ 0 := by
        dsimp only [ν, Function.comp_apply]
        linarith [hμ_pos (φ (ψ m))]
      dsimp only [w]
      rw [inv_smul_smul₀ hpos]
    have hu_star_norm : ‖u_star‖ = R :=
      tendsto_nhds_unique hv_sub_lim.norm
        (tendsto_const_nhds.congr fun m ↦ ((hv_branch (ψ m)).1).symm)
    have hgrad_cont : Continuous (gradient E) := hE.continuous_gradient one_ne_zero
    have hr_sub_lim : Tendsto (fun m ↦ r (ψ m)) atTop (𝓝 (gradient E u_star + μ₀ • u_star)) :=
      ((hgrad_cont.tendsto u_star).comp hv_sub_lim).add (hν_lim.smul hv_sub_lim)
    have hls_eq : gradient E u_star + μ₀ • u_star = 0 :=
      tendsto_nhds_unique hr_sub_lim (hr_lim.comp hψ_mono.tendsto_atTop)
    rcases eq_or_lt_of_le hμ₀_nonneg with hμ₀_zero | hμ₀_pos
    · -- `μ₀ = 0`: `u_star` is an exact critical point on the sphere attaining `sInf (E '' B)`.
      rw [← hμ₀_zero, zero_smul, add_zero] at hls_eq
      have hu_star_mem : u_star ∈ Metric.closedBall (0 : H) R := by
        rw [Metric.mem_closedBall, dist_zero_right, hu_star_norm]
      have hE_sub : Tendsto (fun m ↦ E (v (ψ m))) atTop (𝓝 (sInf (E '' B))) :=
        hE_lim.comp (hφ_mono.comp hψ_mono).tendsto_atTop
      have hE_star : E u_star = sInf (E '' Metric.closedBall 0 R) :=
        tendsto_nhds_unique ((hE.continuous.tendsto u_star).comp hv_sub_lim) hE_sub
      exact ⟨fun _ ↦ u_star, fun _ ↦ hu_star_mem,
        by simp [Function.comp_def, hE_star], by simp [hls_eq]⟩
    · -- `0 < μ₀`: contradicts the Leray--Schauder boundary condition on `sphere 0 R`.
      have hu_star_sphere : u_star ∈ Metric.sphere (0 : H) R := by
        rw [Metric.mem_sphere, dist_zero_right]
        exact hu_star_norm
      exact (hls u_star hu_star_sphere μ₀ hμ₀_pos hls_eq).elim

end GeneralHilbert

section ProperHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- **Proper / finite-dimensional Hilbert-space ball localization theorem.** On a proper real
Hilbert space `H` (in particular, any finite-dimensional real Hilbert space), if `E : H → ℝ` is
$C^1$, bounded from below on `Metric.closedBall (0 : H) R` (`R > 0`), and satisfies
`gradient E u + μ • u ≠ 0` for all `u ∈ Metric.sphere 0 R` and `μ > 0`, then there exists a
sequence in `Metric.closedBall 0 R` with `E (u n) → sInf (E '' closedBall 0 R)` and
`gradient E (u n) → 0`. -/
theorem schechter_ball_localization_of_properSpace {E : H → ℝ} {R : ℝ} (hR : 0 < R)
    (hE : ContDiff ℝ 1 E) (hbdd : BddBelow (E '' Metric.closedBall 0 R))
    (hls : ∀ u ∈ Metric.sphere (0 : H) R, ∀ μ > (0 : ℝ), gradient E u + μ • u ≠ 0) :
    ∃ u : ℕ → H, (∀ n, u n ∈ Metric.closedBall 0 R) ∧
      Tendsto (E ∘ u) atTop (𝓝 (sInf (E '' Metric.closedBall 0 R))) ∧
      Tendsto (fun n ↦ gradient E (u n)) atTop (𝓝 0) := by
  refine schechter_ball_localization_of_compact_perturbation hR hE hbdd hls fun S hS ↦ ?_
  have hS_cpt : IsCompact (closure S) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hS.closure⟩
  have hT_cont : Continuous (fun u : H ↦ u - gradient E u) :=
    continuous_id.sub (hE.continuous_gradient one_ne_zero)
  have himg_cpt : IsCompact ((fun u : H ↦ u - gradient E u) '' closure S) :=
    hS_cpt.image hT_cont
  exact himg_cpt.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) himg_cpt.isClosed)

end ProperHilbert

end SchechterRepaired

/-! ### 1.3 Weak Ekeland variational principle -/

section WeakEkeland

/-- **Weak Ekeland variational principle for extended-real functionals.** Let `X` be a complete
metric space and `Φ : X → EReal` be a proper (`∀ x, Φ x ≠ ⊥` and `∃ x, Φ x < ⊤`), lower
semicontinuous functional bounded below by a real constant. For every `ε > 0`, there exists
`u_ε : X` such that `Φ u_ε ≤ sInf (Set.range Φ) + ε` and
`Φ u_ε ≤ Φ u + ε * dist u u_ε` for all `u : X`. -/
theorem ekeland_weak_ereal {X : Type*} [MetricSpace X] [CompleteSpace X] {Φ : X → EReal}
    (hbot : ∀ x, Φ x ≠ ⊥) (hproper : ∃ x, Φ x < ⊤) (hlsc : LowerSemicontinuous Φ)
    (hbdd : ∃ M : ℝ, ∀ x, (M : EReal) ≤ Φ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ u_ε : X, Φ u_ε ≤ sInf (Set.range Φ) + (ε : EReal) ∧
      ∀ u : X, Φ u_ε ≤ Φ u + ((ε * dist u u_ε : ℝ) : EReal) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨x₁, hx₁⟩ := hproper
  let m : EReal := sInf (range Φ)
  have hm_ge : (M : EReal) ≤ m := le_sInf <| forall_mem_range.mpr hM
  have hm_lt_top : m < ⊤ := (sInf_le (mem_range_self x₁)).trans_lt hx₁
  have hm_bot : m ≠ ⊥ := fun h ↦ EReal.coe_ne_bot M (le_bot_iff.mp (h ▸ hm_ge))
  let c : ℝ := m.toReal
  have hm_eq : m = (c : EReal) := (EReal.coe_toReal hm_lt_top.ne hm_bot).symm
  let C : Set X := {x : X | Φ x ≤ ((c + ε : ℝ) : EReal)}
  have hC_closed : IsClosed C := hlsc.isClosed_preimage ((c + ε : ℝ) : EReal)
  have hC_ne : C.Nonempty := by
    by_contra hemp
    have hall : ∀ x : X, ((c + ε : ℝ) : EReal) ≤ Φ x := fun x ↦
      le_of_lt (not_le.mp fun hle ↦ hemp ⟨x, hle⟩)
    have hle_m : ((c + ε : ℝ) : EReal) ≤ m := le_sInf (forall_mem_range.mpr hall)
    rw [hm_eq, EReal.coe_le_coe_iff] at hle_m
    linarith
  have : CompleteSpace C := hC_closed.isComplete.completeSpace_coe
  have hΦ_coe (x : C) : ((Φ x).toReal : EReal) = Φ x := by
    have hlt : Φ x < ⊤ := x.2.trans_lt (EReal.coe_lt_top _)
    exact EReal.coe_toReal hlt.ne (hbot x)
  let ψ : C → ℝ := fun x ↦ (Φ x).toReal
  have hψ_lsc : LowerSemicontinuous ψ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    have hpre : ψ ⁻¹' Iic r = Subtype.val ⁻¹' (Φ ⁻¹' Iic (r : EReal)) := by
      ext x
      simp only [mem_preimage, mem_Iic, ψ]
      rw [← EReal.coe_le_coe_iff, hΦ_coe x]
    rw [hpre]
    exact (hlsc.isClosed_preimage (r : EReal)).preimage continuous_subtype_val
  have hψ_bdd : BddBelow (range ψ) := by
    refine ⟨M, forall_mem_range.mpr fun x ↦ ?_⟩
    rw [← EReal.coe_le_coe_iff, hΦ_coe x]
    exact hM x
  obtain ⟨x₀, hx₀C⟩ := hC_ne
  obtain ⟨y, -, hstrict⟩ :=
    hψ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hψ_bdd hε ⟨x₀, hx₀C⟩
  refine ⟨y.1, ?_, fun u ↦ ?_⟩
  · rw [show sInf (range Φ) = m from rfl, hm_eq, ← EReal.coe_add]
    exact y.2
  · rcases eq_or_ne u y.1 with rfl | hne
    · simp
    · by_cases huC : u ∈ C
      · have hlt := hstrict ⟨u, huC⟩ (Subtype.coe_ne_coe.mp hne)
        simp only [Subtype.dist_eq] at hlt
        have hle_ereal : (ψ y : EReal) ≤ ((ψ ⟨u, huC⟩ + ε * dist u y.1 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr hlt.le
        rw [EReal.coe_add, hΦ_coe y, hΦ_coe ⟨u, huC⟩] at hle_ereal
        exact hle_ereal
      · have hy_le : Φ y.1 ≤ ((c + ε : ℝ) : EReal) := y.2
        have hu_gt : ((c + ε : ℝ) : EReal) < Φ u := not_le.mp huC
        have hnn : (0 : EReal) ≤ ((ε * dist u y.1 : ℝ) : EReal) :=
          EReal.coe_nonneg.mpr (mul_nonneg hε.le dist_nonneg)
        calc
          Φ y.1 ≤ Φ u := hy_le.trans hu_gt.le
          _ = Φ u + (0 : EReal) := (add_zero _).symm
          _ ≤ Φ u + ((ε * dist u y.1 : ℝ) : EReal) := add_le_add le_rfl hnn

/-- **Weak Ekeland variational principle for real-valued functionals.** On a nonempty complete
metric space `X`, every lower semicontinuous and bounded-below functional `Φ : X → ℝ` admits for
each `ε > 0` a point `u_ε : X` with `Φ u_ε ≤ sInf (Set.range Φ) + ε` and
`Φ u_ε ≤ Φ u + ε * dist u u_ε` for all `u : X`. -/
theorem ekeland_weak_real {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {Φ : X → ℝ}
    (hlsc : LowerSemicontinuous Φ) (hbdd : BddBelow (Set.range Φ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u_ε : X, Φ u_ε ≤ sInf (Set.range Φ) + ε ∧ ∀ u : X, Φ u_ε ≤ Φ u + ε * dist u u_ε := by
  obtain ⟨x₀, hx₀, -⟩ := TauCeti.exists_isApproxMin hbdd hε
  rw [TauCeti.isApproxMin_iff, iInf] at hx₀
  obtain ⟨u_ε, hle, hstrict⟩ := hlsc.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd hε x₀
  refine ⟨u_ε, by nlinarith [hε.le, @dist_nonneg _ _ u_ε x₀], fun u ↦ ?_⟩
  rcases eq_or_ne u u_ε with rfl | hne
  · simp
  · exact (hstrict u hne).le

end WeakEkeland

/-! ### 1.4 Scalar two-variable $C^1$ implicit function theorem -/

section ImplicitFunction

private lemma partial_derivs_of_contDiffAt {F : ℝ × ℝ → ℝ} {y x : ℝ}
    (hcd : ContDiffAt ℝ 1 F (y, x)) :
    HasDerivAt (fun y' ↦ F (y', x)) (fderiv ℝ F (y, x) (1, 0)) y ∧
      HasDerivAt (fun x' ↦ F (y, x')) (fderiv ℝ F (y, x) (0, 1)) x := by
  have hd : DifferentiableAt ℝ F (y, x) := hcd.differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun y' : ℝ ↦ (y', x)) (1, 0) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y x)
  have h2 : HasDerivAt (fun x' : ℝ ↦ (y, x')) (0, 1) x :=
    (hasDerivAt_const x y).prodMk (hasDerivAt_id x)
  exact ⟨hd.hasFDerivAt.comp_hasDerivAt y h1, hd.hasFDerivAt.comp_hasDerivAt x h2⟩

private lemma fderiv_prod_real_apply {F : ℝ × ℝ → ℝ} {p h : ℝ × ℝ} :
    fderiv ℝ F p h = h.1 * fderiv ℝ F p (1, 0) + h.2 * fderiv ℝ F p (0, 1) := by
  have hdecomp : h = h.1 • ((1 : ℝ), (0 : ℝ)) + h.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma hasDerivAt_implicit_of_lipschitz {F : ℝ × ℝ → ℝ} {ξ : ℝ → ℝ} {U₀ : Set ℝ}
    (hU₀ : IsOpen U₀) (hξ_zero : ∀ x ∈ U₀, F (ξ x, x) = 0) {L : ℝ} (hL : 0 ≤ L)
    (hξ_lip : ∀ x₁ ∈ U₀, ∀ x₂ ∈ U₀, |ξ x₂ - ξ x₁| ≤ L * |x₂ - x₁|) {x : ℝ} (hx : x ∈ U₀)
    (hdF : DifferentiableAt ℝ F (ξ x, x)) (hFy_pos : 0 < fderiv ℝ F (ξ x, x) (1, 0)) :
    HasDerivAt ξ (-fderiv ℝ F (ξ x, x) (0, 1) / fderiv ℝ F (ξ x, x) (1, 0)) x := by
  let Fy : ℝ := fderiv ℝ F (ξ x, x) (1, 0)
  let Fx : ℝ := fderiv ℝ F (ξ x, x) (0, 1)
  have ho := hasFDerivAt_iff_isLittleO_nhds_zero.mp hdF.hasFDerivAt
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hε_pos : 0 < c * Fy / (L + 1) := div_pos (mul_pos hc hFy_pos) (by linarith)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp (Asymptotics.isLittleO_iff.mp ho hε_pos)
  have hU₀_nhds : ∀ᶠ t : ℝ in 𝓝 0, x + t ∈ U₀ :=
    (continuousAt_const.add continuousAt_id).preimage_mem_nhds (hU₀.mem_nhds (by simpa using hx))
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, (L + 1) * ‖t‖ < δ₁ :=
    (continuousAt_const.mul continuous_norm.continuousAt).eventually
      (gt_mem_nhds (by simpa using hδ₁_pos))
  filter_upwards [hU₀_nhds, hsmall] with t hxt ht_small
  let Δy : ℝ := ξ (x + t) - ξ x
  have hΔy_le : ‖Δy‖ ≤ L * ‖t‖ := by
    simpa [Δy, Real.norm_eq_abs] using hξ_lip x hx (x + t) hxt
  have hpair_norm : ‖(Δy, t)‖ ≤ (L + 1) * ‖t‖ := by
    simp only [Prod.norm_def, max_le_iff]
    exact ⟨by nlinarith [norm_nonneg t], by nlinarith [norm_nonneg t]⟩
  have hpair_ball : (Δy, t) ∈ Metric.ball (0 : ℝ × ℝ) δ₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hpair_norm.trans_lt ht_small
  have hrem : ‖F ((ξ x, x) + (Δy, t)) - F (ξ x, x) - fderiv ℝ F (ξ x, x) (Δy, t)‖ ≤
      (c * Fy / (L + 1)) * ‖(Δy, t)‖ := hδ₁_ball hpair_ball
  have hF_eval : F ((ξ x, x) + (Δy, t)) - F (ξ x, x) - fderiv ℝ F (ξ x, x) (Δy, t) =
      -(Δy * Fy + t * Fx) := by
    have hy_add : ξ x + Δy = ξ (x + t) := add_sub_cancel (ξ x) (ξ (x + t))
    change F (ξ x + Δy, x + t) - F (ξ x, x) - fderiv ℝ F (ξ x, x) (Δy, t) = _
    rw [hy_add, hξ_zero (x + t) hxt, hξ_zero x hx, fderiv_prod_real_apply]
    dsimp only [Fy, Fx]
    ring
  rw [hF_eval, norm_neg] at hrem
  have hFy_ne : Fy ≠ 0 := hFy_pos.ne'
  have hquot : ξ (x + t) - ξ x - t • (-Fx / Fy) = (Δy * Fy + t * Fx) / Fy := by
    dsimp only [Δy]
    rw [smul_eq_mul, eq_div_iff hFy_ne, sub_mul, mul_assoc, div_mul_cancel₀ _ hFy_ne]
    ring
  rw [hquot, norm_div, Real.norm_of_nonneg hFy_pos.le, div_le_iff₀ hFy_pos]
  calc
    ‖Δy * Fy + t * Fx‖ ≤ (c * Fy / (L + 1)) * ‖(Δy, t)‖ := hrem
    _ ≤ (c * Fy / (L + 1)) * ((L + 1) * ‖t‖) := mul_le_mul_of_nonneg_left hpair_norm hε_pos.le
    _ = c * ‖t‖ * Fy := by
      have hL1 : L + 1 ≠ 0 := by linarith
      rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hL1]
      ring

private lemma implicit_function_scalar_c1_of_pos {A B : Set ℝ} (hA : IsOpen A) (hB : IsOpen B)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ interior A) (hy₀ : y₀ ∈ interior B) {F : ℝ × ℝ → ℝ}
    (h0 : F (y₀, x₀) = 0) (hC1 : ∃ W ∈ 𝓝 (y₀, x₀), ContDiffOn ℝ 1 F W)
    (hfy_pos : 0 < deriv (fun y ↦ F (y, x₀)) y₀) :
    ∃ U₀ V₀ : Set ℝ, IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ A ∧ IsOpen V₀ ∧ y₀ ∈ V₀ ∧ V₀ ⊆ B ∧
      ∃ ξ : ℝ → ℝ, MapsTo ξ U₀ V₀ ∧ ξ x₀ = y₀ ∧ (∀ x ∈ U₀, F (ξ x, x) = 0) ∧
        (∀ η : ℝ → ℝ, MapsTo η U₀ V₀ → (∀ x ∈ U₀, F (η x, x) = 0) → EqOn η ξ U₀) ∧
        ContDiffOn ℝ 1 ξ U₀ ∧
        (∀ x ∈ U₀, deriv (fun y ↦ F (y, x)) (ξ x) ≠ 0) ∧
        (∀ x ∈ U₀,
          deriv ξ x = -deriv (fun x' ↦ F (ξ x, x')) x / deriv (fun y ↦ F (y, x)) (ξ x)) := by
  have hx₀A : x₀ ∈ A := by rwa [hA.interior_eq] at hx₀
  have hy₀B : y₀ ∈ B := by rwa [hB.interior_eq] at hy₀
  obtain ⟨W, hW_nhds, hW_cd⟩ := hC1
  obtain ⟨Ω₁, hΩ₁W, hΩ₁_open, hp₀Ω₁⟩ := mem_nhds_iff.mp hW_nhds
  let Ω : Set (ℝ × ℝ) := Ω₁ ∩ (B ×ˢ A)
  have hΩ_open : IsOpen Ω := hΩ₁_open.inter (hB.prod hA)
  have hp₀Ω : (y₀, x₀) ∈ Ω := ⟨hp₀Ω₁, hy₀B, hx₀A⟩
  have hcd_Ω : ContDiffOn ℝ 1 F Ω := hW_cd.mono (inter_subset_left.trans hΩ₁W)
  let Fy : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (1, 0)
  let Fx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ F p (0, 1)
  have hfd_cont : ContinuousOn (fderiv ℝ F) Ω := hcd_Ω.continuousOn_fderiv_of_isOpen hΩ_open le_rfl
  have hFy_cont : ContinuousOn Fy Ω :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn hfd_cont
  have hFx_cont : ContinuousOn Fx Ω :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn hfd_cont
  have hp₀_cd : ContDiffAt ℝ 1 F (y₀, x₀) := hcd_Ω.contDiffAt (hΩ_open.mem_nhds hp₀Ω)
  have hFy₀_eq : Fy (y₀, x₀) = deriv (fun y ↦ F (y, x₀)) y₀ :=
    (partial_derivs_of_contDiffAt hp₀_cd).1.deriv.symm
  have hFy₀_pos : 0 < Fy (y₀, x₀) := hFy₀_eq.symm ▸ hfy_pos
  let m : ℝ := Fy (y₀, x₀) / 2
  have hm_pos : 0 < m := half_pos hFy₀_pos
  have hm_lt : m < Fy (y₀, x₀) := half_lt_self hFy₀_pos
  have hFy_gt_nhds : {p : ℝ × ℝ | m < Fy p} ∈ 𝓝 (y₀, x₀) :=
    (hFy_cont.continuousAt (hΩ_open.mem_nhds hp₀Ω)).preimage_mem_nhds
      (isOpen_lt continuous_const continuous_id |>.mem_nhds hm_lt)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (hΩ_open.mem_nhds hp₀Ω) hFy_gt_nhds)
  let K : Set (ℝ × ℝ) := Icc (y₀ - r₂) (y₀ + r₂) ×ˢ Icc (x₀ - r₂) (x₀ + r₂)
  have hK_sub_ball : K ⊆ Metric.closedBall (y₀, x₀) r₂ := by
    rintro ⟨y, x⟩ ⟨hy, hx⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq,
      abs_le, abs_le]
    exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hK_sub : K ⊆ Ω ∩ {p : ℝ × ℝ | m < Fy p} := hK_sub_ball.trans hr₂_sub
  have hK_cd (y x : ℝ) (hy : y ∈ Icc (y₀ - r₂) (y₀ + r₂)) (hx : x ∈ Icc (x₀ - r₂) (x₀ + r₂)) :
      ContDiffAt ℝ 1 F (y, x) :=
    hcd_Ω.contDiffAt (hΩ_open.mem_nhds (hK_sub ⟨hy, hx⟩).1)
  have hFy_ge (y x : ℝ) (hy : y ∈ Icc (y₀ - r₂) (y₀ + r₂)) (hx : x ∈ Icc (x₀ - r₂) (x₀ + r₂)) :
      m ≤ Fy (y, x) := (hK_sub ⟨hy, hx⟩).2.le
  have hslice_strictMono (x : ℝ) (hx : x ∈ Icc (x₀ - r₂) (x₀ + r₂)) :
      StrictMonoOn (fun y ↦ F (y, x)) (Icc (y₀ - r₂) (y₀ + r₂)) := by
    have hdiff (y : ℝ) (hy : y ∈ Icc (y₀ - r₂) (y₀ + r₂)) :
        HasDerivAt (fun y' ↦ F (y', x)) (Fy (y, x)) y :=
      (partial_derivs_of_contDiffAt (hK_cd y x hy hx)).1
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y hy ↦ (hdiff y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hdiff y ⟨hy.1.le, hy.2.le⟩).deriv]
    exact hm_pos.trans_le (hFy_ge y x ⟨hy.1.le, hy.2.le⟩ hx)
  have hx₀_Icc : x₀ ∈ Icc (x₀ - r₂) (x₀ + r₂) := ⟨by linarith, by linarith⟩
  have hy₀_Icc : y₀ ∈ Icc (y₀ - r₂) (y₀ + r₂) := ⟨by linarith, by linarith⟩
  have hy_low_Icc : y₀ - r₂ ∈ Icc (y₀ - r₂) (y₀ + r₂) := ⟨le_rfl, by linarith⟩
  have hy_high_Icc : y₀ + r₂ ∈ Icc (y₀ - r₂) (y₀ + r₂) := ⟨by linarith, le_rfl⟩
  have hF_low_x₀ : F (y₀ - r₂, x₀) < 0 :=
    h0 ▸ hslice_strictMono x₀ hx₀_Icc hy_low_Icc hy₀_Icc (by linarith)
  have hF_high_x₀ : 0 < F (y₀ + r₂, x₀) :=
    h0 ▸ hslice_strictMono x₀ hx₀_Icc hy₀_Icc hy_high_Icc (by linarith)
  have hcont_low : ContinuousAt (fun x ↦ F (y₀ - r₂, x)) x₀ :=
    ((hK_cd (y₀ - r₂) x₀ hy_low_Icc hx₀_Icc).continuousAt).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hcont_high : ContinuousAt (fun x ↦ F (y₀ + r₂, x)) x₀ :=
    ((hK_cd (y₀ + r₂) x₀ hy_high_Icc hx₀_Icc).continuousAt).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hsign_nhds : {x : ℝ | F (y₀ - r₂, x) < 0 ∧ 0 < F (y₀ + r₂, x)} ∈ 𝓝 x₀ :=
    (hcont_low.eventually (gt_mem_nhds hF_low_x₀)).and
      (hcont_high.eventually (lt_mem_nhds hF_high_x₀))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hsign_nhds
  let r₁ : ℝ := min (r₂ / 2) δ
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₂_pos) hδ_pos
  have hr₁_le_r₂ : r₁ ≤ r₂ := (min_le_left _ _).trans (by linarith)
  let U₀ : Set ℝ := Ioo (x₀ - r₁) (x₀ + r₁)
  let V₀ : Set ℝ := Ioo (y₀ - r₂) (y₀ + r₂)
  have hU₀_Icc : U₀ ⊆ Icc (x₀ - r₂) (x₀ + r₂) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hV₀_Icc : V₀ ⊆ Icc (y₀ - r₂) (y₀ + r₂) := Ioo_subset_Icc_self
  have hU₀_A : U₀ ⊆ A := fun x hx ↦ (hK_sub (mk_mem_prod hy₀_Icc (hU₀_Icc hx))).1.2.2
  have hV₀_B : V₀ ⊆ B := fun y hy ↦ (hK_sub (mk_mem_prod (hV₀_Icc hy) hx₀_Icc)).1.2.1
  have hexists_root (x : ℝ) (hx : x ∈ U₀) : ∃ y ∈ V₀, F (y, x) = 0 := by
    have hx_ball : x ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hr₁_δ : r₁ ≤ δ := min_le_right _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨hlow, hhigh⟩ := hδ_ball hx_ball
    have hcont_y : ContinuousOn (fun y ↦ F (y, x)) (Icc (y₀ - r₂) (y₀ + r₂)) :=
      fun y hy ↦ ((partial_derivs_of_contDiffAt (hK_cd y x hy (hU₀_Icc hx))).1).continuousAt
        |>.continuousWithinAt
    obtain ⟨y, hy_Icc, hFy0⟩ :=
      intermediate_value_Icc (by linarith : y₀ - r₂ ≤ y₀ + r₂) hcont_y ⟨hlow.le, hhigh.le⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy_Icc.1 fun hEq ↦ ?_, lt_of_le_of_ne hy_Icc.2 fun hEq ↦ ?_⟩, hFy0⟩
    · subst hEq; linarith
    · subst hEq; linarith
  classical
  let ξ : ℝ → ℝ := fun x ↦ if hx : x ∈ U₀ then (hexists_root x hx).choose else y₀
  have hξ_maps : MapsTo ξ U₀ V₀ := fun x hx ↦ by
    simp only [ξ, dite_eq_left hx]
    exact (hexists_root x hx).choose_spec.1
  have hξ_zero (x : ℝ) (hx : x ∈ U₀) : F (ξ x, x) = 0 := by
    simp only [ξ, dite_eq_left hx]
    exact (hexists_root x hx).choose_spec.2
  have hξ_uniq : ∀ η : ℝ → ℝ, MapsTo η U₀ V₀ → (∀ x ∈ U₀, F (η x, x) = 0) → EqOn η ξ U₀ := by
    intro η hη_maps hη_zero x hx
    exact (hslice_strictMono x (hU₀_Icc hx)).injOn (hV₀_Icc (hη_maps hx)) (hV₀_Icc (hξ_maps hx))
      ((hη_zero x hx).trans (hξ_zero x hx).symm)
  have hx₀_U₀ : x₀ ∈ U₀ := ⟨by linarith, by linarith⟩
  have hy₀_V₀ : y₀ ∈ V₀ := ⟨by linarith, by linarith⟩
  have hξ_x₀ : ξ x₀ = y₀ :=
    ((hslice_strictMono x₀ hx₀_Icc).injOn (hV₀_Icc (hξ_maps hx₀_U₀)) (hV₀_Icc hy₀_V₀)
      ((hξ_zero x₀ hx₀_U₀).trans h0.symm))
  -- Lipschitz bound on `ξ` over `U₀` via uniform bounds on `Fx` and `Fy` over `K`.
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM_bound⟩ :=
    hK_cpt.exists_bound_of_continuousOn (hFx_cont.mono fun p hp ↦ (hK_sub hp).1)
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hFx_le (p : ℝ × ℝ) (hp : p ∈ K) : ‖Fx p‖ ≤ M' :=
    (hM_bound p hp).trans (le_max_left M 0)
  have hFy_diff_lower (x y₁ y₂ : ℝ) (hx : x ∈ Icc (x₀ - r₂) (x₀ + r₂))
      (hy₁ : y₁ ∈ Icc (y₀ - r₂) (y₀ + r₂)) (hy₂ : y₂ ∈ Icc (y₀ - r₂) (y₀ + r₂)) :
      m * |y₂ - y₁| ≤ |F (y₂, x) - F (y₁, x)| := by
    let g : ℝ → ℝ := fun y ↦ F (y, x) - m * y
    have hg_mono : MonotoneOn g (Icc (y₀ - r₂) (y₀ + r₂)) := by
      have hg_deriv (y : ℝ) (hy : y ∈ Icc (y₀ - r₂) (y₀ + r₂)) :
          HasDerivAt g (Fy (y, x) - m) y := by
        have hlin : HasDerivAt (fun y' : ℝ ↦ m * y') (m * 1) y :=
          (hasDerivAt_id' y).const_mul m
        rw [mul_one] at hlin
        exact ((partial_derivs_of_contDiffAt (hK_cd y x hy hx)).1).sub hlin
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y hy ↦ (hg_deriv y hy).continuousAt.continuousWithinAt)
        (fun y hy ↦ (hg_deriv y ⟨(interior_subset hy).1, (interior_subset hy).2⟩)
          |>.differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(hg_deriv y ⟨hy.1.le, hy.2.le⟩).deriv]
      linarith [hFy_ge y x ⟨hy.1.le, hy.2.le⟩ hx]
    rcases le_total y₁ y₂ with hle | hle
    · have h := hg_mono hy₁ hy₂ hle
      dsimp only [g] at h
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by nlinarith)]
      linarith
    · have h := hg_mono hy₂ hy₁ hle
      dsimp only [g] at h
      rw [abs_sub_comm, abs_sub_comm (F (y₂, x)), abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg (by nlinarith)]
      linarith
  have hFx_diff_upper (y x₁ x₂ : ℝ) (hy : y ∈ Icc (y₀ - r₂) (y₀ + r₂))
      (hx₁ : x₁ ∈ Icc (x₀ - r₂) (x₀ + r₂)) (hx₂ : x₂ ∈ Icc (x₀ - r₂) (x₀ + r₂)) :
      |F (y, x₂) - F (y, x₁)| ≤ M' * |x₂ - x₁| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (x₀ - r₂) (x₀ + r₂)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ ((partial_derivs_of_contDiffAt (hK_cd y x hy hx)).2).hasDerivWithinAt)
        (fun x hx ↦ hFx_le (y, x) ⟨hy, hx⟩) hx₁ hx₂
  let L : ℝ := M' / m
  have hL_nonneg : 0 ≤ L := div_nonneg hM'_nonneg hm_pos.le
  have hξ_lip (x₁ x₂ : ℝ) (hx₁ : x₁ ∈ U₀) (hx₂ : x₂ ∈ U₀) :
      |ξ x₂ - ξ x₁| ≤ L * |x₂ - x₁| := by
    have hlow := hFy_diff_lower x₂ (ξ x₁) (ξ x₂) (hU₀_Icc hx₂)
      (hV₀_Icc (hξ_maps hx₁)) (hV₀_Icc (hξ_maps hx₂))
    have hhigh := hFx_diff_upper (ξ x₁) x₁ x₂ (hV₀_Icc (hξ_maps hx₁)) (hU₀_Icc hx₁) (hU₀_Icc hx₂)
    have hident : F (ξ x₂, x₂) - F (ξ x₁, x₂) = -(F (ξ x₁, x₂) - F (ξ x₁, x₁)) := by
      rw [hξ_zero x₂ hx₂, hξ_zero x₁ hx₁]
      ring
    rw [hident, abs_neg] at hlow
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    linarith
  have hξ_hasDerivAt (x : ℝ) (hx : x ∈ U₀) :
      HasDerivAt ξ (-Fx (ξ x, x) / Fy (ξ x, x)) x :=
    hasDerivAt_implicit_of_lipschitz isOpen_Ioo hξ_zero hL_nonneg
      (fun x₁ hx₁ x₂ hx₂ ↦ hξ_lip x₁ x₂ hx₁ hx₂) hx
      ((hK_cd (ξ x) x (hV₀_Icc (hξ_maps hx)) (hU₀_Icc hx)).differentiableAt one_ne_zero)
      (hm_pos.trans_le (hFy_ge (ξ x) x (hV₀_Icc (hξ_maps hx)) (hU₀_Icc hx)))
  have hξ_diffOn : DifferentiableOn ℝ ξ U₀ :=
    fun x hx ↦ (hξ_hasDerivAt x hx).differentiableAt.differentiableWithinAt
  have hξ_contOn : ContinuousOn ξ U₀ := hξ_diffOn.continuousOn
  have hξ_deriv_eq (x : ℝ) (hx : x ∈ U₀) :
      deriv ξ x = -deriv (fun x' ↦ F (ξ x, x')) x / deriv (fun y ↦ F (y, x)) (ξ x) := by
    have hp := partial_derivs_of_contDiffAt
      (hK_cd (ξ x) x (hV₀_Icc (hξ_maps hx)) (hU₀_Icc hx))
    rw [(hξ_hasDerivAt x hx).deriv, hp.2.deriv, hp.1.deriv]
  have hFy_ne_zero (x : ℝ) (hx : x ∈ U₀) : deriv (fun y ↦ F (y, x)) (ξ x) ≠ 0 := by
    have hp := partial_derivs_of_contDiffAt
      (hK_cd (ξ x) x (hV₀_Icc (hξ_maps hx)) (hU₀_Icc hx))
    rw [hp.1.deriv]
    exact (hm_pos.trans_le (hFy_ge (ξ x) x (hV₀_Icc (hξ_maps hx)) (hU₀_Icc hx))).ne'
  have hderiv_contOn : ContinuousOn (deriv ξ) U₀ := by
    have hmap_Ω : MapsTo (fun x ↦ (ξ x, x)) U₀ Ω :=
      fun x hx ↦ (hK_sub ⟨hV₀_Icc (hξ_maps hx), hU₀_Icc hx⟩).1
    have hpair_cont : ContinuousOn (fun x ↦ (ξ x, x)) U₀ := hξ_contOn.prodMk continuousOn_id
    have hnum : ContinuousOn (fun x ↦ -Fx (ξ x, x)) U₀ :=
      (hFx_cont.comp hpair_cont hmap_Ω).neg
    have hden : ContinuousOn (fun x ↦ Fy (ξ x, x)) U₀ := hFy_cont.comp hpair_cont hmap_Ω
    have hden_ne : ∀ x ∈ U₀, Fy (ξ x, x) ≠ 0 := fun x hx ↦
      (hm_pos.trans_le (hFy_ge (ξ x) x (hV₀_Icc (hξ_maps hx)) (hU₀_Icc hx))).ne'
    refine (hnum.div hden hden_ne).congr fun x hx ↦ (hξ_hasDerivAt x hx).deriv
  have hξ_c1 : ContDiffOn ℝ 1 ξ U₀ := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hξ_diffOn, by simp, contDiffOn_zero.mpr hderiv_contOn⟩
  exact ⟨U₀, V₀, isOpen_Ioo, hx₀_U₀, hU₀_A, isOpen_Ioo, hy₀_V₀, hV₀_B, ξ, hξ_maps, hξ_x₀, hξ_zero,
    hξ_uniq, hξ_c1, hFy_ne_zero, hξ_deriv_eq⟩

/-- **Scalar two-variable $C^1$ implicit function theorem.** Let `A, B ⊆ ℝ` be open sets with
`x₀ ∈ interior A` and `y₀ ∈ interior B`, and let `F : ℝ × ℝ → ℝ` satisfy `F (y₀, x₀) = 0`, be $C^1$
on a neighborhood of `(y₀, x₀)`, and satisfy `deriv (fun y ↦ F (y, x₀)) y₀ ≠ 0`. Then there exist
open neighborhoods `U₀ ⊆ A` of `x₀` and `V₀ ⊆ B` of `y₀` and a $C^1$ map `ξ : ℝ → ℝ` mapping `U₀`
into `V₀` such that:
1. `ξ x₀ = y₀`, `F (ξ x, x) = 0` for all `x ∈ U₀`, and `ξ` is unique on `U₀` among all maps into
   `V₀` solving `F (η x, x) = 0`;
2. `ξ` is $C^1$ on `U₀`, `deriv (fun y ↦ F (y, x)) (ξ x) ≠ 0` for all `x ∈ U₀`, and
   `deriv ξ x = -deriv (fun x' ↦ F (ξ x, x')) x / deriv (fun y ↦ F (y, x)) (ξ x)` on `U₀`. -/
theorem implicit_function_scalar_c1 {A B : Set ℝ} (hA : IsOpen A) (hB : IsOpen B)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ interior A) (hy₀ : y₀ ∈ interior B) {F : ℝ × ℝ → ℝ}
    (h0 : F (y₀, x₀) = 0) (hC1 : ∃ W ∈ 𝓝 (y₀, x₀), ContDiffOn ℝ 1 F W)
    (hfy : deriv (fun y ↦ F (y, x₀)) y₀ ≠ 0) :
    ∃ U₀ V₀ : Set ℝ, IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ A ∧ IsOpen V₀ ∧ y₀ ∈ V₀ ∧ V₀ ⊆ B ∧
      ∃ ξ : ℝ → ℝ, MapsTo ξ U₀ V₀ ∧ ξ x₀ = y₀ ∧ (∀ x ∈ U₀, F (ξ x, x) = 0) ∧
        (∀ η : ℝ → ℝ, MapsTo η U₀ V₀ → (∀ x ∈ U₀, F (η x, x) = 0) → EqOn η ξ U₀) ∧
        ContDiffOn ℝ 1 ξ U₀ ∧
        (∀ x ∈ U₀, deriv (fun y ↦ F (y, x)) (ξ x) ≠ 0) ∧
        (∀ x ∈ U₀,
          deriv ξ x = -deriv (fun x' ↦ F (ξ x, x')) x / deriv (fun y ↦ F (y, x)) (ξ x)) := by
  rcases lt_or_gt_of_ne hfy with hfy_neg | hfy_pos
  · obtain ⟨W, hW_nhds, hW_cd⟩ := hC1
    have h0' : (-F) (y₀, x₀) = 0 := by simp [h0]
    have hC1' : ∃ W ∈ 𝓝 (y₀, x₀), ContDiffOn ℝ 1 (-F) W := ⟨W, hW_nhds, hW_cd.neg⟩
    have hfy_pos' : 0 < deriv (fun y ↦ (-F) (y, x₀)) y₀ := by
      change 0 < deriv (-(fun y ↦ F (y, x₀))) y₀
      rw [deriv.neg]
      linarith
    obtain ⟨U₀, V₀, hU₀, hx₀U, hUA, hV₀, hy₀V, hVB, ξ, hmaps, hξ0, hzero, huniq, hc1, hne,
        hder⟩ :=
      implicit_function_scalar_c1_of_pos hA hB hx₀ hy₀ h0' hC1' hfy_pos'
    refine ⟨U₀, V₀, hU₀, hx₀U, hUA, hV₀, hy₀V, hVB, ξ, hmaps, hξ0,
      fun x hx ↦ neg_eq_zero.mp (hzero x hx),
      fun η hη hη0 ↦ huniq η hη fun x hx ↦ neg_eq_zero.mpr (hη0 x hx), hc1,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h := hne x hx
      change deriv (-(fun y ↦ F (y, x))) (ξ x) ≠ 0 at h
      rwa [deriv.neg, neg_ne_zero] at h
    · have h := hder x hx
      change deriv ξ x =
        -deriv (-(fun x' ↦ F (ξ x, x'))) x / deriv (-(fun y ↦ F (y, x))) (ξ x) at h
      rw [deriv.neg, deriv.neg, neg_neg, div_neg, ← neg_div] at h
      exact h
  · exact implicit_function_scalar_c1_of_pos hA hB hx₀ hy₀ h0 hC1 hfy_pos

end ImplicitFunction

end Papers.arxiv_2503_12371
