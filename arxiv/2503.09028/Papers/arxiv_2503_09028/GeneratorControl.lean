module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, "Degradation-based Energy
   Management for Microgrids in the Presence of Energy Storage Elements", arXiv:2503.09028 (v1),
   https://arxiv.org/abs/2503.09028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Barbalat
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_09028.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# DC Generator Adaptive Voltage Control and PGM Device-Level Current Control

Formalization of the DC generator adaptive voltage-tracking controller (Chapter 4) and the
shipboard power system (SPS) power generation module (PGM) device-level current-tracking
controller and static battery/load power-flow identities (Chapter 5) from Satish Vedula,
*Degradation-based Energy Management for Microgrids in the Presence of Energy Storage Elements*
(`arXiv:2503.09028v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.09028».dcRegressor`, `Papers.«arxiv-2503.09028».dcTrueParam`,
  `Papers.«arxiv-2503.09028».dcGenLyapunov`: linear parameterization and Lyapunov function for
  the DC generator adaptive controller.
- `Papers.«arxiv-2503.09028».dcGen_closed_loop_filtered_error`,
  `Papers.«arxiv-2503.09028».dcGen_lyapunov_deriv_le`,
  `Papers.«arxiv-2503.09028».dcGen_adaptive_stability`,
  `Papers.«arxiv-2503.09028».dcGen_adaptive_nontrivial_witness`: closed-loop dynamics,
  Lyapunov dissipation, `L∞`/`L²` signal chasing, asymptotic voltage tracking via Barbalat's
  lemma, and a concrete nontrivial trajectory witness.
- `Papers.«arxiv-2503.09028».pgmLyapunov`, `Papers.«arxiv-2503.09028».pgm_closed_loop_ode`,
  `Papers.«arxiv-2503.09028».pgm_closed_loop_explicit_solution`,
  `Papers.«arxiv-2503.09028».pgm_lyapunov_l2_stability`: PGM closed-loop error ODE, exponential
  decay formula, uniform continuity, exact `L²` energy identity, and asymptotic tracking.
- `Papers.«arxiv-2503.09028».pgm_abs_add_lt_sub`,
  `Papers.«arxiv-2503.09028».pgm_div_sub_le_div_abs_add`,
  `Papers.«arxiv-2503.09028».pgm_l2_denom_typo_witness`: denominator comparison and witness
  for the `|r_g + K|` vs `r_g - K` erratum.
- `Papers.«arxiv-2503.09028».battery_static_power_identity`,
  `Papers.«arxiv-2503.09028».load_static_power_identity`: static battery and load power-flow
  algebraic identities.

## Source correspondence

From `chapter4.tex` (`arXiv:2503.09028v1`):
- Lines 22-68 (`\label{dc_gen_dynamics}`, `\label{dc_gen_control_law}`,
  `\label{dec_gen_closed_loop}`): `dcRegressor`, `dcTrueParam`,
  `dcGen_closed_loop_filtered_error`.
- Lines 71-91 (`\label{dc_gen_param_adapt}`): `dcGenLyapunov`, `dcGen_lyapunov_deriv_le`,
  `dcGen_adaptive_stability`, `dcGen_adaptive_nontrivial_witness`.

From `chapter5.tex` (`arXiv:2503.09028v1`):
- Lines 289-315 (`\label{gen_dynamics}`, `\label{control_law}`): `pgmLyapunov`,
  `pgm_closed_loop_ode`, `pgm_closed_loop_explicit_solution`, `pgm_lyapunov_l2_stability`,
  `pgm_abs_add_lt_sub`, `pgm_div_sub_le_div_abs_add`, `pgm_l2_denom_typo_witness`.
- Lines 318-319 and 347-348 (`\label{power_load}`): `battery_static_power_identity`,
  `load_static_power_identity`.
-/

public section

namespace Papers.arxiv_2503_09028

open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! ### Private analytic helpers -/

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (f' t) t)
    (hnonpos : ∀ t ∈ Ici (0 : ℝ), f' t ≤ 0) :
    AntitoneOn f (Ici (0 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hderiv t (interior_subset ht)).deriv]
  exact hnonpos t (interior_subset ht)

private lemma eq_const_on_Ici_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f 0 t) :
    ∀ t ≥ (0 : ℝ), f t = f 0 := by
  have hanti := antitoneOn_Ici_of_hasDerivAt_nonpos hderiv (fun _ _ ↦ le_rfl)
  have hmono : MonotoneOn f (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hderiv t (interior_subset ht)).deriv]
  intro t ht
  exact le_antisymm (hanti self_mem_Ici ht ht) (hmono self_mem_Ici ht ht)

private lemma integrableOn_Ici_sq_of_continuousOn_of_integral_le {f : ℝ → ℝ} {B : ℝ}
    (hcont : ContinuousOn f (Ici (0 : ℝ)))
    (hbound : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, (f t) ^ 2 ≤ B) :
    IntegrableOn (fun t ↦ (f t) ^ 2) (Ici (0 : ℝ)) volume := by
  have hIoi : IntegrableOn (fun t ↦ (f t) ^ 2) (Ioi (0 : ℝ)) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0
      (b := fun T : ℝ ↦ T) (l := atTop) (fun T ↦ ?_) tendsto_id ?_
    · by_cases hT : T ≤ 0
      · rw [Set.Ioc_eq_empty (not_lt.mpr hT)]; exact integrableOn_empty
      · exact ((hcont.mono (fun x (hx : x ∈ Icc 0 T) ↦ hx.1)).pow 2).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hnorm : (fun t ↦ ‖(f t) ^ 2‖) = (fun t ↦ (f t) ^ 2) :=
        funext fun t ↦ Real.norm_of_nonneg (sq_nonneg (f t))
      simpa [hnorm] using hbound T hT
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi

private lemma uniformContinuousOn_Ici_of_hasDerivAt_bounded {f f' : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ici (0 : ℝ), |f' t| ≤ M) :
    UniformContinuousOn f (Ici (0 : ℝ)) := by
  let C : NNReal := ⟨M, hM⟩
  refine (Convex.lipschitzOnWith_of_nnNorm_deriv_le (C := C)
    (fun t ht ↦ (hderiv t ht).differentiableAt) (fun t ht ↦ ?_)
    (convex_Ici 0)).uniformContinuousOn
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv t ht).deriv, Real.norm_eq_abs]
  exact hbound t ht

/-! ### Part 1: DC Generator Adaptive Voltage-Tracking Control -/

/-- Linearly parameterized regressor vector `Y = [-i_g, α (i_g - i_{g,ref})]` for the DC
generator adaptive voltage-tracking controller. -/
def dcRegressor (α i_g_ref i_g : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-i_g, α * (i_g - i_g_ref)]

theorem dcRegressor_def (α i_g_ref i_g : ℝ) :
    dcRegressor α i_g_ref i_g = WithLp.toLp 2 ![-i_g, α * (i_g - i_g_ref)] := by rfl

@[simp]
theorem dcRegressor_apply_zero (α i_g_ref i_g : ℝ) :
    (dcRegressor α i_g_ref i_g).ofLp 0 = -i_g := by simp [dcRegressor_def]

@[simp]
theorem dcRegressor_apply_one (α i_g_ref i_g : ℝ) :
    (dcRegressor α i_g_ref i_g).ofLp 1 = α * (i_g - i_g_ref) := by simp [dcRegressor_def]

/-- Physical parameter vector `θ = [r_g, l_g]ᵀ` of the DC generator. -/
def dcTrueParam (r_g l_g : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r_g, l_g]

theorem dcTrueParam_def (r_g l_g : ℝ) :
    dcTrueParam r_g l_g = WithLp.toLp 2 ![r_g, l_g] := by rfl

@[simp]
theorem dcTrueParam_apply_zero (r_g l_g : ℝ) :
    (dcTrueParam r_g l_g).ofLp 0 = r_g := by simp [dcTrueParam_def]

@[simp]
theorem dcTrueParam_apply_one (r_g l_g : ℝ) :
    (dcTrueParam r_g l_g).ofLp 1 = l_g := by simp [dcTrueParam_def]

/-- Inner product expansion of `dcRegressor` with an arbitrary parameter vector. -/
theorem inner_dcRegressor (α i_g_ref i_g : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ⟪dcRegressor α i_g_ref i_g, θ⟫ =
      -i_g * θ.ofLp 0 + α * (i_g - i_g_ref) * θ.ofLp 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    dcRegressor_apply_zero, dcRegressor_apply_one]
  ring

/-- Inner product of the regressor with the true DC generator parameter vector. -/
@[simp]
theorem inner_dcRegressor_dcTrueParam (α i_g_ref i_g r_g l_g : ℝ) :
    ⟪dcRegressor α i_g_ref i_g, dcTrueParam r_g l_g⟫ =
      -r_g * i_g + α * l_g * (i_g - i_g_ref) := by
  rw [inner_dcRegressor, dcTrueParam_apply_zero, dcTrueParam_apply_one]; ring

/-- Quadratic Lyapunov candidate for the DC generator adaptive voltage-tracking loop:
`V(η, e, θ̃) = (l_g c_g / 2) η² + (1 / 2) e² + (1 / 2) ‖θ̃‖²`. -/
noncomputable def dcGenLyapunov (l_g c_g η e : ℝ) (θ_tilde : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (l_g * c_g / 2) * η ^ 2 + (1 / 2) * e ^ 2 + (1 / 2) * ‖θ_tilde‖ ^ 2

theorem dcGenLyapunov_def (l_g c_g η e : ℝ) (θ_tilde : EuclideanSpace ℝ (Fin 2)) :
    dcGenLyapunov l_g c_g η e θ_tilde =
      (l_g * c_g / 2) * η ^ 2 + (1 / 2) * e ^ 2 + (1 / 2) * ‖θ_tilde‖ ^ 2 := by rfl

/-- Nonnegativity of `dcGenLyapunov` for positive inductance and capacitance. -/
theorem dcGenLyapunov_nonneg {l_g c_g : ℝ} (hl_g : 0 < l_g) (hc_g : 0 < c_g)
    (η e : ℝ) (θ_tilde : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ dcGenLyapunov l_g c_g η e θ_tilde := by
  rw [dcGenLyapunov_def]; positivity

/-- Closed-loop filtered tracking-error dynamics of the DC generator: combining the open-loop
RL-shunt-capacitor ODE with the adaptive control law `v_g = v_c - ⟪Y, θ̂⟫ - k η` yields
`l_g c_g η' = ⟪Y, θ - θ̂⟫ - k η`. -/
theorem dcGen_closed_loop_filtered_error
    {l_g r_g c_g v_g_ref i_g_ref α k : ℝ} (hc_g : 0 < c_g)
    {i_g i_g' v_c v_c' v_g : ℝ → ℝ}
    {θ_hat : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hi_g : HasDerivAt i_g (i_g' t) t)
    (hv_c : HasDerivAt v_c (v_c' t) t)
    (hode_i : l_g * i_g' t = -r_g * i_g t + v_g t - v_c t)
    (hode_v : c_g * v_c' t = i_g t - i_g_ref)
    (hctrl : v_g t = v_c t - ⟪dcRegressor α i_g_ref (i_g t), θ_hat t⟫ -
      k * (v_c' t + α * (v_c t - v_g_ref))) :
    let e : ℝ → ℝ := fun s ↦ v_c s - v_g_ref
    let η : ℝ → ℝ := fun s ↦ (i_g s - i_g_ref) / c_g + α * e s
    let η' : ℝ := i_g' t / c_g + α * v_c' t
    HasDerivAt e (v_c' t) t ∧
      η t = v_c' t + α * e t ∧
      HasDerivAt η η' t ∧
      l_g * c_g * η' =
        ⟪dcRegressor α i_g_ref (i_g t), dcTrueParam r_g l_g - θ_hat t⟫ - k * η t := by
  dsimp only
  have he : HasDerivAt (fun s ↦ v_c s - v_g_ref) (v_c' t) t := hv_c.sub_const v_g_ref
  have hvc'_eq : (i_g t - i_g_ref) / c_g = v_c' t := (div_eq_iff hc_g.ne').mpr (by linarith)
  have hη_eq : (i_g t - i_g_ref) / c_g + α * (v_c t - v_g_ref) =
      v_c' t + α * (v_c t - v_g_ref) := by rw [hvc'_eq]
  have hη := ((hi_g.sub_const i_g_ref).div_const c_g).add (he.const_mul α)
  refine ⟨he, hη_eq, hη, ?_⟩
  rw [inner_sub_right, inner_dcRegressor_dcTrueParam, hη_eq]
  have hmul : l_g * c_g * (i_g' t / c_g + α * v_c' t) =
      l_g * i_g' t + α * l_g * (c_g * v_c' t) := by field_simp [hc_g.ne']
  rw [hmul, hode_i, hode_v, hctrl]; ring

/-- Time derivative and Young's-inequality upper bound for the DC generator adaptive Lyapunov
function under the closed-loop filtered error dynamics and adaptation law `θ̂' = η • Y`. -/
theorem dcGen_lyapunov_deriv_le
    {l_g r_g c_g α k : ℝ} {e e' η η' : ℝ → ℝ}
    {Y θ_hat : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (he : HasDerivAt e (e' t) t) (hη : HasDerivAt η (η' t) t)
    (hθ : HasDerivAt θ_hat (η t • Y t) t)
    (hfilt : η t = e' t + α * e t)
    (hcl : l_g * c_g * η' t = ⟪Y t, dcTrueParam r_g l_g - θ_hat t⟫ - k * η t) :
    HasDerivAt (fun s ↦ dcGenLyapunov l_g c_g (η s) (e s) (dcTrueParam r_g l_g - θ_hat s))
      (-k * (η t) ^ 2 + e t * η t - α * (e t) ^ 2) t ∧
      -k * (η t) ^ 2 + e t * η t - α * (e t) ^ 2 ≤
        -(k - 1 / 2) * (η t) ^ 2 - (α - 1 / 2) * (e t) ^ 2 := by
  let θ := dcTrueParam r_g l_g
  have h1 : HasDerivAt (fun s ↦ (l_g * c_g / 2) * (η s) ^ 2) (η t * (l_g * c_g * η' t)) t := by
    convert (hη.pow 2).const_mul (l_g * c_g / 2) using 1; ring
  have h2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (e s) ^ 2) (e t * e' t) t := by
    convert (he.pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  have hθ_tilde : HasDerivAt (fun s ↦ θ - θ_hat s) (-(η t • Y t)) t := by
    simpa only [zero_sub] using (hasDerivAt_const t θ).fun_sub hθ
  have h3 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖θ - θ_hat s‖ ^ 2)
      (-(η t * ⟪Y t, θ - θ_hat t⟫)) t := by
    have hnorm : (fun s ↦ (1 / 2 : ℝ) * ‖θ - θ_hat s‖ ^ 2) =
        fun s ↦ (1 / 2 : ℝ) * ⟪θ - θ_hat s, θ - θ_hat s⟫ :=
      funext fun s ↦ by rw [real_inner_self_eq_norm_sq]
    rw [hnorm]
    convert (HasDerivAt.inner ℝ hθ_tilde hθ_tilde).const_mul (1 / 2 : ℝ) using 1
    rw [inner_neg_right, inner_neg_left, inner_smul_right, inner_smul_left,
      real_inner_comm (θ - θ_hat t) (Y t)]
    simp only [conj_trivial]; ring
  have hVeq : (fun s ↦ dcGenLyapunov l_g c_g (η s) (e s) (θ - θ_hat s)) =
      fun s ↦ (l_g * c_g / 2) * (η s) ^ 2 + (1 / 2 : ℝ) * (e s) ^ 2 +
        (1 / 2 : ℝ) * ‖θ - θ_hat s‖ ^ 2 := funext fun s ↦ dcGenLyapunov_def _ _ _ _ _
  refine ⟨?_, by nlinarith [sq_nonneg (e t - η t)]⟩
  rw [hVeq]
  convert (h1.add h2).add h3 using 1
  have he'_eq : e' t = η t - α * e t := by linarith
  rw [hcl, he'_eq]; ring

/-- Global Lyapunov stability, `L∞`/`L²` signal boundedness, and asymptotic voltage tracking for
the DC generator adaptive controller when `k > 1/2` and `α > 1/2`. -/
theorem dcGen_adaptive_stability
    {l_g r_g c_g v_g_ref i_g_ref α k : ℝ}
    (hl_g : 0 < l_g) (hc_g : 0 < c_g) (hα : 1 / 2 < α) (hk : 1 / 2 < k)
    {i_g i_g' v_c v_c' v_g : ℝ → ℝ}
    {θ_hat : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hi_g : ∀ t ≥ (0 : ℝ), HasDerivAt i_g (i_g' t) t)
    (hv_c : ∀ t ≥ (0 : ℝ), HasDerivAt v_c (v_c' t) t)
    (hode_i : ∀ t ≥ (0 : ℝ), l_g * i_g' t = -r_g * i_g t + v_g t - v_c t)
    (hode_v : ∀ t ≥ (0 : ℝ), c_g * v_c' t = i_g t - i_g_ref)
    (hctrl : ∀ t ≥ (0 : ℝ),
      v_g t = v_c t - ⟪dcRegressor α i_g_ref (i_g t), θ_hat t⟫ -
        k * ((i_g t - i_g_ref) / c_g + α * (v_c t - v_g_ref)))
    (hadapt : ∀ t ≥ (0 : ℝ),
      HasDerivAt θ_hat
        (((i_g t - i_g_ref) / c_g + α * (v_c t - v_g_ref)) •
          dcRegressor α i_g_ref (i_g t)) t) :
    let e : ℝ → ℝ := fun s ↦ v_c s - v_g_ref
    let η : ℝ → ℝ := fun s ↦ (i_g s - i_g_ref) / c_g + α * e s
    let V : ℝ → ℝ := fun s ↦
      dcGenLyapunov l_g c_g (η s) (e s) (dcTrueParam r_g l_g - θ_hat s)
    (∀ t ≥ (0 : ℝ), 0 ≤ V t ∧ V t ≤ V 0) ∧
    (∃ M : ℝ, ∀ t ≥ (0 : ℝ),
      |e t| ≤ M ∧ |η t| ≤ M ∧ ‖dcTrueParam r_g l_g - θ_hat t‖ ≤ M ∧ |i_g t| ≤ M) ∧
    (∀ T ≥ (0 : ℝ),
      (k - 1 / 2) * (∫ t in (0 : ℝ)..T, (η t) ^ 2) +
        (α - 1 / 2) * (∫ t in (0 : ℝ)..T, (e t) ^ 2) ≤ V 0) ∧
    IntegrableOn (fun t ↦ (η t) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ (e t) ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto e atTop (𝓝 0) ∧
    Tendsto η atTop (𝓝 0) := by
  dsimp only
  let e : ℝ → ℝ := fun s ↦ v_c s - v_g_ref
  let η : ℝ → ℝ := fun s ↦ (i_g s - i_g_ref) / c_g + α * e s
  let η' : ℝ → ℝ := fun s ↦ i_g' s / c_g + α * v_c' s
  let Y : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ dcRegressor α i_g_ref (i_g s)
  let θ : EuclideanSpace ℝ (Fin 2) := dcTrueParam r_g l_g
  let V : ℝ → ℝ := fun s ↦ dcGenLyapunov l_g c_g (η s) (e s) (θ - θ_hat s)
  let V' : ℝ → ℝ := fun s ↦ -k * (η s) ^ 2 + e s * η s - α * (e s) ^ 2
  have hα_pos : 0 < α := by linarith
  have hk_pos : 0 < k := by linarith
  have hlc_pos : 0 < l_g * c_g := mul_pos hl_g hc_g
  have hstep : ∀ t ≥ (0 : ℝ),
      HasDerivAt e (v_c' t) t ∧ η t = v_c' t + α * e t ∧ HasDerivAt η (η' t) t ∧
      l_g * c_g * η' t = ⟪Y t, θ - θ_hat t⟫ - k * η t := fun t ht ↦ by
    have hvc' : (i_g t - i_g_ref) / c_g = v_c' t :=
      (div_eq_iff hc_g.ne').mpr (by linarith [hode_v t ht])
    exact dcGen_closed_loop_filtered_error hc_g (hi_g t ht) (hv_c t ht) (hode_i t ht)
      (hode_v t ht) (by simpa [Y, hvc'] using hctrl t ht)
  have hVstep : ∀ t ≥ (0 : ℝ),
      HasDerivAt V (V' t) t ∧ V' t ≤ -(k - 1 / 2) * (η t) ^ 2 - (α - 1 / 2) * (e t) ^ 2 :=
    fun t ht ↦ by
      obtain ⟨he_t, hη_eq, hη_t, hcl_t⟩ := hstep t ht
      exact dcGen_lyapunov_deriv_le he_t hη_t (hadapt t ht) hη_eq hcl_t
  have hV_anti : AntitoneOn V (Ici (0 : ℝ)) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos (fun t ht ↦ (hVstep t ht).1) (fun t ht ↦ by
      nlinarith [(hVstep t ht).2, sq_nonneg (η t), sq_nonneg (e t)])
  have hV_bounds : ∀ t ≥ (0 : ℝ), 0 ≤ V t ∧ V t ≤ V 0 := fun t ht ↦
    ⟨dcGenLyapunov_nonneg hl_g hc_g _ _ _, hV_anti self_mem_Ici ht ht⟩
  let M_e : ℝ := Real.sqrt (2 * V 0)
  let M_η : ℝ := Real.sqrt (2 * V 0 / (l_g * c_g))
  have hstate : ∀ t ≥ (0 : ℝ), |e t| ≤ M_e ∧ |η t| ≤ M_η ∧ ‖θ - θ_hat t‖ ≤ M_e := fun t ht ↦ by
    have hVt := (hV_bounds t ht).2
    have hdef : V t = (l_g * c_g / 2) * (η t) ^ 2 + (1 / 2) * (e t) ^ 2 +
        (1 / 2) * ‖θ - θ_hat t‖ ^ 2 := dcGenLyapunov_def _ _ _ _ _
    have h1 : 0 ≤ (l_g * c_g / 2) * (η t) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * (e t) ^ 2 := by positivity
    have h3 : 0 ≤ (1 / 2 : ℝ) * ‖θ - θ_hat t‖ ^ 2 := by positivity
    refine ⟨by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith),
      by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt ((le_div_iff₀ hlc_pos).mpr (by linarith)),
      by rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith)⟩
  let M_e' : ℝ := M_η + α * M_e
  let M_ig : ℝ := |i_g_ref| + c_g * M_e'
  let M_Y : ℝ := M_ig + α * c_g * M_e'
  let M_η' : ℝ := (M_Y * M_e + k * M_η) / (l_g * c_g)
  have hMe'_bound : ∀ t ≥ (0 : ℝ), |v_c' t| ≤ M_e' := fun t ht ↦ by
    obtain ⟨he_b, hη_b, _⟩ := hstate t ht
    have hvc' : v_c' t = η t - α * e t := by linarith [(hstep t ht).2.1]
    calc |v_c' t| = |η t - α * e t| := by rw [hvc']
      _ ≤ |η t| + |α * e t| := abs_sub _ _
      _ = |η t| + α * |e t| := by rw [abs_mul, abs_of_pos hα_pos]
      _ ≤ M_η + α * M_e := by nlinarith
  have hMig_bound : ∀ t ≥ (0 : ℝ), |i_g t| ≤ M_ig := fun t ht ↦ by
    have hig : i_g t = i_g_ref + c_g * v_c' t := by linarith [hode_v t ht]
    calc |i_g t| = |i_g_ref + c_g * v_c' t| := by rw [hig]
      _ ≤ |i_g_ref| + |c_g * v_c' t| := abs_add_le _ _
      _ = |i_g_ref| + c_g * |v_c' t| := by rw [abs_mul, abs_of_pos hc_g]
      _ ≤ |i_g_ref| + c_g * M_e' := by nlinarith [hMe'_bound t ht]
  have hMη'_bound : ∀ t ≥ (0 : ℝ), |η' t| ≤ M_η' := fun t ht ↦ by
    obtain ⟨_, hη_b, hθ_b⟩ := hstate t ht
    have hY_norm : ‖Y t‖ ≤ M_Y := by
      have hYsq : ‖Y t‖ ^ 2 = (i_g t) ^ 2 + (α * (c_g * v_c' t)) ^ 2 := by
        simp only [Y, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
          dcRegressor_apply_zero, dcRegressor_apply_one, ← hode_v t ht]; ring
      have h1 : (i_g t) ^ 2 ≤ M_ig ^ 2 := by
        nlinarith [hMig_bound t ht, sq_abs (i_g t), abs_nonneg (i_g t)]
      have h2abs : |α * (c_g * v_c' t)| ≤ α * c_g * M_e' := by
        rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_pos hc_g, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hMe'_bound t ht) (by positivity)
      have h2 : (α * (c_g * v_c' t)) ^ 2 ≤ (α * c_g * M_e') ^ 2 := by
        nlinarith [sq_abs (α * (c_g * v_c' t)), abs_nonneg (α * (c_g * v_c' t))]
      have hMY_nn : 0 ≤ M_Y := by positivity
      have hMig_nn : 0 ≤ M_ig := by positivity
      have hprod_nn : 0 ≤ α * c_g * M_e' := by positivity
      nlinarith [norm_nonneg (Y t)]
    have hη'_eq : η' t = (⟪Y t, θ - θ_hat t⟫ - k * η t) / (l_g * c_g) :=
      (eq_div_iff hlc_pos.ne').mpr (by linarith [(hstep t ht).2.2.2])
    have hcs : |⟪Y t, θ - θ_hat t⟫| ≤ M_Y * M_e :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hY_norm hθ_b (norm_nonneg _) (by positivity))
    rw [hη'_eq, abs_div, abs_of_pos hlc_pos]
    refine div_le_div_of_nonneg_right ?_ hlc_pos.le
    calc |⟪Y t, θ - θ_hat t⟫ - k * η t| ≤ |⟪Y t, θ - θ_hat t⟫| + |k * η t| := abs_sub _ _
      _ = |⟪Y t, θ - θ_hat t⟫| + k * |η t| := by rw [abs_mul, abs_of_pos hk_pos]
      _ ≤ M_Y * M_e + k * M_η := by nlinarith
  have hcont_e : ContinuousOn e (Ici (0 : ℝ)) :=
    fun t ht ↦ (hstep t ht).1.continuousAt.continuousWithinAt
  have hcont_η : ContinuousOn η (Ici (0 : ℝ)) :=
    fun t ht ↦ (hstep t ht).2.2.1.continuousAt.continuousWithinAt
  have hint_bound : ∀ T ≥ (0 : ℝ),
      (k - 1 / 2) * (∫ t in (0 : ℝ)..T, (η t) ^ 2) +
        (α - 1 / 2) * (∫ t in (0 : ℝ)..T, (e t) ^ 2) ≤ V 0 := fun T hT ↦ by
    have hce : ContinuousOn e (Icc 0 T) := hcont_e.mono (fun x hx ↦ hx.1)
    have hcη : ContinuousOn η (Icc 0 T) := hcont_η.mono (fun x hx ↦ hx.1)
    have hη_sq_int : IntervalIntegrable (fun t ↦ (η t) ^ 2) volume 0 T :=
      (hcη.pow 2).intervalIntegrable_of_Icc hT
    have he_sq_int : IntervalIntegrable (fun t ↦ (e t) ^ 2) volume 0 T :=
      (hce.pow 2).intervalIntegrable_of_Icc hT
    have hV'_int : IntervalIntegrable V' volume 0 T :=
      ((((hcη.pow 2).const_mul (-k)).add (hce.mul hcη)).sub
        ((hce.pow 2).const_mul α)).intervalIntegrable_of_Icc hT
    have hftc : ∫ t in (0 : ℝ)..T, V' t = V T - V 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ (hVstep t (by rw [Set.uIcc_of_le hT] at ht; exact ht.1)).1) hV'_int
    have hrhs_int : IntervalIntegrable
        (fun t ↦ -(k - 1 / 2) * (η t) ^ 2 - (α - 1 / 2) * (e t) ^ 2) volume 0 T :=
      (hη_sq_int.const_mul (-(k - 1 / 2))).sub (he_sq_int.const_mul (α - 1 / 2))
    have hmono := intervalIntegral.integral_mono_on hT hV'_int hrhs_int
      (fun t ht ↦ (hVstep t ht.1).2)
    rw [hftc, intervalIntegral.integral_sub (hη_sq_int.const_mul _) (he_sq_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    linarith [(hV_bounds T hT).1]
  have hη_L2 : IntegrableOn (fun t ↦ (η t) ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_sq_of_continuousOn_of_integral_le (B := V 0 / (k - 1 / 2)) hcont_η
      (fun T hT ↦ by
        have he_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (e t) ^ 2 :=
          intervalIntegral.integral_nonneg hT (fun t _ ↦ sq_nonneg (e t))
        have hα_nn : 0 ≤ (α - 1 / 2) * ∫ t in (0 : ℝ)..T, (e t) ^ 2 :=
          mul_nonneg (by linarith) he_nn
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < k - 1 / 2), mul_comm]
        linarith [hint_bound T hT])
  have he_L2 : IntegrableOn (fun t ↦ (e t) ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_sq_of_continuousOn_of_integral_le (B := V 0 / (α - 1 / 2)) hcont_e
      (fun T hT ↦ by
        have hη_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (η t) ^ 2 :=
          intervalIntegral.integral_nonneg hT (fun t _ ↦ sq_nonneg (η t))
        have hk_nn : 0 ≤ (k - 1 / 2) * ∫ t in (0 : ℝ)..T, (η t) ^ 2 :=
          mul_nonneg (by linarith) hη_nn
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < α - 1 / 2), mul_comm]
        linarith [hint_bound T hT])
  have hunif : ∃ M : ℝ, ∀ t ≥ (0 : ℝ),
      |e t| ≤ M ∧ |η t| ≤ M ∧ ‖θ - θ_hat t‖ ≤ M ∧ |i_g t| ≤ M :=
    ⟨max (max M_e M_η) M_ig, fun t ht ↦ by
      obtain ⟨he_b, hη_b, hθ_b⟩ := hstate t ht
      exact ⟨he_b.trans ((le_max_left M_e M_η).trans (le_max_left _ _)),
        hη_b.trans ((le_max_right M_e M_η).trans (le_max_left _ _)),
        hθ_b.trans ((le_max_left M_e M_η).trans (le_max_left _ _)),
        (hMig_bound t ht).trans (le_max_right _ _)⟩⟩
  exact ⟨hV_bounds, hunif, hint_bound, hη_L2, he_L2,
    Dynamics.tendsto_zero_of_hasDerivAt_bounded_of_integrableOn_sq
      (fun t ht ↦ (hstep t ht).1) hMe'_bound he_L2,
    Dynamics.tendsto_zero_of_hasDerivAt_bounded_of_integrableOn_sq
      (fun t ht ↦ (hstep t ht).2.2.1) hMη'_bound hη_L2⟩

/-- Concrete nontrivial trajectory witnessing joint satisfiability of all hypotheses of
`dcGen_adaptive_stability`, with `e(0) = 1 ≠ 0` and `e(t) → 0` as `t → ∞`. -/
theorem dcGen_adaptive_nontrivial_witness :
    ∃ (l_g r_g c_g v_g_ref i_g_ref α k : ℝ)
      (i_g i_g' v_c v_c' v_g : ℝ → ℝ)
      (θ_hat : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < l_g ∧ 0 < r_g ∧ 0 < c_g ∧ 1 / 2 < α ∧ 1 / 2 < k ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt i_g (i_g' t) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt v_c (v_c' t) t) ∧
      (∀ t ≥ (0 : ℝ), l_g * i_g' t = -r_g * i_g t + v_g t - v_c t) ∧
      (∀ t ≥ (0 : ℝ), c_g * v_c' t = i_g t - i_g_ref) ∧
      (∀ t ≥ (0 : ℝ), v_g t = v_c t - ⟪dcRegressor α i_g_ref (i_g t), θ_hat t⟫ -
        k * ((i_g t - i_g_ref) / c_g + α * (v_c t - v_g_ref))) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt θ_hat
        (((i_g t - i_g_ref) / c_g + α * (v_c t - v_g_ref)) •
          dcRegressor α i_g_ref (i_g t)) t) ∧
      v_c 0 - v_g_ref = 1 ∧ v_c 0 - v_g_ref ≠ 0 ∧
      Tendsto (fun t ↦ v_c t - v_g_ref) atTop (𝓝 0) := by
  let i_g : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  let i_g' : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let v_c : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let v_c' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  let v_g : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let θ_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ dcTrueParam 1 1
  have hvc_d : ∀ t ≥ (0 : ℝ), HasDerivAt v_c (v_c' t) t := fun t _ ↦ by
    simpa [v_c, v_c'] using (hasDerivAt_id t).neg.exp
  have hig_d : ∀ t ≥ (0 : ℝ), HasDerivAt i_g (i_g' t) t := fun t ht ↦ by
    simpa [i_g, i_g', v_c, v_c'] using (hvc_d t ht).fun_neg
  have hode_i : ∀ t ≥ (0 : ℝ), (1 : ℝ) * i_g' t = -(1 : ℝ) * i_g t + v_g t - v_c t :=
    fun t _ ↦ by simp [i_g, i_g', v_c, v_g]
  have hode_v : ∀ t ≥ (0 : ℝ), (1 : ℝ) * v_c' t = i_g t - 0 := fun t _ ↦ by simp [i_g, v_c']
  have hη_zero : ∀ t : ℝ, (i_g t - 0) / 1 + 1 * (v_c t - 0) = 0 := fun t ↦ by simp [i_g, v_c]
  have hctrl : ∀ t ≥ (0 : ℝ), v_g t = v_c t - ⟪dcRegressor 1 0 (i_g t), θ_hat t⟫ -
      1 * ((i_g t - 0) / 1 + 1 * (v_c t - 0)) := fun t _ ↦ by
    rw [hη_zero t]; simp only [θ_hat, inner_dcRegressor_dcTrueParam, i_g, v_c, v_g]; ring
  have hadapt : ∀ t ≥ (0 : ℝ), HasDerivAt θ_hat
      (((i_g t - 0) / 1 + 1 * (v_c t - 0)) • dcRegressor 1 0 (i_g t)) t := fun t _ ↦ by
    rw [hη_zero t, zero_smul]; exact hasDerivAt_const t (dcTrueParam 1 1)
  have hstab := dcGen_adaptive_stability (l_g := 1) (r_g := 1) (c_g := 1)
    (v_g_ref := 0) (i_g_ref := 0) (α := 1) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hig_d hvc_d hode_i hode_v hctrl hadapt
  exact ⟨1, 1, 1, 0, 0, 1, 1, i_g, i_g', v_c, v_c', v_g, θ_hat,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hig_d, hvc_d, hode_i, hode_v, hctrl, hadapt, by simp [v_c], by simp [v_c],
    hstab.2.2.2.2.2.1⟩

/-! ### Part 2: PGM Device-Level Current-Tracking Controller and Static Power Flow -/

/-- Quadratic Lyapunov candidate `V = (1 / 2) l_g ĩ²` for the PGM current-tracking loop. -/
noncomputable def pgmLyapunov (l_g i_tilde : ℝ) : ℝ :=
  (1 / 2) * l_g * i_tilde ^ 2

theorem pgmLyapunov_def (l_g i_tilde : ℝ) :
    pgmLyapunov l_g i_tilde = (1 / 2) * l_g * i_tilde ^ 2 := by rfl

/-- Closed-loop PGM current-error ODE obtained by substituting the proportional-plus-feedforward
control law `Δv = K (i_g - i_{g,r}) + r_g i_{g,r}` into `l_g i_g' = -r_g i_g + Δv`. -/
theorem pgm_closed_loop_ode
    {l_g r_g K i_g_r : ℝ} {i_g i_g' Δv : ℝ → ℝ} {t : ℝ}
    (hi_g : HasDerivAt i_g (i_g' t) t)
    (hode : l_g * i_g' t = -r_g * i_g t + Δv t)
    (hctrl : Δv t = K * (i_g t - i_g_r) + r_g * i_g_r) :
    let i_tilde : ℝ → ℝ := fun s ↦ i_g s - i_g_r
    HasDerivAt i_tilde (i_g' t) t ∧ l_g * i_g' t = -(r_g - K) * i_tilde t := by
  dsimp only
  refine ⟨hi_g.sub_const i_g_r, ?_⟩
  rw [hode, hctrl]; ring

/-- Exact closed-form exponential solution of the first-order PGM current-error ODE
`l_g ĩ'(t) = -(r_g - K) ĩ(t)` on `[0, ∞)`. -/
theorem pgm_closed_loop_explicit_solution
    {l_g r_g K : ℝ} (hl_g : 0 < l_g)
    {i_tilde i_tilde' : ℝ → ℝ}
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt i_tilde (i_tilde' t) t)
    (hode : ∀ t ≥ (0 : ℝ), l_g * i_tilde' t = -(r_g - K) * i_tilde t) :
    ∀ t ≥ (0 : ℝ), i_tilde t = i_tilde 0 * Real.exp (-((r_g - K) / l_g) * t) := by
  let c : ℝ := (r_g - K) / l_g
  let φ : ℝ → ℝ := fun s ↦ i_tilde s * Real.exp (c * s)
  have hφ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt φ 0 t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t :=
      (by simpa using (hasDerivAt_id t).const_mul c : HasDerivAt (fun s ↦ c * s) c t).exp
    convert (hderiv t ht).mul hexp using 1
    have hi' : i_tilde' t = -c * i_tilde t := by
      have h := hode t ht; dsimp only [c]; field_simp [hl_g.ne']; linarith
    rw [hi']; ring
  have hconst := eq_const_on_Ici_of_hasDerivAt_zero hφ_deriv
  intro t ht
  have hφ_eq : i_tilde t * Real.exp (c * t) = i_tilde 0 := by simpa [φ] using hconst t ht
  have hexp_mul : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero]
  calc i_tilde t = (i_tilde t * Real.exp (c * t)) * Real.exp (-c * t) := by
        rw [mul_assoc, hexp_mul, mul_one]
    _ = i_tilde 0 * Real.exp (-((r_g - K) / l_g) * t) := by rw [hφ_eq]

/-- Lyapunov stability, signal boundedness, uniform continuity, exact `L²` energy identity
`∫_{0}^{∞} ĩ(t)² dt = V(0) / (r_g - K)`, and asymptotic current tracking for the PGM
device-level controller with `r_g > 0`, `l_g > 0`, and `K < 0`. -/
theorem pgm_lyapunov_l2_stability
    {l_g r_g K i_g_r : ℝ} (hl_g : 0 < l_g) (hr_g : 0 < r_g) (hK : K < 0)
    {i_g i_g' Δv : ℝ → ℝ}
    (hi_g : ∀ t ≥ (0 : ℝ), HasDerivAt i_g (i_g' t) t)
    (hode : ∀ t ≥ (0 : ℝ), l_g * i_g' t = -r_g * i_g t + Δv t)
    (hctrl : ∀ t ≥ (0 : ℝ), Δv t = K * (i_g t - i_g_r) + r_g * i_g_r) :
    let i_tilde : ℝ → ℝ := fun s ↦ i_g s - i_g_r
    let V : ℝ → ℝ := fun s ↦ pgmLyapunov l_g (i_tilde s)
    (∀ t ≥ (0 : ℝ), HasDerivAt V (-(r_g - K) * (i_tilde t) ^ 2) t ∧ 0 ≤ V t ∧ V t ≤ V 0) ∧
    (∃ M : ℝ, ∀ t ≥ (0 : ℝ), |i_tilde t| ≤ M ∧ |i_g t| ≤ M ∧ |Δv t| ≤ M ∧ |i_g' t| ≤ M) ∧
    UniformContinuousOn i_tilde (Ici (0 : ℝ)) ∧
    (∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, (i_tilde t) ^ 2 ≤ V 0 / (r_g - K)) ∧
    IntegrableOn (fun t ↦ (i_tilde t) ^ 2) (Ici (0 : ℝ)) volume ∧
    (∫ t in Ioi (0 : ℝ), (i_tilde t) ^ 2 = V 0 / (r_g - K)) ∧
    Tendsto i_tilde atTop (𝓝 0) := by
  dsimp only
  let i_tilde : ℝ → ℝ := fun s ↦ i_g s - i_g_r
  let V : ℝ → ℝ := fun s ↦ pgmLyapunov l_g (i_tilde s)
  have hrate_pos : 0 < r_g - K := by linarith
  have hVeq : V = fun s ↦ (1 / 2) * l_g * (i_tilde s) ^ 2 :=
    funext fun s ↦ pgmLyapunov_def l_g (i_tilde s)
  have hcl : ∀ t ≥ (0 : ℝ),
      HasDerivAt i_tilde (i_g' t) t ∧ l_g * i_g' t = -(r_g - K) * i_tilde t :=
    fun t ht ↦ pgm_closed_loop_ode (hi_g t ht) (hode t ht) (hctrl t ht)
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (-(r_g - K) * (i_tilde t) ^ 2) t := fun t ht ↦ by
    obtain ⟨hd, hcl_t⟩ := hcl t ht
    rw [hVeq]
    convert (hd.pow 2).const_mul ((1 / 2 : ℝ) * l_g) using 1
    calc -(r_g - K) * (i_tilde t) ^ 2 = i_tilde t * (l_g * i_g' t) := by rw [hcl_t]; ring
      _ = (1 / 2) * l_g * (2 * i_tilde t ^ (2 - 1) * i_g' t) := by ring
  have hV_anti : AntitoneOn V (Ici (0 : ℝ)) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos hV_deriv
      (fun t _ ↦ by nlinarith [sq_nonneg (i_tilde t)])
  have hV_part : ∀ t ≥ (0 : ℝ),
      HasDerivAt V (-(r_g - K) * (i_tilde t) ^ 2) t ∧ 0 ≤ V t ∧ V t ≤ V 0 := fun t ht ↦
    ⟨hV_deriv t ht, by rw [show V t = (1 / 2) * l_g * (i_tilde t) ^ 2 from pgmLyapunov_def _ _]
                       positivity, hV_anti self_mem_Ici ht ht⟩
  have hi_tilde_bound : ∀ t ≥ (0 : ℝ), |i_tilde t| ≤ |i_tilde 0| := fun t ht ↦ by
    have hle := (hV_part t ht).2.2
    simp only [V, pgmLyapunov_def] at hle
    have hsq : (i_tilde t) ^ 2 ≤ (i_tilde 0) ^ 2 := by nlinarith
    nlinarith [sq_abs (i_tilde t), sq_abs (i_tilde 0), abs_nonneg (i_tilde t),
      abs_nonneg (i_tilde 0)]
  have hi_g_bound : ∀ t ≥ (0 : ℝ), |i_g t| ≤ |i_tilde 0| + |i_g_r| := fun t ht ↦ by
    calc |i_g t| = |i_tilde t + i_g_r| := by simp [i_tilde]
      _ ≤ |i_tilde t| + |i_g_r| := abs_add_le _ _
      _ ≤ |i_tilde 0| + |i_g_r| := by linarith [hi_tilde_bound t ht]
  have hΔv_bound : ∀ t ≥ (0 : ℝ), |Δv t| ≤ |K| * |i_tilde 0| + r_g * |i_g_r| := fun t ht ↦ by
    calc |Δv t| = |K * i_tilde t + r_g * i_g_r| := by rw [hctrl t ht]
      _ ≤ |K * i_tilde t| + |r_g * i_g_r| := abs_add_le _ _
      _ = |K| * |i_tilde t| + r_g * |i_g_r| := by rw [abs_mul, abs_mul, abs_of_pos hr_g]
      _ ≤ |K| * |i_tilde 0| + r_g * |i_g_r| := by nlinarith [hi_tilde_bound t ht, abs_nonneg K]
  have hi_g'_bound : ∀ t ≥ (0 : ℝ), |i_g' t| ≤ ((r_g - K) / l_g) * |i_tilde 0| := fun t ht ↦ by
    have hrew : i_g' t = -((r_g - K) / l_g) * i_tilde t := by
      have h := (hcl t ht).2; field_simp [hl_g.ne']; linarith
    rw [hrew, abs_mul, abs_neg, abs_of_pos (div_pos hrate_pos hl_g)]
    exact mul_le_mul_of_nonneg_left (hi_tilde_bound t ht) (div_pos hrate_pos hl_g).le
  have huc : UniformContinuousOn i_tilde (Ici (0 : ℝ)) :=
    uniformContinuousOn_Ici_of_hasDerivAt_bounded (by positivity)
      (fun t ht ↦ (hcl t ht).1) hi_g'_bound
  have hcont : ContinuousOn i_tilde (Ici (0 : ℝ)) :=
    fun t ht ↦ (hcl t ht).1.continuousAt.continuousWithinAt
  have hfin_int : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, (i_tilde t) ^ 2 ≤ V 0 / (r_g - K) :=
    fun T hT ↦ by
      have hsq_int : IntervalIntegrable (fun t ↦ (i_tilde t) ^ 2) volume 0 T :=
        ((hcont.mono (fun x (hx : x ∈ Icc 0 T) ↦ hx.1)).pow 2).intervalIntegrable_of_Icc hT
      have hftc : ∫ t in (0 : ℝ)..T, -(r_g - K) * (i_tilde t) ^ 2 = V T - V 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hV_deriv t (by rw [Set.uIcc_of_le hT] at ht; exact ht.1))
          (hsq_int.const_mul (-(r_g - K)))
      rw [intervalIntegral.integral_const_mul] at hftc
      rw [le_div_iff₀ hrate_pos]; linarith [(hV_part T hT).2.1]
  have hL2 : IntegrableOn (fun t ↦ (i_tilde t) ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_Ici_sq_of_continuousOn_of_integral_le hcont hfin_int
  have hlim : Tendsto i_tilde atTop (𝓝 0) :=
    Dynamics.tendsto_zero_of_uniformContinuousOn_of_integrableOn_sq huc hL2
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    rw [hVeq]; simpa using (hlim.pow 2).const_mul ((1 / 2 : ℝ) * l_g)
  have hexact : ∫ t in Ioi (0 : ℝ), (i_tilde t) ^ 2 = V 0 / (r_g - K) := by
    have hIoi := integral_Ioi_of_hasDerivAt_of_nonpos' hV_deriv
      (fun t _ ↦ by nlinarith [sq_nonneg (i_tilde t)]) hV_lim
    rw [integral_const_mul] at hIoi
    rw [eq_div_iff hrate_pos.ne']; linarith
  have hunif : ∃ M : ℝ, ∀ t ≥ (0 : ℝ),
      |i_tilde t| ≤ M ∧ |i_g t| ≤ M ∧ |Δv t| ≤ M ∧ |i_g' t| ≤ M := by
    let M₁ := |i_tilde 0| + |i_g_r|
    let M₂ := |K| * |i_tilde 0| + r_g * |i_g_r|
    let M₃ := ((r_g - K) / l_g) * |i_tilde 0|
    refine ⟨max (max M₁ M₂) M₃, fun t ht ↦ ?_⟩
    have hi_le : |i_tilde t| ≤ M₁ := by linarith [hi_tilde_bound t ht, abs_nonneg i_g_r]
    exact ⟨hi_le.trans ((le_max_left M₁ M₂).trans (le_max_left _ _)),
      (hi_g_bound t ht).trans ((le_max_left M₁ M₂).trans (le_max_left _ _)),
      (hΔv_bound t ht).trans ((le_max_right M₁ M₂).trans (le_max_left _ _)),
      (hi_g'_bound t ht).trans (le_max_right _ _)⟩
  exact ⟨hV_part, hunif, huc, hfin_int, hL2, hexact, hlim⟩

/-- Whenever `r_g > 0` and `K < 0`, `|r_g + K|` is strictly smaller than the true dissipation rate
`r_g - K`. -/
theorem pgm_abs_add_lt_sub {r_g K : ℝ} (hr_g : 0 < r_g) (hK : K < 0) :
    |r_g + K| < r_g - K := by
  rw [abs_lt]; constructor <;> linarith

/-- Whenever `r_g > 0`, `K < 0`, and `r_g + K ≠ 0`, replacing `r_g - K` by `|r_g + K|` yields a
weaker upper bound `V₀ / (r_g - K) ≤ V₀ / |r_g + K|` for `V₀ ≥ 0`. -/
theorem pgm_div_sub_le_div_abs_add {r_g K V₀ : ℝ}
    (hr_g : 0 < r_g) (hK : K < 0) (hne : r_g + K ≠ 0) (hV : 0 ≤ V₀) :
    V₀ / (r_g - K) ≤ V₀ / |r_g + K| :=
  div_le_div_of_nonneg_left hV (abs_pos.mpr hne) (pgm_abs_add_lt_sub hr_g hK).le

/-- Concrete PGM trajectory witness at `l_g = 1`, `r_g = 1`, `K = -1 < 0`, `i_{g,r} = 0`, where
`|r_g + K| = 0` (singular denominator) while `r_g - K = 2 > 0` and the exact `L²` integral equals
`V(0) / (r_g - K) = 1 / 4`. -/
theorem pgm_l2_denom_typo_witness :
    ∃ (l_g r_g K i_g_r : ℝ) (i_g i_g' Δv : ℝ → ℝ),
      0 < l_g ∧ 0 < r_g ∧ K < 0 ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt i_g (i_g' t) t) ∧
      (∀ t ≥ (0 : ℝ), l_g * i_g' t = -r_g * i_g t + Δv t) ∧
      (∀ t ≥ (0 : ℝ), Δv t = K * (i_g t - i_g_r) + r_g * i_g_r) ∧
      |r_g + K| = 0 ∧ r_g - K = 2 ∧
      (∫ t in Ioi (0 : ℝ), (i_g t - i_g_r) ^ 2 = 1 / 4) := by
  let i_g : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
  let i_g' : ℝ → ℝ := fun t ↦ -2 * Real.exp (-2 * t)
  let Δv : ℝ → ℝ := fun t ↦ -Real.exp (-2 * t)
  have hd : ∀ t ≥ (0 : ℝ), HasDerivAt i_g (i_g' t) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    simpa [i_g, i_g', mul_comm] using hlin.exp
  have hode : ∀ t ≥ (0 : ℝ), (1 : ℝ) * i_g' t = -(1 : ℝ) * i_g t + Δv t := fun t _ ↦ by
    dsimp [i_g, i_g', Δv]; ring
  have hctrl : ∀ t ≥ (0 : ℝ), Δv t = (-1 : ℝ) * (i_g t - 0) + 1 * 0 := fun t _ ↦ by
    dsimp [i_g, Δv]; ring
  have hstab := pgm_lyapunov_l2_stability (l_g := 1) (r_g := 1) (K := -1) (i_g_r := 0)
    (by norm_num) (by norm_num) (by norm_num) hd hode hctrl
  refine ⟨1, 1, -1, 0, i_g, i_g', Δv, by norm_num, by norm_num, by norm_num,
    hd, hode, hctrl, by norm_num, by norm_num, ?_⟩
  rw [hstab.2.2.2.2.2.1]; simp [pgmLyapunov_def, i_g]; norm_num

/-! ### Static Battery and Load Power-Flow Identities -/

/-- Algebraic power-flow consistency for the static battery model: with
`v_b = (v_bus² - p_b r_b - v_bus v_oc) / v_bus` and `i_b = (v_bus - v_b - v_oc) / r_b`,
the bus power delivered equals `v_bus * i_b = p_b`. -/
theorem battery_static_power_identity {v_bus r_b p_b v_oc v_b i_b : ℝ}
    (hv_bus : v_bus ≠ 0) (hr_b : r_b ≠ 0)
    (hv_b : v_b = (v_bus ^ 2 - p_b * r_b - v_bus * v_oc) / v_bus)
    (hi_b : i_b = (v_bus - v_b - v_oc) / r_b) :
    v_bus * i_b = p_b := by
  rw [hi_b, hv_b]; field_simp [hv_bus, hr_b]; ring

/-- Algebraic power-flow consistency for the static resistive load model: with
`v_L = (v_bus² - p_L r_L) / v_bus` and `i_L = (v_bus - v_L) / r_L`,
the bus power consumed equals `v_bus * i_L = p_L`. -/
theorem load_static_power_identity {v_bus r_L p_L v_L i_L : ℝ}
    (hv_bus : v_bus ≠ 0) (hr_L : r_L ≠ 0)
    (hv_L : v_L = (v_bus ^ 2 - p_L * r_L) / v_bus)
    (hi_L : i_L = (v_bus - v_L) / r_L) :
    v_bus * i_L = p_L := by
  rw [hi_L, hv_L]; field_simp [hv_bus, hr_L]; ring

end Papers.arxiv_2503_09028
