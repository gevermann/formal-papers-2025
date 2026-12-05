module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Long Jin, Irene Martinez, "Monotone
   three-dimensional surface and equivalent formulations of the generalized bathtub model",
   arXiv:2505.10014 (v1), https://arxiv.org/abs/2505.10014v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10014.Defs
public import Papers.arxiv_2505_10014.NModel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Discretization in $(z, x)$ Coordinates

This module formalizes Section 5.1 of `arXiv:2505.10014v1` under standard Lean axioms. We derive
the exact characteristic step identity for $N(t, x)$ on a matched grid $\Delta x = \Delta z$, its
constant-speed integral specialization, the forward-Euler finite-difference relation in $(z, x)$
coordinates together with its first-order directional consistency, and the two explicit
time-marching schemes (`method1Step` and `method2Step`), establishing the analytical comparison
inequalities showing that Method 1 systematically under-estimates $N_{j+1}^i$ (and over-estimates
active trips $\lambda_{j+1}$), whereas Method 2 is exact for affine trip-length distributions and
upper-bounds the exact increment for capped uniform distributions.

## Main declarations

* `cumulFlow_char_step_exact`, `cumulFlow_grid_step_exact`: exact characteristic step identities
  relating $N(t_{j+1}, i\Delta x)$ to $N(t_j, (i + 1)\Delta x)$.
* `cumulFlow_char_step_constSpeed`, `cumulFlow_grid_step_constSpeed`: constant-speed step integral
  identity with remaining distance $i\Delta x + v_j(t_{j+1} - s)$.
* `discrete_N_zx_euler_step`, `hasDerivAt_discrete_N_zx_euler_diff`: forward-Euler $(z, x)$ step
  under frozen coefficients and first-order derivative consistency along $\Delta x = \Delta z$.
* `discreteStepActiveTrips`, `discreteStepSpeed`, `discreteTimeStep`, `method1Step`,
  `method2Step`: explicit one-step operators for the first and second numerical methods in
  $(z, x)$ coordinates.
* `method1_step_le_method2_step`, `method1_vs_method2_of_monotone_profile`,
  `method1_step_le_exact_step`, `method2_step_eq_exact_of_linear`,
  `exact_step_le_method2_step_of_min_one_linear`: analytical under-estimation, exactness, and
  over-estimation properties of the two schemes.

## Source correspondence

* `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`):
  * Section 5.1, Eq. (28) (`\label{discrete-N-z-x-model}`, lines 477–481):
    `discrete_N_zx_euler_step`, `hasDerivAt_discrete_N_zx_euler_diff`.
  * Section 5.1, Eq. (29) (`\label{def:N-discrete}`, lines 491–495):
    `cumulFlow_char_step_exact`, `cumulFlow_grid_step_exact`, `cumulFlow_char_step_constSpeed`,
    `cumulFlow_grid_step_constSpeed`.
  * Section 5.1, Eqs. (30a)–(30f) & Eqs. (31a)–(31g) (`\label{method1}`,
    lines 498–523, 566, 575; using the Eqs. 30a/31a grid notation $\lambda_j = F_j - N_j^0$):
    `discreteStepActiveTrips`, `discreteStepSpeed`, `discreteTimeStep`, `method1Step`,
    `method2Step`, `method1_step_le_method2_step`, `method1_vs_method2_of_monotone_profile`,
    `method1_step_le_exact_step`, `method2_step_eq_exact_of_linear`,
    `exact_step_le_method2_step_of_min_one_linear`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2505_10014

section NumericalMethodZX

private theorem intervalIntegrable_subinterval_Icc {g : ℝ → ℝ} {T a b : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable g volume a b := by
  have hg_u : ContinuousOn g [[0, T]] := by rwa [uIcc_of_le hT]
  exact hg_u.intervalIntegrable.mono_set ((uIcc_subset_Icc ha hb).trans (by rw [uIcc_of_le hT]))

private theorem continuousOn_enteringRate_char {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T)) (θ : ℝ) :
    ContinuousOn (fun s ↦ enteringRate f φ s (θ - networkTravelDist v s)) (Icc 0 T) :=
  hf.mul (hφ.comp
    (continuousOn_id.prodMk (continuousOn_const.sub (continuousOn_networkTravelDist hT hv)))
    fun _ hs ↦ ⟨hs, trivial⟩)

private theorem networkTravelDist_sub_of_constSpeed {v : ℝ → ℝ} {t₁ t₂ v_j s : ℝ}
    (ht : t₁ ≤ t₂) (hs : s ∈ Icc t₁ t₂) (hv_int : IntervalIntegrable v volume 0 t₁)
    (hv_const : ∀ u ∈ Icc t₁ t₂, v u = v_j) :
    networkTravelDist v t₂ - networkTravelDist v s = v_j * (t₂ - s) := by
  have hv_u : ContinuousOn v [[t₁, t₂]] := by
    rw [uIcc_of_le ht]; exact continuousOn_const.congr fun u hu ↦ hv_const u hu
  have hint_t₁_s : IntervalIntegrable v volume t₁ s :=
    hv_u.intervalIntegrable.mono_set
      ((uIcc_subset_Icc (left_mem_Icc.mpr ht) hs).trans (by rw [uIcc_of_le ht]))
  have hint_s_t₂ : IntervalIntegrable v volume s t₂ :=
    hv_u.intervalIntegrable.mono_set
      ((uIcc_subset_Icc hs (right_mem_Icc.mpr ht)).trans (by rw [uIcc_of_le ht]))
  rw [networkTravelDist_apply, networkTravelDist_apply,
    ← intervalIntegral.integral_add_adjacent_intervals (hv_int.trans hint_t₁_s) hint_s_t₂,
    add_sub_cancel_left]
  have hcongr : ∫ u in s..t₂, v u = ∫ _ in s..t₂, v_j :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hs.2] at hu; exact hv_const u ⟨hs.1.trans hu.1, hu.2⟩
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private theorem totalEntering_add_of_const {F₀_inf f_c t₁ Δt : ℝ} {f : ℝ → ℝ} (hΔt : 0 ≤ Δt)
    (hf_int : IntervalIntegrable f volume 0 t₁)
    (hf_const : ∀ s ∈ Icc t₁ (t₁ + Δt), f s = f_c) :
    totalEntering F₀_inf f (t₁ + Δt) = totalEntering F₀_inf f t₁ + f_c * Δt := by
  have ht_le : t₁ ≤ t₁ + Δt := by linarith
  have heq : EqOn f (fun _ ↦ f_c) [[t₁, t₁ + Δt]] := fun s hs ↦ by
    rw [uIcc_of_le ht_le] at hs; exact hf_const s hs
  have hint₂ : IntervalIntegrable f volume t₁ (t₁ + Δt) :=
    (intervalIntegrable_const (c := f_c)).congr (heq.symm.mono uIoc_subset_uIcc)
  rw [totalEntering_apply, ← intervalIntegral.integral_add_adjacent_intervals hf_int hint₂,
    ← add_assoc, ← totalEntering_apply, intervalIntegral.integral_congr heq,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem integral_affine_constSpeed {f_half α β x v_j t_j Δt_j Δx : ℝ}
    (hstep : v_j * Δt_j = Δx) :
    (∫ s in t_j..(t_j + Δt_j), f_half * (α * (x + v_j * (t_j + Δt_j - s)) + β)) =
      f_half * (α * (x + Δx / 2) + β) * Δt_j := by
  set G : ℝ → ℝ := fun s ↦
    f_half * ((α * (x + v_j * (t_j + Δt_j)) + β) * s - (1 / 2 : ℝ) * α * v_j * (s * s))
  have hG : ∀ s ∈ uIcc t_j (t_j + Δt_j),
      HasDerivAt G (f_half * (α * (x + v_j * (t_j + Δt_j - s)) + β)) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun u ↦ (α * (x + v_j * (t_j + Δt_j)) + β) * u)
        ((α * (x + v_j * (t_j + Δt_j)) + β) * 1) s :=
      (hasDerivAt_id s).const_mul (α * (x + v_j * (t_j + Δt_j)) + β)
    have hd2 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * α * v_j * (u * u))
        ((1 / 2 : ℝ) * α * v_j * (1 * s + s * 1)) s :=
      ((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul ((1 / 2 : ℝ) * α * v_j)
    exact ((hd1.sub hd2).const_mul f_half).congr_deriv (by ring)
  have hcont : Continuous (fun s ↦ f_half * (α * (x + v_j * (t_j + Δt_j - s)) + β)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (hcont.intervalIntegrable (μ := volume) t_j (t_j + Δt_j))]
  dsimp only [G]
  calc
    f_half * ((α * (x + v_j * (t_j + Δt_j)) + β) * (t_j + Δt_j) -
        1 / 2 * α * v_j * ((t_j + Δt_j) * (t_j + Δt_j))) -
      f_half * ((α * (x + v_j * (t_j + Δt_j)) + β) * t_j - 1 / 2 * α * v_j * (t_j * t_j))
      = f_half * (α * (x + (v_j * Δt_j) / 2) + β) * Δt_j := by ring
    _ = f_half * (α * (x + Δx / 2) + β) * Δt_j := by rw [hstep]

/-- Exact characteristic step identity between two times $t_1, t_2$ separated by cumulative
network travel distance $z(t_2) - z(t_1) = \Delta x$:
$N(t_2, x) = N(t_1, x + \Delta x) +
\int_{t_1}^{t_2} f(s)\phi(s, x + z(t_2) - z(s))\,\mathrm{d}s$. -/
theorem cumulFlow_char_step_exact {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {t₁ t₂ x Δx : ℝ} (hΔx : networkTravelDist v t₂ - networkTravelDist v t₁ = Δx)
    (hint₁ : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t₂ - networkTravelDist v s))
      volume 0 t₁)
    (hint₂ : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t₂ - networkTravelDist v s))
      volume t₁ t₂) :
    cumulFlow F₀ f φ v t₂ x =
      cumulFlow F₀ f φ v t₁ (x + Δx) +
        ∫ s in t₁..t₂, f s * φ s (x + networkTravelDist v t₂ - networkTravelDist v s) := by
  have hθ : x + networkTravelDist v t₂ = x + Δx + networkTravelDist v t₁ := by linarith
  have hF₀ : F₀ (x + networkTravelDist v t₂) = F₀ (x + Δx + networkTravelDist v t₁) := by rw [hθ]
  have hcongr :
      (∫ s in (0 : ℝ)..t₁, f s * φ s (x + networkTravelDist v t₂ - networkTravelDist v s)) =
        ∫ s in (0 : ℝ)..t₁, f s * φ s (x + Δx + networkTravelDist v t₁ - networkTravelDist v s) :=
    by rw [hθ]
  rw [cumulFlow_apply, cumulFlow_apply,
    ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  simp_rw [enteringRate_apply]
  rw [hF₀, hcongr, ← add_assoc]

/-- Exact characteristic step identity on a uniform grid $x_i = i\Delta x$, $z_j = j\Delta x$,
$t_j = \tau(z_j)$:
$N(t_{j+1}, i\Delta x) = N(t_j, (i + 1)\Delta x) +
\int_{t_j}^{t_{j+1}} f(s)\phi(s, i\Delta x + z(t_{j+1}) - z(s))\,\mathrm{d}s$. -/
theorem cumulFlow_grid_step_exact {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T Δx : ℝ} (i j : ℕ) (hT : 0 ≤ T) (hΔx : 0 < Δx)
    (hj : ((j + 1 : ℕ) : ℝ) * Δx ≤ networkTravelDist v T)
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) :
    cumulFlow F₀ f φ v (travelTime v T (((j + 1 : ℕ) : ℝ) * Δx)) ((i : ℝ) * Δx) =
      cumulFlow F₀ f φ v (travelTime v T ((j : ℝ) * Δx)) (((i + 1 : ℕ) : ℝ) * Δx) +
        ∫ s in travelTime v T ((j : ℝ) * Δx)..travelTime v T (((j + 1 : ℕ) : ℝ) * Δx),
          f s * φ s ((i : ℝ) * Δx +
            networkTravelDist v (travelTime v T (((j + 1 : ℕ) : ℝ) * Δx)) -
              networkTravelDist v s) := by
  have hzj_le : (j : ℝ) * Δx ≤ ((j + 1 : ℕ) : ℝ) * Δx := by push_cast; linarith
  have hzj_mem : (j : ℝ) * Δx ∈ Icc 0 (networkTravelDist v T) := ⟨by positivity, hzj_le.trans hj⟩
  have hzj1_mem : ((j + 1 : ℕ) : ℝ) * Δx ∈ Icc 0 (networkTravelDist v T) := ⟨by positivity, hj⟩
  set t_j : ℝ := travelTime v T ((j : ℝ) * Δx)
  set t_j1 : ℝ := travelTime v T (((j + 1 : ℕ) : ℝ) * Δx)
  have htj_Icc : t_j ∈ Icc 0 T := travelTime_mem_Icc hT hv hv_pos hzj_mem
  have htj1_Icc : t_j1 ∈ Icc 0 T := travelTime_mem_Icc hT hv hv_pos hzj1_mem
  have hstep : networkTravelDist v t_j1 - networkTravelDist v t_j = Δx := by
    rw [networkTravelDist_travelTime_eq hT hv hv_pos hzj1_mem,
      networkTravelDist_travelTime_eq hT hv hv_pos hzj_mem]
    push_cast; ring
  have hcont :=
    continuousOn_enteringRate_char hT hf hφ hv ((i : ℝ) * Δx + networkTravelDist v t_j1)
  have h_add : (i : ℝ) * Δx + Δx = ((i + 1 : ℕ) : ℝ) * Δx := by push_cast; ring
  have h := cumulFlow_char_step_exact (F₀ := F₀) (x := (i : ℝ) * Δx) hstep
    (by simpa [add_sub_assoc] using
      intervalIntegrable_subinterval_Icc hT hcont (left_mem_Icc.mpr hT) htj_Icc)
    (by simpa [add_sub_assoc] using
      intervalIntegrable_subinterval_Icc hT hcont htj_Icc htj1_Icc)
  rwa [h_add] at h

/-- Constant-speed characteristic step identity: when $v(s) = v_j$ on $[t_1, t_2]$ with
$v_j (t_2 - t_1) = \Delta x$, we have
$N(t_2, x) = N(t_1, x + \Delta x) +
\int_{t_1}^{t_2} f(s)\phi(s, x + v_j(t_2 - s))\,\mathrm{d}s$. -/
theorem cumulFlow_char_step_constSpeed {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {t₁ t₂ v_j x Δx : ℝ} (ht : t₁ ≤ t₂) (hv_int : IntervalIntegrable v volume 0 t₁)
    (hv_const : ∀ s ∈ Icc t₁ t₂, v s = v_j) (hΔx : v_j * (t₂ - t₁) = Δx)
    (hint₁ : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + Δx + networkTravelDist v t₁ - networkTravelDist v s))
      volume 0 t₁)
    (hint₂ : IntervalIntegrable
      (fun s ↦ f s * φ s (x + v_j * (t₂ - s))) volume t₁ t₂) :
    cumulFlow F₀ f φ v t₂ x =
      cumulFlow F₀ f φ v t₁ (x + Δx) + ∫ s in t₁..t₂, f s * φ s (x + v_j * (t₂ - s)) := by
  have hz_step : networkTravelDist v t₂ - networkTravelDist v t₁ = Δx := by
    rw [networkTravelDist_sub_of_constSpeed ht (left_mem_Icc.mpr ht) hv_int hv_const, hΔx]
  have hθ : x + networkTravelDist v t₂ = x + Δx + networkTravelDist v t₁ := by linarith
  have hint₁' : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t₂ - networkTravelDist v s))
      volume 0 t₁ := by rwa [hθ]
  have heq_on : EqOn (fun s ↦ f s * φ s (x + v_j * (t₂ - s)))
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t₂ - networkTravelDist v s))
      [[t₁, t₂]] := fun s hs ↦ by
    dsimp only
    rw [uIcc_of_le ht] at hs
    have hzs := networkTravelDist_sub_of_constSpeed ht hs hv_int hv_const
    rw [enteringRate_apply]; congr 2; linarith
  have hint₂' := hint₂.congr (heq_on.mono uIoc_subset_uIcc)
  rw [cumulFlow_char_step_exact hz_step hint₁' hint₂']
  congr 1
  exact (intervalIntegral.integral_congr heq_on).symm

/-- Grid-indexed constant-speed step identity at $x_i = i\Delta x$: when $v(s) = v_j$ on
$[t_j, t_{j+1}]$ and $v_j (t_{j+1} - t_j) = \Delta x$,
$N(t_{j+1}, i\Delta x) = N(t_j, (i + 1)\Delta x) +
\int_{t_j}^{t_{j+1}} f(s)\phi(s, i\Delta x + v_j(t_{j+1} - s))\,\mathrm{d}s$. -/
theorem cumulFlow_grid_step_constSpeed {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {t_j t_j1 v_j Δx : ℝ} (i : ℕ) (ht : t_j ≤ t_j1)
    (hv_int : IntervalIntegrable v volume 0 t_j)
    (hv_const : ∀ s ∈ Icc t_j t_j1, v s = v_j) (hΔx : v_j * (t_j1 - t_j) = Δx)
    (hint₁ : IntervalIntegrable
      (fun s ↦ enteringRate f φ s
        (((i + 1 : ℕ) : ℝ) * Δx + networkTravelDist v t_j - networkTravelDist v s))
      volume 0 t_j)
    (hint₂ : IntervalIntegrable
      (fun s ↦ f s * φ s ((i : ℝ) * Δx + v_j * (t_j1 - s))) volume t_j t_j1) :
    cumulFlow F₀ f φ v t_j1 ((i : ℝ) * Δx) =
      cumulFlow F₀ f φ v t_j (((i + 1 : ℕ) : ℝ) * Δx) +
        ∫ s in t_j..t_j1, f s * φ s ((i : ℝ) * Δx + v_j * (t_j1 - s)) := by
  have h_add : (i : ℝ) * Δx + Δx = ((i + 1 : ℕ) : ℝ) * Δx := by push_cast; ring
  have hint₁' : IntervalIntegrable
      (fun s ↦ enteringRate f φ s
        ((i : ℝ) * Δx + Δx + networkTravelDist v t_j - networkTravelDist v s))
      volume 0 t_j := by rwa [h_add]
  have h := cumulFlow_char_step_constSpeed (F₀ := F₀) (x := (i : ℝ) * Δx) ht hv_int hv_const
    hΔx hint₁' hint₂
  rwa [h_add] at h

/-- Forward-Euler step in $(z, x)$ coordinates with matched spatial and travel-distance step
$\Delta x = \Delta z$: when speed and entering rate along the characteristic segment over
$[\tau(z_0), \tau(z_0 + \Delta z)]$ are frozen at their left-endpoint values $v(\tau(z_0))$ and
$f(\tau(z_0), x)$,
$N(\tau(z_0 + \Delta z), x) = N(\tau(z_0), x + \Delta z) +
f(\tau(z_0), x)\frac{\Delta z}{v(\tau(z_0))}$. -/
theorem discrete_N_zx_euler_step {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T z₀ Δz x : ℝ} (hT : 0 ≤ T) (hΔz : 0 ≤ Δz)
    (hz₀ : 0 ≤ z₀) (hz₁ : z₀ + Δz ≤ networkTravelDist v T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hv_step_pos : 0 < v (travelTime v T z₀))
    (hv_const : ∀ s ∈ Icc (travelTime v T z₀) (travelTime v T (z₀ + Δz)),
      v s = v (travelTime v T z₀))
    (hf_const : ∀ s ∈ Icc (travelTime v T z₀) (travelTime v T (z₀ + Δz)),
      enteringRate f φ s (x + z₀ + Δz - networkTravelDist v s) =
        enteringRate f φ (travelTime v T z₀) x)
    (hint₁ : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + Δz + z₀ - networkTravelDist v s))
      volume 0 (travelTime v T z₀)) :
    cumulFlow F₀ f φ v (travelTime v T (z₀ + Δz)) x =
      cumulFlow F₀ f φ v (travelTime v T z₀) (x + Δz) +
        enteringRate f φ (travelTime v T z₀) x * (Δz / v (travelTime v T z₀)) := by
  have hz₀_mem : z₀ ∈ Icc 0 (networkTravelDist v T) := ⟨hz₀, by linarith⟩
  have hz₁_mem : z₀ + Δz ∈ Icc 0 (networkTravelDist v T) := ⟨by linarith, hz₁⟩
  set t₀ : ℝ := travelTime v T z₀
  set t₁ : ℝ := travelTime v T (z₀ + Δz)
  have ht_le : t₀ ≤ t₁ :=
    (strictMonoOn_travelTime hT hv hv_pos).monotoneOn hz₀_mem hz₁_mem (by linarith)
  have hzt₀ : networkTravelDist v t₀ = z₀ := networkTravelDist_travelTime_eq hT hv hv_pos hz₀_mem
  have hzt₁ : networkTravelDist v t₁ = z₀ + Δz :=
    networkTravelDist_travelTime_eq hT hv hv_pos hz₁_mem
  have hv_int : IntervalIntegrable v volume 0 t₀ :=
    intervalIntegrable_subinterval_Icc hT hv (left_mem_Icc.mpr hT)
      (travelTime_mem_Icc hT hv hv_pos hz₀_mem)
  have hz_diff : networkTravelDist v t₁ - networkTravelDist v t₀ = Δz := by linarith
  have hdt_mul : v t₀ * (t₁ - t₀) = Δz := by
    have hsub :=
      networkTravelDist_sub_of_constSpeed ht_le (left_mem_Icc.mpr ht_le) hv_int hv_const
    linarith
  have hdt : t₁ - t₀ = Δz / v t₀ := by rw [eq_div_iff hv_step_pos.ne']; linarith
  have heq_on : EqOn
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t₁ - networkTravelDist v s))
      (fun _ ↦ enteringRate f φ t₀ x) [[t₀, t₁]] := fun s hs ↦ by
    dsimp only
    rw [uIcc_of_le ht_le] at hs
    have harg : x + networkTravelDist v t₁ - networkTravelDist v s =
        x + z₀ + Δz - networkTravelDist v s := by linarith
    rw [harg]; exact hf_const s hs
  have hint₁' : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t₁ - networkTravelDist v s))
      volume 0 t₀ := by
    have harg : x + networkTravelDist v t₁ = x + Δz + z₀ := by linarith
    rwa [harg]
  have hint₂' : IntervalIntegrable
      (fun s ↦ enteringRate f φ s (x + networkTravelDist v t₁ - networkTravelDist v s))
      volume t₀ t₁ :=
    (intervalIntegrable_const (c := enteringRate f φ t₀ x)).congr
      (heq_on.symm.mono uIoc_subset_uIcc)
  rw [cumulFlow_char_step_exact hz_diff hint₁' hint₂']
  congr 1
  have hint_eq :
      (∫ s in t₀..t₁, f s * φ s (x + networkTravelDist v t₁ - networkTravelDist v s)) =
        ∫ _ in t₀..t₁, enteringRate f φ t₀ x :=
    intervalIntegral.integral_congr heq_on
  rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul, hdt, mul_comm]

/-- First-order consistency of the forward-Euler $(z, x)$ difference: at any interior travel
distance $z_0 \in (0, z(T))$, the directional difference
$h \mapsto N(\tau(z_0 + h), x) - N(\tau(z_0), x + h)$ has derivative
$f(\tau(z_0), x) / v(\tau(z_0))$ at $h = 0$. -/
theorem hasDerivAt_discrete_N_zx_euler_diff {F₀ f : ℝ → ℝ} {φ φx : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T z₀ x F₀' : ℝ} (hT : 0 ≤ T) (hz₀ : z₀ ∈ Ioo 0 (networkTravelDist v T))
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hF₀ : HasDerivAt F₀ F₀' (x + z₀))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (Function.uncurry φx) (Icc 0 T ×ˢ univ))
    (hφ_deriv : ∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (φ s) (φx s y) y) :
    HasDerivAt
      (fun h ↦ cumulFlow F₀ f φ v (travelTime v T (z₀ + h)) x -
        cumulFlow F₀ f φ v (travelTime v T z₀) (x + h))
      (enteringRate f φ (travelTime v T z₀) x / v (travelTime v T z₀)) 0 := by
  set t₀ : ℝ := travelTime v T z₀
  have ht₀ : t₀ ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hz₀
  have hzt₀ : networkTravelDist v t₀ = z₀ :=
    networkTravelDist_travelTime_eq hT hv hv_pos (Ioo_subset_Icc_self hz₀)
  have hF₀' : HasDerivAt F₀ F₀' (x + networkTravelDist v t₀) := by rwa [hzt₀]
  set Nx_val : ℝ :=
    F₀' + ∫ s in (0 : ℝ)..t₀, f s * φx s (x + networkTravelDist v t₀ - networkTravelDist v s)
  have hNt : HasDerivAt (fun τ ↦ cumulFlow F₀ f φ v τ x)
      (enteringRate f φ t₀ x + v t₀ * Nx_val) (travelTime v T (z₀ + 0)) := by
    simpa [t₀, Nx_val] using hasDerivAt_cumulFlow_time hT ht₀ hF₀' hf hφ hφx hφ_deriv hv
  have hNx : HasDerivAt (fun y ↦ cumulFlow F₀ f φ v t₀ y) Nx_val (x + 0) := by
    simpa [Nx_val] using
      hasDerivAt_cumulFlow_space hT (Ioo_subset_Icc_self ht₀) hF₀' hf hφ hφx hφ_deriv hv
  have hτ' : HasDerivAt (travelTime v T) (v t₀)⁻¹ (z₀ + 0) := by
    simpa using hasDerivAt_travelTime hT hv hv_pos hz₀
  have hz_shift : HasDerivAt (fun h : ℝ ↦ z₀ + h) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add z₀
  have hx_shift : HasDerivAt (fun h : ℝ ↦ x + h) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hτ_comp : HasDerivAt (fun h : ℝ ↦ travelTime v T (z₀ + h)) (v t₀)⁻¹ 0 :=
    (hτ'.comp (0 : ℝ) hz_shift).congr_deriv (mul_one _)
  have h1 := hNt.comp (0 : ℝ) hτ_comp
  have h2 := (hNx.comp (0 : ℝ) hx_shift).congr_deriv (mul_one _)
  have hv_ne : v t₀ ≠ 0 := (hv_pos t₀ ht₀).ne'
  refine (h1.sub h2).congr_deriv ?_
  dsimp only [t₀] at hv_ne ⊢
  field_simp [hv_ne]
  ring

/-- Discrete active trips $\lambda_j = F_j - N_j^0$ at step $j$. -/
def discreteStepActiveTrips (F_j : ℝ) (N_j : ℕ → ℝ) : ℝ := F_j - N_j 0

theorem discreteStepActiveTrips_def :
    discreteStepActiveTrips = fun (F_j : ℝ) (N_j : ℕ → ℝ) ↦ F_j - N_j 0 := by rfl

@[simp]
theorem discreteStepActiveTrips_apply (F_j : ℝ) (N_j : ℕ → ℝ) :
    discreteStepActiveTrips F_j N_j = F_j - N_j 0 := by rfl

/-- Discrete network travel speed $v_j = V(\lambda_j / L)$ at step $j$. -/
def discreteStepSpeed (V : ℝ → ℝ) (L F_j : ℝ) (N_j : ℕ → ℝ) : ℝ :=
  V (discreteStepActiveTrips F_j N_j / L)

theorem discreteStepSpeed_def (V : ℝ → ℝ) (L : ℝ) :
    discreteStepSpeed V L = fun F_j N_j ↦ V (discreteStepActiveTrips F_j N_j / L) := by rfl

theorem discreteStepSpeed_apply (V : ℝ → ℝ) (L F_j : ℝ) (N_j : ℕ → ℝ) :
    discreteStepSpeed V L F_j N_j = V ((F_j - N_j 0) / L) := by rfl

/-- Adaptive time step $\Delta t_j = \Delta z / v_j$ induced by uniform travel-distance step
$\Delta z$ and speed $v_j = V(\lambda_j / L)$. -/
def discreteTimeStep (V : ℝ → ℝ) (L Δz F_j : ℝ) (N_j : ℕ → ℝ) : ℝ :=
  Δz / discreteStepSpeed V L F_j N_j

theorem discreteTimeStep_def (V : ℝ → ℝ) (L Δz : ℝ) :
    discreteTimeStep V L Δz = fun F_j N_j ↦ Δz / discreteStepSpeed V L F_j N_j := by rfl

theorem discreteTimeStep_apply (V : ℝ → ℝ) (L Δz F_j : ℝ) (N_j : ℕ → ℝ) :
    discreteTimeStep V L Δz F_j N_j = Δz / V ((F_j - N_j 0) / L) := by rfl

/-- First numerical method one-step map $(F_j, N_j) \mapsto (F_{j+1}, N_{j+1})$ using left
endpoint inflow $f_j$ and spatial profile $\phi_j(i) = \phi(t_j, i\Delta x)$. -/
def method1Step (V : ℝ → ℝ) (L Δz f_j : ℝ) (φ_j : ℕ → ℝ) (F_j : ℝ) (N_j : ℕ → ℝ) :
    ℝ × (ℕ → ℝ) :=
  let Δt_j := discreteTimeStep V L Δz F_j N_j
  (F_j + f_j * Δt_j, fun i ↦ N_j (i + 1) + f_j * φ_j i * Δt_j)

theorem method1Step_def (V : ℝ → ℝ) (L Δz f_j : ℝ) (φ_j : ℕ → ℝ) :
    method1Step V L Δz f_j φ_j = fun F_j N_j ↦
      (F_j + f_j * discreteTimeStep V L Δz F_j N_j,
        fun i ↦ N_j (i + 1) + f_j * φ_j i * discreteTimeStep V L Δz F_j N_j) := by rfl

@[simp]
theorem method1Step_fst (V : ℝ → ℝ) (L Δz f_j : ℝ) (φ_j : ℕ → ℝ) (F_j : ℝ) (N_j : ℕ → ℝ) :
    (method1Step V L Δz f_j φ_j F_j N_j).1 = F_j + f_j * discreteTimeStep V L Δz F_j N_j := by rfl

@[simp]
theorem method1Step_snd_apply (V : ℝ → ℝ) (L Δz f_j : ℝ) (φ_j : ℕ → ℝ) (F_j : ℝ)
    (N_j : ℕ → ℝ) (i : ℕ) :
    (method1Step V L Δz f_j φ_j F_j N_j).2 i =
      N_j (i + 1) + f_j * φ_j i * discreteTimeStep V L Δz F_j N_j := by rfl

/-- Second numerical method one-step map $(F_j, N_j) \mapsto (F_{j+1}, N_{j+1})$ using midpoint
inflow $f_{j+1/2}$ and midpoint profile $\phi_{j+1/2}(i) = \phi(t_{j+1/2}, (i + 1/2)\Delta x)$. -/
def method2Step (V : ℝ → ℝ) (L Δz f_half : ℝ) (φ_half : ℕ → ℝ) (F_j : ℝ) (N_j : ℕ → ℝ) :
    ℝ × (ℕ → ℝ) :=
  let Δt_j := discreteTimeStep V L Δz F_j N_j
  (F_j + f_half * Δt_j, fun i ↦ N_j (i + 1) + f_half * φ_half i * Δt_j)

theorem method2Step_def (V : ℝ → ℝ) (L Δz f_half : ℝ) (φ_half : ℕ → ℝ) :
    method2Step V L Δz f_half φ_half = fun F_j N_j ↦
      (F_j + f_half * discreteTimeStep V L Δz F_j N_j,
        fun i ↦ N_j (i + 1) + f_half * φ_half i * discreteTimeStep V L Δz F_j N_j) := by rfl

@[simp]
theorem method2Step_fst (V : ℝ → ℝ) (L Δz f_half : ℝ) (φ_half : ℕ → ℝ) (F_j : ℝ)
    (N_j : ℕ → ℝ) :
    (method2Step V L Δz f_half φ_half F_j N_j).1 =
      F_j + f_half * discreteTimeStep V L Δz F_j N_j := by rfl

@[simp]
theorem method2Step_snd_apply (V : ℝ → ℝ) (L Δz f_half : ℝ) (φ_half : ℕ → ℝ) (F_j : ℝ)
    (N_j : ℕ → ℝ) (i : ℕ) :
    (method2Step V L Δz f_half φ_half F_j N_j).2 i =
      N_j (i + 1) + f_half * φ_half i * discreteTimeStep V L Δz F_j N_j := by rfl

/-- Pointwise comparison between the first and second methods: when $\Delta t_j \ge 0$,
$0 \le f_j \le f_{j+1/2}$, and $0 \le \phi_j(i) \le \phi_{j+1/2}(i)$, Method 1 produces no larger
cumulative flow than Method 2 at grid index $i$. -/
theorem method1_step_le_method2_step {V : ℝ → ℝ} {L Δz f_j f_half F_j : ℝ}
    {φ_j φ_half N_j : ℕ → ℝ} {i : ℕ}
    (hΔt : 0 ≤ discreteTimeStep V L Δz F_j N_j)
    (hf_nonneg : 0 ≤ f_j) (hf_le : f_j ≤ f_half)
    (hφ_nonneg : 0 ≤ φ_j i) (hφ_le : φ_j i ≤ φ_half i) :
    (method1Step V L Δz f_j φ_j F_j N_j).2 i ≤
      (method2Step V L Δz f_half φ_half F_j N_j).2 i := by
  simp only [method1Step_snd_apply, method2Step_snd_apply]
  have hmul : f_j * φ_j i ≤ f_half * φ_half i :=
    mul_le_mul hf_le hφ_le hφ_nonneg (hf_nonneg.trans hf_le)
  linarith [mul_le_mul_of_nonneg_right hmul hΔt]

/-- When inflow is constant across the step ($f_j = f_{j+1/2} \ge 0$), $\Delta z \ge 0$,
$v_j > 0$, and $\psi$ is spatially monotone with $\phi_j(i) = \psi(i\Delta z)$ and
$\phi_{j+1/2}(i) = \psi((i + 1/2)\Delta z)$, Method 1 under-estimates $N_{j+1}(i)$ and
over-estimates $\lambda_{j+1}$ relative to Method 2. -/
theorem method1_vs_method2_of_monotone_profile {V : ℝ → ℝ} {L Δz f_j F_j : ℝ}
    {ψ : ℝ → ℝ} {N_j : ℕ → ℝ} (hΔz : 0 ≤ Δz) (hv : 0 < discreteStepSpeed V L F_j N_j)
    (hf : 0 ≤ f_j) (hψ_nonneg : 0 ≤ ψ 0) (hψ_mono : Monotone ψ) :
    let step1 := method1Step V L Δz f_j (fun i ↦ ψ ((i : ℝ) * Δz)) F_j N_j
    let step2 := method2Step V L Δz f_j (fun i ↦ ψ (((i : ℝ) + 1 / 2) * Δz)) F_j N_j
    (∀ i : ℕ, step1.2 i ≤ step2.2 i) ∧
      discreteStepActiveTrips step2.1 step2.2 ≤ discreteStepActiveTrips step1.1 step1.2 := by
  dsimp only
  have hΔt : 0 ≤ discreteTimeStep V L Δz F_j N_j := div_nonneg hΔz hv.le
  have hle : ∀ i : ℕ,
      (method1Step V L Δz f_j (fun k ↦ ψ ((k : ℝ) * Δz)) F_j N_j).2 i ≤
        (method2Step V L Δz f_j (fun k ↦ ψ (((k : ℝ) + 1 / 2) * Δz)) F_j N_j).2 i := fun i ↦
    method1_step_le_method2_step hΔt hf le_rfl (hψ_nonneg.trans (hψ_mono (by positivity)))
      (hψ_mono (by nlinarith))
  refine ⟨hle, ?_⟩
  simp only [discreteStepActiveTrips_apply, method1Step_fst, method2Step_fst]
  linarith [hle 0]

/-- Systematic under-estimation of cumulative flow and over-estimation of active trips by
Method 1: when $f(s) = f_j \ge 0$ and $v(s) = v_j > 0$ on $[t_j, t_{j+1}]$ with
$t_{j+1} = t_j + \Delta t_j$, $\Delta x = \Delta z \ge 0$, and $y \mapsto \phi(s, y)$ is monotone
with $\phi_j(i) \le \phi(s, i\Delta x)$, Method 1 satisfies
$N_{j+1}^{(1)}(i) \le N(t_{j+1}, i\Delta x)$ and $\lambda(t_{j+1}) \le \lambda_{j+1}^{(1)}$. -/
theorem method1_step_le_exact_step {V : ℝ → ℝ} {L Δx F₀_inf f_j t_j F_j : ℝ}
    {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {φ_j N_j : ℕ → ℝ}
    (hΔx : 0 ≤ Δx) (hv_pos : 0 < discreteStepSpeed V L F_j N_j)
    (hv_int : IntervalIntegrable v volume 0 t_j)
    (hv_const : ∀ s ∈ Icc t_j (t_j + discreteTimeStep V L Δx F_j N_j),
      v s = discreteStepSpeed V L F_j N_j)
    (hf_nonneg : 0 ≤ f_j) (hf_int : IntervalIntegrable f volume 0 t_j)
    (hf_const : ∀ s ∈ Icc t_j (t_j + discreteTimeStep V L Δx F_j N_j), f s = f_j)
    (hφ_mono : ∀ s ∈ Icc t_j (t_j + discreteTimeStep V L Δx F_j N_j), Monotone (φ s))
    (hF_eq : F_j = totalEntering F₀_inf f t_j)
    (hN_le : ∀ k : ℕ, N_j k ≤ cumulFlow F₀ f φ v t_j ((k : ℝ) * Δx))
    (hint₁ : ∀ k : ℕ, IntervalIntegrable
      (fun s ↦ enteringRate f φ s
        ((k : ℝ) * Δx + networkTravelDist v t_j - networkTravelDist v s))
      volume 0 t_j)
    (hint₂ : ∀ i : ℕ, IntervalIntegrable
      (fun s ↦ f s * φ s ((i : ℝ) * Δx +
        discreteStepSpeed V L F_j N_j * (t_j + discreteTimeStep V L Δx F_j N_j - s)))
      volume t_j (t_j + discreteTimeStep V L Δx F_j N_j))
    (hφ_le : ∀ i : ℕ, ∀ s ∈ Icc t_j (t_j + discreteTimeStep V L Δx F_j N_j),
      φ_j i ≤ φ s ((i : ℝ) * Δx)) :
    let t_j1 := t_j + discreteTimeStep V L Δx F_j N_j
    let step1 := method1Step V L Δx f_j φ_j F_j N_j
    (∀ i : ℕ, step1.2 i ≤ cumulFlow F₀ f φ v t_j1 ((i : ℝ) * Δx)) ∧
      activeTrips F₀_inf F₀ f φ v t_j1 ≤ discreteStepActiveTrips step1.1 step1.2 := by
  dsimp only
  set v_j : ℝ := discreteStepSpeed V L F_j N_j
  set Δt_j : ℝ := discreteTimeStep V L Δx F_j N_j
  set t_j1 : ℝ := t_j + Δt_j
  have hΔt_nonneg : 0 ≤ Δt_j := div_nonneg hΔx hv_pos.le
  have ht_le : t_j ≤ t_j1 := by dsimp only [t_j1]; linarith
  have hstep_mul : v_j * (t_j1 - t_j) = Δx := by
    have hsub : t_j1 - t_j = Δx / v_j := by dsimp only [t_j1, Δt_j, v_j, discreteTimeStep]; ring
    rw [hsub, mul_div_cancel₀ _ hv_pos.ne']
  have hN_bound : ∀ i : ℕ,
      (method1Step V L Δx f_j φ_j F_j N_j).2 i ≤ cumulFlow F₀ f φ v t_j1 ((i : ℝ) * Δx) := by
    intro i
    rw [method1Step_snd_apply,
      cumulFlow_grid_step_constSpeed i ht_le hv_int hv_const hstep_mul (hint₁ (i + 1)) (hint₂ i)]
    have hconst_int : f_j * φ_j i * Δt_j = ∫ _ in t_j..t_j1, f_j * φ_j i := by
      dsimp only [t_j1]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst_int]
    refine add_le_add (hN_le (i + 1))
      (intervalIntegral.integral_mono_on ht_le intervalIntegrable_const (hint₂ i) fun s hs ↦ ?_)
    rw [hf_const s hs]
    have hrem : 0 ≤ v_j * (t_j1 - s) := mul_nonneg hv_pos.le (sub_nonneg.mpr hs.2)
    exact mul_le_mul_of_nonneg_left
      ((hφ_le i s hs).trans (hφ_mono s hs (by linarith))) hf_nonneg
  refine ⟨hN_bound, ?_⟩
  have hF_j1 : totalEntering F₀_inf f t_j1 = F_j + f_j * Δt_j := by
    rw [hF_eq]; exact totalEntering_add_of_const hΔt_nonneg hf_int hf_const
  rw [activeTrips_apply, completedTrips_apply, discreteStepActiveTrips_apply, method1Step_fst,
    hF_j1]
  have h0 := hN_bound 0
  simp only [Nat.cast_zero, zero_mul] at h0
  linarith

/-- Exact midpoint quadrature for affine trip-distance distributions: when $f(s) = f_{j+1/2}$ is
constant on $[t_j, t_{j+1}]$, $v_j > 0$, $\Delta x \ge 0$, $t_{j+1} = t_j + \Delta x / v_j$, and
$\phi(s, y) = \alpha y + \beta$ on $[t_j, t_{j+1}] \times [i\Delta x, (i + 1)\Delta x]$, the
constant-speed step integral equals Method 2's midpoint increment identically, and Method 2
reproduces $N(t_{j+1}, i\Delta x)$ when $N_j(i + 1) = N(t_j, (i + 1)\Delta x)$. -/
theorem method2_step_eq_exact_of_linear {V : ℝ → ℝ} {L Δx f_half α β t_j F_j : ℝ}
    {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {φ_half N_j : ℕ → ℝ} {i : ℕ}
    (hΔx : 0 ≤ Δx) (hv_pos : 0 < discreteStepSpeed V L F_j N_j)
    (hv_int : IntervalIntegrable v volume 0 t_j)
    (hv_const : ∀ s ∈ Icc t_j (t_j + discreteTimeStep V L Δx F_j N_j),
      v s = discreteStepSpeed V L F_j N_j)
    (hf_const : ∀ s ∈ Icc t_j (t_j + discreteTimeStep V L Δx F_j N_j), f s = f_half)
    (hφ_linear : ∀ s ∈ Icc t_j (t_j + discreteTimeStep V L Δx F_j N_j),
      ∀ y ∈ Icc ((i : ℝ) * Δx) (((i + 1 : ℕ) : ℝ) * Δx), φ s y = α * y + β)
    (hφ_half : φ_half i =
      φ (t_j + discreteTimeStep V L Δx F_j N_j / 2) (((i : ℝ) + 1 / 2) * Δx))
    (hN_eq : N_j (i + 1) = cumulFlow F₀ f φ v t_j (((i + 1 : ℕ) : ℝ) * Δx))
    (hint₁ : IntervalIntegrable
      (fun s ↦ enteringRate f φ s
        (((i + 1 : ℕ) : ℝ) * Δx + networkTravelDist v t_j - networkTravelDist v s))
      volume 0 t_j) :
    let t_j1 := t_j + discreteTimeStep V L Δx F_j N_j
    (∫ s in t_j..t_j1,
        f s * φ s ((i : ℝ) * Δx + discreteStepSpeed V L F_j N_j * (t_j1 - s))) =
      f_half * φ_half i * discreteTimeStep V L Δx F_j N_j ∧
    (method2Step V L Δx f_half φ_half F_j N_j).2 i =
      cumulFlow F₀ f φ v t_j1 ((i : ℝ) * Δx) := by
  dsimp only
  set v_j : ℝ := discreteStepSpeed V L F_j N_j
  set Δt_j : ℝ := discreteTimeStep V L Δx F_j N_j
  set t_j1 : ℝ := t_j + Δt_j
  have hΔt_nonneg : 0 ≤ Δt_j := div_nonneg hΔx hv_pos.le
  have ht_le : t_j ≤ t_j1 := by dsimp only [t_j1]; linarith
  have hstep_mul : v_j * Δt_j = Δx := mul_div_cancel₀ Δx hv_pos.ne'
  have hstep_sub : v_j * (t_j1 - t_j) = Δx := by
    have hsub : t_j1 - t_j = Δt_j := by dsimp only [t_j1]; ring
    rw [hsub, hstep_mul]
  have heq_aff : EqOn (fun s ↦ f s * φ s ((i : ℝ) * Δx + v_j * (t_j1 - s)))
      (fun s ↦ f_half * (α * ((i : ℝ) * Δx + v_j * (t_j1 - s)) + β)) [[t_j, t_j1]] := by
    intro s hs; dsimp only
    rw [uIcc_of_le ht_le] at hs
    have hy_low : (i : ℝ) * Δx ≤ (i : ℝ) * Δx + v_j * (t_j1 - s) := by
      linarith [mul_nonneg hv_pos.le (sub_nonneg.mpr hs.2)]
    have hy_high : (i : ℝ) * Δx + v_j * (t_j1 - s) ≤ ((i + 1 : ℕ) : ℝ) * Δx := by
      have hle_dt : t_j1 - s ≤ Δt_j := by dsimp only [t_j1]; linarith [hs.1]
      have hv_le : v_j * (t_j1 - s) ≤ Δx :=
        (mul_le_mul_of_nonneg_left hle_dt hv_pos.le).trans_eq hstep_mul
      push_cast; linarith
    rw [hf_const s hs, hφ_linear s hs _ ⟨hy_low, hy_high⟩]
  have hcont_aff : Continuous (fun s ↦ f_half * (α * ((i : ℝ) * Δx + v_j * (t_j1 - s)) + β)) :=
    by fun_prop
  have hint₂ := (hcont_aff.intervalIntegrable (μ := volume) t_j t_j1).congr
    (heq_aff.symm.mono uIoc_subset_uIcc)
  have hmid_t : t_j + Δt_j / 2 ∈ Icc t_j t_j1 := ⟨by linarith, by dsimp only [t_j1]; linarith⟩
  have hmid_y : ((i : ℝ) + 1 / 2) * Δx ∈ Icc ((i : ℝ) * Δx) (((i + 1 : ℕ) : ℝ) * Δx) :=
    ⟨by nlinarith, by push_cast; nlinarith⟩
  have hφ_mid : φ_half i = α * ((i : ℝ) * Δx + Δx / 2) + β := by
    rw [hφ_half, hφ_linear _ hmid_t _ hmid_y]; ring
  have hint_val :
      (∫ s in t_j..t_j1, f s * φ s ((i : ℝ) * Δx + v_j * (t_j1 - s))) =
        f_half * φ_half i * Δt_j := by
    rw [intervalIntegral.integral_congr heq_aff, hφ_mid]
    exact integral_affine_constSpeed hstep_mul
  refine ⟨hint_val, ?_⟩
  rw [method2Step_snd_apply, hN_eq,
    cumulFlow_grid_step_constSpeed i ht_le hv_int hv_const hstep_sub hint₁ hint₂, hint_val]

/-- For a capped uniform CDF $\phi(s, y) = \min(1, \alpha y + \beta)$ (concave in $y$) with
constant inflow $f(s) = f_{j+1/2} \ge 0$ and constant speed $v(s) = v_j > 0$ across the step,
Method 2 upper-bounds the exact step ($N(t_{j+1}, i\Delta x) \le N_{j+1}^{(2)}(i)$) and
lower-bounds active trips ($\lambda_{j+1}^{(2)} \le \lambda(t_{j+1})$). -/
theorem exact_step_le_method2_step_of_min_one_linear {V : ℝ → ℝ}
    {L Δx F₀_inf f_half α β t_j F_j : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {N_j : ℕ → ℝ} (hΔx : 0 ≤ Δx) (hv_pos : 0 < discreteStepSpeed V L F_j N_j)
    (hv_int : IntervalIntegrable v volume 0 t_j)
    (hv_const : ∀ s ∈ Icc t_j (t_j + discreteTimeStep V L Δx F_j N_j),
      v s = discreteStepSpeed V L F_j N_j)
    (hf_nonneg : 0 ≤ f_half) (hf_int : IntervalIntegrable f volume 0 t_j)
    (hf_const : ∀ s ∈ Icc t_j (t_j + discreteTimeStep V L Δx F_j N_j), f s = f_half)
    (hφ_cap : ∀ s ∈ Icc t_j (t_j + discreteTimeStep V L Δx F_j N_j),
      ∀ y : ℝ, φ s y = min 1 (α * y + β))
    (hF_eq : F_j = totalEntering F₀_inf f t_j)
    (hN_le : ∀ k : ℕ, cumulFlow F₀ f φ v t_j ((k : ℝ) * Δx) ≤ N_j k)
    (hint₁ : ∀ k : ℕ, IntervalIntegrable
      (fun s ↦ enteringRate f φ s
        ((k : ℝ) * Δx + networkTravelDist v t_j - networkTravelDist v s))
      volume 0 t_j) :
    let t_j1 := t_j + discreteTimeStep V L Δx F_j N_j
    let t_half := t_j + discreteTimeStep V L Δx F_j N_j / 2
    let φ_half : ℕ → ℝ := fun i ↦ φ t_half (((i : ℝ) + 1 / 2) * Δx)
    let step2 := method2Step V L Δx f_half φ_half F_j N_j
    (∀ i : ℕ, cumulFlow F₀ f φ v t_j1 ((i : ℝ) * Δx) ≤ step2.2 i) ∧
      discreteStepActiveTrips step2.1 step2.2 ≤ activeTrips F₀_inf F₀ f φ v t_j1 := by
  dsimp only
  set v_j : ℝ := discreteStepSpeed V L F_j N_j
  set Δt_j : ℝ := discreteTimeStep V L Δx F_j N_j
  set t_j1 : ℝ := t_j + Δt_j
  set t_half : ℝ := t_j + Δt_j / 2
  set φ_half : ℕ → ℝ := fun i ↦ φ t_half (((i : ℝ) + 1 / 2) * Δx)
  have hΔt_nonneg : 0 ≤ Δt_j := div_nonneg hΔx hv_pos.le
  have ht_le : t_j ≤ t_j1 := by dsimp only [t_j1]; linarith
  have hmid_t : t_half ∈ Icc t_j t_j1 :=
    ⟨by dsimp only [t_half]; linarith, by dsimp only [t_half, t_j1]; linarith⟩
  have hstep_mul : v_j * Δt_j = Δx := mul_div_cancel₀ Δx hv_pos.ne'
  have hstep_sub : v_j * (t_j1 - t_j) = Δx := by
    have hsub : t_j1 - t_j = Δt_j := by dsimp only [t_j1]; ring
    rw [hsub, hstep_mul]
  have hN_upper : ∀ i : ℕ,
      cumulFlow F₀ f φ v t_j1 ((i : ℝ) * Δx) ≤
        (method2Step V L Δx f_half φ_half F_j N_j).2 i := by
    intro i
    have heq_cap : EqOn (fun s ↦ f s * φ s ((i : ℝ) * Δx + v_j * (t_j1 - s)))
        (fun s ↦ f_half * min 1 (α * ((i : ℝ) * Δx + v_j * (t_j1 - s)) + β)) [[t_j, t_j1]] := by
      intro s hs; dsimp only
      rw [uIcc_of_le ht_le] at hs
      rw [hf_const s hs, hφ_cap s hs]
    have hcont_cap :
        Continuous (fun s ↦ f_half * min 1 (α * ((i : ℝ) * Δx + v_j * (t_j1 - s)) + β)) :=
      by fun_prop
    have hint_cap := hcont_cap.intervalIntegrable (μ := volume) t_j t_j1
    have hint₂ := hint_cap.congr (heq_cap.symm.mono uIoc_subset_uIcc)
    rw [method2Step_snd_apply,
      cumulFlow_grid_step_constSpeed i ht_le hv_int hv_const hstep_sub (hint₁ (i + 1)) hint₂]
    refine add_le_add (hN_le (i + 1)) ?_
    have hφ_mid : φ_half i = min 1 (α * (((i : ℝ) + 1 / 2) * Δx) + β) := hφ_cap t_half hmid_t _
    rcases le_total 1 (α * (((i : ℝ) + 1 / 2) * Δx) + β) with hge1 | hle1
    · rw [hφ_mid, min_eq_left hge1, mul_one]
      have hconst1 : f_half * Δt_j = ∫ _ in t_j..t_j1, f_half := by
        dsimp only [t_j1]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst1, intervalIntegral.integral_congr heq_cap]
      exact intervalIntegral.integral_mono_on ht_le hint_cap intervalIntegrable_const fun _ _ ↦
        mul_le_of_le_one_right hf_nonneg (min_le_left _ _)
    · have hmid_aff : φ_half i = α * ((i : ℝ) * Δx + Δx / 2) + β := by
        rw [hφ_mid, min_eq_right hle1]; ring
      have hcont_aff :
          Continuous (fun s ↦ f_half * (α * ((i : ℝ) * Δx + v_j * (t_j1 - s)) + β)) := by fun_prop
      have hint_aff := hcont_aff.intervalIntegrable (μ := volume) t_j t_j1
      rw [hmid_aff, ← integral_affine_constSpeed (t_j := t_j) hstep_mul,
        intervalIntegral.integral_congr heq_cap]
      exact intervalIntegral.integral_mono_on ht_le hint_cap hint_aff fun _ _ ↦
        mul_le_mul_of_nonneg_left (min_le_right _ _) hf_nonneg
  refine ⟨hN_upper, ?_⟩
  have hF_j1 : totalEntering F₀_inf f t_j1 = F_j + f_half * Δt_j := by
    rw [hF_eq]; exact totalEntering_add_of_const hΔt_nonneg hf_int hf_const
  rw [activeTrips_apply, completedTrips_apply, discreteStepActiveTrips_apply, method2Step_fst,
    hF_j1]
  have h0 := hN_upper 0
  simp only [Nat.cast_zero, zero_mul] at h0
  linarith

end NumericalMethodZX

end Papers.arxiv_2505_10014

end
