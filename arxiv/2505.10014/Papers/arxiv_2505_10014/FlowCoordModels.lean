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

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2505_10014.Defs
public import Papers.arxiv_2505_10014.NModel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Equivalent Flow Models in Alternative Coordinate Systems

This module formalizes Section 3.1 of `arXiv:2505.10014v1` under standard Lean axioms. Using the
inverse travel-time map $t = \tau(z)$ (for positive speed $v(t) > 0$) and the characteristic
distance relation $\theta = x + z(t)$, we derive the integral representations, partial
differential equations, NFD closures, and bidirectional equivalences for both the $N$-model and
the $K$-model in $(z, x)$, $(t, \theta)$, $(x, \theta)$, and $(z, \theta)$ coordinates, completing
all five flow formulations of the $N$-model and all five flow formulations of the $K$-model in
Figure 3.

## Main declarations

* `cumulFlowZX`, `remTripsZX`, `cumulFlowZX_eq_integral`, `pde_N_zx_model_iff_pde_N_model`,
  `pde_N_zx_model`, `completedTrips_travelTime_eq`, `activeTrips_travelTime_eq`,
  `speed_travelTime_eq`, `pde_K_zx_model_iff_pde_N_zx_model`, `pde_K_zx_model`: $(z, x)$ models.
* `cumulFlowTTheta`, `remTripsTTheta`, `cumulFlowTTheta_eq_integral`,
  `hasDerivAt_cumulFlowTTheta_time`, `pde_N_t_theta_model`, `pde_N_t_theta_iff_pde_N_model`,
  `pde_K_t_theta_iff_pde_N_t_theta`, `pde_K_t_theta_model`: $(t, \theta)$ models.
* `cumulFlowXTheta`, `remTripsXTheta`, `cumulFlowXTheta_eq_integral`,
  `hasDerivAt_cumulFlowXTheta_space`, `pde_N_x_theta_model`, `pde_N_x_theta_iff_pde_N_model`,
  `pde_K_x_theta_iff_pde_N_x_theta`, `pde_K_x_theta_model`: $(x, \theta)$ models.
* `cumulFlowZTheta`, `remTripsZTheta`, `cumulFlowZTheta_eq_integral`,
  `hasDerivAt_cumulFlowZTheta_dist`, `pde_N_z_theta_model`, `pde_N_z_theta_iff_pde_N_model`,
  `pde_K_z_theta_iff_pde_N_z_theta`, `pde_K_z_theta_model`: $(z, \theta)$ models.

## Source correspondence

* `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`):
  * Section 3.1.1, Eqs. (13)–(16) (`\label{N-z-x-model}`, lines 285–310):
    `cumulFlowZX`, `remTripsZX`, `cumulFlowZX_eq_integral`, `pde_N_zx_model`,
    `completedTrips_travelTime_eq`, `activeTrips_travelTime_eq`, `speed_travelTime_eq`,
    `pde_K_zx_model_iff_pde_N_zx_model`, `pde_K_zx_model`.
  * Section 3.1.2, Eqs. (17a)–(19e) (`\label{N-x-theta-model}`, lines 312–351) and Figure 3:
    `cumulFlowTTheta`, `remTripsTTheta`, `cumulFlowTTheta_eq_integral`, `pde_N_t_theta_model`,
    `pde_K_t_theta_model`, `cumulFlowXTheta`, `remTripsXTheta`, `cumulFlowXTheta_eq_integral`,
    `pde_N_x_theta_model`, `pde_K_x_theta_model`, `cumulFlowZTheta`, `remTripsZTheta`,
    `cumulFlowZTheta_eq_integral`, `pde_N_z_theta_model`, `pde_K_z_theta_model`.

## Formalization Notes

1. **Section 3.1.1, Eq. (13) (`WA20-01_v13-arxiv.tex`, line 291, `arXiv:2505.10014v1`)**: The
   denominator is printed as $v(y)$ instead of $v(\tau(y))$ (contrast Eqs. (18a) and (19a) on
   lines 331 and 342). Under $s = \tau(y)$, $\mathrm{d}s = \mathrm{d}y / v(\tau(y))$, giving
   $v(\tau(y))$ in `cumulFlowZX_eq_integral`.
2. **Section 3.1.1, Eq. (16) (`\label{K-z-x-model}`, `WA20-01_v13-arxiv.tex`, line 308,
   `arXiv:2505.10014v1`)**: The right-hand side includes an extra factor $1 / v(\tau(z))$ before
   $\partial_z [F(\tau(z)) - F(\tau(z), x)]$, whereas $\partial_z [F(\tau(z)) - F(\tau(z), x)] =
   (f(\tau(z)) - f(\tau(z), x)) / v(\tau(z))$ already incorporates $\tau'(z) = 1 / v(\tau(z))$.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2505_10014

section Helpers

private theorem integral_enteringRate_travelTime (f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) {v : ℝ → ℝ}
    {T z : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hz : z ∈ Icc 0 (networkTravelDist v T)) (θ : ℝ) :
    (∫ y in (0 : ℝ)..z,
      enteringRate f φ (travelTime v T y) (θ - y) / v (travelTime v T y)) =
    ∫ s in (0 : ℝ)..travelTime v T z, enteringRate f φ s (θ - networkTravelDist v s) := by
  set g : ℝ → ℝ := fun s ↦ enteringRate f φ s (θ - networkTravelDist v s)
  have hsub : Icc 0 z ⊆ Icc 0 (networkTravelDist v T) := Icc_subset_Icc_right hz.2
  have hτ_cont : ContinuousOn (travelTime v T) [[0, z]] := by
    rw [uIcc_of_le hz.1]; exact (continuousOn_travelTime hT hv hv_pos).mono hsub
  have hmin : min (0 : ℝ) z = 0 := min_eq_left hz.1
  have hmax : max (0 : ℝ) z = z := max_eq_right hz.1
  have hτ_deriv : ∀ y ∈ Ioo (min (0 : ℝ) z) (max (0 : ℝ) z),
      HasDerivAt (travelTime v T) (v (travelTime v T y))⁻¹ y := by
    rw [hmin, hmax]
    exact fun y hy ↦ hasDerivAt_travelTime hT hv hv_pos ⟨hy.1, lt_of_lt_of_le hy.2 hz.2⟩
  have hτ_nonneg : ∀ y ∈ Ioo (min (0 : ℝ) z) (max (0 : ℝ) z), 0 ≤ (v (travelTime v T y))⁻¹ := by
    rw [hmin, hmax]; intro y hy
    exact inv_nonneg.mpr
      (hv_pos _ (travelTime_mem_Ioo hT hv hv_pos ⟨hy.1, lt_of_lt_of_le hy.2 hz.2⟩)).le
  have hsub_eq :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hτ_cont hτ_deriv hτ_nonneg
  rw [travelTime_zero hT hv hv_pos] at hsub_eq; rw [← hsub_eq]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hz.1] at hy
  simp only [Function.comp_apply, g, div_eq_mul_inv,
    networkTravelDist_travelTime_eq hT hv hv_pos (hsub hy)]

private theorem continuousOn_enteringRate_slice {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) (x : ℝ) :
    ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T) := by
  rw [show (fun s ↦ enteringRate f φ s x) = fun s ↦ f s * φ s x from
    funext fun s ↦ enteringRate_apply f φ s x]
  exact hf.mul (hφ.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩)

private theorem continuousOn_enteringRate_charDist {f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T)) (θ : ℝ) :
    ContinuousOn (fun s ↦ enteringRate f φ s (θ - networkTravelDist v s)) (Icc 0 T) := by
  rw [show (fun s ↦ enteringRate f φ s (θ - networkTravelDist v s)) =
      fun s ↦ f s * φ s (θ - networkTravelDist v s) from
    funext fun s ↦ enteringRate_apply f φ s _]
  exact hf.mul (hφ.comp
    (continuousOn_id.prodMk (continuousOn_const.sub (continuousOn_networkTravelDist hT hv)))
    fun s hs ↦ ⟨hs, trivial⟩)

private theorem hasDerivAt_travelTime_sub {v : ℝ → ℝ} {T x θ : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hθx : θ - x ∈ Ioo 0 (networkTravelDist v T)) :
    HasDerivAt (fun w ↦ travelTime v T (θ - w)) (-(v (travelTime v T (θ - x)))⁻¹) x := by
  have hsub_d : HasDerivAt (fun w ↦ θ - w) (-1) x :=
    ((hasDerivAt_const x θ).sub (hasDerivAt_id x)).congr_deriv (zero_sub _)
  exact ((hasDerivAt_travelTime hT hv hv_pos hθx).comp x hsub_d).congr_deriv (by ring)

private theorem partialFst_sub_fn {G : ℝ → ℝ} {N K : ℝ → ℝ → ℝ} {z w G' : ℝ}
    (hKN : ∀ a, K a w = G a - N a w) (hG : HasDerivAt G G' z)
    (hN : DifferentiableAt ℝ (fun y ↦ N y w) z) :
    partialFst (Function.uncurry K) (z, w) = G' - partialFst (Function.uncurry N) (z, w) := by
  have heq : (fun y ↦ K y w) = (G - fun y ↦ N y w) := funext hKN
  rw [partialFst_def, partialFst_def]; dsimp only [Function.uncurry]
  rw [heq, (hG.sub hN.hasDerivAt).deriv]

private theorem partialSnd_sub_fn {c : ℝ} {N K : ℝ → ℝ → ℝ} {z w : ℝ}
    (hKN : ∀ a, K z a = c - N z a) (hN : DifferentiableAt ℝ (N z) w) :
    partialSnd (Function.uncurry K) (z, w) = -partialSnd (Function.uncurry N) (z, w) := by
  have heq : K z = ((fun _ ↦ c) - N z) := funext hKN
  rw [partialSnd_def, partialSnd_def]; dsimp only [Function.uncurry]
  rw [heq, (((hasDerivAt_const w c).sub hN.hasDerivAt).congr_deriv (zero_sub _)).deriv]

private theorem partialFst_comp_travelTime {N : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T z x : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z ∈ Ioo 0 (networkTravelDist v T))
    (hNt : DifferentiableAt ℝ (fun s ↦ N s x) (travelTime v T z)) :
    partialFst (Function.uncurry fun y w ↦ N (travelTime v T y) w) (z, x) =
      partialFst (Function.uncurry N) (travelTime v T z, x) / v (travelTime v T z) := by
  have hd := hNt.hasDerivAt.comp z (hasDerivAt_travelTime hT hv hv_pos hz)
  rw [partialFst_def, partialFst_def]; simpa [Function.comp_def, div_eq_mul_inv] using hd.deriv

private theorem partialFst_cumulDemand_travelTime {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T z x : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z ∈ Ioo 0 (networkTravelDist v T))
    (hfφ : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T)) :
    partialFst (Function.uncurry fun y w ↦ cumulDemand F₀ f φ (travelTime v T y) w) (z, x) =
      enteringRate f φ (travelTime v T z) x / v (travelTime v T z) := by
  have ht : travelTime v T z ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hz
  rw [partialFst_comp_travelTime hT hv hv_pos hz
    (hasDerivAt_cumulDemand (F₀ := F₀) hT hfφ ht).differentiableAt,
    partialFst_cumulDemand hT hfφ ht]

end Helpers

/-! ### 1. Network Travel Distance as a Coordinate: $(z, x)$ Models -/

section ZXCoordinates

/-- Cumulative flow $N(\tau(z), x)$ in the $(z, x)$ coordinate system. -/
def cumulFlowZX (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T z x : ℝ) : ℝ :=
  cumulFlow F₀ f φ v (travelTime v T z) x

theorem cumulFlowZX_def (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T : ℝ) :
    cumulFlowZX F₀ f φ v T = fun z x ↦ cumulFlow F₀ f φ v (travelTime v T z) x := by rfl

@[simp] theorem cumulFlowZX_apply (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T z x : ℝ) :
    cumulFlowZX F₀ f φ v T z x = cumulFlow F₀ f φ v (travelTime v T z) x := by rfl

/-- Active trips $K(\tau(z), x) = F(\tau(z)) - N(\tau(z), x)$ in $(z, x)$ coordinates. -/
def remTripsZX (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T z x : ℝ) : ℝ :=
  remTrips F₀_inf F₀ f φ v (travelTime v T z) x

theorem remTripsZX_def (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T : ℝ) :
    remTripsZX F₀_inf F₀ f φ v T = fun z x ↦ remTrips F₀_inf F₀ f φ v (travelTime v T z) x := by
  rfl

@[simp] theorem remTripsZX_apply (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (T z x : ℝ) :
    remTripsZX F₀_inf F₀ f φ v T z x = remTrips F₀_inf F₀ f φ v (travelTime v T z) x := by rfl

/-- Complement relation $K(\tau(z), x) = F(\tau(z)) - N(\tau(z), x)$ in $(z, x)$ coordinates. -/
theorem remTripsZX_eq_sub (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T z x : ℝ) :
    remTripsZX F₀_inf F₀ f φ v T z x =
      totalEntering F₀_inf f (travelTime v T z) - cumulFlowZX F₀ f φ v T z x := by
  rw [remTripsZX_apply, cumulFlowZX_apply, remTrips_apply]

/-- Integral representation of cumulative flow in $(z, x)$ coordinates for $z \in [0, z(T)]$:
$N(\tau(z), x) = F_0(x + z) + \int_0^z \frac{f(\tau(y), x + z - y)}{v(\tau(y))}\,\mathrm{d}y$. -/
theorem cumulFlowZX_eq_integral (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) {v : ℝ → ℝ} {T z x : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z ∈ Icc 0 (networkTravelDist v T)) :
    cumulFlowZX F₀ f φ v T z x =
      F₀ (x + z) +
        ∫ y in (0 : ℝ)..z,
          enteringRate f φ (travelTime v T y) (x + z - y) / v (travelTime v T y) := by
  rw [cumulFlowZX_apply, cumulFlow_apply, networkTravelDist_travelTime_eq hT hv hv_pos hz,
    integral_enteringRate_travelTime f φ hT hv hv_pos hz (x + z)]

/-- Bidirectional equivalence between the $(z, x)$ $N$-model PDE and the $(t, x)$ transport PDE
at $t = \tau(z)$ for any candidate surface $N$ differentiable in time at $(\tau(z), x)$. -/
theorem pde_N_zx_model_iff_pde_N_model {F₀ f : ℝ → ℝ} {φ N : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T z x : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z ∈ Ioo 0 (networkTravelDist v T))
    (hfφ : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T))
    (hNt : DifferentiableAt ℝ (fun s ↦ N s x) (travelTime v T z)) :
    (partialFst (Function.uncurry fun y w ↦ N (travelTime v T y) w) (z, x) -
        partialSnd (Function.uncurry fun y w ↦ N (travelTime v T y) w) (z, x) =
      partialFst (Function.uncurry fun y w ↦ cumulDemand F₀ f φ (travelTime v T y) w) (z, x)) ↔
    (partialFst (Function.uncurry N) (travelTime v T z, x) -
        v (travelTime v T z) * partialSnd (Function.uncurry N) (travelTime v T z, x) =
      partialFst (Function.uncurry (cumulDemand F₀ f φ)) (travelTime v T z, x)) := by
  have ht : travelTime v T z ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hz
  have hv_ne : v (travelTime v T z) ≠ 0 := (hv_pos _ ht).ne'
  have hSnd : partialSnd (Function.uncurry fun y w ↦ N (travelTime v T y) w) (z, x) =
      partialSnd (Function.uncurry N) (travelTime v T z, x) := rfl
  rw [partialFst_comp_travelTime hT hv hv_pos hz hNt, hSnd,
    partialFst_cumulDemand_travelTime hT hv hv_pos hz hfφ, partialFst_cumulDemand hT hfφ ht]
  field_simp [hv_ne]

/-- The $N$-model partial differential equation in $(z, x)$ coordinates: for $z \in (0, z(T))$,
$\partial_z N(\tau(z), x) - \partial_x N(\tau(z), x) = \partial_z F(\tau(z), x)$. -/
theorem pde_N_zx_model {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T z x : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z ∈ Ioo 0 (networkTravelDist v T)) (hF₀ : DifferentiableAt ℝ F₀ (x + z))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (partialSnd (Function.uncurry φ)) (Icc 0 T ×ˢ univ))
    (hφ_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ, DifferentiableAt ℝ (φ s) y) :
    partialFst (Function.uncurry (cumulFlowZX F₀ f φ v T)) (z, x) -
      partialSnd (Function.uncurry (cumulFlowZX F₀ f φ v T)) (z, x) =
      partialFst (Function.uncurry fun y w ↦ cumulDemand F₀ f φ (travelTime v T y) w) (z, x) := by
  have ht : travelTime v T z ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hz
  have hF₀' : DifferentiableAt ℝ F₀ (x + networkTravelDist v (travelTime v T z)) := by
    rwa [networkTravelDist_travelTime_eq hT hv hv_pos (Ioo_subset_Icc_self hz)]
  have hfφ : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T) :=
    continuousOn_enteringRate_slice hf hφ x
  have hφx' : ContinuousOn
      (Function.uncurry fun s y ↦ partialSnd (Function.uncurry φ) (s, y))
      (Icc 0 T ×ˢ univ) := hφx.congr fun ⟨_, _⟩ _ ↦ rfl
  have hNt := (hasDerivAt_cumulFlow_time hT ht hF₀'.hasDerivAt hf hφ hφx'
    (fun s hs y ↦ (hφ_diff s hs y).hasDerivAt) hv).differentiableAt
  rw [cumulFlowZX_def, pde_N_zx_model_iff_pde_N_model hT hv hv_pos hz hfφ hNt,
    partialFst_cumulDemand hT hfφ ht]
  exact pde_cumulFlow_lemma hT ht hF₀' hf hφ hφx hφ_diff hv

/-- Completed trips at $t = \tau(z)$: $G(\tau(z)) = N(\tau(z), 0)$. -/
theorem completedTrips_travelTime_eq (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T z : ℝ) :
    completedTrips F₀ f φ v (travelTime v T z) = cumulFlowZX F₀ f φ v T z 0 := by
  rw [completedTrips_apply, cumulFlowZX_apply]

/-- Active trips at $t = \tau(z)$: $\lambda(\tau(z)) = F(\tau(z)) - G(\tau(z))$. -/
theorem activeTrips_travelTime_eq (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (T z : ℝ) :
    activeTrips F₀_inf F₀ f φ v (travelTime v T z) =
      totalEntering F₀_inf f (travelTime v T z) - completedTrips F₀ f φ v (travelTime v T z) :=
  activeTrips_apply F₀_inf F₀ f φ v (travelTime v T z)

/-- NFD speed closure in $(z, x)$ coordinates for $z \in (0, z(T))$:
$v(\tau(z)) = V(\lambda(\tau(z)) / L)$. -/
theorem speed_travelTime_eq {V : ℝ → ℝ} {L F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {v : ℝ → ℝ} {T z : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hz : z ∈ Ioo 0 (networkTravelDist v T))
    (hNFD : IsNFDClosed V L F₀_inf F₀ f φ v (Ioo 0 T)) :
    v (travelTime v T z) = V (activeTrips F₀_inf F₀ f φ v (travelTime v T z) / L) :=
  hNFD (travelTime v T z) (travelTime_mem_Ioo hT hv hv_pos hz)

/-- Bidirectional equivalence between the $(z, x)$ $K$-model PDE and the $(z, x)$ $N$-model PDE
for $K_{\mathrm{zx}}(y, w) = F(\tau(y)) - N_{\mathrm{zx}}(y, w)$. -/
theorem pde_K_zx_model_iff_pde_N_zx_model {F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {N_zx K_zx : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T z x : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z ∈ Ioo 0 (networkTravelDist v T)) (hf : ContinuousOn f (Icc 0 T))
    (hfφ : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T))
    (hKN : ∀ y w, K_zx y w = totalEntering F₀_inf f (travelTime v T y) - N_zx y w)
    (hNz : DifferentiableAt ℝ (fun y ↦ N_zx y x) z)
    (hNx : DifferentiableAt ℝ (N_zx z) x) :
    (partialFst (Function.uncurry K_zx) (z, x) -
        partialSnd (Function.uncurry K_zx) (z, x) =
      partialFst (Function.uncurry fun y w ↦
        totalEntering F₀_inf f (travelTime v T y) -
          cumulDemand F₀ f φ (travelTime v T y) w) (z, x)) ↔
    (partialFst (Function.uncurry N_zx) (z, x) -
        partialSnd (Function.uncurry N_zx) (z, x) =
      partialFst (Function.uncurry fun y w ↦
        cumulDemand F₀ f φ (travelTime v T y) w) (z, x)) := by
  have ht : travelTime v T z ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hz
  have hFtot_d : HasDerivAt (fun y ↦ totalEntering F₀_inf f (travelTime v T y))
      (f (travelTime v T z) * (v (travelTime v T z))⁻¹) z :=
    (hasDerivAt_totalEntering (F₀_inf := F₀_inf) (f := f) hT hf ht).comp z
      (hasDerivAt_travelTime hT hv hv_pos hz)
  have hFdem : DifferentiableAt ℝ (fun y ↦ cumulDemand F₀ f φ (travelTime v T y) x) z :=
    ((hasDerivAt_cumulDemand (F₀ := F₀) hT hfφ ht).comp z
      (hasDerivAt_travelTime hT hv hv_pos hz)).differentiableAt
  rw [partialFst_sub_fn (fun y ↦ hKN y x) hFtot_d hNz, partialSnd_sub_fn (hKN z) hNx,
    partialFst_sub_fn (K := fun y w ↦ totalEntering F₀_inf f (travelTime v T y) -
      cumulDemand F₀ f φ (travelTime v T y) w) (fun _ ↦ rfl) hFtot_d hFdem]
  constructor <;> intro h <;> linarith

/-- Repaired $K$-model PDE in $(z, x)$ coordinates for $z \in (0, z(T))$:
$\partial_z K(\tau(z), x) - \partial_x K(\tau(z), x) =
\partial_z [F(\tau(z)) - F(\tau(z), x)]$. -/
theorem pde_K_zx_model {F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T z x : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hz : z ∈ Ioo 0 (networkTravelDist v T))
    (hF₀ : DifferentiableAt ℝ F₀ (x + z)) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφx : ContinuousOn (partialSnd (Function.uncurry φ)) (Icc 0 T ×ˢ univ))
    (hφ_diff : ∀ s ∈ Icc 0 T, ∀ y : ℝ, DifferentiableAt ℝ (φ s) y) :
    partialFst (Function.uncurry (remTripsZX F₀_inf F₀ f φ v T)) (z, x) -
      partialSnd (Function.uncurry (remTripsZX F₀_inf F₀ f φ v T)) (z, x) =
      partialFst (Function.uncurry fun y w ↦
        totalEntering F₀_inf f (travelTime v T y) -
          cumulDemand F₀ f φ (travelTime v T y) w) (z, x) := by
  have ht : travelTime v T z ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hz
  have hF₀' : DifferentiableAt ℝ F₀ (x + networkTravelDist v (travelTime v T z)) := by
    rwa [networkTravelDist_travelTime_eq hT hv hv_pos (Ioo_subset_Icc_self hz)]
  have hfφ : ContinuousOn (fun s ↦ enteringRate f φ s x) (Icc 0 T) :=
    continuousOn_enteringRate_slice hf hφ x
  have hφx' : ContinuousOn
      (Function.uncurry fun s y ↦ partialSnd (Function.uncurry φ) (s, y))
      (Icc 0 T ×ˢ univ) := hφx.congr fun ⟨_, _⟩ _ ↦ rfl
  have hφ_deriv : ∀ s ∈ Icc 0 T, ∀ y : ℝ,
      HasDerivAt (φ s) (partialSnd (Function.uncurry φ) (s, y)) y :=
    fun s hs y ↦ (hφ_diff s hs y).hasDerivAt
  have hNt :=
    (hasDerivAt_cumulFlow_time hT ht hF₀'.hasDerivAt hf hφ hφx' hφ_deriv hv).differentiableAt
  have hNz : DifferentiableAt ℝ (fun y ↦ cumulFlowZX F₀ f φ v T y x) z := by
    rw [cumulFlowZX_def]
    exact (hNt.hasDerivAt.comp z (hasDerivAt_travelTime hT hv hv_pos hz)).differentiableAt
  have hNx : DifferentiableAt ℝ (cumulFlowZX F₀ f φ v T z) x := by
    rw [cumulFlowZX_def]
    exact (hasDerivAt_cumulFlow_space hT (Ioo_subset_Icc_self ht) hF₀'.hasDerivAt hf hφ hφx'
      hφ_deriv hv).differentiableAt
  exact (pde_K_zx_model_iff_pde_N_zx_model hT hv hv_pos hz hf hfφ
    (remTripsZX_eq_sub F₀_inf F₀ f φ v T) hNz hNx).mpr
    (pde_N_zx_model hT hv hv_pos hz hF₀ hf hφ hφx hφ_diff)

end ZXCoordinates

/-! ### 2. Characteristic Trip Distance Coordinates: $(t, \theta)$ Models -/

section TThetaCoordinates

@[simp] theorem charDist_sub_networkTravelDist (v : ℝ → ℝ) (t x : ℝ) :
    charDist v t x - networkTravelDist v t = x := by
  rw [charDist_apply, add_sub_cancel_right]

@[simp] theorem charDist_of_sub_networkTravelDist (v : ℝ → ℝ) (t θ : ℝ) :
    charDist v t (θ - networkTravelDist v t) = θ := by
  rw [charDist_apply, sub_add_cancel]

/-- Cumulative flow $N(t, \theta - z(t))$ in the $(t, \theta)$ coordinate system. -/
def cumulFlowTTheta (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  cumulFlow F₀ f φ v t (θ - networkTravelDist v t)

theorem cumulFlowTTheta_def (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    cumulFlowTTheta F₀ f φ v = fun t θ ↦ cumulFlow F₀ f φ v t (θ - networkTravelDist v t) := by
  rfl

@[simp] theorem cumulFlowTTheta_apply (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t θ : ℝ) :
    cumulFlowTTheta F₀ f φ v t θ = cumulFlow F₀ f φ v t (θ - networkTravelDist v t) := by rfl

/-- Active trips $K(t, \theta - z(t))$ in the $(t, \theta)$ coordinate system. -/
def remTripsTTheta (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  remTrips F₀_inf F₀ f φ v t (θ - networkTravelDist v t)

theorem remTripsTTheta_def (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) :
    remTripsTTheta F₀_inf F₀ f φ v =
      fun t θ ↦ remTrips F₀_inf F₀ f φ v t (θ - networkTravelDist v t) := by rfl

@[simp] theorem remTripsTTheta_apply (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (t θ : ℝ) :
    remTripsTTheta F₀_inf F₀ f φ v t θ = remTrips F₀_inf F₀ f φ v t (θ - networkTravelDist v t) :=
  by rfl

/-- Complement relation $K(t, \theta - z(t)) = F(t) - N(t, \theta - z(t))$ in $(t, \theta)$
coordinates. -/
theorem remTripsTTheta_eq_sub (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t θ : ℝ) :
    remTripsTTheta F₀_inf F₀ f φ v t θ =
      totalEntering F₀_inf f t - cumulFlowTTheta F₀ f φ v t θ := by
  rw [remTripsTTheta_apply, cumulFlowTTheta_apply, remTrips_apply]

/-- Completed trips in $(t, \theta)$ coordinates: $G(t) = N(t, 0) = N_{t\theta}(t, z(t))$. -/
theorem completedTrips_eq_cumulFlowTTheta (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    completedTrips F₀ f φ v t = cumulFlowTTheta F₀ f φ v t (networkTravelDist v t) := by
  rw [completedTrips_apply, cumulFlowTTheta_apply, sub_self]

/-- Integral representation of cumulative flow in $(t, \theta)$ coordinates:
$N(t, \theta - z(t)) = F_0(\theta) + \int_0^t f(s, \theta - z(s))\,\mathrm{d}s$. -/
theorem cumulFlowTTheta_eq_integral (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t θ : ℝ) :
    cumulFlowTTheta F₀ f φ v t θ =
      F₀ θ + ∫ s in (0 : ℝ)..t, enteringRate f φ s (θ - networkTravelDist v s) := by
  rw [cumulFlowTTheta_apply, cumulFlow_apply, sub_add_cancel]

/-- Time derivative of `cumulFlowTTheta` along a fixed characteristic $\theta$ at $t \in (0, T)$,
proved directly from the integral formula via the fundamental theorem of calculus. -/
theorem hasDerivAt_cumulFlowTTheta_time {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t θ : ℝ} (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T)) :
    HasDerivAt (fun s ↦ cumulFlowTTheta F₀ f φ v s θ)
      (enteringRate f φ t (θ - networkTravelDist v t)) t := by
  have heq : (fun s ↦ cumulFlowTTheta F₀ f φ v s θ) =
      fun s ↦ F₀ θ +
        networkTravelDist (fun u ↦ enteringRate f φ u (θ - networkTravelDist v u)) s :=
    funext fun s ↦ by rw [cumulFlowTTheta_eq_integral, networkTravelDist_apply]
  rw [heq]
  exact (hasDerivAt_networkTravelDist hT
    (continuousOn_enteringRate_charDist hT hf hφ hv θ) ht).const_add (F₀ θ)

/-- The $N$-model partial differential equation in $(t, \theta)$ coordinates:
$\partial_t [N(t, \theta - z(t))] = f(t, \theta - z(t))$ for $t \in (0, T)$. -/
theorem pde_N_t_theta_model {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T t θ : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T)) :
    partialFst (Function.uncurry (cumulFlowTTheta F₀ f φ v)) (t, θ) =
      enteringRate f φ t (θ - networkTravelDist v t) := by
  rw [partialFst_def]
  exact (hasDerivAt_cumulFlowTTheta_time hT ht hf hφ hv).deriv

/-- Bidirectional equivalence between the $(t, \theta)$ $N$-model PDE and the $(t, x)$ transport
PDE at $x = \theta - z(t)$ for any planar $C^1$ surface $N$ on $(0, T) \times \mathbb{R}$. -/
theorem pde_N_t_theta_iff_pde_N_model {f : ℝ → ℝ} {φ N : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T t θ : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T)
    (hN : ContDiffOn ℝ 1 (Function.uncurry N) (Ioo 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T)) :
    (partialFst (Function.uncurry fun s θ' ↦ N s (θ' - networkTravelDist v s)) (t, θ) =
      enteringRate f φ t (θ - networkTravelDist v t)) ↔
    (partialFst (Function.uncurry N) (t, θ - networkTravelDist v t) -
        v t * partialSnd (Function.uncurry N) (t, θ - networkTravelDist v t) =
      enteringRate f φ t (θ - networkTravelDist v t)) := by
  have hy : HasDerivAt (fun s ↦ θ - networkTravelDist v s) (-v t) t :=
    ((hasDerivAt_const t θ).sub (hasDerivAt_networkTravelDist hT hv ht)).congr_deriv (zero_sub _)
  have hd : HasDerivAt (fun s ↦ N s (θ - networkTravelDist v s))
      (partialFst (Function.uncurry N) (t, θ - networkTravelDist v t) +
        partialSnd (Function.uncurry N) (t, θ - networkTravelDist v t) * (-v t)) t :=
    hasDerivAt_comp_graph_real (isOpen_Ioo.prod isOpen_univ) hN ⟨ht, trivial⟩ hy
  rw [partialFst_def]; dsimp only [Function.uncurry]; rw [hd.deriv, sub_eq_add_neg]; ring_nf

/-- Bidirectional equivalence between the $(t, \theta)$ $K$-model PDE and the $(t, \theta)$
$N$-model PDE for $K_{t\theta}(s, \theta') = F(s) - N_{t\theta}(s, \theta')$. -/
theorem pde_K_t_theta_iff_pde_N_t_theta {F₀_inf : ℝ} {f : ℝ → ℝ} {φ N_tθ K_tθ : ℝ → ℝ → ℝ}
    {v : ℝ → ℝ} {T t θ : ℝ} (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T) (hf : ContinuousOn f (Icc 0 T))
    (hKN : ∀ s θ', K_tθ s θ' = totalEntering F₀_inf f s - N_tθ s θ')
    (hNt : DifferentiableAt ℝ (fun s ↦ N_tθ s θ) t) :
    (partialFst (Function.uncurry K_tθ) (t, θ) =
      f t - enteringRate f φ t (θ - networkTravelDist v t)) ↔
    (partialFst (Function.uncurry N_tθ) (t, θ) =
      enteringRate f φ t (θ - networkTravelDist v t)) := by
  rw [partialFst_complement hT ht hf hKN hNt]
  constructor <;> intro h <;> linarith

/-- The $K$-model partial differential equation in $(t, \theta)$ coordinates:
$\partial_t [K(t, \theta - z(t))] = f(t) - f(t, \theta - z(t))$ for $t \in (0, T)$. -/
theorem pde_K_t_theta_model {F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T t θ : ℝ} (hT : 0 ≤ T) (ht : t ∈ Ioo 0 T) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn v (Icc 0 T)) :
    partialFst (Function.uncurry (remTripsTTheta F₀_inf F₀ f φ v)) (t, θ) =
      f t - enteringRate f φ t (θ - networkTravelDist v t) := by
  have hNt :=
    (hasDerivAt_cumulFlowTTheta_time (F₀ := F₀) (θ := θ) hT ht hf hφ hv).differentiableAt
  exact (pde_K_t_theta_iff_pde_N_t_theta hT ht hf
    (remTripsTTheta_eq_sub F₀_inf F₀ f φ v) hNt).mpr (pde_N_t_theta_model hT ht hf hφ hv)

end TThetaCoordinates

/-! ### 3. Characteristic Trip Distance Coordinates: $(x, \theta)$ Models -/

section XThetaCoordinates

/-- Cumulative flow $N(\tau(\theta - x), x)$ in the $(x, \theta)$ coordinate system. -/
def cumulFlowXTheta (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T x θ : ℝ) : ℝ :=
  cumulFlow F₀ f φ v (travelTime v T (θ - x)) x

theorem cumulFlowXTheta_def (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T : ℝ) :
    cumulFlowXTheta F₀ f φ v T = fun x θ ↦ cumulFlow F₀ f φ v (travelTime v T (θ - x)) x := by rfl

@[simp] theorem cumulFlowXTheta_apply (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T x θ : ℝ) :
    cumulFlowXTheta F₀ f φ v T x θ = cumulFlow F₀ f φ v (travelTime v T (θ - x)) x := by rfl

/-- Active trips $K(\tau(\theta - x), x)$ in the $(x, \theta)$ coordinate system. -/
def remTripsXTheta (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T x θ : ℝ) : ℝ :=
  remTrips F₀_inf F₀ f φ v (travelTime v T (θ - x)) x

theorem remTripsXTheta_def (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T : ℝ) :
    remTripsXTheta F₀_inf F₀ f φ v T =
      fun x θ ↦ remTrips F₀_inf F₀ f φ v (travelTime v T (θ - x)) x := by rfl

@[simp] theorem remTripsXTheta_apply (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (T x θ : ℝ) :
    remTripsXTheta F₀_inf F₀ f φ v T x θ =
      remTrips F₀_inf F₀ f φ v (travelTime v T (θ - x)) x := by rfl

/-- Complement relation $K(\tau(\theta - x), x) = F(\tau(\theta - x)) - N(\tau(\theta - x), x)$ in
$(x, \theta)$ coordinates. -/
theorem remTripsXTheta_eq_sub (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (T x θ : ℝ) :
    remTripsXTheta F₀_inf F₀ f φ v T x θ =
      totalEntering F₀_inf f (travelTime v T (θ - x)) - cumulFlowXTheta F₀ f φ v T x θ := by
  rw [remTripsXTheta_apply, cumulFlowXTheta_apply, remTrips_apply]

/-- Integral representation of cumulative flow in $(x, \theta)$ coordinates for
$\theta - x \in [0, z(T)]$:
$N(\tau(\theta - x), x) = F_0(\theta) +
\int_0^{\theta - x} \frac{f(\tau(y), \theta - y)}{v(\tau(y))}\,\mathrm{d}y$. -/
theorem cumulFlowXTheta_eq_integral (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) {v : ℝ → ℝ} {T x θ : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hθx : θ - x ∈ Icc 0 (networkTravelDist v T)) :
    cumulFlowXTheta F₀ f φ v T x θ =
      F₀ θ +
        ∫ y in (0 : ℝ)..(θ - x),
          enteringRate f φ (travelTime v T y) (θ - y) / v (travelTime v T y) := by
  simpa [cumulFlowXTheta_apply, cumulFlowZX_apply, add_sub_cancel] using
    cumulFlowZX_eq_integral F₀ f φ hT hv hv_pos hθx (x := x)

/-- Spatial derivative of `cumulFlowXTheta` holding $\theta$ fixed for $\theta - x \in (0, z(T))$:
$\partial_x [N(\tau(\theta - x), x)] = -f(\tau(\theta - x), x) / v(\tau(\theta - x))$. -/
theorem hasDerivAt_cumulFlowXTheta_space {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T x θ : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hθx : θ - x ∈ Ioo 0 (networkTravelDist v T))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) :
    HasDerivAt (fun w ↦ cumulFlowXTheta F₀ f φ v T w θ)
      (-enteringRate f φ (travelTime v T (θ - x)) x / v (travelTime v T (θ - x))) x := by
  have ht : travelTime v T (θ - x) ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hθx
  have hcomp := (hasDerivAt_cumulFlowTTheta_time (F₀ := F₀) (θ := θ) hT ht hf hφ hv).comp x
    (hasDerivAt_travelTime_sub hT hv hv_pos hθx)
  have hnhds : {w : ℝ | θ - w ∈ Ioo 0 (networkTravelDist v T)} ∈ 𝓝 x :=
    (isOpen_Ioo.preimage (continuous_const.sub continuous_id)).mem_nhds hθx
  have hev : (fun w ↦ cumulFlowXTheta F₀ f φ v T w θ) =ᶠ[𝓝 x]
      fun w ↦ cumulFlowTTheta F₀ f φ v (travelTime v T (θ - w)) θ := by
    filter_upwards [hnhds] with w hw
    rw [cumulFlowXTheta_apply, cumulFlowTTheta_apply,
      networkTravelDist_travelTime_eq hT hv hv_pos (Ioo_subset_Icc_self hw), sub_sub_cancel]
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [networkTravelDist_travelTime_eq hT hv hv_pos (Ioo_subset_Icc_self hθx), sub_sub_cancel]
  ring

/-- The $N$-model PDE in $(x, \theta)$ coordinates for $\theta - x \in (0, z(T))$:
$\partial_x [N(\tau(\theta - x), x)] = -f(\tau(\theta - x), x) / v(\tau(\theta - x))$. -/
theorem pde_N_x_theta_model {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T x θ : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hθx : θ - x ∈ Ioo 0 (networkTravelDist v T)) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) :
    partialFst (Function.uncurry (cumulFlowXTheta F₀ f φ v T)) (x, θ) =
      -enteringRate f φ (travelTime v T (θ - x)) x / v (travelTime v T (θ - x)) := by
  rw [partialFst_def]
  exact (hasDerivAt_cumulFlowXTheta_space hT hv hv_pos hθx hf hφ).deriv

/-- Completed trips in $(x, \theta)$ coordinates along $x = 0$:
$G(\tau(\theta)) = N_{x\theta}(0, \theta)$. -/
theorem completedTrips_travelTime_eq_cumulFlowXTheta (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (T θ : ℝ) :
    completedTrips F₀ f φ v (travelTime v T θ) = cumulFlowXTheta F₀ f φ v T 0 θ := by
  rw [completedTrips_apply, cumulFlowXTheta_apply, sub_zero]

/-- Bidirectional equivalence between the $(x, \theta)$ $N$-model PDE and the $(t, x)$ transport
PDE at $t = \tau(\theta - x)$ for any planar $C^1$ surface $N$ on $(0, T) \times \mathbb{R}$. -/
theorem pde_N_x_theta_iff_pde_N_model {f : ℝ → ℝ} {φ N : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T x θ : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hθx : θ - x ∈ Ioo 0 (networkTravelDist v T))
    (hN : ContDiffOn ℝ 1 (Function.uncurry N) (Ioo 0 T ×ˢ univ)) :
    (partialFst (Function.uncurry fun w θ' ↦ N (travelTime v T (θ' - w)) w) (x, θ) =
      -enteringRate f φ (travelTime v T (θ - x)) x / v (travelTime v T (θ - x))) ↔
    (partialFst (Function.uncurry N) (travelTime v T (θ - x), x) -
        v (travelTime v T (θ - x)) *
          partialSnd (Function.uncurry N) (travelTime v T (θ - x), x) =
      enteringRate f φ (travelTime v T (θ - x)) x) := by
  have ht : travelTime v T (θ - x) ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hθx
  have hv_ne : v (travelTime v T (θ - x)) ≠ 0 := (hv_pos _ ht).ne'
  have hd : HasDerivAt (fun w ↦ N (travelTime v T (θ - w)) w)
      (-(v (travelTime v T (θ - x)))⁻¹ •
          partialFst (Function.uncurry N) (travelTime v T (θ - x), x) +
        (1 : ℝ) • partialSnd (Function.uncurry N) (travelTime v T (θ - x), x)) x :=
    hasDerivAt_comp_curve (isOpen_Ioo.prod isOpen_univ) hN ⟨ht, trivial⟩
      (hasDerivAt_travelTime_sub hT hv hv_pos hθx) (hasDerivAt_id x)
  rw [partialFst_def]; dsimp only [Function.uncurry]; rw [hd.deriv]
  simp only [smul_eq_mul, one_mul, neg_mul]
  field_simp [hv_ne]
  constructor <;> intro h <;> linarith

/-- Bidirectional equivalence between the $(x, \theta)$ $K$-model PDE and the $(x, \theta)$
$N$-model PDE for $K_{x\theta}(w, \theta') = F(\tau(\theta' - w)) - N_{x\theta}(w, \theta')$. -/
theorem pde_K_x_theta_iff_pde_N_x_theta {F₀_inf : ℝ} {f : ℝ → ℝ} {φ N_xθ K_xθ : ℝ → ℝ → ℝ}
    {v : ℝ → ℝ} {T x θ : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hθx : θ - x ∈ Ioo 0 (networkTravelDist v T))
    (hf : ContinuousOn f (Icc 0 T))
    (hKN : ∀ w θ', K_xθ w θ' = totalEntering F₀_inf f (travelTime v T (θ' - w)) - N_xθ w θ')
    (hNx : DifferentiableAt ℝ (fun w ↦ N_xθ w θ) x) :
    (partialFst (Function.uncurry K_xθ) (x, θ) =
      -(f (travelTime v T (θ - x)) - enteringRate f φ (travelTime v T (θ - x)) x) /
        v (travelTime v T (θ - x))) ↔
    (partialFst (Function.uncurry N_xθ) (x, θ) =
      -enteringRate f φ (travelTime v T (θ - x)) x / v (travelTime v T (θ - x))) := by
  have ht : travelTime v T (θ - x) ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hθx
  have hv_ne : v (travelTime v T (θ - x)) ≠ 0 := (hv_pos _ ht).ne'
  have hF_d0 := (hasDerivAt_totalEntering (F₀_inf := F₀_inf) (f := f) hT hf ht).comp x
    (hasDerivAt_travelTime_sub hT hv hv_pos hθx)
  have hF_d : HasDerivAt (fun w ↦ totalEntering F₀_inf f (travelTime v T (θ - w)))
      (-f (travelTime v T (θ - x)) / v (travelTime v T (θ - x))) x :=
    hF_d0.congr_deriv (by ring)
  rw [partialFst_sub_fn (fun w ↦ hKN w θ) hF_d hNx]
  field_simp [hv_ne]
  constructor <;> intro h <;> linarith

/-- The $K$-model PDE in $(x, \theta)$ coordinates for $\theta - x \in (0, z(T))$:
$\partial_x [K(\tau(\theta - x), x)] =
-(f(\tau(\theta - x)) - f(\tau(\theta - x), x)) / v(\tau(\theta - x))$. -/
theorem pde_K_x_theta_model {F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T x θ : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hθx : θ - x ∈ Ioo 0 (networkTravelDist v T))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) :
    partialFst (Function.uncurry (remTripsXTheta F₀_inf F₀ f φ v T)) (x, θ) =
      -(f (travelTime v T (θ - x)) - enteringRate f φ (travelTime v T (θ - x)) x) /
        v (travelTime v T (θ - x)) := by
  have hNx :=
    (hasDerivAt_cumulFlowXTheta_space (F₀ := F₀) (θ := θ) hT hv hv_pos hθx hf hφ).differentiableAt
  exact (pde_K_x_theta_iff_pde_N_x_theta hT hv hv_pos hθx hf
    (remTripsXTheta_eq_sub F₀_inf F₀ f φ v T) hNx).mpr
    (pde_N_x_theta_model hT hv hv_pos hθx hf hφ)

end XThetaCoordinates

/-! ### 4. Characteristic Trip Distance Coordinates: $(z, \theta)$ Models -/

section ZThetaCoordinates

/-- Cumulative flow $N(\tau(z), \theta - z)$ in the $(z, \theta)$ coordinate system. -/
def cumulFlowZTheta (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T z θ : ℝ) : ℝ :=
  cumulFlow F₀ f φ v (travelTime v T z) (θ - z)

theorem cumulFlowZTheta_def (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T : ℝ) :
    cumulFlowZTheta F₀ f φ v T = fun z θ ↦ cumulFlow F₀ f φ v (travelTime v T z) (θ - z) := by rfl

@[simp] theorem cumulFlowZTheta_apply (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T z θ : ℝ) :
    cumulFlowZTheta F₀ f φ v T z θ = cumulFlow F₀ f φ v (travelTime v T z) (θ - z) := by rfl

/-- Active trips $K(\tau(z), \theta - z)$ in the $(z, \theta)$ coordinate system. -/
def remTripsZTheta (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T z θ : ℝ) : ℝ :=
  remTrips F₀_inf F₀ f φ v (travelTime v T z) (θ - z)

theorem remTripsZTheta_def (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (T : ℝ) :
    remTripsZTheta F₀_inf F₀ f φ v T =
      fun z θ ↦ remTrips F₀_inf F₀ f φ v (travelTime v T z) (θ - z) := by rfl

@[simp] theorem remTripsZTheta_apply (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (T z θ : ℝ) :
    remTripsZTheta F₀_inf F₀ f φ v T z θ =
      remTrips F₀_inf F₀ f φ v (travelTime v T z) (θ - z) := by rfl

/-- Complement relation $K(\tau(z), \theta - z) = F(\tau(z)) - N(\tau(z), \theta - z)$ in
$(z, \theta)$ coordinates. -/
theorem remTripsZTheta_eq_sub (F₀_inf : ℝ) (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (T z θ : ℝ) :
    remTripsZTheta F₀_inf F₀ f φ v T z θ =
      totalEntering F₀_inf f (travelTime v T z) - cumulFlowZTheta F₀ f φ v T z θ := by
  rw [remTripsZTheta_apply, cumulFlowZTheta_apply, remTrips_apply]

/-- Completed trips in $(z, \theta)$ coordinates along $\theta = z$:
$G(\tau(z)) = N(\tau(z), 0) = N_{z\theta}(z, z)$. -/
theorem completedTrips_travelTime_eq_cumulFlowZTheta (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
    (v : ℝ → ℝ) (T z : ℝ) :
    completedTrips F₀ f φ v (travelTime v T z) = cumulFlowZTheta F₀ f φ v T z z := by
  rw [completedTrips_apply, cumulFlowZTheta_apply, sub_self]

/-- Integral representation of cumulative flow in $(z, \theta)$ coordinates for $z \in [0, z(T)]$:
$N(\tau(z), \theta - z) = F_0(\theta) +
\int_0^z \frac{f(\tau(y), \theta - y)}{v(\tau(y))}\,\mathrm{d}y$. -/
theorem cumulFlowZTheta_eq_integral (F₀ f : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) {v : ℝ → ℝ} {T z θ : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z ∈ Icc 0 (networkTravelDist v T)) :
    cumulFlowZTheta F₀ f φ v T z θ =
      F₀ θ +
        ∫ y in (0 : ℝ)..z,
          enteringRate f φ (travelTime v T y) (θ - y) / v (travelTime v T y) := by
  simpa [cumulFlowZTheta_apply, cumulFlowZX_apply, sub_add_cancel] using
    cumulFlowZX_eq_integral F₀ f φ hT hv hv_pos hz (x := θ - z)

/-- Distance derivative of `cumulFlowZTheta` holding $\theta$ fixed at $z \in (0, z(T))$:
$\partial_z [N(\tau(z), \theta - z)] = f(\tau(z), \theta - z) / v(\tau(z))$. -/
theorem hasDerivAt_cumulFlowZTheta_dist {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T z θ : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hz : z ∈ Ioo 0 (networkTravelDist v T))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) :
    HasDerivAt (fun y ↦ cumulFlowZTheta F₀ f φ v T y θ)
      (enteringRate f φ (travelTime v T z) (θ - z) / v (travelTime v T z)) z := by
  have ht : travelTime v T z ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hz
  have hcomp := (hasDerivAt_cumulFlowTTheta_time (F₀ := F₀) (θ := θ) hT ht hf hφ hv).comp z
    (hasDerivAt_travelTime hT hv hv_pos hz)
  have hev : (fun y ↦ cumulFlowZTheta F₀ f φ v T y θ) =ᶠ[𝓝 z]
      fun y ↦ cumulFlowTTheta F₀ f φ v (travelTime v T y) θ := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    rw [cumulFlowZTheta_apply, cumulFlowTTheta_apply,
      networkTravelDist_travelTime_eq hT hv hv_pos (Ioo_subset_Icc_self hy)]
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [networkTravelDist_travelTime_eq hT hv hv_pos (Ioo_subset_Icc_self hz), div_eq_mul_inv]

/-- The $N$-model PDE in $(z, \theta)$ coordinates for $z \in (0, z(T))$:
$\partial_z [N(\tau(z), \theta - z)] = f(\tau(z), \theta - z) / v(\tau(z))$. -/
theorem pde_N_z_theta_model {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {T z θ : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hz : z ∈ Ioo 0 (networkTravelDist v T)) (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) :
    partialFst (Function.uncurry (cumulFlowZTheta F₀ f φ v T)) (z, θ) =
      enteringRate f φ (travelTime v T z) (θ - z) / v (travelTime v T z) := by
  rw [partialFst_def]
  exact (hasDerivAt_cumulFlowZTheta_dist hT hv hv_pos hz hf hφ).deriv

/-- Bidirectional equivalence between the $(z, \theta)$ $N$-model PDE and the $(t, x)$ transport
PDE at $(t, x) = (\tau(z), \theta - z)$ for any planar $C^1$ surface $N$ on
$(0, T) \times \mathbb{R}$. -/
theorem pde_N_z_theta_iff_pde_N_model {f : ℝ → ℝ} {φ N : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T z θ : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hz : z ∈ Ioo 0 (networkTravelDist v T))
    (hN : ContDiffOn ℝ 1 (Function.uncurry N) (Ioo 0 T ×ˢ univ)) :
    (partialFst (Function.uncurry fun y θ' ↦ N (travelTime v T y) (θ' - y)) (z, θ) =
      enteringRate f φ (travelTime v T z) (θ - z) / v (travelTime v T z)) ↔
    (partialFst (Function.uncurry N) (travelTime v T z, θ - z) -
        v (travelTime v T z) * partialSnd (Function.uncurry N) (travelTime v T z, θ - z) =
      enteringRate f φ (travelTime v T z) (θ - z)) := by
  have ht : travelTime v T z ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hz
  have hv_ne : v (travelTime v T z) ≠ 0 := (hv_pos _ ht).ne'
  have hsub_d : HasDerivAt (fun y ↦ θ - y) (-1) z :=
    ((hasDerivAt_const z θ).sub (hasDerivAt_id z)).congr_deriv (zero_sub _)
  have hd : HasDerivAt (fun y ↦ N (travelTime v T y) (θ - y))
      ((v (travelTime v T z))⁻¹ •
          partialFst (Function.uncurry N) (travelTime v T z, θ - z) +
        (-1 : ℝ) • partialSnd (Function.uncurry N) (travelTime v T z, θ - z)) z :=
    hasDerivAt_comp_curve (isOpen_Ioo.prod isOpen_univ) hN ⟨ht, trivial⟩
      (hasDerivAt_travelTime hT hv hv_pos hz) hsub_d
  rw [partialFst_def]; dsimp only [Function.uncurry]; rw [hd.deriv]
  simp only [smul_eq_mul, neg_one_mul]
  field_simp [hv_ne]
  constructor <;> intro h <;> linarith

/-- Bidirectional equivalence between the $(z, \theta)$ $K$-model PDE and the $(z, \theta)$
$N$-model PDE for $K_{z\theta}(y, \theta') = F(\tau(y)) - N_{z\theta}(y, \theta')$. -/
theorem pde_K_z_theta_iff_pde_N_z_theta {F₀_inf : ℝ} {f : ℝ → ℝ} {φ N_zθ K_zθ : ℝ → ℝ → ℝ}
    {v : ℝ → ℝ} {T z θ : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hz : z ∈ Ioo 0 (networkTravelDist v T))
    (hf : ContinuousOn f (Icc 0 T))
    (hKN : ∀ y θ', K_zθ y θ' = totalEntering F₀_inf f (travelTime v T y) - N_zθ y θ')
    (hNz : DifferentiableAt ℝ (fun y ↦ N_zθ y θ) z) :
    (partialFst (Function.uncurry K_zθ) (z, θ) =
      (f (travelTime v T z) - enteringRate f φ (travelTime v T z) (θ - z)) /
        v (travelTime v T z)) ↔
    (partialFst (Function.uncurry N_zθ) (z, θ) =
      enteringRate f φ (travelTime v T z) (θ - z) / v (travelTime v T z)) := by
  have ht : travelTime v T z ∈ Ioo 0 T := travelTime_mem_Ioo hT hv hv_pos hz
  have hF_d : HasDerivAt (fun y ↦ totalEntering F₀_inf f (travelTime v T y))
      (f (travelTime v T z) / v (travelTime v T z)) z :=
    ((hasDerivAt_totalEntering (F₀_inf := F₀_inf) (f := f) hT hf ht).comp z
      (hasDerivAt_travelTime hT hv hv_pos hz)).congr_deriv (div_eq_mul_inv _ _).symm
  rw [partialFst_sub_fn (fun y ↦ hKN y θ) hF_d hNz, sub_div]
  constructor <;> intro h <;> linarith

/-- The $K$-model PDE in $(z, \theta)$ coordinates for $z \in (0, z(T))$:
$\partial_z [K(\tau(z), \theta - z)] =
(f(\tau(z)) - f(\tau(z), \theta - z)) / v(\tau(z))$. -/
theorem pde_K_z_theta_model {F₀_inf : ℝ} {F₀ f : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {T z θ : ℝ} (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hz : z ∈ Ioo 0 (networkTravelDist v T))
    (hf : ContinuousOn f (Icc 0 T))
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ)) :
    partialFst (Function.uncurry (remTripsZTheta F₀_inf F₀ f φ v T)) (z, θ) =
      (f (travelTime v T z) - enteringRate f φ (travelTime v T z) (θ - z)) /
        v (travelTime v T z) := by
  have hNz :=
    (hasDerivAt_cumulFlowZTheta_dist (F₀ := F₀) (θ := θ) hT hv hv_pos hz hf hφ).differentiableAt
  exact (pde_K_z_theta_iff_pde_N_z_theta hT hv hv_pos hz hf
    (remTripsZTheta_eq_sub F₀_inf F₀ f φ v T) hNz).mpr (pde_N_z_theta_model hT hv hv_pos hz hf hφ)

end ZThetaCoordinates

end Papers.arxiv_2505_10014

end
