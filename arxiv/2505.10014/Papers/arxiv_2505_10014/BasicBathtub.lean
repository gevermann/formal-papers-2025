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

public import PaperLib.Analysis.Calculus.JumpCalculus
public import PaperLib.Analysis.Calculus.PlanarPartial
public import Papers.arxiv_2505_10014.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Basic Bathtub Model: Constant Trip Distances, FIFO, and LWR Comparison

This module formalizes Section 4.2 of `arXiv:2505.10014v1` under standard Lean axioms. When
entering trips have constant trip length $\tilde B > 0$ ($\phi(t, x) = H(x - \tilde B)$) and
initial remaining distances are bounded by $\tilde B$, we derive the piecewise closed-form
expressions for $N(t, x)$, $G(t)$, and $\lambda(t)$ in both $(t, x)$ and $(z, x)$ coordinates,
prove the homogeneous transport partial differential equations off the characteristic interface
$x + z(t) = \tilde B$, prove strict first-in-first-out (FIFO) ordering of remaining distances and
exit times, and formalize the comparison between the nonlocal basic bathtub model and the local
single-lane LWR Hamilton-Jacobi equation.

## Main declarations

* `basicBathtubPct`: Heaviside trip-distance distribution $H(x - \tilde B)$.
* `basicBathtub_cumulFlow_eq`, `basicBathtub_completedTrips_eq`, `basicBathtub_activeTrips_eq`,
  `basicBathtub_pde`, `basicBathtub_nModel_pde`: piecewise formulas and homogeneous transport PDE
  in $(t, x)$ coordinates.
* `basicBathtub_zx_cumulFlow_eq`, `basicBathtub_zx_completedTrips_eq`,
  `basicBathtub_zx_activeTrips_eq`, `basicBathtub_zx_speed_eq`, `basicBathtub_zx_pde`: piecewise
  formulas, speed closure, and unit-speed transport PDE in $(z, x)$ coordinates.
* `pointExitTime`, `remDistAt_pointExitTime`, `basicBathtub_fifo`, `basicBathtub_fifo_initial`:
  strict FIFO ordering of remaining distances and exit times under constant entering trip length.
* `lwrSpeed`, `IsLWRSolution`, `basicBathtub_isLWRSolution_of_uniform_density`,
  `exists_basicBathtub_not_isLWRSolution`: single-lane LWR Hamilton-Jacobi formulation and
  nonlocal-versus-local comparison with the basic bathtub model.

## Source correspondence

* `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`):
  * Section 4.2, lines 421–440 (Eq. 24, Eqs. 25a–25e, FIFO): `basicBathtubPct`,
    `basicBathtub_cumulFlow_eq`, `basicBathtub_completedTrips_eq`, `basicBathtub_activeTrips_eq`,
    `basicBathtub_pde`, `basicBathtub_nModel_pde`, `pointExitTime`, `basicBathtub_fifo`,
    `basicBathtub_fifo_initial`.
  * Section 4.2, lines 442–452 (Eqs. 26a–26b): `lwrSpeed`, `IsLWRSolution`,
    `basicBathtub_isLWRSolution_of_uniform_density`, `exists_basicBathtub_not_isLWRSolution`.
  * Section 4.2, lines 454–466 (Eqs. 27a–27e): `basicBathtub_zx_cumulFlow_eq`,
    `basicBathtub_zx_completedTrips_eq`, `basicBathtub_zx_activeTrips_eq`,
    `basicBathtub_zx_speed_eq`, `basicBathtub_zx_pde`.

## Formalization Notes

* In compiled Eqs. (25b)–(25d) (lines 433–435) and Eqs. (27b)–(27d) (lines 461–463) of
  `arXiv:2505.10014v1`, the source writes $\lambda(0) + F(\tau(\cdot))$ and
  $\lambda(t) = \lambda(0) + F(t) - G(t)$, treating $F(t)$ locally as $\int_0^t f(s)\,\mathrm{d}s$.
  Under the Section 2.1 definition $F(t) = F(0) + \int_0^t f(s)\,\mathrm{d}s$ (`totalEntering`),
  $F(t)$ already includes $F(0) = F_{0,\infty} = \lambda(0)$ (when $F_0(0) = 0$). Our formalized
  identities `basicBathtub_cumulFlow_eq`, `basicBathtub_completedTrips_eq`,
  `basicBathtub_zx_cumulFlow_eq`, and `basicBathtub_zx_completedTrips_eq` use
  `totalEntering F₀_inf f (travelTime v T (...))` without double-counting $\lambda(0)$, preserving
  $\lambda(t) = F(t) - G(t)$.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2505_10014

/-! ### 1. Constant-Distance Piecewise Formulas and Transport PDEs -/

section BasicBathtubModel

private theorem hasDerivAt_const_add_integral {g : ℝ → ℝ} {T t : ℝ} (c : ℝ)
    (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ c + ∫ u in (0 : ℝ)..s, g u) (g t) t := by
  have hT : 0 ≤ T := (lt_trans ht.1 ht.2).le
  simpa [networkTravelDist_def] using (hasDerivAt_networkTravelDist hT hg ht).const_add c

private theorem hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t :=
  (hf.mul hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (Pi.mul_apply f g s).symm)

private theorem hasDerivAt_fun_comp {g h : ℝ → ℝ} {g' h' t : ℝ}
    (hg : HasDerivAt g g' (h t)) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ g (h s)) (g' * h') t :=
  (hg.comp t hh).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem intervalIntegrable_of_eqOn_Ioc {g₁ g₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg₁ : IntervalIntegrable g₁ volume a b) (heq : EqOn g₁ g₂ (Ioc a b)) :
    IntervalIntegrable g₂ volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg₁ ⊢
  exact hg₁.congr_fun heq measurableSet_Ioc

private theorem integral_eq_of_eqOn_Ioc {g₁ g₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (heq : EqOn g₁ g₂ (Ioc a b)) :
    (∫ s in a..b, g₂ s) = ∫ s in a..b, g₁ s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc heq.symm

/-- Heaviside trip-distance distribution $\phi(x) = H(x - \tilde B)$ of the basic bathtub model
with constant entering trip distance `Btilde`. -/
def basicBathtubPct (Btilde x : ℝ) : ℝ :=
  heavisideStep (x - Btilde)

theorem basicBathtubPct_def (Btilde : ℝ) :
    basicBathtubPct Btilde = fun x ↦ heavisideStep (x - Btilde) := by rfl

@[simp]
theorem basicBathtubPct_apply (Btilde x : ℝ) :
    basicBathtubPct Btilde x = heavisideStep (x - Btilde) := by rfl

/-- Below $\tilde B$, `basicBathtubPct Btilde x` vanishes. -/
theorem basicBathtubPct_of_lt {Btilde x : ℝ} (hx : x < Btilde) :
    basicBathtubPct Btilde x = 0 :=
  heavisideStep_of_neg (sub_neg.mpr hx)

/-- At or above $\tilde B$, `basicBathtubPct Btilde x` equals $1$. -/
theorem basicBathtubPct_of_le {Btilde x : ℝ} (hx : Btilde ≤ x) :
    basicBathtubPct Btilde x = 1 :=
  heavisideStep_of_nonneg (sub_nonneg.mpr hx)

/-- Below or on the characteristic interface $x + z(t) \le \tilde B$, the cumulative flow in the
basic bathtub model propagates the initial demand: $N(t, x) = F_0(x + z(t))$. -/
theorem basicBathtub_cumulFlow_le {F₀ : ℝ → ℝ} {f v : ℝ → ℝ} {Btilde T t x : ℝ}
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (ht : t ∈ Icc 0 T) (hle : x + networkTravelDist v t ≤ Btilde) :
    cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t x = F₀ (x + networkTravelDist v t) := by
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have hz_mono := strictMonoOn_networkTravelDist hT hv hv_pos
  have heq :
      EqOn (fun _ : ℝ ↦ (0 : ℝ))
        (fun s ↦ enteringRate f (fun _ ↦ basicBathtubPct Btilde) s
          (x + networkTravelDist v t - networkTravelDist v s))
        (Ioc 0 t) := fun s hs ↦ by
    have hzs_pos : 0 < networkTravelDist v s := by
      simpa [networkTravelDist_zero] using
        hz_mono (left_mem_Icc.mpr hT) ⟨hs.1.le, le_trans hs.2 ht.2⟩ hs.1
    have hlt : x + networkTravelDist v t - networkTravelDist v s < Btilde := by linarith
    dsimp only; rw [enteringRate_apply, basicBathtubPct_of_lt hlt, mul_zero]
  rw [cumulFlow_apply, integral_eq_of_eqOn_Ioc ht.1 heq]; simp

/-- Above the characteristic interface $\tilde B < x + z(t)$ with $x \le \tilde B$, the cumulative
flow in the basic bathtub model equals $F(\tau(x + z(t) - \tilde B))$. -/
theorem basicBathtub_cumulFlow_gt {F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T t x : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (ht : t ∈ Icc 0 T) (hx : x ≤ Btilde) (hgt : Btilde < x + networkTravelDist v t) :
    cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t x =
      totalEntering F₀_inf f (travelTime v T (x + networkTravelDist v t - Btilde)) := by
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have hz_mono := strictMonoOn_networkTravelDist hT hv hv_pos
  have hτ_mono := strictMonoOn_travelTime hT hv hv_pos
  set w : ℝ := x + networkTravelDist v t - Btilde
  have hw_pos : 0 < w := sub_pos.mpr hgt
  have hw_le_zt : w ≤ networkTravelDist v t := by linarith
  have hzt_le_zT : networkTravelDist v t ≤ networkTravelDist v T :=
    hz_mono.monotoneOn ht (right_mem_Icc.mpr hT) ht.2
  have hw_mem : w ∈ Icc 0 (networkTravelDist v T) := ⟨hw_pos.le, le_trans hw_le_zt hzt_le_zT⟩
  set tstar : ℝ := travelTime v T w
  have htstar_mem : tstar ∈ Icc 0 T := travelTime_mem_Icc hT hv hv_pos hw_mem
  have hztstar : networkTravelDist v tstar = w :=
    networkTravelDist_travelTime_eq hT hv hv_pos hw_mem
  have htstar_le_t : tstar ≤ t := by
    have hle := hτ_mono.monotoneOn hw_mem ⟨le_trans hw_pos.le hw_le_zt, hzt_le_zT⟩ hw_le_zt
    rwa [travelTime_networkTravelDist_eq hT hv hv_pos ht] at hle
  have heq₁ :
      EqOn f
        (fun s ↦ enteringRate f (fun _ ↦ basicBathtubPct Btilde) s
          (x + networkTravelDist v t - networkTravelDist v s))
        (Ioc 0 tstar) := fun s hs ↦ by
    have hzs_le : networkTravelDist v s ≤ w := by
      rw [← hztstar]
      exact hz_mono.monotoneOn ⟨hs.1.le, le_trans hs.2 htstar_mem.2⟩ htstar_mem hs.2
    have hge : Btilde ≤ x + networkTravelDist v t - networkTravelDist v s := by
      have : 0 ≤ w - networkTravelDist v s := sub_nonneg.mpr hzs_le
      linarith
    dsimp only; rw [enteringRate_apply, basicBathtubPct_of_le hge, mul_one]
  have heq₂ :
      EqOn (fun _ : ℝ ↦ (0 : ℝ))
        (fun s ↦ enteringRate f (fun _ ↦ basicBathtubPct Btilde) s
          (x + networkTravelDist v t - networkTravelDist v s))
        (Ioc tstar t) := fun s hs ↦ by
    have hzs_gt : w < networkTravelDist v s := by
      rw [← hztstar]
      exact hz_mono htstar_mem ⟨le_trans htstar_mem.1 hs.1.le, le_trans hs.2 ht.2⟩ hs.1
    have hlt : x + networkTravelDist v t - networkTravelDist v s < Btilde := by linarith
    dsimp only; rw [enteringRate_apply, basicBathtubPct_of_lt hlt, mul_zero]
  have hf_int : IntervalIntegrable f volume 0 tstar :=
    (hf.mono (Icc_subset_Icc_right htstar_mem.2)).intervalIntegrable_of_Icc htstar_mem.1
  rw [cumulFlow_apply, hF₀_ge _ hgt.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_eqOn_Ioc htstar_mem.1 hf_int heq₁)
      (intervalIntegrable_of_eqOn_Ioc htstar_le_t intervalIntegrable_const heq₂),
    integral_eq_of_eqOn_Ioc htstar_mem.1 heq₁, integral_eq_of_eqOn_Ioc htstar_le_t heq₂]
  simp [totalEntering_apply, tstar, w]

/-- Piecewise closed-form cumulative flow in the basic bathtub model for $x \le \tilde B$:
$N(t, x) = F_0(x + z(t))$ when $x + z(t) \le \tilde B$, and
$N(t, x) = F(\tau(x + z(t) - \tilde B))$ when $x + z(t) > \tilde B$. -/
theorem basicBathtub_cumulFlow_eq {F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T t x : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (ht : t ∈ Icc 0 T) (hx : x ≤ Btilde) :
    cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t x =
      if x + networkTravelDist v t ≤ Btilde then F₀ (x + networkTravelDist v t)
      else totalEntering F₀_inf f (travelTime v T (x + networkTravelDist v t - Btilde)) := by
  split_ifs with hle
  · exact basicBathtub_cumulFlow_le hv hv_pos ht hle
  · exact basicBathtub_cumulFlow_gt hf hv hv_pos hF₀_ge ht hx (not_le.mp hle)

/-- For remaining distances $x \ge \tilde B$, all entered trips have remaining distance at most
`x`, so $N(t, x) = F(t)$. -/
theorem basicBathtub_cumulFlow_of_ge_tripDist {F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T t x : ℝ}
    (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (ht : t ∈ Icc 0 T) (hx : Btilde ≤ x) :
    cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t x = totalEntering F₀_inf f t := by
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have hz_mono := strictMonoOn_networkTravelDist hT hv hv_pos
  have hzt_nonneg : 0 ≤ networkTravelDist v t := by
    simpa [networkTravelDist_zero] using hz_mono.monotoneOn (left_mem_Icc.mpr hT) ht ht.1
  have heq :
      EqOn f
        (fun s ↦ enteringRate f (fun _ ↦ basicBathtubPct Btilde) s
          (x + networkTravelDist v t - networkTravelDist v s))
        (Ioc 0 t) := fun s hs ↦ by
    have hzs_le : networkTravelDist v s ≤ networkTravelDist v t :=
      hz_mono.monotoneOn ⟨hs.1.le, le_trans hs.2 ht.2⟩ ht hs.2
    dsimp only; rw [enteringRate_apply, basicBathtubPct_of_le (by linarith), mul_one]
  rw [cumulFlow_apply, hF₀_ge _ (by linarith), integral_eq_of_eqOn_Ioc ht.1 heq,
    totalEntering_apply]

/-- Piecewise closed-form completed trips in the basic bathtub model for $\tilde B > 0$:
$G(t) = F_0(z(t))$ when $z(t) \le \tilde B$, and $G(t) = F(\tau(z(t) - \tilde B))$ when
$z(t) > \tilde B$. -/
theorem basicBathtub_completedTrips_eq {F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T t : ℝ}
    (hB : 0 < Btilde) (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (ht : t ∈ Icc 0 T) :
    completedTrips F₀ f (fun _ ↦ basicBathtubPct Btilde) v t =
      if networkTravelDist v t ≤ Btilde then F₀ (networkTravelDist v t)
      else totalEntering F₀_inf f (travelTime v T (networkTravelDist v t - Btilde)) := by
  simpa [completedTrips_apply] using
    basicBathtub_cumulFlow_eq hf hv hv_pos hF₀_ge ht hB.le

/-- Piecewise closed-form active trips in the basic bathtub model:
$\lambda(t) = F(t) - G(t)$ without double-counting initial active trips. -/
theorem basicBathtub_activeTrips_eq {F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T t : ℝ}
    (hB : 0 < Btilde) (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (ht : t ∈ Icc 0 T) :
    activeTrips F₀_inf F₀ f (fun _ ↦ basicBathtubPct Btilde) v t =
      totalEntering F₀_inf f t -
        (if networkTravelDist v t ≤ Btilde then F₀ (networkTravelDist v t)
         else totalEntering F₀_inf f (travelTime v T (networkTravelDist v t - Btilde))) := by
  rw [activeTrips_apply, basicBathtub_completedTrips_eq hB hf hv hv_pos hF₀_ge ht]

private theorem hasDerivAt_shift_travel {g v : ℝ → ℝ} {T t x c g' : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) (ht : t ∈ Ioo 0 T)
    (hg : HasDerivAt g g' (x + networkTravelDist v t - c)) :
    HasDerivAt (fun s ↦ g (x + networkTravelDist v s - c)) (g' * v t) t ∧
      HasDerivAt (fun y ↦ g (y + networkTravelDist v t - c)) g' x := by
  have hz := hasDerivAt_networkTravelDist hT hv ht
  exact ⟨hasDerivAt_fun_comp hg ((hz.const_add x).sub_const c),
    (hg.comp_sub_const (x + networkTravelDist v t) c).comp_add_const x (networkTravelDist v t)⟩

/-- Homogeneous linear transport equation $\partial_t N(t, x) - v(t) \partial_x N(t, x) = 0$ (with
genuine partial differentiability in both coordinates) for the basic bathtub model on the smooth
locus $t \in (0, T)$, $x \in [0, \tilde B)$, and $x + z(t) \ne \tilde B$. -/
theorem basicBathtub_pde {F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T t x : ℝ}
    (hF₀_c1 : ContDiffOn ℝ 1 F₀ (Ioo 0 Btilde))
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (ht : t ∈ Ioo 0 T) (hx : x ∈ Ico 0 Btilde)
    (hne : x + networkTravelDist v t ≠ Btilde) :
    DifferentiableAt ℝ (fun s ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v s x) t ∧
      DifferentiableAt ℝ (fun y ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t y) x ∧
      partialFst (Function.uncurry (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v)) (t, x) -
        v t *
          partialSnd (Function.uncurry (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v))
            (t, x) = 0 := by
  have hT : 0 ≤ T := (lt_trans ht.1 ht.2).le
  have hz_mono := strictMonoOn_networkTravelDist hT hv hv_pos
  have hz_cont := (hasDerivAt_networkTravelDist hT hv ht).continuousAt
  have hzt_pos : 0 < networkTravelDist v t := by
    simpa [networkTravelDist_zero] using
      hz_mono (left_mem_Icc.mpr hT) (Ioo_subset_Icc_self ht) ht.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : x + networkTravelDist v t ∈ Ioo 0 Btilde := ⟨by linarith [hx.1], hlt⟩
    have hdF₀ : HasDerivAt F₀ (deriv F₀ (x + networkTravelDist v t))
        (x + networkTravelDist v t - 0) := by
      simpa using ((hF₀_c1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioo.mem_nhds hmem)).hasDerivAt
    obtain ⟨hdt₀, hdx₀⟩ := hasDerivAt_shift_travel hT hv ht hdF₀
    have hev_t :
        (fun s ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v s x) =ᶠ[𝓝 t]
          fun s ↦ F₀ (x + networkTravelDist v s - 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht,
        (hz_cont.const_add x).eventually (gt_mem_nhds hlt)] with s hs hs_lt
      simpa using basicBathtub_cumulFlow_le hv hv_pos (Ioo_subset_Icc_self hs) hs_lt.le
    have hev_x :
        (fun y ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t y) =ᶠ[𝓝 x]
          fun y ↦ F₀ (y + networkTravelDist v t - 0) := by
      filter_upwards [((continuous_id'.add continuous_const).continuousAt).eventually
        (gt_mem_nhds hlt)] with y hy_lt
      simpa using basicBathtub_cumulFlow_le hv hv_pos (Ioo_subset_Icc_self ht) hy_lt.le
    have hdt := hdt₀.congr_of_eventuallyEq hev_t
    have hdx := hdx₀.congr_of_eventuallyEq hev_x
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
    rw [partialFst_def, partialSnd_def]
    change deriv (fun s ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v s x) t -
      v t * deriv (fun y ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t y) x = 0
    rw [hdt.deriv, hdx.deriv]; ring
  · set w₀ : ℝ := x + networkTravelDist v t - Btilde
    have hzt_lt_zT := hz_mono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hT) ht.2
    have hw₀_mem : w₀ ∈ Ioo 0 (networkTravelDist v T) := ⟨sub_pos.mpr hgt, by linarith [hx.2]⟩
    have hdg := hasDerivAt_fun_comp
      (hasDerivAt_const_add_integral F₀_inf hf (travelTime_mem_Ioo hT hv hv_pos hw₀_mem))
      (hasDerivAt_travelTime hT hv hv_pos hw₀_mem)
    obtain ⟨hdt₀, hdx₀⟩ := hasDerivAt_shift_travel hT hv ht hdg
    have hev_t :
        (fun s ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v s x) =ᶠ[𝓝 t]
          fun s ↦ totalEntering F₀_inf f
            (travelTime v T (x + networkTravelDist v s - Btilde)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht,
        (hz_cont.const_add x).eventually (lt_mem_nhds hgt)] with s hs hs_gt
      exact basicBathtub_cumulFlow_gt hf hv hv_pos hF₀_ge (Ioo_subset_Icc_self hs) hx.2.le hs_gt
    have hev_x :
        (fun y ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t y) =ᶠ[𝓝 x]
          fun y ↦ totalEntering F₀_inf f
            (travelTime v T (y + networkTravelDist v t - Btilde)) := by
      filter_upwards [((continuous_id'.add continuous_const).continuousAt).eventually
        (lt_mem_nhds hgt), gt_mem_nhds hx.2] with y hy_gt hy_lt
      exact basicBathtub_cumulFlow_gt hf hv hv_pos hF₀_ge (Ioo_subset_Icc_self ht) hy_lt.le hy_gt
    have hdt := hdt₀.congr_of_eventuallyEq hev_t
    have hdx := hdx₀.congr_of_eventuallyEq hev_x
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
    rw [partialFst_def, partialSnd_def]
    change deriv (fun s ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v s x) t -
      v t * deriv (fun y ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t y) x = 0
    rw [hdt.deriv, hdx.deriv]; ring

/-- Closed NFD transport PDE
$\partial_t N(t, x) - V((F(t) - N(t, 0)) / L)\,\partial_x N(t, x) = 0$
for the basic bathtub model on the smooth locus $x \in [0, \tilde B)$, $x + z(t) \ne \tilde B$. -/
theorem basicBathtub_nModel_pde {V : ℝ → ℝ} {L F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T t x : ℝ}
    (hF₀_c1 : ContDiffOn ℝ 1 F₀ (Ioo 0 Btilde))
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (hnfd : IsNFDClosed V L F₀_inf F₀ f (fun _ ↦ basicBathtubPct Btilde) v (Ioo 0 T))
    (ht : t ∈ Ioo 0 T) (hx : x ∈ Ico 0 Btilde)
    (hne : x + networkTravelDist v t ≠ Btilde) :
    partialFst (Function.uncurry (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v)) (t, x) -
      V ((totalEntering F₀_inf f t -
          cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t 0) / L) *
        partialSnd (Function.uncurry (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v))
          (t, x) = 0 := by
  have hpde := (basicBathtub_pde hF₀_c1 hf hv hv_pos hF₀_ge ht hx hne).2.2
  have hv_eq : v t = V ((totalEntering F₀_inf f t -
      cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t 0) / L) := by
    simpa [activeTrips_apply, completedTrips_apply] using hnfd t ht
  rwa [hv_eq] at hpde

/-- Piecewise closed-form cumulative flow in $(z, x)$ coordinates for the basic bathtub model:
$N(\tau(z_0), x) = F_0(x + z_0)$ if $x + z_0 \le \tilde B$, and
$N(\tau(z_0), x) = F(\tau(x + z_0 - \tilde B))$ if $x + z_0 > \tilde B$. -/
theorem basicBathtub_zx_cumulFlow_eq {F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T z₀ x : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (hz : z₀ ∈ Icc 0 (networkTravelDist v T)) (hx : x ≤ Btilde) :
    cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v (travelTime v T z₀) x =
      if x + z₀ ≤ Btilde then F₀ (x + z₀)
      else totalEntering F₀_inf f (travelTime v T (x + z₀ - Btilde)) := by
  rw [basicBathtub_cumulFlow_eq hf hv hv_pos hF₀_ge (travelTime_mem_Icc hT hv hv_pos hz) hx,
    networkTravelDist_travelTime_eq hT hv hv_pos hz]

/-- Piecewise closed-form completed trips in $(z, x)$ coordinates for the basic bathtub model:
$G(\tau(z_0)) = F_0(z_0)$ if $z_0 \le \tilde B$, and
$G(\tau(z_0)) = F(\tau(z_0 - \tilde B))$ if $z_0 > \tilde B$. -/
theorem basicBathtub_zx_completedTrips_eq {F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T z₀ : ℝ}
    (hT : 0 ≤ T) (hB : 0 < Btilde) (hf : ContinuousOn f (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (hz : z₀ ∈ Icc 0 (networkTravelDist v T)) :
    completedTrips F₀ f (fun _ ↦ basicBathtubPct Btilde) v (travelTime v T z₀) =
      if z₀ ≤ Btilde then F₀ z₀
      else totalEntering F₀_inf f (travelTime v T (z₀ - Btilde)) := by
  simpa [completedTrips_apply] using
    basicBathtub_zx_cumulFlow_eq hT hf hv hv_pos hF₀_ge hz hB.le

/-- Piecewise closed-form active trips in $(z, x)$ coordinates for the basic bathtub model. -/
theorem basicBathtub_zx_activeTrips_eq {F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T z₀ : ℝ}
    (hT : 0 ≤ T) (hB : 0 < Btilde) (hf : ContinuousOn f (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (hz : z₀ ∈ Icc 0 (networkTravelDist v T)) :
    activeTrips F₀_inf F₀ f (fun _ ↦ basicBathtubPct Btilde) v (travelTime v T z₀) =
      totalEntering F₀_inf f (travelTime v T z₀) -
        (if z₀ ≤ Btilde then F₀ z₀
         else totalEntering F₀_inf f (travelTime v T (z₀ - Btilde))) := by
  rw [activeTrips_apply, basicBathtub_zx_completedTrips_eq hT hB hf hv hv_pos hF₀_ge hz]

/-- NFD speed closure evaluated in $(z, x)$ coordinates for $z_0 \in (0, z(T))$. -/
theorem basicBathtub_zx_speed_eq {V : ℝ → ℝ} {L F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T z₀ : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hnfd : IsNFDClosed V L F₀_inf F₀ f (fun _ ↦ basicBathtubPct Btilde) v (Ioo 0 T))
    (hz : z₀ ∈ Ioo 0 (networkTravelDist v T)) :
    v (travelTime v T z₀) =
      V (activeTrips F₀_inf F₀ f (fun _ ↦ basicBathtubPct Btilde) v (travelTime v T z₀) / L) :=
  hnfd (travelTime v T z₀) (travelTime_mem_Ioo hT hv hv_pos hz)

/-- Unit-speed transport equation $\partial_z N(\tau(z_0), x) - \partial_x N(\tau(z_0), x) = 0$
(with genuine partial differentiability in both coordinates) in $(z, x)$ coordinates on the smooth
locus $z_0 \in (0, z(T))$, $x \in [0, \tilde B)$, and $x + z_0 \ne \tilde B$. -/
theorem basicBathtub_zx_pde {F₀_inf : ℝ} {F₀ f v : ℝ → ℝ} {Btilde T z₀ x : ℝ}
    (hT : 0 ≤ T) (hF₀_c1 : ContDiffOn ℝ 1 F₀ (Ioo 0 Btilde))
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (hz : z₀ ∈ Ioo 0 (networkTravelDist v T)) (hx : x ∈ Ico 0 Btilde)
    (hne : x + z₀ ≠ Btilde) :
    let Nzx : ℝ × ℝ → ℝ := fun p ↦
      cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v (travelTime v T p.1) p.2
    DifferentiableAt ℝ (fun z' ↦ Nzx (z', x)) z₀ ∧
      DifferentiableAt ℝ (fun y ↦ Nzx (z₀, y)) x ∧
      partialFst Nzx (z₀, x) - partialSnd Nzx (z₀, x) = 0 := by
  intro Nzx
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : x + z₀ ∈ Ioo 0 Btilde := ⟨by linarith [hx.1, hz.1], hlt⟩
    have hdF₀ : HasDerivAt F₀ (deriv F₀ (x + z₀)) (x + z₀) :=
      ((hF₀_c1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioo.mem_nhds hmem)).hasDerivAt
    have hev_z : (fun z' ↦ Nzx (z', x)) =ᶠ[𝓝 z₀] fun z' ↦ F₀ (x + z') := by
      filter_upwards [isOpen_Ioo.mem_nhds hz,
        ((continuous_const.add continuous_id').continuousAt).eventually
          (gt_mem_nhds hlt)] with z' hz' hz'_lt
      have hz'_cc := Ioo_subset_Icc_self hz'
      have hzt := networkTravelDist_travelTime_eq hT hv hv_pos hz'_cc
      dsimp only [Nzx]
      rw [basicBathtub_cumulFlow_le hv hv_pos (travelTime_mem_Icc hT hv hv_pos hz'_cc)
        (by rw [hzt]; exact hz'_lt.le), hzt]
    have hev_x : (fun y ↦ Nzx (z₀, y)) =ᶠ[𝓝 x] fun y ↦ F₀ (y + z₀) := by
      filter_upwards [((continuous_id'.add continuous_const).continuousAt).eventually
        (gt_mem_nhds hlt)] with y hy_lt
      have hz_cc := Ioo_subset_Icc_self hz
      have hzt := networkTravelDist_travelTime_eq hT hv hv_pos hz_cc
      dsimp only [Nzx]
      rw [basicBathtub_cumulFlow_le hv hv_pos (travelTime_mem_Icc hT hv hv_pos hz_cc)
        (by rw [hzt]; exact hy_lt.le), hzt]
    have hdz := (hdF₀.comp_const_add x z₀).congr_of_eventuallyEq hev_z
    have hdx := (hdF₀.comp_add_const x z₀).congr_of_eventuallyEq hev_x
    refine ⟨hdz.differentiableAt, hdx.differentiableAt, ?_⟩
    rw [partialFst_def, partialSnd_def]
    change deriv (fun z' ↦ Nzx (z', x)) z₀ - deriv (fun y ↦ Nzx (z₀, y)) x = 0
    rw [hdz.deriv, hdx.deriv, sub_self]
  · set w₀ : ℝ := x + z₀ - Btilde
    have hw₀_mem : w₀ ∈ Ioo 0 (networkTravelDist v T) :=
      ⟨sub_pos.mpr hgt, by linarith [hx.2, hz.2]⟩
    have hdg := hasDerivAt_fun_comp
      (hasDerivAt_const_add_integral F₀_inf hf (travelTime_mem_Ioo hT hv hv_pos hw₀_mem))
      (hasDerivAt_travelTime hT hv hv_pos hw₀_mem)
    have hev_z :
        (fun z' ↦ Nzx (z', x)) =ᶠ[𝓝 z₀]
          fun z' ↦ totalEntering F₀_inf f (travelTime v T (x + z' - Btilde)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz,
        ((continuous_const.add continuous_id').continuousAt).eventually
          (lt_mem_nhds hgt)] with z' hz' hz'_gt
      have hz'_cc := Ioo_subset_Icc_self hz'
      have hzt := networkTravelDist_travelTime_eq hT hv hv_pos hz'_cc
      dsimp only [Nzx]
      rw [basicBathtub_cumulFlow_gt hf hv hv_pos hF₀_ge (travelTime_mem_Icc hT hv hv_pos hz'_cc)
        hx.2.le (by rw [hzt]; exact hz'_gt), hzt]
    have hev_x :
        (fun y ↦ Nzx (z₀, y)) =ᶠ[𝓝 x]
          fun y ↦ totalEntering F₀_inf f (travelTime v T (y + z₀ - Btilde)) := by
      filter_upwards [((continuous_id'.add continuous_const).continuousAt).eventually
        (lt_mem_nhds hgt), gt_mem_nhds hx.2] with y hy_gt hy_B
      have hz_cc := Ioo_subset_Icc_self hz
      have hzt := networkTravelDist_travelTime_eq hT hv hv_pos hz_cc
      dsimp only [Nzx]
      rw [basicBathtub_cumulFlow_gt hf hv hv_pos hF₀_ge (travelTime_mem_Icc hT hv hv_pos hz_cc)
        hy_B.le (by rw [hzt]; exact hy_gt), hzt]
    have hdz := ((hdg.comp_sub_const (x + z₀) Btilde).comp_const_add x z₀).congr_of_eventuallyEq
      hev_z
    have hdx := ((hdg.comp_sub_const (x + z₀) Btilde).comp_add_const x z₀).congr_of_eventuallyEq
      hev_x
    refine ⟨hdz.differentiableAt, hdx.differentiableAt, ?_⟩
    rw [partialFst_def, partialSnd_def]
    change deriv (fun z' ↦ Nzx (z', x)) z₀ - deriv (fun y ↦ Nzx (z₀, y)) x = 0
    rw [hdz.deriv, hdx.deriv, sub_self]

/-! ### 2. First-In-First-Out (FIFO) Property in the Basic Bathtub Model -/

/-- Exit time $\tau(x + z(t))$ at which a trip passing `(t, x)` completes its remaining distance
and leaves the network. -/
def pointExitTime (v : ℝ → ℝ) (T t x : ℝ) : ℝ :=
  travelTime v T (charDist v t x)

theorem pointExitTime_def (v : ℝ → ℝ) (T : ℝ) :
    pointExitTime v T = fun t x ↦ travelTime v T (charDist v t x) := by rfl

@[simp]
theorem pointExitTime_apply (v : ℝ → ℝ) (T t x : ℝ) :
    pointExitTime v T t x = travelTime v T (charDist v t x) := by rfl

/-- When the characteristic distance $\theta = x + z(t)$ lies in $[0, z(T)]$, the trip's remaining
distance reaches zero at `pointExitTime v T t x`. -/
theorem remDistAt_pointExitTime {v : ℝ → ℝ} {T t x : ℝ} (hT : 0 ≤ T)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hθ : charDist v t x ∈ Icc 0 (networkTravelDist v T)) :
    remDistAt v (pointExitTime v T t x) t x = 0 := by
  rw [remDistAt_apply, pointExitTime_apply, networkTravelDist_travelTime_eq hT hv hv_pos hθ,
    charDist_apply, sub_self]

/-- First-in-first-out (FIFO) principle for entering trips in the basic bathtub model: if Trip 1
enters at $t_1$ with length $\tilde B > 0$ and Trip 2 enters later at $t_2 > t_1$ with the same
length $\tilde B$, then Trip 1 has a strictly smaller characteristic distance, a strictly smaller
remaining distance at every time `s`, and a strictly earlier exit time than Trip 2. -/
theorem basicBathtub_fifo {v : ℝ → ℝ} {Btilde T t₁ t₂ : ℝ} (hB : 0 < Btilde)
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ T)
    (hexit : Btilde + networkTravelDist v t₂ ≤ networkTravelDist v T) :
    charDist v t₁ Btilde < charDist v t₂ Btilde ∧
      (∀ s, remDistAt v s t₁ Btilde < remDistAt v s t₂ Btilde) ∧
      pointExitTime v T t₁ Btilde < pointExitTime v T t₂ Btilde := by
  have hT : 0 ≤ T := le_trans ht₁ (le_trans ht₁₂.le ht₂)
  have hz_mono := strictMonoOn_networkTravelDist hT hv hv_pos
  have hτ_mono := strictMonoOn_travelTime hT hv hv_pos
  have ht₁_mem : t₁ ∈ Icc 0 T := ⟨ht₁, le_trans ht₁₂.le ht₂⟩
  have hz_lt := hz_mono ht₁_mem ⟨le_trans ht₁ ht₁₂.le, ht₂⟩ ht₁₂
  have hθ_lt : charDist v t₁ Btilde < charDist v t₂ Btilde := by
    rw [charDist_apply, charDist_apply]; linarith
  have hzt₁_nonneg : 0 ≤ networkTravelDist v t₁ := by
    simpa [networkTravelDist_zero] using hz_mono.monotoneOn (left_mem_Icc.mpr hT) ht₁_mem ht₁
  have hθ₁_mem : charDist v t₁ Btilde ∈ Icc 0 (networkTravelDist v T) := by
    rw [charDist_apply]; exact ⟨by linarith [hB.le], by linarith⟩
  have hθ₂_mem : charDist v t₂ Btilde ∈ Icc 0 (networkTravelDist v T) := by
    rw [charDist_apply]; exact ⟨by linarith [hB.le], hexit⟩
  refine ⟨hθ_lt, fun s ↦ ?_, hτ_mono hθ₁_mem hθ₂_mem hθ_lt⟩
  rw [remDistAt_apply, remDistAt_apply]; linarith

/-- FIFO principle between initial trips and newly entering trips in the basic bathtub model: any
initial trip starting at $t = 0$ with remaining distance $x_1 \in [0, \tilde B]$ precedes every
trip entering at $t_2 \in (0, T]$ with trip distance $\tilde B$. -/
theorem basicBathtub_fifo_initial {v : ℝ → ℝ} {Btilde T x₁ t₂ : ℝ}
    (hv : ContinuousOn v (Icc 0 T)) (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s)
    (hx₁ : x₁ ∈ Icc 0 Btilde) (ht₂ : t₂ ∈ Ioc 0 T)
    (hexit : Btilde + networkTravelDist v t₂ ≤ networkTravelDist v T) :
    charDist v 0 x₁ < charDist v t₂ Btilde ∧
      (∀ s, remDistAt v s 0 x₁ < remDistAt v s t₂ Btilde) ∧
      pointExitTime v T 0 x₁ < pointExitTime v T t₂ Btilde := by
  have hT : 0 ≤ T := le_trans ht₂.1.le ht₂.2
  have hz_mono := strictMonoOn_networkTravelDist hT hv hv_pos
  have hτ_mono := strictMonoOn_travelTime hT hv hv_pos
  have hzt₂_pos : 0 < networkTravelDist v t₂ := by
    simpa [networkTravelDist_zero] using
      hz_mono (left_mem_Icc.mpr hT) ⟨ht₂.1.le, ht₂.2⟩ ht₂.1
  have hθ_lt : charDist v 0 x₁ < charDist v t₂ Btilde := by
    rw [charDist_zero_time, charDist_apply]; linarith [hx₁.2]
  have hθ₁_mem : charDist v 0 x₁ ∈ Icc 0 (networkTravelDist v T) := by
    rw [charDist_zero_time]; exact ⟨hx₁.1, by linarith [hx₁.2]⟩
  have hθ₂_mem : charDist v t₂ Btilde ∈ Icc 0 (networkTravelDist v T) := by
    rw [charDist_apply]; exact ⟨by linarith [hx₁.1, hx₁.2], hexit⟩
  refine ⟨hθ_lt, fun s ↦ ?_, hτ_mono hθ₁_mem hθ₂_mem hθ_lt⟩
  rw [remDistAt_apply, remDistAt_apply, networkTravelDist_zero]; linarith [hx₁.2]

/-! ### 3. Single-Lane LWR Hamilton-Jacobi Comparison -/

/-- Local speed $v(t, x) = V(\partial_x N_{\mathrm{LWR}}(t, x))$ determined by the pointwise
traffic density $\partial_x N_{\mathrm{LWR}}(t, x)$ in the single-lane LWR model. -/
def lwrSpeed (V : ℝ → ℝ) (N_LWR : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  V (partialSnd (Function.uncurry N_LWR) (t, x))

theorem lwrSpeed_def (V : ℝ → ℝ) (N_LWR : ℝ → ℝ → ℝ) :
    lwrSpeed V N_LWR = fun t x ↦ V (partialSnd (Function.uncurry N_LWR) (t, x)) := by rfl

@[simp]
theorem lwrSpeed_apply (V : ℝ → ℝ) (N_LWR : ℝ → ℝ → ℝ) (t x : ℝ) :
    lwrSpeed V N_LWR t x = V (partialSnd (Function.uncurry N_LWR) (t, x)) := by rfl

/-- Classical solution predicate for the single-lane LWR Hamilton-Jacobi equation on a planar
domain `Ω`: both partial derivatives exist at every `(t, x) ∈ Ω` and
$\partial_t N_{\mathrm{LWR}}(t, x) -
  V(\partial_x N_{\mathrm{LWR}}(t, x))\,\partial_x N_{\mathrm{LWR}}(t, x) = 0$. -/
def IsLWRSolution (V : ℝ → ℝ) (N_LWR : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ N_LWR s p.2) p.1 ∧
      DifferentiableAt ℝ (fun y ↦ N_LWR p.1 y) p.2 ∧
      partialFst (Function.uncurry N_LWR) p -
        lwrSpeed V N_LWR p.1 p.2 * partialSnd (Function.uncurry N_LWR) p = 0

@[simp]
theorem isLWRSolution_iff (V : ℝ → ℝ) (N_LWR : ℝ → ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsLWRSolution V N_LWR Ω ↔
      ∀ p ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ N_LWR s p.2) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ N_LWR p.1 y) p.2 ∧
          partialFst (Function.uncurry N_LWR) p -
            lwrSpeed V N_LWR p.1 p.2 * partialSnd (Function.uncurry N_LWR) p = 0 := by rfl

/-- Under spatially uniform density $\partial_x N(t, x) = (F(t) - N(t, 0)) / L$, the nonlocal NFD
speed of the basic bathtub model coincides with the local LWR speed, so the cumulative flow solves
the LWR Hamilton-Jacobi equation on every smooth subdomain. -/
theorem basicBathtub_isLWRSolution_of_uniform_density {V : ℝ → ℝ} {L F₀_inf : ℝ}
    {F₀ f v : ℝ → ℝ} {Btilde T : ℝ} {Ω : Set (ℝ × ℝ)}
    (hF₀_c1 : ContDiffOn ℝ 1 F₀ (Ioo 0 Btilde))
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hv_pos : ∀ s ∈ Ioo 0 T, 0 < v s) (hF₀_ge : ∀ y, Btilde ≤ y → F₀ y = F₀_inf)
    (hnfd : IsNFDClosed V L F₀_inf F₀ f (fun _ ↦ basicBathtubPct Btilde) v (Ioo 0 T))
    (hΩ : ∀ p ∈ Ω, p.1 ∈ Ioo 0 T ∧ p.2 ∈ Ico 0 Btilde ∧
      p.2 + networkTravelDist v p.1 ≠ Btilde)
    (hunif : ∀ p ∈ Ω,
      partialSnd (Function.uncurry (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v)) p =
        (totalEntering F₀_inf f p.1 -
          cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v p.1 0) / L) :
    IsLWRSolution V (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v) Ω := by
  intro ⟨t, x⟩ hp
  obtain ⟨ht, hx, hne⟩ := hΩ (t, x) hp
  obtain ⟨hdt, hdx, _⟩ := basicBathtub_pde hF₀_c1 hf hv hv_pos hF₀_ge ht hx hne
  have hlwr_v :
      lwrSpeed V (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v) t x =
        V ((totalEntering F₀_inf f t -
          cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v t 0) / L) := by
    rw [lwrSpeed_apply, hunif (t, x) hp]
  refine ⟨hdt, hdx, ?_⟩
  change
    partialFst (Function.uncurry (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v)) (t, x) -
      lwrSpeed V (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v) t x *
        partialSnd (Function.uncurry (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v)) (t, x) =
      0
  rw [hlwr_v]
  exact basicBathtub_nModel_pde hF₀_c1 hf hv hv_pos hF₀_ge hnfd ht hx hne

/-- Concrete NFD-closed basic bathtub solution with spatially non-uniform initial density whose
cumulative flow does not satisfy the local LWR Hamilton-Jacobi equation, witnessing the genuine
nonlocality of the bathtub transport speed $V(\lambda(t) / L)$ versus $V(\partial_x N(t, x))$. -/
theorem exists_basicBathtub_not_isLWRSolution :
    ∃ (V F₀ f v : ℝ → ℝ) (Btilde L F₀_inf T : ℝ),
      0 < Btilde ∧ 0 < L ∧ 0 < T ∧
      ContDiffOn ℝ 1 F₀ (Ioo 0 Btilde) ∧
      ContinuousOn f (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧
      (∀ s ∈ Ioo 0 T, 0 < v s) ∧
      (∀ y, Btilde ≤ y → F₀ y = F₀_inf) ∧
      IsNFDClosed V L F₀_inf F₀ f (fun _ ↦ basicBathtubPct Btilde) v (Ioo 0 T) ∧
      ¬ IsLWRSolution V (cumulFlow F₀ f (fun _ ↦ basicBathtubPct Btilde) v)
          (Ioo 0 T ×ˢ Ioo 0 1) := by
  let V : ℝ → ℝ := fun ρ ↦ 2 - ρ
  let F₀ : ℝ → ℝ := fun y ↦ if y ≤ 2 then y * y / 2 else 2
  let f : ℝ → ℝ := fun s ↦ s
  let v : ℝ → ℝ := fun _ ↦ 1
  have hF₀_ge : ∀ y, (2 : ℝ) ≤ y → F₀ y = 2 := fun y hy ↦ by
    simp only [F₀]; split_ifs with hle
    · have h2 : y = 2 := le_antisymm hle hy; subst h2; norm_num
    · rfl
  have hz : ∀ s, networkTravelDist v s = s := fun s ↦ by simp [networkTravelDist_apply, v]
  have hsq_deriv : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ s * s / 2) u u := fun u ↦ by
    have hm := (hasDerivAt_fun_mul (hasDerivAt_id' u) (hasDerivAt_id' u)).div_const 2
    have hval : (1 * u + u * 1) / 2 = u := by ring
    rwa [hval] at hm
  refine ⟨V, F₀, f, v, 2, 2, 2, 1, by norm_num, by norm_num, by norm_num, ?_,
    continuous_id.continuousOn, continuousOn_const, fun _ _ ↦ by norm_num [v], hF₀_ge, ?_, ?_⟩
  · exact (((contDiff_id.mul contDiff_id).div_const 2).contDiffOn).congr fun y hy ↦ by
      simp [F₀, hy.2.le]
  · intro t ht
    have hcomp := basicBathtub_completedTrips_eq (F₀_inf := 2) (F₀ := F₀) (f := f) (v := v)
      (Btilde := 2) (T := 1) (by norm_num) continuous_id.continuousOn continuousOn_const
      (fun _ _ ↦ by norm_num [v]) hF₀_ge (Ioo_subset_Icc_self ht)
    have ht2 : t ≤ 2 := by linarith [ht.2]
    rw [hz t, ite_eq_left_iff.mpr fun h ↦ absurd ht2 h] at hcomp
    have hF₀_t : F₀ t = t * t / 2 := by simp [F₀, ht2]
    have hint : (∫ s in (0 : ℝ)..t, f s) = t * t / 2 - 0 * 0 / 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hsq_deriv u)
        (continuous_id'.intervalIntegrable 0 t)
    rw [activeTrips_apply, totalEntering_apply, hint, hcomp, hF₀_t]
    norm_num [v, V]
  · intro hlwr
    have hp : ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      constructor <;> norm_num
    have h_eq := (hlwr _ hp).2.2
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 4 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num)
    have hev_t :
        (fun s ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct 2) v s (1 / 4)) =ᶠ[𝓝 (1 / 4 : ℝ)]
          fun s : ℝ ↦ (1 / 4 + s) * (1 / 4 + s) / 2 := by
      filter_upwards [hmem] with s hs
      have hle : (1 / 4 : ℝ) + networkTravelDist v s ≤ 2 := by rw [hz s]; linarith [hs.2]
      rw [basicBathtub_cumulFlow_le (T := 1) continuousOn_const (fun _ _ ↦ by norm_num [v])
        (Ioo_subset_Icc_self hs) hle, hz s]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hs.2] : (1 / 4 : ℝ) + s ≤ 2) h
    have hev_x :
        (fun y ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct 2) v (1 / 4) y) =ᶠ[𝓝 (1 / 4 : ℝ)]
          fun y : ℝ ↦ (y + 1 / 4) * (y + 1 / 4) / 2 := by
      filter_upwards [hmem] with y hy
      have hle : y + networkTravelDist v (1 / 4) ≤ 2 := by rw [hz]; linarith [hy.2]
      rw [basicBathtub_cumulFlow_le (T := 1) continuousOn_const (fun _ _ ↦ by norm_num [v])
        (by norm_num) hle, hz]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hy.2] : y + (1 / 4 : ℝ) ≤ 2) h
    have hd_half : HasDerivAt (fun u : ℝ ↦ u * u / 2) (1 / 2) ((1 / 4 : ℝ) + (1 / 4 : ℝ)) := by
      convert hsq_deriv (1 / 2) using 1; norm_num
    have hdt := (hd_half.comp_const_add (1 / 4) (1 / 4)).congr_of_eventuallyEq hev_t
    have hdx := (hd_half.comp_add_const (1 / 4) (1 / 4)).congr_of_eventuallyEq hev_x
    rw [lwrSpeed_apply, partialFst_def, partialSnd_def] at h_eq
    change deriv (fun s ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct 2) v s (1 / 4)) (1 / 4) -
      V (deriv (fun y ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct 2) v (1 / 4) y) (1 / 4)) *
        deriv (fun y ↦ cumulFlow F₀ f (fun _ ↦ basicBathtubPct 2) v (1 / 4) y) (1 / 4) = 0 at h_eq
    rw [hdt.deriv, hdx.deriv] at h_eq
    norm_num [V] at h_eq

end BasicBathtubModel

end Papers.arxiv_2505_10014

end
