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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2505_10014.Defs
public import Papers.arxiv_2505_10014.MonotoneSurface

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vickrey's Bathtub Model: Negative Exponential Trip Distances

This module formalizes Section 4.1 of `arXiv:2505.10014v1` under standard Lean axioms. When both
initial and entering trip lengths follow a time-independent negative exponential distribution
$\phi(x) = 1 - e^{-x / B}$ with average trip distance $B > 0$, we establish strict monotonicity and
asymptotic normalization of $\phi$, closed-form integral identities for $\lambda(t)$, $K(t, x)$,
and $N(t, x)$, derivation of Vickrey's ordinary differential equation
$\lambda'(t) = f(t) - \frac{1}{B}\lambda(t) V(\lambda(t) / L)$ under network fundamental diagram
closure, and bidirectional equivalence between the $N$-model partial differential equation and
Vickrey's ODE for the exponential ansatz $N(t, x) = F(t) - \lambda(t) e^{-x / B}$.

## Main declarations

* `vickreyCDF`, `vickreyInitDemand`, `vickreyAnsatzFlow`: exponential trip-length distribution,
  initial demand, and cumulative-flow ansatz for Vickrey's bathtub model.
* `strictMono_vickreyCDF`, `tendsto_vickreyCDF_atTop`: strict monotonicity and unit limit at
  $+\infty$ of `vickreyCDF B` for $B > 0$.
* `vickrey_activeTrips_eq`, `vickrey_remTrips_eq`, `vickrey_cumulFlow_eq`: closed-form identities
  for $\lambda(t)$, $K(t, x)$, and $N(t, x)$.
* `vickrey_hasDerivAt_activeTrips`, `vickrey_ode_of_isNFDClosed`,
  `vickrey_deriv_activeTrips_of_isNFDClosed`, `vickrey_isNFDClosed_of_ode`,
  `vickrey_nModel_iff_ode`: equivalence between the NFD-closed $N$-model and Vickrey's ODE.

## Source correspondence

* `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`):
  * Section 4.1, lines 400–418 (Eqs. 22a–22c, Eq. 23): `vickreyCDF`, `vickreyInitDemand`,
    `strictMono_vickreyCDF`, `tendsto_vickreyCDF_atTop`, `vickrey_activeTrips_eq`,
    `vickrey_remTrips_eq`, `vickrey_cumulFlow_eq`, `vickrey_ode_of_isNFDClosed`,
    `vickrey_isNFDClosed_of_ode`, `vickrey_nModel_iff_ode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2505_10014

section VickreyModel

private theorem hasDerivAt_const_add_integral {g : ℝ → ℝ} {T t : ℝ} (c : ℝ)
    (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ c + ∫ u in (0 : ℝ)..s, g u) (g t) t := by
  have hT : 0 ≤ T := (lt_trans ht.1 ht.2).le
  simpa [networkTravelDist_def] using (hasDerivAt_networkTravelDist hT hg ht).const_add c

private theorem hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s - g s) (f' - g') t :=
  (hf.sub hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (Pi.sub_apply f g s).symm)

private theorem hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t :=
  (hf.mul hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (Pi.mul_apply f g s).symm)

/-- Cumulative distribution function $\phi(x) = 1 - e^{-x / B}$ of trip distances in Vickrey's
bathtub model with average trip distance `B`. -/
def vickreyCDF (B x : ℝ) : ℝ :=
  1 - Real.exp (-x / B)

theorem vickreyCDF_def (B : ℝ) : vickreyCDF B = fun x ↦ 1 - Real.exp (-x / B) := by rfl

@[simp]
theorem vickreyCDF_apply (B x : ℝ) : vickreyCDF B x = 1 - Real.exp (-x / B) := by rfl

/-- At zero distance, `vickreyCDF B 0 = 0`. -/
theorem vickreyCDF_zero (B : ℝ) : vickreyCDF B 0 = 0 := by simp [vickreyCDF_apply]

/-- For positive average trip distance $B > 0$, `vickreyCDF B` is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_vickreyCDF {B : ℝ} (hB : 0 < B) : StrictMono (vickreyCDF B) := by
  intro x₁ x₂ hlt
  rw [vickreyCDF_apply, vickreyCDF_apply]
  have hdiv : -x₂ / B < -x₁ / B := div_lt_div_of_pos_right (neg_lt_neg hlt) hB
  linarith [Real.exp_lt_exp.mpr hdiv]

/-- For positive average trip distance $B > 0$, $\lim_{x \to +\infty} (1 - e^{-x / B}) = 1$. -/
theorem tendsto_vickreyCDF_atTop {B : ℝ} (hB : 0 < B) :
    Tendsto (vickreyCDF B) atTop (𝓝 1) := by
  have hneg : Tendsto (fun x : ℝ ↦ -x / B) atTop atBot := by
    simpa [neg_div, Function.comp_def] using
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hB)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x / B)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  simpa [vickreyCDF_def] using tendsto_const_nhds.sub hexp

/-- Initial trip-distance cumulative demand $F_0(x) = \lambda_0 (1 - e^{-x / B})$ in Vickrey's
bathtub model with initial active trips `lam₀` and average trip distance `B`. -/
def vickreyInitDemand (lam₀ B x : ℝ) : ℝ :=
  lam₀ * vickreyCDF B x

theorem vickreyInitDemand_def (lam₀ B : ℝ) :
    vickreyInitDemand lam₀ B = fun x ↦ lam₀ * vickreyCDF B x := by rfl

@[simp]
theorem vickreyInitDemand_apply (lam₀ B x : ℝ) :
    vickreyInitDemand lam₀ B x = lam₀ * vickreyCDF B x := by rfl

/-- At zero distance, `vickreyInitDemand lam₀ B 0 = 0`. -/
theorem vickreyInitDemand_zero (lam₀ B : ℝ) : vickreyInitDemand lam₀ B 0 = 0 := by
  simp [vickreyInitDemand_apply]

/-- Cumulative-flow exponential ansatz $N(t, x) = F(t) - \lambda(t) e^{-x / B}$ associated with
an active-trip trajectory `lam` in Vickrey's bathtub model. -/
def vickreyAnsatzFlow (lam₀ B : ℝ) (f lam : ℝ → ℝ) (t x : ℝ) : ℝ :=
  totalEntering lam₀ f t - lam t * Real.exp (-x / B)

theorem vickreyAnsatzFlow_def (lam₀ B : ℝ) (f lam : ℝ → ℝ) :
    vickreyAnsatzFlow lam₀ B f lam =
      fun t x ↦ totalEntering lam₀ f t - lam t * Real.exp (-x / B) := by rfl

@[simp]
theorem vickreyAnsatzFlow_apply (lam₀ B : ℝ) (f lam : ℝ → ℝ) (t x : ℝ) :
    vickreyAnsatzFlow lam₀ B f lam t x =
      totalEntering lam₀ f t - lam t * Real.exp (-x / B) := by rfl

private theorem vickrey_remTrips_integral_aux (lam₀ B : ℝ) (f v : ℝ → ℝ) (t x : ℝ)
    (hf : ContinuousOn f [[0, t]]) (hv : ContinuousOn v [[0, t]]) :
    remTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t x =
      (lam₀ * Real.exp (-networkTravelDist v t / B) +
        Real.exp (-networkTravelDist v t / B) *
          ∫ s in (0 : ℝ)..t, f s * Real.exp (networkTravelDist v s / B)) *
        Real.exp (-x / B) := by
  have hz_cont : ContinuousOn (networkTravelDist v) [[0, t]] := by
    simpa [networkTravelDist_def] using
      intervalIntegral.continuousOn_primitive_interval' hv.intervalIntegrable left_mem_uIcc
  have hexp_cont : ContinuousOn (fun s ↦ f s * Real.exp (networkTravelDist v s / B)) [[0, t]] :=
    hf.mul (Real.continuous_exp.comp_continuousOn (hz_cont.div_const B))
  have hcongr : ∀ s,
      enteringRate f (fun _ ↦ vickreyCDF B) s
          (x + networkTravelDist v t - networkTravelDist v s) =
        f s - Real.exp (-x / B) * Real.exp (-networkTravelDist v t / B) *
          (f s * Real.exp (networkTravelDist v s / B)) := fun s ↦ by
    rw [enteringRate_apply, vickreyCDF_apply]
    have hexp :
        Real.exp (-(x + networkTravelDist v t - networkTravelDist v s) / B) =
          Real.exp (-x / B) * Real.exp (-networkTravelDist v t / B) *
            Real.exp (networkTravelDist v s / B) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [remTrips_apply, totalEntering_apply, cumulFlow_apply, vickreyInitDemand_apply,
    vickreyCDF_apply]
  have hexp0 :
      Real.exp (-(x + networkTravelDist v t) / B) =
        Real.exp (-networkTravelDist v t / B) * Real.exp (-x / B) := by
    rw [← Real.exp_add]; congr 1; ring
  have hint_rhs :
      (∫ s in (0 : ℝ)..t,
        enteringRate f (fun _ ↦ vickreyCDF B) s
          (x + networkTravelDist v t - networkTravelDist v s)) =
        (∫ s in (0 : ℝ)..t, f s) -
          Real.exp (-x / B) * Real.exp (-networkTravelDist v t / B) *
            ∫ s in (0 : ℝ)..t, f s * Real.exp (networkTravelDist v s / B) := by
    simp_rw [hcongr]
    rw [intervalIntegral.integral_sub hf.intervalIntegrable
      (hexp_cont.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul]
  rw [hexp0, hint_rhs]; ring

/-- Closed-form active-trip trajectory in Vickrey's bathtub model:
$\lambda(t) = \lambda_0 e^{-z(t) / B} + e^{-z(t) / B} \int_0^t f(s) e^{z(s) / B}\,\mathrm{d}s$. -/
theorem vickrey_activeTrips_eq {lam₀ B : ℝ} {f v : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f [[0, t]]) (hv : ContinuousOn v [[0, t]]) :
    activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t =
      lam₀ * Real.exp (-networkTravelDist v t / B) +
        Real.exp (-networkTravelDist v t / B) *
          ∫ s in (0 : ℝ)..t, f s * Real.exp (networkTravelDist v s / B) := by
  rw [← remTrips_zero_space, vickrey_remTrips_integral_aux lam₀ B f v t 0 hf hv]; simp

/-- Exponential remaining-distance profile in Vickrey's bathtub model:
$K(t, x) = \lambda(t) e^{-x / B}$ for all $x \in \mathbb{R}$. -/
theorem vickrey_remTrips_eq {lam₀ B : ℝ} {f v : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f [[0, t]]) (hv : ContinuousOn v [[0, t]]) (x : ℝ) :
    remTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t x =
      activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t *
        Real.exp (-x / B) := by
  rw [vickrey_remTrips_integral_aux lam₀ B f v t x hf hv, vickrey_activeTrips_eq hf hv]

/-- Closed-form cumulative flow in Vickrey's bathtub model:
$N(t, x) = F(t) - \lambda(t) e^{-x / B}$ for all $x \in \mathbb{R}$. -/
theorem vickrey_cumulFlow_eq {lam₀ B : ℝ} {f v : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f [[0, t]]) (hv : ContinuousOn v [[0, t]]) (x : ℝ) :
    cumulFlow (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t x =
      totalEntering lam₀ f t -
        activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t *
          Real.exp (-x / B) := by
  have h := remTrips_add_cumulFlow lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t x
  rw [vickrey_remTrips_eq hf hv x] at h; linarith

/-- Open-loop active-trip rate equation in Vickrey's bathtub model before speed closure:
$\lambda'(t) = f(t) - \frac{1}{B} \lambda(t) v(t)$ on $(0, T)$. -/
theorem vickrey_hasDerivAt_activeTrips (lam₀ B : ℝ) {T t : ℝ} {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v)
      (f t - (1 / B) *
        activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t * v t) t := by
  have hT : 0 ≤ T := (lt_trans ht.1 ht.2).le
  have hz_cont := continuousOn_networkTravelDist hT hv
  have hg_cont : ContinuousOn (fun u ↦ f u * Real.exp (networkTravelDist v u / B)) (Icc 0 T) :=
    hf.mul (Real.continuous_exp.comp_continuousOn (hz_cont.div_const B))
  have hderiv_int := hasDerivAt_const_add_integral lam₀ hg_cont ht
  have hexp_deriv :
      HasDerivAt (fun s ↦ Real.exp (-networkTravelDist v s / B))
        (Real.exp (-networkTravelDist v t / B) * (-v t / B)) t := by
    simpa [mul_comm] using ((hasDerivAt_networkTravelDist hT hv ht).neg.div_const B).exp
  have hprod := hasDerivAt_fun_mul hexp_deriv hderiv_int
  have hev :
      activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v =ᶠ[𝓝 t]
        fun s ↦ Real.exp (-networkTravelDist v s / B) *
          (lam₀ + ∫ u in (0 : ℝ)..s, f u * Real.exp (networkTravelDist v u / B)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have hsub : [[0, s]] ⊆ Icc 0 T := by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    rw [vickrey_activeTrips_eq (hf.mono hsub) (hv.mono hsub)]; ring
  have hsub_t : [[0, t]] ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le
  have hcancel :
      Real.exp (-networkTravelDist v t / B) * Real.exp (networkTravelDist v t / B) = 1 := by
    rw [← Real.exp_add]
    have hzero : -networkTravelDist v t / B + networkTravelDist v t / B = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hval :
      Real.exp (-networkTravelDist v t / B) * (-v t / B) *
          (lam₀ + ∫ u in (0 : ℝ)..t, f u * Real.exp (networkTravelDist v u / B)) +
        Real.exp (-networkTravelDist v t / B) * (f t * Real.exp (networkTravelDist v t / B)) =
        f t - (1 / B) *
          activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t * v t := by
    rw [vickrey_activeTrips_eq (hf.mono hsub_t) (hv.mono hsub_t)]
    linear_combination f t * hcancel
  rw [hval] at hprod
  exact hprod.congr_of_eventuallyEq hev

/-- Under NFD speed closure $v(t) = V(\lambda(t) / L)$, the active-trip trajectory in Vickrey's
bathtub model satisfies Vickrey's ordinary differential equation
$\lambda'(t) = f(t) - \frac{1}{B} \lambda(t) V(\lambda(t) / L)$. -/
theorem vickrey_ode_of_isNFDClosed {V : ℝ → ℝ} {L lam₀ B T t : ℝ} {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hnfd : IsNFDClosed V L lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v (Ioo 0 T))
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v)
      (f t - (1 / B) *
        activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t *
          V (activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t / L))
      t := by
  have h := vickrey_hasDerivAt_activeTrips lam₀ B hf hv ht
  rwa [hnfd t ht] at h

/-- `deriv` form of Vickrey's ordinary differential equation under NFD speed closure. -/
theorem vickrey_deriv_activeTrips_of_isNFDClosed {V : ℝ → ℝ} {L lam₀ B T t : ℝ} {f v : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hnfd : IsNFDClosed V L lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v (Ioo 0 T))
    (ht : t ∈ Ioo 0 T) :
    deriv (activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v) t =
      f t - (1 / B) *
        activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t *
          V (activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t / L) :=
  (vickrey_ode_of_isNFDClosed hf hv hnfd ht).deriv

/-- Converse speed-closure recovery: if $B > 0$ and the active-trip trajectory in Vickrey's bathtub
model is nonvanishing on $(0, T)$ and satisfies Vickrey's ODE, then NFD speed closure holds on
$(0, T)$. -/
theorem vickrey_isNFDClosed_of_ode {V : ℝ → ℝ} {L lam₀ B T : ℝ} {f v : ℝ → ℝ}
    (hB : 0 < B) (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hlam_ne : ∀ t ∈ Ioo 0 T,
      activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t ≠ 0)
    (hode : ∀ t ∈ Ioo 0 T,
      HasDerivAt (activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v)
        (f t - (1 / B) *
          activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t *
            V (activeTrips lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v t / L)) t) :
    IsNFDClosed V L lam₀ (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) v (Ioo 0 T) := by
  intro t ht
  have heq := (vickrey_hasDerivAt_activeTrips lam₀ B hf hv ht).unique (hode t ht)
  refine mul_left_cancel₀ (mul_ne_zero (one_div_ne_zero hB.ne') (hlam_ne t ht)) ?_
  linarith

/-- Full initial-value equivalence between the $N$-model partial differential equation and
Vickrey's ordinary differential equation for the exponential ansatz
$N(t, x) = F(t) - \lambda(t) e^{-x / B}$ when $0 \le T$ and $B > 0$. -/
theorem vickrey_nModel_iff_ode {V : ℝ → ℝ} {L lam₀ B T : ℝ} {f lam : ℝ → ℝ}
    (hT : 0 ≤ T) (hB : 0 < B) (hf : ContinuousOn f (Icc 0 T))
    (hlam : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ lam t) :
    ((∀ x, vickreyAnsatzFlow lam₀ B f lam 0 x = vickreyInitDemand lam₀ B x) ∧
      ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
        partialFst (Function.uncurry (vickreyAnsatzFlow lam₀ B f lam)) (t, x) -
          V ((totalEntering lam₀ f t - vickreyAnsatzFlow lam₀ B f lam t 0) / L) *
            partialSnd (Function.uncurry (vickreyAnsatzFlow lam₀ B f lam)) (t, x) =
          partialFst
            (Function.uncurry (cumulDemand (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B)))
            (t, x)) ↔
      (lam 0 = lam₀ ∧
        ∀ t ∈ Ioo 0 T, deriv lam t = f t - (1 / B) * lam t * V (lam t / L)) := by
  have hinit_iff :
      (∀ x, vickreyAnsatzFlow lam₀ B f lam 0 x = vickreyInitDemand lam₀ B x) ↔ lam 0 = lam₀ := by
    refine ⟨fun h0 ↦ ?_, fun h0 x ↦ ?_⟩
    · have h1 := h0 (B * Real.log 2)
      rw [vickreyAnsatzFlow_apply, totalEntering_zero, vickreyInitDemand_apply, vickreyCDF_apply]
        at h1
      have hdiv : -(B * Real.log 2) / B = -Real.log 2 := by field_simp [hB.ne']
      rw [hdiv, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h1; linarith
    · rw [vickreyAnsatzFlow_apply, totalEntering_zero, h0, vickreyInitDemand_apply,
        vickreyCDF_apply]; ring
  have hpde_at : ∀ t ∈ Ioo 0 T, ∀ x : ℝ,
      (partialFst (Function.uncurry (vickreyAnsatzFlow lam₀ B f lam)) (t, x) -
          V ((totalEntering lam₀ f t - vickreyAnsatzFlow lam₀ B f lam t 0) / L) *
            partialSnd (Function.uncurry (vickreyAnsatzFlow lam₀ B f lam)) (t, x) =
          partialFst
            (Function.uncurry (cumulDemand (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B)))
            (t, x)) ↔
        deriv lam t = f t - (1 / B) * lam t * V (lam t / L) := by
    intro t ht x
    have hdF : HasDerivAt (totalEntering lam₀ f) (f t) t :=
      hasDerivAt_totalEntering hT hf ht
    have hdNt :
        HasDerivAt (fun s ↦ vickreyAnsatzFlow lam₀ B f lam s x)
          (f t - deriv lam t * Real.exp (-x / B)) t := by
      have hsub := hasDerivAt_fun_sub hdF ((hlam t ht).hasDerivAt.mul_const (Real.exp (-x / B)))
      exact hsub.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ vickreyAnsatzFlow_apply lam₀ B f lam s x)
    have hdNx :
        HasDerivAt (fun y ↦ vickreyAnsatzFlow lam₀ B f lam t y)
          ((1 / B) * lam t * Real.exp (-x / B)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ -y / B) (-1 / B) x := by
        simpa [neg_div] using (hasDerivAt_id x).neg.div_const B
      have hexp :
          HasDerivAt (fun y : ℝ ↦ Real.exp (-y / B)) (Real.exp (-x / B) * (-1 / B)) x := by
        simpa [mul_comm] using hlin.exp
      have hsub := (hexp.const_mul (lam t)).const_sub (totalEntering lam₀ f t)
      have hval : -(lam t * (Real.exp (-x / B) * (-1 / B))) =
          (1 / B) * lam t * Real.exp (-x / B) := by ring
      rw [hval] at hsub
      exact hsub.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ vickreyAnsatzFlow_apply lam₀ B f lam t y)
    have hfφ : ContinuousOn (fun s ↦ enteringRate f (fun _ ↦ vickreyCDF B) s x) (Icc 0 T) := by
      rw [show (fun s ↦ enteringRate f (fun _ ↦ vickreyCDF B) s x) =
          fun s ↦ f s * vickreyCDF B x from funext fun s ↦ enteringRate_apply _ _ s x]
      exact hf.mul continuousOn_const
    have hdDem := hasDerivAt_cumulDemand (F₀ := vickreyInitDemand lam₀ B) hT hfφ ht
    have hN0 : totalEntering lam₀ f t - vickreyAnsatzFlow lam₀ B f lam t 0 = lam t := by
      simp [vickreyAnsatzFlow_apply]
    rw [partialFst_def, partialSnd_def, partialFst_def]
    change deriv (fun s ↦ vickreyAnsatzFlow lam₀ B f lam s x) t -
        V ((totalEntering lam₀ f t - vickreyAnsatzFlow lam₀ B f lam t 0) / L) *
          deriv (fun y ↦ vickreyAnsatzFlow lam₀ B f lam t y) x =
        deriv (fun s ↦ cumulDemand (vickreyInitDemand lam₀ B) f (fun _ ↦ vickreyCDF B) s x) t ↔ _
    rw [hdNt.deriv, hdNx.deriv, hdDem.deriv, enteringRate_apply, vickreyCDF_apply, hN0]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
    have hprod :
        (deriv lam t - (f t - (1 / B) * lam t * V (lam t / L))) * Real.exp (-x / B) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hprod).resolve_right (Real.exp_pos (-x / B)).ne']
  exact and_congr hinit_iff ⟨fun hpde t ht ↦ (hpde_at t ht 0).mp (hpde t ht 0),
    fun hode t ht x ↦ (hpde_at t ht x).mpr (hode t ht)⟩

end VickreyModel

end Papers.arxiv_2505_10014

end
