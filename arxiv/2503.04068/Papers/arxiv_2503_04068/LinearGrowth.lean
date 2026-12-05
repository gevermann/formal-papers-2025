module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, "Quantitative Flow
   Approximation Properties of Narrow Neural ODEs", arXiv:2503.04068,
   https://arxiv.org/abs/2503.04068. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linear-Growth ODE Trajectory and Derivative Bounds

Grönwall a priori trajectory and derivative bounds for integral, Carathéodory, and classical
nonautonomous ordinary differential equations satisfying an affine-linear growth condition
$\|V(t, y)\| \le c + L \|y\|$ on $[0, T]$.

## Main declarations

* `Papers.arxiv_2503_04068.norm_le_of_linear_growth_integral_ae`,
  `Papers.arxiv_2503_04068.norm_le_of_linear_growth_integral`,
  `Papers.arxiv_2503_04068.norm_le_of_linear_growth_integral_ball`:
  Banach-space integral Grönwall linear-growth trajectory bounds.
* `Papers.arxiv_2503_04068.norm_deriv_le_of_linear_growth_integral`,
  `Papers.arxiv_2503_04068.norm_derivWithin_le_of_linear_growth_integral`,
  `Papers.arxiv_2503_04068.ae_norm_deriv_le_of_linear_growth_integral`:
  pointwise and almost-everywhere derivative bounds under affine-linear growth.
* `Papers.arxiv_2503_04068.norm_forwardSol_le_of_linear_growth`,
  `Papers.arxiv_2503_04068.ae_norm_deriv_forwardSol_le_of_linear_growth`:
  trajectory and almost-everywhere derivative bounds for Carathéodory forward solutions.
* `Papers.arxiv_2503_04068.classical_ode_linear_growth_bound`,
  `Papers.arxiv_2503_04068.ae_norm_deriv_classical_ode_linear_growth_bound`:
  classical continuous uniformly-Lipschitz ODE trajectory and derivative bounds.

## Source correspondence

* `main.tex`, `\label{lem:derbnd}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2503_04068

section IntegralBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Banach-space integral Grönwall linear-growth bound (almost-everywhere form).**
If `x` is continuous on `[0, T]`, `s ↦ V s (x s)` is integrable on `[0, T]`,
`x t = x 0 + ∫ s in 0..t, V s (x s)` on `[0, T]`, `‖x 0‖ ≤ r`, and
`‖V s (x s)‖ ≤ c + L * ‖x s‖` for a.e. `s ∈ [0, T]` with `0 ≤ c` and `0 ≤ L`, then
`‖x t‖ ≤ (r + c * t) * Real.exp (L * t)` for every `t ∈ [0, T]`. -/
theorem norm_le_of_linear_growth_integral_ae {V : ℝ → E → E} {x : ℝ → E} {T c L r : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hx_cont : ContinuousOn x (Icc 0 T))
    (hV_int : IntegrableOn (fun s ↦ V s (x s)) (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, V s (x s))
    (hx₀ : ‖x 0‖ ≤ r)
    (hV_bound : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖V s (x s)‖ ≤ c + L * ‖x s‖) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ (r + c * t) * Real.exp (L * t) := by
  intro t₀ ht₀
  have hsub : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc_right ht₀.2
  have hle : ∀ τ ∈ Icc 0 t₀, ‖x τ‖ ≤ (r + c * t₀) + L * ∫ s in (0 : ℝ)..τ, ‖x s‖ := by
    intro τ hτ
    have hτT : τ ∈ Icc 0 T := hsub hτ
    have hsubτ : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτT.2
    have hV_ii : IntervalIntegrable (fun s ↦ V s (x s)) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr (hV_int.mono_set hsubτ)
    have hbd_cont : ContinuousOn (fun s ↦ c + L * ‖x s‖) (Icc 0 τ) :=
      continuousOn_const.add (continuousOn_const.mul (hx_cont.mono hsubτ).norm)
    have hbd_ii : IntervalIntegrable (fun s ↦ c + L * ‖x s‖) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr hbd_cont.integrableOn_Icc
    have hx_ii : IntervalIntegrable (fun s ↦ ‖x s‖) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        (hx_cont.mono hsubτ).norm.integrableOn_Icc
    have hpt : ∀ᵐ s, s ∈ Ioc 0 τ → ‖V s (x s)‖ ≤ c + L * ‖x s‖ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hV_bound] with s hs hsIoc
      exact hs ⟨hsIoc.1.le, hsIoc.2.trans hτT.2⟩
    have hint_le : ‖∫ s in (0 : ℝ)..τ, V s (x s)‖ ≤ ∫ s in (0 : ℝ)..τ, (c + L * ‖x s‖) :=
      intervalIntegral.norm_integral_le_of_norm_le hτ.1 hpt hbd_ii
    have hint_eval :
        (∫ s in (0 : ℝ)..τ, (c + L * ‖x s‖)) = c * τ + L * ∫ s in (0 : ℝ)..τ, ‖x s‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hx_ii.const_mul L),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm τ c,
        intervalIntegral.integral_const_mul]
    calc ‖x τ‖
      _ = ‖x 0 + ∫ s in (0 : ℝ)..τ, V s (x s)‖ := by rw [hx_eq τ hτT]
      _ ≤ ‖x 0‖ + ‖∫ s in (0 : ℝ)..τ, V s (x s)‖ := norm_add_le _ _
      _ ≤ r + (c * τ + L * ∫ s in (0 : ℝ)..τ, ‖x s‖) := by linarith [hint_le, hint_eval]
      _ ≤ (r + c * t₀) + L * ∫ s in (0 : ℝ)..τ, ‖x s‖ := by
          have hct : c * τ ≤ c * t₀ := mul_le_mul_of_nonneg_left hτ.2 hc
          linarith
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (hx_cont.norm.mono hsub) hL hle
    t₀ ⟨ht₀.1, le_rfl⟩
  simpa only [sub_zero] using hgr

/-- **Banach-space integral Grönwall linear-growth bound.**
If `x` is continuous on `[0, T]`, `s ↦ V s (x s)` is integrable on `[0, T]`,
`x t = x 0 + ∫ s in 0..t, V s (x s)` on `[0, T]`, `‖x 0‖ ≤ r`, and
`‖V s (x s)‖ ≤ c + L * ‖x s‖` for all `s ∈ [0, T]` with `0 ≤ c` and `0 ≤ L`, then
`‖x t‖ ≤ (r + c * t) * Real.exp (L * t)` for every `t ∈ [0, T]`. -/
theorem norm_le_of_linear_growth_integral {V : ℝ → E → E} {x : ℝ → E} {T c L r : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hx_cont : ContinuousOn x (Icc 0 T))
    (hV_int : IntegrableOn (fun s ↦ V s (x s)) (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, V s (x s))
    (hx₀ : ‖x 0‖ ≤ r) (hV_bound : ∀ s ∈ Icc 0 T, ‖V s (x s)‖ ≤ c + L * ‖x s‖) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ (r + c * t) * Real.exp (L * t) :=
  norm_le_of_linear_growth_integral_ae hc hL hx_cont hV_int hx_eq hx₀
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hV_bound))

/-- **Banach-space integral Grönwall linear-growth bound (open-ball initial condition).**
Version of `norm_le_of_linear_growth_integral` assuming `x 0 ∈ Metric.ball 0 r`. -/
theorem norm_le_of_linear_growth_integral_ball {V : ℝ → E → E} {x : ℝ → E} {T c L r : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hx_cont : ContinuousOn x (Icc 0 T))
    (hV_int : IntegrableOn (fun s ↦ V s (x s)) (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, V s (x s))
    (hx₀ : x 0 ∈ Metric.ball 0 r) (hV_bound : ∀ s ∈ Icc 0 T, ‖V s (x s)‖ ≤ c + L * ‖x s‖) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ (r + c * t) * Real.exp (L * t) :=
  norm_le_of_linear_growth_integral hc hL hx_cont hV_int hx_eq
    (mem_ball_zero_iff.mp hx₀).le hV_bound

/-- **Pointwise derivative linear-growth bound** for an integral-form ODE trajectory at a
point `t ∈ [0, T]` where `HasDerivAt x (V t (x t)) t`. -/
theorem norm_deriv_le_of_linear_growth_integral {V : ℝ → E → E} {x : ℝ → E} {T c L r t : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hx_cont : ContinuousOn x (Icc 0 T))
    (hV_int : IntegrableOn (fun s ↦ V s (x s)) (Icc 0 T))
    (hx_eq : ∀ s ∈ Icc 0 T, x s = x 0 + ∫ τ in (0 : ℝ)..s, V τ (x τ))
    (hx₀ : ‖x 0‖ ≤ r) (hV_bound : ∀ s ∈ Icc 0 T, ‖V s (x s)‖ ≤ c + L * ‖x s‖)
    (ht : t ∈ Icc 0 T) (ht_deriv : HasDerivAt x (V t (x t)) t) :
    ‖deriv x t‖ ≤ c + L * (r + c * t) * Real.exp (L * t) := by
  have hx_bnd := norm_le_of_linear_growth_integral hc hL hx_cont hV_int hx_eq hx₀ hV_bound t ht
  rw [ht_deriv.deriv]
  calc ‖V t (x t)‖
    _ ≤ c + L * ‖x t‖ := hV_bound t ht
    _ ≤ c + L * ((r + c * t) * Real.exp (L * t)) := by gcongr
    _ = c + L * (r + c * t) * Real.exp (L * t) := by ring

/-- **Within-interval derivative linear-growth bound** for an integral-form ODE trajectory at a
point `t ∈ [0, T]` where `HasDerivWithinAt x (V t (x t)) (Icc 0 T) t`. -/
theorem norm_derivWithin_le_of_linear_growth_integral {V : ℝ → E → E} {x : ℝ → E}
    {T c L r t : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hx_cont : ContinuousOn x (Icc 0 T))
    (hV_int : IntegrableOn (fun s ↦ V s (x s)) (Icc 0 T))
    (hx_eq : ∀ s ∈ Icc 0 T, x s = x 0 + ∫ τ in (0 : ℝ)..s, V τ (x τ))
    (hx₀ : ‖x 0‖ ≤ r) (hV_bound : ∀ s ∈ Icc 0 T, ‖V s (x s)‖ ≤ c + L * ‖x s‖)
    (ht : t ∈ Icc 0 T) (ht_deriv : HasDerivWithinAt x (V t (x t)) (Icc 0 T) t) :
    ‖derivWithin x (Icc 0 T) t‖ ≤ c + L * (r + c * t) * Real.exp (L * t) := by
  rcases (ht.1.trans ht.2).eq_or_lt with hT0 | hTpos
  · have hr0 : 0 ≤ r := (norm_nonneg (x 0)).trans hx₀
    have hIcc : Icc (0 : ℝ) T = {0} := by rw [← hT0, Icc_self]
    have ht0 : t = 0 := by linarith [ht.1, ht.2]
    have hnot : ¬AccPt (0 : ℝ) (Filter.principal ({0} : Set ℝ)) := by
      rw [accPt_iff_clusterPt, Filter.inf_principal]
      simp [ClusterPt]
    rw [hIcc, ht0, derivWithin_zero_of_not_accPt hnot, norm_zero]
    positivity
  · have hx_bnd := norm_le_of_linear_growth_integral hc hL hx_cont hV_int hx_eq hx₀ hV_bound t ht
    rw [ht_deriv.derivWithin (uniqueDiffOn_Icc hTpos t ht)]
    calc ‖V t (x t)‖
      _ ≤ c + L * ‖x t‖ := hV_bound t ht
      _ ≤ c + L * ((r + c * t) * Real.exp (L * t)) := by gcongr
      _ = c + L * (r + c * t) * Real.exp (L * t) := by ring

/-- **Almost-everywhere derivative linear-growth bound** for an integral-form ODE trajectory
satisfying `HasDerivAt x (V t (x t)) t` for a.e. `t ∈ [0, T]`. -/
theorem ae_norm_deriv_le_of_linear_growth_integral {V : ℝ → E → E} {x : ℝ → E} {T c L r : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hx_cont : ContinuousOn x (Icc 0 T))
    (hV_int : IntegrableOn (fun s ↦ V s (x s)) (Icc 0 T))
    (hx_eq : ∀ s ∈ Icc 0 T, x s = x 0 + ∫ τ in (0 : ℝ)..s, V τ (x τ))
    (hx₀ : ‖x 0‖ ≤ r)
    (hV_bound : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖V s (x s)‖ ≤ c + L * ‖x s‖)
    (hx_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (V t (x t)) t) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ‖deriv x t‖ ≤ c + L * (r + c * t) * Real.exp (L * t) := by
  have hx_bnd := norm_le_of_linear_growth_integral_ae hc hL hx_cont hV_int hx_eq hx₀ hV_bound
  filter_upwards [hx_deriv, hV_bound, ae_restrict_mem measurableSet_Icc] with t ht_d ht_bd ht
  rw [ht_d.deriv]
  calc ‖V t (x t)‖
    _ ≤ c + L * ‖x t‖ := ht_bd
    _ ≤ c + L * ((r + c * t) * Real.exp (L * t)) := by gcongr; exact hx_bnd t ht
    _ = c + L * (r + c * t) * Real.exp (L * t) := by ring

end IntegralBounds

section CaratheodoryBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Carathéodory trajectory linear-growth bound** for `hf.forwardSol x₀` with `x₀ ∈ ball 0 r`. -/
theorem norm_forwardSol_le_of_linear_growth {V : ℝ → E → E} {T c L r : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hf : ODE.IsCaratheodoryLipschitzOn V 0 T (fun _ ↦ L))
    (hV_bound : ∀ t ∈ Icc 0 T, ∀ y, ‖V t y‖ ≤ c + L * ‖y‖)
    {x₀ : E} (hx₀ : x₀ ∈ Metric.ball 0 r) :
    ∀ t ∈ Icc 0 T, ‖hf.forwardSol x₀ t‖ ≤ (r + c * t) * Real.exp (L * t) :=
  norm_le_of_linear_growth_integral_ball hc hL (hf.continuousOn_forwardSol x₀)
    (hf.integrableOn_comp (hf.continuousOn_forwardSol x₀))
    (fun t ht ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₀ t ht)
    (by rw [hf.forwardSol_initial]; exact hx₀)
    (fun s hs ↦ hV_bound s hs (hf.forwardSol x₀ s))

/-- **Carathéodory almost-everywhere derivative linear-growth bound** for `hf.forwardSol x₀`
with `x₀ ∈ ball 0 r`. -/
theorem ae_norm_deriv_forwardSol_le_of_linear_growth {V : ℝ → E → E} {T c L r : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hf : ODE.IsCaratheodoryLipschitzOn V 0 T (fun _ ↦ L))
    (hV_bound : ∀ t ∈ Icc 0 T, ∀ y, ‖V t y‖ ≤ c + L * ‖y‖)
    {x₀ : E} (hx₀ : x₀ ∈ Metric.ball 0 r) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ‖deriv (hf.forwardSol x₀) t‖ ≤ c + L * (r + c * t) * Real.exp (L * t) :=
  ae_norm_deriv_le_of_linear_growth_integral hc hL (hf.continuousOn_forwardSol x₀)
    (hf.integrableOn_comp (hf.continuousOn_forwardSol x₀))
    (fun t ht ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x₀ t ht)
    (by rw [hf.forwardSol_initial]; exact (mem_ball_zero_iff.mp hx₀).le)
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun s hs ↦ hV_bound s hs (hf.forwardSol x₀ s)))
    (hf.ae_hasDerivAt_forwardSol x₀)

end CaratheodoryBounds

section ClassicalBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Classical ODE trajectory and derivative linear-growth bounds.**
If `V : E → ℝ → E` is continuous on `E × [0, T]`, uniformly Lipschitz in space on `[0, T]`, and
satisfies `‖V y t‖ ≤ c + L * ‖y‖` on `E × [0, T]` with `0 ≤ c, L`, `0 ≤ T`, and
`x₀ ∈ Metric.ball 0 r`, then the canonical flow `x := ODE.nonautFlow (fun t y ↦ V y t) 0 T 0 x₀`
solves `x'(t) = V (x t) t` within `[0, T]` and satisfies `‖x t‖ ≤ (r + c * t) * exp (L * t)` on
`[0, T]` and `‖deriv x t‖ ≤ c + L * (r + c * t) * exp (L * t)` on `(0, T)`; moreover, the same
bounds hold for any continuous curve `y` on `[0, T]` with `y 0 = x₀` solving `y'(t) = V (y t) t`
on `(0, T)`. -/
theorem classical_ode_linear_growth_bound {V : E → ℝ → E} {T c L r : ℝ}
    (hT : 0 ≤ T) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hV_cont : ContinuousOn (Function.uncurry V) (univ ×ˢ Icc 0 T))
    (hV_lip : ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ y₁ y₂, ‖V y₁ t - V y₂ t‖ ≤ K * ‖y₁ - y₂‖)
    (hV_growth : ∀ y : E, ∀ t ∈ Icc 0 T, ‖V y t‖ ≤ c + L * ‖y‖)
    {x₀ : E} (hx₀ : x₀ ∈ Metric.ball 0 r) :
    let x : ℝ → E := ODE.nonautFlow (fun t y ↦ V y t) 0 T 0 x₀
    (∀ t ∈ Icc 0 T, HasDerivWithinAt x (V (x t) t) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, ‖x t‖ ≤ (r + c * t) * Real.exp (L * t)) ∧
    (∀ t ∈ Ioo 0 T, ‖deriv x t‖ ≤ c + L * (r + c * t) * Real.exp (L * t)) ∧
    (∀ y : ℝ → E, ContinuousOn y (Icc 0 T) → y 0 = x₀ →
      (∀ t ∈ Ioo 0 T, HasDerivAt y (V (y t) t) t) →
      (∀ t ∈ Icc 0 T, ‖y t‖ ≤ (r + c * t) * Real.exp (L * t)) ∧
      (∀ t ∈ Ioo 0 T, ‖deriv y t‖ ≤ c + L * (r + c * t) * Real.exp (L * t))) := by
  intro x
  obtain ⟨K, hK⟩ := hV_lip
  let F : ℝ → E → E := fun t y ↦ V y t
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) :=
    hV_cont.comp continuous_swap.continuousOn fun _ hp ↦ ⟨mem_univ _, hp.1⟩
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hx_cont : ContinuousOn x (Icc 0 T) := ODE.continuousOn_nonautFlow ht₀ hF_cont hK x₀
  have hx_init : x 0 = x₀ := ODE.nonautFlow_init F ht₀ x₀
  have hF_int : IntegrableOn (fun s ↦ F s (x s)) (Icc 0 T) :=
    (hF_cont.comp (continuousOn_id.prodMk hx_cont) fun _ hs ↦ ⟨hs, mem_univ _⟩).integrableOn_Icc
  have hx_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, F s (x s) := fun t ht ↦ by
    rw [hx_init]; exact ODE.nonautFlow_eq_integral ht₀ hF_cont hK x₀ ht
  have hx_bnd : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ (r + c * t) * Real.exp (L * t) :=
    norm_le_of_linear_growth_integral_ball hc hL hx_cont hF_int hx_eq
      (by rw [hx_init]; exact hx₀) (fun s hs ↦ hV_growth (x s) s hs)
  have hx_deriv_within : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (V (x t) t) (Icc 0 T) t :=
    fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hF_cont hK x₀ ht
  have hx_deriv_bnd : ∀ t ∈ Ioo 0 T, ‖deriv x t‖ ≤ c + L * (r + c * t) * Real.exp (L * t) :=
    fun t ht ↦ norm_deriv_le_of_linear_growth_integral hc hL hx_cont hF_int hx_eq
      (by rw [hx_init]; exact (mem_ball_zero_iff.mp hx₀).le)
      (fun s hs ↦ hV_growth (x s) s hs) (Ioo_subset_Icc_self ht)
      (ODE.hasDerivAt_nonautFlow ht₀ hF_cont hK x₀ ht)
  refine ⟨hx_deriv_within, hx_bnd, hx_deriv_bnd, fun y hy_cont hy_init hy_deriv ↦ ?_⟩
  have hy_eq : EqOn y x (Icc 0 T) :=
    ODE.eq_nonautFlow_of_hasDerivAt ht₀ hF_cont hK hy_cont hy_init hy_deriv
  have hy_bnd : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ (r + c * t) * Real.exp (L * t) := fun t ht ↦ by
    rw [hy_eq ht]; exact hx_bnd t ht
  refine ⟨hy_bnd, fun t ht ↦ ?_⟩
  rw [(hy_deriv t ht).deriv]
  calc ‖V (y t) t‖
    _ ≤ c + L * ‖y t‖ := hV_growth (y t) t (Ioo_subset_Icc_self ht)
    _ ≤ c + L * ((r + c * t) * Real.exp (L * t)) := by
        gcongr; exact hy_bnd t (Ioo_subset_Icc_self ht)
    _ = c + L * (r + c * t) * Real.exp (L * t) := by ring

/-- **Almost-everywhere derivative linear-growth bound for classical ODEs.**
Corollary of `classical_ode_linear_growth_bound` stated for `volume.restrict (Icc 0 T)`. -/
theorem ae_norm_deriv_classical_ode_linear_growth_bound {V : E → ℝ → E} {T c L r : ℝ}
    (hT : 0 ≤ T) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hV_cont : ContinuousOn (Function.uncurry V) (univ ×ˢ Icc 0 T))
    (hV_lip : ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ y₁ y₂, ‖V y₁ t - V y₂ t‖ ≤ K * ‖y₁ - y₂‖)
    (hV_growth : ∀ y : E, ∀ t ∈ Icc 0 T, ‖V y t‖ ≤ c + L * ‖y‖)
    {x₀ : E} (hx₀ : x₀ ∈ Metric.ball 0 r) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ‖deriv (ODE.nonautFlow (fun t y ↦ V y t) 0 T 0 x₀) t‖ ≤
        c + L * (r + c * t) * Real.exp (L * t) := by
  have h := (classical_ode_linear_growth_bound hT hc hL hV_cont hV_lip hV_growth hx₀).2.2.1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall h

end ClassicalBounds

end Papers.arxiv_2503_04068
