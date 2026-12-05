module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Gourab Kumar Sar, Timoteo
   Carletti, Dibakar Ghosh, "A Two-Dimensional Swarmalator Model with Higher-Order
   Interactions", arXiv:2504.16599, https://arxiv.org/abs/2504.16599, DOI:
   https://doi.org/10.1137/24m1707912. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16599.NonidenticalBranches

/-!
# Nonidentical Async Stability, Triple Hysteresis, and Collective Benchmarks for 2D Swarmalators

Exact Ott–Antonsen rotating trajectories, Lorentzian exponential decay, $K_2$-independent
first-order OA perturbation and Volterra mode stability ($J + K_1 < 8$) for the nonidentical
asynchronous state, together with general forward transition boundary ordering, the complete
triple-hysteresis theorem for $(J, K_2) = (20, 12)$, collective state benchmarks for $(J, K_2) =
(15, 10)$, and order-parameter separation of mixed states from stationary OA branches (Section 4
second half, Figure 4, Figure 10, and Appendix B of Anwar–Sar–Carletti–Ghosh, `arXiv:2504.16599`).

## Main declarations

- **Nonidentical async state & first-order OA perturbation**:
  `Papers.arxiv_2504_16599.asyncOAAlphaX0`..`asyncOABetaY0`, `norm_asyncOA_eq_one`,
  `continuityFourierResidual_asyncOA_eq_zero`, `isOASolution_asyncOA`,
  `integral_star_asyncOAAlphaX0_lorentzian3DMeasure`..
  `integral_star_asyncOABetaY0_standardLorentzian3DMeasure`,
  `tendsto_integral_star_asyncOA_standardLorentzian3DMeasure`, `asyncLinearizedVelAlphaX`,
  `hasDerivAt_oaVelAlphaX_async_perturbation`, `nonidenticalAsyncEigenvalue`,
  `IsNonidenticalAsyncStable`, `isNonidenticalAsyncStable_iff`,
  `isNonidenticalAsyncStable_iff_lt_thickWaveForward`, `asyncPerturbedMode`,
  `hasDerivAt_asyncPerturbedMode`, `asyncPerturbedMode_volterra_eq`,
  `tendsto_asyncPerturbedMode_zero_iff`.
- **Forward boundary ordering, triple hysteresis, benchmarks & mixed-state separation**:
  `Papers.arxiv_2504_16599.thinWaveForwardK1_sub_thickWaveForwardK1`,
  `thickWaveForwardK1_lt_thinWaveForwardK1`, `syncForwardK1_sub_thinWaveForwardK1`,
  `thinWaveForwardK1_lt_syncForwardK1`, `forward_boundaries_strict_order`,
  `fig4_forward_and_crit_values`, `fig4_hysteresis_chain_order`, `fig4_bistable_I`..
  `fig4_bistable_III`, `fig10_async_benchmark`..`fig10_sync_benchmark`,
  `nonidenticalOABranches_not_mixedOrderParams`.

## Source correspondence

- Section 4, Eqs. (19a)–(19d) and async stability discussion: `asyncOAAlphaX0`..`asyncOABetaY0`,
  `isOASolution_asyncOA`, `asyncLinearizedVelAlphaX`, `hasDerivAt_oaVelAlphaX_async_perturbation`,
  `nonidenticalAsyncEigenvalue`, `IsNonidenticalAsyncStable`, `asyncPerturbedMode_volterra_eq`,
  `tendsto_asyncPerturbedMode_zero_iff`.
- Section 4, Figure 4: `forward_boundaries_strict_order`,
  `fig4_forward_and_crit_values`, `fig4_hysteresis_chain_order`, `fig4_bistable_I`..
  `fig4_bistable_III`.
- Appendix, Figure 10 and Section `\label{ni_states}`:
  `fig10_async_benchmark`..`fig10_sync_benchmark`, `nonidenticalOABranches_not_mixedOrderParams`.

## Formalization Notes

- Section 4 Eqs. (19a)–(19d) call the time-dependent rotating profiles $\alpha_{x,0}(t) =
  e^{-i(u+w)t}, \dots$ "steady state solutions"; they are non-stationary unit-torus OA trajectories
  (`isOASolution_asyncOA`) whose 3D Lorentzian expectations decay as $e^{-2|t|}$, while linearizing
  around the uniform incoherent steady state $\alpha_0 = \beta_0 = 0$ yields the pure resonant
  Volterra mode equation (`hasDerivAt_oaVelAlphaX_incoherent_perturbation`,
  `asyncPerturbedMode_volterra_eq`).
- Section 4 implies the forward transition ordering $K_1^{f,\mathrm{thick}} <
  K_1^{f,\mathrm{thin}} < K_1^{f,\mathrm{sync}}$ generically, whereas $K_1^{f,\mathrm{thick}} =
  K_1^{f,\mathrm{thin}}$ at $J = 8$ (`thinWaveForwardK1_eight`) and $K_1^{f,\mathrm{thin}} <
  K_1^{f,\mathrm{sync}}$ holds for $J > 4$ iff $J > 4 + 2\sqrt{2}$
  (`thinWaveForwardK1_lt_syncForwardK1`).
-/

@[expose] public section

namespace Papers.arxiv_2504_16599

open Dynamics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

/-! ### 1. Nonidentical Async State, First-Order OA Perturbation, and Lorentzian Decay -/

section AsyncState

/-- Unperturbed rotating Ott–Antonsen amplitude $\alpha_{x,0}(u, w, t) = e^{-i (u + w) t}$. -/
noncomputable def asyncOAAlphaX0 (u w t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((u + w) * t : ℝ) : ℂ))
/-- Unperturbed rotating Ott–Antonsen amplitude $\beta_{x,0}(u, w, t) = e^{-i (u - w) t}$. -/
noncomputable def asyncOABetaX0 (u w t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((u - w) * t : ℝ) : ℂ))
/-- Unperturbed rotating Ott–Antonsen amplitude $\alpha_{y,0}(v, w, t) = e^{-i (v + w) t}$. -/
noncomputable def asyncOAAlphaY0 (v w t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((v + w) * t : ℝ) : ℂ))
/-- Unperturbed rotating Ott–Antonsen amplitude $\beta_{y,0}(v, w, t) = e^{-i (v - w) t}$. -/
noncomputable def asyncOABetaY0 (v w t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((v - w) * t : ℝ) : ℂ))

theorem asyncOAAlphaX0_def (u w t : ℝ) :
    asyncOAAlphaX0 u w t = Complex.exp (-Complex.I * (((u + w) * t : ℝ) : ℂ)) := rfl
theorem asyncOABetaX0_def (u w t : ℝ) :
    asyncOABetaX0 u w t = Complex.exp (-Complex.I * (((u - w) * t : ℝ) : ℂ)) := rfl
theorem asyncOAAlphaY0_def (v w t : ℝ) :
    asyncOAAlphaY0 v w t = Complex.exp (-Complex.I * (((v + w) * t : ℝ) : ℂ)) := rfl
theorem asyncOABetaY0_def (v w t : ℝ) :
    asyncOABetaY0 v w t = Complex.exp (-Complex.I * (((v - w) * t : ℝ) : ℂ)) := rfl

private lemma norm_exp_neg_I_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma hasDerivAt_ofReal_complex (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
  (Complex.ofRealCLM.hasDerivAt (x := t)).congr_deriv (by simp)

private lemma hasDerivAt_exp_neg_I_mul (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ((ω * s : ℝ) : ℂ)))
      (-Complex.I * (ω : ℂ) * Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (-Complex.I * (ω : ℂ)) * (s : ℂ)) (-Complex.I * (ω : ℂ)) t :=
    ((hasDerivAt_ofReal_complex t).const_mul (-Complex.I * (ω : ℂ))).congr_deriv (mul_one _)
  have hfun : (fun s : ℝ ↦ Complex.exp (-Complex.I * ((ω * s : ℝ) : ℂ))) =
      fun s : ℝ ↦ Complex.exp ((-Complex.I * (ω : ℂ)) * (s : ℂ)) := by
    funext s; congr 1; push_cast; ring
  rw [hfun, show -Complex.I * ((ω * t : ℝ) : ℂ) = (-Complex.I * (ω : ℂ)) * (t : ℂ) by
    push_cast; ring, mul_comm (-Complex.I * (ω : ℂ))]
  exact hlin.cexp

/-- All four rotating async Ott–Antonsen profiles lie on the unit torus for all $(u, v, w, t)$. -/
theorem norm_asyncOA_eq_one (u v w t : ℝ) :
    ‖asyncOAAlphaX0 u w t‖ = 1 ∧ ‖asyncOABetaX0 u w t‖ = 1 ∧
      ‖asyncOAAlphaY0 v w t‖ = 1 ∧ ‖asyncOABetaY0 v w t‖ = 1 :=
  ⟨norm_exp_neg_I_ofReal _, norm_exp_neg_I_ofReal _,
    norm_exp_neg_I_ofReal _, norm_exp_neg_I_ofReal _⟩

/-- Exact continuity-equation closure (`continuityFourierResidual = 0`) for the rotating async OA
ansatz across all harmonics $(n, m, l, p) \in \mathbb{N}^4$ at zero order parameters. -/
theorem continuityFourierResidual_asyncOA_eq_zero (J K₁ K₂ u v w t : ℝ) (n m l p : ℕ) :
    continuityFourierResidual J K₁ K₂ (u + w) (u - w) (v + w) (v - w) 0 0 0 0 0 0 0 0
      (asyncOAAlphaX0 u w t) (asyncOABetaX0 u w t) (asyncOAAlphaY0 v w t) (asyncOABetaY0 v w t)
      (-Complex.I * ((u + w : ℝ) : ℂ) * asyncOAAlphaX0 u w t)
      (-Complex.I * ((u - w : ℝ) : ℂ) * asyncOABetaX0 u w t)
      (-Complex.I * ((v + w : ℝ) : ℂ) * asyncOAAlphaY0 v w t)
      (-Complex.I * ((v - w : ℝ) : ℂ) * asyncOABetaY0 v w t) n m l p = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := norm_asyncOA_eq_one u v w t
  simpa using continuityFourierResidual_eq_zero_of_unit_torus J K₁ K₂ (u + w) (u - w) (v + w)
    (v - w) 0 0 0 0 0 0 0 0 h1 h2 h3 h4 n m l p

/-- The rotating async profiles `(asyncOAAlphaX0, asyncOABetaX0, asyncOAAlphaY0, asyncOABetaY0)`
form an exact global trajectory solution of the OA equations at zero order parameters. -/
theorem isOASolution_asyncOA (J K₁ K₂ u v w : ℝ) :
    IsOASolution J K₁ K₂ (u + w) (u - w) (v + w) (v - w) 0 0 0 0 0 0 0 0
      (asyncOAAlphaX0 u w) (asyncOABetaX0 u w) (asyncOAAlphaY0 v w) (asyncOABetaY0 v w) :=
  fun t ↦ by
    simp only [Pi.zero_apply, oaVelAlphaX_zero_orderParams, oaVelBetaX_zero_orderParams,
      oaVelAlphaY_zero_orderParams, oaVelBetaY_zero_orderParams]
    exact ⟨hasDerivAt_exp_neg_I_mul (u + w) t, hasDerivAt_exp_neg_I_mul (u - w) t,
      hasDerivAt_exp_neg_I_mul (v + w) t, hasDerivAt_exp_neg_I_mul (v - w) t⟩

private lemma star_exp_neg_I_ofReal (r : ℝ) :
    star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    neg_neg]

private lemma integral_star_asyncOA_lor3D_aux (Δu Δv Δw : ℝ≥0) {f : ℝ × ℝ × ℝ → ℝ}
    {a b d γ : ℝ} (t : ℝ) (hf : ∀ p : ℝ × ℝ × ℝ, f p = a * p.1 + b * p.2.1 + d * p.2.2)
    (hγ : |a| * (Δu : ℝ) + |b| * (Δv : ℝ) + |d| * (Δw : ℝ) = γ) :
    ∫ p, star (Complex.exp (-Complex.I * ((f p * t : ℝ) : ℂ))) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Real.exp (-(γ * |t|)) : ℂ) := by
  simp_rw [star_exp_neg_I_ofReal, hf]
  rw [integral_exp_I_linear_lorentzian3DMeasure, hγ]

/-- Exact 3D Lorentzian expectation of $\overline{\alpha_{x,0}(u, w, t)}$, decaying as
$e^{-(\Delta_u + \Delta_w)|t|}$. -/
theorem integral_star_asyncOAAlphaX0_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) (t : ℝ) :
    ∫ p, star (asyncOAAlphaX0 p.1 p.2.2 t) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Real.exp (-(((Δu : ℝ) + (Δw : ℝ)) * |t|)) : ℂ) :=
  integral_star_asyncOA_lor3D_aux Δu Δv Δw (a := 1) (b := 0) (d := 1) t
    (fun _ ↦ by ring) (by simp)
/-- Exact 3D Lorentzian expectation of $\overline{\beta_{x,0}(u, w, t)}$, decaying as
$e^{-(\Delta_u + \Delta_w)|t|}$. -/
theorem integral_star_asyncOABetaX0_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) (t : ℝ) :
    ∫ p, star (asyncOABetaX0 p.1 p.2.2 t) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Real.exp (-(((Δu : ℝ) + (Δw : ℝ)) * |t|)) : ℂ) :=
  integral_star_asyncOA_lor3D_aux Δu Δv Δw (a := 1) (b := 0) (d := -1) t
    (fun _ ↦ by ring) (by simp)
/-- Exact 3D Lorentzian expectation of $\overline{\alpha_{y,0}(v, w, t)}$, decaying as
$e^{-(\Delta_v + \Delta_w)|t|}$. -/
theorem integral_star_asyncOAAlphaY0_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) (t : ℝ) :
    ∫ p, star (asyncOAAlphaY0 p.2.1 p.2.2 t) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Real.exp (-(((Δv : ℝ) + (Δw : ℝ)) * |t|)) : ℂ) :=
  integral_star_asyncOA_lor3D_aux Δu Δv Δw (a := 0) (b := 1) (d := 1) t
    (fun _ ↦ by ring) (by simp)
/-- Exact 3D Lorentzian expectation of $\overline{\beta_{y,0}(v, w, t)}$, decaying as
$e^{-(\Delta_v + \Delta_w)|t|}$. -/
theorem integral_star_asyncOABetaY0_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) (t : ℝ) :
    ∫ p, star (asyncOABetaY0 p.2.1 p.2.2 t) ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Real.exp (-(((Δv : ℝ) + (Δw : ℝ)) * |t|)) : ℂ) :=
  integral_star_asyncOA_lor3D_aux Δu Δv Δw (a := 0) (b := 1) (d := -1) t
    (fun _ ↦ by ring) (by simp)

/-- Unit-width 3D Lorentzian expectation of $\overline{\alpha_{x,0}(u, w, t)}$ ($= e^{-2|t|}$). -/
theorem integral_star_asyncOAAlphaX0_standardLorentzian3DMeasure (t : ℝ) :
    ∫ p, star (asyncOAAlphaX0 p.1 p.2.2 t) ∂standardLorentzian3DMeasure =
      (Real.exp (-(2 * |t|)) : ℂ) := by
  rw [standardLorentzian3DMeasure_def, integral_star_asyncOAAlphaX0_lorentzian3DMeasure]; norm_num
/-- Unit-width 3D Lorentzian expectation of $\overline{\beta_{x,0}(u, w, t)}$ ($= e^{-2|t|}$). -/
theorem integral_star_asyncOABetaX0_standardLorentzian3DMeasure (t : ℝ) :
    ∫ p, star (asyncOABetaX0 p.1 p.2.2 t) ∂standardLorentzian3DMeasure =
      (Real.exp (-(2 * |t|)) : ℂ) := by
  rw [standardLorentzian3DMeasure_def, integral_star_asyncOABetaX0_lorentzian3DMeasure]; norm_num
/-- Unit-width 3D Lorentzian expectation of $\overline{\alpha_{y,0}(v, w, t)}$ ($= e^{-2|t|}$). -/
theorem integral_star_asyncOAAlphaY0_standardLorentzian3DMeasure (t : ℝ) :
    ∫ p, star (asyncOAAlphaY0 p.2.1 p.2.2 t) ∂standardLorentzian3DMeasure =
      (Real.exp (-(2 * |t|)) : ℂ) := by
  rw [standardLorentzian3DMeasure_def, integral_star_asyncOAAlphaY0_lorentzian3DMeasure]; norm_num
/-- Unit-width 3D Lorentzian expectation of $\overline{\beta_{y,0}(v, w, t)}$ ($= e^{-2|t|}$). -/
theorem integral_star_asyncOABetaY0_standardLorentzian3DMeasure (t : ℝ) :
    ∫ p, star (asyncOABetaY0 p.2.1 p.2.2 t) ∂standardLorentzian3DMeasure =
      (Real.exp (-(2 * |t|)) : ℂ) := by
  rw [standardLorentzian3DMeasure_def, integral_star_asyncOABetaY0_lorentzian3DMeasure]; norm_num

private lemma tendsto_ofReal_exp_neg_two_abs :
    Tendsto (fun t : ℝ ↦ (Real.exp (-(2 * |t|)) : ℂ)) atTop (nhds 0) := by
  have hreal : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * t))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  have hcast : Tendsto (fun t : ℝ ↦ (Real.exp (-(2 * t)) : ℂ)) atTop (nhds ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hreal
  rw [Complex.ofReal_zero] at hcast
  exact hcast.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
    dsimp only; rw [abs_of_nonneg ht])

/-- All four unperturbed rotating async order-parameter integrals decay to $0$ as $t \to +\infty$
under `standardLorentzian3DMeasure`. -/
theorem tendsto_integral_star_asyncOA_standardLorentzian3DMeasure :
    Tendsto (fun t : ℝ ↦ ∫ p, star (asyncOAAlphaX0 p.1 p.2.2 t) ∂standardLorentzian3DMeasure)
        atTop (nhds 0) ∧
      Tendsto (fun t : ℝ ↦ ∫ p, star (asyncOABetaX0 p.1 p.2.2 t) ∂standardLorentzian3DMeasure)
        atTop (nhds 0) ∧
      Tendsto (fun t : ℝ ↦ ∫ p, star (asyncOAAlphaY0 p.2.1 p.2.2 t) ∂standardLorentzian3DMeasure)
        atTop (nhds 0) ∧
      Tendsto (fun t : ℝ ↦ ∫ p, star (asyncOABetaY0 p.2.1 p.2.2 t) ∂standardLorentzian3DMeasure)
        atTop (nhds 0) := by
  simp_rw [integral_star_asyncOAAlphaX0_standardLorentzian3DMeasure,
    integral_star_asyncOABetaX0_standardLorentzian3DMeasure,
    integral_star_asyncOAAlphaY0_standardLorentzian3DMeasure,
    integral_star_asyncOABetaY0_standardLorentzian3DMeasure]
  exact ⟨tendsto_ofReal_exp_neg_two_abs, tendsto_ofReal_exp_neg_two_abs,
    tendsto_ofReal_exp_neg_two_abs, tendsto_ofReal_exp_neg_two_abs⟩

/-! #### First-order $\epsilon$-perturbation, $K_2$-independence, and Volterra mode stability -/

/-- Exact $O(\epsilon)$ directional derivative of `oaVelAlphaX` around the rotating async profile
`asyncOA*`, independent of $K_2$, $(W_2^\pm, Z_2^\pm)$, and $(\beta_{x,1}, \alpha_{y,1},
\beta_{y,1})$. -/
noncomputable def asyncLinearizedVelAlphaX (J K₁ u v w t : ℝ) (w1p w1m z1p z1m αx1 : ℂ) : ℂ :=
  -Complex.I * ((u + w : ℝ) : ℂ) * αx1 +
    (((J + K₁) / 4 : ℝ) : ℂ) * (star w1p - w1p * asyncOAAlphaX0 u w t ^ 2) +
    (((J - K₁) / 4 : ℝ) : ℂ) * asyncOAAlphaX0 u w t *
      (star w1m * star (asyncOABetaX0 u w t) - w1m * asyncOABetaX0 u w t) +
    ((K₁ / 4 : ℝ) : ℂ) * asyncOAAlphaX0 u w t *
      (star z1p * star (asyncOAAlphaY0 v w t) - z1p * asyncOAAlphaY0 v w t +
        z1m * asyncOABetaY0 v w t - star z1m * star (asyncOABetaY0 v w t))

theorem asyncLinearizedVelAlphaX_def (J K₁ u v w t : ℝ) (w1p w1m z1p z1m αx1 : ℂ) :
    asyncLinearizedVelAlphaX J K₁ u v w t w1p w1m z1p z1m αx1 =
      -Complex.I * ((u + w : ℝ) : ℂ) * αx1 +
        (((J + K₁) / 4 : ℝ) : ℂ) * (star w1p - w1p * asyncOAAlphaX0 u w t ^ 2) +
        (((J - K₁) / 4 : ℝ) : ℂ) * asyncOAAlphaX0 u w t *
          (star w1m * star (asyncOABetaX0 u w t) - w1m * asyncOABetaX0 u w t) +
        ((K₁ / 4 : ℝ) : ℂ) * asyncOAAlphaX0 u w t *
          (star z1p * star (asyncOAAlphaY0 v w t) - z1p * asyncOAAlphaY0 v w t +
            z1m * asyncOABetaY0 v w t - star z1m * star (asyncOABetaY0 v w t)) := rfl

private lemma hasDerivAt_star_eps {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun ε : ℝ ↦ star (f ε)) (star f') 0 :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hf

private lemma hasDerivAt_eps_mul (z : ℂ) : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) * z) z 0 :=
  ((hasDerivAt_ofReal_complex 0).mul_const z).congr_deriv (one_mul z)

private lemma hasDerivAt_eps_aff (a b : ℂ) : HasDerivAt (fun ε : ℝ ↦ a + (ε : ℂ) * b) b 0 :=
  ((hasDerivAt_const 0 a).add (hasDerivAt_eps_mul b)).congr_deriv (zero_add b)

private lemma hasDerivAt_eps_sq_mul (z : ℂ) : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) ^ 2 * z) 0 0 := by
  have hsq : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) * (ε : ℂ)) 0 0 :=
    ((hasDerivAt_ofReal_complex 0).mul (hasDerivAt_ofReal_complex 0)).congr_deriv (by simp)
  have hfun : (fun ε : ℝ ↦ (ε : ℂ) ^ 2 * z) = fun ε : ℝ ↦ ((ε : ℂ) * (ε : ℂ)) * z := by
    funext ε; rw [sq]
  rw [hfun]; exact (hsq.mul_const z).congr_deriv (zero_mul z)

private lemma hasDerivAt_oaCouplingHPlus_eps (J K₁ K₂ : ℝ) (w1 w2 : ℂ) :
    HasDerivAt (fun ε : ℝ ↦ oaCouplingHPlus J K₁ K₂ ((ε : ℂ) * w1) ((ε : ℂ) ^ 2 * w2))
      ((((J + K₁) / 2 : ℝ) : ℂ) * w1) 0 := by
  simp_rw [oaCouplingHPlus_def]
  have h1 := (hasDerivAt_eps_mul w1).const_mul (((J + K₁) / 2 : ℝ) : ℂ)
  have h2 := ((hasDerivAt_eps_sq_mul w2).const_mul ((K₂ / 2 : ℝ) : ℂ)).mul
    (hasDerivAt_star_eps (hasDerivAt_eps_mul w1))
  exact (h1.add h2).congr_deriv (by simp)

private lemma hasDerivAt_oaCouplingHMinus_eps (J K₁ K₂ : ℝ) (w1 w2 : ℂ) :
    HasDerivAt (fun ε : ℝ ↦ oaCouplingHMinus J K₁ K₂ ((ε : ℂ) * w1) ((ε : ℂ) ^ 2 * w2))
      ((((J - K₁) / 2 : ℝ) : ℂ) * w1) 0 := by
  simp_rw [oaCouplingHMinus_def]
  have h1 := (hasDerivAt_eps_mul w1).const_mul (((J - K₁) / 2 : ℝ) : ℂ)
  have h2 := ((hasDerivAt_eps_sq_mul w2).const_mul ((K₂ / 2 : ℝ) : ℂ)).mul
    (hasDerivAt_star_eps (hasDerivAt_eps_mul w1))
  exact (h1.sub h2).congr_deriv (by simp)

private lemma hasDerivAt_oaCouplingG_eps (K₁ K₂ : ℝ) (z1 z2 : ℂ) :
    HasDerivAt (fun ε : ℝ ↦ oaCouplingG K₁ K₂ ((ε : ℂ) * z1) ((ε : ℂ) ^ 2 * z2))
      (((K₁ / 2 : ℝ) : ℂ) * z1) 0 := by
  simp_rw [oaCouplingG_def]
  have h1 := (hasDerivAt_eps_mul z1).const_mul ((K₁ / 2 : ℝ) : ℂ)
  have h2 := ((hasDerivAt_eps_sq_mul z2).const_mul ((K₂ / 2 : ℝ) : ℂ)).mul
    (hasDerivAt_star_eps (hasDerivAt_eps_mul z1))
  exact (h1.add h2).congr_deriv (by simp)

/-- **First-order OA perturbation & $K_2$-independence theorem**: for all $K_2 \in \mathbb{R}$,
$(w_{2}^\pm, z_{2}^\pm) \in \mathbb{C}^4$, and $(\beta_{x,1}, \alpha_{y,1}, \beta_{y,1}) \in
\mathbb{C}^3$, the $\epsilon$-derivative at $\epsilon = 0$ of `oaVelAlphaX` around `asyncOA*`
equals `asyncLinearizedVelAlphaX`. -/
theorem hasDerivAt_oaVelAlphaX_async_perturbation (J K₁ K₂ u v w t : ℝ)
    (w1p w2p w1m w2m z1p z2p z1m z2m αx1 βx1 αy1 βy1 : ℂ) :
    HasDerivAt (fun ε : ℝ ↦ oaVelAlphaX J K₁ K₂ (u + w)
      ((ε : ℂ) * w1p) ((ε : ℂ) ^ 2 * w2p) ((ε : ℂ) * w1m) ((ε : ℂ) ^ 2 * w2m)
      ((ε : ℂ) * z1p) ((ε : ℂ) ^ 2 * z2p) ((ε : ℂ) * z1m) ((ε : ℂ) ^ 2 * z2m)
      (asyncOAAlphaX0 u w t + (ε : ℂ) * αx1) (asyncOABetaX0 u w t + (ε : ℂ) * βx1)
      (asyncOAAlphaY0 v w t + (ε : ℂ) * αy1) (asyncOABetaY0 v w t + (ε : ℂ) * βy1))
      (asyncLinearizedVelAlphaX J K₁ u v w t w1p w1m z1p z1m αx1) 0 := by
  simp_rw [oaVelAlphaX_def]
  have hαx := hasDerivAt_eps_aff (asyncOAAlphaX0 u w t) αx1
  have hβx := hasDerivAt_eps_aff (asyncOABetaX0 u w t) βx1
  have hαy := hasDerivAt_eps_aff (asyncOAAlphaY0 v w t) αy1
  have hβy := hasDerivAt_eps_aff (asyncOABetaY0 v w t) βy1
  have hαx_sq : HasDerivAt (fun ε : ℝ ↦ (asyncOAAlphaX0 u w t + (ε : ℂ) * αx1) ^ 2)
      (2 * asyncOAAlphaX0 u w t * αx1) 0 := by
    have hmul := hαx.mul hαx
    have hfun : (fun ε : ℝ ↦ (asyncOAAlphaX0 u w t + (ε : ℂ) * αx1) ^ 2) =
        fun ε : ℝ ↦ (asyncOAAlphaX0 u w t + (ε : ℂ) * αx1) *
          (asyncOAAlphaX0 u w t + (ε : ℂ) * αx1) := by funext ε; rw [sq]
    rw [hfun]; exact hmul.congr_deriv (by simp; ring)
  have h0 := hαx.const_mul (-Complex.I * ((u + w : ℝ) : ℂ))
  have hhP := hasDerivAt_oaCouplingHPlus_eps J K₁ K₂ w1p w2p
  have h1 := ((hasDerivAt_star_eps hhP).sub (hhP.mul hαx_sq)).const_mul (1 / 2 : ℂ)
  have hhM := hasDerivAt_oaCouplingHMinus_eps J K₁ K₂ w1m w2m
  have h2 := (hαx.div_const 2).mul
    (((hasDerivAt_star_eps hhM).mul (hasDerivAt_star_eps hβx)).sub (hhM.mul hβx))
  have hgP := hasDerivAt_oaCouplingG_eps K₁ K₂ z1p z2p
  have hgM := hasDerivAt_oaCouplingG_eps K₁ K₂ z1m z2m
  have h3 := (hαx.div_const 2).mul
    (((((hasDerivAt_star_eps hgP).mul (hasDerivAt_star_eps hαy)).sub (hgP.mul hαy)).add
      (hgM.mul hβy)).sub ((hasDerivAt_star_eps hgM).mul (hasDerivAt_star_eps hβy)))
  refine (((h0.add h1).add h2).add h3).congr_deriv ?_
  rw [asyncLinearizedVelAlphaX_def]
  simp; ring

/-- Around the uniform incoherent steady state $(\alpha_0, \beta_0) = 0$, the $O(\epsilon)$
perturbation of `oaVelAlphaX` decouples purely into $-i (u + w) \alpha_{x,1} + \frac{J + K_1}{4}
\overline{w_1^+}$. -/
theorem hasDerivAt_oaVelAlphaX_incoherent_perturbation (J K₁ K₂ u w : ℝ)
    (w1p w2p w1m w2m z1p z2p z1m z2m αx1 βx1 αy1 βy1 : ℂ) :
    HasDerivAt (fun ε : ℝ ↦ oaVelAlphaX J K₁ K₂ (u + w)
      ((ε : ℂ) * w1p) ((ε : ℂ) ^ 2 * w2p) ((ε : ℂ) * w1m) ((ε : ℂ) ^ 2 * w2m)
      ((ε : ℂ) * z1p) ((ε : ℂ) ^ 2 * z2p) ((ε : ℂ) * z1m) ((ε : ℂ) ^ 2 * z2m)
      ((ε : ℂ) * αx1) ((ε : ℂ) * βx1) ((ε : ℂ) * αy1) ((ε : ℂ) * βy1))
      (-Complex.I * ((u + w : ℝ) : ℂ) * αx1 + (((J + K₁) / 4 : ℝ) : ℂ) * star w1p) 0 := by
  simp_rw [oaVelAlphaX_def]
  have hαx := hasDerivAt_eps_mul αx1
  have hβx := hasDerivAt_eps_mul βx1
  have hαy := hasDerivAt_eps_mul αy1
  have hβy := hasDerivAt_eps_mul βy1
  have hαx_sq : HasDerivAt (fun ε : ℝ ↦ ((ε : ℂ) * αx1) ^ 2) 0 0 := by
    have hfun : (fun ε : ℝ ↦ ((ε : ℂ) * αx1) ^ 2) = fun ε : ℝ ↦ ((ε : ℂ) * αx1) * ((ε : ℂ) * αx1) :=
      by funext ε; rw [sq]
    rw [hfun]; exact (hαx.mul hαx).congr_deriv (by simp)
  have h0 := hαx.const_mul (-Complex.I * ((u + w : ℝ) : ℂ))
  have hhP := hasDerivAt_oaCouplingHPlus_eps J K₁ K₂ w1p w2p
  have h1 := ((hasDerivAt_star_eps hhP).sub (hhP.mul hαx_sq)).const_mul (1 / 2 : ℂ)
  have hhM := hasDerivAt_oaCouplingHMinus_eps J K₁ K₂ w1m w2m
  have h2 := (hαx.div_const 2).mul
    (((hasDerivAt_star_eps hhM).mul (hasDerivAt_star_eps hβx)).sub (hhM.mul hβx))
  have hgP := hasDerivAt_oaCouplingG_eps K₁ K₂ z1p z2p
  have hgM := hasDerivAt_oaCouplingG_eps K₁ K₂ z1m z2m
  have h3 := (hαx.div_const 2).mul
    (((((hasDerivAt_star_eps hgP).mul (hasDerivAt_star_eps hαy)).sub (hgP.mul hαy)).add
      (hgM.mul hβy)).sub ((hasDerivAt_star_eps hgM).mul (hasDerivAt_star_eps hβy)))
  refine (((h0.add h1).add h2).add h3).congr_deriv ?_
  simp; ring

/-- Exponential growth/decay rate $(J + K_1 - 8) / 4$ of first-order rainbow order-parameter
perturbations around the nonidentical async state under unit-width Lorentzian disorder. -/
noncomputable def nonidenticalAsyncEigenvalue (J K₁ : ℝ) : ℝ := (J + K₁ - 8) / 4
theorem nonidenticalAsyncEigenvalue_def (J K₁ : ℝ) :
    nonidenticalAsyncEigenvalue J K₁ = (J + K₁ - 8) / 4 := rfl

/-- Linear stability predicate `nonidenticalAsyncEigenvalue J K₁ < 0` ($J + K_1 < 8$) for the
nonidentical async state. -/
def IsNonidenticalAsyncStable (J K₁ : ℝ) : Prop := nonidenticalAsyncEigenvalue J K₁ < 0

@[simp, grind =] theorem isNonidenticalAsyncStable_iff (J K₁ : ℝ) :
    IsNonidenticalAsyncStable J K₁ ↔ J + K₁ < 8 := by
  change (J + K₁ - 8) / 4 < 0 ↔ J + K₁ < 8; constructor <;> intro h <;> linarith

/-- Nonidentical async stability $J + K_1 < 8$ coincides with lying strictly below the thick
phase-wave forward bifurcation boundary $K_1 < \mathrm{thickWaveForwardK1}(J)$. -/
theorem isNonidenticalAsyncStable_iff_lt_thickWaveForward (J K₁ : ℝ) :
    IsNonidenticalAsyncStable J K₁ ↔ K₁ < thickWaveForwardK1 J := by
  rw [isNonidenticalAsyncStable_iff, thickWaveForwardK1_def]; constructor <;> intro h <;> linarith

/-- Positive and negative witnesses showing `IsNonidenticalAsyncStable` is nontrivial on
$\mathbb{R}^2$. -/
theorem exists_isNonidenticalAsyncStable_and_not :
    (∃ K₁ : ℝ, IsNonidenticalAsyncStable 0 K₁) ∧ (∃ K₁ : ℝ, ¬ IsNonidenticalAsyncStable 0 K₁) :=
  ⟨⟨0, by simp⟩, ⟨8, by simp⟩⟩

/-- Perturbed rainbow order-parameter eigenmode $W_1^{+(1)}(t) = c \, e^{((J + K_1 - 8) / 4) t}$. -/
noncomputable def asyncPerturbedMode (J K₁ : ℝ) (c : ℂ) (t : ℝ) : ℂ :=
  c * (Real.exp (nonidenticalAsyncEigenvalue J K₁ * t) : ℂ)
theorem asyncPerturbedMode_def (J K₁ : ℝ) (c : ℂ) (t : ℝ) :
    asyncPerturbedMode J K₁ c t = c * (Real.exp (nonidenticalAsyncEigenvalue J K₁ * t) : ℂ) := rfl

/-- Exact ODE $\frac{d}{dt} W_1^{+(1)} = \frac{J + K_1 - 8}{4} W_1^{+(1)}$ for
`asyncPerturbedMode`. -/
theorem hasDerivAt_asyncPerturbedMode (J K₁ : ℝ) (c : ℂ) (t : ℝ) :
    HasDerivAt (asyncPerturbedMode J K₁ c)
      (((nonidenticalAsyncEigenvalue J K₁ : ℝ) : ℂ) * asyncPerturbedMode J K₁ c t) t := by
  set lam := nonidenticalAsyncEigenvalue J K₁
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).exp
  have hcast : HasDerivAt (fun s : ℝ ↦ (Real.exp (lam * s) : ℂ))
      (((lam * Real.exp (lam * t) : ℝ)) : ℂ) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hexp)
  refine (hcast.const_mul c).congr_deriv ?_
  rw [asyncPerturbedMode_def]; push_cast; ring

/-- Exact 3D Lorentzian propagator integral $\int e^{i(u+w)(t-s)} d\mu = e^{-2(t-s)}$ for $s \le t$.
-/
theorem integral_lorentzian_propagator_of_le {s t : ℝ} (hst : s ≤ t) :
    ∫ p, Complex.exp (Complex.I * (((p.1 + p.2.2) * (t - s) : ℝ) : ℂ))
        ∂standardLorentzian3DMeasure = (Real.exp (-(2 * (t - s))) : ℂ) := by
  have h := integral_exp_I_linear_standardLorentzian3DMeasure 1 0 1 (t - s)
  have hfun : (fun p : ℝ × ℝ × ℝ ↦
      Complex.exp (Complex.I * (((p.1 + p.2.2) * (t - s) : ℝ) : ℂ))) =
    fun p ↦ Complex.exp (Complex.I * (((1 * p.1 + 0 * p.2.1 + 1 * p.2.2) * (t - s) : ℝ) : ℂ)) := by
    funext p; congr 3; ring
  rw [hfun, h, abs_of_nonneg (sub_nonneg.mpr hst)]; norm_num

/-- **Exact Lorentzian Volterra convolution identity**: `asyncPerturbedMode` solves the
self-consistent Volterra equation $W(t) = c \, e^{-2 t} + \frac{J + K_1}{4} \int_0^t e^{-2(t-s)}
W(s)\,ds$ for all $t \in \mathbb{R}$. -/
theorem asyncPerturbedMode_volterra_eq (J K₁ : ℝ) (c : ℂ) (t : ℝ) :
    asyncPerturbedMode J K₁ c t = c * (Real.exp (-(2 * t)) : ℂ) +
      (((J + K₁) / 4 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t,
        (Real.exp (-(2 * (t - s))) : ℂ) * asyncPerturbedMode J K₁ c s := by
  set a : ℝ := (J + K₁) / 4
  have hint_eq : (fun s : ℝ ↦ (Real.exp (-(2 * (t - s))) : ℂ) * asyncPerturbedMode J K₁ c s) =
      fun s : ℝ ↦ (c * (Real.exp (-(2 * t)) : ℂ)) * (Real.exp (a * s) : ℂ) := by
    funext s; rw [asyncPerturbedMode_def, nonidenticalAsyncEigenvalue_def]
    have hexp : -(2 * (t - s)) + (J + K₁ - 8) / 4 * s = -(2 * t) + a * s := by dsimp [a]; ring
    rw [mul_left_comm _ c, ← Complex.ofReal_mul, ← Real.exp_add, hexp, Real.exp_add,
      Complex.ofReal_mul, mul_assoc]
  rw [intervalIntegral.integral_congr fun s _ ↦ congrFun hint_eq s,
    intervalIntegral.integral_const_mul]
  have hftc : (∫ s in (0 : ℝ)..t, a * Real.exp (a * s)) = Real.exp (a * t) - 1 := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * s)) s := fun s _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul a).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 t), mul_zero, Real.exp_zero]
  have hc_int : ((a : ℂ) * ∫ s in (0 : ℝ)..t, (Real.exp (a * s) : ℂ)) =
      ((Real.exp (a * t) - 1 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcast : (fun s : ℝ ↦ (a : ℂ) * (Real.exp (a * s) : ℂ)) =
        fun s : ℝ ↦ (((a * Real.exp (a * s) : ℝ)) : ℂ) := by funext s; push_cast; rfl
    rw [hcast, intervalIntegral.integral_ofReal, hftc]
  have hrearr : c * (Real.exp (-(2 * t)) : ℂ) +
      (a : ℂ) * (c * (Real.exp (-(2 * t)) : ℂ) * ∫ s in (0 : ℝ)..t, (Real.exp (a * s) : ℂ)) =
      c * (Real.exp (-(2 * t)) : ℂ) *
        (1 + (a : ℂ) * ∫ s in (0 : ℝ)..t, (Real.exp (a * s) : ℂ)) := by ring
  rw [show (((J + K₁) / 4 : ℝ) : ℂ) = (a : ℂ) from rfl, hrearr, hc_int]
  rw [show (1 : ℂ) + ((Real.exp (a * t) - 1 : ℝ) : ℂ) = (Real.exp (a * t) : ℂ) by push_cast; ring,
    mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, asyncPerturbedMode_def,
    nonidenticalAsyncEigenvalue_def]
  congr 3; dsimp [a]; ring

/-- For $t \ge 0$, `asyncPerturbedMode` satisfies the Volterra convolution equation directly against
the 3D Lorentzian oscillatory propagator. -/
theorem asyncPerturbedMode_volterra_propagator_eq (J K₁ : ℝ) (c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    asyncPerturbedMode J K₁ c t =
      c * (∫ p, star (asyncOAAlphaX0 p.1 p.2.2 t) ∂standardLorentzian3DMeasure) +
        (((J + K₁) / 4 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t,
          (∫ p, Complex.exp (Complex.I * (((p.1 + p.2.2) * (t - s) : ℝ) : ℂ))
            ∂standardLorentzian3DMeasure) * asyncPerturbedMode J K₁ c s := by
  rw [integral_star_asyncOAAlphaX0_standardLorentzian3DMeasure, abs_of_nonneg ht]
  have hcongr : ∫ s in (0 : ℝ)..t,
      (∫ p, Complex.exp (Complex.I * (((p.1 + p.2.2) * (t - s) : ℝ) : ℂ))
        ∂standardLorentzian3DMeasure) * asyncPerturbedMode J K₁ c s =
      ∫ s in (0 : ℝ)..t, (Real.exp (-(2 * (t - s))) : ℂ) * asyncPerturbedMode J K₁ c s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; rw [integral_lorentzian_propagator_of_le hs.2]
  rw [hcongr, ← asyncPerturbedMode_volterra_eq]

/-- **Sharp async perturbation decay theorem**: every perturbed mode `asyncPerturbedMode J K₁ c`
decays to $0$ as $t \to +\infty$ if and only if `IsNonidenticalAsyncStable J K₁` ($J + K_1 < 8$). -/
theorem tendsto_asyncPerturbedMode_zero_iff (J K₁ : ℝ) :
    (∀ c : ℂ, Tendsto (fun t : ℝ ↦ ‖asyncPerturbedMode J K₁ c t‖) atTop (nhds 0)) ↔
      IsNonidenticalAsyncStable J K₁ := by
  set lam := nonidenticalAsyncEigenvalue J K₁
  have hnorm : ∀ (c : ℂ) (t : ℝ), ‖asyncPerturbedMode J K₁ c t‖ = ‖c‖ * Real.exp (lam * t) :=
    fun c t ↦ by
      rw [asyncPerturbedMode_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  simp_rw [hnorm]
  refine ⟨fun h ↦ ?_, fun h c ↦ ?_⟩
  · change lam < 0; by_contra hge; rw [not_lt] at hge
    have h1 := h 1; simp only [norm_one, one_mul] at h1
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto h1 ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      Real.one_le_exp (mul_nonneg hge ht))
    linarith
  · have hlin : Tendsto (fun t : ℝ ↦ lam * t) atTop atBot :=
      (Tendsto.atTop_mul_const_of_neg h tendsto_id).congr fun t ↦ mul_comm t lam
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ‖c‖

end AsyncState

/-! ### 2. Forward Boundary Ordering, Triple Hysteresis, Benchmarks, and Mixed-State Separation -/

section PhaseDiagramAndBenchmarks

/-- Exact algebraic difference $K_1^{f,\mathrm{thin}}(J) - K_1^{f,\mathrm{thick}}(J) =
(J - 8)^2 / (2 (J - 4))$ for $J \neq 4$. -/
theorem thinWaveForwardK1_sub_thickWaveForwardK1 {J : ℝ} (hJ : J ≠ 4) :
    thinWaveForwardK1 J - thickWaveForwardK1 J = (J - 8) ^ 2 / (2 * (J - 4)) := by
  rw [thinWaveForwardK1_def, thickWaveForwardK1_def]
  field_simp [sub_ne_zero.mpr hJ]; ring

/-- At $J = 8$, the thin and thick phase-wave forward boundaries meet tangentially at $K_1 = 0$. -/
theorem thinWaveForwardK1_eight : thinWaveForwardK1 8 = thickWaveForwardK1 8 := by
  rw [thinWaveForwardK1_def, thickWaveForwardK1_def]; norm_num

/-- For $J > 4$ with $J \neq 8$, the thick phase-wave forward boundary lies strictly below the thin
phase-wave forward boundary. -/
theorem thickWaveForwardK1_lt_thinWaveForwardK1 {J : ℝ} (hJ : 4 < J) (hJ8 : J ≠ 8) :
    thickWaveForwardK1 J < thinWaveForwardK1 J := by
  rw [← sub_pos, thinWaveForwardK1_sub_thickWaveForwardK1 hJ.ne']
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hJ8)) (by linarith)

/-- Exact algebraic difference $K_1^{f,\mathrm{sync}}(J) - K_1^{f,\mathrm{thin}}(J) =
J ((J - 4)^2 - 8) / (2 (J - 2) (J - 4))$ for $J \neq 2, 4$. -/
theorem syncForwardK1_sub_thinWaveForwardK1 {J : ℝ} (hJ2 : J ≠ 2) (hJ4 : J ≠ 4) :
    syncForwardK1 J - thinWaveForwardK1 J = J * ((J - 4) ^ 2 - 8) / (2 * (J - 2) * (J - 4)) := by
  rw [syncForwardK1_def, thinWaveForwardK1_def]
  field_simp [sub_ne_zero.mpr hJ2, sub_ne_zero.mpr hJ4]; ring

/-- For $J > 4 + 2\sqrt{2}$, the thin phase-wave forward boundary lies strictly below the sync
forward boundary. -/
theorem thinWaveForwardK1_lt_syncForwardK1 {J : ℝ} (hJ : 4 + 2 * Real.sqrt 2 < J) :
    thinWaveForwardK1 J < syncForwardK1 J := by
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hJ4 : 4 < J := by linarith
  have hJ2 : 2 < J := by linarith
  rw [← sub_pos, syncForwardK1_sub_thinWaveForwardK1 hJ2.ne' hJ4.ne']
  have hsq : 8 < (J - 4) ^ 2 := by
    have hsub : 2 * Real.sqrt 2 < J - 4 := by linarith
    have hmul := mul_self_lt_mul_self (by positivity) hsub
    have h8 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
      calc (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 4 * Real.sqrt 2 ^ 2 := by ring
        _ = 8 := by rw [Real.sq_sqrt two_pos.le]; norm_num
    linarith
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

/-- For all $J > 8$, the three forward transition boundaries are strictly ordered:
$K_1^{f,\mathrm{thick}}(J) < K_1^{f,\mathrm{thin}}(J) < K_1^{f,\mathrm{sync}}(J)$. -/
theorem forward_boundaries_strict_order {J : ℝ} (hJ : 8 < J) :
    thickWaveForwardK1 J < thinWaveForwardK1 J ∧ thinWaveForwardK1 J < syncForwardK1 J := by
  have hrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨thickWaveForwardK1_lt_thinWaveForwardK1 (by linarith) hJ.ne',
    thinWaveForwardK1_lt_syncForwardK1 (by linarith)⟩

/-! #### Figure 4 (`(J, K₂) = (20, 12)`): Abrupt Transitions and Three Hysteresis Regions -/

/-- Exact forward thresholds and supercritical $K_2 > K_2^c$ conditions at $(J, K_2) = (20, 12)$. -/
theorem fig4_forward_and_crit_values :
    thickWaveForwardK1 20 = -12 ∧ thinWaveForwardK1 20 = -15 / 2 ∧ syncForwardK1 20 = 10 / 9 ∧
      thickWaveCritK2 < 12 ∧ thinWaveCritK2 20 < 12 ∧ syncCritK2 20 < 12 := by
  rw [thickWaveForwardK1_def, thinWaveForwardK1_def, syncForwardK1_def, thickWaveCritK2_def,
    thinWaveCritK2_def, syncCritK2_def]; norm_num

private lemma fig4_backward_bounds :
    -25 / 2 < thickWaveBackwardK1 20 12 ∧ thickWaveBackwardK1 20 12 < -62 / 5 ∧
      -197 / 20 < thinWaveBackwardK1 20 12 ∧ thinWaveBackwardK1 20 12 < -49 / 5 ∧
      -39 / 10 < syncBackwardK1 20 12 ∧ syncBackwardK1 20 12 < -19 / 5 := by
  have hs24_lo : (39 / 8 : ℝ) < Real.sqrt 24 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 39 / 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs24_hi : Real.sqrt 24 < 49 / 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 49 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs12_lo : (69 / 20 : ℝ) < Real.sqrt 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 69 / 20)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs12_hi : Real.sqrt 12 < 7 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [thickWaveBackwardK1_def, thinWaveBackwardK1_def, syncBackwardK1_def]
  rw [show (2 : ℝ) * 12 = 24 by norm_num]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Strict 6-point separation of backward and forward transition thresholds at $(20, 12)$,
partitioning parameter space into three disjoint hysteresis intervals. -/
theorem fig4_hysteresis_chain_order :
    thickWaveBackwardK1 20 12 < thickWaveForwardK1 20 ∧
      thickWaveForwardK1 20 < thinWaveBackwardK1 20 12 ∧
      thinWaveBackwardK1 20 12 < thinWaveForwardK1 20 ∧
      thinWaveForwardK1 20 < syncBackwardK1 20 12 ∧
      syncBackwardK1 20 12 < syncForwardK1 20 := by
  obtain ⟨h1, h2, h3, _, _, _⟩ := fig4_forward_and_crit_values
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := fig4_backward_bounds
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Bistable-I theorem** at $(J, K_2) = (20, 12)$ (witnessed at $K_1 = -121 / 10$): in
$(K_1^{b,\mathrm{thick}}, K_1^{f,\mathrm{thick}})$, the async state is linearly stable AND two
positive thick-wave branches coexist, while neither thin-wave nor sync OA branches exist. -/
theorem fig4_bistable_I :
    (thickWaveBackwardK1 20 12 < -121 / 10 ∧ (-121 / 10 : ℝ) < thickWaveForwardK1 20) ∧
      ∀ K₁ : ℝ, thickWaveBackwardK1 20 12 < K₁ → K₁ < thickWaveForwardK1 20 →
        IsNonidenticalAsyncStable 20 K₁ ∧
          0 < thickWaveBranchMinus 20 K₁ 12 ∧
          thickWaveBranchMinus 20 K₁ 12 < thickWaveBranchPlus 20 K₁ 12 ∧
          IsNonidenticalThickWaveOrderParam 20 K₁ 12 (thickWaveBranchMinus 20 K₁ 12) ∧
          IsNonidenticalThickWaveOrderParam 20 K₁ 12 (thickWaveBranchPlus 20 K₁ 12) ∧
          (¬ ∃ S : ℝ, IsNonidenticalThinWaveOrderParam 20 K₁ 12 S) ∧
          (¬ ∃ S : ℝ, IsNonidenticalSyncOrderParam 20 K₁ 12 S) := by
  obtain ⟨hf1, _, _, hc1, _, _⟩ := fig4_forward_and_crit_values
  obtain ⟨_, b2, _, _, _, _⟩ := fig4_backward_bounds
  obtain ⟨_, c2, c3, c4, _⟩ := fig4_hysteresis_chain_order
  refine ⟨⟨by linarith, by linarith⟩, fun K₁ hk1 hk2 ↦ ?_⟩
  obtain ⟨hm_pos, hlt, hPm, hPp⟩ := (thickWaveBranch_two_coexist_iff 20 K₁ hc1).1.mpr ⟨hk1, hk2⟩
  exact ⟨(isNonidenticalAsyncStable_iff_lt_thickWaveForward 20 K₁).mpr hk2,
    hm_pos, hlt, hPm, hPp,
    not_exists_isNonidenticalThinWaveOrderParam_of_lt_backward (by norm_num) (by linarith),
    not_exists_isNonidenticalSyncOrderParam_of_lt_backward (by norm_num) (by linarith)⟩

/-- **Bistable-II theorem** at $(J, K_2) = (20, 12)$ (witnessed at $K_1 = -9$): in
$(K_1^{b,\mathrm{thin}}, K_1^{f,\mathrm{thin}})$, a unique supercritical thick-wave branch coexists
with two positive thin-wave branches, while no sync OA branch exists. -/
theorem fig4_bistable_II :
    (thinWaveBackwardK1 20 12 < -9 ∧ (-9 : ℝ) < thinWaveForwardK1 20) ∧
      ∀ K₁ : ℝ, thinWaveBackwardK1 20 12 < K₁ → K₁ < thinWaveForwardK1 20 →
        (∃! S : ℝ, IsNonidenticalThickWaveOrderParam 20 K₁ 12 S) ∧
          0 < thinWaveBranchMinus 20 K₁ 12 ∧
          thinWaveBranchMinus 20 K₁ 12 < thinWaveBranchPlus 20 K₁ 12 ∧
          IsNonidenticalThinWaveOrderParam 20 K₁ 12 (thinWaveBranchMinus 20 K₁ 12) ∧
          IsNonidenticalThinWaveOrderParam 20 K₁ 12 (thinWaveBranchPlus 20 K₁ 12) ∧
          (¬ ∃ S : ℝ, IsNonidenticalSyncOrderParam 20 K₁ 12 S) := by
  obtain ⟨_, hf2, _, _, hc2, _⟩ := fig4_forward_and_crit_values
  obtain ⟨_, _, _, b4, _, _⟩ := fig4_backward_bounds
  obtain ⟨_, c2, _, c4, _⟩ := fig4_hysteresis_chain_order
  refine ⟨⟨by linarith, by linarith⟩, fun K₁ hk1 hk2 ↦ ?_⟩
  obtain ⟨hm_pos, hlt, hPm, hPp⟩ :=
    (thinWaveBranch_two_coexist_iff (by norm_num) hc2).1.mpr ⟨hk1, hk2⟩
  exact ⟨(existsUnique_isNonidenticalThickWaveOrderParam_of_forward 20 (by norm_num)
      (by linarith)).2,
    hm_pos, hlt, hPm, hPp,
    not_exists_isNonidenticalSyncOrderParam_of_lt_backward (by norm_num) (by linarith)⟩

/-- **Bistable-III theorem** at $(J, K_2) = (20, 12)$ (witnessed at $K_1 = 0$): in
$(K_1^{b,\mathrm{sync}}, K_1^{f,\mathrm{sync}})$, unique supercritical thick-wave and thin-wave
branches coexist with two positive sync branches. -/
theorem fig4_bistable_III :
    (syncBackwardK1 20 12 < 0 ∧ (0 : ℝ) < syncForwardK1 20) ∧
      ∀ K₁ : ℝ, syncBackwardK1 20 12 < K₁ → K₁ < syncForwardK1 20 →
        (∃! S : ℝ, IsNonidenticalThickWaveOrderParam 20 K₁ 12 S) ∧
          (∃! S : ℝ, IsNonidenticalThinWaveOrderParam 20 K₁ 12 S) ∧
          0 < syncBranchMinus 20 K₁ 12 ∧
          syncBranchMinus 20 K₁ 12 < syncBranchPlus 20 K₁ 12 ∧
          IsNonidenticalSyncOrderParam 20 K₁ 12 (syncBranchMinus 20 K₁ 12) ∧
          IsNonidenticalSyncOrderParam 20 K₁ 12 (syncBranchPlus 20 K₁ 12) := by
  obtain ⟨_, _, hf3, _, _, hc3⟩ := fig4_forward_and_crit_values
  obtain ⟨_, _, _, _, _, b6⟩ := fig4_backward_bounds
  obtain ⟨_, c2, c3, c4, _⟩ := fig4_hysteresis_chain_order
  refine ⟨⟨by linarith, by linarith⟩, fun K₁ hk1 hk2 ↦ ?_⟩
  obtain ⟨hm_pos, hlt, hPm, hPp⟩ :=
    (syncBranch_two_coexist_iff (by norm_num) hc3).1.mpr ⟨hk1, hk2⟩
  exact ⟨(existsUnique_isNonidenticalThickWaveOrderParam_of_forward 20 (by norm_num)
      (by linarith)).2,
    (existsUnique_isNonidenticalThinWaveOrderParam_of_forward (by norm_num) (by norm_num)
      (by linarith)).2,
    hm_pos, hlt, hPm, hPp⟩

/-! #### Figure 10 (`(J, K₂) = (15, 10)`): Collective State Benchmarks -/

private lemma fig10_backward_lower_bounds :
    -36 / 5 < thickWaveBackwardK1 15 10 ∧ -89 / 15 < thinWaveBackwardK1 15 10 ∧
      -37 / 15 < syncBackwardK1 15 10 := by
  have hs20 : (89 / 20 : ℝ) < Real.sqrt 20 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 89 / 20)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs10 : (31 / 10 : ℝ) < Real.sqrt 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [thickWaveBackwardK1_def, thinWaveBackwardK1_def, syncBackwardK1_def,
    show (2 : ℝ) * 10 = 20 by norm_num]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Async benchmark at $(J, K_1, K_2) = (15, -9, 10)$: the async state is linearly stable and no
thick-wave, thin-wave, or sync positive OA branch exists. -/
theorem fig10_async_benchmark :
    IsNonidenticalAsyncStable 15 (-9) ∧
      (¬ ∃ S : ℝ, IsNonidenticalThickWaveOrderParam 15 (-9) 10 S) ∧
      (¬ ∃ S : ℝ, IsNonidenticalThinWaveOrderParam 15 (-9) 10 S) ∧
      (¬ ∃ S : ℝ, IsNonidenticalSyncOrderParam 15 (-9) 10 S) := by
  obtain ⟨b1, b2, b3⟩ := fig10_backward_lower_bounds
  exact ⟨by rw [isNonidenticalAsyncStable_iff]; norm_num,
    not_exists_isNonidenticalThickWaveOrderParam_of_lt_backward 15 (by norm_num) (by linarith),
    not_exists_isNonidenticalThinWaveOrderParam_of_lt_backward (by norm_num) (by linarith),
    not_exists_isNonidenticalSyncOrderParam_of_lt_backward (by norm_num) (by linarith)⟩

/-- Thick phase-wave benchmark at $(J, K_1, K_2) = (15, -7, 10)$: `thickWaveBranchPlus 15 (-7) 10`
solves `IsNonidenticalThickWaveOrderParam` while neither thin-wave nor sync OA branches exist. -/
theorem fig10_thickWave_benchmark :
    IsNonidenticalThickWaveOrderParam 15 (-7) 10 (thickWaveBranchPlus 15 (-7) 10) ∧
      (¬ ∃ S : ℝ, IsNonidenticalThinWaveOrderParam 15 (-7) 10 S) ∧
      (¬ ∃ S : ℝ, IsNonidenticalSyncOrderParam 15 (-7) 10 S) := by
  obtain ⟨_, b2, b3⟩ := fig10_backward_lower_bounds
  have hforw : thickWaveForwardK1 15 = -7 := by rw [thickWaveForwardK1_def]; norm_num
  have hthick := (isNonidenticalThickWaveOrderParam_at_forward_of_crit_lt 15
    (K₂ := 10) (by rw [thickWaveCritK2_def]; norm_num)).2
  rw [hforw] at hthick
  exact ⟨hthick,
    not_exists_isNonidenticalThinWaveOrderParam_of_lt_backward (by norm_num) (by linarith),
    not_exists_isNonidenticalSyncOrderParam_of_lt_backward (by norm_num) (by linarith)⟩

/-- Thin phase-wave benchmark at $(J, K_1, K_2) = (15, -4, 10)$: `thinWaveBranchPlus 15 (-4) 10`
solves `IsNonidenticalThinWaveOrderParam` while no sync OA branch exists. -/
theorem fig10_thinWave_benchmark :
    IsNonidenticalThinWaveOrderParam 15 (-4) 10 (thinWaveBranchPlus 15 (-4) 10) ∧
      (¬ ∃ S : ℝ, IsNonidenticalSyncOrderParam 15 (-4) 10 S) := by
  obtain ⟨_, _, b3⟩ := fig10_backward_lower_bounds
  have hthin := (existsUnique_isNonidenticalThinWaveOrderParam_of_forward (J := 15) (K₁ := -4)
    (K₂ := 10) (by norm_num) (by norm_num) (by rw [thinWaveForwardK1_def]; norm_num)).1
  exact ⟨hthin,
    not_exists_isNonidenticalSyncOrderParam_of_lt_backward (by norm_num) (by linarith)⟩

/-- Sync benchmark at $(J, K_1, K_2) = (15, 2, 10)$: a unique nonidentical sync branch exists. -/
theorem fig10_sync_benchmark : ∃! S : ℝ, IsNonidenticalSyncOrderParam 15 2 10 S :=
  (existsUnique_isNonidenticalSyncOrderParam_of_forward (by norm_num) (by norm_num)
    (by rw [syncForwardK1_def]; norm_num)).2

/-! #### Mixed-State Order-Parameter Separation from Stationary OA Branches -/

/-- Any order-parameter tuple $(S_1^+, S_1^-, T_1^+, T_1^-)$ realized by a nonidentical sync
branch $(S, S, S, S)$, thin phase-wave branch $(S, 0, S, 0)$, or thick phase-wave branch
$(S, 0, 0, 0)$ is strictly disjoint from all three mixed-state order-parameter classes. -/
theorem nonidenticalOABranches_not_mixedOrderParams {J K₁ K₂ sPlus sMinus tPlus tMinus : ℝ}
    (h : (∃ S : ℝ, IsNonidenticalSyncOrderParam J K₁ K₂ S ∧
          sPlus = S ∧ sMinus = S ∧ tPlus = S ∧ tMinus = S) ∨
        (∃ S : ℝ, IsNonidenticalThinWaveOrderParam J K₁ K₂ S ∧
          sPlus = S ∧ sMinus = 0 ∧ tPlus = S ∧ tMinus = 0) ∨
        (∃ S : ℝ, IsNonidenticalThickWaveOrderParam J K₁ K₂ S ∧
          sPlus = S ∧ sMinus = 0 ∧ tPlus = 0 ∧ tMinus = 0)) :
    ¬ IsMixedTypeIOrderParams sPlus sMinus tPlus tMinus ∧
      ¬ IsMixedTypeIIOrderParams sPlus sMinus tPlus tMinus ∧
      ¬ IsMixedTypeIIIOrderParams sPlus sMinus tPlus tMinus := by
  rcases h with ⟨S, hS, rfl, rfl, rfl, rfl⟩ | ⟨S, hS, rfl, rfl, rfl, rfl⟩ |
    ⟨S, hS, rfl, rfl, rfl, rfl⟩
  · exact hS.lt_one_and_orderParams.2.not_other_regimes.2.2.2
  · exact hS.lt_one_and_orderParams.2.not_other_regimes.2
  · exact hS.lt_one_and_orderParams.2.not_other_regimes

end PhaseDiagramAndBenchmarks

end Papers.arxiv_2504_16599
