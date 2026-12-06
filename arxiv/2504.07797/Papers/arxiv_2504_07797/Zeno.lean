module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstic, "Event-Triggered Source Seeking Control for Nonholonomic Systems",
   arXiv:2504.07797, https://arxiv.org/abs/2504.07797. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07797.Stability

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Inter-Event Minimum Dwell Time and Averaged Zeno Exclusion

Peter–Paul quadratic lower bounds for the static triggering condition, Riccati comparison proofs
of strictly positive minimum inter-event dwell time for the averaged system (and the algebraic
Riccati comparison lemma for the original-system formula), and counterexample analysis of the
residual excitation bias inside the convergence ball and `eq:alpha`.

## Main declarations

- Quadratic triggering lower bound: `peter_paul_ineq`, `trigger_quadratic_lower_bound`.
- Residual-bias & gain counterexamples: `erratum_zeno_bias_immediate_trigger_counterexample`,
  `admissibleGain_besselJ_ne_zero`, `admissibleGain_bias_pos`,
  `erratum_avgSystem_no_global_staticTriggerSchedule`, `erratum_alpha_gain_counterexample`.
- Minimum dwell time & Zeno exclusion: `avgSystem_min_dwell_time_pos_zero_bias`,
  `avgSystem_min_dwell_time_pos_outer`, `avgSystem_min_dwell_time_pos_outer_fin`,
  `originalSystem_min_dwell_time_pos`.

## Source correspondence

- `ROK_CDC2025_v1.tex`, Section 2 (`eq:alpha`, `L550`) and Appendix (`L995`–`L1048`):
  - Eqs. (106)–(107) (`L1000`–`L1008`):
    `peter_paul_ineq`, `trigger_quadratic_lower_bound`.
  - Eqs. (108)–(112) (`L1011`–`L1029`):
    `erratum_zeno_bias_immediate_trigger_counterexample`, `admissibleGain_besselJ_ne_zero`,
    `erratum_avgSystem_no_global_staticTriggerSchedule`,
    `avgSystem_min_dwell_time_pos_zero_bias`, `avgSystem_min_dwell_time_pos_outer`,
    `avgSystem_min_dwell_time_pos_outer_fin`.
  - Eqs. (114)–(115), `τ*` (`L1036`–`L1047`):
    `originalSystem_min_dwell_time_pos` (with non-averaged counterexamples in
    `Counterexamples.lean`).

## Formalization Notes

- `erratum_zeno_bias_immediate_trigger_counterexample`: `eq:tildePhi_v2` (`L1020`) and `L1026`
  assume `φ_av(t̄_k) = 0` at every triggering instant, where
  `φ_av = √(m / n) α (‖e_av‖ + a₁ ω₃ |J₂(a₃)|) / ‖Ĝ_av‖`. Whenever `a₁ ω₃ |J₂(a₃)| > 0`,
  `φ_av(t̄_k) > 0` even at `e_av(t̄_k) = 0`, and inside the residual ball
  `0 < ‖Ĝ_av(t̄_k)‖ < (α / σ) a₁ ω₃ |J₂(a₃)|` the triggering functional already satisfies
  `Ξ(Ĝ_av(t̄_k), 0) < 0` at `t̄ = t̄_k`.
- `admissibleGain_bias_pos` and `erratum_avgSystem_no_global_staticTriggerSchedule`: any
  `IsAdmissibleGain` forces `a₁ ω₃ |J₂(a₃)| > 0`, which precludes any global `[0, ∞)`
  Definition 2 schedule on `avgGradientDynamicsRhs` (forcing the finite-prefix `[0, t N]` scope).
- `erratum_alpha_gain_counterexample`: `eq:alpha` (`L550`) does not imply `V̇_av ≤ 0` even when
  `0 ≤ Ξ(Ĝ_av, e_av)`, forcing the sharp gain bound in `IsAdmissibleGain`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2504_07797

noncomputable section

/-! ### 1. Peter–Paul Inequality and Quadratic Triggering Bound -/

/-- Peter–Paul inequality `c d ≤ c² / (2 ε) + ε d² / 2` for `ε > 0` (`L1003`). -/
theorem peter_paul_ineq {c d ε : ℝ} (hε : 0 < ε) :
    c * d ≤ c ^ 2 / (2 * ε) + ε * d ^ 2 / 2 := by
  have hsq : 0 ≤ (c - ε * d) ^ 2 := sq_nonneg _
  have hdiff : 0 ≤ (c ^ 2 + ε ^ 2 * d ^ 2 - 2 * ε * (c * d)) / (2 * ε) :=
    div_nonneg (by nlinarith) (by positivity)
  have hid : (c ^ 2 + ε ^ 2 * d ^ 2 - 2 * ε * (c * d)) / (2 * ε) =
      c ^ 2 / (2 * ε) + ε * d ^ 2 / 2 - c * d := by
    field_simp [hε.ne']
  linarith

/-- Quadratic lower bound on the triggering functional (`ineq:interEvents_2_static_pf2`,
`L1005`–`L1008`): whenever `0 ≤ Ξ(gAv, eAv)`, `0 < σ`, and `0 ≤ α`,
`(σ / 2) ‖gAv‖² - (1 / (2 σ)) (α (‖eAv‖ + a₁ ω₃ |J₂(a₃)|))² ≥ 0`. -/
theorem trigger_quadratic_lower_bound {σ α a₁ a₃ ω₃ : ℝ} (hσ : 0 < σ) (hα : 0 ≤ α)
    (ha₁ : 0 ≤ a₁) (hω₃ : 0 ≤ ω₃)
    {gAv eAv : EuclideanSpace ℝ (Fin 3)}
    (htrig : 0 ≤ triggerFunctional σ α a₁ a₃ ω₃ gAv eAv) :
    0 ≤ (σ / 2) * ‖gAv‖ ^ 2 -
      (1 / (2 * σ)) * (α * (‖eAv‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|)) ^ 2 := by
  rw [triggerFunctional_apply] at htrig
  set c : ℝ := α * (‖eAv‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|)
  set d : ℝ := ‖gAv‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := norm_nonneg gAv
  have hprod : 0 ≤ (σ * d - c) * (σ * d + c) := mul_nonneg (by linarith) (by positivity)
  have hsq : c ^ 2 ≤ σ ^ 2 * d ^ 2 := by nlinarith
  have hdiv : 0 ≤ (σ ^ 2 * d ^ 2 - c ^ 2) / (2 * σ) := div_nonneg (by linarith) (by positivity)
  have hid : (σ ^ 2 * d ^ 2 - c ^ 2) / (2 * σ) = (σ / 2) * d ^ 2 - (1 / (2 * σ)) * c ^ 2 := by
    field_simp [hσ.ne']
  linarith

/-! ### 2. Counterexample for Residual Excitation Bias at Triggering Instants -/

/-- Counterexample showing that under an admissible gain tuple `(K, P, Q, α)` satisfying both
`IsAdmissibleGain` and printed `eq:alpha` (`1 < α`, `a₁ = a₃ = ω₃ = 1`, `σ = 1 / 2`), an actual
averaged closed-loop ODE trajectory `qAv` of `avgGradientDynamicsRhs` starting at `t̄_k` inside
the residual ball `0 < ‖qAv t̄_k‖ < (α / σ) a₁ ω₃ |J₂(a₃)|` already satisfies
`Ξ(qAv t̄_k, 0) < 0` at `t̄ = t̄_k` (so `φ_av(t̄_k) ≠ 0`, refuting `L1020`/`L1026`) and has
infimum next-event time collapsing to `sInf {s > t̄_k | Ξ(s) < 0} = t̄_k`. -/
theorem erratum_zeno_bias_immediate_trigger_counterexample (tk : ℝ) :
    let a₁ : ℝ := 1
    let a₃ : ℝ := 1
    let ω₃ : ℝ := 1
    let thetaStar : ℝ := 0
    let σ : ℝ := 1 / 2
    let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
    ∃ (α : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (qAv : ℝ → EuclideanSpace ℝ (Fin 3)),
      1 < α ∧
      IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q ∧
      2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (P * (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K)))‖ /
        minEigenvalue Matrix.isSymm_one < α ∧
      0 < ‖qAv tk‖ ∧
      ‖qAv tk‖ < (α / σ) * (a₁ * ω₃ * |Real.besselJ 2 a₃|) ∧
      (∀ s : ℝ, HasDerivAt qAv
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (qAv s) (qAv tk - qAv s)) s) ∧
      triggerFunctional σ α a₁ a₃ ω₃ (qAv tk) (qAv tk - qAv tk) < 0 ∧
      sInf {s : ℝ | tk < s ∧
        triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (qAv tk - qAv s) < 0} = tk := by
  dsimp only
  let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
  obtain ⟨α₀, P, _, hAcl_hur, hQsym, hQpos, hPsym, hPpos, hlyap, halpha₀⟩ := unit_admissible_gain
  let BK : Matrix (Fin 3) (Fin 3) ℝ := avgInputMatrix 1 0 * K
  let Acl : Matrix (Fin 3) (Fin 3) ℝ := avgStateMatrix 1 1 1 0 - BK
  let mPaper : ℝ :=
    2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P * Acl))‖ /
      minEigenvalue Matrix.isSymm_one
  let α : ℝ := max α₀ (mPaper + 1)
  have hadm : IsAdmissibleGain 1 1 1 0 α K P Q :=
    ⟨hAcl_hur, Matrix.isSymm_one, hQpos, hPsym, hPpos, hlyap,
      lt_of_lt_of_le halpha₀ (le_max_left _ _)⟩
  have heq_alpha : mPaper < α := lt_of_lt_of_le (lt_add_one mPaper) (le_max_right _ _)
  have h1_lt_α : 1 < α := by
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hAcle₀ : Matrix.toEuclideanLin Acl e₀ = -(Matrix.toEuclideanLin BK e₀) := by
      ext i
      simp [Acl, Matrix.toLpLin_apply, e₀]
    have hlyap_e₀ := lyapunov_quadratic_identity hPsym hlyap e₀
    rw [hAcle₀, map_neg, inner_neg_right] at hlyap_e₀
    have hQ_inner : ⟪e₀, Matrix.toEuclideanLin Q e₀⟫ =
        2 * ⟪e₀, Matrix.toEuclideanLin (P * BK) e₀⟫ := by
      have hmul : Matrix.toEuclideanLin P (Matrix.toEuclideanLin BK e₀) =
          Matrix.toEuclideanLin (P * BK) e₀ := by
        ext i
        simp [Matrix.mulVec_mulVec]
      rw [← hmul]
      linarith
    have hQ_rr : minEigenvalue Matrix.isSymm_one ≤ ⟪e₀, Matrix.toEuclideanLin Q e₀⟫ := by
      have h := (rayleigh_ritz_bounds Matrix.isSymm_one e₀).1
      simpa [he₀_norm, Q] using h
    let PBKL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P * BK))
    have hPBK_le : ⟪e₀, Matrix.toEuclideanLin (P * BK) e₀⟫ ≤ ‖PBKL‖ := by
      calc ⟪e₀, PBKL e₀⟫
          ≤ |⟪e₀, PBKL e₀⟫| := le_abs_self _
        _ ≤ ‖e₀‖ * ‖PBKL e₀‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖e₀‖ * (‖PBKL‖ * ‖e₀‖) := mul_le_mul_of_nonneg_left (PBKL.le_opNorm _) (norm_nonneg _)
        _ = ‖PBKL‖ := by rw [he₀_norm]; ring
    have hQmin : 0 < minEigenvalue Matrix.isSymm_one := minEigenvalue_pos Matrix.isSymm_one hQpos
    have hratio : 1 ≤ 2 * max ‖PBKL‖
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ /
        minEigenvalue Matrix.isSymm_one := by
      rw [one_le_div hQmin]
      calc minEigenvalue Matrix.isSymm_one
          ≤ 2 * ‖PBKL‖ := by linarith
        _ ≤ 2 * max ‖PBKL‖
              ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ := by
            gcongr
            exact le_max_left _ _
    exact lt_of_le_of_lt hratio hadm.2.2.2.2.2.2
  let g₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (Real.besselJ 2 1)
  let AL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (avgStateMatrix 1 1 1 0))
  let d₀ : EuclideanSpace ℝ (Fin 3) := avgGradientDynamicsRhs 1 1 1 0 K g₀ 0
  let d₁ : EuclideanSpace ℝ (Fin 3) := AL d₀
  let qAv : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ g₀ + (s - tk) • d₀ + ((1 / 2 : ℝ) * (s - tk) ^ 2) • d₁
  have hAL_two : ∀ x : EuclideanSpace ℝ (Fin 3), AL x 2 = 0 := by
    intro x
    simp [AL, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hAL_of_two_zero : ∀ x : EuclideanSpace ℝ (Fin 3), x 2 = 0 → AL x = 0 := by
    intro x hx2
    ext i
    fin_cases i <;>
      simp [AL, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx2]
  have hAL_sq : ∀ x : EuclideanSpace ℝ (Fin 3), AL (AL x) = 0 :=
    fun x ↦ hAL_of_two_zero (AL x) (hAL_two x)
  have hqAv_tk : qAv tk = g₀ := by simp [qAv]
  have hqAv_deriv : ∀ s : ℝ, HasDerivAt qAv
      (avgGradientDynamicsRhs 1 1 1 0 K (qAv s) (qAv tk - qAv s)) s := by
    intro s
    have hsub : HasDerivAt (fun τ : ℝ ↦ τ - tk) 1 s := (hasDerivAt_id s).sub_const tk
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ - tk) • d₀) ((1 : ℝ) • d₀) s := hsub.smul_const d₀
    have hpow : HasDerivAt (fun τ : ℝ ↦ (τ - tk) ^ 2) ((2 * (s - tk) ^ 1) * 1) s :=
      hsub.fun_pow 2
    have h2 : HasDerivAt (fun τ : ℝ ↦ ((1 / 2 : ℝ) * (τ - tk) ^ 2) • d₁)
        (((1 / 2 : ℝ) * ((2 * (s - tk) ^ 1) * 1)) • d₁) s :=
      (hpow.const_mul (1 / 2 : ℝ)).smul_const d₁
    refine ((h1.const_add g₀).add h2).congr_deriv (Eq.symm ?_)
    have hAL_val : AL (qAv s) = AL g₀ + (s - tk) • d₁ := by
      dsimp [qAv, d₁]
      rw [map_add, map_add, map_smul, map_smul, hAL_sq, smul_zero, add_zero]
    have hBKL_ctrl : ∀ x : EuclideanSpace ℝ (Fin 3),
        Matrix.toEuclideanLin (avgInputMatrix 1 0 * K) x +
          Matrix.toEuclideanLin (avgInputMatrix 1 0 * K) (g₀ - x) =
        Matrix.toEuclideanLin (avgInputMatrix 1 0 * K) g₀ := by
      intro x
      rw [← map_add]
      congr 1
      abel
    have hrhs_eq : avgGradientDynamicsRhs 1 1 1 0 K (qAv s) (qAv tk - qAv s) =
        d₀ + (s - tk) • d₁ := by
      dsimp only [d₀]
      rw [avgGradientDynamicsRhs_apply, avgGradientDynamicsRhs_apply, hqAv_tk]
      simp only [one_div, inv_one, one_smul, map_zero, sub_zero]
      have hsub_lin : ∀ x : EuclideanSpace ℝ (Fin 3),
          Matrix.toEuclideanLin (avgStateMatrix 1 1 1 0 - avgInputMatrix 1 0 * K) x =
            AL x - Matrix.toEuclideanLin (avgInputMatrix 1 0 * K) x := fun x ↦ by
        ext i
        simp [AL, Matrix.toLpLin_apply]
      rw [hsub_lin (qAv s), hsub_lin g₀, sub_sub, hBKL_ctrl (qAv s), hAL_val]
      abel
    rw [hrhs_eq, one_smul, show (1 / 2 : ℝ) * ((2 * (s - tk) ^ 1) * 1) = s - tk by ring]
  have hJ : 0 < Real.besselJ 2 1 := besselJ_two_one_pos
  have hnorm : ‖qAv tk‖ = Real.besselJ 2 1 := by
    rw [hqAv_tk, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hJ]
  have hball : ‖qAv tk‖ < (α / (1 / 2)) * (1 * 1 * |Real.besselJ 2 1|) := by
    rw [hnorm, one_mul, one_mul, abs_of_pos hJ]
    have hmul : 1 < α / (1 / 2) := by linarith
    calc Real.besselJ 2 1
        = 1 * Real.besselJ 2 1 := (one_mul _).symm
      _ < (α / (1 / 2)) * Real.besselJ 2 1 := mul_lt_mul_of_pos_right hmul hJ
  have htrig_neg : triggerFunctional (1 / 2) α 1 1 1 (qAv tk) (qAv tk - qAv tk) < 0 := by
    rw [triggerFunctional_apply, hnorm, sub_self, norm_zero, zero_add, one_mul, one_mul,
      abs_of_pos hJ]
    nlinarith
  let Ξ : ℝ → ℝ := fun s ↦ triggerFunctional (1 / 2) α 1 1 1 (qAv s) (qAv tk - qAv s)
  have hqAv_cont : Continuous qAv :=
    ((continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).add
      (((continuous_id.sub continuous_const).pow 2 |>.const_mul _).smul continuous_const))
  have hΞ_cont : Continuous Ξ := by
    have hsub : Continuous (fun s ↦ qAv tk - qAv s) := continuous_const.sub hqAv_cont
    exact (continuous_const.mul hqAv_cont.norm).sub
      (continuous_const.mul (hsub.norm.add continuous_const))
  refine ⟨α, P, qAv, h1_lt_α, hadm, heq_alpha, by rw [hnorm]; exact hJ, hball, hqAv_deriv,
    htrig_neg, ?_⟩
  have hev : ∀ᶠ s in nhds tk, Ξ s < 0 := hΞ_cont.continuousAt.eventually (Iio_mem_nhds htrig_neg)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  have hnonempty : {s : ℝ | tk < s ∧ Ξ s < 0}.Nonempty := by
    refine ⟨tk + δ / 2, by linarith, hδ ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have hbdd : BddBelow {s : ℝ | tk < s ∧ Ξ s < 0} := ⟨tk, fun _ hs ↦ hs.1.le⟩
  refine le_antisymm ?_ (le_csInf hnonempty fun _ hs ↦ hs.1.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set η := min (δ / 2) ε
  have hη_pos : 0 < η := lt_min (by linarith) hε
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  have hmem : tk + η ∈ {s : ℝ | tk < s ∧ Ξ s < 0} := by
    refine ⟨by linarith, hδ ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
    exact hη_lt_δ
  exact (csInf_le hbdd hmem).trans (by linarith [min_le_right (δ / 2) ε])

/-! ### 3. Minimum Inter-Event Dwell Time for Averaged and Original Systems -/

private def closedLoopOp (a₁ a₃ ω₃ thetaStar : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K))

private def inputGainOp (a₃ thetaStar : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar * K))

private lemma closedLoopOp_apply (a₁ a₃ ω₃ thetaStar : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    closedLoopOp a₁ a₃ ω₃ thetaStar K x =
      Matrix.toEuclideanLin
        (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K) x :=
  rfl

private lemma inputGainOp_apply (a₃ thetaStar : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inputGainOp a₃ thetaStar K x =
      Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar * K) x :=
  rfl

private lemma avgSystem_step_dwell_time_pos_zero_bias {a₁ a₃ ω₃ thetaStar σ α : ℝ}
    (hω₃ : 0 < ω₃) (hσ : 0 < σ) (hα : 0 < α)
    (hbias : a₁ * ω₃ * |Real.besselJ 2 a₃| = 0)
    {K : Matrix (Fin 2) (Fin 3) ℝ}
    {gAv : ℝ → EuclideanSpace ℝ (Fin 3)} {tk tk1 : ℝ}
    (htk_nn : 0 ≤ tk) (htk_lt : tk < tk1)
    (hnext : tk1 = sInf {s : ℝ | tk < s ∧
      triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (gAv tk - gAv s) < 0})
    (hg_cont : ContinuousOn gAv (Icc tk tk1))
    (hg_cont_at : ContinuousAt gAv tk1)
    (hg_deriv : ∀ s ∈ Ico tk tk1,
      HasDerivWithinAt gAv
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (gAv s) (gAv tk - gAv s)) (Ici s) s)
    (hg_ne : gAv tk ≠ 0) :
    let a : ℝ := (1 / ω₃) * (‖closedLoopOp a₁ a₃ ω₃ thetaStar K‖ + 1)
    let b : ℝ := (1 / ω₃) * ‖inputGainOp a₃ thetaStar K‖
    0 < ODE.riccatiThresholdTau a b (σ / α) ∧
      ODE.riccatiThresholdTau a b (σ / α) ≤ tk1 - tk := by
  dsimp only
  set AclL := closedLoopOp a₁ a₃ ω₃ thetaStar K
  set BKL := inputGainOp a₃ thetaStar K
  set a : ℝ := (1 / ω₃) * (‖AclL‖ + 1)
  set b : ℝ := (1 / ω₃) * ‖BKL‖
  set ζ : ℝ := σ / α
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hζ : 0 < ζ := div_pos hσ hα
  set τ : ℝ := ODE.riccatiThresholdTau a b ζ
  have hτ_pos : 0 < τ := ODE.riccatiThresholdTau_pos ha hb hζ
  refine ⟨hτ_pos, ?_⟩
  by_contra hlt
  push Not at hlt
  set Δ : ℝ := tk1 - tk
  have hΔ0 : 0 < Δ := sub_pos.mpr htk_lt
  have htk_eq : tk + Δ = tk1 := by dsimp [Δ]; ring
  set e : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ gAv tk - gAv s
  set g' : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (gAv s) (e s)
  have he_cont : ContinuousOn e (Icc tk (tk + Δ)) :=
    continuousOn_const.sub (hg_cont.mono (htk_eq ▸ Subset.rfl))
  have he_deriv : ∀ s ∈ Ico tk (tk + Δ), HasDerivWithinAt e (-g' s) (Ici s) s := by
    intro s hs
    rw [htk_eq] at hs
    have hsub : HasDerivWithinAt (fun τ ↦ gAv tk - gAv τ) (0 - g' s) (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) (gAv tk)).sub (hg_deriv s hs)
    simpa only [e, g', zero_sub] using hsub
  have hΔbar_zero : avgDisturbance a₁ a₃ ω₃ thetaStar = 0 := by
    rw [← norm_eq_zero]
    have hle := norm_avgDisturbance_le (a₁ := |a₁|) (abs_nonneg a₁) hω₃.le a₃ thetaStar
    have hnorm_eq : ‖avgDisturbance a₁ a₃ ω₃ thetaStar‖ =
        ‖avgDisturbance |a₁| a₃ ω₃ thetaStar‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Real.norm_eq_abs]
    rw [hnorm_eq]
    have hbias_abs : |a₁| * ω₃ * |Real.besselJ 2 a₃| = 0 := by
      have h1 : abs (a₁ * ω₃ * |Real.besselJ 2 a₃|) = 0 := by rw [hbias, abs_zero]
      rwa [abs_mul, abs_mul, abs_of_pos hω₃, abs_abs] at h1
    exact le_antisymm (hle.trans_eq hbias_abs) (norm_nonneg _)
  have hp_le : ∀ s ∈ Ico tk (tk + Δ), ‖g' s‖ ≤ a * ‖gAv s‖ + b * (‖gAv s‖ + ‖e s‖) := by
    intro s _
    have hg'_eq : g' s = (1 / ω₃) • (AclL (gAv s) - BKL (e s)) := by
      simp [g', avgGradientDynamicsRhs_apply, AclL, BKL, closedLoopOp_apply, inputGainOp_apply,
        hΔbar_zero]
    have htri : ‖AclL (gAv s) - BKL (e s)‖ ≤ ‖AclL‖ * ‖gAv s‖ + ‖BKL‖ * ‖e s‖ :=
      (norm_sub_le _ _).trans (add_le_add (AclL.le_opNorm _) (BKL.le_opNorm _))
    calc ‖g' s‖
        = (1 / ω₃) * ‖AclL (gAv s) - BKL (e s)‖ := by
            rw [hg'_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / ω₃) * (‖AclL‖ * ‖gAv s‖ + ‖BKL‖ * ‖e s‖) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ a * ‖gAv s‖ + b * (‖gAv s‖ + ‖e s‖) := by
            dsimp [a, b]
            have h1 : ‖BKL‖ * ‖e s‖ ≤ ‖BKL‖ * (‖gAv s‖ + ‖e s‖) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
            have h2 : ‖AclL‖ * ‖gAv s‖ ≤ (‖AclL‖ + 1) * ‖gAv s‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            calc (1 / ω₃) * (‖AclL‖ * ‖gAv s‖ + ‖BKL‖ * ‖e s‖)
                ≤ (1 / ω₃) * ((‖AclL‖ + 1) * ‖gAv s‖ + ‖BKL‖ * (‖gAv s‖ + ‖e s‖)) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = (1 / ω₃) * (‖AclL‖ + 1) * ‖gAv s‖ +
                    (1 / ω₃) * ‖BKL‖ * (‖gAv s‖ + ‖e s‖) := by ring
  have he0 : e tk = 0 := by simp [e]
  have hcomp : ∀ s ∈ Icc tk (tk + Δ), 0 < ‖gAv s‖ ∧ ‖e s‖ < ζ * ‖gAv s‖ := fun s hs ↦
    @ODE.norm_lt_mul_of_lt_riccatiThresholdTau _ _ _ gAv _ e _ a b ζ tk Δ
      ha hb hζ hΔ0.le hlt
      (hg_cont.mono (htk_eq ▸ Subset.rfl)) he_cont
      (fun u hu ↦ hg_deriv u (htk_eq ▸ hu))
      he_deriv he0 hg_ne
      (fun u _ ↦ (NormedSpace.normTangentPos_le_norm (e u) (-g' u)).trans_eq (norm_neg (g' u)))
      hp_le s hs
  have hpos_on : ∀ s ∈ Icc tk tk1, 0 < triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (e s) := by
    intro s hs
    have hs' : s ∈ Icc tk (tk + Δ) := htk_eq ▸ hs
    obtain ⟨_, he_lt⟩ := hcomp s hs'
    rw [triggerFunctional_apply, hbias, add_zero]
    have hmul_lt : α * ‖e s‖ < α * (ζ * ‖gAv s‖) := mul_lt_mul_of_pos_left he_lt hα
    have hζ_eq : α * (ζ * ‖gAv s‖) = σ * ‖gAv s‖ := by
      dsimp [ζ]; field_simp [hα.ne']
    linarith
  have hnonempty : {s : ℝ | tk < s ∧
      triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (e s) < 0}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Real.sInf_empty] at hnext
    linarith
  have hge_all : ∀ s ∈ {s : ℝ | tk < s ∧
      triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (e s) < 0}, tk1 ≤ s := by
    intro s hs
    by_contra hlt_s
    push Not at hlt_s
    have hpos := hpos_on s ⟨hs.1.le, hlt_s.le⟩
    linarith [hs.2]
  have hval_tk1 : 0 < triggerFunctional σ α a₁ a₃ ω₃ (gAv tk1) (e tk1) :=
    hpos_on tk1 ⟨htk_lt.le, le_rfl⟩
  have hcont_tk1 : ContinuousAt
      (fun s ↦ triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (e s)) tk1 := by
    simp only [triggerFunctional_apply, e]
    exact ((continuousAt_const.mul hg_cont_at.norm).sub
      (continuousAt_const.mul ((continuousAt_const.sub hg_cont_at).norm.add continuousAt_const)))
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.mp
    (hcont_tk1.eventually (Ioi_mem_nhds hval_tk1))
  have hstrict : tk1 + δ' ≤
      sInf {s : ℝ | tk < s ∧ triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (e s) < 0} := by
    refine le_csInf hnonempty fun s hs ↦ ?_
    have hge := hge_all s hs
    by_contra hlt_d
    push Not at hlt_d
    have hdist : dist s tk1 < δ' := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith
    linarith [hδ' hdist, hs.2]
  linarith

private lemma extract_step_bounds {σ α a₁ a₃ ω₃ : ℝ}
    {gAv : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℕ → ℝ}
    (sched : StaticTriggerSchedule
      (fun k s ↦ triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (triggerError gAv t k s)))
    (ht_eq : sched.t = t) (k : ℕ) :
    0 ≤ t k ∧ t k < t (k + 1) ∧
      t (k + 1) = sInf {s : ℝ | t k < s ∧
        triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (gAv (t k) - gAv s) < 0} ∧
      Icc (t k) (t (k + 1)) ⊆ Ici 0 := by
  have htk_nn : 0 ≤ t k := by
    have h0 : t 0 = 0 := ht_eq ▸ sched.t_zero
    rw [← h0]
    exact (ht_eq ▸ sched.strictMono).monotone (Nat.zero_le k)
  have htk_lt : t k < t (k + 1) := (ht_eq ▸ sched.strictMono) (Nat.lt_succ_self k)
  have hnext : t (k + 1) = sInf {s : ℝ | t k < s ∧
      triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (gAv (t k) - gAv s) < 0} := by
    have hn := sched.next_event_eq k
    simpa only [ht_eq, triggerError_apply] using hn
  exact ⟨htk_nn, htk_lt, hnext, fun _ hs ↦ htk_nn.trans hs.1⟩

/-- **Minimum dwell time for the averaged system (`L1014`–`L1029`, zero-bias regime)**:
when `a₁ ω₃ |J₂(a₃)| = 0` and `gAv(t̄_k) ≠ 0`, the inter-event time `t̄_{k+1} - t̄_k` is bounded
below by `τ_av^* = riccatiThresholdTau ((1/ω₃) (‖A - BK‖ + 1)) ((1/ω₃) ‖BK‖) (σ / α) > 0`. -/
theorem avgSystem_min_dwell_time_pos_zero_bias {a₁ a₃ ω₃ thetaStar σ α : ℝ}
    (hω₃ : 0 < ω₃) (hσ : 0 < σ) (hα : 0 < α)
    (hbias : a₁ * ω₃ * |Real.besselJ 2 a₃| = 0)
    {K : Matrix (Fin 2) (Fin 3) ℝ}
    {gAv : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℕ → ℝ}
    (sched : StaticTriggerSchedule
      (fun k s ↦ triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (triggerError gAv t k s)))
    (ht_eq : sched.t = t)
    (hg_cont : ContinuousOn gAv (Ici 0))
    (hg_deriv : ∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)),
      HasDerivWithinAt gAv
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (gAv s) (triggerError gAv t k s))
        (Ici s) s)
    (k : ℕ) (hg_ne : gAv (t k) ≠ 0) :
    let AclL := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K))
    let BKL := LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar * K))
    0 < ODE.riccatiThresholdTau ((1 / ω₃) * (‖AclL‖ + 1)) ((1 / ω₃) * ‖BKL‖) (σ / α) ∧
      ODE.riccatiThresholdTau ((1 / ω₃) * (‖AclL‖ + 1)) ((1 / ω₃) * ‖BKL‖) (σ / α) ≤
        t (k + 1) - t k := by
  obtain ⟨htk_nn, htk_lt, hnext, hsub⟩ := extract_step_bounds sched ht_eq k
  have hcont_at : ContinuousAt gAv (t (k + 1)) :=
    hg_cont.continuousAt (Ici_mem_nhds (lt_of_le_of_lt htk_nn htk_lt))
  exact avgSystem_step_dwell_time_pos_zero_bias hω₃ hσ hα hbias htk_nn htk_lt hnext
    (hg_cont.mono hsub) hcont_at
    (fun s hs ↦ by simpa only [triggerError_apply] using hg_deriv k s hs) hg_ne

private lemma avgSystem_step_dwell_time_pos_outer {a₁ a₃ ω₃ thetaStar σ α η : ℝ}
    (ha₁ : 0 ≤ a₁) (hω₃ : 0 < ω₃) (hσ : 0 < σ) (hα : 0 < α)
    (hη0 : 0 ≤ η) (hη : η < σ / α)
    {K : Matrix (Fin 2) (Fin 3) ℝ}
    {gAv : ℝ → EuclideanSpace ℝ (Fin 3)} {tk tk1 : ℝ}
    (htk_nn : 0 ≤ tk) (htk_lt : tk < tk1)
    (hnext : tk1 = sInf {s : ℝ | tk < s ∧
      triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (gAv tk - gAv s) < 0})
    (hg_cont : ContinuousOn gAv (Icc tk tk1))
    (hg_cont_at : ContinuousAt gAv tk1)
    (hg_deriv : ∀ s ∈ Ico tk tk1,
      HasDerivWithinAt gAv
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (gAv s) (gAv tk - gAv s)) (Ici s) s)
    (hg_ne : gAv tk ≠ 0)
    (houter : a₁ * ω₃ * |Real.besselJ 2 a₃| ≤ η * ‖gAv tk‖) :
    let a : ℝ := (1 / ω₃) * (‖closedLoopOp a₁ a₃ ω₃ thetaStar K‖ + 1)
    let b : ℝ := (1 / ω₃) * (‖inputGainOp a₃ thetaStar K‖ + η)
    let ζ : ℝ := (σ / α - η) / (1 + η)
    0 < ODE.riccatiThresholdTau a b ζ ∧
      ODE.riccatiThresholdTau a b ζ ≤ tk1 - tk := by
  dsimp only
  set AclL := closedLoopOp a₁ a₃ ω₃ thetaStar K
  set BKL := inputGainOp a₃ thetaStar K
  set a : ℝ := (1 / ω₃) * (‖AclL‖ + 1)
  set b : ℝ := (1 / ω₃) * (‖BKL‖ + η)
  set ζ : ℝ := (σ / α - η) / (1 + η)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hζ : 0 < ζ := div_pos (sub_pos.mpr hη) (by linarith)
  set τ : ℝ := ODE.riccatiThresholdTau a b ζ
  have hτ_pos : 0 < τ := ODE.riccatiThresholdTau_pos ha hb hζ
  refine ⟨hτ_pos, ?_⟩
  by_contra hlt
  push Not at hlt
  set Δ : ℝ := tk1 - tk
  have hΔ0 : 0 < Δ := sub_pos.mpr htk_lt
  have htk_eq : tk + Δ = tk1 := by dsimp [Δ]; ring
  set e : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ gAv tk - gAv s
  set g' : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (gAv s) (e s)
  have he_cont : ContinuousOn e (Icc tk (tk + Δ)) :=
    continuousOn_const.sub (hg_cont.mono (htk_eq ▸ Subset.rfl))
  have he_deriv : ∀ s ∈ Ico tk (tk + Δ), HasDerivWithinAt e (-g' s) (Ici s) s := by
    intro s hs
    rw [htk_eq] at hs
    have hsub : HasDerivWithinAt (fun τ ↦ gAv tk - gAv τ) (0 - g' s) (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) (gAv tk)).sub (hg_deriv s hs)
    simpa only [e, g', zero_sub] using hsub
  have hp_le : ∀ s ∈ Ico tk (tk + Δ), ‖g' s‖ ≤ a * ‖gAv s‖ + b * (‖gAv s‖ + ‖e s‖) := by
    intro s _
    have hg'_eq : g' s =
        (1 / ω₃) • ((AclL (gAv s) - BKL (e s)) + avgDisturbance a₁ a₃ ω₃ thetaStar) := by
      simp [g', avgGradientDynamicsRhs_apply, AclL, BKL, closedLoopOp_apply, inputGainOp_apply]
    have hΔ_le : ‖avgDisturbance a₁ a₃ ω₃ thetaStar‖ ≤ η * (‖gAv s‖ + ‖e s‖) := by
      have htri_tk : ‖gAv tk‖ ≤ ‖gAv s‖ + ‖e s‖ := by
        have hsum : gAv tk = gAv s + e s := by simp [e]
        rw [hsum]
        exact norm_add_le _ _
      calc ‖avgDisturbance a₁ a₃ ω₃ thetaStar‖
          ≤ a₁ * ω₃ * |Real.besselJ 2 a₃| := norm_avgDisturbance_le ha₁ hω₃.le a₃ thetaStar
        _ ≤ η * ‖gAv tk‖ := houter
        _ ≤ η * (‖gAv s‖ + ‖e s‖) := mul_le_mul_of_nonneg_left htri_tk hη0
    have htri : ‖(AclL (gAv s) - BKL (e s)) + avgDisturbance a₁ a₃ ω₃ thetaStar‖ ≤
        ‖AclL‖ * ‖gAv s‖ + ‖BKL‖ * ‖e s‖ + η * (‖gAv s‖ + ‖e s‖) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (AclL.le_opNorm _) (BKL.le_opNorm _))) hΔ_le)
    calc ‖g' s‖
        = (1 / ω₃) * ‖(AclL (gAv s) - BKL (e s)) + avgDisturbance a₁ a₃ ω₃ thetaStar‖ := by
            rw [hg'_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / ω₃) * (‖AclL‖ * ‖gAv s‖ + ‖BKL‖ * ‖e s‖ + η * (‖gAv s‖ + ‖e s‖)) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ a * ‖gAv s‖ + b * (‖gAv s‖ + ‖e s‖) := by
            dsimp [a, b]
            have h1 : ‖BKL‖ * ‖e s‖ ≤ ‖BKL‖ * (‖gAv s‖ + ‖e s‖) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
            have h2 : ‖AclL‖ * ‖gAv s‖ ≤ (‖AclL‖ + 1) * ‖gAv s‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            calc (1 / ω₃) * (‖AclL‖ * ‖gAv s‖ + ‖BKL‖ * ‖e s‖ + η * (‖gAv s‖ + ‖e s‖))
                ≤ (1 / ω₃) * ((‖AclL‖ + 1) * ‖gAv s‖ + (‖BKL‖ + η) * (‖gAv s‖ + ‖e s‖)) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = (1 / ω₃) * (‖AclL‖ + 1) * ‖gAv s‖ +
                    (1 / ω₃) * (‖BKL‖ + η) * (‖gAv s‖ + ‖e s‖) := by ring
  have he0 : e tk = 0 := by simp [e]
  have hcomp : ∀ s ∈ Icc tk (tk + Δ), 0 < ‖gAv s‖ ∧ ‖e s‖ < ζ * ‖gAv s‖ := fun s hs ↦
    ODE.norm_lt_mul_of_lt_riccatiThresholdTau ha hb hζ hΔ0.le hlt
      (hg_cont.mono (htk_eq ▸ Subset.rfl)) he_cont
      (fun u hu ↦ hg_deriv u (htk_eq ▸ hu))
      he_deriv he0 hg_ne
      (fun u _ ↦ (NormedSpace.normTangentPos_le_norm (e u) (-g' u)).trans_eq (norm_neg (g' u)))
      hp_le (t := s) hs
  have hpos_on : ∀ s ∈ Icc tk tk1, 0 < triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (e s) := by
    intro s hs
    have hs' : s ∈ Icc tk (tk + Δ) := htk_eq ▸ hs
    obtain ⟨_, he_lt⟩ := hcomp s hs'
    have htri_tk : ‖gAv tk‖ ≤ ‖gAv s‖ + ‖e s‖ := by
      have hsum : gAv tk = gAv s + e s := by simp [e]
      rw [hsum]
      exact norm_add_le _ _
    have hbias_le : a₁ * ω₃ * |Real.besselJ 2 a₃| ≤ η * (‖gAv s‖ + ‖e s‖) :=
      houter.trans (mul_le_mul_of_nonneg_left htri_tk hη0)
    have h1η : 0 < 1 + η := by linarith
    have hsum_lt : ‖e s‖ + a₁ * ω₃ * |Real.besselJ 2 a₃| < (σ / α) * ‖gAv s‖ := by
      have h1 : (1 + η) * ‖e s‖ < (1 + η) * (ζ * ‖gAv s‖) := mul_lt_mul_of_pos_left he_lt h1η
      have h2 : (1 + η) * (ζ * ‖gAv s‖) = (σ / α - η) * ‖gAv s‖ := by
        dsimp [ζ]; field_simp [h1η.ne']
      linarith
    rw [triggerFunctional_apply]
    have hmul_lt : α * (‖e s‖ + a₁ * ω₃ * |Real.besselJ 2 a₃|) < α * ((σ / α) * ‖gAv s‖) :=
      mul_lt_mul_of_pos_left hsum_lt hα
    have hα_eq : α * ((σ / α) * ‖gAv s‖) = σ * ‖gAv s‖ := by field_simp [hα.ne']
    linarith
  have hnonempty : {s : ℝ | tk < s ∧
      triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (e s) < 0}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Real.sInf_empty] at hnext
    linarith
  have hge_all : ∀ s ∈ {s : ℝ | tk < s ∧
      triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (e s) < 0}, tk1 ≤ s := by
    intro s hs
    by_contra hlt_s
    push Not at hlt_s
    have hpos := hpos_on s ⟨hs.1.le, hlt_s.le⟩
    linarith [hs.2]
  have hval_tk1 : 0 < triggerFunctional σ α a₁ a₃ ω₃ (gAv tk1) (e tk1) :=
    hpos_on tk1 ⟨htk_lt.le, le_rfl⟩
  have hcont_tk1 : ContinuousAt
      (fun s ↦ triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (e s)) tk1 := by
    simp only [triggerFunctional_apply, e]
    exact ((continuousAt_const.mul hg_cont_at.norm).sub
      (continuousAt_const.mul ((continuousAt_const.sub hg_cont_at).norm.add continuousAt_const)))
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.mp
    (hcont_tk1.eventually (Ioi_mem_nhds hval_tk1))
  have hstrict : tk1 + δ' ≤
      sInf {s : ℝ | tk < s ∧ triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (e s) < 0} := by
    refine le_csInf hnonempty fun s hs ↦ ?_
    have hge := hge_all s hs
    by_contra hlt_d
    push Not at hlt_d
    have hdist : dist s tk1 < δ' := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith
    linarith [hδ' hdist, hs.2]
  linarith

/-- **Minimum dwell time for the averaged system in the outer regime (`L1014`–`L1029`)**:
whenever `0 ≤ a₁`, `0 < ω₃`, `0 < σ`, `0 < α`, and `a₁ ω₃ |J₂(a₃)| ≤ η ‖Ĝ_av(t̄_k)‖` with
`0 ≤ η < σ / α` and `Ĝ_av(t̄_k) ≠ 0`, the inter-event interval `t̄_{k+1} - t̄_k` is bounded below by
`riccatiThresholdTau ((1/ω₃) (‖A - BK‖ + 1)) ((1/ω₃) (‖BK‖ + η)) ((σ/α - η) / (1 + η)) > 0`. -/
theorem avgSystem_min_dwell_time_pos_outer {a₁ a₃ ω₃ thetaStar σ α η : ℝ}
    (ha₁ : 0 ≤ a₁) (hω₃ : 0 < ω₃) (hσ : 0 < σ) (hα : 0 < α)
    (hη0 : 0 ≤ η) (hη : η < σ / α)
    {K : Matrix (Fin 2) (Fin 3) ℝ}
    {gAv : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℕ → ℝ}
    (sched : StaticTriggerSchedule
      (fun k s ↦ triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (triggerError gAv t k s)))
    (ht_eq : sched.t = t)
    (hg_cont : ContinuousOn gAv (Ici 0))
    (hg_deriv : ∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)),
      HasDerivWithinAt gAv
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (gAv s) (triggerError gAv t k s))
        (Ici s) s)
    (k : ℕ) (hg_ne : gAv (t k) ≠ 0)
    (houter : a₁ * ω₃ * |Real.besselJ 2 a₃| ≤ η * ‖gAv (t k)‖) :
    let AclL := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K))
    let BKL := LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar * K))
    let a : ℝ := (1 / ω₃) * (‖AclL‖ + 1)
    let b : ℝ := (1 / ω₃) * (‖BKL‖ + η)
    let ζ : ℝ := (σ / α - η) / (1 + η)
    0 < ODE.riccatiThresholdTau a b ζ ∧
      ODE.riccatiThresholdTau a b ζ ≤ t (k + 1) - t k := by
  obtain ⟨htk_nn, htk_lt, hnext, hsub⟩ := extract_step_bounds sched ht_eq k
  have hcont_at : ContinuousAt gAv (t (k + 1)) :=
    hg_cont.continuousAt (Ici_mem_nhds (lt_of_le_of_lt htk_nn htk_lt))
  exact avgSystem_step_dwell_time_pos_outer ha₁ hω₃ hσ hα hη0 hη htk_nn htk_lt hnext
    (hg_cont.mono hsub) hcont_at
    (fun s hs ↦ by simpa only [triggerError_apply] using hg_deriv k s hs) hg_ne houter

/-- **Original-system minimum dwell time (`eq:phi_t`–`tau^*`, `L1036`–`L1047`)**:
if the normalized triggering ratio `φ(t)` satisfies `φ(t) ≤ φ̃_av(t - t_k) + c_err` with
`0 ≤ c_err < 1`, `L > 0`, and `r = √(m / n) > 0`, then
`τ^* = (1 / L) r² (1 - c_err) / (1 + r - c_err) > 0` and `φ(t_k + Δ) < 1` for all `Δ ∈ [0, τ^*)`. -/
theorem originalSystem_min_dwell_time_pos {L r c_err : ℝ}
    (hL : 0 < L) (hr : 0 < r) (_hc0 : 0 ≤ c_err) (hc1 : c_err < 1) :
    let τStar : ℝ := (1 / L) * r ^ 2 * ((1 - c_err) / (1 + r - c_err))
    0 < τStar ∧
      ∀ Δ : ℝ, 0 ≤ Δ → Δ < τStar →
        r / (1 - L * (1 / r ^ 2) * Δ) - r + c_err < 1 := by
  dsimp only
  set τStar : ℝ := (1 / L) * r ^ 2 * ((1 - c_err) / (1 + r - c_err))
  have hden0 : 0 < 1 + r - c_err := by linarith
  have hτ_pos : 0 < τStar := by dsimp [τStar]; positivity
  refine ⟨hτ_pos, fun Δ hΔ0 hΔ ↦ ?_⟩
  have hprod_lt : L * (1 / r ^ 2) * Δ < (1 - c_err) / (1 + r - c_err) := by
    calc L * (1 / r ^ 2) * Δ
        < L * (1 / r ^ 2) * τStar := by gcongr
      _ = (1 - c_err) / (1 + r - c_err) := by
          dsimp [τStar]; field_simp [hL.ne', hr.ne']
  have hfrac_lt_one : (1 - c_err) / (1 + r - c_err) < 1 := by
    rw [div_lt_one hden0]; linarith
  have hden_pos : 0 < 1 - L * (1 / r ^ 2) * Δ := by linarith
  have hmul_lt : (L * (1 / r ^ 2) * Δ) * (1 + r - c_err) < 1 - c_err :=
    (lt_div_iff₀ hden0).mp hprod_lt
  rw [sub_add_eq_add_sub, sub_lt_iff_lt_add, ← lt_sub_iff_add_lt, div_lt_iff₀ hden_pos]
  nlinarith

/-- **Minimum dwell time on a finite event-triggering prefix (`L1014`–`L1029`, outer regime)**:
along any finite prefix `0 = t 0` with `t k < t (k + 1)` (`k < N`) satisfying
`t (k + 1) = inf {s > t k | Ξ(gAv s, triggerError gAv t k s) < 0}`, every outer-regime step
(`a₁ ω₃ |J₂(a₃)| ≤ η ‖gAv (t k)‖`, `gAv (t k) ≠ 0`, `0 ≤ η < σ / α`) satisfies
`0 < τ_av ≤ t (k + 1) - t k`. -/
theorem avgSystem_min_dwell_time_pos_outer_fin {a₁ a₃ ω₃ thetaStar σ α η : ℝ}
    (ha₁ : 0 ≤ a₁) (hω₃ : 0 < ω₃) (hσ : 0 < σ) (hα : 0 < α)
    (hη0 : 0 ≤ η) (hη : η < σ / α)
    {K : Matrix (Fin 2) (Fin 3) ℝ}
    {gAv : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℕ → ℝ} {N : ℕ}
    (ht0 : t 0 = 0) (ht_mono : Monotone t) (ht_lt : ∀ k < N, t k < t (k + 1))
    (hnext : ∀ k < N, t (k + 1) = sInf {s : ℝ | t k < s ∧
      triggerFunctional σ α a₁ a₃ ω₃ (gAv s) (triggerError gAv t k s) < 0})
    (hg_cont : ContinuousOn gAv (Ici 0))
    (hg_deriv : ∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
      HasDerivWithinAt gAv
        (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (gAv s) (triggerError gAv t k s))
        (Ici s) s) :
    let AclL := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K))
    let BKL := LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (avgInputMatrix a₃ thetaStar * K))
    let τ_av : ℝ :=
      ODE.riccatiThresholdTau ((1 / ω₃) * (‖AclL‖ + 1)) ((1 / ω₃) * (‖BKL‖ + η))
        ((σ / α - η) / (1 + η))
    0 < τ_av ∧
      ∀ k < N, gAv (t k) ≠ 0 → a₁ * ω₃ * |Real.besselJ 2 a₃| ≤ η * ‖gAv (t k)‖ →
        τ_av ≤ t (k + 1) - t k := by
  dsimp only
  have ha : 0 < (1 / ω₃) * (‖closedLoopOp a₁ a₃ ω₃ thetaStar K‖ + 1) := by positivity
  have hb : 0 ≤ (1 / ω₃) * (‖inputGainOp a₃ thetaStar K‖ + η) := by positivity
  have hζ : 0 < (σ / α - η) / (1 + η) := div_pos (sub_pos.mpr hη) (by linarith)
  refine ⟨ODE.riccatiThresholdTau_pos ha hb hζ, fun k hk hk_ne houter ↦ ?_⟩
  have htk_nn : 0 ≤ t k := by
    rw [← ht0]
    exact ht_mono (Nat.zero_le k)
  have hsub : Icc (t k) (t (k + 1)) ⊆ Ici 0 := fun _ hs ↦ htk_nn.trans hs.1
  have hcont_at : ContinuousAt gAv (t (k + 1)) :=
    hg_cont.continuousAt (Ici_mem_nhds (lt_of_le_of_lt htk_nn (ht_lt k hk)))
  have hnext_k := hnext k hk
  simp only [triggerError_apply] at hnext_k
  exact (avgSystem_step_dwell_time_pos_outer ha₁ hω₃ hσ hα hη0 hη htk_nn (ht_lt k hk) hnext_k
    (hg_cont.mono hsub) hcont_at (fun s hs ↦ hg_deriv k hk s hs) hk_ne houter).2

/-! ### 4. Structural Impossibility of Global Schedules and `eq:alpha` Counterexample -/

/-- Any admissible gain tuple `(a₁, a₃, ω₃, thetaStar, α, K, P, Q)` forces
`a₁ * ω₃ * J₂(a₃) ≠ 0`, because otherwise `A = 0` and `A - B K = -B K` has rank at most `2`
(det `0`), contradicting `(A - B K)ᵀ P + P (A - B K) = -Q` with `Q > 0`. -/
theorem admissibleGain_besselJ_ne_zero {a₁ a₃ ω₃ thetaStar α : ℝ}
    {K : Matrix (Fin 2) (Fin 3) ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hadm : IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q) :
    a₁ * ω₃ * Real.besselJ 2 a₃ ≠ 0 := by
  intro hzero
  obtain ⟨_, _, hQpos, _, _, hlyap, _⟩ := hadm
  have hA0 : avgStateMatrix a₁ a₃ ω₃ thetaStar = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [avgStateMatrix_apply, Matrix.zero_apply]
    · calc (Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar + Real.pi / 4) *
            Real.besselJ 2 a₃
          = ((Real.sqrt 2 / 2) * Real.cos (2 * thetaStar + Real.pi / 4)) *
            (a₁ * ω₃ * Real.besselJ 2 a₃) := by ring
        _ = 0 := by rw [hzero, mul_zero]
    · calc (Real.sqrt 2 / 2) * a₁ * ω₃ * Real.cos (2 * thetaStar - Real.pi / 4) *
            Real.besselJ 2 a₃
          = ((Real.sqrt 2 / 2) * Real.cos (2 * thetaStar - Real.pi / 4)) *
            (a₁ * ω₃ * Real.besselJ 2 a₃) := by ring
        _ = 0 := by rw [hzero, mul_zero]
  let Acl := avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K
  have hAcl_eq : Acl = -(avgInputMatrix a₃ thetaStar * K) := by simp [Acl, hA0]
  have hdet : Acl.det = 0 := by
    rw [hAcl_eq, Matrix.det_fin_three]
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, avgInputMatrix_apply,
      Fin.isValue]
    ring
  obtain ⟨x, hx_ne, hx_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hQ_zero : x ⬝ᵥ (Q *ᵥ x) = 0 := by
    have hneg : -(x ⬝ᵥ (Q *ᵥ x)) = 0 := by
      calc -(x ⬝ᵥ (Q *ᵥ x))
          = x ⬝ᵥ ((-Q) *ᵥ x) := by
            rw [Matrix.neg_mulVec, dotProduct_neg]
        _ = x ⬝ᵥ ((Aclᵀ * P + P * Acl) *ᵥ x) := by rw [hlyap]
        _ = x ⬝ᵥ (Aclᵀ *ᵥ (P *ᵥ x)) + x ⬝ᵥ (P *ᵥ (Acl *ᵥ x)) := by
            rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (Acl *ᵥ x) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (Acl *ᵥ x)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = 0 := by simp [hx_ker]
    linarith
  have hpos : 0 < star x ⬝ᵥ (Q *ᵥ x) := hQpos.dotProduct_mulVec_pos hx_ne
  simp only [star_trivial] at hpos
  linarith

/-- For `0 ≤ a₁` and `0 < ω₃`, any admissible gain tuple forces strictly positive residual bias
`0 < a₁ * ω₃ * |J₂(a₃)|`. -/
theorem admissibleGain_bias_pos {a₁ a₃ ω₃ thetaStar α : ℝ}
    (ha₁ : 0 ≤ a₁) (hω₃ : 0 < ω₃)
    {K : Matrix (Fin 2) (Fin 3) ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hadm : IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q) :
    0 < a₁ * ω₃ * |Real.besselJ 2 a₃| := by
  have hne : a₁ * ω₃ * Real.besselJ 2 a₃ ≠ 0 := admissibleGain_besselJ_ne_zero hadm
  have hJ_ne : Real.besselJ 2 a₃ ≠ 0 := fun h ↦ hne (by simp [h])
  have ha₁_ne : a₁ ≠ 0 := fun h ↦ hne (by simp [h])
  have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁ ha₁_ne.symm
  have hJ_abs : 0 < |Real.besselJ 2 a₃| := abs_pos.mpr hJ_ne
  positivity

/-- **Impossibility of global `[0, ∞)` Definition 2 schedules for the averaged system**:
for every admissible gain tuple (`IsAdmissibleGain`) with `0 ≤ a₁`, `0 < ω₃`, `0 < σ < 1`, and
`0 < α`, and every trajectory `qAv` of `avgGradientDynamicsRhs`:
1. no infinite `StaticTriggerSchedule` `(t_k)_{k ∈ ℕ}` with `t_k → +∞` can hold on `[0, ∞)`; and
2. no finite event prefix `0 = t 0 ≤ … ≤ t N` can hold with `0 ≤ Ξ(qAv s, qAv (t N) - qAv s)`
   for all `s ≥ t N`.
Hence the finite outer-regime prefix `[0, t N]` in `theorem_1_eventTriggeredSourceSeeking` is
mathematically forced. -/
theorem erratum_avgSystem_no_global_staticTriggerSchedule
    {a₁ a₃ ω₃ thetaStar σ α : ℝ}
    (ha₁ : 0 ≤ a₁) (hω₃ : 0 < ω₃) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hα : 0 < α)
    {K : Matrix (Fin 2) (Fin 3) ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hadm : IsAdmissibleGain a₁ a₃ ω₃ thetaStar α K P Q)
    {qAv : ℝ → EuclideanSpace ℝ (Fin 3)} (hqAv_cont : ContinuousOn qAv (Ici 0)) :
    (∀ {t : ℕ → ℝ}
      (sched : StaticTriggerSchedule
        (fun k s ↦ triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (triggerError qAv t k s))),
      sched.t = t →
      (∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)),
        HasDerivWithinAt qAv
          (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (qAv s) (triggerError qAv t k s))
          (Ici s) s) →
      False) ∧
    (∀ {t : ℕ → ℝ} {N : ℕ},
      t 0 = 0 → Monotone t →
      (∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
        0 ≤ triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (triggerError qAv t k s)) →
      (∀ s ∈ Ici (t N),
        0 ≤ triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (qAv (t N) - qAv s)) →
      (∀ k < N, ∀ s ∈ Ico (t k) (t (k + 1)),
        HasDerivWithinAt qAv
          (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (qAv s) (triggerError qAv t k s))
          (Ici s) s) →
      (∀ s ∈ Ici (t N),
        HasDerivWithinAt qAv
          (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (qAv s) (qAv (t N) - qAv s))
          (Ici s) s) →
      False) := by
  have hbias_pos : 0 < a₁ * ω₃ * |Real.besselJ 2 a₃| :=
    admissibleGain_bias_pos ha₁ hω₃ hadm
  obtain ⟨_, hQsym, hQpos, hPsym, hPpos, hlyap, halpha_strict⟩ := hadm
  have hQmin : 0 < minEigenvalue hQsym := minEigenvalue_pos hQsym hQpos
  have hPmax : 0 < maxEigenvalue hPsym := maxEigenvalue_pos hPsym hPpos
  have hPmin : 0 < minEigenvalue hPsym := minEigenvalue_pos hPsym hPpos
  let rate : ℝ := (1 / (2 * ω₃)) * (minEigenvalue hQsym / maxEigenvalue hPsym) * (1 - σ)
  have hrate_pos : 0 < rate := by
    have hsub : 0 < 1 - σ := sub_pos.mpr hσ1
    positivity
  let R : ℝ := Real.sqrt (maxEigenvalue hPsym / minEigenvalue hPsym) * ‖qAv 0‖
  let δ : ℝ := (α / σ) * (a₁ * ω₃ * |Real.besselJ 2 a₃|)
  have hδ_pos : 0 < δ := by positivity
  have hdecay_contra : ∀ (T : ℝ), (∀ M : ℝ, T ≤ M → ∃ t' : ℕ → ℝ, ∃ N' : ℕ,
      t' 0 = 0 ∧ Monotone t' ∧ t' N' = M ∧
      (∀ k < N', ∀ s ∈ Ico (t' k) (t' (k + 1)),
        0 ≤ triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (triggerError qAv t' k s)) ∧
      (∀ k < N', ∀ s ∈ Ico (t' k) (t' (k + 1)),
        HasDerivWithinAt qAv
          (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K (qAv s) (triggerError qAv t' k s))
          (Ici s) s)) →
      (∀ M : ℝ, T ≤ M → δ ≤ ‖qAv M‖) → False := by
    intro T hpref hlower
    have htend : Tendsto (fun M : ℝ ↦ Real.exp (-rate * M) * R) atTop (nhds 0) := by
      have hmul : Tendsto (fun M : ℝ ↦ rate * M) atTop atTop :=
        tendsto_id.const_mul_atTop hrate_pos
      have hexp : Tendsto (fun M : ℝ ↦ Real.exp (-rate * M)) atTop (nhds 0) := by
        simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      simpa using hexp.mul_const R
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨M₀, hM₀⟩ := htend δ hδ_pos
    let M : ℝ := max (max 0 T) M₀
    have hM_nn : 0 ≤ M := (le_max_left 0 T).trans (le_max_left _ M₀)
    have hM_T : T ≤ M := (le_max_right 0 T).trans (le_max_left _ M₀)
    have hM_M₀ : M₀ ≤ M := le_max_right _ M₀
    obtain ⟨t', N', ht'0, ht'_mono, ht'N', htrig', hderiv'⟩ := hpref M hM_T
    have hdecay := avgGradientEstimate_exp_decay ha₁ hω₃ hσ1 hQsym hQpos hPsym hPpos hlyap
      halpha_strict.le ht'0 ht'_mono htrig' (hqAv_cont.mono Icc_subset_Ici_self) hderiv'
      (tBar := M) ⟨hM_nn, ht'N'.ge⟩
    have hdist := hM₀ M hM_M₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hlow := hlower M hM_T
    linarith [hdecay, hdist, hlow]
  constructor
  · intro t sched ht_eq hderiv
    have ht0 : t 0 = 0 := by rw [← ht_eq]; exact sched.t_zero
    have ht_mono : Monotone t := by rw [← ht_eq]; exact sched.strictMono.monotone
    have htend_t : Tendsto t atTop atTop := ht_eq ▸ sched.tendsto_atTop
    have hsched_nonneg : ∀ (k : ℕ) (s : ℝ), s ∈ Ico (t k) (t (k + 1)) →
        0 ≤ triggerFunctional σ α a₁ a₃ ω₃ (qAv s) (triggerError qAv t k s) := by
      intro k s hs
      rw [← ht_eq] at hs
      exact sched.nonneg_on_interval k s hs
    have hfind : ∀ M : ℝ, 0 ≤ M → ∃ k : ℕ, M ∈ Ico (t k) (t (k + 1)) := by
      intro M hM
      obtain ⟨N, hN⟩ := (htend_t.eventually_gt_atTop M).exists
      have hnonempty : ({k : ℕ | M < t k}).Nonempty := ⟨N, hN⟩
      let k₁ := Nat.find hnonempty
      have hk₁_gt : M < t k₁ := Nat.find_spec hnonempty
      have hk₁_pos : 0 < k₁ := by
        by_contra hk0
        have hk0' : k₁ = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk0', ht0] at hk₁_gt
        linarith
      refine ⟨k₁ - 1, ?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hspec := Nat.find_min hnonempty (show k₁ - 1 < k₁ by omega)
        exact hspec hlt
      · rwa [Nat.sub_add_cancel hk₁_pos]
    refine hdecay_contra 0 (fun M hM ↦ ?_) (fun M hM ↦ ?_)
    · obtain ⟨k, hk_mem⟩ := hfind M hM
      let t' : ℕ → ℝ := fun j ↦ if j ≤ k then t j else M
      refine ⟨t', k + 1, by simp [t', ht0], ?_, by simp [t'], ?_, ?_⟩
      · intro i j hij
        dsimp [t']
        split_ifs with hi hj hj
        · exact ht_mono hij
        · exact (ht_mono hi).trans hk_mem.1
        · omega
        · exact le_rfl
      · intro j hj s hs
        have hjk : j ≤ k := Nat.lt_succ_iff.mp hj
        have hs_mem : s ∈ Ico (t j) (t (j + 1)) := by
          simp only [t', hjk, ↓reduceIte] at hs
          by_cases hj1 : j + 1 ≤ k
          · simp only [hj1, ↓reduceIte] at hs
            exact hs
          · have hjk_eq : j = k := by omega
            simp only [hj1, ↓reduceIte] at hs
            rw [hjk_eq] at hs ⊢
            exact ⟨hs.1, hs.2.trans_le hk_mem.2.le⟩
        have hnonneg := hsched_nonneg j s hs_mem
        simpa [t', triggerError_apply, hjk] using hnonneg
      · intro j hj s hs
        have hjk : j ≤ k := Nat.lt_succ_iff.mp hj
        have hs_mem : s ∈ Ico (t j) (t (j + 1)) := by
          simp only [t', hjk, ↓reduceIte] at hs
          by_cases hj1 : j + 1 ≤ k
          · simp only [hj1, ↓reduceIte] at hs
            exact hs
          · have hjk_eq : j = k := by omega
            simp only [hj1, ↓reduceIte] at hs
            rw [hjk_eq] at hs ⊢
            exact ⟨hs.1, hs.2.trans_le hk_mem.2.le⟩
        simpa [t', triggerError_apply, hjk] using hderiv j s hs_mem
    · obtain ⟨k, hk_mem⟩ := hfind M hM
      have hnonneg := hsched_nonneg k M hk_mem
      rw [triggerFunctional_apply, triggerError_apply] at hnonneg
      have hnn_norm : 0 ≤ ‖qAv (t k) - qAv M‖ := norm_nonneg _
      have hle : α * (a₁ * ω₃ * |Real.besselJ 2 a₃|) ≤ σ * ‖qAv M‖ := by nlinarith
      dsimp [δ]
      rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hσ0]
      linarith
  · intro t N ht0 ht_mono htrig_lt htrig_ge hderiv_lt hderiv_ge
    refine hdecay_contra (t N) (fun M hM ↦ ?_) (fun M hM ↦ ?_)
    · let t' : ℕ → ℝ := fun k ↦ if k ≤ N then t k else M
      refine ⟨t', N + 1, by simp [t', ht0], ?_, by simp [t'], ?_, ?_⟩
      · intro i j hij
        dsimp [t']
        split_ifs with hi hj hj
        · exact ht_mono hij
        · exact (ht_mono hi).trans hM
        · omega
        · exact le_rfl
      · intro k hk s hs
        have hkN : k ≤ N := Nat.lt_succ_iff.mp hk
        by_cases hk_lt : k < N
        · have hk1N : k + 1 ≤ N := hk_lt
          have hs' : s ∈ Ico (t k) (t (k + 1)) := by simpa [t', hkN, hk1N] using hs
          simpa [t', triggerError_apply, hkN] using htrig_lt k hk_lt s hs'
        · have hk_eq : k = N := by omega
          have hs' : s ∈ Ici (t N) := by
            simp only [t', hk_eq, le_rfl, ↓reduceIte] at hs
            have hnot : ¬ N + 1 ≤ N := Nat.not_succ_le_self N
            simp only [hnot, ↓reduceIte] at hs
            exact hs.1
          simpa [t', triggerError_apply, hk_eq] using htrig_ge s hs'
      · intro k hk s hs
        have hkN : k ≤ N := Nat.lt_succ_iff.mp hk
        by_cases hk_lt : k < N
        · have hk1N : k + 1 ≤ N := hk_lt
          have hs' : s ∈ Ico (t k) (t (k + 1)) := by simpa [t', hkN, hk1N] using hs
          simpa [t', triggerError_apply, hkN] using hderiv_lt k hk_lt s hs'
        · have hk_eq : k = N := by omega
          have hs' : s ∈ Ici (t N) := by
            simp only [t', hk_eq, le_rfl, ↓reduceIte] at hs
            have hnot : ¬ N + 1 ≤ N := Nat.not_succ_le_self N
            simp only [hnot, ↓reduceIte] at hs
            exact hs.1
          simpa [t', triggerError_apply, hk_eq] using hderiv_ge s hs'
    · have hnonneg := htrig_ge M hM
      rw [triggerFunctional_apply] at hnonneg
      have hnn_norm : 0 ≤ ‖qAv (t N) - qAv M‖ := norm_nonneg _
      have hle : α * (a₁ * ω₃ * |Real.besselJ 2 a₃|) ≤ σ * ‖qAv M‖ := by nlinarith
      dsimp [δ]
      rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hσ0]
      linarith

/-- **Counterexample to `eq:alpha` (`L550`) as a sufficient Lyapunov dissipation condition**:
there exist `a₁, a₃, ω₃, σ, α > 0` (`σ < 1`), gain `K`, symmetric positive-definite `(P, Q)` with
`Acl = A - B K` Hurwitz, `Aclᵀ P + P Acl = -Q`, and the paper's printed bound
`2 ‖P Acl‖ / λ_min(Q) < α` (`eq:alpha`), together with `(gAv, eAv)` satisfying
`0 ≤ Ξ(gAv, eAv)`, for which `2 ⟪gAv, P (avgGradientDynamicsRhs ... gAv eAv)⟫ > 0`
(`V_av` strictly increases). Thus the sharp `2 max(‖P B K‖, ‖P‖) / λ_min(Q) < α` condition in
`IsAdmissibleGain` is mathematically forced. -/
theorem erratum_alpha_gain_counterexample :
    ∃ (a₁ a₃ ω₃ thetaStar σ α : ℝ) (K : Matrix (Fin 2) (Fin 3) ℝ)
      (P Q : Matrix (Fin 3) (Fin 3) ℝ) (gAv eAv : EuclideanSpace ℝ (Fin 3)),
      0 < a₁ ∧ 0 < a₃ ∧ 0 < ω₃ ∧ 0 < σ ∧ σ < 1 ∧ 0 < α ∧
      (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K).IsHurwitzStable ∧
      ∃ (hQsym : Q.IsSymm), Q.PosDef ∧ P.IsSymm ∧ P.PosDef ∧
      (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K)ᵀ * P +
        P * (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K) = -Q ∧
      2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (P * (avgStateMatrix a₁ a₃ ω₃ thetaStar - avgInputMatrix a₃ thetaStar * K)))‖ /
        minEigenvalue hQsym < α ∧
      0 ≤ triggerFunctional σ α a₁ a₃ ω₃ gAv eAv ∧
      0 < 2 * ⟪gAv, Matrix.toEuclideanLin P
            (avgGradientDynamicsRhs a₁ a₃ ω₃ thetaStar K gAv eAv)⟫ := by
  let K₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
  obtain ⟨_, P₀, _, hAcl₀_hur, _, hOnePos, hP₀sym, hP₀pos, hlyap₀, _⟩ := unit_admissible_gain
  let Acl₀ : Matrix (Fin 3) (Fin 3) ℝ := avgStateMatrix 1 1 1 0 - avgInputMatrix 1 0 * K₀
  let α : ℝ :=
    2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P₀ * Acl₀))‖ + 1
  have hα_pos : 0 < α := by positivity
  let σ : ℝ := 1 / 2
  let Δ₀ : EuclideanSpace ℝ (Fin 3) := avgDisturbance 1 1 1 0
  have hcos_m : Real.cos (2 * (0 : ℝ) - Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 2 * (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg,
      Real.cos_pi_div_four]
  have hJ2_pos : 0 < Real.besselJ 2 1 := besselJ_two_one_pos
  have hΔ₀_0 : Δ₀ 0 = (1 / 2 : ℝ) * Real.besselJ 2 1 := by
    simp only [Δ₀, avgDisturbance_apply_zero, mul_one, hcos_m]
    calc (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) * Real.besselJ 2 1
        = ((Real.sqrt 2) ^ 2 / 4) * Real.besselJ 2 1 := by ring
      _ = (1 / 2 : ℝ) * Real.besselJ 2 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hΔ₀_1 : Δ₀ 1 = -((1 / 2 : ℝ) * Real.besselJ 2 1) := by
    simp only [Δ₀, avgDisturbance_apply_one, mul_one, hcos_m]
    calc -((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) * Real.besselJ 2 1)
        = -(((Real.sqrt 2) ^ 2 / 4) * Real.besselJ 2 1) := by ring
      _ = -((1 / 2 : ℝ) * Real.besselJ 2 1) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hΔ₀_2 : Δ₀ 2 = 0 := avgDisturbance_apply_two 1 1 1 0
  have hΔ₀_ne : Δ₀ ≠ 0 := by
    intro h
    have h0 : Δ₀ 0 = 0 := by rw [h]; rfl
    rw [hΔ₀_0] at h0
    linarith
  have hΔ₀_norm : ‖Δ₀‖ = (Real.sqrt 2 / 2) * Real.besselJ 2 1 := by
    have hsq : ‖Δ₀‖ ^ 2 = ((Real.sqrt 2 / 2) * Real.besselJ 2 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, hΔ₀_0, hΔ₀_1, hΔ₀_2]
      simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [mul_pow (Real.sqrt 2 / 2), hsq2]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hIP_pos : 0 < ⟪Δ₀, Matrix.toEuclideanLin P₀ Δ₀⟫ := by
    have hrr := (rayleigh_ritz_bounds hP₀sym Δ₀).1
    have hmin : 0 < minEigenvalue hP₀sym := minEigenvalue_pos hP₀sym hP₀pos
    have hnorm : 0 < ‖Δ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΔ₀_ne)
    nlinarith [mul_pos hmin hnorm]
  let c : ℝ := 2 * α * Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  let I_P : ℝ := ⟪Δ₀, Matrix.toEuclideanLin P₀ Δ₀⟫
  let ε : ℝ := (c * I_P) / (4 * α ^ 2 * Real.besselJ 2 1 ^ 2 + 1)
  have hε_pos : 0 < ε := by positivity
  let K : Matrix (Fin 2) (Fin 3) ℝ := ε • K₀
  let Q : Matrix (Fin 3) (Fin 3) ℝ := ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  let Acl : Matrix (Fin 3) (Fin 3) ℝ := avgStateMatrix ε 1 1 0 - avgInputMatrix 1 0 * K
  have hA_smul : avgStateMatrix ε 1 1 0 = ε • avgStateMatrix 1 1 1 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [avgStateMatrix_apply] <;> ring
  have hAcl_smul : Acl = ε • Acl₀ := by
    simp only [Acl, Acl₀, K, hA_smul, Matrix.mul_smul, smul_sub]
  have hAcl_hur : Acl.IsHurwitzStable := by
    obtain ⟨htr₀, hpm₀, hdet₀, hrh₀⟩ :=
      (Matrix.isHurwitzStable_fin_three_iff_entries Acl₀).mp hAcl₀_hur
    have htr : Acl.trace = ε * Acl₀.trace := by
      rw [hAcl_smul, Matrix.trace_smul, smul_eq_mul]
    have hpm :
        (Acl 0 0 * Acl 1 1 - Acl 0 1 * Acl 1 0) +
        (Acl 0 0 * Acl 2 2 - Acl 0 2 * Acl 2 0) +
        (Acl 1 1 * Acl 2 2 - Acl 1 2 * Acl 2 1) =
        ε ^ 2 *
          ((Acl₀ 0 0 * Acl₀ 1 1 - Acl₀ 0 1 * Acl₀ 1 0) +
           (Acl₀ 0 0 * Acl₀ 2 2 - Acl₀ 0 2 * Acl₀ 2 0) +
           (Acl₀ 1 1 * Acl₀ 2 2 - Acl₀ 1 2 * Acl₀ 2 1)) := by
      rw [hAcl_smul]
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    have hdet : Acl.det = ε ^ 3 * Acl₀.det := by
      rw [hAcl_smul, Matrix.det_smul]
      simp
    have hε2 : 0 < ε ^ 2 := by positivity
    have hε3 : 0 < ε ^ 3 := by positivity
    refine (Matrix.isHurwitzStable_fin_three_iff_entries Acl).mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [htr]; exact mul_neg_of_pos_of_neg hε_pos htr₀
    · rw [hpm]; exact mul_pos hε2 hpm₀
    · rw [hdet]; exact mul_neg_of_pos_of_neg hε3 hdet₀
    · rw [htr, hpm, hdet]
      have hmul : ε * Acl₀.trace *
          (ε ^ 2 * ((Acl₀ 0 0 * Acl₀ 1 1 - Acl₀ 0 1 * Acl₀ 1 0) +
           (Acl₀ 0 0 * Acl₀ 2 2 - Acl₀ 0 2 * Acl₀ 2 0) +
           (Acl₀ 1 1 * Acl₀ 2 2 - Acl₀ 1 2 * Acl₀ 2 1))) =
          ε ^ 3 * (Acl₀.trace *
            ((Acl₀ 0 0 * Acl₀ 1 1 - Acl₀ 0 1 * Acl₀ 1 0) +
             (Acl₀ 0 0 * Acl₀ 2 2 - Acl₀ 0 2 * Acl₀ 2 0) +
             (Acl₀ 1 1 * Acl₀ 2 2 - Acl₀ 1 2 * Acl₀ 2 1))) := by ring
      rw [hmul]
      exact mul_lt_mul_of_pos_left hrh₀ hε3
  have hQsym : Q.IsSymm := Matrix.IsSymm.smul Matrix.isSymm_one ε
  have hQpos : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hQsym fun x hx ↦ ?_
    have h1 : 0 < star x ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) :=
      hOnePos.dotProduct_mulVec_pos hx
    have hquad : star x ⬝ᵥ (Q *ᵥ x) =
        ε * (star x ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)) := by
      simp [Q, Matrix.smul_mulVec, dotProduct_smul]
    rw [hquad]
    exact mul_pos hε_pos h1
  have hQmin : minEigenvalue hQsym = ε := by
    let hQH : Q.IsHermitian := hQsym
    have heig : ∀ j : Fin 3, hQH.eigenvalues j = ε := by
      intro j
      let v : EuclideanSpace ℝ (Fin 3) := hQH.eigenvectorBasis j
      have hv_norm : ‖v‖ = 1 := hQH.eigenvectorBasis.orthonormal.norm_eq_one j
      have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
      have h1 : Matrix.toEuclideanLin Q v = hQH.eigenvalues j • v := by
        ext i
        simp only [v, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul]
        have hmul := congr_fun (hQH.mulVec_eigenvectorBasis j) i
        simpa only [Pi.smul_apply, smul_eq_mul] using hmul
      have h2 : Matrix.toEuclideanLin Q v = ε • v := by
        ext i
        simp [Q]
      have hsmul : hQH.eigenvalues j • v = ε • v := h1.symm.trans h2
      exact smul_left_injective ℝ hv_ne hsmul
    rw [minEigenvalue_def]
    simp_rw [heig]
    simp
  have hlyap : Aclᵀ * P₀ + P₀ * Acl = -Q := by
    rw [hAcl_smul]
    calc (ε • Acl₀)ᵀ * P₀ + P₀ * (ε • Acl₀)
        = ε • (Acl₀ᵀ * P₀ + P₀ * Acl₀) := by
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      _ = ε • (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [hlyap₀]
      _ = -Q := by simp [Q, smul_neg]
  have halpha_paper :
      2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P₀ * Acl))‖ /
        minEigenvalue hQsym < α := by
    have hPA : P₀ * Acl = ε • (P₀ * Acl₀) := by rw [hAcl_smul, Matrix.mul_smul]
    have hL : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P₀ * Acl)) =
        ε • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P₀ * Acl₀)) := by
      ext x
      simp [hPA]
    rw [hL, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hQmin]
    have heq : 2 * (ε * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P₀ * Acl₀))‖) / ε =
        2 * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P₀ * Acl₀))‖ := by
      field_simp [hε_pos.ne']
    rw [heq]
    dsimp [α]
    linarith
  let gAv : EuclideanSpace ℝ (Fin 3) := (c * ε) • Δ₀
  have hgAv_norm : ‖gAv‖ = 2 * α * ε * Real.besselJ 2 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hΔ₀_norm]
    dsimp [c]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 2 * α * Real.sqrt 2 * ε * ((Real.sqrt 2 / 2) * Real.besselJ 2 1)
        = α * ε * (Real.sqrt 2 * Real.sqrt 2) * Real.besselJ 2 1 := by ring
      _ = 2 * α * ε * Real.besselJ 2 1 := by rw [hsq2]; ring
  have htrig : 0 ≤ triggerFunctional σ α ε 1 1 gAv 0 := by
    rw [triggerFunctional_apply, hgAv_norm]
    simp only [σ, norm_zero, zero_add, mul_one, abs_of_pos hJ2_pos]
    linarith
  have hderiv_pos : 0 < 2 * ⟪gAv, Matrix.toEuclideanLin P₀
      (avgGradientDynamicsRhs ε 1 1 0 K gAv 0)⟫ := by
    rw [lyapunov_deriv_exact ε 1 1 0 K hP₀sym hlyap gAv 0]
    have hΔ_smul : avgDisturbance ε 1 1 0 = ε • Δ₀ := by
      ext i
      fin_cases i <;> simp [Δ₀, avgDisturbance_apply_zero, avgDisturbance_apply_one,
        avgDisturbance_apply_two] <;> ring
    have hQ_quad : ⟪gAv, Matrix.toEuclideanLin Q gAv⟫ = ε * ‖gAv‖ ^ 2 := by
      have hQg : Matrix.toEuclideanLin Q gAv = ε • gAv := by
        ext i
        simp [Q]
      rw [hQg, inner_smul_right, real_inner_self_eq_norm_sq]
    have hP_quad : ⟪gAv, Matrix.toEuclideanLin P₀ (avgDisturbance ε 1 1 0)⟫ =
        c * ε ^ 2 * I_P := by
      rw [hΔ_smul]
      dsimp [gAv, I_P]
      rw [map_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    rw [hQ_quad, hP_quad, hgAv_norm]
    simp only [map_zero, inner_zero_right, mul_zero, sub_zero, one_div, inv_one, one_mul]
    have hε_bd : ε * (4 * α ^ 2 * Real.besselJ 2 1 ^ 2) < c * I_P := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have hlt : 4 * α ^ 2 * Real.besselJ 2 1 ^ 2 < 4 * α ^ 2 * Real.besselJ 2 1 ^ 2 + 1 := by
        linarith
      exact mul_lt_mul_of_pos_left hlt (mul_pos hc_pos hIP_pos)
    have hval : -(ε * (2 * α * ε * Real.besselJ 2 1) ^ 2) + 2 * (c * ε ^ 2 * I_P) =
        ε ^ 2 * (2 * (c * I_P) - ε * (4 * α ^ 2 * Real.besselJ 2 1 ^ 2)) := by ring
    rw [hval]
    exact mul_pos (by positivity) (by linarith [mul_pos hc_pos hIP_pos, hε_bd])
  exact ⟨ε, 1, 1, 0, σ, α, K, P₀, Q, gAv, 0, hε_pos, zero_lt_one, zero_lt_one,
    by norm_num [σ], by norm_num [σ], hα_pos, hAcl_hur, hQsym, hQpos, hP₀sym, hP₀pos, hlyap,
    halpha_paper, htrig, hderiv_pos⟩

end

end Papers.arxiv_2504_07797
