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

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2504_07797.Stability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Inter-Event Minimum Dwell Time and Averaged Zeno Exclusion

Peter–Paul quadratic lower bounds for the static triggering condition, Riccati comparison proofs
of strictly positive minimum inter-event dwell time for the averaged system (and the algebraic
Riccati comparison lemma for the original-system formula), counterexample analysis of the residual
excitation bias inside the convergence ball, and foundational Bessel/Hurwitz helpers shared by
`Counterexamples.lean` and `Theorem1.lean`.

## Main declarations

- Quadratic triggering lower bound: `peter_paul_ineq`, `trigger_quadratic_lower_bound`.
- Residual-bias counterexample: `erratum_zeno_bias_immediate_trigger_counterexample`.
- Minimum dwell time & Zeno exclusion: `avgSystem_min_dwell_time_pos_zero_bias`,
  `avgSystem_min_dwell_time_pos_outer`, `avgSystem_min_dwell_time_pos_outer_fin`,
  `originalSystem_min_dwell_time_pos`.
- Shared Bessel & Hurwitz gain witness helpers: `besselJ_zero_one_pos`, `unit_admissible_gain`.

## Source correspondence

- `ROK_CDC2025_v1.tex`, Appendix (`L995`–`L1048`):
  - `\label{ineq:interEvents_1_static}`–`\label{ineq:interEvents_2_static_pf2}` (`L1000`–`L1008`):
    `peter_paul_ineq`, `trigger_quadratic_lower_bound`.
  - `\label{eq:phi_1_static_pf2}`–`\label{eq:phi-bart_v2}` (`L1011`–`L1029`):
    `erratum_zeno_bias_immediate_trigger_counterexample`, `avgSystem_min_dwell_time_pos_zero_bias`,
    `avgSystem_min_dwell_time_pos_outer`, `avgSystem_min_dwell_time_pos_outer_fin`.
  - `\label{eq:phi_t}`–`\label{eq:hatPhi_t}`, `τ*` (`L1036`–`L1047`):
    `originalSystem_min_dwell_time_pos` (with non-averaged counterexamples in
    `Counterexamples.lean`).

## Formalization Notes

- `erratum_zeno_bias_immediate_trigger_counterexample`: `eq:tildePhi_v2` (`L1020`) and `L1026`
  assume `φ_av(t̄_k) = 0` at every triggering instant, where
  `φ_av = √(m / n) α (‖e_av‖ + a₁ ω₃ |J₂(a₃)|) / ‖Ĝ_av‖`. Whenever `a₁ ω₃ |J₂(a₃)| > 0`,
  `φ_av(t̄_k) > 0` even at `e_av(t̄_k) = 0`, and inside the residual ball
  `0 < ‖Ĝ_av(t̄_k)‖ < (α / σ) a₁ ω₃ |J₂(a₃)|` the triggering functional already satisfies
  `Ξ(Ĝ_av(t̄_k), 0) < 0` at `t̄ = t̄_k`.
-/

@[expose] public section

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

/-- Counterexample showing that when `a₁ ω₃ |J₂(a₃)| > 0` and `Ĝ_av(t̄_k)` enters the residual ball
`0 < ‖Ĝ_av(t̄_k)‖ < (α / σ) a₁ ω₃ |J₂(a₃)|`, the triggering functional already satisfies
`Ξ(Ĝ_av(t̄_k), 0) < 0` at `t̄ = t̄_k` (so `φ_av(t̄_k) ≠ 0`, refuting `L1020`/`L1026`), and for any
continuous trajectory `Ξ(s)` through `Ξ(t̄_k) < 0` the infimum next-event time collapses to
`sInf {s > t̄_k | Ξ(s) < 0} = t̄_k`. -/
theorem erratum_zeno_bias_immediate_trigger_counterexample (tk : ℝ) :
    let a₁ : ℝ := 1
    let a₃ : ℝ := 1
    let ω₃ : ℝ := 1
    let σ : ℝ := 1 / 2
    let α : ℝ := 1
    let gAv : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (Real.besselJ 2 1)
    0 < ‖gAv‖ ∧
      triggerFunctional σ α a₁ a₃ ω₃ gAv 0 < 0 ∧
      ∀ Ξ : ℝ → ℝ, Continuous Ξ → Ξ tk = triggerFunctional σ α a₁ a₃ ω₃ gAv 0 →
        sInf {s : ℝ | tk < s ∧ Ξ s < 0} = tk := by
  dsimp only
  have hJ : 0 < Real.besselJ 2 1 := besselJ_two_one_pos
  have hnorm : ‖(EuclideanSpace.single 0 (Real.besselJ 2 1) : EuclideanSpace ℝ (Fin 3))‖ =
      Real.besselJ 2 1 := by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hJ]
  have htrig_neg : triggerFunctional (1 / 2) 1 1 1 1
      (EuclideanSpace.single 0 (Real.besselJ 2 1)) 0 < 0 := by
    rw [triggerFunctional_apply, hnorm, norm_zero, zero_add, one_mul, one_mul, abs_of_pos hJ]
    linarith
  refine ⟨by rw [hnorm]; exact hJ, htrig_neg, fun Ξ hcont hΞtk ↦ ?_⟩
  have hlt : Ξ tk < 0 := hΞtk ▸ htrig_neg
  have hev : ∀ᶠ s in nhds tk, Ξ s < 0 := hcont.continuousAt.eventually (Iio_mem_nhds hlt)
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

/-! ### 4. Shared Bessel and Admissible-Gain Helpers -/

/-- Positivity of the zeroth Bessel function at `1`: `0 < J₀(1)`. -/
theorem besselJ_zero_one_pos : 0 < Real.besselJ 0 1 := by
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (2 * j) /
    ((j.factorial : ℝ) * (j.factorial : ℝ))
  have hsum : HasSum f (Real.besselJ 0 1) := by
    simpa [f] using Real.hasSum_besselJ_natCast 0 1
  have heven : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hsum.summable.comp_injective (fun _ _ h ↦ by omega)
  have hodd : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hsum.summable.comp_injective (fun _ _ h ↦ by omega)
  have heven_odd : HasSum (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) (Real.besselJ 0 1) := by
    rw [← hsum.tsum_eq, ← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
    exact (heven.add hodd).hasSum
  have hpair_nonneg : ∀ k : ℕ, 0 ≤ f (2 * k) + f (2 * k + 1) := by
    intro k
    dsimp [f]
    have hpow1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow1, hpow2, one_mul, neg_one_mul]
    have hden1 : (0 : ℝ) < ((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ) := by positivity
    have hden2 : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) * ((2 * k + 1).factorial : ℝ) := by
      positivity
    have hfac1 : ((2 * k + 1).factorial : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hpow_rel : (1 / 2 : ℝ) ^ (2 * (2 * k + 1)) =
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * (2 * k)) := by
      have heq : 2 * (2 * k + 1) = 2 * (2 * k) + 2 := by omega
      rw [heq, pow_add]; norm_num; ring
    have hge1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
      nlinarith
    have hterm_le : (1 / 2 : ℝ) ^ (2 * (2 * k + 1)) /
        (((2 * k + 1).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) ≤
        (1 / 2 : ℝ) ^ (2 * (2 * k)) /
          (((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ)) := by
      rw [div_le_div_iff₀ hden2 hden1, hpow_rel, hfac1]
      have hp : 0 ≤ (1 / 2 : ℝ) ^ (2 * (2 * k)) := by positivity
      have hf : 0 ≤ ((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ) := by positivity
      have hpf : 0 ≤ (1 / 2 : ℝ) ^ (2 * (2 * k)) *
          (((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ)) := mul_nonneg hp hf
      calc (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * (2 * k)) *
            (((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ))
          ≤ 1 * (1 / 2 : ℝ) ^ (2 * (2 * k)) *
              (((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ)) := by nlinarith
        _ ≤ (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) *
              (1 / 2 : ℝ) ^ (2 * (2 * k)) *
              (((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ)) := by nlinarith
        _ = (1 / 2 : ℝ) ^ (2 * (2 * k)) *
              (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) *
                (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ))) := by ring
    rw [neg_div]
    linarith
  have h0 : 0 < f 0 + f 1 := by
    dsimp [f]
    norm_num [Nat.factorial]
  have hsum_tail := (hasSum_nat_add_iff' 1).mpr heven_odd
  rw [← heven_odd.tsum_eq] at hsum_tail
  have htail_nonneg : 0 ≤ ∑' k : ℕ, (f (2 * (k + 1)) + f (2 * (k + 1) + 1)) :=
    tsum_nonneg fun k ↦ hpair_nonneg (k + 1)
  have hsub := hsum_tail.tsum_eq
  rw [heven_odd.tsum_eq] at hsub
  simp only [Finset.sum_range_one] at hsub
  linarith

/-- Explicit admissible gain tuple `(α, P)` for `a₁ = 1, a₃ = 1, ω₃ = 1, thetaStar = 0` and
`K = ![![1, 1, 0], ![-1, 1, 2]]` (`Q = I₃`, `1 ≤ α`), shared by the intended-domain witnesses
and original-system counterexamples. -/
theorem unit_admissible_gain :
    let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
    ∃ (α : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ),
      1 ≤ α ∧ IsAdmissibleGain 1 1 1 0 α K P 1 := by
  dsimp only
  let K : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![-1, 1, 2]]
  let Acl : Matrix (Fin 3) (Fin 3) ℝ := avgStateMatrix 1 1 1 0 - avgInputMatrix 1 0 * K
  have hcos_p : Real.cos (2 * (0 : ℝ) + Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 2 * (0 : ℝ) + Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hcos_m : Real.cos (2 * (0 : ℝ) - Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 2 * (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg,
      Real.cos_pi_div_four]
  set b₀ : ℝ := 1 / 2 + (1 / 2) * Real.besselJ 0 1
  set b₁ : ℝ := 1 / 2 - (1 / 2) * Real.besselJ 0 1
  set c : ℝ := (1 / 2) * Real.besselJ 2 1
  have hAcl_entries :
      Acl 0 0 = -b₀ ∧ Acl 0 1 = -b₀ ∧ Acl 0 2 = c ∧
      Acl 1 0 = -b₁ ∧ Acl 1 1 = -b₁ ∧ Acl 1 2 = c ∧
      Acl 2 0 = 1 ∧ Acl 2 1 = -1 ∧ Acl 2 2 = -2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [Acl, K, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
          avgStateMatrix_apply, avgInputMatrix_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
          Matrix.cons_val_fin_one, hcos_p, hcos_m]
        try simp only [b₀, b₁, c]
        ring_nf
        first
        | done
        | simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          ring
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := hAcl_entries
  have htrace : Acl.trace = -3 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    dsimp [Matrix.diag]
    rw [h00, h11, h22]
    dsimp [b₀, b₁]
    ring
  have hpm2 :
      (Acl 0 0 * Acl 1 1 - Acl 0 1 * Acl 1 0) +
      (Acl 0 0 * Acl 2 2 - Acl 0 2 * Acl 2 0) +
      (Acl 1 1 * Acl 2 2 - Acl 1 2 * Acl 2 1) = 2 := by
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    dsimp [b₀, b₁]
    ring
  have hdet : Acl.det = -2 * c * Real.besselJ 0 1 := by
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    dsimp [b₀, b₁]
    ring
  have hJ0_pos : 0 < Real.besselJ 0 1 := besselJ_zero_one_pos
  have hJ2_pos : 0 < Real.besselJ 2 1 := besselJ_two_one_pos
  have hJ0_le : Real.besselJ 0 1 ≤ 1 := by
    simpa using (abs_le.mp (Real.abs_besselJ_natCast_le_one 0 1)).2
  have hJ2_le : Real.besselJ 2 1 ≤ 1 := by
    simpa using (abs_le.mp (Real.abs_besselJ_natCast_le_one 2 1)).2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le : c ≤ 1 / 2 := by dsimp [c]; linarith
  have hdet_neg : Acl.det < 0 := by rw [hdet]; nlinarith
  have hrouth : Acl.trace *
      ((Acl 0 0 * Acl 1 1 - Acl 0 1 * Acl 1 0) +
       (Acl 0 0 * Acl 2 2 - Acl 0 2 * Acl 2 0) +
       (Acl 1 1 * Acl 2 2 - Acl 1 2 * Acl 2 1)) < Acl.det := by
    rw [htrace, hpm2, hdet]
    nlinarith
  have hHurwitz : Acl.IsHurwitzStable :=
    (Matrix.isHurwitzStable_fin_three_iff_entries Acl).mpr
      ⟨by rw [htrace]; norm_num, by rw [hpm2]; norm_num, hdet_neg, hrouth⟩
  obtain ⟨P, hPsym, hPpos, hlyap⟩ := exists_posDef_lyapunov_solution hHurwitz
  have hQone : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
    refine ⟨Matrix.isSymm_one, fun x hx ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hx
    rw [Finsupp.sum_fintype x _ (fun _ ↦ by
      simp only [star_zero, zero_mul]
      exact Finset.sum_const_zero)]
    rw [Finset.sum_congr rfl fun i _ ↦
      Finsupp.sum_fintype x (fun j xj ↦ star (x i) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * xj)
        (fun _ ↦ mul_zero _)]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, star_trivial]
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  let BK := avgInputMatrix 1 0 * K
  let α : ℝ :=
    max 1 (2 * max ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P * BK))‖
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ /
      minEigenvalue Matrix.isSymm_one + 1)
  have hQmin : 0 < minEigenvalue Matrix.isSymm_one := minEigenvalue_pos Matrix.isSymm_one hQone
  refine ⟨α, P, le_max_left _ _, hHurwitz, Matrix.isSymm_one, hQone, hPsym, hPpos, hlyap, ?_⟩
  set m : ℝ :=
    2 * max ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (P * BK))‖
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ /
      minEigenvalue Matrix.isSymm_one
  have hlt : m < α := lt_of_lt_of_le (lt_add_one m) (le_max_right (1 : ℝ) (m + 1))
  simpa only [m, BK] using hlt

end

end Papers.arxiv_2504_07797
