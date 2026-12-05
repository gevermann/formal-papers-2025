module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bondesan, Marco Menale, Giuseppe
   Toscani, Mattia Zanella, "Lotka–Volterra-type kinetic equations for interacting species",
   arXiv:2502.04160 (v2), https://arxiv.org/abs/2502.04160v2, DOI:
   https://doi.org/10.1088/1361-6544/addfa1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2502_04160.FokkerPlanckLogistic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Competitive Moment Relaxation, Variance Stability, and Stationary Equilibria

Asymptotic moment relaxation, variance stability, repaired supremum-Gronwall estimates,
instantaneous-Gronwall counterexample, `Remark 5` stationary Gamma equilibrium, uniqueness of the
global Gamma equilibrium `(f₁^∞, f₂^∞)`, and benchmark intended-domain non-vacuity from
Section 4 (`\ref{sec:logistic}`) of Andrea Bondesan, Marco Menale, Giuseppe Toscani, and Mattia
Zanella (`arXiv:2502.04160v2`), verified under standard Lean axioms.

## Main declarations

- `logisticVarEquil`, `logisticVarEquil_eq_simplified`, `logisticVarEquil_pos`,
  `logisticEquilMean_fixedPoint_iff`, `logisticVarEquil_unique_fixedPoint`: coexistence variance
  equilibrium `v^∞ = (v₁^∞, v₂^∞)` and unique fixed-point characterizations.
- `tendsto_logistic_means_and_equil`, `l1PairDist_logisticEquilMean_eq`,
  `logistic_relative_mean_estimate`, `tendsto_logisticEquilMean_dist`: asymptotic convergence of
  means and local quasi-equilibrium moments, plus quantitative relative mean bounds in `dist` and
  `l1PairDist`.
- `hasDerivWithinAt_logistic_variance_sub_equil`, `logistic_variance_sup_gronwall_prey`,
  `logistic_variance_sup_gronwall_predator`, `tendsto_logistic_variances`,
  `logistic_instantaneous_gronwall_discrepancy`: shifted variance error ODEs, repaired
  supremum-Gronwall estimates, global variance relaxation `(v₁ t, v₂ t) → v^∞`, and genuine-carrier
  counterexample to the printed instantaneous Gronwall bound.
- `logisticGlobalEquilPrey`, `logisticGlobalEquilPredator`, `isWeakFPLogisticSol_globalEquil`,
  `eq_logisticGlobalEquil_of_fpFlux_eq_zero_iff`,
  `eq_logisticGlobalEquil_of_isWeakFPLogisticSol_iff`, `section4_table1_logistic_witness`:
  `Remark 5` global stationary Gamma weak solution `(f₁^∞, f₂^∞)`, uniqueness among
  uniform-in-time Gamma probability densities (under both self-consistent zero-flux cancellation
  and stationary weak Fokker–Planck PDE cancellation), and complete Section 4 non-vacuity witness
  on Table 1 + `K = 10`.

## Source correspondence

- Coexistence variance equilibrium and relative mean relaxation: `arXiv:2502.04160v2`, Section 4,
  `\eqref{eq:variance equilibrium logistic}` and `\eqref{eq:main estimate logistic}`.
- Variance asymptotic stability, Gronwall estimates, and stationary Gamma distributions: Section 4
  unnumbered Gronwall display (`Kinetic-Lotka-Volterra.tex`, lines 1137–1140) and `Remark 5`
  (`\label{remark:equilibrium}`, lines 1164–1180).

## Formalization Notes

- Section 4 (`arXiv:2502.04160v2`, `Kinetic-Lotka-Volterra.tex`, lines 1137–1140) evaluates the
  forcing residual instantaneously at time `t` on the right-hand side of the Gronwall estimate
  rather than taking `\sup_{s \in [0, t]}` (`logistic_instantaneous_gronwall_discrepancy`, repaired
  by `logistic_variance_sup_gronwall_prey` and `logistic_variance_sup_gronwall_predator`).
-/

public section
namespace Papers.arxiv_2502_04160
open Filter MeasureTheory Topology

/-! ### 1. Coexistence Equilibria and Relative Mean Convergence -/

/-- Coexistence variance equilibrium `v^∞ = (v₁^∞, v₂^∞)` evaluated at `m^∞`. -/
noncomputable def logisticVarEquil (α K χ ν θ β γ μ σ₁ σ₂ : ℝ) : ℝ × ℝ :=
  let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
  (σ₁ * mInf.1 * (mInf.1 + mInf.2) / (2 * (β * mInf.2 + (α / K) * mInf.1 + α * χ)),
   σ₂ * mInf.1 * mInf.2 / (2 * (γ * (μ - mInf.1) + ν * θ)))
theorem logisticVarEquil_def : logisticVarEquil = fun α K χ ν θ β γ μ σ₁ σ₂ ↦
    let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
    (σ₁ * mInf.1 * (mInf.1 + mInf.2) / (2 * (β * mInf.2 + (α / K) * mInf.1 + α * χ)),
     σ₂ * mInf.1 * mInf.2 / (2 * (γ * (μ - mInf.1) + ν * θ))) := by rfl
@[simp, grind =] theorem logisticVarEquil_fst (α K χ ν θ β γ μ σ₁ σ₂ : ℝ) :
    (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).1 =
      let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
      σ₁ * mInf.1 * (mInf.1 + mInf.2) / (2 * (β * mInf.2 + (α / K) * mInf.1 + α * χ)) := by rfl
@[simp, grind =] theorem logisticVarEquil_snd (α K χ ν θ β γ μ σ₁ σ₂ : ℝ) :
    (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).2 =
      let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
      σ₂ * mInf.1 * mInf.2 / (2 * (γ * (μ - mInf.1) + ν * θ)) := by rfl

private lemma equil_denom_prey {α K χ β γ μ ν : ℝ} (hK : K ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) :
    β * (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).2 +
      (α / K) * (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1 + α * χ = α * (χ + 1) := by
  rw [ODE.logisticLotkaVolterraEquil_fst, ODE.logisticLotkaVolterraEquil_snd]
  field_simp [hK, hβ, hγ]; ring
private lemma equil_denom_predator {ν θ γ μ α K β : ℝ} (hγ : γ ≠ 0) :
    γ * (μ - (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1) + ν * θ = ν * (θ + 1) := by
  rw [ODE.logisticLotkaVolterraEquil_fst]; field_simp [hγ]; ring

/-- Simplified algebraic formula for `logisticVarEquil` at `m^∞`. -/
theorem logisticVarEquil_eq_simplified {α K χ ν θ β γ μ σ₁ σ₂ : ℝ} (hα : α ≠ 0) (hK : K ≠ 0)
    (hβ : β ≠ 0) (hγ : γ ≠ 0) (hν : ν ≠ 0) (hχ : χ + 1 ≠ 0) (hθ : θ + 1 ≠ 0) :
    let δ := γ * μ - ν; let m₂Inf := (ODE.logisticLotkaVolterraEquil α K β δ γ).2
    logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂ = (σ₁ * δ * (δ / γ + m₂Inf) / (2 * α * γ * (χ + 1)),
      σ₂ * δ * m₂Inf / (2 * γ * ν * (θ + 1))) := by
  intro δ m₂Inf; refine Prod.ext (by
    rw [logisticVarEquil_fst]; dsimp only [δ, m₂Inf]
    rw [equil_denom_prey hK hβ hγ, ODE.logisticLotkaVolterraEquil_fst]; field_simp [hα, hγ, hχ])
    (by rw [logisticVarEquil_snd]; dsimp only [δ, m₂Inf]
        rw [equil_denom_predator hγ, ODE.logisticLotkaVolterraEquil_fst]; field_simp [hγ, hν, hθ])

/-- Strict positivity of both components of `logisticVarEquil` in the coexistence regime. -/
theorem logisticVarEquil_pos {α K χ ν θ β γ μ σ₁ σ₂ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (hδ : 0 < γ * μ - ν) (hcoex : γ * μ - ν < γ * K) (hχ : -1 < χ) (hθ : -1 < θ) :
    0 < (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).1 ∧
    0 < (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).2 := by
  have ⟨hχ1, hθ1⟩ : 0 < χ + 1 ∧ 0 < θ + 1 := ⟨by linarith, by linarith⟩
  have hm := (ODE.logisticLotkaVolterraEquil_pos hα hK hβ hδ hγ hcoex).2
  have heq := logisticVarEquil_eq_simplified (μ := μ) (σ₁ := σ₁) (σ₂ := σ₂)
    hα.ne' hK.ne' hβ.ne' hγ.ne' hν.ne' hχ1.ne' hθ1.ne'
  rw [congr_arg Prod.fst heq, congr_arg Prod.snd heq]; exact ⟨by positivity, by positivity⟩

/-- `ODE.logisticLotkaVolterraEquil` is the unique positive fixed point of `(m₁^eq, m₂^eq)`. -/
theorem logisticEquilMean_fixedPoint_iff {α K χ ν θ β γ μ m₁ m₂ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hχ : -1 < χ) (hθ : -1 < θ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hd₁ : 0 < β * m₂ + (α / K) * m₁ + α * χ)
    (hd₂ : 0 < γ * (μ - m₁) + ν * θ) :
    (logisticEquilMeanPrey α K χ β m₁ m₂ = m₁ ∧ logisticEquilMeanPredator ν θ γ μ m₁ m₂ = m₂) ↔
      (m₁, m₂) = ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun heq ↦ ?_⟩
  · rw [logisticEquilMeanPrey_apply, div_eq_iff hd₁.ne'] at h1
    rw [logisticEquilMeanPredator_apply, div_eq_iff hd₂.ne'] at h2
    exact ODE.eq_logisticLotkaVolterraEquil_of_deriv_zero hK.ne' hβ.ne' hγ.ne' hm₁ hm₂
      (by linear_combination h1) (by linear_combination h2)
  · have ⟨hχ1, hθ1⟩ : 0 < χ + 1 ∧ 0 < θ + 1 := ⟨by linarith, by linarith⟩
    obtain ⟨hm1_eq, hm2_eq⟩ := Prod.ext_iff.mp heq
    dsimp only at hm1_eq hm2_eq
    rw [hm1_eq, hm2_eq]; exact ⟨by
      rw [logisticEquilMeanPrey_apply, equil_denom_prey hK.ne' hβ.ne' hγ.ne']
      field_simp [hα.ne', hχ1.ne'], by
      rw [logisticEquilMeanPredator_apply, equil_denom_predator hγ.ne']
      field_simp [hν.ne', hθ1.ne']⟩

/-- At `m^∞`, `logisticVarEquil` is the unique stationary variance and equals `(v₁^eq, v₂^eq)`. -/
theorem logisticVarEquil_unique_fixedPoint {α K χ ν θ β γ μ σ₁ σ₂ v₁ v₂ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hχ : -1 < χ) (hθ : -1 < θ) :
    let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
    ((-2 * (β * mInf.2 + (α / K) * mInf.1 + α * χ) * v₁ + σ₁ * mInf.1 * (mInf.1 + mInf.2) = 0 ∧
      -2 * (γ * (μ - mInf.1) + ν * θ) * v₂ + σ₂ * mInf.1 * mInf.2 = 0) ↔
        (v₁, v₂) = logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂) ∧
    (logisticEquilVarPrey α K χ β σ₁ mInf.1 mInf.2,
      logisticEquilVarPredator ν θ γ μ σ₂ mInf.1 mInf.2) =
        logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂ := by
  intro mInf; have ⟨hχ1, hθ1⟩ : 0 < χ + 1 ∧ 0 < θ + 1 := ⟨by linarith, by linarith⟩
  have hd1 := equil_denom_prey (α := α) (χ := χ) (μ := μ) (ν := ν) hK.ne' hβ.ne' hγ.ne'
  have hd2 := equil_denom_predator (θ := θ) (α := α) (K := K) (β := β) (μ := μ) (ν := ν) hγ.ne'
  have hd1_pos : 0 < β * mInf.2 + (α / K) * mInf.1 + α * χ := by
    dsimp only [mInf]; rw [hd1]; positivity
  have hd2_pos : 0 < γ * (μ - mInf.1) + ν * θ := by dsimp only [mInf]; rw [hd2]; positivity
  refine ⟨⟨fun ⟨h1, h2⟩ ↦ Prod.ext ?_ ?_, fun hv ↦ ?_⟩, Prod.ext ?_ ?_⟩
  · rw [logisticVarEquil_fst]; dsimp only [mInf]; rw [eq_div_iff (by positivity)]; linarith
  · rw [logisticVarEquil_snd]; dsimp only [mInf]; rw [eq_div_iff (by positivity)]; linarith
  · obtain ⟨hv1_eq, hv2_eq⟩ := Prod.ext_iff.mp hv
    dsimp only at hv1_eq hv2_eq
    rw [hv1_eq, hv2_eq, logisticVarEquil_fst, logisticVarEquil_snd]
    dsimp only [mInf] at hd1_pos hd2_pos ⊢
    set D₁ := β * (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).2 +
      (α / K) * (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1 + α * χ
    set D₂ := γ * (μ - (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1) + ν * θ
    exact ⟨by rw [show -2 * D₁ = -(2 * D₁) by ring, neg_mul,
      mul_div_cancel₀ _ (by positivity), neg_add_cancel],
      by rw [show -2 * D₂ = -(2 * D₂) by ring, neg_mul,
        mul_div_cancel₀ _ (by positivity), neg_add_cancel]⟩
  · rw [logisticEquilVarPrey_apply, logisticVarEquil_fst]; dsimp only [mInf]
    rw [hd1]; field_simp [hα.ne', hχ1.ne']
  · rw [logisticEquilVarPredator_apply, logisticVarEquil_snd]; dsimp only [mInf]
    rw [hd2]; field_simp [hν.ne', hθ1.ne']

/-- Convergence of `(m₁, m₂)` and `(m₁^eq, m₂^eq)` to `m^∞`, and `(v₁^eq, v₂^eq)` to `v^∞`. -/
theorem tendsto_logistic_means_and_equil {α K χ ν θ β γ μ σ₁ σ₂ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hδ : 0 < γ * μ - ν)
    (hcoex : γ * μ - ν < γ * K) (hχ : -1 < χ) (hθ : -1 < θ)
    (hsol : ODE.IsLogisticLotkaVolterraSol α K β (γ * μ - ν) γ m₁ m₂)
    (hm₁₀ : 0 < m₁ 0) (hm₂₀ : 0 < m₂ 0) :
    let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
    Tendsto (fun t ↦ (m₁ t, m₂ t)) atTop (𝓝 mInf) ∧
    Tendsto (fun t ↦ (logisticEquilMeanPrey α K χ β (m₁ t) (m₂ t),
      logisticEquilMeanPredator ν θ γ μ (m₁ t) (m₂ t))) atTop (𝓝 mInf) ∧
    Tendsto (fun t ↦ (logisticEquilVarPrey α K χ β σ₁ (m₁ t) (m₂ t),
      logisticEquilVarPredator ν θ γ μ σ₂ (m₁ t) (m₂ t))) atTop
        (𝓝 (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂)) := by
  intro mInf; obtain ⟨ht1_raw, ht2_raw⟩ := ODE.tendsto_equil_of_isLogisticLotkaVolterraSol
    hα hK hβ hδ hγ hcoex hsol hm₁₀ hm₂₀
  have ht1 : Tendsto m₁ atTop (𝓝 mInf.1) := (ODE.logisticLotkaVolterraEquil_fst ..).symm ▸ ht1_raw
  have ht2 : Tendsto m₂ atTop (𝓝 mInf.2) := (ODE.logisticLotkaVolterraEquil_snd ..).symm ▸ ht2_raw
  have ⟨hχ1, hθ1⟩ : 0 < χ + 1 ∧ 0 < θ + 1 := ⟨by linarith, by linarith⟩
  have hd1_pos : 0 < β * mInf.2 + (α / K) * mInf.1 + α * χ := by
    dsimp only [mInf]; rw [equil_denom_prey hK.ne' hβ.ne' hγ.ne']; positivity
  have hd2_pos : 0 < γ * (μ - mInf.1) + ν * θ := by
    dsimp only [mInf]; rw [equil_denom_predator hγ.ne']; positivity
  have hm_pos := ODE.logisticLotkaVolterraEquil_pos hα hK hβ hδ hγ hcoex
  have hfp_m := (logisticEquilMean_fixedPoint_iff hα hK hβ hγ hν hχ hθ
    hm_pos.1 hm_pos.2 hd1_pos hd2_pos).mpr rfl
  have hfp_v := (logisticVarEquil_unique_fixedPoint (μ := μ) (σ₁ := σ₁) (σ₂ := σ₂)
    (v₁ := 0) (v₂ := 0) hα hK hβ hγ hν hχ hθ).2
  have hd1_lim : Tendsto (fun t ↦ β * m₂ t + (α / K) * m₁ t + α * χ)
      atTop (𝓝 (β * mInf.2 + (α / K) * mInf.1 + α * χ)) :=
    ((ht2.const_mul β).add (ht1.const_mul (α / K))).add tendsto_const_nhds
  have hd2_lim : Tendsto (fun t ↦ γ * (μ - m₁ t) + ν * θ) atTop (𝓝 (γ * (μ - mInf.1) + ν * θ)) :=
    ((tendsto_const_nhds.sub ht1).const_mul γ).add tendsto_const_nhds
  have hmeq1 := (Filter.Tendsto.div (ht1.const_mul (α * (χ + 1))) hd1_lim hd1_pos.ne').congr
    fun _ ↦ (logisticEquilMeanPrey_apply ..).symm
  rw [← logisticEquilMeanPrey_apply, hfp_m.1] at hmeq1
  have hmeq2 := (Filter.Tendsto.div (ht2.const_mul (ν * (θ + 1))) hd2_lim hd2_pos.ne').congr
    fun _ ↦ (logisticEquilMeanPredator_apply ..).symm
  rw [← logisticEquilMeanPredator_apply, hfp_m.2] at hmeq2
  have hveq1 := (Filter.Tendsto.div ((ht1.const_mul (σ₁ * α * (χ + 1))).mul (ht1.add ht2))
    ((hd1_lim.pow 2).const_mul 2) (by positivity)).congr
      fun _ ↦ (logisticEquilVarPrey_apply ..).symm
  have hveq2 := (Filter.Tendsto.div ((ht1.const_mul (σ₂ * ν * (θ + 1))).mul ht2)
    ((hd2_lim.pow 2).const_mul 2) (by positivity)).congr
      fun _ ↦ (logisticEquilVarPredator_apply ..).symm
  rw [← logisticEquilVarPrey_apply] at hveq1; rw [← logisticEquilVarPredator_apply] at hveq2
  exact ⟨ht1.prodMk_nhds ht2, hmeq1.prodMk_nhds hmeq2, hfp_v ▸ hveq1.prodMk_nhds hveq2⟩

private lemma mean_diff_prey {α K χ β m₁ m₂ : ℝ} (hβ : β ≠ 0)
    (hd₁ : β * m₂ + (α / K) * m₁ + α * χ ≠ 0) : m₁ - logisticEquilMeanPrey α K χ β m₁ m₂ =
      (β * (m₂ - (α / β) * (1 - m₁ / K)) / (β * m₂ + (α / K) * m₁ + α * χ)) * m₁ := by
  rw [logisticEquilMeanPrey_apply]; apply mul_right_cancel₀ hd₁
  rw [sub_mul, div_mul_cancel₀ _ hd₁]; conv_rhs =>
    rw [mul_right_comm, div_mul_cancel₀ _ hd₁, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hβ]
  ring
private lemma mean_diff_predator {ν θ γ μ m₁ m₂ : ℝ} (hγ : γ ≠ 0)
    (hd₂ : γ * (μ - m₁) + ν * θ ≠ 0) : m₂ - logisticEquilMeanPredator ν θ γ μ m₁ m₂ =
      (-(γ * (m₁ - (γ * μ - ν) / γ)) / (γ * (μ - m₁) + ν * θ)) * m₂ := by
  rw [logisticEquilMeanPredator_apply]; apply mul_right_cancel₀ hd₂
  rw [sub_mul, div_mul_cancel₀ _ hd₂]
  conv_rhs => rw [mul_right_comm, div_mul_cancel₀ _ hd₂, neg_mul, mul_sub, mul_div_cancel₀ _ hγ]
  ring

/-- Planar `ℓ¹` (`l1PairDist`) decomposition matching `\eqref{eq:main estimate logistic}`. -/
theorem l1PairDist_logisticEquilMean_eq {α K χ ν θ β γ μ m₁ m₂ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hd₁ : 0 < β * m₂ + (α / K) * m₁ + α * χ)
    (hd₂ : 0 < γ * (μ - m₁) + ν * θ) : l1PairDist (m₁, m₂)
      (logisticEquilMeanPrey α K χ β m₁ m₂, logisticEquilMeanPredator ν θ γ μ m₁ m₂) =
      (β * |m₂ - (α / β) * (1 - m₁ / K)| / (β * m₂ + (α / K) * m₁ + α * χ)) * m₁ +
      (γ * |m₁ - (γ * μ - ν) / γ| / (γ * (μ - m₁) + ν * θ)) * m₂ := by
  rw [l1PairDist_apply]; dsimp only
  rw [mean_diff_prey hβ.ne' hd₁.ne', mean_diff_predator hγ.ne' hd₂.ne',
    abs_mul, abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hd₁, abs_of_nonneg hm₁,
    abs_mul, abs_div, abs_neg, abs_mul, abs_of_pos hγ, abs_of_pos hd₂, abs_of_nonneg hm₂]

/-- Relative mean convergence estimate (`\eqref{eq:main estimate logistic}`) in `dist` and
`l1PairDist` with the exact printed constant. -/
theorem logistic_relative_mean_estimate {α K χ ν θ β γ μ c₁Lo c₁Hi c₂Lo c₂Hi m₁ m₂ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hc₁Lo : 0 < c₁Lo) (hc₂Lo : 0 < c₂Lo)
    (hm₁_lo : c₁Lo ≤ m₁) (hm₁_hi : m₁ ≤ c₁Hi) (hm₂_lo : c₂Lo ≤ m₂) (hm₂_hi : m₂ ≤ c₂Hi)
    (hd₁_lo : 0 < β * c₂Lo + (α / K) * c₁Lo + α * χ) (hd₂_lo : 0 < γ * (μ - c₁Hi) + ν * θ) :
    let mEq := (logisticEquilMeanPrey α K χ β m₁ m₂, logisticEquilMeanPredator ν θ γ μ m₁ m₂)
    let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
    let C := ((β * K + α) / (β * K)) * max (β * c₁Hi / (β * c₂Lo + (α / K) * c₁Lo + α * χ))
      (γ * c₂Hi / (γ * (μ - c₁Hi) + ν * θ))
    dist (m₁, m₂) mEq ≤ C * dist (m₁, m₂) mInf ∧
    l1PairDist (m₁, m₂) mEq ≤ C * l1PairDist (m₁, m₂) mInf := by
  intro mEq mInf C; have hαβK_pos : 0 < α / (β * K) := div_pos hα (mul_pos hβ hK)
  have ⟨hm₁_nn, hm₂_nn⟩ : 0 ≤ m₁ ∧ 0 ≤ m₂ := ⟨hc₁Lo.le.trans hm₁_lo, hc₂Lo.le.trans hm₂_lo⟩
  have ⟨hc1Hi_pos, hc2Hi_pos⟩ : 0 < c₁Hi ∧ 0 < c₂Hi :=
    ⟨(hc₁Lo.trans_le hm₁_lo).trans_le hm₁_hi, (hc₂Lo.trans_le hm₂_lo).trans_le hm₂_hi⟩
  have hd₁ : β * c₂Lo + (α / K) * c₁Lo + α * χ ≤ β * m₂ + (α / K) * m₁ + α * χ := by
    nlinarith [div_pos hα hK]
  have hd₂ : γ * (μ - c₁Hi) + ν * θ ≤ γ * (μ - m₁) + ν * θ := by nlinarith
  have ⟨hd₁_pos, hd₂_pos⟩ := (⟨hd₁_lo.trans_le hd₁, hd₂_lo.trans_le hd₂⟩ : _ ∧ _)
  have hmInf₁ : mInf.1 = (γ * μ - ν) / γ := ODE.logisticLotkaVolterraEquil_fst ..
  set M := max (β * c₁Hi / (β * c₂Lo + (α / K) * c₁Lo + α * χ))
    (γ * c₂Hi / (γ * (μ - c₁Hi) + ν * θ))
  have hM_nn : 0 ≤ M :=
    (by positivity : 0 ≤ β * c₁Hi / (β * c₂Lo + (α / K) * c₁Lo + α * χ)).trans (le_max_left _ _)
  have herr1_le : |m₂ - (α / β) * (1 - m₁ / K)| ≤
      |m₂ - mInf.2| + (α / (β * K)) * |m₁ - mInf.1| := by
    rw [show m₂ - (α / β) * (1 - m₁ / K) = (m₂ - mInf.2) + (α / (β * K)) * (m₁ - mInf.1) by
      dsimp only [mInf]; rw [hmInf₁, ODE.logisticLotkaVolterraEquil_snd]
      field_simp [hβ.ne', hK.ne', hγ.ne']; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hαβK_pos])
  have hcomp1 : |(m₁, m₂).1 - mEq.1| ≤ M * (|m₂ - mInf.2| + (α / (β * K)) * |m₁ - mInf.1|) := by
    dsimp only [mEq]; rw [mean_diff_prey hβ.ne' hd₁_pos.ne']
    have hfac : β * m₁ / (β * m₂ + (α / K) * m₁ + α * χ) ≤ M := (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hm₁_hi hβ.le) hd₁_lo hd₁).trans (le_max_left _ _)
    rw [show (β * (m₂ - (α / β) * (1 - m₁ / K)) / (β * m₂ + (α / K) * m₁ + α * χ)) * m₁ =
      (β * m₁ / (β * m₂ + (α / K) * m₁ + α * χ)) * (m₂ - (α / β) * (1 - m₁ / K)) by ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul hfac herr1_le (abs_nonneg _) hM_nn
  have hcomp2 : |(m₁, m₂).2 - mEq.2| ≤ M * |m₁ - mInf.1| := by
    dsimp only [mEq]; rw [mean_diff_predator hγ.ne' hd₂_pos.ne', ← hmInf₁]
    have hfac : γ * m₂ / (γ * (μ - m₁) + ν * θ) ≤ M := (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hm₂_hi hγ.le) hd₂_lo hd₂).trans (le_max_right _ _)
    rw [show (-(γ * (m₁ - mInf.1)) / (γ * (μ - m₁) + ν * θ)) * m₂ =
      (γ * m₂ / (γ * (μ - m₁) + ν * θ)) * -(m₁ - mInf.1) by ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have hratio_eq : 1 + α / (β * K) = (β * K + α) / (β * K) := by field_simp [hβ.ne', hK.ne']
  have hratio_ge1 : 1 ≤ (β * K + α) / (β * K) := by rw [← hratio_eq]; linarith
  refine ⟨?_, ?_⟩
  · rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    set dInf := max |m₁ - mInf.1| |m₂ - mInf.2|
    have ⟨hd1_le, hd2_le⟩ : |m₁ - mInf.1| ≤ dInf ∧ |m₂ - mInf.2| ≤ dInf :=
      ⟨le_max_left _ _, le_max_right _ _⟩
    have hsum : |m₂ - mInf.2| + (α / (β * K)) * |m₁ - mInf.1| ≤
        ((β * K + α) / (β * K)) * dInf := by rw [← hratio_eq]; nlinarith
    exact max_le ((hcomp1.trans (mul_le_mul_of_nonneg_left hsum hM_nn)).trans_eq
      (by dsimp only [C, M]; ring)) ((hcomp2.trans (mul_le_mul_of_nonneg_left hd1_le hM_nn)).trans
      ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM_nn hratio_ge1)
        ((abs_nonneg _).trans hd1_le)).trans_eq (by dsimp only [C, M])))
  · rw [l1PairDist_apply, l1PairDist_apply]
    have h2_le := le_mul_of_one_le_left (abs_nonneg (m₂ - mInf.2)) hratio_ge1
    have hin : (1 + α / (β * K)) * |m₁ - mInf.1| + |m₂ - mInf.2| ≤
        ((β * K + α) / (β * K)) * (|m₁ - mInf.1| + |m₂ - mInf.2|) := by
      rw [hratio_eq, mul_add]; linarith
    exact (add_le_add hcomp1 hcomp2).trans
      ((by linarith : M * (|m₂ - mInf.2| + (α / (β * K)) * |m₁ - mInf.1|) + M * |m₁ - mInf.1| ≤
          M * ((1 + α / (β * K)) * |m₁ - mInf.1| + |m₂ - mInf.2|)).trans
        ((mul_le_mul_of_nonneg_left hin hM_nn).trans_eq (by dsimp only [C, M]; ring)))

/-- Relative relaxation `dist (m(t), m^eq(t)) → 0` and `l1PairDist (m(t), m^eq(t)) → 0`. -/
theorem tendsto_logisticEquilMean_dist {α K χ ν θ β γ μ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hδ : 0 < γ * μ - ν)
    (hcoex : γ * μ - ν < γ * K) (hχ : -1 < χ) (hθ : -1 < θ)
    (hsol : ODE.IsLogisticLotkaVolterraSol α K β (γ * μ - ν) γ m₁ m₂)
    (hm₁₀ : 0 < m₁ 0) (hm₂₀ : 0 < m₂ 0) :
    let mEq := fun t ↦ (logisticEquilMeanPrey α K χ β (m₁ t) (m₂ t),
      logisticEquilMeanPredator ν θ γ μ (m₁ t) (m₂ t))
    Tendsto (fun t ↦ dist (m₁ t, m₂ t) (mEq t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ l1PairDist (m₁ t, m₂ t) (mEq t)) atTop (𝓝 0) := by
  intro mEq; obtain ⟨hm, hmeq, _⟩ := tendsto_logistic_means_and_equil (σ₁ := 1) (σ₂ := 1)
    hα hK hβ hγ hν hδ hcoex hχ hθ hsol hm₁₀ hm₂₀
  have hdist : Tendsto (fun t ↦ dist (m₁ t, m₂ t) (mEq t)) atTop (𝓝 0) := by
    simpa only [dist_self] using hm.dist hmeq
  exact ⟨hdist, squeeze_zero (fun _ ↦ l1PairDist_nonneg _ _)
    (fun _ ↦ l1PairDist_le_two_mul_dist _ _) (by simpa using hdist.const_mul 2)⟩

/-! ### 2. Variance Asymptotic Stability, Repaired Gronwall, and Instantaneous Discrepancy -/

private lemma sol_continuousOn {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : ODE.IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂) :
    ContinuousOn m₁ (Set.Ici 0) ∧ ContinuousOn m₂ (Set.Ici 0) :=
  ⟨fun t ht ↦ ((ODE.isLogisticLotkaVolterraSol_iff.mp hsol t ht).1).continuousAt.continuousWithinAt,
   fun t ht ↦ ((ODE.isLogisticLotkaVolterraSol_iff.mp hsol t ht).2).continuousAt.continuousWithinAt⟩
private lemma logistic_forcing_continuousOn {α K χ ν θ β γ μ σ₁ σ₂ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hm₁ : ContinuousOn m₁ (Set.Ici 0)) (hm₂ : ContinuousOn m₂ (Set.Ici 0)) :
    ContinuousOn (fun s ↦ 2 * (β * m₂ s + (α / K) * m₁ s + α * χ)) (Set.Ici 0) ∧
    ContinuousOn (fun s ↦ σ₁ * m₁ s * (m₁ s + m₂ s)) (Set.Ici 0) ∧
    ContinuousOn (fun s ↦ 2 * (γ * (μ - m₁ s) + ν * θ)) (Set.Ici 0) ∧
    ContinuousOn (fun s ↦ σ₂ * m₁ s * m₂ s) (Set.Ici 0) :=
  ⟨(((continuousOn_const.mul hm₂).add (continuousOn_const.mul hm₁)).add
      continuousOn_const).const_mul 2, (continuousOn_const.mul hm₁).mul (hm₁.add hm₂),
   ((continuousOn_const.mul (continuousOn_const.sub hm₁)).add continuousOn_const).const_mul 2,
   (continuousOn_const.mul hm₁).mul hm₂⟩

/-- Shifted error ODEs for `(v₁ - v₁Inf, v₂ - v₂Inf)`. -/
theorem hasDerivWithinAt_logistic_variance_sub_equil {α K χ ν θ β γ μ σ₁ σ₂ v₁Inf v₂Inf t : ℝ}
    {m₁ m₂ v₁ v₂ : ℝ → ℝ}
    (hv₁ : ODE.IsScalarLinearForcedSol (fun s ↦ 2 * (β * m₂ s + (α / K) * m₁ s + α * χ))
      (fun s ↦ σ₁ * m₁ s * (m₁ s + m₂ s)) v₁)
    (hv₂ : ODE.IsScalarLinearForcedSol (fun s ↦ 2 * (γ * (μ - m₁ s) + ν * θ))
      (fun s ↦ σ₂ * m₁ s * m₂ s) v₂) (ht : t ∈ Set.Ici (0 : ℝ))
    (hd₁ : β * m₂ t + (α / K) * m₁ t + α * χ ≠ 0) (hd₂ : γ * (μ - m₁ t) + ν * θ ≠ 0) :
    HasDerivWithinAt (fun s ↦ v₁ s - v₁Inf) (-2 * (β * m₂ t + (α / K) * m₁ t + α * χ) *
      (v₁ t - v₁Inf) + 2 * (β * m₂ t + (α / K) * m₁ t + α * χ) *
        (σ₁ * m₁ t * (m₁ t + m₂ t) / (2 * (β * m₂ t + (α / K) * m₁ t + α * χ)) - v₁Inf))
      (Set.Ici 0) t ∧ HasDerivWithinAt (fun s ↦ v₂ s - v₂Inf)
      (-2 * (γ * (μ - m₁ t) + ν * θ) * (v₂ t - v₂Inf) + 2 * (γ * (μ - m₁ t) + ν * θ) *
        (σ₂ * m₁ t * m₂ t / (2 * (γ * (μ - m₁ t) + ν * θ)) - v₂Inf)) (Set.Ici 0) t :=
  ⟨(((ODE.isScalarLinearForcedSol_iff _ _ _).mp hv₁ t ht).sub_const v₁Inf).congr_deriv
      (by generalize β * m₂ t + (α / K) * m₁ t + α * χ = D₁ at hd₁ ⊢; field_simp [hd₁]; ring),
   (((ODE.isScalarLinearForcedSol_iff _ _ _).mp hv₂ t ht).sub_const v₂Inf).congr_deriv
      (by generalize γ * (μ - m₁ t) + ν * θ = D₂ at hd₂ ⊢; field_simp [hd₂]; ring)⟩

private lemma sup_gronwall_of_damping_bounds {A b v : ℝ → ℝ} {ζ U vInf M t : ℝ}
    (hζ : 0 < ζ) (ht : 0 ≤ t) (ha : ContinuousOn (fun s ↦ 2 * A s) (Set.Ici 0))
    (hb : ContinuousOn b (Set.Ici 0)) (hA_lo : ∀ s ≥ 0, ζ ≤ A s) (hA_hi : ∀ s ≥ 0, A s ≤ U)
    (hv : ODE.IsScalarLinearForcedSol (fun s ↦ 2 * A s) b v)
    (hM : ∀ s ∈ Set.Icc 0 t, |b s / (2 * A s) - vInf| ≤ M) :
    |v t - vInf| ≤ |v 0 - vInf| * Real.exp (-2 * ζ * t) + (U / ζ) * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
  have hU_pos : 0 < U := hζ.trans_le ((hA_lo 0 le_rfl).trans (hA_hi 0 le_rfl))
  have hsup := ODE.abs_sub_le_of_sup_forcing (ζ := 2 * ζ) (vInf := vInf) (M := 2 * U * M)
    ha hb hv (by positivity) (fun s hs ↦ by linarith [hA_lo s hs]) ht fun s hs ↦ by
      have hd_pos : 0 < A s := hζ.trans_le (hA_lo s hs.1)
      rw [show b s - 2 * A s * vInf = (2 * A s) * (b s / (2 * A s) - vInf) by
        field_simp [hd_pos.ne'], abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul (by linarith [hA_hi s hs.1]) (hM s hs) (abs_nonneg _) (by positivity)
  rw [show 2 * U * M / (2 * ζ) = (U / ζ) * M by field_simp [hζ.ne'],
    show -(2 * ζ) * t = -2 * ζ * t by ring] at hsup
  exact hsup.trans (add_le_add_right
    (mul_le_of_le_one_right (by positivity) (sub_le_self 1 (Real.exp_pos _).le)) _)

/-- Sharp repaired supremum-Gronwall bound for `|v₁ t - v₁Inf|` on `[0, t]`. -/
theorem logistic_variance_sup_gronwall_prey {α K χ β σ₁ c₁Hi c₂Hi ζ₁ v₁Inf M t : ℝ}
    {m₁ m₂ v₁ : ℝ → ℝ} (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hζ₁ : 0 < ζ₁) (ht : 0 ≤ t)
    (hm₁_cont : ContinuousOn m₁ (Set.Ici 0)) (hm₂_cont : ContinuousOn m₂ (Set.Ici 0))
    (hbd_hi : ∀ s ≥ 0, m₁ s ≤ c₁Hi ∧ m₂ s ≤ c₂Hi)
    (hζ₁_le : ∀ s ≥ 0, ζ₁ ≤ β * m₂ s + (α / K) * m₁ s + α * χ)
    (hv₁ : ODE.IsScalarLinearForcedSol (fun s ↦ 2 * (β * m₂ s + (α / K) * m₁ s + α * χ))
      (fun s ↦ σ₁ * m₁ s * (m₁ s + m₂ s)) v₁) (hM : ∀ s ∈ Set.Icc 0 t,
      |σ₁ * m₁ s * (m₁ s + m₂ s) / (2 * (β * m₂ s + (α / K) * m₁ s + α * χ)) - v₁Inf| ≤ M) :
    |v₁ t - v₁Inf| ≤ |v₁ 0 - v₁Inf| * Real.exp (-2 * ζ₁ * t) +
      ((β * c₂Hi + (α / K) * c₁Hi + α * |χ|) / ζ₁) * M := by
  have hc := logistic_forcing_continuousOn (α := α) (K := K) (χ := χ) (ν := 0) (θ := 0)
    (β := β) (γ := 0) (μ := 0) (σ₁ := σ₁) (σ₂ := 0) hm₁_cont hm₂_cont
  exact sup_gronwall_of_damping_bounds hζ₁ ht hc.1 hc.2.1 hζ₁_le
    (fun s hs ↦ by have h := hbd_hi s hs; nlinarith [div_pos hα hK, le_abs_self χ]) hv₁ hM

/-- Sharp repaired supremum-Gronwall bound for `|v₂ t - v₂Inf|` on `[0, t]`. -/
theorem logistic_variance_sup_gronwall_predator {ν θ γ μ σ₂ c₁Hi ζ₂ v₂Inf M t : ℝ}
    {m₁ m₂ v₂ : ℝ → ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hζ₂ : 0 < ζ₂) (ht : 0 ≤ t)
    (hm₁_cont : ContinuousOn m₁ (Set.Ici 0)) (hm₂_cont : ContinuousOn m₂ (Set.Ici 0))
    (hm₁_nn : ∀ s ≥ 0, 0 ≤ m₁ s ∧ m₁ s ≤ c₁Hi) (hζ₂_le : ∀ s ≥ 0, ζ₂ ≤ γ * (μ - m₁ s) + ν * θ)
    (hv₂ : ODE.IsScalarLinearForcedSol (fun s ↦ 2 * (γ * (μ - m₁ s) + ν * θ))
      (fun s ↦ σ₂ * m₁ s * m₂ s) v₂)
    (hM : ∀ s ∈ Set.Icc 0 t, |σ₂ * m₁ s * m₂ s / (2 * (γ * (μ - m₁ s) + ν * θ)) - v₂Inf| ≤ M) :
    |v₂ t - v₂Inf| ≤ |v₂ 0 - v₂Inf| * Real.exp (-2 * ζ₂ * t) +
      ((γ * (μ + c₁Hi) + ν * |θ|) / ζ₂) * M := by
  have hc := logistic_forcing_continuousOn (α := 0) (K := 1) (χ := 0) (ν := ν) (θ := θ)
    (β := 0) (γ := γ) (μ := μ) (σ₁ := 0) (σ₂ := σ₂) hm₁_cont hm₂_cont
  exact sup_gronwall_of_damping_bounds hζ₂ ht hc.2.2.1 hc.2.2.2 hζ₂_le
    (fun s hs ↦ by have h := hm₁_nn s hs; nlinarith [le_abs_self θ]) hv₂ hM

/-- Global asymptotic stability `(v₁ t, v₂ t) → v^∞` and relative variance relaxation. -/
theorem tendsto_logistic_variances {α K χ ν θ β γ μ σ₁ σ₂ ζ₁ ζ₂ : ℝ} {m₁ m₂ v₁ v₂ : ℝ → ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hδ : 0 < γ * μ - ν)
    (hcoex : γ * μ - ν < γ * K) (hχ : -1 < χ) (hθ : -1 < θ) (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂)
    (hζ₁_le : ∀ t ≥ 0, ζ₁ ≤ β * m₂ t + (α / K) * m₁ t + α * χ)
    (hζ₂_le : ∀ t ≥ 0, ζ₂ ≤ γ * (μ - m₁ t) + ν * θ)
    (hsol : ODE.IsLogisticLotkaVolterraSol α K β (γ * μ - ν) γ m₁ m₂) (hm₁₀ : 0 < m₁ 0)
    (hm₂₀ : 0 < m₂ 0) (hv₁ : ODE.IsScalarLinearForcedSol
      (fun t ↦ 2 * (β * m₂ t + (α / K) * m₁ t + α * χ)) (fun t ↦ σ₁ * m₁ t * (m₁ t + m₂ t)) v₁)
    (hv₂ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ))
      (fun t ↦ σ₂ * m₁ t * m₂ t) v₂) :
    let vEq := fun t ↦ (logisticEquilVarPrey α K χ β σ₁ (m₁ t) (m₂ t),
      logisticEquilVarPredator ν θ γ μ σ₂ (m₁ t) (m₂ t))
    Tendsto (fun t ↦ (v₁ t, v₂ t)) atTop (𝓝 (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂)) ∧
    Tendsto (fun t ↦ dist (v₁ t, v₂ t) (vEq t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ l1PairDist (v₁ t, v₂ t) (vEq t)) atTop (𝓝 0) := by
  intro vEq; obtain ⟨hm, _, hveq⟩ := tendsto_logistic_means_and_equil (σ₁ := σ₁) (σ₂ := σ₂)
    hα hK hβ hγ hν hδ hcoex hχ hθ hsol hm₁₀ hm₂₀
  have ht1 := continuous_fst.continuousAt.tendsto.comp hm
  have ht2 := continuous_snd.continuousAt.tendsto.comp hm
  obtain ⟨hm₁c, hm₂c⟩ := sol_continuousOn hsol
  have hc := logistic_forcing_continuousOn (α := α) (K := K) (χ := χ) (ν := ν) (θ := θ)
    (β := β) (γ := γ) (μ := μ) (σ₁ := σ₁) (σ₂ := σ₂) hm₁c hm₂c
  have ⟨hχ1, hθ1⟩ : 0 < χ + 1 ∧ 0 < θ + 1 := ⟨by linarith, by linarith⟩
  have ha₁_pos : 0 < 2 * (β * (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).2 +
      (α / K) * (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1 + α * χ) := by
    rw [equil_denom_prey hK.ne' hβ.ne' hγ.ne']; positivity
  have ha₂_pos : 0 < 2 * (γ * (μ - (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1) +
      ν * θ) := by rw [equil_denom_predator hγ.ne']; positivity
  have hv₁_lim := ODE.tendsto_div_of_damping_lower_bound_of_tendsto hc.1 hc.2.1 hv₁
    (by positivity : 0 < 2 * ζ₁) (fun t ht ↦ by linarith [hζ₁_le t ht])
    ((((ht2.const_mul β).add (ht1.const_mul (α / K))).add tendsto_const_nhds).const_mul 2)
    ha₁_pos ((ht1.const_mul σ₁).mul (ht1.add ht2))
  have hv₂_lim := ODE.tendsto_div_of_damping_lower_bound_of_tendsto hc.2.2.1 hc.2.2.2 hv₂
    (by positivity : 0 < 2 * ζ₂) (fun t ht ↦ by linarith [hζ₂_le t ht])
    ((((tendsto_const_nhds.sub ht1).const_mul γ).add tendsto_const_nhds).const_mul 2)
    ha₂_pos ((ht1.const_mul σ₂).mul ht2)
  have hv_lim := hv₁_lim.prodMk_nhds hv₂_lim
  rw [← logisticVarEquil_fst α K χ ν θ β γ μ σ₁ σ₂,
    ← logisticVarEquil_snd α K χ ν θ β γ μ σ₁ σ₂, Prod.mk.eta] at hv_lim
  have hdist : Tendsto (fun t ↦ dist (v₁ t, v₂ t) (vEq t)) atTop (𝓝 0) := by
    simpa only [dist_self] using hv_lim.dist hveq
  exact ⟨hv_lim, hdist, squeeze_zero (fun _ ↦ l1PairDist_nonneg _ _)
    (fun _ ↦ l1PairDist_le_two_mul_dist _ _) (by simpa using hdist.const_mul 2)⟩

/-- Any competitive Lotka–Volterra trajectory with `0 < m₁ 0 < K` and `0 < m₂ 0` in the
coexistence regime `δ < γ * K` remains uniformly strictly below `K` on `[0, ∞)`. -/
theorem exists_bounds_lt_carrying_of_isLogisticLotkaVolterraSol {α K β δ γ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hδ : 0 < δ) (hγ : 0 < γ) (hcoex : δ < γ * K)
    (hsol : ODE.IsLogisticLotkaVolterraSol α K β δ γ m₁ m₂)
    (hm₁₀ : 0 < m₁ 0) (hm₁K : m₁ 0 < K) (hm₂₀ : 0 < m₂ 0) : (∀ t ≥ 0, m₁ t < K) ∧
    ∃ c₁Lo c₁Hi c₂Lo c₂Hi : ℝ, 0 < c₁Lo ∧ c₁Lo ≤ c₁Hi ∧ c₁Hi < K ∧ 0 < c₂Lo ∧ c₂Lo ≤ c₂Hi ∧
      ∀ t ≥ 0, c₁Lo ≤ m₁ t ∧ m₁ t ≤ c₁Hi ∧ c₂Lo ≤ m₂ t ∧ m₂ t ≤ c₂Hi := by
  have hpos := ODE.pos_of_isLogisticLotkaVolterraSol hsol hm₁₀ hm₂₀
  have hm₁_cont := (sol_continuousOn hsol).1
  have hltK : ∀ t ≥ 0, m₁ t < K := fun T hT ↦ by
    by_contra hge; obtain ⟨tM, htM_mem, htM_max⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hT) (hm₁_cont.mono Set.Icc_subset_Ici_self)
    have hK_le : K ≤ m₁ tM := (not_lt.mp hge).trans (htM_max ⟨hT, le_rfl⟩)
    have htM_pos : 0 < tM := lt_of_le_of_ne htM_mem.1 fun h0 ↦ by rw [← h0] at hK_le; linarith
    have hd := (ODE.isLogisticLotkaVolterraSol_iff.mp hsol tM htM_mem.1).1
    have hp := hpos tM htM_mem.1
    have h1 : 1 - m₁ tM / K ≤ 0 := sub_nonpos.mpr (by rw [le_div_iff₀ hK, one_mul]; exact hK_le)
    have hd_neg : α * (1 - m₁ tM / K) * m₁ tM - β * m₁ tM * m₂ tM < 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα.le h1) hp.1.le
      nlinarith [mul_pos (mul_pos hβ hp.1) hp.2]
    have hge0 : 0 ≤ α * (1 - m₁ tM / K) * m₁ tM - β * m₁ tM * m₂ tM := by
      refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1 ?_
      filter_upwards [Ioo_mem_nhdsLT htM_pos] with s hs; rw [slope_def_field]
      exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (htM_max ⟨hs.1.le, hs.2.le.trans htM_mem.2⟩)) (sub_nonpos.mpr hs.2.le)
    linarith
  obtain ⟨c₁Lo, _, c₂Lo, c₂Hi, hc₁Lo, _, hc₂Lo, hc₂, hbd⟩ :=
    ODE.exists_bounds_of_isLogisticLotkaVolterraSol hα hK hβ hδ hγ hcoex hsol hm₁₀ hm₂₀
  have hlim := (ODE.tendsto_equil_of_isLogisticLotkaVolterraSol
    hα hK hβ hδ hγ hcoex hsol hm₁₀ hm₂₀).1
  have hxInf_lt : δ / γ < K := by rw [div_lt_iff₀ hγ]; linarith
  obtain ⟨T₁, hT₁⟩ := (hlim.eventually
    (Iio_mem_nhds (by linarith : δ / γ < (δ / γ + K) / 2))).exists_forall_of_atTop
  obtain ⟨tM, htM_mem, htM_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_max_right T₁ 0)) (hm₁_cont.mono Set.Icc_subset_Ici_self)
  refine ⟨hltK, c₁Lo, max (m₁ tM) ((δ / γ + K) / 2), c₂Lo, c₂Hi, hc₁Lo,
    (hbd 0 le_rfl).1.trans ((htM_max ⟨le_rfl, le_max_right T₁ 0⟩).trans (le_max_left _ _)),
    max_lt (hltK tM htM_mem.1) (by linarith), hc₂Lo, hc₂, fun t ht ↦
      ⟨(hbd t ht).1, ?_, (hbd t ht).2.2.1, (hbd t ht).2.2.2⟩⟩
  rcases le_or_gt t (max T₁ 0) with hle | hgt
  · exact (htM_max ⟨ht, hle⟩).trans (le_max_left _ _)
  · exact (hT₁ t ((le_max_left T₁ 0).trans hgt.le)).le.trans (le_max_right _ _)

private lemma table1_params : 0 < table1Alpha ∧ 0 < table1K ∧ 0 < table1Beta ∧ 0 < table1Delta ∧
    0 < table1Gamma ∧ 0 < table1Nu ∧ 0 ≤ table1Sigma1 ∧ 0 ≤ table1Sigma2 ∧
    table1Delta < table1Gamma * table1K ∧ 0 < table1Gamma * table1Mu - table1Nu ∧
    table1Gamma * table1Mu - table1Nu < table1Gamma * table1K := by norm_num
private lemma table1_equil_values :
    ODE.logisticLotkaVolterraEquil table1Alpha table1K table1Beta table1Delta table1Gamma =
      (10 / 3, 4 / 3) ∧ logisticVarEquil table1Alpha table1K table1Chi table1Nu table1Theta
      table1Beta table1Gamma table1Mu table1Sigma1 table1Sigma2 = (7 / 900, 1 / 450) := by
  rw [logisticVarEquil_def, ODE.logisticLotkaVolterraEquil_def]
  norm_num [table1Alpha_eq, table1K_eq, table1Chi_eq, table1Nu_eq, table1Theta_eq, table1Beta_eq,
    table1Delta_eq, table1Gamma_eq, table1Mu_eq, table1Sigma1_eq, table1Sigma2_eq]
private lemma table1_sol_bounds {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hxK : x₀ < table1K) (hy₀ : 0 < y₀) :
    ∃ (m₁ m₂ : ℝ → ℝ) (c₁Lo c₁Hi c₂Lo c₂Hi : ℝ),
      let ζ₂ := table1Gamma * (table1Mu - c₁Hi) + table1Nu * table1Theta; m₁ 0 = x₀ ∧ m₂ 0 = y₀ ∧
      ODE.IsLogisticLotkaVolterraSol table1Alpha table1K table1Beta table1Delta table1Gamma
        m₁ m₂ ∧ (∀ t ≥ 0, m₁ t < table1K) ∧ Tendsto m₁ atTop (𝓝 (10 / 3)) ∧
      0 < c₁Lo ∧ c₁Lo ≤ c₁Hi ∧ c₁Hi < table1Mu ∧ 0 < c₂Lo ∧ c₂Lo ≤ c₂Hi ∧
      (∀ t ≥ 0, c₁Lo ≤ m₁ t ∧ m₁ t ≤ c₁Hi ∧ c₂Lo ≤ m₂ t ∧ m₂ t ≤ c₂Hi) ∧
      max (-1) (-(table1Beta / table1Alpha) * c₂Lo - (1 / table1K) * c₁Lo) < table1Chi ∧
      max (-1) (-(table1Gamma / table1Nu) * (table1Mu - c₁Hi)) < table1Theta ∧
      0 < ζ₂ ∧ (∀ t ≥ 0, ζ₂ ≤ table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta) := by
  obtain ⟨hpα, hpK, hpβ, hpδ, hpγ, _, _, _, hpco, _, _⟩ := table1_params
  obtain ⟨m₁, m₂, hm₁0, hm₂0, hsol⟩ :=
    ODE.exists_isLogisticLotkaVolterraSol hpα hpK hpβ hpδ hpγ hx₀ hy₀
  obtain ⟨hltK, c₁Lo, c₁Hi, c₂Lo, c₂Hi, hc₁Lo, hc₁, hc₁Hi_lt, hc₂Lo, hc₂, hbd⟩ :=
    exists_bounds_lt_carrying_of_isLogisticLotkaVolterraSol hpα hpK hpβ hpδ hpγ hpco hsol
      (hm₁0.symm ▸ hx₀) (hm₁0.symm ▸ hxK) (hm₂0.symm ▸ hy₀)
  have hc₁Hi_mu : c₁Hi < table1Mu := by simpa [table1K_eq, table1Mu_eq] using hc₁Hi_lt
  have hl := (ODE.tendsto_equil_of_isLogisticLotkaVolterraSol hpα hpK hpβ hpδ hpγ hpco hsol
    (hm₁0.symm ▸ hx₀) (hm₂0.symm ▸ hy₀)).1
  rw [show table1Delta / table1Gamma = 10 / 3 by norm_num [table1Delta_eq, table1Gamma_eq]] at hl
  refine ⟨m₁, m₂, c₁Lo, c₁Hi, c₂Lo, c₂Hi, hm₁0, hm₂0, hsol, hltK, hl, hc₁Lo, hc₁, hc₁Hi_mu,
    hc₂Lo, hc₂, hbd, by rw [table1Beta_eq, table1Alpha_eq, table1K_eq, table1Chi_eq]
                        exact max_lt (by norm_num) (by linarith),
    by rw [table1Gamma_eq, table1Nu_eq, table1Theta_eq]; exact max_lt (by norm_num) (by linarith),
    by rw [table1Gamma_eq, table1Nu_eq, table1Theta_eq]; linarith,
    fun t ht ↦ by rw [table1Gamma_eq]; linarith [(hbd t ht).2.1]⟩

/-- Genuine-carrier counterexample on Table 1 + `K = 10` showing that the printed instantaneous
Gronwall bound fails strictly along an actual coupled trajectory. -/
theorem logistic_instantaneous_gronwall_discrepancy :
    let v₂Inf := (logisticVarEquil table1Alpha table1K table1Chi table1Nu table1Theta
      table1Beta table1Gamma table1Mu table1Sigma1 table1Sigma2).2
    ∃ (m₁ m₂ v₂ : ℝ → ℝ) (c₁Lo c₁Hi c₂Lo c₂Hi ζ₂ t₁ : ℝ), m₁ 0 = 10 / 3 ∧ m₂ 0 = 1 ∧
      v₂ 0 = v₂Inf ∧ 0 < t₁ ∧ ODE.IsLogisticLotkaVolterraSol table1Alpha table1K table1Beta
        table1Delta table1Gamma m₁ m₂ ∧ ODE.IsScalarLinearForcedSol
        (fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta))
        (fun t ↦ table1Sigma2 * m₁ t * m₂ t) v₂ ∧ 0 < c₁Lo ∧ c₁Lo ≤ c₁Hi ∧ c₁Hi < table1Mu ∧
      0 < c₂Lo ∧ c₂Lo ≤ c₂Hi ∧
      (∀ t ≥ 0, c₁Lo ≤ m₁ t ∧ m₁ t ≤ c₁Hi ∧ c₂Lo ≤ m₂ t ∧ m₂ t ≤ c₂Hi) ∧
      max (-1) (-(table1Gamma / table1Nu) * (table1Mu - c₁Hi)) < table1Theta ∧ 0 < ζ₂ ∧
      (∀ t ≥ 0, ζ₂ ≤ table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta) ∧
      |v₂ 0 - v₂Inf| * Real.exp (-2 * ζ₂ * t₁) + ((table1Gamma * (table1Mu + c₁Hi) +
        table1Nu * |table1Theta|) / ζ₂) * |table1Sigma2 * m₁ t₁ * m₂ t₁ /
          (2 * (table1Gamma * (table1Mu - m₁ t₁) + table1Nu * table1Theta)) - v₂Inf| <
        |v₂ t₁ - v₂Inf| := by
  intro v₂Inf; have hv₂Inf_val : v₂Inf = 1 / 450 := congr_arg Prod.snd table1_equil_values.2
  obtain ⟨m₁, m₂, c₁Lo, c₁Hi, c₂Lo, c₂Hi, hm₁0, hm₂0, hsol, hltK, hm₁_lim,
    hc₁Lo, hc₁, hc₁Hi_mu, hc₂Lo, hc₂, hbd, _, hθ_adm, hζ₂_pos, hζ₂_le⟩ :=
    table1_sol_bounds (x₀ := 10 / 3) (y₀ := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hm₁_cont, hm₂_cont⟩ := sol_continuousOn hsol
  let a₂ := fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta)
  let b₂ := fun t ↦ table1Sigma2 * m₁ t * m₂ t
  have hc := logistic_forcing_continuousOn (α := 0) (K := 1) (χ := 0) (ν := table1Nu)
    (θ := table1Theta) (β := 0) (γ := table1Gamma) (μ := table1Mu) (σ₁ := 0) (σ₂ := table1Sigma2)
    hm₁_cont hm₂_cont
  have ha₂_pos : ∀ t ≥ 0, 0 < a₂ t := fun t ht ↦ by dsimp only [a₂]; linarith [hζ₂_le t ht]
  let v₂ := ODE.scalarLinearForcedSol a₂ b₂ v₂Inf; let F₂ := fun t ↦ b₂ t / a₂ t
  have hv₂0 : v₂ 0 = v₂Inf := ODE.scalarLinearForcedSol_zero a₂ b₂ v₂Inf
  have hv₂_sol := ODE.isScalarLinearForcedSol_scalarLinearForcedSol hc.2.2.1 hc.2.2.2 v₂Inf
  have hF₂_cont : ContinuousOn F₂ (Set.Ici 0) :=
    hc.2.2.2.div hc.2.2.1 fun t ht ↦ (ha₂_pos t ht).ne'
  have hF₂0 : F₂ 0 = 1 / 600 := by
    dsimp only [F₂, a₂, b₂]; rw [hm₁0, hm₂0]
    norm_num [table1Sigma2_eq, table1Gamma_eq, table1Mu_eq, table1Nu_eq, table1Theta_eq]
  have hd0 : HasDerivAt m₁ (5 / 9) 0 := ((ODE.isLogisticLotkaVolterraSol_iff.mp hsol 0 le_rfl).1
    ).congr_deriv (by rw [hm₁0, hm₂0]; norm_num [table1Alpha_eq, table1K_eq, table1Beta_eq])
  obtain ⟨t_pos, ht_slope, ht_pos⟩ := (((hasDerivAt_iff_tendsto_slope_left_right.mp hd0).2
    ).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 5 / 9)) |>.and self_mem_nhdsWithin).exists
  have ht_pos' : 0 < t_pos := ht_pos; have hm₁_tpos : 10 / 3 < m₁ t_pos := by
    rw [slope_def_field, sub_zero, hm₁0, div_pos_iff_of_pos_right ht_pos'] at ht_slope; linarith
  obtain ⟨T_far, hT_far⟩ := (hm₁_lim.eventually
    (Iio_mem_nhds (by linarith : 10 / 3 < (10 / 3 + m₁ t_pos) / 2))).exists_forall_of_atTop
  set T_big := max (T_far + 1) (t_pos + 1)
  have ht_le_T : t_pos ≤ T_big := by linarith [le_max_right (T_far + 1) (t_pos + 1)]
  obtain ⟨t_max, ht_max_mem, ht_max_is⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (ht_pos'.le.trans ht_le_T)) (hm₁_cont.mono Set.Icc_subset_Ici_self)
  have hm₁_tmax_gt : 10 / 3 < m₁ t_max := hm₁_tpos.trans_le (ht_max_is ⟨ht_pos'.le, ht_le_T⟩)
  have ht_max_pos : 0 < t_max := lt_of_le_of_ne ht_max_mem.1 fun h0 ↦ by
    rw [← h0, hm₁0] at hm₁_tmax_gt; linarith
  have ht_max_lt : t_max < T_big := lt_of_le_of_ne ht_max_mem.2 fun hT ↦ by
    have hfar := hT_far T_big (by linarith [le_max_left (T_far + 1) (t_pos + 1)])
    have hle : m₁ t_pos ≤ m₁ t_max := ht_max_is ⟨ht_pos'.le, ht_le_T⟩
    rw [← hT] at hfar; linarith
  have hd_tmax0 := (ht_max_is.isLocalMax (Icc_mem_nhds ht_max_pos ht_max_lt)).hasDerivAt_eq_zero
    (ODE.isLogisticLotkaVolterraSol_iff.mp hsol t_max ht_max_pos.le).1
  have hm₂_tmax : m₂ t_max = (10 - m₁ t_max) / 5 := by
    rw [table1Alpha_eq, table1K_eq, table1Beta_eq] at hd_tmax0
    rcases mul_eq_zero.mp (show m₁ t_max * (5 * m₂ t_max - (10 - m₁ t_max)) = 0 by linarith)
      with h0 | h0 <;> linarith
  have hF₂_tmax : v₂Inf < F₂ t_max := by
    have h10 : 10 - m₁ t_max ≠ 0 := by
      have := hltK t_max ht_max_pos.le; rw [table1K_eq] at this; linarith
    rw [show F₂ t_max = m₁ t_max / 1500 by
      dsimp only [F₂, a₂, b₂]; rw [hm₂_tmax, table1Sigma2_eq, table1Gamma_eq, table1Mu_eq,
        table1Nu_eq, table1Theta_eq]; field_simp [h10]; ring, hv₂Inf_val]; linarith
  let H : Set ℝ := Set.Icc 0 t_max ∩ F₂ ⁻¹' {v₂Inf}; set t₁ := sInf H
  have hH_bdd : BddBelow H := ⟨0, fun _ h ↦ h.1.1⟩
  have ht₁_H : t₁ ∈ H := ((hF₂_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_singleton).csInf_mem (intermediate_value_Icc ht_max_pos.le
    (hF₂_cont.mono Set.Icc_subset_Ici_self)
    ⟨by rw [hF₂0, hv₂Inf_val]; norm_num, hF₂_tmax.le⟩) hH_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_H.1.1 fun h0 ↦ by
    have hF : F₂ t₁ = v₂Inf := ht₁_H.2; rw [← h0, hF₂0, hv₂Inf_val] at hF; norm_num at hF
  have hF₂_le : ∀ s ∈ Set.Icc 0 t₁, F₂ s ≤ v₂Inf := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt; · exact ht₁_H.2.le
    by_contra hgt; obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hs.1
      (hF₂_cont.mono Set.Icc_subset_Ici_self)
      ⟨by rw [hF₂0, hv₂Inf_val]; norm_num, (not_le.mp hgt).le⟩
    linarith [csInf_le hH_bdd
      ⟨⟨hu_mem.1, hu_mem.2.trans (hlt.le.trans ht₁_H.1.2)⟩, hu_eq⟩, hu_mem.2]
  let r := fun s ↦ b₂ s - a₂ s * v₂Inf
  have hr_cont : ContinuousOn r (Set.Ici 0) := hc.2.2.2.sub (hc.2.2.1.mul continuousOn_const)
  have hw_sol : ODE.IsScalarLinearForcedSol a₂ r (fun s ↦ v₂ s - v₂Inf) :=
    (ODE.isScalarLinearForcedSol_iff _ _ _).mpr fun s hs ↦
      (((ODE.isScalarLinearForcedSol_iff _ _ _).mp hv₂_sol s hs).sub_const v₂Inf).congr_deriv
        (by dsimp only [r]; ring)
  have hrep := ODE.eq_scalarLinearForcedSol hc.2.2.1 hr_cont hw_sol t₁ ht₁_pos.le
  rw [hv₂0, sub_self, ODE.scalarLinearForcedSol_apply, zero_mul, zero_add] at hrep
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-∫ u in s..t₁, a₂ u)) (Set.Icc 0 t₁) := by
    have hp := intervalIntegral.continuousOn_primitive_interval_left (a := 0) (b := t₁) (by
      rw [Set.uIcc_of_le ht₁_pos.le]
      exact (hc.2.2.1.mono Set.Icc_subset_Ici_self).integrableOn_Icc (μ := volume))
    rw [Set.uIcc_of_le ht₁_pos.le] at hp; exact Real.continuous_exp.comp_continuousOn hp.neg
  let q := fun s ↦ -r s * Real.exp (-∫ u in s..t₁, a₂ u)
  have hq_pos0 : 0 < q 0 := mul_pos (by
    have := (div_lt_iff₀ (ha₂_pos 0 le_rfl)).mp
      (show F₂ 0 < v₂Inf by rw [hF₂0, hv₂Inf_val]; norm_num)
    dsimp only [q, r]; linarith) (Real.exp_pos _)
  have hint_pos : 0 < ∫ s in (0 : ℝ)..t₁, q s := intervalIntegral.integral_pos ht₁_pos
    ((hr_cont.neg.mono Set.Icc_subset_Ici_self).mul hexp_cont) (fun s hs ↦ mul_nonneg (by
      have := (div_le_iff₀ (ha₂_pos s hs.1.le)).mp (hF₂_le s ⟨hs.1.le, hs.2⟩)
      dsimp only [q, r]; linarith) (Real.exp_pos _).le) ⟨0, ⟨le_rfl, ht₁_pos.le⟩, hq_pos0⟩
  have hv_neg : v₂ t₁ - v₂Inf < 0 := by
    rw [intervalIntegral.integral_congr fun s _ ↦ (by dsimp only [q]; ring :
      r s * Real.exp (-∫ u in s..t₁, a₂ u) = -q s), intervalIntegral.integral_neg] at hrep
    linarith
  refine ⟨m₁, m₂, v₂, c₁Lo, c₁Hi, c₂Lo, c₂Hi, _, t₁, hm₁0, hm₂0, hv₂0, ht₁_pos, hsol, hv₂_sol,
    hc₁Lo, hc₁, hc₁Hi_mu, hc₂Lo, hc₂, hbd, hθ_adm, hζ₂_pos, hζ₂_le, ?_⟩
  rw [hv₂0, show table1Sigma2 * m₁ t₁ * m₂ t₁ /
    (2 * (table1Gamma * (table1Mu - m₁ t₁) + table1Nu * table1Theta)) = v₂Inf from ht₁_H.2,
    sub_self, abs_zero, zero_mul, mul_zero, add_zero, abs_of_neg hv_neg]; linarith

/-! ### 3. Remark 5 Stationary Gamma Distribution and Table 1 Intended-Domain Witness -/

/-- Global stationary Gamma prey density `f₁^∞` evaluated at `m^∞` (`Remark 5`). -/
noncomputable def logisticGlobalEquilPrey (α K χ β γ μ ν σ₁ : ℝ) : ℝ → ℝ :=
  let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
  logisticGammaPreyEquil α K χ β σ₁ mInf.1 mInf.2
theorem logisticGlobalEquilPrey_def : logisticGlobalEquilPrey = fun α K χ β γ μ ν σ₁ ↦
    let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
    logisticGammaPreyEquil α K χ β σ₁ mInf.1 mInf.2 := by rfl
@[simp, grind =] theorem logisticGlobalEquilPrey_apply (α K χ β γ μ ν σ₁ x : ℝ) :
    logisticGlobalEquilPrey α K χ β γ μ ν σ₁ x =
      let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
      logisticGammaPreyEquil α K χ β σ₁ mInf.1 mInf.2 x := by rfl
/-- Global stationary Gamma predator density `f₂^∞` evaluated at `m^∞` (`Remark 5`). -/
noncomputable def logisticGlobalEquilPredator (α K θ β γ μ ν σ₂ : ℝ) : ℝ → ℝ :=
  let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
  logisticGammaPredatorEquil ν θ γ μ σ₂ mInf.1 mInf.2
theorem logisticGlobalEquilPredator_def : logisticGlobalEquilPredator = fun α K θ β γ μ ν σ₂ ↦
    let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
    logisticGammaPredatorEquil ν θ γ μ σ₂ mInf.1 mInf.2 := by rfl
@[simp, grind =] theorem logisticGlobalEquilPredator_apply (α K θ β γ μ ν σ₂ y : ℝ) :
    logisticGlobalEquilPredator α K θ β γ μ ν σ₂ y =
      let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
      logisticGammaPredatorEquil ν θ γ μ σ₂ mInf.1 mInf.2 y := by rfl

private lemma integrableOn_pow_mul_gammaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * ProbabilityTheory.gammaPDFReal a b x)
      (Set.Ici (0 : ℝ)) := by
  have hint := (TauCeti.Probability.integrable_gammaMeasure_iff ha hb).mp
    (TauCeti.Probability.integrable_pow_gammaMeasure ha hb n)
  exact (hint.congr (Filter.Eventually.of_forall fun x ↦ by
    simp [smul_eq_mul, mul_comm])).integrableOn

/-- `Remark 5`: `(f₁^∞, f₂^∞)` has zero Fokker–Planck flux on `(0, ∞)`, unit masses, exact
equilibrium moments `(m^∞, v^∞)`, and forms a global stationary weak solution. -/
theorem isWeakFPLogisticSol_globalEquil {α K χ ν θ β γ μ σ₁ σ₂ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (hδ : 0 < γ * μ - ν) (hcoex : γ * μ - ν < γ * K) (hχ : -1 < χ) (hθ : -1 < θ) :
    let mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
    let vInf := logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂
    let f₁Inf := logisticGlobalEquilPrey α K χ β γ μ ν σ₁
    let f₂Inf := logisticGlobalEquilPredator α K θ β γ μ ν σ₂
    (∀ x > 0, 0 < f₁Inf x ∧ fpFlux (σ₁ * (mInf.1 + mInf.2)) (1 / 2)
      (β * mInf.2 + (α / K) * mInf.1 + α * χ) (α * (χ + 1) * mInf.1) f₁Inf x = 0) ∧
    (∀ y > 0, 0 < f₂Inf y ∧ fpFlux (σ₂ * mInf.1) (1 / 2) (γ * (μ - mInf.1) + ν * θ)
      (ν * (θ + 1) * mInf.2) f₂Inf y = 0) ∧ posMass f₁Inf = 1 ∧ posMass f₂Inf = 1 ∧
    (posMean f₁Inf, posMean f₂Inf) = mInf ∧ (posVariance f₁Inf, posVariance f₂Inf) = vInf ∧
    IsWeakFPLogisticSol α K χ ν θ β γ μ σ₁ σ₂ (fun x _ ↦ f₁Inf x) (fun y _ ↦ f₂Inf y) := by
  intro mInf vInf f₁ f₂; have ⟨hχ1, hθ1⟩ : 0 < χ + 1 ∧ 0 < θ + 1 := ⟨by linarith, by linarith⟩
  obtain ⟨hm1_pos, hm2_pos⟩ := ODE.logisticLotkaVolterraEquil_pos hα hK hβ hδ hγ hcoex
  have hd1 : 0 < β * mInf.2 + (α / K) * mInf.1 + α * χ := by
    dsimp only [mInf]; rw [equil_denom_prey hK.ne' hβ.ne' hγ.ne']; positivity
  have hd2 : 0 < γ * (μ - mInf.1) + ν * θ := by
    dsimp only [mInf]; rw [equil_denom_predator hγ.ne']; positivity
  have hmom1 := logisticGammaPreyEquil_moments (σ₁ := σ₁) hα hσ₁ hm1_pos hm2_pos hχ hd1
  have hmom2 := logisticGammaPredatorEquil_moments (σ₂ := σ₂) hν hσ₂ hm1_pos hm2_pos hθ hd2
  have hfp_mean := (logisticEquilMean_fixedPoint_iff hα hK hβ hγ hν hχ hθ
    hm1_pos hm2_pos hd1 hd2).mpr rfl
  have hfp_var := (logisticVarEquil_unique_fixedPoint (μ := μ) (σ₁ := σ₁) (σ₂ := σ₂)
    (v₁ := 0) (v₂ := 0) hα hK hβ hγ hν hχ hθ).2
  have hf1_eq : (fun x ↦ f₁ x) = ProbabilityTheory.gammaPDFReal
      (logisticGammaPreyShape α χ σ₁ mInf.1 mInf.2)
      (logisticGammaPreyRate α K χ β σ₁ mInf.1 mInf.2) := by
    ext x; dsimp only [f₁]; rw [logisticGlobalEquilPrey_apply, logisticGammaPreyEquil_apply]
  have hf2_eq : (fun y ↦ f₂ y) = ProbabilityTheory.gammaPDFReal
      (logisticGammaPredatorShape ν θ σ₂ mInf.1 mInf.2)
      (logisticGammaPredatorRate ν θ γ μ σ₂ mInf.1) := by
    ext y; dsimp only [f₂]; rw [logisticGlobalEquilPredator_apply, logisticGammaPredatorEquil_apply]
  have ⟨hmean1, hmean2⟩ : posMean f₁ = mInf.1 ∧ posMean f₂ = mInf.2 :=
    ⟨hmom1.2.1.trans hfp_mean.1, hmom2.2.1.trans hfp_mean.2⟩
  have ⟨ha1, hb1⟩ : 0 < logisticGammaPreyShape α χ σ₁ mInf.1 mInf.2 ∧
      0 < logisticGammaPreyRate α K χ β σ₁ mInf.1 mInf.2 :=
    ⟨by rw [logisticGammaPreyShape_apply]; positivity,
     by rw [logisticGammaPreyRate_apply]; positivity⟩
  have ⟨ha2, hb2⟩ : 0 < logisticGammaPredatorShape ν θ σ₂ mInf.1 mInf.2 ∧
      0 < logisticGammaPredatorRate ν θ γ μ σ₂ mInf.1 :=
    ⟨by rw [logisticGammaPredatorShape_apply]; positivity,
     by rw [logisticGammaPredatorRate_apply]; positivity⟩
  refine ⟨fun x hx ↦ fpFlux_logisticGammaPreyEquil_eq_zero hα hσ₁ hm1_pos hm2_pos hx hχ hd1,
    fun y hy ↦ fpFlux_logisticGammaPredatorEquil_eq_zero hν hσ₂ hm1_pos hm2_pos hy hθ hd2,
    hmom1.1, hmom2.1, Prod.ext hmean1 hmean2, (Prod.ext hmom1.2.2.1 hmom2.2.2.1).trans hfp_var,
    isWeakFPLogisticSol_iff.mpr ⟨fun _ _ ↦ ?_, fun φ hφ t _ ↦ ?_, fun ψ hψ t _ ↦ ?_⟩⟩
  · simp_rw [congr_fun hf1_eq, congr_fun hf2_eq]
    exact ⟨fun x _ ↦ ProbabilityTheory.gammaPDFReal_nonneg ha1 hb1 x,
      fun y _ ↦ ProbabilityTheory.gammaPDFReal_nonneg ha2 hb2 y,
      by simpa using integrableOn_pow_mul_gammaPDFReal ha1 hb1 0,
      by simpa using integrableOn_pow_mul_gammaPDFReal ha1 hb1 1,
      integrableOn_pow_mul_gammaPDFReal ha1 hb1 2,
      by simpa using integrableOn_pow_mul_gammaPDFReal ha2 hb2 0,
      by simpa using integrableOn_pow_mul_gammaPDFReal ha2 hb2 1,
      integrableOn_pow_mul_gammaPDFReal ha2 hb2 2⟩
  · change HasDerivAt _ (weakFPLogisticPreyGen α K χ β σ₁ (posMean f₁) (posMean f₂) φ f₁) t
    rw [hmean1, hmean2, show weakFPLogisticPreyGen α K χ β σ₁ mInf.1 mInf.2 φ f₁ = 0 by
      rw [weakFPLogisticPreyGen_apply]; simp_rw [congr_fun hf1_eq]
      exact weakGen_gammaPDFReal_eq_zero (by positivity) ha1 hb1
        (by rw [logisticGammaPreyShape_apply]; ring)
        (by rw [logisticGammaPreyRate_apply]) hφ]; exact hasDerivAt_const t _
  · change HasDerivAt _ (weakFPLogisticPredatorGen ν θ γ μ σ₂ (posMean f₁) (posMean f₂) ψ f₂) t
    rw [hmean1, hmean2, show weakFPLogisticPredatorGen ν θ γ μ σ₂ mInf.1 mInf.2 ψ f₂ = 0 by
      rw [weakFPLogisticPredatorGen_apply]; simp_rw [congr_fun hf2_eq]
      exact weakGen_gammaPDFReal_eq_zero (by positivity) ha2 hb2
        (by rw [logisticGammaPredatorShape_apply]; ring)
        (by rw [logisticGammaPredatorRate_apply]) hψ]; exact hasDerivAt_const t _

private lemma mul_rpow_sub_one_pos {x a : ℝ} (hx : 0 < x) : x * x ^ (a - 1) = x ^ a := by
  conv_lhs => lhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]; congr 1; ring

private lemma hasDerivAt_exp_neg_mul_pos (b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-(b * u))) (-b * Real.exp (-(b * x))) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (-b) * u) (-b) x := by
    simpa using (hasDerivAt_id x).const_mul (-b)
  have heq : (fun u : ℝ ↦ Real.exp (-(b * u))) = fun u ↦ Real.exp ((-b) * u) := by
    ext u; rw [neg_mul]
  rw [heq, neg_mul]; simpa [mul_comm] using h1.exp

private lemma fpFlux_gammaPDFReal_params_eq {σCoeff driftLin driftConst a b : ℝ}
    (hσ : 0 < σCoeff) (ha : 0 < a) (hb : 0 < b)
    (hflux : ∀ x > 0, fpFlux σCoeff (1 / 2) driftLin driftConst
      (ProbabilityTheory.gammaPDFReal a b) x = 0) :
    a = 2 * driftConst / σCoeff ∧ b = 2 * driftLin / σCoeff := by
  have hlin : ∀ x > 0, (σCoeff / 2 * a - driftConst) + (driftLin - σCoeff / 2 * b) * x = 0 := by
    intro x hx
    have hev : (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) * ProbabilityTheory.gammaPDFReal a b u) =ᶠ[𝓝 x]
        fun u ↦ (b ^ a / Real.Gamma a) * (u ^ a * Real.exp (-(b * u))) := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
        TauCeti.Probability.gammaPDFReal_of_nonneg hu.le]
      linear_combination
        (b ^ a / Real.Gamma a) * Real.exp (-(b * u)) * mul_rpow_sub_one_pos (a := a) hu
    have hd_prod : HasDerivAt (fun u ↦ (b ^ a / Real.Gamma a) * (u ^ a * Real.exp (-(b * u))))
        ((b ^ a / Real.Gamma a) *
          (a * x ^ (a - 1) * Real.exp (-(b * x)) + x ^ a * (-b * Real.exp (-(b * x))))) x :=
      ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).mul
        (hasDerivAt_exp_neg_mul_pos b x)).const_mul _
    have hfl := hflux x hx
    rw [fpFlux_apply, hev.deriv_eq, hd_prod.deriv, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
      ← mul_rpow_sub_one_pos (a := a) hx] at hfl
    have hpow_pos : 0 < b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) :=
      mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hb a) (Real.Gamma_pos_of_pos ha))
        (Real.rpow_pos_of_pos hx (a - 1))) (Real.exp_pos _)
    have hfac : ((σCoeff / 2 * a - driftConst) + (driftLin - σCoeff / 2 * b) * x) *
        (b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x))) = 0 := by
      linear_combination hfl
    exact (mul_eq_zero.mp hfac).resolve_right hpow_pos.ne'
  have h1 := hlin 1 one_pos
  have h2 := hlin 2 two_pos
  have hb_eq : b = 2 * driftLin / σCoeff := by
    have hdiff : driftLin - σCoeff / 2 * b = 0 := by linarith
    field_simp [hσ.ne']
    linarith
  have ha_eq : a = 2 * driftConst / σCoeff := by
    have ha0 : σCoeff / 2 * a - driftConst = 0 := by linarith
    field_simp [hσ.ne']
    linarith
  exact ⟨ha_eq, hb_eq⟩

/-- `Remark 5` uniqueness (self-consistent zero-flux characterization): among uniform-in-time
Gamma density pairs `(gammaPDFReal a₁ b₁, gammaPDFReal a₂ b₂)` with `a₁, b₁, a₂, b₂ > 0`,
`(f₁^∞, f₂^∞)` is the unique pair satisfying the self-consistent zero-flux Fokker–Planck equations
on `(0, ∞)`. -/
theorem eq_logisticGlobalEquil_of_fpFlux_eq_zero_iff {α K χ ν θ β γ μ σ₁ σ₂ a₁ b₁ a₂ b₂ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (hδ : 0 < γ * μ - ν) (hcoex : γ * μ - ν < γ * K) (hχ : -1 < χ) (hθ : -1 < θ)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    let g₁ := ProbabilityTheory.gammaPDFReal a₁ b₁
    let g₂ := ProbabilityTheory.gammaPDFReal a₂ b₂
    let m₁ := posMean g₁
    let m₂ := posMean g₂
    ((∀ x > 0, fpFlux (σ₁ * (m₁ + m₂)) (1 / 2) (β * m₂ + (α / K) * m₁ + α * χ)
        (α * (χ + 1) * m₁) g₁ x = 0) ∧
      (∀ y > 0, fpFlux (σ₂ * m₁) (1 / 2) (γ * (μ - m₁) + ν * θ)
        (ν * (θ + 1) * m₂) g₂ y = 0)) ↔
      g₁ = logisticGlobalEquilPrey α K χ β γ μ ν σ₁ ∧
      g₂ = logisticGlobalEquilPredator α K θ β γ μ ν σ₂ := by
  intro g₁ g₂ m₁ m₂
  have hg := isWeakFPLogisticSol_globalEquil hα hK hβ hγ hν hσ₁ hσ₂ hδ hcoex hχ hθ
  refine ⟨fun ⟨hfl₁, hfl₂⟩ ↦ ?_, fun ⟨heq₁, heq₂⟩ ↦ ?_⟩
  · have hm₁ : m₁ = a₁ / b₁ := posMean_gammaPDFReal ha₁ hb₁
    have hm₂ : m₂ = a₂ / b₂ := posMean_gammaPDFReal ha₂ hb₂
    have hm₁_pos : 0 < m₁ := hm₁.symm ▸ div_pos ha₁ hb₁
    have hm₂_pos : 0 < m₂ := hm₂.symm ▸ div_pos ha₂ hb₂
    have hσ1_pos : 0 < σ₁ * (m₁ + m₂) := by positivity
    have hσ2_pos : 0 < σ₂ * m₁ := by positivity
    obtain ⟨ha1_eq, hb1_eq⟩ := fpFlux_gammaPDFReal_params_eq hσ1_pos ha₁ hb₁ hfl₁
    obtain ⟨ha2_eq, hb2_eq⟩ := fpFlux_gammaPDFReal_params_eq hσ2_pos ha₂ hb₂ hfl₂
    have hd₁_pos : 0 < β * m₂ + (α / K) * m₁ + α * χ := by
      have hmul : σ₁ * (m₁ + m₂) * b₁ = 2 * (β * m₂ + (α / K) * m₁ + α * χ) := by
        rw [hb1_eq]; field_simp [hσ1_pos.ne']
      nlinarith [mul_pos hσ1_pos hb₁]
    have hd₂_pos : 0 < γ * (μ - m₁) + ν * θ := by
      have hmul : σ₂ * m₁ * b₂ = 2 * (γ * (μ - m₁) + ν * θ) := by
        rw [hb2_eq]; field_simp [hσ2_pos.ne']
      nlinarith [mul_pos hσ2_pos hb₂]
    have hm1_fp : logisticEquilMeanPrey α K χ β m₁ m₂ = m₁ := by
      rw [logisticEquilMeanPrey_apply]
      calc α * (χ + 1) * m₁ / (β * m₂ + (α / K) * m₁ + α * χ)
          = a₁ / b₁ := by rw [ha1_eq, hb1_eq]; field_simp [hσ1_pos.ne', hd₁_pos.ne']
        _ = m₁ := hm₁.symm
    have hm2_fp : logisticEquilMeanPredator ν θ γ μ m₁ m₂ = m₂ := by
      rw [logisticEquilMeanPredator_apply]
      calc ν * (θ + 1) * m₂ / (γ * (μ - m₁) + ν * θ)
          = a₂ / b₂ := by rw [ha2_eq, hb2_eq]; field_simp [hσ2_pos.ne', hd₂_pos.ne']
        _ = m₂ := hm₂.symm
    have hm_eq : (m₁, m₂) = ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ :=
      (logisticEquilMean_fixedPoint_iff hα hK hβ hγ hν hχ hθ hm₁_pos hm₂_pos hd₁_pos hd₂_pos).mp
        ⟨hm1_fp, hm2_fp⟩
    obtain ⟨hm1_inf, hm2_inf⟩ := Prod.ext_iff.mp hm_eq
    dsimp only at hm1_inf hm2_inf
    have ha₁_sh : a₁ = logisticGammaPreyShape α χ σ₁
        (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1
        (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).2 := by
      rw [ha1_eq, logisticGammaPreyShape_apply, hm1_inf, hm2_inf]; ring
    have hb₁_rt : b₁ = logisticGammaPreyRate α K χ β σ₁
        (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1
        (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).2 := by
      rw [hb1_eq, logisticGammaPreyRate_apply, hm1_inf, hm2_inf]
    have ha₂_sh : a₂ = logisticGammaPredatorShape ν θ σ₂
        (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1
        (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).2 := by
      rw [ha2_eq, logisticGammaPredatorShape_apply, hm1_inf, hm2_inf]; ring
    have hb₂_rt : b₂ = logisticGammaPredatorRate ν θ γ μ σ₂
        (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1 := by
      rw [hb2_eq, logisticGammaPredatorRate_apply, hm1_inf]
    refine ⟨?_, ?_⟩
    · dsimp only [g₁]
      rw [ha₁_sh, hb₁_rt, logisticGlobalEquilPrey_def, logisticGammaPreyEquil_def]
    · dsimp only [g₂]
      rw [ha₂_sh, hb₂_rt, logisticGlobalEquilPredator_def, logisticGammaPredatorEquil_def]
  · have hm_eq : (m₁, m₂) = ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ := by
      dsimp only [m₁, m₂]; rw [heq₁, heq₂]; exact hg.2.2.2.2.1
    obtain ⟨hm1_inf, hm2_inf⟩ := Prod.ext_iff.mp hm_eq
    dsimp only at hm1_inf hm2_inf
    rw [heq₁, heq₂, hm1_inf, hm2_inf]
    exact ⟨fun x hx ↦ (hg.1 x hx).2, fun y hy ↦ (hg.2.1 y hy).2⟩

/-- `Remark 5` uniqueness (stationary weak Fokker–Planck PDE characterization): among
uniform-in-time Gamma probability density pairs `(gammaPDFReal a₁ b₁, gammaPDFReal a₂ b₂)` with
`a₁, b₁, a₂, b₂ > 0`, `(f₁^∞, f₂^∞)` is the unique pair solving `IsWeakFPLogisticSol`. -/
theorem eq_logisticGlobalEquil_of_isWeakFPLogisticSol_iff
    {α K χ ν θ β γ μ σ₁ σ₂ a₁ b₁ a₂ b₂ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν) (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (hδ : 0 < γ * μ - ν) (hcoex : γ * μ - ν < γ * K) (hχ : -1 < χ) (hθ : -1 < θ)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    let g₁ := ProbabilityTheory.gammaPDFReal a₁ b₁
    let g₂ := ProbabilityTheory.gammaPDFReal a₂ b₂
    IsWeakFPLogisticSol α K χ ν θ β γ μ σ₁ σ₂ (fun x _ ↦ g₁ x) (fun y _ ↦ g₂ y) ↔
      g₁ = logisticGlobalEquilPrey α K χ β γ μ ν σ₁ ∧
      g₂ = logisticGlobalEquilPredator α K θ β γ μ ν σ₂ := by
  intro g₁ g₂
  have hg := isWeakFPLogisticSol_globalEquil hα hK hβ hγ hν hσ₁ hσ₂ hδ hcoex hχ hθ
  refine ⟨fun hsol ↦ ?_, fun ⟨heq₁, heq₂⟩ ↦ ?_⟩
  · have hmass₁ : posMass g₁ = 1 := posMass_gammaPDFReal ha₁ hb₁
    have hmass₂ : posMass g₂ = 1 := posMass_gammaPDFReal ha₂ hb₂
    have hlv := isLogisticLotkaVolterraSol_of_isWeakFPLogisticSol hsol hmass₁ hmass₂
    have hvar := isScalarLinearForcedSol_variance_of_isWeakFPLogisticSol hsol hmass₁ hmass₂
    have hm1_deriv0 := (ODE.isLogisticLotkaVolterraSol_iff.mp hlv 0 le_rfl).1
    have hm2_deriv0 := (ODE.isLogisticLotkaVolterraSol_iff.mp hlv 0 le_rfl).2
    have hm1_zero : α * (1 - posMean g₁ / K) * posMean g₁ - β * posMean g₁ * posMean g₂ = 0 :=
      ((hasDerivAt_const (0 : ℝ) (posMean g₁)).unique hm1_deriv0).symm
    have hm2_zero : -(γ * μ - ν) * posMean g₂ + γ * posMean g₁ * posMean g₂ = 0 :=
      ((hasDerivAt_const (0 : ℝ) (posMean g₂)).unique hm2_deriv0).symm
    have hm₁_pos : 0 < posMean g₁ := by rw [posMean_gammaPDFReal ha₁ hb₁]; exact div_pos ha₁ hb₁
    have hm₂_pos : 0 < posMean g₂ := by rw [posMean_gammaPDFReal ha₂ hb₂]; exact div_pos ha₂ hb₂
    have hm_eq : (posMean g₁, posMean g₂) = ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ :=
      ODE.eq_logisticLotkaVolterraEquil_of_deriv_zero hK.ne' hβ.ne' hγ.ne' hm₁_pos hm₂_pos
        hm1_zero hm2_zero
    obtain ⟨hm1_inf, hm2_inf⟩ := Prod.ext_iff.mp hm_eq
    dsimp only at hm1_inf hm2_inf
    have hv1_w := (ODE.isScalarLinearForcedSol_iff _ _ _).mp hvar.1 0 le_rfl
    have hv2_w := (ODE.isScalarLinearForcedSol_iff _ _ _).mp hvar.2 0 le_rfl
    have hv1_c := hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (posVariance g₁)
    have hv2_c := hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (posVariance g₂)
    have hv1_deriv_eq :
        -(2 * (β * posMean g₂ + (α / K) * posMean g₁ + α * χ)) * posVariance g₁ +
          σ₁ * posMean g₁ * (posMean g₁ + posMean g₂) = 0 := by
      have h1 := hv1_w.derivWithin (uniqueDiffWithinAt_Ici 0)
      have h2 := hv1_c.derivWithin (uniqueDiffWithinAt_Ici 0)
      dsimp only at h1 h2
      rw [h1] at h2
      simpa using h2
    have hv2_deriv_eq :
        -(2 * (γ * (μ - posMean g₁) + ν * θ)) * posVariance g₂ +
          σ₂ * posMean g₁ * posMean g₂ = 0 := by
      have h1 := hv2_w.derivWithin (uniqueDiffWithinAt_Ici 0)
      have h2 := hv2_c.derivWithin (uniqueDiffWithinAt_Ici 0)
      dsimp only at h1 h2
      rw [h1] at h2
      simpa using h2
    have hv1_zero : -2 * (β * (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).2 +
        (α / K) * (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1 + α * χ) *
        posVariance g₁ + σ₁ * (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1 *
        ((ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1 +
          (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).2) = 0 := by
      rw [← hm1_inf, ← hm2_inf]; linarith
    have hv2_zero : -2 * (γ * (μ - (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1) +
        ν * θ) * posVariance g₂ + σ₂ * (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).1 *
        (ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ).2 = 0 := by
      rw [← hm1_inf, ← hm2_inf]; linarith
    have hv_eq := ((logisticVarEquil_unique_fixedPoint (v₁ := posVariance g₁)
      (v₂ := posVariance g₂) hα hK hβ hγ hν hχ hθ).1).mp ⟨hv1_zero, hv2_zero⟩
    obtain ⟨hv1_inf, hv2_inf⟩ := Prod.ext_iff.mp hv_eq
    dsimp only at hv1_inf hv2_inf
    set mInf := ODE.logisticLotkaVolterraEquil α K β (γ * μ - ν) γ
    have hm1_ab : a₁ / b₁ = mInf.1 := (posMean_gammaPDFReal ha₁ hb₁).symm.trans hm1_inf
    have hm2_ab : a₂ / b₂ = mInf.2 := (posMean_gammaPDFReal ha₂ hb₂).symm.trans hm2_inf
    have hv1_ab : a₁ / b₁ ^ 2 = (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).1 :=
      (posVariance_gammaPDFReal ha₁ hb₁).symm.trans hv1_inf
    have hv2_ab : a₂ / b₂ ^ 2 = (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).2 :=
      (posVariance_gammaPDFReal ha₂ hb₂).symm.trans hv2_inf
    have hmInf_pos := ODE.logisticLotkaVolterraEquil_pos hα hK hβ hδ hγ hcoex
    have hvInf_pos := logisticVarEquil_pos hα hK hβ hγ hν hσ₁ hσ₂ hδ hcoex hχ hθ
    have hb₁_eq : b₁ = mInf.1 / (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).1 := by
      rw [← hm1_ab, ← hv1_ab]; field_simp [ha₁.ne', hb₁.ne']
    have ha₁_eq : a₁ = mInf.1 ^ 2 / (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).1 := by
      calc a₁ = (a₁ / b₁) * b₁ := by field_simp [hb₁.ne']
        _ = mInf.1 * (mInf.1 / (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).1) := by
          rw [hm1_ab, hb₁_eq]
        _ = mInf.1 ^ 2 / (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).1 := by ring
    have hb₂_eq : b₂ = mInf.2 / (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).2 := by
      rw [← hm2_ab, ← hv2_ab]; field_simp [ha₂.ne', hb₂.ne']
    have ha₂_eq : a₂ = mInf.2 ^ 2 / (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).2 := by
      calc a₂ = (a₂ / b₂) * b₂ := by field_simp [hb₂.ne']
        _ = mInf.2 * (mInf.2 / (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).2) := by
          rw [hm2_ab, hb₂_eq]
        _ = mInf.2 ^ 2 / (logisticVarEquil α K χ ν θ β γ μ σ₁ σ₂).2 := by ring
    have hd₁_prey := equil_denom_prey (α := α) (χ := χ) (μ := μ) (ν := ν) hK.ne' hβ.ne' hγ.ne'
    have hd₂_pred := equil_denom_predator (θ := θ) (α := α) (K := K) (β := β)
      (μ := μ) (ν := ν) hγ.ne'
    have hχ1 : χ + 1 ≠ 0 := by linarith
    have hθ1 : θ + 1 ≠ 0 := by linarith
    have hb₁_rt : b₁ = logisticGammaPreyRate α K χ β σ₁ mInf.1 mInf.2 := by
      rw [hb₁_eq, logisticVarEquil_fst, logisticGammaPreyRate_apply]
      have hm1_ne : mInf.1 ≠ 0 := hmInf_pos.1.ne'
      rw [show (σ₁ * mInf.1 * (mInf.1 + mInf.2) / (2 * (β * mInf.2 + (α / K) * mInf.1 + α * χ))) =
        (mInf.1 * (σ₁ * (mInf.1 + mInf.2))) / (2 * (β * mInf.2 + (α / K) * mInf.1 + α * χ)) by
        ring]
      rw [div_div_eq_mul_div, mul_div_mul_left _ _ hm1_ne]
    have ha₁_sh : a₁ = logisticGammaPreyShape α χ σ₁ mInf.1 mInf.2 := by
      rw [ha₁_eq, logisticVarEquil_fst, logisticGammaPreyShape_apply]
      dsimp only [mInf]; rw [hd₁_prey]
      field_simp [hσ₁.ne', (add_pos hmInf_pos.1 hmInf_pos.2).ne', hα.ne', hχ1]
    have hb₂_rt : b₂ = logisticGammaPredatorRate ν θ γ μ σ₂ mInf.1 := by
      rw [hb₂_eq, logisticVarEquil_snd, logisticGammaPredatorRate_apply]
      dsimp only [mInf]; field_simp [hσ₂.ne', hmInf_pos.1.ne', hmInf_pos.2.ne']
    have ha₂_sh : a₂ = logisticGammaPredatorShape ν θ σ₂ mInf.1 mInf.2 := by
      rw [ha₂_eq, logisticVarEquil_snd, logisticGammaPredatorShape_apply]
      dsimp only [mInf]; rw [hd₂_pred]
      field_simp [hσ₂.ne', hmInf_pos.1.ne', hν.ne', hθ1]
    refine ⟨?_, ?_⟩
    · dsimp only [g₁]
      rw [ha₁_sh, hb₁_rt, logisticGlobalEquilPrey_def, logisticGammaPreyEquil_def]
    · dsimp only [g₂]
      rw [ha₂_sh, hb₂_rt, logisticGlobalEquilPredator_def, logisticGammaPredatorEquil_def]
  · rw [heq₁, heq₂]; exact hg.2.2.2.2.2.2

/-- Complete Section 4 intended-domain non-vacuity witness on Table 1 + `K = 10` with initial
data `(m₁ 0, m₂ 0) = (4, 3)` and `(v₁ 0, v₂ 0) = (1 / 10, 1 / 10)` (Figures 5 and 6). -/
theorem section4_table1_logistic_witness :
    ODE.logisticLotkaVolterraEquil table1Alpha table1K table1Beta table1Delta table1Gamma =
      (10 / 3, 4 / 3) ∧ logisticVarEquil table1Alpha table1K table1Chi table1Nu table1Theta
      table1Beta table1Gamma table1Mu table1Sigma1 table1Sigma2 = (7 / 900, 1 / 450) ∧
    ∃ (m₁ m₂ v₁ v₂ : ℝ → ℝ) (c₁Lo c₁Hi c₂Lo c₂Hi : ℝ),
      let mEq := fun t ↦ (logisticEquilMeanPrey table1Alpha table1K table1Chi table1Beta (m₁ t)
        (m₂ t), logisticEquilMeanPredator table1Nu table1Theta table1Gamma table1Mu (m₁ t) (m₂ t))
      let vEq := fun t ↦ (logisticEquilVarPrey table1Alpha table1K table1Chi table1Beta
        table1Sigma1 (m₁ t) (m₂ t), logisticEquilVarPredator table1Nu table1Theta table1Gamma
        table1Mu table1Sigma2 (m₁ t) (m₂ t))
      m₁ 0 = 4 ∧ m₂ 0 = 3 ∧ v₁ 0 = 1 / 10 ∧ v₂ 0 = 1 / 10 ∧ ODE.IsLogisticLotkaVolterraSol
        table1Alpha table1K table1Beta table1Delta table1Gamma m₁ m₂ ∧
      ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (table1Beta * m₂ t +
        (table1Alpha / table1K) * m₁ t + table1Alpha * table1Chi))
        (fun t ↦ table1Sigma1 * m₁ t * (m₁ t + m₂ t)) v₁ ∧ ODE.IsScalarLinearForcedSol
        (fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta))
        (fun t ↦ table1Sigma2 * m₁ t * m₂ t) v₂ ∧ 0 < c₁Lo ∧ c₁Lo ≤ c₁Hi ∧ c₁Hi < table1Mu ∧
      0 < c₂Lo ∧ c₂Lo ≤ c₂Hi ∧
      (∀ t ≥ 0, c₁Lo ≤ m₁ t ∧ m₁ t ≤ c₁Hi ∧ c₂Lo ≤ m₂ t ∧ m₂ t ≤ c₂Hi ∧ 0 ≤ v₁ t ∧ 0 ≤ v₂ t) ∧
      max (-1) (-(table1Beta / table1Alpha) * c₂Lo - (1 / table1K) * c₁Lo) < table1Chi ∧
      max (-1) (-(table1Gamma / table1Nu) * (table1Mu - c₁Hi)) < table1Theta ∧
      Tendsto (fun t ↦ (m₁ t, m₂ t)) atTop (𝓝 (10 / 3, 4 / 3)) ∧
      Tendsto mEq atTop (𝓝 (10 / 3, 4 / 3)) ∧
      Tendsto (fun t ↦ dist (m₁ t, m₂ t) (mEq t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (v₁ t, v₂ t)) atTop (𝓝 (7 / 900, 1 / 450)) ∧
      Tendsto vEq atTop (𝓝 (7 / 900, 1 / 450)) ∧
      Tendsto (fun t ↦ dist (v₁ t, v₂ t) (vEq t)) atTop (𝓝 0) := by
  obtain ⟨hpα, hpK, hpβ, _, hpγ, hpν, hpσ₁, hpσ₂, _, hδp, hcoex⟩ := table1_params
  obtain ⟨hmInf, hvInf⟩ := table1_equil_values
  obtain ⟨m₁, m₂, c₁Lo, c₁Hi, c₂Lo, c₂Hi, hm₁0, hm₂0, hsol, _, _,
    hc₁Lo, hc₁, hc₁Hi_mu, hc₂Lo, hc₂, hbd, hχ_adm, hθ_adm, hζ₂_pos, hζ₂_le⟩ :=
    table1_sol_bounds (x₀ := 4) (y₀ := 3) (by norm_num) (by norm_num) (by norm_num)
  have ⟨hm₁0_pos, hm₂0_pos⟩ : 0 < m₁ 0 ∧ 0 < m₂ 0 := by rw [hm₁0, hm₂0]; norm_num
  have hsol' : ODE.IsLogisticLotkaVolterraSol table1Alpha table1K table1Beta
      (table1Gamma * table1Mu - table1Nu) table1Gamma m₁ m₂ := by rwa [← table1Delta_eq_relation]
  obtain ⟨hm₁_cont, hm₂_cont⟩ := sol_continuousOn hsol
  have hc := logistic_forcing_continuousOn (α := table1Alpha) (K := table1K) (χ := table1Chi)
    (ν := table1Nu) (θ := table1Theta) (β := table1Beta) (γ := table1Gamma) (μ := table1Mu)
    (σ₁ := table1Sigma1) (σ₂ := table1Sigma2) hm₁_cont hm₂_cont
  have hv₁_sol := ODE.isScalarLinearForcedSol_scalarLinearForcedSol hc.1 hc.2.1 (1 / 10)
  have hv₂_sol := ODE.isScalarLinearForcedSol_scalarLinearForcedSol hc.2.2.1 hc.2.2.2 (1 / 10)
  set ζ₁ := table1Beta * c₂Lo + (table1Alpha / table1K) * c₁Lo + table1Alpha * table1Chi
  have hζ₁_pos : 0 < ζ₁ := by
    dsimp only [ζ₁]; rw [table1Beta_eq, table1Alpha_eq, table1K_eq, table1Chi_eq]; positivity
  have hζ₁_le : ∀ t ≥ 0, ζ₁ ≤ table1Beta * m₂ t + (table1Alpha / table1K) * m₁ t +
      table1Alpha * table1Chi := fun t ht ↦ by
    have h := hbd t ht; dsimp only [ζ₁]; rw [table1Beta_eq, table1Alpha_eq, table1K_eq]; linarith
  have hv0_nn {a b} : (0 : ℝ) ≤ ODE.scalarLinearForcedSol a b (1 / 10) 0 := by
    rw [ODE.scalarLinearForcedSol_zero]; norm_num
  have hv_ap := logistic_variance_apriori_bounds hpα hpK hpβ hpγ hpσ₁ hpσ₂ hm₁_cont hm₂_cont
    hc₁Lo hc₂Lo hbd hζ₁_pos hζ₂_pos le_rfl le_rfl hv₁_sol hv₂_sol hv0_nn hv0_nn
  have ⟨hχp, hθp⟩ : -1 < table1Chi ∧ -1 < table1Theta := ⟨by norm_num, by norm_num⟩
  obtain ⟨hm_lim, hmeq_lim, hveq_lim⟩ := tendsto_logistic_means_and_equil
    (χ := table1Chi) (θ := table1Theta) (σ₁ := table1Sigma1) (σ₂ := table1Sigma2)
    hpα hpK hpβ hpγ hpν hδp hcoex hχp hθp hsol' hm₁0_pos hm₂0_pos
  obtain ⟨hv_lim, hvdist, _⟩ := tendsto_logistic_variances (χ := table1Chi) (θ := table1Theta)
    hpα hpK hpβ hpγ hpν hδp hcoex hχp hθp hζ₁_pos hζ₂_pos hζ₁_le hζ₂_le hsol' hm₁0_pos hm₂0_pos
    hv₁_sol hv₂_sol
  rw [← table1Delta_eq_relation, hmInf] at hm_lim hmeq_lim; rw [hvInf] at hv_lim hveq_lim
  exact ⟨hmInf, hvInf, m₁, m₂, _, _, c₁Lo, c₁Hi, c₂Lo, c₂Hi, hm₁0, hm₂0,
    ODE.scalarLinearForcedSol_zero _ _ _, ODE.scalarLinearForcedSol_zero _ _ _, hsol, hv₁_sol,
    hv₂_sol, hc₁Lo, hc₁, hc₁Hi_mu, hc₂Lo, hc₂, fun t ht ↦ ⟨(hbd t ht).1, (hbd t ht).2.1,
      (hbd t ht).2.2.1, (hbd t ht).2.2.2, (hv_ap t ht).1, (hv_ap t ht).2.2.2.1⟩, hχ_adm, hθ_adm,
    hm_lim, hmeq_lim, by simpa using hm_lim.dist hmeq_lim, hv_lim, hveq_lim, hvdist⟩

end Papers.arxiv_2502_04160
end
