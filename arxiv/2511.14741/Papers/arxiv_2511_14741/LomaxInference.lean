module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14741.LomaxBounds
public import Papers.arxiv_2511_14741.LomaxEstimation
public import Papers.arxiv_2511_14741.LomaxCaseIVBounds
public import Papers.arxiv_2511_14741.ExponentialInference
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.NumberTheory.SiegelShidlovsky.ExponentialIntegral

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lomax Correlation Limits, Exponential Equivalence, and Sub-Model Errata

Formalizes Section 3.4 (and Subsections 3.4.1–3.4.3) of Jared N. Lakhani, "Pseudo-Poisson
Distributions with Nonlinear Conditional Rates" (`arXiv:2511.14741`) under standard Lean axioms:

* General `γ' → 0+` Lomax correlation limits and exact coincidence with the exponential model's
  `γ → ∞` limits (for full models, `Lomax(η' = 1, γ')`, Case I, and Case III), together with
  commuted `β' → ±∞` limits (`main.tex:872`).
* Case II (`γ' = 1`): closed forms of `{}_{2}F_{2}(1; 2; α')` via `Real.expIntegralSeries` and
  `Real.cauchyExpIntegral` (`main.tex:875-879`), disproof of the typo at `main.tex:877`, exact
  closed-form `lomaxRho` identity (`main.tex:883-886`), `β' → ±∞` limits (`main.tex:890-900`),
  and `α' → 0+` asymptotic limits `±1` (`main.tex:901`).
* Case IV (`γ' = 1`): disproof of the `β' = 1, δ' → 0+` typo omitting `√α'` (`main.tex:907`),
  repaired formula and `α' → 0+` limit `√3 / 3` (`main.tex:911`), plus disproof of the
  `β' = -1, δ' → 1+` sign typo (`main.tex:916`) and its repaired limit.
* Case V (`δ' = 0, γ' = 1`): `α' → 0+` and `β' → ∞` limits (`main.tex:944`), and refutation of
  the inadmissible `β' < 0` limit and `-1 < ρ < 1` claim (`main.tex:948, 950, 964`).
-/

public section

namespace Papers.arxiv_2511_14741

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Nat

/-! ### 1. Exponential–Lomax correlation equivalence (`γ' → 0+`, `γ → ∞`, `β' → ±∞`) -/

private lemma variance_lomaxRate_pos {α' γ' η' : ℝ}
    (hα : 0 < α') (hγ : 0 < γ') (hη : 0 < η') :
    0 < Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
      (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2 := by
  have hp : IsLomaxParams α' 1 γ' 0 η' := by
    rw [isLomaxParams_iff]; exact ⟨hα, hγ, hη, one_ne_zero, by norm_num, le_rfl⟩
  have hm := mean_lt_var_snd_lomaxMeasure hp
  rw [integral_snd_lomaxMeasure hp, variance_snd_lomaxMeasure hp, lomaxMeanSnd_def,
    lomaxVarSnd_def] at hm
  simp only [one_pow, one_mul, zero_add] at hm
  linarith

private lemma neg_div_sqrt_lt_of_sq {a d b : ℝ} (ha : a ≤ 0) (hd : 0 < d) (hb : 0 ≤ b)
    (hsq : b ^ 2 * d < a ^ 2) : a / Real.sqrt d < -b := by
  have hsd := Real.sqrt_pos.mpr hd
  have hlt : b * Real.sqrt d < -a := (sq_lt_sq₀ (mul_nonneg hb hsd.le) (neg_nonneg.mpr ha)).mp
    (by rw [mul_pow, Real.sq_sqrt hd.le, neg_sq]; exact hsq)
  rw [div_lt_iff₀ hsd]; linarith

private lemma tendsto_lomaxSeries_nhdsGT_zero {η' : ℝ} (hη : 0 < η') (α' : ℝ) :
    Tendsto (fun γ' : ℝ ↦ lomaxSeries η' γ' α') (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun γ' : ℝ ↦ lomaxSeries η' γ' α') =ᶠ[𝓝[>] 0]
      fun γ' : ℝ ↦ 1 + ∑' i : ℕ, (γ' / (γ' + (i + 1 : ℕ))) ^ η' *
        (α' ^ (i + 1) / ((i + 1).factorial : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with γ' (hγ' : 0 < γ')
    exact lomaxSeries_eq_one_add_tsum hη.le hγ' α'
  refine Tendsto.congr' hev.symm ?_
  have htsum : Tendsto (fun γ' : ℝ ↦ ∑' i : ℕ, (γ' / (γ' + (i + 1 : ℕ))) ^ η' *
      (α' ^ (i + 1) / ((i + 1).factorial : ℝ))) (𝓝[>] 0) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((Real.summable_pow_div_factorial |α'|).comp_injective Nat.succ_injective) (fun i ↦ ?_) ?_
    · have hdiv : Tendsto (fun γ' : ℝ ↦ γ' / (γ' + ((i + 1 : ℕ) : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun γ' : ℝ ↦ γ' / (γ' + ((i + 1 : ℕ) : ℝ))) 0 :=
          continuousAt_id.div (continuousAt_id.add continuousAt_const) (by positivity)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hrpow : Tendsto (fun γ' : ℝ ↦ (γ' / (γ' + ((i + 1 : ℕ) : ℝ))) ^ η')
          (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ η')) := hdiv.rpow_const (Or.inr hη.le)
      rw [Real.zero_rpow hη.ne'] at hrpow
      simpa using hrpow.mul_const (α' ^ (i + 1) / ((i + 1).factorial : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with γ' (hγ' : 0 < γ') i
      have h01 : 0 ≤ γ' / (γ' + (i + 1 : ℕ)) := by positivity
      have hle1 : γ' / (γ' + (i + 1 : ℕ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h01 _), abs_div,
        abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((i + 1).factorial))]
      exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one h01 hle1 hη.le)
  simpa using tendsto_const_nhds.add htsum

private lemma norm_lomaxSeries_succ_le {η' γ' : ℝ} (hη : 0 ≤ η') (hγ : 0 < γ') (α' : ℝ) :
    ‖lomaxSeries η' (γ' + 1) α'‖ ≤ Real.exp |α'| := by
  have hs : Summable (fun i : ℕ ↦ ((γ' + 1) / ((i : ℝ) + (γ' + 1))) ^ η' *
      (α' ^ i / (i ! : ℝ))) := summable_lomaxSeries hη (by positivity) α'
  have habs : Summable (fun i : ℕ ↦ |α'| ^ i / (i ! : ℝ)) := Real.summable_pow_div_factorial |α'|
  have h1 : ‖lomaxSeries η' (γ' + 1) α'‖ ≤ ∑' i : ℕ, ‖((γ' + 1) / ((i : ℝ) + (γ' + 1))) ^ η' *
      (α' ^ i / (i ! : ℝ))‖ := by
    rw [lomaxSeries_def]; exact norm_tsum_le_tsum_norm hs.norm
  have h2 : (∑' i : ℕ, ‖((γ' + 1) / ((i : ℝ) + (γ' + 1))) ^ η' * (α' ^ i / (i ! : ℝ))‖) ≤
      ∑' i : ℕ, |α'| ^ i / (i ! : ℝ) := by
    refine hs.norm.tsum_le_tsum (fun i ↦ ?_) habs
    have h01 : 0 ≤ (γ' + 1) / ((i : ℝ) + (γ' + 1)) := by positivity
    have hle1 : (γ' + 1) / ((i : ℝ) + (γ' + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h01 _), abs_div,
      abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i.factorial)]
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one h01 hle1 hη)
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  exact h1.trans h2

private lemma tendsto_shift_lomaxSeries_zero {η' : ℝ} (hη : 0 < η') (α' : ℝ) :
    Tendsto (fun γ' : ℝ ↦ (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α') (𝓝[>] 0) (𝓝 0) := by
  have hrpow : Tendsto (fun γ' : ℝ ↦ (γ' / (γ' + 1)) ^ η' * Real.exp |α'|) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun γ' : ℝ ↦ γ' / (γ' + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun γ' : ℝ ↦ γ' / (γ' + 1)) 0 :=
        continuousAt_id.div (continuousAt_id.add continuousAt_const) (by norm_num : (0 : ℝ) + 1 ≠ 0)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hr := hdiv.rpow_const (Or.inr hη.le)
    rw [Real.zero_rpow hη.ne'] at hr
    simpa using hr.mul_const (Real.exp |α'|)
  have hrpow_neg :
      Tendsto (fun γ' : ℝ ↦ -((γ' / (γ' + 1)) ^ η' * Real.exp |α'|)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hrpow.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrpow_neg hrpow ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with γ' (hγ : 0 < γ')
    have hnn : 0 ≤ (γ' / (γ' + 1)) ^ η' := by positivity
    have hns := norm_lomaxSeries_succ_le hη.le hγ α'
    rw [Real.norm_eq_abs, abs_le] at hns
    nlinarith [hns.1]
  · filter_upwards [self_mem_nhdsWithin] with γ' (hγ : 0 < γ')
    have hnn : 0 ≤ (γ' / (γ' + 1)) ^ η' := by positivity
    have hns := norm_lomaxSeries_succ_le hη.le hγ α'
    rw [Real.norm_eq_abs, abs_le] at hns
    nlinarith [hns.2]

private lemma expLomaxDen_pos {α' β' δ' : ℝ} (hα : 0 < α') (hβ : β' ≠ 0)
    (hδ : max (-β') 0 ≤ δ') :
    0 < β' ^ 2 * (Real.exp α' - 1) + β' * (Real.exp (2 * α') - Real.exp α') +
      δ' * Real.exp (2 * α') := by
  have he1 : 0 < Real.exp α' - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have h1 : 0 < β' ^ 2 * (Real.exp α' - 1) := mul_pos (sq_pos_of_ne_zero hβ) he1
  have h2 : 0 ≤ β' * (Real.exp (2 * α') - Real.exp α') + δ' * Real.exp (2 * α') := by
    have heq : β' * (Real.exp (2 * α') - Real.exp α') + δ' * Real.exp (2 * α') =
        Real.exp (2 * α') * (β' * (1 - Real.exp (-α')) + δ') := by
      have hexp : Real.exp (2 * α') * Real.exp (-α') = Real.exp α' := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination β' * hexp
    rw [heq]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have h1m : 0 < 1 - Real.exp (-α') :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
    have hδ0 : 0 ≤ δ' := (le_max_right (-β') 0).trans hδ
    have hδβ : -β' ≤ δ' := (le_max_left (-β') 0).trans hδ
    rcases lt_or_gt_of_ne hβ with hβn | hβp
    · nlinarith [Real.exp_pos (-α')]
    · positivity
  linarith

/-- General exponential `γ → ∞` correlation limit (`main.tex:409, 872`) for all admissible
`α > 0, β ≠ 0, max (-β) 0 ≤ δ`. -/
theorem tendsto_expRho_gamma_atTop {α β δ : ℝ} (hα : 0 < α) (hβ : β ≠ 0)
    (hδ : max (-β) 0 ≤ δ) :
    Tendsto (fun γ : ℝ ↦ expRho α β γ δ) atTop
      (𝓝 (Real.sqrt α * β / Real.sqrt (β ^ 2 * (Real.exp α - 1) +
        β * (Real.exp (2 * α) - Real.exp α) + δ * Real.exp (2 * α)))) := by
  have hden := expLomaxDen_pos hα hβ hδ
  have hc : ContinuousAt (fun t : ℝ ↦ Real.sqrt α * β * t /
      Real.sqrt (β ^ 2 * (Real.exp (α * t ^ 2) - 1) +
        β * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t))) 1 :=
    ContinuousAt.div (by fun_prop) (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
      (by simpa using (Real.sqrt_pos.mpr hden).ne')
  have heq : Real.sqrt α * β * 1 / Real.sqrt (β ^ 2 * (Real.exp (α * 1 ^ 2) - 1) +
      β * (Real.exp (2 * α * 1) - Real.exp (α * 1)) + δ * Real.exp (2 * α * 1)) =
      Real.sqrt α * β / Real.sqrt (β ^ 2 * (Real.exp α - 1) +
        β * (Real.exp (2 * α) - Real.exp α) + δ * Real.exp (2 * α)) := by simp
  have ht1 : Tendsto (fun γ : ℝ ↦ 1 - Real.exp (-γ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  rw [← heq]
  refine (hc.tendsto.comp ht1).congr fun γ ↦ ?_
  simp only [Function.comp_apply, expRho_def]
  have hexp_mul (a b : ℝ) : (Real.exp a) ^ b = Real.exp (a * b) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp]
  rw [hexp_mul, hexp_mul, hexp_mul]
  set ν := Real.exp (-γ); set t := 1 - ν; have hexp := Real.exp_pos (α * t)
  have hnum : Real.sqrt α * β * (1 - ν) * Real.exp (α * (ν - 1)) =
      Real.sqrt α * β * t / Real.exp (α * t) := by
    rw [show α * (ν - 1) = -(α * t) by dsimp only [t]; ring, Real.exp_neg]; dsimp only [t]; ring
  have e1 : Real.exp (2 * α * t) * Real.exp (α * (ν ^ 2 - 1)) = Real.exp (α * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  have e2 : Real.exp (2 * α * t) * Real.exp (α * (2 * ν - 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; dsimp only [t]; ring
  have e3 : Real.exp (2 * α * t) * Real.exp (α * (ν - 1)) = Real.exp (α * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
  have hden' : Real.exp (2 * α * t) * (β ^ 2 * (Real.exp (α * (ν ^ 2 - 1)) -
      Real.exp (α * (2 * ν - 2))) + β * (1 - Real.exp (α * (ν - 1))) + δ) =
      β ^ 2 * (Real.exp (α * t ^ 2) - 1) + β * (Real.exp (2 * α * t) - Real.exp (α * t)) +
        δ * Real.exp (2 * α * t) := by linear_combination β ^ 2 * e1 - β ^ 2 * e2 - β * e3
  have hsq : Real.exp (2 * α * t) = Real.exp (α * t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hR : β ^ 2 * (Real.exp (α * (ν ^ 2 - 1)) - Real.exp (α * (2 * ν - 2))) +
      β * (1 - Real.exp (α * (ν - 1))) + δ = (β ^ 2 * (Real.exp (α * t ^ 2) - 1) +
        β * (Real.exp (2 * α * t) - Real.exp (α * t)) + δ * Real.exp (2 * α * t)) /
        Real.exp (α * t) ^ 2 := by
    rw [← hden', ← hsq]; have := Real.exp_ne_zero (2 * α * t); field_simp
  rw [hnum, hR, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hexp.le]
  have := hexp.ne'; field_simp

/-- General Lomax `γ' → 0+` correlation limit (`main.tex:872`): for all admissible
`α' > 0, β' ≠ 0, max (-β') 0 ≤ δ', η' > 0`, `lomaxRho α' β' γ' δ' η'` converges to the exact
same limit as `expRho α' β' γ δ'` under `γ → ∞`. -/
theorem tendsto_lomaxRho_nhdsGT_zero {α' β' δ' η' : ℝ}
    (hα : 0 < α') (hβ : β' ≠ 0) (hδ : max (-β') 0 ≤ δ') (hη : 0 < η') :
    Tendsto (fun γ' : ℝ ↦ lomaxRho α' β' γ' δ' η') (𝓝[>] 0)
      (𝓝 (Real.sqrt α' * β' / Real.sqrt (β' ^ 2 * (Real.exp α' - 1) +
        β' * (Real.exp (2 * α') - Real.exp α') + δ' * Real.exp (2 * α')))) := by
  have hden := expLomaxDen_pos hα hβ hδ
  have hlim_num : Tendsto (fun γ' : ℝ ↦ (Real.sqrt α' * β' / Real.exp α') *
      (lomaxSeries η' γ' α' - (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α'))
      (𝓝[>] 0) (𝓝 ((Real.sqrt α' * β' / Real.exp α') * (1 - 0))) :=
    tendsto_const_nhds.mul
      ((tendsto_lomaxSeries_nhdsGT_zero hη α').sub (tendsto_shift_lomaxSeries_zero hη α'))
  have hlim_den0 : Tendsto (fun γ' : ℝ ↦
      β' ^ 2 * (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
          (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
        β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α') + δ')
      (𝓝[>] 0)
      (𝓝 (β' ^ 2 * (Real.exp (-α') * 1 - (Real.exp (-α') * 1) ^ 2) +
        β' * (1 - Real.exp (-α') * 1) + δ')) := by
    have h1 := tendsto_lomaxSeries_nhdsGT_zero hη α'
    have h2 := tendsto_lomaxSeries_nhdsGT_zero (by positivity : 0 < 2 * η') α'
    have hs1 := (tendsto_const_nhds (x := Real.exp (-α'))).mul h1
    have hs2 := (tendsto_const_nhds (x := Real.exp (-α'))).mul h2
    exact ((tendsto_const_nhds.mul (hs2.sub (hs1.pow 2))).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hs1))).add tendsto_const_nhds
  have hden_eq : β' ^ 2 * (Real.exp (-α') * 1 - (Real.exp (-α') * 1) ^ 2) +
      β' * (1 - Real.exp (-α') * 1) + δ' =
      (β' ^ 2 * (Real.exp α' - 1) + β' * (Real.exp (2 * α') - Real.exp α') +
        δ' * Real.exp (2 * α')) / Real.exp α' ^ 2 := by
    have he2 : Real.exp (2 * α') = Real.exp α' ^ 2 := by rw [← Real.exp_nat_mul]; simp
    have hne := Real.exp_ne_zero α'
    rw [he2, Real.exp_neg]; field_simp [hne]
  have hden0_pos : 0 < (β' ^ 2 * (Real.exp α' - 1) + β' * (Real.exp (2 * α') - Real.exp α') +
      δ' * Real.exp (2 * α')) / Real.exp α' ^ 2 := div_pos hden (sq_pos_of_pos (Real.exp_pos _))
  rw [hden_eq] at hlim_den0
  have hq := hlim_num.div (Real.continuous_sqrt.continuousAt.tendsto.comp hlim_den0)
    (Real.sqrt_pos.mpr hden0_pos).ne'
  have hlim_eq : ((Real.sqrt α' * β' / Real.exp α') * (1 - 0)) /
      Real.sqrt ((β' ^ 2 * (Real.exp α' - 1) + β' * (Real.exp (2 * α') - Real.exp α') +
        δ' * Real.exp (2 * α')) / Real.exp α' ^ 2) =
      Real.sqrt α' * β' / Real.sqrt (β' ^ 2 * (Real.exp α' - 1) +
        β' * (Real.exp (2 * α') - Real.exp α') + δ' * Real.exp (2 * α')) := by
    rw [Real.sqrt_div hden.le, Real.sqrt_sq (Real.exp_pos _).le]
    have hne := Real.exp_ne_zero α'
    field_simp [hne]; ring
  rw [hlim_eq] at hq
  exact hq.congr fun γ' ↦ (lomaxRho_def α' β' γ' δ' η').symm

/-- Equivalence of the `β' → ±∞` limit after `γ' → 0+` with the exponential model's full-model
correlation limits (`main.tex:872`): as `β' → ∞`,
`lim_{γ' → 0+} lomaxRho → √(α' / (exp α' - 1))`. -/
theorem tendsto_lomaxRho_gamma_zero_beta_atTop {α' δ' : ℝ} (hα : 0 < α') :
    Tendsto (fun β' : ℝ ↦ Real.sqrt α' * β' / Real.sqrt (β' ^ 2 * (Real.exp α' - 1) +
        β' * (Real.exp (2 * α') - Real.exp α') + δ' * Real.exp (2 * α')))
      atTop (𝓝 (Real.sqrt (α' / (Real.exp α' - 1)))) :=
  tendsto_expRho_full_pos_lim_comm hα

/-- Negative `β' → -∞` limit of the `γ' → 0+` Lomax correlation limit along the boundary
`δ' = -β'` (`main.tex:872`): converges to `-√(α' / (exp α' - 1))`. -/
theorem tendsto_lomaxRho_gamma_zero_beta_atBot_neg_self {α' : ℝ} (hα : 0 < α') :
    Tendsto (fun β' : ℝ ↦ Real.sqrt α' * β' / Real.sqrt (β' ^ 2 * (Real.exp α' - 1) +
        β' * (Real.exp (2 * α') - Real.exp α') + (-β') * Real.exp (2 * α')))
      atBot (𝓝 (-Real.sqrt (α' / (Real.exp α' - 1)))) := by
  have he1 : 0 < Real.exp α' - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have h1 : Tendsto (fun β' : ℝ ↦ Real.exp α' / β') atBot (𝓝 0) :=
    tendsto_const_nhds.div_atBot tendsto_id
  have hden : Tendsto (fun β' : ℝ ↦ (Real.exp α' - 1) - Real.exp α' / β')
      atBot (𝓝 (Real.exp α' - 1)) := by simpa using tendsto_const_nhds.sub h1
  rw [Real.sqrt_div hα.le]
  refine (tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hden)
    (Real.sqrt_pos.mpr he1).ne').neg.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with β' hβ'
  have hβ0 := hβ'.ne; simp only [Pi.div_apply, Function.comp_apply]
  have hid : β' ^ 2 * (Real.exp α' - 1) + β' * (Real.exp (2 * α') - Real.exp α') +
      (-β') * Real.exp (2 * α') = β' ^ 2 * ((Real.exp α' - 1) - Real.exp α' / β') := by
    field_simp [hβ0]; ring
  rw [hid, Real.sqrt_mul (sq_nonneg β'), Real.sqrt_sq_eq_abs, abs_of_neg hβ']
  field_simp [hβ0]

/-- Direct `β' → ∞` correlation limit for fixed `α' > 0, γ' > 0, η' > 0` (`main.tex:872`). -/
theorem tendsto_lomaxRho_beta_atTop {α' γ' δ' η' : ℝ}
    (hα : 0 < α') (hγ : 0 < γ') (hη : 0 < η') :
    Tendsto (fun β' : ℝ ↦ lomaxRho α' β' γ' δ' η') atTop
      (𝓝 ((Real.sqrt α' / Real.exp α') *
          (lomaxSeries η' γ' α' - (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α') /
        Real.sqrt (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
          (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2))) := by
  have hvr_pos := variance_lomaxRate_pos hα hγ hη
  have h1 : Tendsto (fun β' : ℝ ↦ (1 - Real.exp (-α') * lomaxSeries η' γ' α') / β')
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun β' : ℝ ↦ δ' / β' ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have hden : Tendsto (fun β' : ℝ ↦ (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
      (1 - Real.exp (-α') * lomaxSeries η' γ' α') / β' + δ' / β' ^ 2)
      atTop (𝓝 (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2)) := by
    simpa using (tendsto_const_nhds.add h1).add h2
  refine (tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hden)
    (Real.sqrt_pos.mpr hvr_pos).ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β' hβ'
  simp only [Pi.div_apply, Function.comp_apply, lomaxRho_def]
  have hβ0 := hβ'.ne'
  rw [show β' ^ 2 * (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
      β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α') + δ' =
      β' ^ 2 * ((Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
        (1 - Real.exp (-α') * lomaxSeries η' γ' α') / β' + δ' / β' ^ 2) by
      field_simp [hβ0],
    Real.sqrt_mul (sq_nonneg β'), Real.sqrt_sq hβ'.le]
  field_simp [hβ0]

/-- Direct `β' → -∞` correlation limit along `δ' = -β'` for fixed `α' > 0, γ' > 0, η' > 0`
(`main.tex:872`). -/
theorem tendsto_lomaxRho_beta_atBot_neg_self {α' γ' η' : ℝ}
    (hα : 0 < α') (hγ : 0 < γ') (hη : 0 < η') :
    Tendsto (fun β' : ℝ ↦ lomaxRho α' β' γ' (-β') η') atBot
      (𝓝 (-((Real.sqrt α' / Real.exp α') *
          (lomaxSeries η' γ' α' - (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α') /
        Real.sqrt (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
          (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2)))) := by
  have hvr_pos := variance_lomaxRate_pos hα hγ hη
  have h1 : Tendsto (fun β' : ℝ ↦ (-Real.exp (-α') * lomaxSeries η' γ' α') / β')
      atBot (𝓝 0) := tendsto_const_nhds.div_atBot tendsto_id
  have hden : Tendsto (fun β' : ℝ ↦ (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
      (-Real.exp (-α') * lomaxSeries η' γ' α') / β')
      atBot (𝓝 (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2)) := by
    simpa using tendsto_const_nhds.add h1
  refine (tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hden)
    (Real.sqrt_pos.mpr hvr_pos).ne').neg.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with β' hβ'
  simp only [Pi.div_apply, Function.comp_apply, lomaxRho_def]
  have hβ0 := hβ'.ne
  rw [show β' ^ 2 * (Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
      β' * (1 - Real.exp (-α') * lomaxSeries η' γ' α') + (-β') =
      β' ^ 2 * ((Real.exp (-α') * lomaxSeries (2 * η') γ' α' -
        (Real.exp (-α') * lomaxSeries η' γ' α') ^ 2) +
        (-Real.exp (-α') * lomaxSeries η' γ' α') / β') by
      field_simp [hβ0]; ring,
    Real.sqrt_mul (sq_nonneg β'), Real.sqrt_sq_eq_abs, abs_of_neg hβ']
  field_simp [hβ0]

/-- Case I (`β' = 1, δ' = 0`) `γ' → 0+` limit equals the exponential Case I limit
`√(α' / (exp (2 * α') - 1))` (`main.tex:872, 420`). -/
theorem tendsto_lomaxRho_caseI_pos_nhdsGT_zero {α' : ℝ} (hα : 0 < α') :
    Tendsto (fun γ' : ℝ ↦ lomaxRho α' 1 γ' 0 1) (𝓝[>] 0)
      (𝓝 (Real.sqrt (α' / (Real.exp (2 * α') - 1)))) := by
  have h := tendsto_lomaxRho_nhdsGT_zero hα one_ne_zero
    (by norm_num : max (-(1 : ℝ)) 0 ≤ 0) one_pos
  rwa [show Real.sqrt α' * 1 / Real.sqrt (1 ^ 2 * (Real.exp α' - 1) +
      1 * (Real.exp (2 * α') - Real.exp α') + 0 * Real.exp (2 * α')) =
      Real.sqrt (α' / (Real.exp (2 * α') - 1)) by
    rw [show (1 : ℝ) ^ 2 * (Real.exp α' - 1) + 1 * (Real.exp (2 * α') - Real.exp α') +
        0 * Real.exp (2 * α') = Real.exp (2 * α') - 1 by ring, mul_one, Real.sqrt_div hα.le]] at h

/-- Case I (`β' = -1, δ' = 1`) `γ' → 0+` limit equals the exponential Case I limit
`-√(α' / (2 * exp α' - 1))` (`main.tex:872, 427`). -/
theorem tendsto_lomaxRho_caseI_neg_nhdsGT_zero {α' : ℝ} (hα : 0 < α') :
    Tendsto (fun γ' : ℝ ↦ lomaxRho α' (-1) γ' 1 1) (𝓝[>] 0)
      (𝓝 (-Real.sqrt (α' / (2 * Real.exp α' - 1)))) := by
  have h := tendsto_lomaxRho_nhdsGT_zero hα (by norm_num : (-1 : ℝ) ≠ 0)
    (by norm_num : max (-(-1 : ℝ)) 0 ≤ 1) one_pos
  rwa [show Real.sqrt α' * (-1) / Real.sqrt ((-1 : ℝ) ^ 2 * (Real.exp α' - 1) +
      (-1) * (Real.exp (2 * α') - Real.exp α') + 1 * Real.exp (2 * α')) =
      -Real.sqrt (α' / (2 * Real.exp α' - 1)) by
    rw [show (-1 : ℝ) ^ 2 * (Real.exp α' - 1) + (-1) * (Real.exp (2 * α') - Real.exp α') +
        1 * Real.exp (2 * α') = 2 * Real.exp α' - 1 by ring, Real.sqrt_div hα.le]; ring] at h

/-! ### 2. Case II (`γ' = 1`): `{}_{2}F_{2}(1; 2; α')`, erratum, and asymptotic limits -/

/-- Closed form `{}_{2}F_{2}(1, 1; 2, 2; α') = Real.expIntegralSeries α' / α'` for `α' ≠ 0`
(`main.tex:877-879`). -/
theorem lomaxHypergeom_two_one_eq_div {α' : ℝ} (hα : α' ≠ 0) :
    lomaxHypergeom 2 1 α' = Real.expIntegralSeries α' / α' := by
  rw [lomaxHypergeom_eq_lomaxSeries 2 one_pos α', lomaxSeries_def, Real.expIntegralSeries_apply,
    ← tsum_div_const]
  refine tsum_congr fun i ↦ ?_
  rw [Nat.cast_ofNat, show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast,
    Nat.factorial_succ, pow_succ]
  push_cast
  have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  field_simp [hα, hi1, hif]; ring

/-- Exact `Real.cauchyExpIntegral` formula (`main.tex:879`):
`lomaxHypergeom 2 1 α' = (cauchyExpIntegral α' - eulerMascheroniConstant - log |α'|) / α'`. -/
theorem lomaxHypergeom_two_one_eq_cauchyExpIntegral {α' : ℝ} (hα : α' ≠ 0) :
    lomaxHypergeom 2 1 α' =
      (Real.cauchyExpIntegral α' - Real.eulerMascheroniConstant - Real.log |α'|) / α' := by
  rw [lomaxHypergeom_two_one_eq_div hα, Real.cauchyExpIntegral_of_ne_zero hα]; ring

/-- Reindexed series identity (repaired `main.tex:878`):
`lomaxHypergeom 2 1 α' = (1 / α') * ∑' j, (1 / (j + 1)) * (α' ^ (j + 1) / (j + 1)!)`. -/
theorem lomaxHypergeom_two_one_eq_tsum {α' : ℝ} (hα : α' ≠ 0) :
    lomaxHypergeom 2 1 α' =
      (1 / α') * ∑' j : ℕ, (1 / ((j : ℝ) + 1)) * (α' ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
  rw [lomaxHypergeom_two_one_eq_div hα, Real.expIntegralSeries_apply, one_div_mul_eq_div]
  congr 1; refine tsum_congr fun j ↦ ?_
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hf : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast; field_simp [hj, hf]

/-- Erratum (`main.tex:877`): the printed formula omits the exponent `i` on `α'`, which disagrees
with `lomaxHypergeom 2 1 2` at `α' = 2`. -/
theorem main_tex_877_disproof :
    (∑' i : ℕ, (1 / ((1 : ℝ) + (i : ℝ))) ^ 2 * (2 / (i ! : ℝ))) ≠ lomaxHypergeom 2 1 2 := by
  have hlhs : (∑' i : ℕ, (1 / ((1 : ℝ) + (i : ℝ))) ^ 2 * (2 / (i ! : ℝ))) =
      2 * Real.expIntegralSeries 1 := by
    rw [Real.expIntegralSeries_apply, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [one_pow, Nat.factorial_succ]; push_cast
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp [hi1, hif]; ring
  have h1_gt : (13179 / 10000 : ℝ) < Real.expIntegralSeries 1 := Real.expIntegralSeries_one_gt
  have h2_le : Real.expIntegralSeries 2 ≤ (34 / 9 : ℝ) := by
    have hrem := Real.expIntegralSeries_sub_sum_le (x := 2) zero_le_two 3 (by norm_num)
    have hsum : (∑ n ∈ Finset.range 3, (2 : ℝ) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) = 31 / 9 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    have htail : (2 : ℝ) ^ (3 + 1) / (((3 + 1 : ℕ) : ℝ) * ((3 + 1).factorial : ℝ)) *
        (1 - 2 / (((3 : ℕ) : ℝ) + 1))⁻¹ = 1 / 3 := by
      norm_num [Nat.factorial]
    rw [hsum, htail] at hrem; linarith
  rw [hlhs, lomaxHypergeom_two_one_eq_div two_ne_zero]
  linarith

/-- Denominator quantity `A` from `main.tex:900` (with `log |α'|` for `α' > 0`):
`-α' * exp α' * log |α'| + α' * exp α' * Ei(α') - γ* * α' * exp α' - exp α' ^ 2 + 2 * exp α' - 1`.
-/
noncomputable def lomaxCaseIIDen (α' : ℝ) : ℝ :=
  -α' * Real.exp α' * Real.log |α'| + α' * Real.exp α' * Real.cauchyExpIntegral α' -
    Real.eulerMascheroniConstant * α' * Real.exp α' - Real.exp α' ^ 2 + 2 * Real.exp α' - 1

/-- Definitional unfolding of `lomaxCaseIIDen`. -/
theorem lomaxCaseIIDen_def : lomaxCaseIIDen = fun α' : ℝ ↦
    -α' * Real.exp α' * Real.log |α'| + α' * Real.exp α' * Real.cauchyExpIntegral α' -
      Real.eulerMascheroniConstant * α' * Real.exp α' - Real.exp α' ^ 2 + 2 * Real.exp α' - 1 := by
  rfl

/-- Applied unfolding of `lomaxCaseIIDen`. -/
@[simp]
theorem lomaxCaseIIDen_apply (α' : ℝ) : lomaxCaseIIDen α' =
    -α' * Real.exp α' * Real.log |α'| + α' * Real.exp α' * Real.cauchyExpIntegral α' -
      Real.eulerMascheroniConstant * α' * Real.exp α' - Real.exp α' ^ 2 + 2 * Real.exp α' - 1 := by
  rfl

private lemma lomaxCaseIIDen_eq_series {α' : ℝ} (hα : α' ≠ 0) :
    lomaxCaseIIDen α' = α' * Real.exp α' * Real.expIntegralSeries α' - (Real.exp α' - 1) ^ 2 := by
  rw [lomaxCaseIIDen_apply, Real.cauchyExpIntegral_of_ne_zero hα]; ring

private lemma lomaxCaseIIDen_eq_var {α' : ℝ} (hα : α' ≠ 0) :
    lomaxCaseIIDen α' = α' ^ 2 * Real.exp (2 * α') *
      (Real.exp (-α') * lomaxSeries 2 1 α' - (Real.exp (-α') * lomaxSeries 1 1 α') ^ 2) := by
  have he2 : Real.exp (2 * α') = Real.exp α' ^ 2 := by rw [← Real.exp_nat_mul]; simp
  have h1 : lomaxSeries 1 1 α' = (Real.exp α' - 1) / α' := by
    rw [← show lomaxHypergeom 1 1 α' = lomaxSeries 1 1 α' by
      simpa using lomaxHypergeom_eq_lomaxSeries 1 one_pos α', lomaxHypergeom_one_one hα]
  have h2 : lomaxSeries 2 1 α' = Real.expIntegralSeries α' / α' := by
    rw [← show lomaxHypergeom 2 1 α' = lomaxSeries 2 1 α' by
      simpa using lomaxHypergeom_eq_lomaxSeries 2 one_pos α', lomaxHypergeom_two_one_eq_div hα]
  rw [lomaxCaseIIDen_eq_series hα, h1, h2, he2, Real.exp_neg]
  have hne := Real.exp_ne_zero α'
  field_simp [hα, hne]

private lemma lomaxCaseIIDen_pos {α' : ℝ} (hα : 0 < α') : 0 < lomaxCaseIIDen α' := by
  rw [lomaxCaseIIDen_eq_var hα.ne']
  have hv := variance_lomaxRate_pos hα one_pos one_pos
  rw [show (2 : ℝ) * 1 = 2 by norm_num] at hv
  exact mul_pos (mul_pos (sq_pos_of_pos hα) (Real.exp_pos _)) hv

/-- Exact Case II (`γ' = 1`) correlation formula (`main.tex:883-886`, using `lomaxCaseIIDen`). -/
theorem lomaxRho_caseII_eq {α' β' δ' : ℝ} (hα : 0 < α') :
    lomaxRho α' β' 1 δ' 1 =
      (Real.sqrt α' * β' * ((Real.exp α' - 1 - α') / α')) /
        Real.sqrt (β' ^ 2 * lomaxCaseIIDen α' +
          β' * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') +
          δ' * (α' * Real.exp α') ^ 2) := by
  have h1 : lomaxSeries 1 1 α' = (Real.exp α' - 1) / α' := by
    rw [← show lomaxHypergeom 1 1 α' = lomaxSeries 1 1 α' by
      simpa using lomaxHypergeom_eq_lomaxSeries 1 one_pos α', lomaxHypergeom_one_one hα.ne']
  have h2 : lomaxSeries 1 2 α' = 2 * (Real.exp α' * (α' - 1) + 1) / α' ^ 2 := by
    rw [← show lomaxHypergeom 1 2 α' = lomaxSeries 1 2 α' by
      simpa using lomaxHypergeom_eq_lomaxSeries 1 two_pos α', lomaxHypergeom_one_two hα.ne']
  have h3 : lomaxSeries 2 1 α' = Real.expIntegralSeries α' / α' := by
    rw [← show lomaxHypergeom 2 1 α' = lomaxSeries 2 1 α' by
      simpa using lomaxHypergeom_eq_lomaxSeries 2 one_pos α', lomaxHypergeom_two_one_eq_div hα.ne']
  have he2 : Real.exp (2 * α') = Real.exp α' ^ 2 := by rw [← Real.exp_nat_mul]; simp
  have hexp := Real.exp_ne_zero α'
  rw [lomaxRho_def, Real.rpow_one, mul_one,
    show (1 : ℝ) + 1 = 2 by norm_num, h1, h2, lomaxCaseIIDen_eq_series hα.ne']
  have h3' : Real.exp (-α') * lomaxSeries 2 1 α' - (Real.exp (-α') * ((Real.exp α' - 1) / α')) ^ 2 =
      (α' * Real.exp α' * Real.expIntegralSeries α' - (Real.exp α' - 1) ^ 2) /
        (α' * Real.exp α') ^ 2 := by
    rw [h3, Real.exp_neg]; field_simp [hα.ne', hexp]
  have hnum_eq : Real.sqrt α' * β' / Real.exp α' *
      ((Real.exp α' - 1) / α' - 1 / 2 * (2 * (Real.exp α' * (α' - 1) + 1) / α' ^ 2)) =
      Real.sqrt α' * β' * ((Real.exp α' - 1 - α') / α') / (α' * Real.exp α') := by
    field_simp [hα.ne', hexp]; ring
  have hden_eq : β' ^ 2 * (Real.exp (-α') * lomaxSeries 2 1 α' -
        (Real.exp (-α') * ((Real.exp α' - 1) / α')) ^ 2) +
      β' * (1 - Real.exp (-α') * ((Real.exp α' - 1) / α')) + δ' =
      (β' ^ 2 * (α' * Real.exp α' * Real.expIntegralSeries α' - (Real.exp α' - 1) ^ 2) +
        β' * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') +
        δ' * (α' * Real.exp α') ^ 2) / (α' * Real.exp α') ^ 2 := by
    rw [h3', he2, Real.exp_neg]; field_simp [hα.ne', hexp]; ring
  rw [hnum_eq, hden_eq, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (mul_pos hα (Real.exp_pos α')).le]
  field_simp [hα.ne', hexp]

/-- Case II (`γ' = 1`) `β' → ∞` correlation limit (`eq: case2 rho bounds 1 lomax`,
`main.tex:890-892`). -/
theorem tendsto_lomaxRho_caseII_pos {α' δ' : ℝ} (hα : 0 < α') :
    Tendsto (fun β' : ℝ ↦ lomaxRho α' β' 1 δ' 1) atTop
      (𝓝 (Real.sqrt α' * ((Real.exp α' - 1 - α') / α') / Real.sqrt (lomaxCaseIIDen α'))) := by
  have hA := lomaxCaseIIDen_pos hα
  have h1 : Tendsto (fun β' : ℝ ↦
      (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') / β')
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun β' : ℝ ↦ δ' * (α' * Real.exp α') ^ 2 / β' ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have hden : Tendsto (fun β' : ℝ ↦ lomaxCaseIIDen α' +
      (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') / β' +
      δ' * (α' * Real.exp α') ^ 2 / β' ^ 2) atTop (𝓝 (lomaxCaseIIDen α')) := by
    simpa using (tendsto_const_nhds.add h1).add h2
  refine (tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hden)
    (Real.sqrt_pos.mpr hA).ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β' hβ'
  simp only [Pi.div_apply, Function.comp_apply, lomaxRho_caseII_eq hα]
  have hβ0 := hβ'.ne'
  rw [show β' ^ 2 * lomaxCaseIIDen α' +
      β' * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') +
      δ' * (α' * Real.exp α') ^ 2 =
      β' ^ 2 * (lomaxCaseIIDen α' +
        (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') / β' +
        δ' * (α' * Real.exp α') ^ 2 / β' ^ 2) by field_simp [hβ0],
    Real.sqrt_mul (sq_nonneg β'), Real.sqrt_sq hβ'.le]
  field_simp [hβ0]

/-- Case II (`γ' = 1`) `β' → -∞` correlation limit for fixed `δ'` (`eq: case2 rho bounds 2 lomax`,
`main.tex:896-898`). -/
theorem tendsto_lomaxRho_caseII_neg {α' δ' : ℝ} (hα : 0 < α') :
    Tendsto (fun β' : ℝ ↦ lomaxRho α' β' 1 δ' 1) atBot
      (𝓝 (-(Real.sqrt α' * ((Real.exp α' - 1 - α') / α') /
        Real.sqrt (lomaxCaseIIDen α')))) := by
  have hA := lomaxCaseIIDen_pos hα
  have h1 : Tendsto (fun β' : ℝ ↦
      (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') / β')
      atBot (𝓝 0) := tendsto_const_nhds.div_atBot tendsto_id
  have hsq : Tendsto (fun β' : ℝ ↦ β' ^ 2) atBot atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0) :
      Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop).comp tendsto_neg_atBot_atTop).congr
      fun _ ↦ by simp
  have h2 : Tendsto (fun β' : ℝ ↦ δ' * (α' * Real.exp α') ^ 2 / β' ^ 2) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hden : Tendsto (fun β' : ℝ ↦ lomaxCaseIIDen α' +
      (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') / β' +
      δ' * (α' * Real.exp α') ^ 2 / β' ^ 2) atBot (𝓝 (lomaxCaseIIDen α')) := by
    simpa using (tendsto_const_nhds.add h1).add h2
  refine (tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hden)
    (Real.sqrt_pos.mpr hA).ne').neg.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with β' hβ'
  simp only [Pi.div_apply, Function.comp_apply, lomaxRho_caseII_eq hα]
  have hβ0 := hβ'.ne
  rw [show β' ^ 2 * lomaxCaseIIDen α' +
      β' * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') +
      δ' * (α' * Real.exp α') ^ 2 =
      β' ^ 2 * (lomaxCaseIIDen α' +
        (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') / β' +
        δ' * (α' * Real.exp α') ^ 2 / β' ^ 2) by field_simp [hβ0],
    Real.sqrt_mul (sq_nonneg β'), Real.sqrt_sq_eq_abs, abs_of_neg hβ']
  field_simp [hβ0]

/-- Case II (`γ' = 1`) `β' → -∞` correlation limit along the parameter-space boundary `δ' = -β'`
(`main.tex:896-898`). -/
theorem tendsto_lomaxRho_caseII_neg_self {α' : ℝ} (hα : 0 < α') :
    Tendsto (fun β' : ℝ ↦ lomaxRho α' β' 1 (-β') 1) atBot
      (𝓝 (-(Real.sqrt α' * ((Real.exp α' - 1 - α') / α') /
        Real.sqrt (lomaxCaseIIDen α')))) := by
  have hA := lomaxCaseIIDen_pos hα
  have h1 : Tendsto (fun β' : ℝ ↦ (α' * Real.exp α' - α' * Real.exp (2 * α')) / β')
      atBot (𝓝 0) := tendsto_const_nhds.div_atBot tendsto_id
  have hden : Tendsto (fun β' : ℝ ↦ lomaxCaseIIDen α' +
      (α' * Real.exp α' - α' * Real.exp (2 * α')) / β') atBot (𝓝 (lomaxCaseIIDen α')) := by
    simpa using tendsto_const_nhds.add h1
  refine (tendsto_const_nhds.div (Real.continuous_sqrt.continuousAt.tendsto.comp hden)
    (Real.sqrt_pos.mpr hA).ne').neg.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with β' hβ'
  simp only [Pi.div_apply, Function.comp_apply, lomaxRho_caseII_eq hα]
  have hβ0 := hβ'.ne
  have he2 : Real.exp (2 * α') = Real.exp α' ^ 2 := by rw [← Real.exp_nat_mul]; simp
  rw [show β' ^ 2 * lomaxCaseIIDen α' +
      β' * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') +
      (-β') * (α' * Real.exp α') ^ 2 =
      β' ^ 2 * (lomaxCaseIIDen α' + (α' * Real.exp α' - α' * Real.exp (2 * α')) / β') by
      rw [he2]; field_simp [hβ0]; ring,
    Real.sqrt_mul (sq_nonneg β'), Real.sqrt_sq_eq_abs, abs_of_neg hβ']
  field_simp [hβ0]

private lemma expIntegralSeries_ge_quad {x : ℝ} (hx : 0 ≤ x) :
    x + x ^ 2 / 4 ≤ Real.expIntegralSeries x := by
  have h := Real.sum_le_expIntegralSeries hx 2
  have hs : (∑ n ∈ Finset.range 2, x ^ (n + 1) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) = x + x ^ 2 / 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  linarith

private lemma expIntegralSeries_le_quad {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1) :
    Real.expIntegralSeries x ≤ x + x ^ 2 / 4 + x ^ 3 / 12 := by
  have h := Real.expIntegralSeries_sub_sum_le h0 2 (by push_cast; linarith)
  have hs : (∑ n ∈ Finset.range 2, x ^ (n + 1) /
      (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) = x + x ^ 2 / 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Nat.factorial]
  have hcoeff : x ^ ((2 : ℕ) + 1) /
      ((((2 : ℕ) + 1 : ℕ) : ℝ) * (((2 : ℕ) + 1).factorial : ℝ)) = x ^ 3 / 18 := by
    norm_num [Nat.factorial]
  have hinv : (1 - x / ((2 : ℝ) + 1))⁻¹ ≤ (3 / 2 : ℝ) := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hrem : x ^ 3 / 18 * (1 - x / ((2 : ℝ) + 1))⁻¹ ≤ x ^ 3 / 12 := by
    have := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ x ^ 3 / 18)
    linarith
  rw [hs, hcoeff] at h; linarith

private lemma exp_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; linarith

private lemma exp_le_cubic_err {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12 := by
  have h := Real.exp_bound' h0 hx (by norm_num : 0 < 4)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  have hx4 : 0 ≤ x ^ 4 := pow_nonneg h0 4
  linarith

private lemma tendsto_exp_sub_one_sub_div_sq :
    Tendsto (fun α' : ℝ ↦ (Real.exp α' - 1 - α') / α' ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hev : ∀ᶠ α' in 𝓝[>] (0 : ℝ),
      ‖(Real.exp α' - 1 - α') / α' ^ 2 - 1 / 2‖ ≤ α' / 3 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α' ⟨h0, h1⟩
    rw [Real.norm_eq_abs]
    have hexp_ge := exp_ge_cubic h0.le
    have hexp_le := exp_le_cubic_err h0.le h1.le
    have hlow : (Real.exp α' - 1 - α') / α' ^ 2 - 1 / 2 ≥ 0 := by
      have ha3 : 0 ≤ α' ^ 3 / 6 := by positivity
      have ha2 : 0 < α' ^ 2 := sq_pos_of_pos h0
      rw [ge_iff_le, sub_nonneg, le_div_iff₀ ha2]
      linarith
    have hhi : (Real.exp α' - 1 - α') / α' ^ 2 - 1 / 2 ≤ α' / 3 := by
      have ha2 : 0 < α' ^ 2 := sq_pos_of_pos h0
      rw [sub_le_iff_le_add, div_le_iff₀ ha2]
      have ha4 : α' ^ 4 ≤ α' ^ 3 := by nlinarith
      linarith
    rw [abs_of_nonneg hlow]; exact hhi
  have hzero : Tendsto (fun α' : ℝ ↦ α' / 3) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0 : ℝ))).div_const 3).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hzero)

private lemma tendsto_lomaxCaseIIDen_div_cube :
    Tendsto (fun α' : ℝ ↦ lomaxCaseIIDen α' / α' ^ 3) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have hev : ∀ᶠ α' in 𝓝[>] (0 : ℝ), ‖lomaxCaseIIDen α' / α' ^ 3 - 1 / 4‖ ≤ 4 * α' := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α' ⟨h0, h12⟩
    rw [Real.norm_eq_abs]
    have h1 : α' ≤ 1 := by linarith
    have hei_ge := expIntegralSeries_ge_quad h0.le
    have hei_le := expIntegralSeries_le_quad h0.le h1
    have hexp_ge := exp_ge_cubic h0.le
    have hexp_le := exp_le_cubic_err h0.le h1
    have hp1 : 0 ≤ α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6) := by positivity
    have hp2 : 0 ≤ α' + α' ^ 2 / 4 := by positivity
    have hp3 : 0 ≤ α' + α' ^ 2 / 4 + α' ^ 3 / 12 := by positivity
    have hp4 : 0 ≤ 1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6 + α' ^ 4 / 12 := by positivity
    have hprod_ge : α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6) * (α' + α' ^ 2 / 4) ≤
        α' * Real.exp α' * Real.expIntegralSeries α' := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hexp_ge hei_ge hp2 (Real.exp_pos _).le) h0.le
    have hprod_le : α' * Real.exp α' * Real.expIntegralSeries α' ≤
        α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6 + α' ^ 4 / 12) *
          (α' + α' ^ 2 / 4 + α' ^ 3 / 12) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hexp_le hei_le (h0.le.trans (Real.le_expIntegralSeries h0.le)) hp4) h0.le
    have hsq_ge : (α' + α' ^ 2 / 2 + α' ^ 3 / 6) ^ 2 ≤ (Real.exp α' - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsq_le : (Real.exp α' - 1) ^ 2 ≤
        (α' + α' ^ 2 / 2 + α' ^ 3 / 6 + α' ^ 4 / 12) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp h0.le)) (by linarith) 2
    have ha2 : α' ^ 2 ≤ 1 / 4 := by nlinarith
    have ha3 : α' ^ 3 ≤ 1 / 8 := by nlinarith
    have ha4 : α' ^ 4 ≤ 1 / 16 := by nlinarith
    have ha5 : α' ^ 5 ≤ 1 / 32 := by nlinarith
    have hpoly_lb : (1 / 4 : ℝ) * α' ^ 3 - 4 * α' ^ 4 ≤
        α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6) * (α' + α' ^ 2 / 4) -
          (α' + α' ^ 2 / 2 + α' ^ 3 / 6 + α' ^ 4 / 12) ^ 2 := by
      have hid : α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6) * (α' + α' ^ 2 / 4) -
          (α' + α' ^ 2 / 2 + α' ^ 3 / 6 + α' ^ 4 / 12) ^ 2 - (1 / 4 * α' ^ 3 - 4 * α' ^ 4) =
          α' ^ 4 * (25 / 6 - 1 / 24 * α' - 5 / 72 * α' ^ 2 - 1 / 36 * α' ^ 3 -
            1 / 144 * α' ^ 4) := by
        ring
      have hfac : 0 ≤ 25 / 6 - 1 / 24 * α' - 5 / 72 * α' ^ 2 - 1 / 36 * α' ^ 3 -
          1 / 144 * α' ^ 4 := by nlinarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ α' ^ 4) hfac]
    have hpoly_ub : α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6 + α' ^ 4 / 12) *
          (α' + α' ^ 2 / 4 + α' ^ 3 / 12) - (α' + α' ^ 2 / 2 + α' ^ 3 / 6) ^ 2 ≤
        (1 / 4 : ℝ) * α' ^ 3 + 4 * α' ^ 4 := by
      have hid : (1 / 4 * α' ^ 3 + 4 * α' ^ 4) -
          (α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6 + α' ^ 4 / 12) *
            (α' + α' ^ 2 / 4 + α' ^ 3 / 12) - (α' + α' ^ 2 / 2 + α' ^ 3 / 6) ^ 2) =
          α' ^ 4 * (15 / 4 - 5 / 24 * α' - 5 / 36 * α' ^ 2 - 5 / 144 * α' ^ 3 -
            1 / 144 * α' ^ 4) := by
        ring
      have hfac : 0 ≤ 15 / 4 - 5 / 24 * α' - 5 / 36 * α' ^ 2 - 5 / 144 * α' ^ 3 -
          1 / 144 * α' ^ 4 := by nlinarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ α' ^ 4) hfac]
    have hseries_lb : (1 / 4 - 4 * α') * α' ^ 3 ≤ lomaxCaseIIDen α' := by
      rw [lomaxCaseIIDen_eq_series h0.ne']; linarith
    have hseries_ub : lomaxCaseIIDen α' ≤ (1 / 4 + 4 * α') * α' ^ 3 := by
      rw [lomaxCaseIIDen_eq_series h0.ne']; linarith
    have ha3p : 0 < α' ^ 3 := pow_pos h0 3
    have hden_lb : 1 / 4 - 4 * α' ≤ lomaxCaseIIDen α' / α' ^ 3 := (le_div_iff₀ ha3p).mpr hseries_lb
    have hden_ub : lomaxCaseIIDen α' / α' ^ 3 ≤ 1 / 4 + 4 * α' := (div_le_iff₀ ha3p).mpr hseries_ub
    rw [abs_le]; constructor <;> linarith
  have hzero : Tendsto (fun α' : ℝ ↦ 4 * α') (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds).const_mul 4
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hzero)

/-- Case II (`γ' = 1`) asymptotic limit as `α' → 0+` (`main.tex:901`): positive upper limit
converges to `1`. -/
theorem tendsto_lomaxRho_caseII_pos_alpha_zero_right :
    Tendsto (fun α' : ℝ ↦ Real.sqrt α' * ((Real.exp α' - 1 - α') / α') /
        Real.sqrt (lomaxCaseIIDen α')) (𝓝[>] 0) (𝓝 1) := by
  have hden := (Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_lomaxCaseIIDen_div_cube)
  have hq := tendsto_exp_sub_one_sub_div_sq.div hden (by norm_num : Real.sqrt (1 / 4) ≠ 0)
  have hval : (1 / 2 : ℝ) / Real.sqrt (1 / 4) = 1 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α' (hα : 0 < α')
  simp only [Pi.div_apply, Function.comp_apply]
  have ha3 : 0 < α' ^ 3 := pow_pos hα 3
  have hden_pos := lomaxCaseIIDen_pos hα
  rw [Real.sqrt_div hden_pos.le, show Real.sqrt (α' ^ 3) = α' * Real.sqrt α' by
    rw [show α' ^ 3 = α' ^ 2 * α' by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα.le]]
  have hsd := (Real.sqrt_pos.mpr hα).ne'
  field_simp [hα.ne', hsd]

/-- Case II (`γ' = 1`) asymptotic limit as `α' → 0+` (`main.tex:901`): negative lower limit
converges to `-1`. -/
theorem tendsto_lomaxRho_caseII_neg_alpha_zero_right :
    Tendsto (fun α' : ℝ ↦ -(Real.sqrt α' * ((Real.exp α' - 1 - α') / α') /
        Real.sqrt (lomaxCaseIIDen α'))) (𝓝[>] 0) (𝓝 (-1)) :=
  tendsto_lomaxRho_caseII_pos_alpha_zero_right.neg

/-! ### 3. Case IV (`γ' = 1`): errata and sharp `α' → 0+` limit `√3 / 3` -/

/-- Erroneous Case IV (`β' = 1, γ' = 1, δ' → 0+`) formula printed at `main.tex:907-908`,
which omits `√α'` in the numerator. -/
noncomputable def lomaxCaseIVPosWrongLimit (α' : ℝ) : ℝ :=
  (Real.exp α' - 1 + (1 - α') * Real.exp α' / α' - 1 / α') /
    Real.sqrt (lomaxCaseIIDen α' + (α' * Real.exp α') ^ 2 - α' * Real.exp α' ^ 2 +
      α' * Real.exp α')

/-- Definitional unfolding of `lomaxCaseIVPosWrongLimit`. -/
theorem lomaxCaseIVPosWrongLimit_def : lomaxCaseIVPosWrongLimit = fun α' : ℝ ↦
    (Real.exp α' - 1 + (1 - α') * Real.exp α' / α' - 1 / α') /
      Real.sqrt (lomaxCaseIIDen α' + (α' * Real.exp α') ^ 2 - α' * Real.exp α' ^ 2 +
        α' * Real.exp α') := by rfl

/-- Applied unfolding of `lomaxCaseIVPosWrongLimit`. -/
@[simp]
theorem lomaxCaseIVPosWrongLimit_apply (α' : ℝ) : lomaxCaseIVPosWrongLimit α' =
    (Real.exp α' - 1 + (1 - α') * Real.exp α' / α' - 1 / α') /
      Real.sqrt (lomaxCaseIIDen α' + (α' * Real.exp α') ^ 2 - α' * Real.exp α' ^ 2 +
        α' * Real.exp α') := by rfl

/-- Repaired exact Case IV (`β' = 1, γ' = 1, δ' = 0`) correlation formula (`main.tex:907`
repaired). -/
theorem lomaxRho_caseIV_pos_delta_zero_eq {α' : ℝ} (hα : 0 < α') :
    lomaxRho α' 1 1 0 1 =
      (Real.sqrt α' * (Real.exp α' - 1 + (1 - α') * Real.exp α' / α' - 1 / α')) /
        Real.sqrt (lomaxCaseIIDen α' + (α' * Real.exp α') ^ 2 - α' * Real.exp α' ^ 2 +
          α' * Real.exp α') := by
  rw [lomaxRho_caseII_eq hα]
  have he2 : Real.exp (2 * α') = Real.exp α' ^ 2 := by rw [← Real.exp_nat_mul]; simp
  congr 1
  · field_simp [hα.ne']; ring
  · congr 1; rw [he2]; ring

/-- Case IV (`β' = 1, γ' = 1`) limit as `δ' → 0+` converges to the repaired formula. -/
theorem tendsto_lomaxRho_caseIV_pos_delta_zero {α' : ℝ} (hα : 0 < α') :
    Tendsto (fun δ' : ℝ ↦ lomaxRho α' 1 1 δ' 1) (𝓝[>] 0) (𝓝 (lomaxRho α' 1 1 0 1)) := by
  have hp : IsLomaxParams α' 1 1 0 1 := by
    rw [isLomaxParams_iff]; refine ⟨hα, one_pos, one_pos, one_ne_zero, by norm_num, le_rfl⟩
  have hden_pos : 0 < 1 ^ 2 * lomaxCaseIIDen α' +
      1 * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') +
      0 * (α' * Real.exp α') ^ 2 := by
    by_contra hle; push Not at hle
    have hz : lomaxRho α' 1 1 0 1 = 0 := by
      rw [lomaxRho_caseII_eq hα, Real.sqrt_eq_zero_of_nonpos hle, div_zero]
    linarith [(lomaxRho_caseIV_pos_bounds hα le_rfl).1]
  have hc : ContinuousAt (fun δ' : ℝ ↦
      (Real.sqrt α' * 1 * ((Real.exp α' - 1 - α') / α')) /
        Real.sqrt (1 ^ 2 * lomaxCaseIIDen α' +
          1 * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') +
          δ' * (α' * Real.exp α') ^ 2)) 0 :=
    ContinuousAt.div continuousAt_const (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
      (Real.sqrt_pos.mpr hden_pos).ne'
  simp_rw [lomaxRho_caseII_eq hα]
  exact hc.continuousWithinAt

/-- **Case IV (`β' = 1, γ' = 1`) Erratum (Relation & Disproof of `main.tex:907` at `α' = 4`)**:
the printed formula equals `lomaxRho α' 1 1 0 1 / √α'`, hence strictly disagrees at `α' = 4`. -/
theorem lomaxCaseIVPosWrongLimit_eq_div_sqrt {α' : ℝ} (hα : 0 < α') :
    lomaxCaseIVPosWrongLimit α' = lomaxRho α' 1 1 0 1 / Real.sqrt α' := by
  rw [lomaxCaseIVPosWrongLimit_apply, lomaxRho_caseIV_pos_delta_zero_eq hα]
  have hsα := (Real.sqrt_pos.mpr hα).ne'
  field_simp [hsα]

/-- **Case IV (`β' = 1, γ' = 1`) Erratum (`main.tex:907` at `α' = 4`)**:
`lomaxCaseIVPosWrongLimit 4 < lomaxRho 4 1 1 0 1`. -/
theorem lomaxCaseIVPosWrongLimit_lt_at_four : lomaxCaseIVPosWrongLimit 4 < lomaxRho 4 1 1 0 1 := by
  rw [lomaxCaseIVPosWrongLimit_eq_div_sqrt (by norm_num : (0 : ℝ) < 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  linarith [(lomaxRho_caseIV_pos_bounds (by norm_num : (0 : ℝ) < 4) le_rfl).1]

private lemma tendsto_caseIV_pos_den_div_cube :
    Tendsto (fun α' : ℝ ↦ (lomaxCaseIIDen α' + (α' * Real.exp α') ^ 2 -
        α' * Real.exp α' ^ 2 + α' * Real.exp α') / α' ^ 3) (𝓝[>] 0) (𝓝 (3 / 4)) := by
  have hev : ∀ᶠ α' in 𝓝[>] (0 : ℝ),
      ‖((α' * Real.exp α') ^ 2 - α' * Real.exp α' ^ 2 + α' * Real.exp α') / α' ^ 3 - 1 / 2‖ ≤
        6 * α' := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α' ⟨h0, h12⟩
    rw [Real.norm_eq_abs]
    have h1 : α' ≤ 1 := by linarith
    have hexp_ge := exp_ge_cubic h0.le
    have hexp_le := exp_le_cubic_err h0.le h1
    have h2exp_ge := exp_ge_cubic (show 0 ≤ 2 * α' by linarith)
    have h2exp_le := exp_le_cubic_err (show 0 ≤ 2 * α' by linarith) (by linarith)
    have he2 : Real.exp α' ^ 2 = Real.exp (2 * α') := by rw [← Real.exp_nat_mul]; simp
    have hid_expr : (α' * Real.exp α') ^ 2 - α' * Real.exp α' ^ 2 + α' * Real.exp α' =
        (α' ^ 2 - α') * Real.exp (2 * α') + α' * Real.exp α' := by rw [← he2]; ring
    rw [hid_expr]
    have hcoeff_nonpos : α' ^ 2 - α' ≤ 0 := by nlinarith
    have hm1 : (α' ^ 2 - α') * Real.exp (2 * α') ≥
        (α' ^ 2 - α') * (1 + 2 * α' + (2 * α') ^ 2 / 2 + (2 * α') ^ 3 / 6 + (2 * α') ^ 4 / 12) :=
      mul_le_mul_of_nonpos_left h2exp_le hcoeff_nonpos
    have hm2 : (α' ^ 2 - α') * Real.exp (2 * α') ≤
        (α' ^ 2 - α') * (1 + 2 * α' + (2 * α') ^ 2 / 2 + (2 * α') ^ 3 / 6) :=
      mul_le_mul_of_nonpos_left h2exp_ge hcoeff_nonpos
    have hm3 := mul_le_mul_of_nonneg_left hexp_ge h0.le
    have hm4 := mul_le_mul_of_nonneg_left hexp_le h0.le
    have hpoly_lb : (1 / 2 : ℝ) * α' ^ 3 - 6 * α' ^ 4 ≤
        (α' ^ 2 - α') * (1 + 2 * α' + (2 * α') ^ 2 / 2 + (2 * α') ^ 3 / 6 + (2 * α') ^ 4 / 12) +
          α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6) := by
      have hid : (α' ^ 2 - α') * (1 + 2 * α' + (2 * α') ^ 2 / 2 + (2 * α') ^ 3 / 6 +
            (2 * α') ^ 4 / 12) + α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6) -
            (1 / 2 * α' ^ 3 - 6 * α' ^ 4) =
          α' ^ 4 * (41 / 6) + α' ^ 6 * (4 / 3) := by ring
      have ha46 : 0 ≤ α' ^ 4 * (41 / 6) + α' ^ 6 * (4 / 3) := by positivity
      linarith
    have hpoly_ub : (α' ^ 2 - α') * (1 + 2 * α' + (2 * α') ^ 2 / 2 + (2 * α') ^ 3 / 6) +
          α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6 + α' ^ 4 / 12) ≤
        (1 / 2 : ℝ) * α' ^ 3 + 6 * α' ^ 4 := by
      have hid : (1 / 2 * α' ^ 3 + 6 * α' ^ 4) -
          ((α' ^ 2 - α') * (1 + 2 * α' + (2 * α') ^ 2 / 2 + (2 * α') ^ 3 / 6) +
            α' * (1 + α' + α' ^ 2 / 2 + α' ^ 3 / 6 + α' ^ 4 / 12)) =
          α' ^ 4 * (31 / 6 - 17 / 12 * α') := by ring
      have hfac : 0 ≤ 31 / 6 - 17 / 12 * α' := by nlinarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ α' ^ 4) hfac]
    have ha3p : 0 < α' ^ 3 := pow_pos h0 3
    have hlb : 1 / 2 - 6 * α' ≤
        ((α' ^ 2 - α') * Real.exp (2 * α') + α' * Real.exp α') / α' ^ 3 := by
      rw [le_div_iff₀ ha3p]; linarith
    have hub : ((α' ^ 2 - α') * Real.exp (2 * α') + α' * Real.exp α') / α' ^ 3 ≤
        1 / 2 + 6 * α' := by
      rw [div_le_iff₀ ha3p]; linarith
    rw [abs_le]; constructor <;> linarith
  have hzero : Tendsto (fun α' : ℝ ↦ 6 * α') (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds).const_mul 6
  have hpart := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hzero)
  have hsum := tendsto_lomaxCaseIIDen_div_cube.add hpart
  rw [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num] at hsum
  exact hsum.congr fun α' ↦ by ring

/-- Case IV (`β' = 1, γ' = 1, δ' = 0`) asymptotic limit as `α' → 0+` (`main.tex:911`):
converges to `√3 / 3`. -/
theorem tendsto_lomaxRho_caseIV_pos_alpha_zero_right :
    Tendsto (fun α' : ℝ ↦ lomaxRho α' 1 1 0 1) (𝓝[>] 0) (𝓝 (Real.sqrt 3 / 3)) := by
  have hden := (Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_caseIV_pos_den_div_cube)
  have hq := tendsto_exp_sub_one_sub_div_sq.div hden (by positivity : Real.sqrt (3 / 4) ≠ 0)
  have hval : (1 / 2 : ℝ) / Real.sqrt (3 / 4) = Real.sqrt 3 / 3 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt zero_le_three
    field_simp [(Real.sqrt_pos.mpr zero_lt_three).ne']; linarith
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α' (hα : 0 < α')
  simp only [Pi.div_apply, Function.comp_apply, lomaxRho_caseIV_pos_delta_zero_eq hα]
  have hden_pos : 0 < lomaxCaseIIDen α' + (α' * Real.exp α') ^ 2 - α' * Real.exp α' ^ 2 +
      α' * Real.exp α' := by
    by_contra hle; push Not at hle
    have hz : lomaxRho α' 1 1 0 1 = 0 := by
      rw [lomaxRho_caseIV_pos_delta_zero_eq hα, Real.sqrt_eq_zero_of_nonpos hle, div_zero]
    linarith [(lomaxRho_caseIV_pos_bounds hα le_rfl).1]
  have ha3 : 0 < α' ^ 3 := pow_pos hα 3
  rw [Real.sqrt_div hden_pos.le, show Real.sqrt (α' ^ 3) = α' * Real.sqrt α' by
    rw [show α' ^ 3 = α' ^ 2 * α' by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα.le]]
  have hsd := (Real.sqrt_pos.mpr hα).ne'
  field_simp [hα.ne', hsd]; ring

/-- **Case IV (`β' = 1, γ' = 1`) Erratum (Divergent `α' → 0+` limit of `main.tex:907`)**:
since `lomaxRho α' 1 1 0 1 → √3 / 3`, dividing by `√α'` makes `lomaxCaseIVPosWrongLimit` exceed
`1` near `0+` (contradicting `√3 / 3` and correlation bounds). -/
theorem eventually_one_lt_lomaxCaseIVPosWrongLimit :
    ∀ᶠ α' in 𝓝[>] (0 : ℝ), 1 < lomaxCaseIVPosWrongLimit α' := by
  have h1 : ∀ᶠ α' in 𝓝[>] (0 : ℝ), Real.sqrt 3 / 4 < lomaxRho α' 1 1 0 1 :=
    tendsto_lomaxRho_caseIV_pos_alpha_zero_right.eventually
      (Ioi_mem_nhds (by
        have hs3 : (1 : ℝ) < Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        linarith))
  have h2 : ∀ᶠ α' in 𝓝[>] (0 : ℝ), α' < (3 / 16 : ℝ) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 3 / 16)) fun _ h ↦ h.2
  filter_upwards [self_mem_nhdsWithin, h1, h2] with α' (hα : 0 < α') hlo ha_lt
  rw [lomaxCaseIVPosWrongLimit_eq_div_sqrt hα, lt_div_iff₀ (Real.sqrt_pos.mpr hα), one_mul]
  have hrt : Real.sqrt α' < Real.sqrt 3 / 4 := by
    have hsq : Real.sqrt (3 / 16 : ℝ) = Real.sqrt 3 / 4 := by
      rw [Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← hsq]; exact Real.sqrt_lt_sqrt hα.le ha_lt
  exact hrt.trans hlo

/-- Erroneous Case IV (`β' = -1, γ' = 1, δ' → 1+`) formula printed at `main.tex:916`, which flips
the sign of `(1 - α') * exp α' / α'` in the numerator. -/
noncomputable def lomaxCaseIVNegWrongLimit (α' : ℝ) : ℝ :=
  -(Real.sqrt α' * (Real.exp α' - 1 - (1 - α') * Real.exp α' / α' - 1 / α')) /
    Real.sqrt (lomaxCaseIIDen α' + α' * Real.exp α' ^ 2 - α' * Real.exp α')

/-- Definitional unfolding of `lomaxCaseIVNegWrongLimit`. -/
theorem lomaxCaseIVNegWrongLimit_def : lomaxCaseIVNegWrongLimit = fun α' : ℝ ↦
    -(Real.sqrt α' * (Real.exp α' - 1 - (1 - α') * Real.exp α' / α' - 1 / α')) /
      Real.sqrt (lomaxCaseIIDen α' + α' * Real.exp α' ^ 2 - α' * Real.exp α') := by rfl

/-- Applied unfolding of `lomaxCaseIVNegWrongLimit`. -/
@[simp]
theorem lomaxCaseIVNegWrongLimit_apply (α' : ℝ) : lomaxCaseIVNegWrongLimit α' =
    -(Real.sqrt α' * (Real.exp α' - 1 - (1 - α') * Real.exp α' / α' - 1 / α')) /
      Real.sqrt (lomaxCaseIIDen α' + α' * Real.exp α' ^ 2 - α' * Real.exp α') := by rfl

/-- Repaired exact Case IV (`β' = -1, γ' = 1, δ' = 1`) correlation formula (`main.tex:916`
repaired). -/
theorem lomaxRho_caseIV_neg_delta_one_eq {α' : ℝ} (hα : 0 < α') :
    lomaxRho α' (-1) 1 1 1 =
      -(Real.sqrt α' * (Real.exp α' - 1 + (1 - α') * Real.exp α' / α' - 1 / α')) /
        Real.sqrt (lomaxCaseIIDen α' + α' * Real.exp α' ^ 2 - α' * Real.exp α') := by
  rw [lomaxRho_caseII_eq hα]
  have he2 : Real.exp (2 * α') = Real.exp α' ^ 2 := by rw [← Real.exp_nat_mul]; simp
  congr 1
  · field_simp [hα.ne']; ring
  · congr 1; rw [he2]; ring

/-- Case IV (`β' = -1, γ' = 1`) limit as `δ' → 1+` converges to the repaired formula. -/
theorem tendsto_lomaxRho_caseIV_neg_delta_one {α' : ℝ} (hα : 0 < α') :
    Tendsto (fun δ' : ℝ ↦ lomaxRho α' (-1) 1 δ' 1) (𝓝[>] 1) (𝓝 (lomaxRho α' (-1) 1 1 1)) := by
  have hden_pos : 0 < (-1 : ℝ) ^ 2 * lomaxCaseIIDen α' +
      (-1) * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') +
      1 * (α' * Real.exp α') ^ 2 := by
    by_contra hle; push Not at hle
    have hz : lomaxRho α' (-1) 1 1 1 = 0 := by
      rw [lomaxRho_caseII_eq hα, Real.sqrt_eq_zero_of_nonpos hle, div_zero]
    linarith [(lomaxRho_caseIV_neg_bounds hα le_rfl).2]
  have hc : ContinuousAt (fun δ' : ℝ ↦
      (Real.sqrt α' * (-1) * ((Real.exp α' - 1 - α') / α')) /
        Real.sqrt ((-1 : ℝ) ^ 2 * lomaxCaseIIDen α' +
          (-1) * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') +
          δ' * (α' * Real.exp α') ^ 2)) 1 :=
    ContinuousAt.div continuousAt_const (Real.continuous_sqrt.continuousAt.comp (by fun_prop))
      (Real.sqrt_pos.mpr hden_pos).ne'
  simp_rw [lomaxRho_caseII_eq hα]
  exact hc.continuousWithinAt

/-- **Case IV (`β' = -1, γ' = 1`) Erratum (Disproof of `main.tex:916` at `α' = 2`)**:
the printed right-hand side is strictly below `-1` at `α' = 2`, whereas the true correlation
satisfies `-(315 / 1000) < lomaxRho 2 (-1) 1 1 1`. -/
theorem lomaxCaseIVNegWrongLimit_lt_neg_one_at_two :
    lomaxCaseIVNegWrongLimit 2 < -1 ∧ lomaxCaseIVNegWrongLimit 2 ≠ lomaxRho 2 (-1) 1 1 1 := by
  have hei_le : Real.expIntegralSeries 2 ≤ (34 / 9 : ℝ) := by
    have hrem := Real.expIntegralSeries_sub_sum_le (x := 2) zero_le_two 3 (by norm_num)
    have hsum : (∑ n ∈ Finset.range 3, (2 : ℝ) ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) = 31 / 9 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    have htail : (2 : ℝ) ^ (3 + 1) / (((3 + 1 : ℕ) : ℝ) * ((3 + 1).factorial : ℝ)) *
        (1 - 2 / (((3 : ℕ) : ℝ) + 1))⁻¹ = 1 / 3 := by
      norm_num [Nat.factorial]
    rw [hsum, htail] at hrem; linarith
  have hden_pos : 0 < lomaxCaseIIDen 2 + 2 * Real.exp 2 ^ 2 - 2 * Real.exp 2 := by
    rw [show lomaxCaseIIDen 2 + 2 * Real.exp 2 ^ 2 - 2 * Real.exp 2 =
        (-1 : ℝ) ^ 2 * lomaxCaseIIDen 2 +
        (-1) * (2 ^ 2 * Real.exp (2 * 2) - 2 * Real.exp (2 * 2) + 2 * Real.exp 2) +
        1 * (2 * Real.exp 2) ^ 2 by
      have he4 : Real.exp (2 * (2 : ℝ)) = Real.exp 2 ^ 2 := by rw [← Real.exp_nat_mul]; simp
      rw [he4]; ring]
    by_contra hle; push Not at hle
    have hz : lomaxRho 2 (-1) 1 1 1 = 0 := by
      rw [lomaxRho_caseII_eq two_pos, Real.sqrt_eq_zero_of_nonpos hle, div_zero]
    linarith [(lomaxRho_caseIV_neg_bounds two_pos le_rfl).2]
  have hden_lt : lomaxCaseIIDen 2 + 2 * Real.exp 2 ^ 2 - 2 * Real.exp 2 <
      (9 / 2 : ℝ) * (Real.exp 2 - 1) ^ 2 := by
    rw [lomaxCaseIIDen_eq_series two_ne_zero]
    have he2_lo : (5 : ℝ) < Real.exp 2 := by
      have h1 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (5 / 2 : ℝ) < Real.exp 1)
        (by norm_num) (by norm_num : 2 ≠ 0)
      rw [← Real.exp_nat_mul] at h1; norm_num at h1; linarith
    have hcomb : 2 * Real.exp 2 * Real.expIntegralSeries 2 - (Real.exp 2 - 1) ^ 2 +
        2 * Real.exp 2 ^ 2 - 2 * Real.exp 2 ≤
        Real.exp 2 ^ 2 + (68 / 9 : ℝ) * Real.exp 2 - 1 := by
      nlinarith [Real.exp_pos 2]
    have hquad : Real.exp 2 ^ 2 + (68 / 9 : ℝ) * Real.exp 2 - 1 <
        (9 / 2 : ℝ) * (Real.exp 2 - 1) ^ 2 := by
      nlinarith [he2_lo]
    exact hcomb.trans_lt hquad
  have hnum_neg : -(Real.sqrt 2 * (Real.exp 2 - 1 - (1 - 2) * Real.exp 2 / 2 - 1 / 2)) ≤ 0 := by
    have he_gt : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr two_pos
    have hfac : 0 ≤ Real.exp 2 - 1 - (1 - 2) * Real.exp 2 / 2 - 1 / 2 := by linarith
    exact neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) hfac)
  have hsq : 1 ^ 2 * (lomaxCaseIIDen 2 + 2 * Real.exp 2 ^ 2 - 2 * Real.exp 2) <
      (-(Real.sqrt 2 * (Real.exp 2 - 1 - (1 - 2) * Real.exp 2 / 2 - 1 / 2))) ^ 2 := by
    rw [neg_sq, mul_pow, Real.sq_sqrt zero_le_two,
      show Real.exp 2 - 1 - (1 - 2) * Real.exp 2 / 2 - 1 / 2 = (3 / 2 : ℝ) * (Real.exp 2 - 1) by
        ring]
    nlinarith [hden_lt]
  have hlt_neg1 : lomaxCaseIVNegWrongLimit 2 < -1 := by
    rw [lomaxCaseIVNegWrongLimit_apply]
    exact neg_div_sqrt_lt_of_sq hnum_neg hden_pos zero_le_one hsq
  have htrue := (lomaxRho_caseIV_neg_bounds two_pos le_rfl).1
  exact ⟨hlt_neg1, by linarith⟩

/-! ### 4. Case V (`δ' = 0, γ' = 1`): limits and inadmissible `β' < 0` refutation -/

private lemma tendsto_caseV_den_div_cube (β' : ℝ) :
    Tendsto (fun α' : ℝ ↦ (β' ^ 2 * lomaxCaseIIDen α' +
        β' * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α')) / α' ^ 3)
      (𝓝[>] 0) (𝓝 (β' ^ 2 / 4 + β' / 2)) := by
  have h1 : Tendsto (fun α' : ℝ ↦ β' ^ 2 * (lomaxCaseIIDen α' / α' ^ 3)) (𝓝[>] 0)
      (𝓝 (β' ^ 2 * (1 / 4))) := tendsto_lomaxCaseIIDen_div_cube.const_mul (β' ^ 2)
  have h2_part : Tendsto (fun α' : ℝ ↦
      ((α' * Real.exp α') ^ 2 - α' * Real.exp α' ^ 2 + α' * Real.exp α') / α' ^ 3)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hdiff := tendsto_caseIV_pos_den_div_cube.sub tendsto_lomaxCaseIIDen_div_cube
    rw [show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num] at hdiff
    exact hdiff.congr fun α' ↦ by ring
  have h2 : Tendsto (fun α' : ℝ ↦
      β' * ((α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') / α' ^ 3))
      (𝓝[>] 0) (𝓝 (β' * (1 / 2))) := by
    refine (h2_part.const_mul β').congr fun α' ↦ ?_
    have he2 : Real.exp (2 * α') = Real.exp α' ^ 2 := by rw [← Real.exp_nat_mul]; simp
    rw [he2]; ring
  have hsum := h1.add h2
  rw [show β' ^ 2 * (1 / 4) + β' * (1 / 2) = β' ^ 2 / 4 + β' / 2 by ring] at hsum
  exact hsum.congr fun α' ↦ by ring

private lemma tendsto_lomaxRho_caseV_of_den_pos {β' : ℝ}
    (hden : 0 < β' ^ 2 / 4 + β' / 2) :
    Tendsto (fun α' : ℝ ↦ lomaxRho α' β' 1 0 1) (𝓝[>] 0)
      (𝓝 (β' / Real.sqrt (β' ^ 2 + 2 * β'))) := by
  have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_caseV_den_div_cube β')
  have hq := (tendsto_exp_sub_one_sub_div_sq.const_mul β').div hrt
    (Real.sqrt_pos.mpr hden).ne'
  have hval : β' * (1 / 2) / Real.sqrt (β' ^ 2 / 4 + β' / 2) =
      β' / Real.sqrt (β' ^ 2 + 2 * β') := by
    rw [show β' ^ 2 / 4 + β' / 2 = (β' ^ 2 + 2 * β') / 4 by ring, Real.sqrt_div (by linarith),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  rw [hval] at hq
  have hev_pos : ∀ᶠ α' in 𝓝[>] (0 : ℝ),
      0 < β' ^ 2 * lomaxCaseIIDen α' +
        β' * (α' ^ 2 * Real.exp (2 * α') - α' * Real.exp (2 * α') + α' * Real.exp α') := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_caseV_den_div_cube β').eventually (Ioi_mem_nhds hden)] with
      α' (hα : 0 < α') hgt
    exact (div_pos_iff_of_pos_right (pow_pos hα 3)).mp hgt
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_pos] with α' (hα : 0 < α') hdp
  simp only [Pi.div_apply, Function.comp_apply, lomaxRho_caseII_eq hα, zero_mul, add_zero]
  have ha3 : 0 < α' ^ 3 := pow_pos hα 3
  rw [Real.sqrt_div hdp.le, show Real.sqrt (α' ^ 3) = α' * Real.sqrt α' by
    rw [show α' ^ 3 = α' ^ 2 * α' by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα.le]]
  have hsd := (Real.sqrt_pos.mpr hα).ne'
  field_simp [hα.ne', hsd]

/-- Case V (`δ' = 0, γ' = 1`) inner `α' → 0+` limit for admissible `β' > 0` (`main.tex:944`):
`lomaxRho α' β' 1 0 1 → β' / √(β' ^ 2 + 2 * β')`. -/
theorem tendsto_lomaxRho_caseV_alpha_zero_right {β' : ℝ} (hβ : 0 < β') :
    Tendsto (fun α' : ℝ ↦ lomaxRho α' β' 1 0 1) (𝓝[>] 0)
      (𝓝 (β' / Real.sqrt (β' ^ 2 + 2 * β'))) :=
  tendsto_lomaxRho_caseV_of_den_pos (by positivity)

/-- Case V (`δ' = 0, γ' = 1`) iterated limit (`main.tex:944`): as `β' → ∞`,
`β' / √(β' ^ 2 + 2 * β') → 1`. -/
theorem tendsto_lomaxRho_caseV_pos :
    Tendsto (fun β' : ℝ ↦ β' / Real.sqrt (β' ^ 2 + 2 * β')) atTop (𝓝 1) := by
  have hden : Tendsto (fun β' : ℝ ↦ 1 + 2 / β') atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
  have hq := (tendsto_const_nhds (x := (1 : ℝ))).div
    (Real.continuous_sqrt.continuousAt.tendsto.comp hden) (by norm_num : Real.sqrt 1 ≠ 0)
  rw [Real.sqrt_one, div_one] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β' hβ'
  simp only [Pi.div_apply, Function.comp_apply]
  have hβ0 := hβ'.ne'
  rw [show β' ^ 2 + 2 * β' = β' ^ 2 * (1 + 2 / β') by field_simp [hβ0],
    Real.sqrt_mul (sq_nonneg β'), Real.sqrt_sq hβ'.le]
  field_simp [hβ0]

/-- Erratum (`main.tex:872, 958`): Case III (`δ' = 0`) parameters with `β' < 0` violate
admissibility `IsLomaxParams α' β' γ' 0 η'`. -/
theorem not_isLomaxParams_caseIII_of_beta_neg {α' β' γ' η' : ℝ} (hβ : β' < 0) :
    ¬ IsLomaxParams α' β' γ' 0 η' := fun h ↦ by
  have hle := ((isLomaxParams_iff _ _ _ _ _).mp h).2.2.2.2.1
  linarith

/-- Erratum (`main.tex:948, 950, 964`): Case V (`δ' = 0, γ' = 1`) parameters with `β' < 0` fail
admissibility `IsLomaxParams α' β' 1 0 1`. -/
theorem not_isLomaxParams_caseV_of_beta_neg {α' β' : ℝ} (hβ : β' < 0) :
    ¬ IsLomaxParams α' β' 1 0 1 :=
  not_isLomaxParams_caseIII_of_beta_neg hβ

/-- Erratum (`main.tex:948, 950, 964`): for `β' < -2`, the `α' → 0+` limit of `lomaxRho α' β' 1 0 1`
is strictly below `-1`, converging to `-1` from below as `β' → -∞`. -/
theorem tendsto_lomaxRho_caseV_alpha_zero_right_of_lt_neg_two {β' : ℝ} (hβ : β' < -2) :
    Tendsto (fun α' : ℝ ↦ lomaxRho α' β' 1 0 1) (𝓝[>] 0)
        (𝓝 (β' / Real.sqrt (β' ^ 2 + 2 * β'))) ∧
      β' / Real.sqrt (β' ^ 2 + 2 * β') < -1 := by
  have hden : 0 < β' ^ 2 / 4 + β' / 2 := by nlinarith
  have hlt : β' / Real.sqrt (β' ^ 2 + 2 * β') < -1 := by
    have hp : 0 < β' ^ 2 + 2 * β' := by nlinarith
    have hsq : 1 ^ 2 * (β' ^ 2 + 2 * β') < β' ^ 2 := by linarith
    exact neg_div_sqrt_lt_of_sq (by linarith) hp zero_le_one hsq
  exact ⟨tendsto_lomaxRho_caseV_of_den_pos hden, hlt⟩

/-- **Case III & Case V (`δ' = 0`) Erratum (Concrete disproof of `-1 < ρ < 1` at `α' = 1 / 100,
β' = -10`)**: evaluating `lomaxRho` at an inadmissible negative `β'` gives `< -1`
(`main.tex:872, 948, 950, 958, 964`), whereas admissible Case III and Case V parameters satisfy
`0 < lomaxRho < 1` (`lomaxRho_caseIII_pos_bounds`, `lomaxRho_caseV_pos_bounds`). -/
theorem main_tex_950_caseV_disproof :
    ¬ IsLomaxParams (1 / 100) (-10) 1 0 1 ∧ lomaxRho (1 / 100) (-10) 1 0 1 < -1 := by
  refine ⟨not_isLomaxParams_caseV_of_beta_neg (by norm_num), ?_⟩
  set a : ℝ := 1 / 100
  have ha_pos : 0 < a := by dsimp [a]; norm_num
  have hei_le := expIntegralSeries_le_quad ha_pos.le (by dsimp [a]; norm_num : a ≤ 1)
  have hexp_ge := exp_ge_cubic ha_pos.le
  have hexp_le := exp_le_cubic_err ha_pos.le (by dsimp [a]; norm_num : a ≤ 1)
  have ha_exp_ub : a * Real.exp a * Real.expIntegralSeries a ≤
      a * (1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 12) * (a + a ^ 2 / 4 + a ^ 3 / 12) := by
    have hp2 : 0 ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 12 := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hexp_le hei_le (ha_pos.le.trans (Real.le_expIntegralSeries ha_pos.le)) hp2)
      ha_pos.le
  have hden_ub : lomaxCaseIIDen a < 253 / 1000 * a ^ 3 := by
    rw [lomaxCaseIIDen_eq_series ha_pos.ne']
    have hsq_ge : (a + a ^ 2 / 2 + a ^ 3 / 6) ^ 2 ≤ (Real.exp a - 1) ^ 2 :=
      pow_le_pow_left₀ (by dsimp [a]; norm_num) (by linarith) 2
    have hpoly : a * (1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 12) *
          (a + a ^ 2 / 4 + a ^ 3 / 12) -
        (a + a ^ 2 / 2 + a ^ 3 / 6) ^ 2 < 253 / 1000 * a ^ 3 := by
      dsimp [a]; norm_num
    linarith
  have h2exp_ge := exp_ge_cubic (show 0 ≤ 2 * a by dsimp [a]; norm_num)
  have h2exp_le := exp_le_cubic_err (show 0 ≤ 2 * a by dsimp [a]; norm_num)
    (by dsimp [a]; norm_num : 2 * a ≤ 1)
  have hterm_ge : (49 / 100 : ℝ) * a ^ 3 <
      a ^ 2 * Real.exp (2 * a) - a * Real.exp (2 * a) + a * Real.exp a := by
    have heq : a ^ 2 * Real.exp (2 * a) - a * Real.exp (2 * a) + a * Real.exp a =
        (a ^ 2 - a) * Real.exp (2 * a) + a * Real.exp a := by ring
    rw [heq]
    have hm1 : (a ^ 2 - a) * Real.exp (2 * a) ≥
        (a ^ 2 - a) * (1 + 2 * a + (2 * a) ^ 2 / 2 + (2 * a) ^ 3 / 6 + (2 * a) ^ 4 / 12) :=
      mul_le_mul_of_nonpos_left h2exp_le (by dsimp [a]; norm_num)
    have hm2 := mul_le_mul_of_nonneg_left hexp_ge ha_pos.le
    have hpoly : (49 / 100 : ℝ) * a ^ 3 <
        (a ^ 2 - a) * (1 + 2 * a + (2 * a) ^ 2 / 2 + (2 * a) ^ 3 / 6 + (2 * a) ^ 4 / 12) +
          a * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) := by
      dsimp [a]; norm_num
    linarith
  have hnum_lt : (499 / 1000 : ℝ) * a ^ 2 < Real.exp a - 1 - a := by
    have hpoly : (499 / 1000 : ℝ) * a ^ 2 < a ^ 2 / 2 + a ^ 3 / 6 := by dsimp [a]; norm_num
    linarith [hexp_ge]
  set D := (-10 : ℝ) ^ 2 * lomaxCaseIIDen a +
    (-10) * (a ^ 2 * Real.exp (2 * a) - a * Real.exp (2 * a) + a * Real.exp a) +
    0 * (a * Real.exp a) ^ 2
  have hD_simp : D = 100 * lomaxCaseIIDen a -
      10 * (a ^ 2 * Real.exp (2 * a) - a * Real.exp (2 * a) + a * Real.exp a) := by
    dsimp [D]; ring
  have hD_pos : 0 < D := by
    have hD_lb : 19 * a ^ 3 < D := by
      have hlb : 249 / 1000 * a ^ 3 < lomaxCaseIIDen a := by
        rw [lomaxCaseIIDen_eq_series ha_pos.ne']
        have hei_ge := expIntegralSeries_ge_quad ha_pos.le
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul hexp_ge hei_ge (by positivity)
          (Real.exp_pos _).le) ha_pos.le
        rw [← mul_assoc] at hm
        have hsq_le : (Real.exp a - 1) ^ 2 ≤ (a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 12) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp ha_pos.le)) (by linarith) 2
        have hpoly : (249 / 1000 : ℝ) * a ^ 3 <
            a * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) * (a + a ^ 2 / 4) -
              (a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 12) ^ 2 := by
          dsimp [a]; norm_num
        linarith
      have hterm_ub : a ^ 2 * Real.exp (2 * a) - a * Real.exp (2 * a) + a * Real.exp a <
          (52 / 100 : ℝ) * a ^ 3 := by
        have heq : a ^ 2 * Real.exp (2 * a) - a * Real.exp (2 * a) + a * Real.exp a =
            (a ^ 2 - a) * Real.exp (2 * a) + a * Real.exp a := by ring
        rw [heq]
        have hm1 : (a ^ 2 - a) * Real.exp (2 * a) ≤
            (a ^ 2 - a) * (1 + 2 * a + (2 * a) ^ 2 / 2 + (2 * a) ^ 3 / 6) :=
          mul_le_mul_of_nonpos_left h2exp_ge (by dsimp [a]; norm_num)
        have hm2 := mul_le_mul_of_nonneg_left hexp_le ha_pos.le
        have hpoly : (a ^ 2 - a) * (1 + 2 * a + (2 * a) ^ 2 / 2 + (2 * a) ^ 3 / 6) +
            a * (1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 12) < (52 / 100 : ℝ) * a ^ 3 := by
          dsimp [a]; norm_num
        linarith
      rw [hD_simp]
      have h1 : 100 * (249 / 1000 * a ^ 3) < 100 * lomaxCaseIIDen a := by linarith [hlb]
      have h2 : 10 * (a ^ 2 * Real.exp (2 * a) - a * Real.exp (2 * a) + a * Real.exp a) <
          10 * ((52 / 100 : ℝ) * a ^ 3) := by linarith [hterm_ub]
      have hc : (19 : ℝ) * a ^ 3 <
          100 * (249 / 1000 * a ^ 3) - 10 * ((52 / 100 : ℝ) * a ^ 3) := by
        dsimp [a]; norm_num
      exact hc.trans (sub_lt_sub h1 h2)
    exact lt_trans (by dsimp [a]; norm_num) hD_lb
  have hD_ub : D < (21 : ℝ) * a ^ 3 := by
    rw [hD_simp]
    have h1 : 100 * lomaxCaseIIDen a < 100 * (253 / 1000 * a ^ 3) := by linarith [hden_ub]
    have h2 : 10 * ((49 / 100 : ℝ) * a ^ 3) <
        10 * (a ^ 2 * Real.exp (2 * a) - a * Real.exp (2 * a) + a * Real.exp a) := by
      linarith [hterm_ge]
    have hc : 100 * (253 / 1000 * a ^ 3) - 10 * ((49 / 100 : ℝ) * a ^ 3) <
        (21 : ℝ) * a ^ 3 := by
      dsimp [a]; norm_num
    exact (sub_lt_sub h1 h2).trans hc
  have hnum_neg : Real.sqrt a * (-10) * ((Real.exp a - 1 - a) / a) ≤ 0 := by
    have : 0 ≤ (Real.exp a - 1 - a) / a :=
      div_nonneg (by linarith [Real.add_one_le_exp a]) ha_pos.le
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by norm_num)) this
  have hsq : 1 ^ 2 * D < (Real.sqrt a * (-10) * ((Real.exp a - 1 - a) / a)) ^ 2 := by
    have hlhs : 1 ^ 2 * D < (21 : ℝ) * a ^ 3 := by linarith
    have hrhs : (24 : ℝ) * a ^ 3 < (Real.sqrt a * (-10) * ((Real.exp a - 1 - a) / a)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha_pos.le, div_pow (Real.exp a - 1 - a) a]
      have hsq_pos : ((499 / 1000 : ℝ) * a ^ 2) ^ 2 < (Real.exp a - 1 - a) ^ 2 :=
        pow_lt_pow_left₀ hnum_lt (by positivity) (by norm_num)
      have hscale := mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_right hsq_pos (sq_pos_of_pos ha_pos))
        (by dsimp [a]; norm_num : 0 < a * (-10) ^ 2)
      have hpoly : (24 : ℝ) * a ^ 3 <
          a * (-10) ^ 2 * (((499 / 1000 : ℝ) * a ^ 2) ^ 2 / a ^ 2) := by
        dsimp [a]; norm_num
      exact hpoly.trans hscale
    have ha3_eq : (21 : ℝ) * a ^ 3 < 24 * a ^ 3 := by dsimp [a]; norm_num
    exact hlhs.trans (ha3_eq.trans hrhs)
  rw [lomaxRho_caseII_eq ha_pos]
  exact neg_div_sqrt_lt_of_sq hnum_neg hD_pos zero_le_one hsq

end Papers.arxiv_2511_14741
