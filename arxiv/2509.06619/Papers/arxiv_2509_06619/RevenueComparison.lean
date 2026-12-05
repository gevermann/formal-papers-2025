module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Competitive Ratio for Deterministic Monopoly Pricing",
   arXiv:2509.06619, https://arxiv.org/abs/2509.06619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06619.VariancePricing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maximin Expected Revenue Pricing and Comparison with Competitive Ratio Pricing

Formalizes under standard Lean axioms the closed-form optimal maximin expected revenue price
`π^*_{(μ, σ, β)}` over the mean-variance-support ambiguity set `P(μ, σ, β)` and the exact ordering
between optimal robust expected-revenue prices and optimal robust competitive-ratio prices:

- Closed-form worst-case expected revenue `varRevBound` and its exact bridge
  `infRev_varianceAmbiguitySet` to `infRev (varianceAmbiguitySet μ σ β)`.
- Self-contained analytic proof of the optimal maximin revenue price
  (`optimal_rev_price_variance`), switching at a unique dispersion threshold
  `δ^* = revThreshold μ β ∈ (0, √(μ(β - μ)))` from the Cardano low price
  `π_l^* = revLowPrice μ σ` to the high price `π_h^* = revHighPrice μ σ β`.
- Price ordering theorem (`optimal_prices_ordering`): `π_l^* < p_l^*` in the common low-dispersion
  regime `σ ≤ min {δ^*, σ^*}` (and unconditionally for all `0 < σ`), while `p_h^* < π_h^*` in the
  common high-dispersion regime `σ ≥ max {δ^*, σ^*}` (and unconditionally for all
  `0 < σ < √(μ(β - μ))`).

## Main declarations

- `varRevF1`, `varRevF2`, `varRevBound`, `infRev_varianceAmbiguitySet`: piecewise closed-form
  worst-case expected revenue under `P(μ, σ, β)`.
- `revLowParam`, `revLowPrice`, `revHighPrice`, `revRegime1Max`, `revRegime2Max`, `revThreshold`:
  candidate maximin revenue prices, regime maxima, and unique switching threshold `δ^*`.
- `optimal_rev_price_variance`: complete characterization of the maximin revenue price over
  `(0, ∞)` across `0 < σ ≤ δ^*` and `δ^* ≤ σ < √(μ(β - μ))`.
- `revLowPrice_lt_varLowPrice`, `varHighPrice_lt_revHighPrice`, `optimal_prices_ordering`: strict
  comparison between maximin expected-revenue prices and maximin competitive-ratio prices.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `sec:var`,
  Lemma `lem:rev_price` and Theorem `th:2prices`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_06619

open MeasureTheory Set

private lemma uniqueMax_of_strict {f : ℝ → ℝ} {s : Set ℝ} {m : ℝ}
    (h : ∀ x ∈ s, x ≠ m → f x < f m) : IsMaxOn f s m ∧ ∀ x ∈ s, x ≠ m → f x < f m :=
  ⟨fun x hx ↦ if hxm : x = m then hxm ▸ le_rfl else (h x hx hxm).le, h⟩

private lemma strictMonoOn_sub_anti {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictMonoOn f s) (hg : StrictAntiOn g s) : StrictMonoOn (fun x ↦ f x - g x) s :=
  fun _ ha _ hb h ↦ sub_lt_sub (hf ha hb h) (hg ha hb h)

private lemma strictMono_cubic3 : StrictMono (fun t : ℝ ↦ t ^ 3 + 3 * t) :=
  (Odd.strictMono_pow (by decide : Odd 3)).add (strictMono_mul_left_of_pos (by norm_num))

private lemma sq_lt_of_mem_Ioo_sqrt {μ σ β : ℝ}
    (hσ : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ)))) : σ ^ 2 < μ * (β - μ) := by
  have hprod : 0 < μ * (β - μ) := lt_of_not_ge fun h ↦ by
    linarith [Real.sqrt_eq_zero_of_nonpos h, hσ.1, hσ.2]
  have hsq : σ ^ 2 < (Real.sqrt (μ * (β - μ))) ^ 2 := by nlinarith [hσ.1, hσ.2]
  rwa [Real.sq_sqrt hprod.le] at hsq

/-! ### Worst-Case Revenue Function and Candidate Prices -/

/-- Low-regime worst-case expected revenue `p * ((μ - p)^2 / ((μ - p)^2 + σ^2))`. -/
noncomputable def varRevF1 (μ σ p : ℝ) : ℝ :=
  p * ((μ - p) ^ 2 / ((μ - p) ^ 2 + σ ^ 2))

lemma varRevF1_def (μ σ p : ℝ) :
    varRevF1 μ σ p = p * ((μ - p) ^ 2 / ((μ - p) ^ 2 + σ ^ 2)) := by rfl

/-- High-regime worst-case expected revenue `p * ((μ^2 + σ^2 - p * μ) / (β * (β - p)))`. -/
noncomputable def varRevF2 (μ σ β p : ℝ) : ℝ :=
  p * ((μ ^ 2 + σ ^ 2 - p * μ) / (β * (β - p)))

lemma varRevF2_def (μ σ β p : ℝ) :
    varRevF2 μ σ β p = p * ((μ ^ 2 + σ ^ 2 - p * μ) / (β * (β - p))) := by rfl

/-- Piecewise worst-case expected revenue `inf_{P ∈ P(μ, σ, β)} REV(p, P)`. -/
noncomputable def varRevBound (μ σ β p : ℝ) : ℝ :=
  if p ≤ 0 then 0
  else if p ≤ varTau1 μ σ β then varRevF1 μ σ p
  else if p ≤ varTau2 μ σ then varRevF2 μ σ β p
  else 0

lemma varRevBound_def (μ σ β p : ℝ) :
    varRevBound μ σ β p =
      if p ≤ 0 then 0
      else if p ≤ varTau1 μ σ β then varRevF1 μ σ p
      else if p ≤ varTau2 μ σ then varRevF2 μ σ β p
      else 0 := by rfl

/-- Dimensionless Cardano parameter `u = (μ - π_l^*) / σ` solving `u^3 + 3u = 2μ / σ`. -/
noncomputable def revLowParam (μ σ : ℝ) : ℝ :=
  realCbrt (μ / σ + Real.sqrt (1 + (μ / σ) ^ 2)) +
    realCbrt (μ / σ - Real.sqrt (1 + (μ / σ) ^ 2))

lemma revLowParam_def (μ σ : ℝ) :
    revLowParam μ σ =
      realCbrt (μ / σ + Real.sqrt (1 + (μ / σ) ^ 2)) +
        realCbrt (μ / σ - Real.sqrt (1 + (μ / σ) ^ 2)) := by rfl

/-- Low-regime candidate maximin revenue price `π_l^* = μ - σ * revLowParam μ σ`. -/
noncomputable def revLowPrice (μ σ : ℝ) : ℝ :=
  μ - σ * revLowParam μ σ

lemma revLowPrice_def (μ σ : ℝ) :
    revLowPrice μ σ = μ - σ * revLowParam μ σ := by rfl

/-- High-regime candidate maximin revenue price `π_h^* = β - √(β(β - μ - σ^2 / μ))`. -/
noncomputable def revHighPrice (μ σ β : ℝ) : ℝ :=
  β - Real.sqrt (β * (β - μ - σ ^ 2 / μ))

lemma revHighPrice_def (μ σ β : ℝ) :
    revHighPrice μ σ β = β - Real.sqrt (β * (β - μ - σ ^ 2 / μ)) := by rfl

/-! ### Measure-Theoretic Bridge for Worst-Case Expected Revenue -/

private lemma sq_lo {μ σ : ℝ} (hσ : 0 < σ) : (fun x : ℝ ↦ x ^ 2) μ < μ ^ 2 + σ ^ 2 := by
  dsimp only; linarith [sq_pos_of_pos hσ]

private lemma sq_hi {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ2 : σ ^ 2 < μ * (β - μ)) :
    ((μ ^ 2 + σ ^ 2) - (0 : ℝ) ^ 2) / μ < (β ^ 2 - (0 : ℝ) ^ 2) / β := by
  rw [div_lt_div_iff₀ hμ (hμ.trans hμβ)]; nlinarith

/-- Exact closed-form representation of the worst-case expected revenue
`inf_{P ∈ P(μ, σ, β)} REV(p, P)` for every `p > 0`. -/
theorem infRev_varianceAmbiguitySet {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : 0 < p) :
    infRev (varianceAmbiguitySet μ σ β) p = varRevBound μ σ β p := by
  rw [varianceAmbiguitySet_def]
  set S := ambiguitySet μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2)
  have hτ₁_mem := tauOne_mem_Ioo hμ hμβ differentiableOn_sq_Icc.continuousOn
    (sq_lo hσ) (sq_hi hμ hμβ hσ2)
  have hP₀ : twoPointDist μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) 0 ∈ S :=
    twoPointDist_mem_low hμ hμβ strictConvexOn_sq_Icc differentiableOn_sq_Icc.continuousOn
      (sq_lo hσ) (sq_hi hμ hμβ hσ2) ⟨le_rfl, hτ₁_mem.1.le⟩
  have hne : S.Nonempty := ⟨_, hP₀⟩
  by_cases hpβ : p ≤ β
  · rw [infRev_eq_mul_infTail hp.le hne,
      infTail_ambiguitySet hμ hμβ strictConvexOn_sq_Icc differentiableOn_sq_Icc
        (sq_lo hσ) (sq_hi hμ hμβ hσ2) ⟨hp, hpβ⟩,
      infTailFormula_def, tauOne_variance_eq hμ hμβ hσ hσ2, tauTwo_variance_eq hμ hμβ hσ hσ2,
      varRevBound_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hp h).elim]
    split_ifs with hp1 hp2
    · rw [vAlpha_variance_low hμ hμβ hσ hσ2 ⟨hp, hp1⟩, varF1a_def, varRevF1_def]
    · have hp_lt_β : p < β := hp2.trans_lt (varTau2_lt_beta hμ hσ2)
      have hβ : 0 < β := hμ.trans hμβ
      have hbp : 0 < β - p := sub_pos.mpr hp_lt_β
      rw [wBeta_def, threePointDenom_def, varRevF2_def,
        show β * ((0 : ℝ) ^ 2 - p ^ 2) + p * (β ^ 2 - (0 : ℝ) ^ 2) = p * (β * (β - p)) by ring]
      field_simp [hp.ne', hβ.ne', hbp.ne']; ring
    · exact mul_zero p
  · push Not at hpβ
    have hτ₁_lt : varTau1 μ σ β < p := ((varTau1_lt_mu hμβ hσ).trans hμβ).trans hpβ
    have hτ₂_lt : varTau2 μ σ < p := (varTau2_lt_beta hμ hσ2).trans hpβ
    rw [varRevBound_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hp h).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hτ₁_lt h).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hτ₂_lt h).elim, infRev_def]
    refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨P, _, h⟩ ↦ h ▸ rev_nonneg hp.le P)
    have hsupp₀ : (twoPointDist μ (μ ^ 2 + σ ^ 2) β (fun x ↦ x ^ 2) 0) (Icc 0 β)ᶜ = 0 :=
      (mem_ambiguitySet_iff.mp hP₀).2.1
    exact (rev_eq_zero_of_gt_beta hsupp₀ hpβ) ▸
      csInf_le ⟨0, fun _ ⟨P, _, h⟩ ↦ h ▸ rev_nonneg hp.le P⟩ ⟨_, hP₀, rfl⟩

/-! ### Branch Matching and Regime-Wise Unique Maxima -/

/-- Expression of `varRevF2` in terms of `varTau2 μ σ` and `β`. -/
theorem varRevF2_eq_tau2 {μ σ β p : ℝ} (hμ : μ ≠ 0) :
    varRevF2 μ σ β p = (μ / β) * (p * (varTau2 μ σ - p) / (β - p)) := by
  rw [varRevF2_def, varTau2_def, div_mul_div_comm,
    show μ ^ 2 + σ ^ 2 - p * μ = μ * (μ + σ ^ 2 / μ - p) by field_simp]
  ring

/-- Boundary agreement `varRevF1 = varRevF2` at `p = varTau1 μ σ β`. -/
theorem varRevF1_varTau1_eq_varRevF2 {μ σ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ) :
    varRevF1 μ σ (varTau1 μ σ β) = varRevF2 μ σ β (varTau1 μ σ β) := by
  have hβ := hμ.trans hμβ
  have hbm := sub_pos.mpr hμβ
  have hsum : (β - μ) ^ 2 + σ ^ 2 ≠ 0 := by positivity
  set τ₁ := varTau1 μ σ β
  have hbp : β - τ₁ = ((β - μ) ^ 2 + σ ^ 2) / (β - μ) := by
    dsimp [τ₁]; rw [varTau1_def]; field_simp [hbm.ne']; ring
  have hnum2 : μ ^ 2 + σ ^ 2 - τ₁ * μ = β * σ ^ 2 / (β - μ) := by
    dsimp [τ₁]; rw [varTau1_def]; field_simp [hbm.ne']; ring
  have hμp : μ - τ₁ = σ ^ 2 / (β - μ) := by dsimp [τ₁]; rw [varTau1_def]; ring
  rw [varRevF1_def, varRevF2_def, hμp, hnum2, hbp]
  field_simp [hβ.ne', hbm.ne', hσ.ne', hsum]; ring

/-- Agreement of `varRevBound` with `varRevF1` on `Ioc 0 (varTau1 μ σ β)`. -/
theorem varRevBound_eq_regime1 {μ σ β p : ℝ} (hp : p ∈ Ioc 0 (varTau1 μ σ β)) :
    varRevBound μ σ β p = varRevF1 μ σ p := by
  rw [varRevBound_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hp.1 h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hp.2).elim]

/-- Agreement of `varRevBound` with `varRevF2` on `Icc (varTau1 μ σ β) (varTau2 μ σ)`. -/
theorem varRevBound_eq_regime2 {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Icc (varTau1 μ σ β) (varTau2 μ σ)) :
    varRevBound μ σ β p = varRevF2 μ σ β p := by
  rw [varRevBound_def,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ((varTau1_pos hμβ hσ2).trans_le hp.1) h).elim]
  by_cases hle : p ≤ varTau1 μ σ β
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim, le_antisymm hle hp.1,
      varRevF1_varTau1_eq_varRevF2 hμ hμβ hσ]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim, ite_eq_left_iff.mpr fun h ↦ (h hp.2).elim]

private lemma varRevBound_eq_zero_of_gt {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hp : varTau2 μ σ < p) : varRevBound μ σ β p = 0 := by
  have hτ1_lt2 := (varTau1_lt_mu hμβ hσ).trans (mu_lt_varTau2 hμ hσ)
  rw [varRevBound_def,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ((hμ.trans (mu_lt_varTau2 hμ hσ)).trans hp) h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr (hτ1_lt2.trans hp) h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hp h).elim]

/-- `revLowParam μ σ` solves the depressed cubic `u ^ 3 + 3 * u = 2 * μ / σ`. -/
theorem revLowParam_cubic {μ σ : ℝ} :
    (revLowParam μ σ) ^ 3 + 3 * revLowParam μ σ = 2 * μ / σ := by
  refine (cardano_depressed_cubic_unique (a := 3) (b := 2 * μ / σ) (by norm_num) _).mpr ?_
  rw [revLowParam_def, show 2 * μ / σ / 2 = μ / σ by ring,
    show ((3 : ℝ) / 3) ^ 3 = 1 by norm_num]

private lemma revLowParam_mul_eq {μ σ : ℝ} (hσ : 0 < σ) :
    σ * ((revLowParam μ σ) ^ 3 + 3 * revLowParam μ σ) = 2 * μ := by
  rw [revLowParam_cubic, mul_div_cancel₀ _ hσ.ne']

/-- Positivity of `revLowParam μ σ` when `0 < μ` and `0 < σ`. -/
theorem revLowParam_pos {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) : 0 < revLowParam μ σ :=
  lt_of_not_ge fun h ↦ by
    have : (revLowParam μ σ) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (revLowParam μ σ)]
    linarith [revLowParam_cubic (μ := μ) (σ := σ), div_pos (by linarith : 0 < 2 * μ) hσ]

/-- `revLowPrice μ σ` lies in the open interval `(0, μ)` for `0 < μ` and `0 < σ`. -/
theorem revLowPrice_mem_Ioo {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    revLowPrice μ σ ∈ Ioo 0 μ := by
  have hu := revLowParam_pos hμ hσ
  have hμeq := revLowParam_mul_eq (μ := μ) hσ
  rw [mem_Ioo, revLowPrice_def]
  exact ⟨by rw [show μ - σ * revLowParam μ σ =
              σ * ((revLowParam μ σ) ^ 3 + revLowParam μ σ) / 2 by linarith]; positivity,
    by linarith [mul_pos hσ hu]⟩

private lemma hasDerivAt_varRevF1 {μ σ : ℝ} (hσ : 0 < σ) (p : ℝ) :
    HasDerivAt (varRevF1 μ σ)
      ((μ - p) * σ ^ 3 *
        (((μ - p) / σ) ^ 3 + 3 * ((μ - p) / σ) -
          ((revLowParam μ σ) ^ 3 + 3 * revLowParam μ σ)) /
        ((μ - p) ^ 2 + σ ^ 2) ^ 2) p := by
  have hden : (μ - p) ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have hd_sub : HasDerivAt (fun x ↦ μ - x) (0 - 1) p :=
    (hasDerivAt_const p μ).sub (hasDerivAt_id p)
  have hd_sq : HasDerivAt (fun x ↦ (μ - x) ^ 2) ((2 : ℕ) * (μ - p) ^ (2 - 1) * (0 - 1)) p :=
    hd_sub.pow 2
  have hd_num : HasDerivAt (fun x ↦ x * (μ - x) ^ 2)
      (1 * (μ - p) ^ 2 + p * ((2 : ℕ) * (μ - p) ^ (2 - 1) * (0 - 1))) p :=
    (hasDerivAt_id p).mul hd_sq
  have hd_den : HasDerivAt (fun x ↦ (μ - x) ^ 2 + σ ^ 2)
      ((2 : ℕ) * (μ - p) ^ (2 - 1) * (0 - 1) + 0) p :=
    hd_sq.add (hasDerivAt_const p (σ ^ 2))
  have hfn : varRevF1 μ σ = fun x ↦ (x * (μ - x) ^ 2) / ((μ - x) ^ 2 + σ ^ 2) := by
    ext x; rw [varRevF1_def, mul_div_assoc]
  rw [hfn]
  refine (hd_num.div hd_den hden).congr_deriv ?_
  push_cast
  rw [revLowParam_cubic]; field_simp [hσ.ne', hden]; ring

private lemma continuous_varRevF1 {μ σ : ℝ} (hσ : 0 < σ) : Continuous (varRevF1 μ σ) :=
  continuous_iff_continuousAt.mpr fun p ↦ (hasDerivAt_varRevF1 hσ p).continuousAt

private lemma strictMonoOn_varRevF1_left {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    StrictMonoOn (varRevF1 μ σ) (Icc 0 (revLowPrice μ σ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_varRevF1 hσ).continuousOn ?_
  rw [interior_Icc]
  intro p hp
  rw [(hasDerivAt_varRevF1 hσ p).deriv]
  have hpμ : p < μ := hp.2.trans (revLowPrice_mem_Ioo hμ hσ).2
  have hμp := sub_pos.mpr hpμ
  have hx : revLowParam μ σ < (μ - p) / σ :=
    (lt_div_iff₀ hσ).mpr (by linarith [hp.2, revLowPrice_def μ σ])
  have hcub := sub_pos.mpr (strictMono_cubic3 hx)
  positivity

private lemma strictAntiOn_varRevF1_right {μ σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (varRevF1 μ σ) (Icc (revLowPrice μ σ) μ) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_varRevF1 hσ).continuousOn ?_
  rw [interior_Icc]
  intro p hp
  rw [(hasDerivAt_varRevF1 hσ p).deriv]
  have hμp := sub_pos.mpr hp.2
  have hx : (μ - p) / σ < revLowParam μ σ :=
    (div_lt_iff₀ hσ).mpr (by linarith [hp.1, revLowPrice_def μ σ])
  have hcub := sub_neg.mpr (strictMono_cubic3 hx)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hcub) (by positivity)

/-- On `(0, μ)`, `varRevF1 μ σ` attains its strict unique global maximum at `revLowPrice μ σ`. -/
theorem revLowPrice_isUniqueMax_regime1 {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    IsMaxOn (varRevF1 μ σ) (Ioo 0 μ) (revLowPrice μ σ) ∧
      ∀ p ∈ Ioo 0 μ, p ≠ revLowPrice μ σ →
        varRevF1 μ σ p < varRevF1 μ σ (revLowPrice μ σ) :=
  uniqueMax_of_strict fun _ hp hne ↦
    have hmem := revLowPrice_mem_Ioo hμ hσ
    hne.lt_or_gt.elim
      (fun hlt ↦ strictMonoOn_varRevF1_left hμ hσ ⟨hp.1.le, hlt.le⟩ ⟨hmem.1.le, le_rfl⟩ hlt)
      (fun hgt ↦ strictAntiOn_varRevF1_right hσ ⟨le_rfl, hmem.2.le⟩ ⟨hgt.le, hp.2.le⟩ hgt)

private lemma revHighPrice_eq_tau2 (μ σ β : ℝ) :
    revHighPrice μ σ β = β - Real.sqrt (β * (β - varTau2 μ σ)) := by
  rw [revHighPrice_def, varTau2_def]; ring_nf

/-- `revHighPrice μ σ β` lies in `(0, varTau2 μ σ)` whenever `0 < μ`, `0 < σ`, and
`σ ^ 2 < μ * (β - μ)`. -/
theorem revHighPrice_mem_Ioo {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) : revHighPrice μ σ β ∈ Ioo 0 (varTau2 μ σ) := by
  have hτ₂ := hμ.trans (mu_lt_varTau2 hμ hσ)
  have hτ₂β := varTau2_lt_beta hμ hσ2
  have hβ := hτ₂.trans hτ₂β
  rw [revHighPrice_eq_tau2, mem_Ioo]
  refine ⟨sub_pos.mpr ?_, ?_⟩
  · exact (Real.sqrt_lt' hβ).mpr (by nlinarith)
  · linarith [(Real.lt_sqrt (sub_pos.mpr hτ₂β).le).mpr (by nlinarith : (β - varTau2 μ σ) ^ 2 <
      β * (β - varTau2 μ σ))]

private lemma varRevF2_sub_eq {μ σ β p₁ p₂ : ℝ} (hμ : 0 < μ) (hp₁ : p₁ < β) (hp₂ : p₂ < β) :
    varRevF2 μ σ β p₂ - varRevF2 μ σ β p₁ =
      (μ / β) * (p₂ - p₁) * ((β - p₁) * (β - p₂) - β * (β - varTau2 μ σ)) /
        ((β - p₁) * (β - p₂)) := by
  have hbp₁ := (sub_pos.mpr hp₁).ne'
  have hbp₂ := (sub_pos.mpr hp₂).ne'
  rw [varRevF2_eq_tau2 hμ.ne', varRevF2_eq_tau2 hμ.ne']
  field_simp [hbp₁, hbp₂]; ring

private lemma strictMonoOn_varRevF2_left {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    StrictMonoOn (varRevF2 μ σ β) (Icc 0 (revHighPrice μ σ β)) := by
  have hτ₂ := hμ.trans (mu_lt_varTau2 hμ hσ)
  have hτ₂β := varTau2_lt_beta hμ hσ2
  have hβ := hτ₂.trans hτ₂β
  have hph_lt := (revHighPrice_mem_Ioo hμ hσ hσ2).2.trans hτ₂β
  set r := Real.sqrt (β * (β - varTau2 μ σ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hβ (sub_pos.mpr hτ₂β))
  have hr_sq : r ^ 2 = β * (β - varTau2 μ σ) := Real.sq_sqrt (mul_pos hβ (sub_pos.mpr hτ₂β)).le
  intro p₁ hp₁ p₂ hp₂ hlt
  have h1 : r < β - p₁ := by linarith [hlt, hp₂.2, revHighPrice_eq_tau2 μ σ β]
  have h2 : r ≤ β - p₂ := by linarith [hp₂.2, revHighPrice_eq_tau2 μ σ β]
  rw [← sub_pos, varRevF2_sub_eq hμ (hlt.trans (hp₂.2.trans_lt hph_lt)) (hp₂.2.trans_lt hph_lt)]
  have hprod : β * (β - varTau2 μ σ) < (β - p₁) * (β - p₂) := by nlinarith
  have hbp₁ := sub_pos.mpr (hlt.trans (hp₂.2.trans_lt hph_lt))
  have hbp₂ := sub_pos.mpr (hp₂.2.trans_lt hph_lt)
  have hd := sub_pos.mpr hlt
  have hdiff := sub_pos.mpr hprod
  positivity

private lemma strictAntiOn_varRevF2_right {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    StrictAntiOn (varRevF2 μ σ β) (Icc (revHighPrice μ σ β) (varTau2 μ σ)) := by
  have hτ₂ := hμ.trans (mu_lt_varTau2 hμ hσ)
  have hτ₂β := varTau2_lt_beta hμ hσ2
  have hβ := hτ₂.trans hτ₂β
  set r := Real.sqrt (β * (β - varTau2 μ σ))
  have hr_sq : r ^ 2 = β * (β - varTau2 μ σ) := Real.sq_sqrt (mul_pos hβ (sub_pos.mpr hτ₂β)).le
  intro p₁ hp₁ p₂ hp₂ hlt
  have hbp₂ : 0 < β - p₂ := sub_pos.mpr (hp₂.2.trans_lt hτ₂β)
  have hbp₁ : 0 < β - p₁ := by linarith
  have h1 : β - p₁ ≤ r := by linarith [hp₁.1, revHighPrice_eq_tau2 μ σ β]
  have h2 : β - p₂ < r := by linarith [hlt, hp₁.1, revHighPrice_eq_tau2 μ σ β]
  rw [← sub_neg, varRevF2_sub_eq hμ (sub_pos.mp hbp₁) (hp₂.2.trans_lt hτ₂β)]
  have hprod : (β - p₁) * (β - p₂) < β * (β - varTau2 μ σ) := by nlinarith
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (div_pos hμ hβ) (sub_pos.mpr hlt)) (sub_neg.mpr hprod))
    (mul_pos hbp₁ hbp₂)

private lemma revHighPrice_isUniqueMax_regime2_Ioc {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    IsMaxOn (varRevF2 μ σ β) (Ioc 0 (varTau2 μ σ)) (revHighPrice μ σ β) ∧
      ∀ p ∈ Ioc 0 (varTau2 μ σ), p ≠ revHighPrice μ σ β →
        varRevF2 μ σ β p < varRevF2 μ σ β (revHighPrice μ σ β) :=
  uniqueMax_of_strict fun _ hp hne ↦
    have hmem := revHighPrice_mem_Ioo hμ hσ hσ2
    hne.lt_or_gt.elim
      (fun hlt ↦ strictMonoOn_varRevF2_left hμ hσ hσ2 ⟨hp.1.le, hlt.le⟩ ⟨hmem.1.le, le_rfl⟩ hlt)
      (fun hgt ↦ strictAntiOn_varRevF2_right hμ hσ hσ2 ⟨le_rfl, hmem.2.le⟩ ⟨hgt.le, hp.2⟩ hgt)

/-- On `(0, varTau2 μ σ)`, `varRevF2 μ σ β` attains its strict unique global maximum at
`revHighPrice μ σ β`. -/
theorem revHighPrice_isUniqueMax_regime2 {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    IsMaxOn (varRevF2 μ σ β) (Ioo 0 (varTau2 μ σ)) (revHighPrice μ σ β) ∧
      ∀ p ∈ Ioo 0 (varTau2 μ σ), p ≠ revHighPrice μ σ β →
        varRevF2 μ σ β p < varRevF2 μ σ β (revHighPrice μ σ β) :=
  have hIoc := revHighPrice_isUniqueMax_regime2_Ioc hμ hσ hσ2
  ⟨fun _ hp ↦ hIoc.1 ⟨hp.1, hp.2.le⟩, fun p hp hne ↦ hIoc.2 p ⟨hp.1, hp.2.le⟩ hne⟩

/-! ### Regime Optima, Unique Threshold `δ^*`, and Global Maximin Revenue Price -/

/-- Unconstrained low-regime maximum worst-case revenue `varRevF1 μ σ (revLowPrice μ σ)`. -/
noncomputable def revRegime1Max (μ σ : ℝ) : ℝ :=
  varRevF1 μ σ (revLowPrice μ σ)

lemma revRegime1Max_def (μ σ : ℝ) :
    revRegime1Max μ σ = varRevF1 μ σ (revLowPrice μ σ) := by rfl

/-- Unconstrained high-regime maximum worst-case revenue `varRevF2 μ σ β (revHighPrice μ σ β)`. -/
noncomputable def revRegime2Max (μ σ β : ℝ) : ℝ :=
  varRevF2 μ σ β (revHighPrice μ σ β)

lemma revRegime2Max_def (μ σ β : ℝ) :
    revRegime2Max μ σ β = varRevF2 μ σ β (revHighPrice μ σ β) := by rfl

/-- Closed form `revRegime1Max μ σ = μ * u ^ 2 / (u ^ 2 + 3)` where `u = revLowParam μ σ`. -/
theorem revRegime1Max_eq_param {μ σ : ℝ} (hσ : 0 < σ) :
    revRegime1Max μ σ = μ * (revLowParam μ σ) ^ 2 / ((revLowParam μ σ) ^ 2 + 3) := by
  set u := revLowParam μ σ
  have hμeq : 2 * μ = σ * (u ^ 3 + 3 * u) := (revLowParam_mul_eq hσ).symm
  have hd1 : (σ * u) ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have hd2 : u ^ 2 + 3 ≠ 0 := by positivity
  have hd3 : u ^ 2 + 1 ≠ 0 := by positivity
  have hfrac : (σ * u) ^ 2 / ((σ * u) ^ 2 + σ ^ 2) = u ^ 2 / (u ^ 2 + 1) := by
    field_simp [hd1, hd3]
  rw [revRegime1Max_def, varRevF1_def, revLowPrice_def,
    show μ - (μ - σ * u) = σ * u by ring, hfrac]
  field_simp [hd2, hd3]
  linear_combination u ^ 2 * hμeq

/-- Closed form `revRegime2Max μ σ β = (μ / β) * (√β - √(β - τ₂)) ^ 2`. -/
theorem revRegime2Max_eq_sqrt {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) :
    revRegime2Max μ σ β = (μ / β) * (Real.sqrt β - Real.sqrt (β - varTau2 μ σ)) ^ 2 := by
  have hτ₂ := hμ.trans (mu_lt_varTau2 hμ hσ)
  have hτ₂β := varTau2_lt_beta hμ hσ2
  have hβ := hτ₂.trans hτ₂β
  have hbτ := sub_pos.mpr hτ₂β
  set r := Real.sqrt (β * (β - varTau2 μ σ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hβ hbτ)
  have hr_sq : r ^ 2 = β * (β - varTau2 μ σ) := Real.sq_sqrt (mul_pos hβ hbτ).le
  have hr_split : r = Real.sqrt β * Real.sqrt (β - varTau2 μ σ) := Real.sqrt_mul hβ.le _
  have hsq_exp : (Real.sqrt β - Real.sqrt (β - varTau2 μ σ)) ^ 2 =
      2 * β - varTau2 μ σ - 2 * r := by
    rw [sub_sq, Real.sq_sqrt hβ.le, Real.sq_sqrt hbτ.le, mul_assoc 2, ← hr_split]; ring
  rw [revRegime2Max_def, varRevF2_eq_tau2 hμ.ne', revHighPrice_eq_tau2,
    show β - (β - r) = r by ring, hsq_exp]
  congr 1
  rw [div_eq_iff hr_pos.ne']
  linear_combination hr_sq

private lemma strictAntiOn_revLowParam {μ : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (revLowParam μ) (Ioi 0) := fun σ₁ hσ₁ _ _ hlt ↦ lt_of_not_ge fun h ↦ by
  have hcub := strictMono_cubic3.monotone h
  rw [revLowParam_cubic, revLowParam_cubic] at hcub
  linarith [div_lt_div_of_pos_left (by linarith : 0 < 2 * μ) hσ₁ hlt]

/-- `revRegime1Max μ` is strictly decreasing on `(0, √(μ(β - μ)))`. -/
theorem strictAntiOn_revRegime1Max {μ β : ℝ} (hμ : 0 < μ) :
    StrictAntiOn (revRegime1Max μ) (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
  fun σ₁ hσ₁ σ₂ hσ₂ hlt ↦ by
    rw [revRegime1Max_eq_param hσ₁.1, revRegime1Max_eq_param hσ₂.1]
    have hu₂ := revLowParam_pos hμ hσ₂.1
    have hult := strictAntiOn_revLowParam hμ hσ₁.1 hσ₂.1 hlt
    have hsq : (revLowParam μ σ₂) ^ 2 < (revLowParam μ σ₁) ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_pos hμ (sub_pos.mpr hsq),
      show μ * (revLowParam μ σ₁) ^ 2 * ((revLowParam μ σ₂) ^ 2 + 3) -
        μ * (revLowParam μ σ₂) ^ 2 * ((revLowParam μ σ₁) ^ 2 + 3) =
          3 * (μ * ((revLowParam μ σ₁) ^ 2 - (revLowParam μ σ₂) ^ 2)) by ring]

/-- `revRegime2Max μ · β` is strictly increasing on `(0, √(μ(β - μ)))`. -/
theorem strictMonoOn_revRegime2Max {μ β : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun σ ↦ revRegime2Max μ σ β) (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
  fun σ₁ hσ₁ σ₂ hσ₂ hlt ↦ by
    dsimp only
    have hσ₁2 := sq_lt_of_mem_Ioo_sqrt hσ₁
    have hσ₂2 := sq_lt_of_mem_Ioo_sqrt hσ₂
    rw [revRegime2Max_eq_sqrt hμ hσ₁.1 hσ₁2, revRegime2Max_eq_sqrt hμ hσ₂.1 hσ₂2]
    have hτ₂β := varTau2_lt_beta hμ hσ₂2
    have hβ := (hμ.trans (mu_lt_varTau2 hμ hσ₁.1)).trans (varTau2_lt_beta hμ hσ₁2)
    have hτ_lt : varTau2 μ σ₁ < varTau2 μ σ₂ := by
      rw [varTau2_def, varTau2_def]
      linarith [div_lt_div_of_pos_right (show σ₁ ^ 2 < σ₂ ^ 2 by nlinarith [hσ₁.1]) hμ]
    have hsqrt_lt : Real.sqrt (β - varTau2 μ σ₂) < Real.sqrt (β - varTau2 μ σ₁) :=
      Real.sqrt_lt_sqrt (sub_pos.mpr hτ₂β).le (by linarith)
    have hpos₁ : 0 < Real.sqrt β - Real.sqrt (β - varTau2 μ σ₁) :=
      sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith)
        (by linarith [hμ.trans (mu_lt_varTau2 hμ hσ₁.1)]))
    exact mul_lt_mul_of_pos_left (by nlinarith) (div_pos hμ hβ)

private lemma strictMonoOn_revRegimeGap {μ β : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun σ ↦ revRegime2Max μ σ β - revRegime1Max μ σ)
      (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
  strictMonoOn_sub_anti (strictMonoOn_revRegime2Max hμ) (strictAntiOn_revRegime1Max hμ)

private lemma continuousOn_revLowParam {μ : ℝ} : ContinuousOn (revLowParam μ) (Ioi 0) :=
  have hq : ContinuousOn (fun σ : ℝ ↦ μ / σ) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun _ hσ ↦ hσ.ne'
  have hrad := Real.continuous_sqrt.comp_continuousOn
    ((continuousOn_const (c := (1 : ℝ))).add (hq.pow 2))
  (continuous_realCbrt.comp_continuousOn (hq.add hrad)).add
    (continuous_realCbrt.comp_continuousOn (hq.sub hrad))

/-- `revRegime1Max μ` is continuous on `(0, √(μ(β - μ)))`. -/
theorem continuousOn_revRegime1Max {μ β : ℝ} :
    ContinuousOn (revRegime1Max μ) (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
  have hu : ContinuousOn (revLowParam μ) (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
    continuousOn_revLowParam.mono fun _ h ↦ h.1
  have hden : ContinuousOn (fun σ ↦ (revLowParam μ σ) ^ 2 + 3)
      (Ioo 0 (Real.sqrt (μ * (β - μ)))) := (hu.pow 2).add continuousOn_const
  (((continuousOn_const.mul (hu.pow 2)).div hden fun _ _ ↦ by positivity)).congr
    fun _ hσ ↦ revRegime1Max_eq_param hσ.1

/-- `revRegime2Max μ · β` is continuous on `(0, √(μ(β - μ)))`. -/
theorem continuousOn_revRegime2Max {μ β : ℝ} (hμ : 0 < μ) :
    ContinuousOn (fun σ ↦ revRegime2Max μ σ β) (Ioo 0 (Real.sqrt (μ * (β - μ)))) := by
  have hτ₂ : Continuous (fun σ : ℝ ↦ varTau2 μ σ) := by
    simp_rw [varTau2_def]
    exact continuous_const.add ((continuous_pow 2).div_const μ)
  have hc : Continuous (fun σ : ℝ ↦
      (μ / β) * (Real.sqrt β - Real.sqrt (β - varTau2 μ σ)) ^ 2) :=
    continuous_const.mul ((continuous_const.sub
      (Real.continuous_sqrt.comp (continuous_const.sub hτ₂))).pow 2)
  exact hc.continuousOn.congr fun σ hσ ↦
    revRegime2Max_eq_sqrt hμ hσ.1 (sq_lt_of_mem_Ioo_sqrt hσ)

/-- For sufficiently small `σ ∈ (0, √(μ(β - μ)))`, `revRegime2Max μ σ β < revRegime1Max μ σ`. -/
theorem exists_revRegime2Max_lt_revRegime1Max {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    ∃ σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))), revRegime2Max μ σ β < revRegime1Max μ σ := by
  have hβ := hμ.trans hμβ
  have hbm := sub_pos.mpr hμβ
  set σmax := Real.sqrt (μ * (β - μ))
  have hσmax := Real.sqrt_pos.mpr (mul_pos hμ hbm)
  set m₀ := (μ / β) * (Real.sqrt β - Real.sqrt ((β - μ) / 2)) ^ 2
  have hr_pos : 0 < Real.sqrt ((β - μ) / 2) := Real.sqrt_pos.mpr (half_pos hbm)
  have hr_lt : Real.sqrt ((β - μ) / 2) < Real.sqrt β :=
    Real.sqrt_lt_sqrt (half_pos hbm).le (by linarith)
  have hm₀_nonneg : 0 ≤ m₀ := by dsimp [m₀]; positivity
  have hm₀_lt_μ : m₀ < μ := by
    have hsq_lt : (Real.sqrt β - Real.sqrt ((β - μ) / 2)) ^ 2 < β := by
      have : (Real.sqrt β - Real.sqrt ((β - μ) / 2)) ^ 2 < (Real.sqrt β) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt hβ.le] at this
    dsimp [m₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ hβ]; nlinarith
  set T := 1 + 3 * m₀ / (μ - m₀)
  have hdiv_nn : 0 ≤ 3 * m₀ / (μ - m₀) := div_nonneg (by positivity) (sub_pos.mpr hm₀_lt_μ).le
  have hT_gt : 1 ≤ T := by dsimp [T]; linarith
  set σ := min (σmax / 2) (2 * μ / (T ^ 3 + 3 * T))
  have hσ_pos : 0 < σ := lt_min (half_pos hσmax) (div_pos (by positivity) (by positivity))
  have hσ_lt : σ < σmax := (min_le_left _ _).trans_lt (half_lt_self hσmax)
  have hσ2_half : σ ^ 2 ≤ μ * (β - μ) / 2 := by
    nlinarith [min_le_left (σmax / 2) (2 * μ / (T ^ 3 + 3 * T)),
      Real.sq_sqrt (mul_pos hμ hbm).le, mul_pos hμ hbm]
  have hσ2 : σ ^ 2 < μ * (β - μ) := hσ2_half.trans_lt (by linarith [mul_pos hμ hbm])
  have hM2_le : revRegime2Max μ σ β ≤ m₀ := by
    rw [revRegime2Max_eq_sqrt hμ hσ_pos hσ2]
    have hτ_le : varTau2 μ σ ≤ (μ + β) / 2 := by
      rw [varTau2_def]; linarith [(div_le_iff₀ hμ).mpr (by linarith : σ ^ 2 ≤ (β - μ) / 2 * μ)]
    have hsqrt_ge : Real.sqrt ((β - μ) / 2) ≤ Real.sqrt (β - varTau2 μ σ) :=
      Real.sqrt_le_sqrt (by linarith)
    have hpos : 0 ≤ Real.sqrt β - Real.sqrt (β - varTau2 μ σ) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [hμ.trans (mu_lt_varTau2 hμ hσ_pos)]))
    dsimp [m₀]; exact mul_le_mul_of_nonneg_left (by nlinarith) (div_pos hμ hβ).le
  have hcub_ge : T ^ 3 + 3 * T ≤ (revLowParam μ σ) ^ 3 + 3 * revLowParam μ σ := by
    rw [revLowParam_cubic, le_div_iff₀ hσ_pos]
    linarith [(le_div_iff₀ (by positivity : 0 < T ^ 3 + 3 * T)).mp
      (min_le_right (σmax / 2) (2 * μ / (T ^ 3 + 3 * T)))]
  have hu_gt : T ≤ revLowParam μ σ := by
    by_contra hlt; push Not at hlt
    exact not_lt.mpr hcub_ge (strictMono_cubic3 hlt)
  have hM1_gt : m₀ < revRegime1Max μ σ := by
    rw [revRegime1Max_eq_param hσ_pos, lt_div_iff₀ (by positivity)]
    have hT2 : 3 * m₀ / (μ - m₀) < (revLowParam μ σ) ^ 2 := by
      have : 3 * m₀ / (μ - m₀) < T := by dsimp [T]; linarith
      nlinarith
    linarith [(div_lt_iff₀ (sub_pos.mpr hm₀_lt_μ)).mp hT2]
  exact ⟨σ, ⟨hσ_pos, hσ_lt⟩, hM2_le.trans_lt hM1_gt⟩

/-- For `σ ∈ (0, √(μ(β - μ)))` close to the upper bound,
`revRegime1Max μ σ < revRegime2Max μ σ β`. -/
theorem exists_revRegime1Max_lt_revRegime2Max {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    ∃ σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))), revRegime1Max μ σ < revRegime2Max μ σ β := by
  have hβ := hμ.trans hμβ
  have hbm := sub_pos.mpr hμβ
  set σmax := Real.sqrt (μ * (β - μ))
  have hσmax := Real.sqrt_pos.mpr (mul_pos hμ hbm)
  set σmid := σmax / 2
  have hσmid_pos := half_pos hσmax
  set m := revRegime1Max μ σmid
  have hm_lt_μ : m < μ := by
    rw [show m = _ from revRegime1Max_eq_param hσmid_pos, div_lt_iff₀ (by positivity)]
    linarith
  have hgap : 0 < μ - m := sub_pos.mpr hm_lt_μ
  set ε := min ((β - μ) / 2) (β * (μ - m) ^ 2 / (8 * μ ^ 2))
  have hε_pos : 0 < ε := lt_min (half_pos hbm) (by positivity)
  have hε_le1 : ε ≤ (β - μ) / 2 := min_le_left _ _
  have hε_le2 : ε ≤ β * (μ - m) ^ 2 / (8 * μ ^ 2) := min_le_right _ _
  set σ := Real.sqrt (μ * (β - μ - ε))
  have hσ_sq : σ ^ 2 = μ * (β - μ - ε) := Real.sq_sqrt (mul_pos hμ (by linarith)).le
  have hσ_pos := Real.sqrt_pos.mpr (mul_pos hμ (by linarith : 0 < β - μ - ε))
  have hσ2 : σ ^ 2 < μ * (β - μ) := by rw [hσ_sq]; nlinarith
  have hσ_mem : σ ∈ Ioo 0 σmax := ⟨hσ_pos, Real.lt_sqrt_of_sq_lt hσ2⟩
  have hσmid_lt : σmid < σ := by
    have hsq := Real.sq_sqrt (mul_pos hμ hbm).le
    have : σmid ^ 2 < σ ^ 2 := by rw [hσ_sq]; dsimp [σmid]; nlinarith
    nlinarith
  have hτ₂ : varTau2 μ σ = β - ε := by rw [varTau2_def, hσ_sq]; field_simp [hμ.ne']; ring
  have hM2_gt : m < revRegime2Max μ σ β := by
    rw [revRegime2Max_eq_sqrt hμ hσ_pos hσ2, hτ₂, show β - (β - ε) = ε by ring]
    have hrε_lt : 2 * Real.sqrt β * Real.sqrt ε < β * (μ - m) / μ := by
      have hsq_lt : (2 * Real.sqrt β * Real.sqrt ε) ^ 2 < (β * (μ - m) / μ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt hε_pos.le, div_pow]
        have h1 := (le_div_iff₀ (by positivity : 0 < 8 * μ ^ 2)).mp hε_le2
        exact (lt_div_iff₀ (sq_pos_of_pos hμ)).mpr
          (by nlinarith [mul_pos hβ (sq_pos_of_pos hgap)])
      have hrhs_pos : 0 < β * (μ - m) / μ := by positivity
      nlinarith [Real.sqrt_pos.mpr hβ, Real.sqrt_pos.mpr hε_pos]
    have hsq_ge : β - 2 * Real.sqrt β * Real.sqrt ε < (Real.sqrt β - Real.sqrt ε) ^ 2 := by
      rw [sub_sq, Real.sq_sqrt hβ.le, Real.sq_sqrt hε_pos.le]; linarith
    have hgt : β * m / μ < (Real.sqrt β - Real.sqrt ε) ^ 2 := by
      have : β - β * (μ - m) / μ = β * m / μ := by field_simp [hμ.ne']; ring
      linarith
    have := mul_lt_mul_of_pos_left hgt (div_pos hμ hβ)
    rwa [show (μ / β) * (β * m / μ) = m by field_simp [hμ.ne', hβ.ne']] at this
  exact ⟨σ, hσ_mem,
    (strictAntiOn_revRegime1Max hμ ⟨hσmid_pos, half_lt_self hσmax⟩ hσ_mem hσmid_lt).trans hM2_gt⟩

/-- Unique dispersion threshold `δ^* ∈ (0, √(μ(β - μ)))` equating the two regime maxima of
worst-case expected revenue. -/
noncomputable def revThreshold (μ β : ℝ) : ℝ :=
  Classical.epsilon (fun δ ↦
    δ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) ∧ revRegime1Max μ δ = revRegime2Max μ δ β)

lemma revThreshold_def (μ β : ℝ) :
    revThreshold μ β =
      Classical.epsilon (fun δ ↦
        δ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) ∧ revRegime1Max μ δ = revRegime2Max μ δ β) := by rfl

private lemma exists_revThreshold {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    ∃ δ, δ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) ∧ revRegime1Max μ δ = revRegime2Max μ δ β := by
  obtain ⟨σ₁, hσ₁, hlt₁⟩ := exists_revRegime2Max_lt_revRegime1Max hμ hμβ
  obtain ⟨σ₂, hσ₂, hlt₂⟩ := exists_revRegime1Max_lt_revRegime2Max hμ hμβ
  have hσ₁₂ : σ₁ < σ₂ := by
    by_contra hge; push Not at hge
    linarith [(strictMonoOn_revRegimeGap (β := β) hμ).monotoneOn hσ₂ hσ₁ hge]
  have hsub : Icc σ₁ σ₂ ⊆ Ioo 0 (Real.sqrt (μ * (β - μ))) := fun _ h ↦
    ⟨hσ₁.1.trans_le h.1, h.2.trans_lt hσ₂.2⟩
  have hg_cont : ContinuousOn (fun σ ↦ revRegime2Max μ σ β - revRegime1Max μ σ) (Icc σ₁ σ₂) :=
    ((continuousOn_revRegime2Max (β := β) hμ).sub continuousOn_revRegime1Max).mono hsub
  obtain ⟨δ, hδ_Icc, hδ_eq⟩ := intermediate_value_Icc hσ₁₂.le hg_cont
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
  exact ⟨δ, hsub hδ_Icc, (sub_eq_zero.mp hδ_eq).symm⟩

/-- `revThreshold μ β` belongs to the open interval `(0, √(μ(β - μ)))`. -/
theorem revThreshold_mem_Ioo {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    revThreshold μ β ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) :=
  (Classical.epsilon_spec (exists_revThreshold hμ hμβ)).1

/-- At `δ^* = revThreshold μ β`, the two unconstrained revenue regime maxima are equal. -/
theorem revThreshold_eq {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    revRegime1Max μ (revThreshold μ β) = revRegime2Max μ (revThreshold μ β) β :=
  (Classical.epsilon_spec (exists_revThreshold hμ hμβ)).2

/-- `revThreshold μ β` is the unique point in `(0, √(μ(β - μ)))` where the two revenue regime
maxima coincide. -/
theorem revThreshold_unique {μ β δ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hδ : δ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))))
    (heq : revRegime1Max μ δ = revRegime2Max μ δ β) : δ = revThreshold μ β :=
  (strictMonoOn_revRegimeGap (β := β) hμ).injOn hδ (revThreshold_mem_Ioo hμ hμβ)
    (by rw [heq, revThreshold_eq hμ hμβ, sub_self, sub_self])

private lemma revRegime2Max_lt_of_lt_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ)))) (hlt : σ < revThreshold μ β) :
    revRegime2Max μ σ β < revRegime1Max μ σ := by
  have h := strictMonoOn_revRegimeGap (β := β) hμ hσ (revThreshold_mem_Ioo hμ hμβ) hlt
  dsimp only at h; rw [revThreshold_eq hμ hμβ] at h; linarith

private lemma revRegime1Max_lt_of_gt_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ)))) (hgt : revThreshold μ β < σ) :
    revRegime1Max μ σ < revRegime2Max μ σ β := by
  have h := strictMonoOn_revRegimeGap (β := β) hμ (revThreshold_mem_Ioo hμ hμβ) hσ hgt
  dsimp only at h; rw [revThreshold_eq hμ hμβ] at h; linarith

/-- For every `0 < σ ≤ revThreshold μ β`, `revLowPrice μ σ ≤ varTau1 μ σ β`. -/
theorem revLowPrice_le_varTau1_of_le_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hle : σ ≤ revThreshold μ β) : revLowPrice μ σ ≤ varTau1 μ σ β := by
  have hbm := sub_pos.mpr hμβ
  set σmax := Real.sqrt (μ * (β - μ))
  have hσmax := Real.sqrt_pos.mpr (mul_pos hμ hbm)
  have hσmax_sq : σmax ^ 2 = μ * (β - μ) := Real.sq_sqrt (mul_pos hμ hbm).le
  let g₁ : ℝ → ℝ := fun s ↦ s / (β - μ) - revLowParam μ s
  have hg₁_mono : StrictMonoOn g₁ (Ioi 0) := strictMonoOn_sub_anti
    (fun _ _ _ _ h ↦ div_lt_div_of_pos_right h hbm) (strictAntiOn_revLowParam hμ)
  have hg₁_cont : ContinuousOn g₁ (Ioi 0) :=
    (continuousOn_id.div_const (β - μ)).sub continuousOn_revLowParam
  set σa := min (σmax / 2) (min (β - μ) (μ / 3))
  have hσa_pos : 0 < σa := lt_min (half_pos hσmax) (lt_min hbm (by positivity))
  have hσa_lt : σa < σmax := (min_le_left _ _).trans_lt (half_lt_self hσmax)
  have hg₁_a : g₁ σa < 0 := sub_neg.mpr <| lt_of_not_ge fun h ↦ by
    have hq_le1 : σa / (β - μ) ≤ 1 :=
      (div_le_one hbm).mpr ((min_le_right _ _).trans (min_le_left _ _))
    have hcub := strictMono_cubic3.monotone h
    rw [revLowParam_cubic] at hcub
    have h1 : (σa / (β - μ)) ^ 3 + 3 * (σa / (β - μ)) ≤ 4 := by
      linarith [pow_le_one₀ (n := 3) (div_nonneg hσa_pos.le hbm.le) hq_le1]
    have h2 : 4 < 2 * μ / σa := (lt_div_iff₀ hσa_pos).mpr
      (by linarith [(min_le_right (σmax / 2) _).trans (min_le_right (β - μ) (μ / 3))])
    linarith
  have hg₁_max : 0 < g₁ σmax := sub_pos.mpr <| by
    have hpl_pos := (revLowPrice_mem_Ioo hμ hσmax).1
    rw [revLowPrice_def] at hpl_pos
    have hdiv : σmax * (σmax / (β - μ)) = μ := by field_simp [hbm.ne']; nlinarith [hσmax_sq]
    exact lt_of_mul_lt_mul_left (by linarith :
      σmax * revLowParam μ σmax < σmax * (σmax / (β - μ))) hσmax.le
  obtain ⟨σ₁, hσ₁_Icc, hσ₁_eq⟩ := intermediate_value_Icc hσa_lt.le
    (hg₁_cont.mono fun _ hs ↦ hσa_pos.trans_le hs.1) ⟨hg₁_a.le, hg₁_max.le⟩
  have hσ₁_pos := hσa_pos.trans_le hσ₁_Icc.1
  have hσ₁_mem : σ₁ ∈ Ioo 0 σmax :=
    ⟨hσ₁_pos, lt_of_le_of_ne hσ₁_Icc.2 fun h ↦ by linarith [h ▸ hσ₁_eq]⟩
  have hσ₁2 := sq_lt_of_mem_Ioo_sqrt hσ₁_mem
  have hpl_eq_τ1 : revLowPrice μ σ₁ = varTau1 μ σ₁ β := by
    rw [revLowPrice_def, varTau1_def, (sub_eq_zero.mp hσ₁_eq).symm]; ring
  have hM1_le_M2 : revRegime1Max μ σ₁ ≤ revRegime2Max μ σ₁ β := by
    rw [revRegime1Max_def, hpl_eq_τ1, varRevF1_varTau1_eq_varRevF2 hμ hμβ hσ₁_pos]
    exact (revHighPrice_isUniqueMax_regime2 hμ hσ₁_pos hσ₁2).1
      ⟨varTau1_pos hμβ hσ₁2, (varTau1_lt_mu hμβ hσ₁_pos).trans (mu_lt_varTau2 hμ hσ₁_pos)⟩
  have hth_le : revThreshold μ β ≤ σ₁ := by
    by_contra hlt; push Not at hlt
    linarith [revRegime2Max_lt_of_lt_threshold hμ hμβ hσ₁_mem hlt]
  have hg₁_le : g₁ σ ≤ 0 := hσ₁_eq ▸ hg₁_mono.monotoneOn hσ hσ₁_pos (hle.trans hth_le)
  rw [revLowPrice_def, varTau1_def]
  linarith [mul_le_mul_of_nonneg_left (sub_nonpos.mp hg₁_le) hσ.le,
    show σ * (σ / (β - μ)) = σ ^ 2 / (β - μ) by ring]

private lemma strictMonoOn_revHighPrice {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    StrictMonoOn (fun σ ↦ revHighPrice μ σ β) (Ioo 0 (Real.sqrt (μ * (β - μ)))) :=
  fun σ₁ hσ₁ σ₂ hσ₂ hlt ↦ by
    dsimp only
    have hβ := hμ.trans hμβ
    have hσ₂2 := sq_lt_of_mem_Ioo_sqrt hσ₂
    have hτ₂β := varTau2_lt_beta hμ hσ₂2
    rw [revHighPrice_eq_tau2, revHighPrice_eq_tau2]
    have hτ_lt : varTau2 μ σ₁ < varTau2 μ σ₂ := by
      rw [varTau2_def, varTau2_def]
      linarith [div_lt_div_of_pos_right (show σ₁ ^ 2 < σ₂ ^ 2 by nlinarith [hσ₁.1]) hμ]
    exact sub_lt_sub_left
      (Real.sqrt_lt_sqrt (mul_pos hβ (sub_pos.mpr hτ₂β)).le
        (mul_lt_mul_of_pos_left (by linarith) hβ)) β

/-- For every `revThreshold μ β ≤ σ < √(μ(β - μ))`, `varTau1 μ σ β ≤ revHighPrice μ σ β`. -/
theorem varTau1_le_revHighPrice_of_ge_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hge : revThreshold μ β ≤ σ) (hlt : σ < Real.sqrt (μ * (β - μ))) :
    varTau1 μ σ β ≤ revHighPrice μ σ β := by
  have hβ := hμ.trans hμβ
  have hbm := sub_pos.mpr hμβ
  set σmax := Real.sqrt (μ * (β - μ))
  have hσmax := Real.sqrt_pos.mpr (mul_pos hμ hbm)
  have hσmax_sq : σmax ^ 2 = μ * (β - μ) := Real.sq_sqrt (mul_pos hμ hbm).le
  let g₂ : ℝ → ℝ := fun s ↦ revHighPrice μ s β - varTau1 μ s β
  have hg₂_cont : Continuous g₂ := by
    dsimp [g₂]; simp_rw [revHighPrice_def, varTau1_def]
    exact (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.mul
      ((continuous_const.sub continuous_const).sub ((continuous_pow 2).div_const μ))))).sub
      (continuous_const.sub ((continuous_pow 2).div_const (β - μ)))
  have hg₂_0 : g₂ 0 < 0 := sub_neg.mpr <| by
    have hτ1 : varTau1 μ 0 β = μ := by rw [varTau1_def]; simp
    have hph0 : revHighPrice μ 0 β = β - Real.sqrt (β * (β - μ)) := by
      rw [revHighPrice_def]; simp
    rw [hph0, hτ1]
    linarith [(Real.lt_sqrt hbm.le).mpr (by nlinarith : (β - μ) ^ 2 < β * (β - μ))]
  have hg₂_max : 0 < g₂ σmax := sub_pos.mpr <| by
    have hτ1 : varTau1 μ σmax β = 0 := by
      rw [varTau1_def, hσmax_sq, mul_div_cancel_right₀ _ hbm.ne', sub_self]
    have hphm : revHighPrice μ σmax β = β := by
      rw [revHighPrice_def, hσmax_sq, mul_div_cancel_left₀ _ hμ.ne',
        show β - μ - (β - μ) = 0 by ring, mul_zero, Real.sqrt_zero, sub_zero]
    linarith
  obtain ⟨σ₂, hσ₂_Icc, hσ₂_eq⟩ := intermediate_value_Icc hσmax.le hg₂_cont.continuousOn
    ⟨hg₂_0.le, hg₂_max.le⟩
  have hσ₂_pos : 0 < σ₂ := lt_of_le_of_ne hσ₂_Icc.1 fun h ↦ by linarith [h ▸ hg₂_0]
  have hσ₂_mem : σ₂ ∈ Ioo 0 σmax :=
    ⟨hσ₂_pos, lt_of_le_of_ne hσ₂_Icc.2 fun h ↦ by linarith [h ▸ hσ₂_eq]⟩
  have hσ₂2 := sq_lt_of_mem_Ioo_sqrt hσ₂_mem
  have hM2_le_M1 : revRegime2Max μ σ₂ β ≤ revRegime1Max μ σ₂ := by
    rw [revRegime2Max_def, sub_eq_zero.mp hσ₂_eq,
      ← varRevF1_varTau1_eq_varRevF2 hμ hμβ hσ₂_pos, revRegime1Max_def]
    exact (revLowPrice_isUniqueMax_regime1 hμ hσ₂_pos).1
      ⟨varTau1_pos hμβ hσ₂2, varTau1_lt_mu hμβ hσ₂_pos⟩
  have hσ₂_le_th : σ₂ ≤ revThreshold μ β := by
    by_contra hgt; push Not at hgt
    linarith [revRegime1Max_lt_of_gt_threshold hμ hμβ hσ₂_mem hgt]
  have hτ1_anti : StrictAntiOn (fun s ↦ varTau1 μ s β) (Ioo 0 σmax) := fun s₁ hs₁ s₂ _ hs ↦ by
    dsimp only; rw [varTau1_def, varTau1_def]
    linarith [div_lt_div_of_pos_right (show s₁ ^ 2 < s₂ ^ 2 by nlinarith [hs₁.1]) hbm]
  exact sub_nonneg.mp (hσ₂_eq ▸ (strictMonoOn_sub_anti (strictMonoOn_revHighPrice hμ hμβ)
    hτ1_anti).monotoneOn hσ₂_mem ⟨(revThreshold_mem_Ioo hμ hμβ).1.trans_le hge, hlt⟩
    (hσ₂_le_th.trans hge))

private lemma varRevBound_revLowPrice_eq {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hle : σ ≤ revThreshold μ β) :
    varRevBound μ σ β (revLowPrice μ σ) = revRegime1Max μ σ :=
  varRevBound_eq_regime1
    ⟨(revLowPrice_mem_Ioo hμ hσ).1, revLowPrice_le_varTau1_of_le_threshold hμ hμβ hσ hle⟩

private lemma varRevBound_revHighPrice_eq {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hge : revThreshold μ β ≤ σ) (hlt : σ < Real.sqrt (μ * (β - μ))) :
    varRevBound μ σ β (revHighPrice μ σ β) = revRegime2Max μ σ β := by
  have hσ_pos := (revThreshold_mem_Ioo hμ hμβ).1.trans_le hge
  have hσ2 := sq_lt_of_mem_Ioo_sqrt ⟨hσ_pos, hlt⟩
  exact varRevBound_eq_regime2 hμ hμβ hσ_pos hσ2
    ⟨varTau1_le_revHighPrice_of_ge_threshold hμ hμβ hge hlt,
      (revHighPrice_mem_Ioo hμ hσ_pos hσ2).2.le⟩

private lemma varRevBound_le_max_regimes {μ σ β p : ℝ} (hμ : 0 < μ) (hμβ : μ < β) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) (hp : p ∈ Ioi 0) :
    varRevBound μ σ β p ≤ max (revRegime1Max μ σ) (revRegime2Max μ σ β) := by
  by_cases hp1 : p ≤ varTau1 μ σ β
  · rw [varRevBound_eq_regime1 ⟨hp, hp1⟩]
    exact ((revLowPrice_isUniqueMax_regime1 hμ hσ).1
      ⟨hp, hp1.trans_lt (varTau1_lt_mu hμβ hσ)⟩).trans (le_max_left _ _)
  · by_cases hp2 : p ≤ varTau2 μ σ
    · rw [varRevBound_eq_regime2 hμ hμβ hσ hσ2 ⟨le_of_not_ge hp1, hp2⟩]
      exact ((revHighPrice_isUniqueMax_regime2_Ioc hμ hσ hσ2).1 ⟨hp, hp2⟩).trans
        (le_max_right _ _)
    · rw [varRevBound_eq_zero_of_gt hμ hμβ hσ (lt_of_not_ge hp2)]
      exact (by rw [revRegime1Max_eq_param hσ]; positivity : 0 ≤ revRegime1Max μ σ).trans
        (le_max_left _ _)

/-- For `0 < σ ≤ revThreshold μ β`, `revLowPrice μ σ` globally maximizes worst-case expected
revenue `infRev (varianceAmbiguitySet μ σ β)` on `(0, ∞)`. -/
theorem revLowPrice_isMaxOn_of_le_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hle : σ ≤ revThreshold μ β) :
    IsMaxOn (infRev (varianceAmbiguitySet μ σ β)) (Ioi 0) (revLowPrice μ σ) := fun p hp ↦ by
  change infRev (varianceAmbiguitySet μ σ β) p ≤
    infRev (varianceAmbiguitySet μ σ β) (revLowPrice μ σ)
  have hσ_mem : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) :=
    ⟨hσ, hle.trans_lt (revThreshold_mem_Ioo hμ hμβ).2⟩
  have hσ2 := sq_lt_of_mem_Ioo_sqrt hσ_mem
  have hM2_le : revRegime2Max μ σ β ≤ revRegime1Max μ σ := hle.lt_or_eq.elim
    (fun h ↦ (revRegime2Max_lt_of_lt_threshold hμ hμβ hσ_mem h).le)
    (fun h ↦ h ▸ (revThreshold_eq hμ hμβ).symm.le)
  rw [infRev_varianceAmbiguitySet hμ hμβ hσ hσ2 hp,
    infRev_varianceAmbiguitySet hμ hμβ hσ hσ2 (revLowPrice_mem_Ioo hμ hσ).1,
    varRevBound_revLowPrice_eq hμ hμβ hσ hle]
  exact (varRevBound_le_max_regimes hμ hμβ hσ hσ2 hp).trans_eq (max_eq_left hM2_le)

/-- For `0 < σ < revThreshold μ β`, `revLowPrice μ σ` is the strict unique global maximizer of
worst-case expected revenue on `(0, ∞)`. -/
theorem revLowPrice_isUniqueMax_of_lt_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hσ : 0 < σ) (hlt : σ < revThreshold μ β) :
    ∀ p ∈ Ioi 0, p ≠ revLowPrice μ σ →
      infRev (varianceAmbiguitySet μ σ β) p <
        infRev (varianceAmbiguitySet μ σ β) (revLowPrice μ σ) :=
  fun p hp hne ↦ by
    have hσ_mem : σ ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) :=
      ⟨hσ, hlt.trans (revThreshold_mem_Ioo hμ hμβ).2⟩
    have hσ2 := sq_lt_of_mem_Ioo_sqrt hσ_mem
    rw [infRev_varianceAmbiguitySet hμ hμβ hσ hσ2 hp,
      infRev_varianceAmbiguitySet hμ hμβ hσ hσ2 (revLowPrice_mem_Ioo hμ hσ).1,
      varRevBound_revLowPrice_eq hμ hμβ hσ hlt.le]
    by_cases hp1 : p ≤ varTau1 μ σ β
    · rw [varRevBound_eq_regime1 ⟨hp, hp1⟩, revRegime1Max_def]
      exact (revLowPrice_isUniqueMax_regime1 hμ hσ).2 p
        ⟨hp, hp1.trans_lt (varTau1_lt_mu hμβ hσ)⟩ hne
    · by_cases hp2 : p ≤ varTau2 μ σ
      · rw [varRevBound_eq_regime2 hμ hμβ hσ hσ2 ⟨le_of_not_ge hp1, hp2⟩]
        exact ((revHighPrice_isUniqueMax_regime2_Ioc hμ hσ hσ2).1 ⟨hp, hp2⟩).trans_lt
          (revRegime2Max_lt_of_lt_threshold hμ hμβ hσ_mem hlt)
      · rw [varRevBound_eq_zero_of_gt hμ hμβ hσ (lt_of_not_ge hp2), revRegime1Max_eq_param hσ]
        have := revLowParam_pos hμ hσ; positivity

/-- For `revThreshold μ β ≤ σ < √(μ(β - μ))`, `revHighPrice μ σ β` globally maximizes worst-case
expected revenue `infRev (varianceAmbiguitySet μ σ β)` on `(0, ∞)`. -/
theorem revHighPrice_isMaxOn_of_ge_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hge : revThreshold μ β ≤ σ) (hlt : σ < Real.sqrt (μ * (β - μ))) :
    IsMaxOn (infRev (varianceAmbiguitySet μ σ β)) (Ioi 0) (revHighPrice μ σ β) := fun p hp ↦ by
  change infRev (varianceAmbiguitySet μ σ β) p ≤
    infRev (varianceAmbiguitySet μ σ β) (revHighPrice μ σ β)
  have hσ_pos := (revThreshold_mem_Ioo hμ hμβ).1.trans_le hge
  have hσ2 := sq_lt_of_mem_Ioo_sqrt ⟨hσ_pos, hlt⟩
  have hM1_le : revRegime1Max μ σ ≤ revRegime2Max μ σ β := hge.lt_or_eq.elim
    (fun h ↦ (revRegime1Max_lt_of_gt_threshold hμ hμβ ⟨hσ_pos, hlt⟩ h).le)
    (fun h ↦ h ▸ (revThreshold_eq hμ hμβ).le)
  rw [infRev_varianceAmbiguitySet hμ hμβ hσ_pos hσ2 hp,
    infRev_varianceAmbiguitySet hμ hμβ hσ_pos hσ2 (revHighPrice_mem_Ioo hμ hσ_pos hσ2).1,
    varRevBound_revHighPrice_eq hμ hμβ hge hlt]
  exact (varRevBound_le_max_regimes hμ hμβ hσ_pos hσ2 hp).trans_eq (max_eq_right hM1_le)

/-- For `revThreshold μ β < σ < √(μ(β - μ))`, `revHighPrice μ σ β` is the strict unique global
maximizer of worst-case expected revenue on `(0, ∞)`. -/
theorem revHighPrice_isUniqueMax_of_gt_threshold {μ β σ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hgt : revThreshold μ β < σ) (hlt : σ < Real.sqrt (μ * (β - μ))) :
    ∀ p ∈ Ioi 0, p ≠ revHighPrice μ σ β →
      infRev (varianceAmbiguitySet μ σ β) p <
        infRev (varianceAmbiguitySet μ σ β) (revHighPrice μ σ β) :=
  fun p hp hne ↦ by
    have hσ_pos := (revThreshold_mem_Ioo hμ hμβ).1.trans hgt
    have hσ2 := sq_lt_of_mem_Ioo_sqrt ⟨hσ_pos, hlt⟩
    have hM1_lt := revRegime1Max_lt_of_gt_threshold hμ hμβ ⟨hσ_pos, hlt⟩ hgt
    rw [infRev_varianceAmbiguitySet hμ hμβ hσ_pos hσ2 hp,
      infRev_varianceAmbiguitySet hμ hμβ hσ_pos hσ2 (revHighPrice_mem_Ioo hμ hσ_pos hσ2).1,
      varRevBound_revHighPrice_eq hμ hμβ hgt.le hlt]
    by_cases hp1 : p ≤ varTau1 μ σ β
    · rw [varRevBound_eq_regime1 ⟨hp, hp1⟩]
      exact ((revLowPrice_isUniqueMax_regime1 hμ hσ_pos).1
        ⟨hp, hp1.trans_lt (varTau1_lt_mu hμβ hσ_pos)⟩).trans_lt hM1_lt
    · by_cases hp2 : p ≤ varTau2 μ σ
      · rw [varRevBound_eq_regime2 hμ hμβ hσ_pos hσ2 ⟨le_of_not_ge hp1, hp2⟩, revRegime2Max_def]
        exact (revHighPrice_isUniqueMax_regime2_Ioc hμ hσ_pos hσ2).2 p ⟨hp, hp2⟩ hne
      · rw [varRevBound_eq_zero_of_gt hμ hμβ hσ_pos (lt_of_not_ge hp2)]
        exact lt_of_le_of_lt (by rw [revRegime1Max_eq_param hσ_pos]; positivity) hM1_lt

/-- At `δ^* = revThreshold μ β`, `revLowPrice` and `revHighPrice` achieve the exact same
worst-case expected revenue. -/
theorem infRev_eq_at_revThreshold {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    infRev (varianceAmbiguitySet μ (revThreshold μ β) β)
        (revLowPrice μ (revThreshold μ β)) =
      infRev (varianceAmbiguitySet μ (revThreshold μ β) β)
        (revHighPrice μ (revThreshold μ β) β) := by
  have hth := revThreshold_mem_Ioo hμ hμβ
  have hσ2 := sq_lt_of_mem_Ioo_sqrt hth
  rw [infRev_varianceAmbiguitySet hμ hμβ hth.1 hσ2 (revLowPrice_mem_Ioo hμ hth.1).1,
    infRev_varianceAmbiguitySet hμ hμβ hth.1 hσ2 (revHighPrice_mem_Ioo hμ hth.1 hσ2).1,
    varRevBound_revLowPrice_eq hμ hμβ hth.1 le_rfl,
    varRevBound_revHighPrice_eq hμ hμβ le_rfl hth.2, revThreshold_eq hμ hμβ]

/-- Characterization of the optimal maximin expected revenue price `π^*_{(μ, σ, β)}` over
`P(μ, σ, β)`: there is a threshold `δ^* = revThreshold μ β ∈ (0, √(μ(β - μ)))` such that `π_l^*`
maximizes worst-case revenue on `(0, ∞)` for `0 < σ ≤ δ^*` (uniquely for `σ < δ^*`), and `π_h^*`
maximizes worst-case revenue on `(0, ∞)` for `δ^* ≤ σ < √(μ(β - μ))` (uniquely for `σ > δ^*`). -/
theorem optimal_rev_price_variance {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    revThreshold μ β ∈ Ioo 0 (Real.sqrt (μ * (β - μ))) ∧
      (∀ σ, 0 < σ → σ ≤ revThreshold μ β →
        IsMaxOn (infRev (varianceAmbiguitySet μ σ β)) (Ioi 0) (revLowPrice μ σ)) ∧
      (∀ σ, 0 < σ → σ < revThreshold μ β →
        ∀ p ∈ Ioi 0, p ≠ revLowPrice μ σ →
          infRev (varianceAmbiguitySet μ σ β) p <
            infRev (varianceAmbiguitySet μ σ β) (revLowPrice μ σ)) ∧
      (∀ σ, revThreshold μ β ≤ σ → σ < Real.sqrt (μ * (β - μ)) →
        IsMaxOn (infRev (varianceAmbiguitySet μ σ β)) (Ioi 0) (revHighPrice μ σ β)) ∧
      (∀ σ, revThreshold μ β < σ → σ < Real.sqrt (μ * (β - μ)) →
        ∀ p ∈ Ioi 0, p ≠ revHighPrice μ σ β →
          infRev (varianceAmbiguitySet μ σ β) p <
            infRev (varianceAmbiguitySet μ σ β) (revHighPrice μ σ β)) :=
  ⟨revThreshold_mem_Ioo hμ hμβ,
    fun _ hσ hle ↦ revLowPrice_isMaxOn_of_le_threshold hμ hμβ hσ hle,
    fun _ hσ hlt ↦ revLowPrice_isUniqueMax_of_lt_threshold hμ hμβ hσ hlt,
    fun _ hge hlt ↦ revHighPrice_isMaxOn_of_ge_threshold hμ hμβ hge hlt,
    fun _ hgt hlt ↦ revHighPrice_isUniqueMax_of_gt_threshold hμ hμβ hgt hlt⟩

/-! ### Ordering of Optimal Expected-Revenue and Competitive-Ratio Prices -/

/-- The low-regime maximin expected revenue price `π_l^*` is strictly lower than the low-regime
maximin competitive-ratio price `p_l^*` for all `0 < μ` and `0 < σ`. -/
theorem revLowPrice_lt_varLowPrice {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    revLowPrice μ σ < varLowPrice μ σ := by
  have ht := varLowParam_pos hμ hσ
  have hcub : (varLowParam μ σ) ^ 3 + 3 * varLowParam μ σ <
      (revLowParam μ σ) ^ 3 + 3 * revLowParam μ σ := by
    rw [revLowParam_cubic, show 2 * μ / σ = 2 * (μ / σ) by ring, ← varLowParam_cubic]
    nlinarith [sq_nonneg (varLowParam μ σ)]
  have hlt : varLowParam μ σ < revLowParam μ σ :=
    lt_of_not_ge fun hge ↦ not_le.mpr hcub (strictMono_cubic3.monotone hge)
  rw [revLowPrice_def, varLowPrice_def]
  linarith [mul_lt_mul_of_pos_left hlt hσ]

/-- First high-regime case (`p_{h1}^* < π_h^*`): the ratio intersection price `varHighPrice1` is
strictly lower than `revHighPrice`. -/
theorem varHighPrice1_lt_revHighPrice {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) : varHighPrice1 μ σ β < revHighPrice μ σ β := by
  set τ₂ := varTau2 μ σ
  have hτ₂ : 0 < τ₂ := hμ.trans (mu_lt_varTau2 hμ hσ)
  have hτ₂β : τ₂ < β := varTau2_lt_beta hμ hσ2
  have hβ : 0 < β := hτ₂.trans hτ₂β
  have hrad_le : 4 * β ^ 2 - 4 * β * τ₂ ≤ (3 * β - τ₂) ^ 2 - 4 * β ^ 2 := by
    have : (3 * β - τ₂) ^ 2 - 4 * β ^ 2 - (4 * β ^ 2 - 4 * β * τ₂) = (β - τ₂) ^ 2 := by ring
    nlinarith [sq_nonneg (β - τ₂)]
  have hsqrt_le : 2 * Real.sqrt (β * (β - τ₂)) ≤ Real.sqrt ((3 * β - τ₂) ^ 2 - 4 * β ^ 2) := by
    have htwo : 2 * Real.sqrt (β * (β - τ₂)) = Real.sqrt (4 * β ^ 2 - 4 * β * τ₂) := by
      rw [show 4 * β ^ 2 - 4 * β * τ₂ = (2 : ℝ) ^ 2 * (β * (β - τ₂)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (β * (β - τ₂)),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [htwo]; exact Real.sqrt_le_sqrt hrad_le
  rw [varHighPrice1_def, revHighPrice_eq_tau2]
  linarith

/-- Second high-regime case (`p_{h2}^* < π_h^*`): the ratio interior maximizer `varHighPrice2` is
strictly lower than `revHighPrice`. -/
theorem varHighPrice2_lt_revHighPrice {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) : varHighPrice2 μ σ < revHighPrice μ σ β := by
  set τ₂ := varTau2 μ σ
  have hτ₂ : 0 < τ₂ := hμ.trans (mu_lt_varTau2 hμ hσ)
  have hτ₂β : τ₂ < β := varTau2_lt_beta hμ hσ2
  have hsqrt_lt : Real.sqrt (β * (β - τ₂)) < β - τ₂ / 2 :=
    (Real.sqrt_lt' (by linarith)).mpr (by
      have : (β - τ₂ / 2) ^ 2 - β * (β - τ₂) = τ₂ ^ 2 / 4 := by ring
      nlinarith [sq_pos_of_pos hτ₂])
  rw [varHighPrice2_def, revHighPrice_eq_tau2]
  linarith

/-- The high-regime maximin competitive-ratio price `p_h^*` is strictly lower than the high-regime
maximin expected revenue price `π_h^*` whenever `0 < μ`, `0 < σ`, and `σ ^ 2 < μ * (β - μ)`. -/
theorem varHighPrice_lt_revHighPrice {μ σ β : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hσ2 : σ ^ 2 < μ * (β - μ)) : varHighPrice μ σ β < revHighPrice μ σ β := by
  rw [varHighPrice_def]
  exact max_lt (varHighPrice1_lt_revHighPrice hμ hσ hσ2) (varHighPrice2_lt_revHighPrice hμ hσ hσ2)

/-- Ordering of optimal robust low and high prices under expected revenue versus competitive
ratio: when `0 < σ ≤ min {δ^*, σ^*}`, `π_l^*` and `p_l^*` are optimal on `varianceAmbiguitySet`
and satisfy `π_l^* < p_l^*`; when `max {δ^*, σ^*} ≤ σ < √(μ(β - μ))`, `π_h^*` and `p_h^*` are
optimal on `varianceAmbiguitySet` and satisfy `p_h^* < π_h^*`. -/
theorem optimal_prices_ordering {μ β : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    (∀ σ, 0 < σ → σ ≤ min (revThreshold μ β) (varThreshold μ β) →
      IsMaxOn (infRev (varianceAmbiguitySet μ σ β)) (Ioi 0) (revLowPrice μ σ) ∧
      IsMaxOn (infCompRatio (varianceAmbiguitySet μ σ β)) (Ioi 0) (varLowPrice μ σ) ∧
      revLowPrice μ σ < varLowPrice μ σ) ∧
    (∀ σ, max (revThreshold μ β) (varThreshold μ β) ≤ σ → σ < Real.sqrt (μ * (β - μ)) →
      IsMaxOn (infRev (varianceAmbiguitySet μ σ β)) (Ioi 0) (revHighPrice μ σ β) ∧
      IsMaxOn (infCompRatio (varianceAmbiguitySet μ σ β)) (Ioi 0) (varHighPrice μ σ β) ∧
      varHighPrice μ σ β < revHighPrice μ σ β) := by
  refine ⟨fun σ hσ hle ↦
      ⟨revLowPrice_isMaxOn_of_le_threshold hμ hμβ hσ (hle.trans (min_le_left _ _)),
        optimal_price_variance_low hμ hμβ hσ (hle.trans (min_le_right _ _)),
        revLowPrice_lt_varLowPrice hμ hσ⟩,
    fun σ hge hlt ↦ ?_⟩
  have hσ_pos : 0 < σ :=
    (revThreshold_mem_Ioo hμ hμβ).1.trans_le ((le_max_left _ _).trans hge)
  exact ⟨revHighPrice_isMaxOn_of_ge_threshold hμ hμβ ((le_max_left _ _).trans hge) hlt,
    optimal_price_variance_high hμ hμβ ((le_max_right _ _).trans hge) hlt,
    varHighPrice_lt_revHighPrice hμ hσ_pos (sq_lt_of_mem_Ioo_sqrt ⟨hσ_pos, hlt⟩)⟩

end Papers.arxiv_2509_06619
