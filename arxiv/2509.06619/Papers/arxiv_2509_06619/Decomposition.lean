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

public import Papers.arxiv_2509_06619.Model
public import Papers.arxiv_2509_06619.TwoThreePoint
public import Papers.arxiv_2509_06619.KeyQuantities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Competitive Ratio Decomposition and Robust Worst-Case Distribution

Formalizes the monotonicity of the best-case revenue function `g(p) = p * sup_{P ∈ P} P(X ≥ p)`
on `(0, τ₂]`, the explicit worst-case limiting sequence of distributions in `P(μ, s, β, φ)`, the
competitive ratio decomposition theorem, its explicit piecewise closed-form evaluation, and the
coincidence of the worst-case limiting distribution for competitive ratio and expected revenue
under standard Lean axioms.

## Main declarations

- `bestCaseRev`, `monotoneOn_bestCaseRev`: best-case revenue function and its monotonicity on
  `(0, τ₂]`.
- `worstCaseSeq`, `worstCaseSeq_mem`, `tendsto_rev_worstCaseSeq`,
  `tendsto_compRatio_worstCaseSeq`: explicit worst-case sequence in `P(μ, s, β, φ)` and its
  asymptotic revenue and competitive ratio limits.
- `compRatio_ge_decomposition`, `compRatio_decomposition`: competitive ratio decomposition
  characterizing `inf_{P ∈ P} CR(p, P)` in terms of `infTail`, `supTail`, and `supCondExp`.
- `infCompRatio_eq_formula_ratio`, `infCompRatio_formula`, `infCompRatio_eq_low`,
  `infCompRatio_eq_mid`, `infCompRatio_eq_high`, `continuousOn_infCompRatio`: explicit piecewise
  closed-form characterization and continuity of `inf_{P ∈ P} CR(p, P)`.
- `worstCase_distribution_same`: simultaneous asymptotic attainment of `infCompRatio` and
  `infRev` by a single sequence of distributions in `P(μ, s, β, φ)`.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `mainthr1`
  (Theorem `CRDT`), Section `mainthr2` (Theorem `thm22`), Section `sec23pointsfundproof`
  (Lemma `lemma:g(t)`), and Appendix `app:a`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_06619

open MeasureTheory Set Filter

/-! ### Core Definitions -/

/-- Best-case revenue function `g(p) = p * sup_{P ∈ P(μ, s, β, φ)} P(X ≥ p)`. -/
noncomputable def bestCaseRev (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  p * supTail (ambiguitySet μ s β φ) p

/-- Definitional unfolding lemma for `bestCaseRev`. -/
lemma bestCaseRev_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    bestCaseRev μ s β φ p = p * supTail (ambiguitySet μ s β φ) p := by rfl

/-- Explicit worst-case sequence of distributions in `P(μ, s, β, φ)` approximating the extremal
two-point or three-point distribution from the left of `p` on `(0, τ₂]`, and equal to the
two-point distribution supported on `{0, τ₂}` for `p > τ₂`. -/
noncomputable def worstCaseSeq (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) (n : ℕ) : Measure ℝ :=
  if p ≤ tauOne μ s β φ then
    twoPointDist μ s β φ (p * ((n : ℝ) + 1) / ((n : ℝ) + 2))
  else if p ≤ tauTwo μ s β φ then
    threePointDist μ s β φ
      (tauOne μ s β φ + (p - tauOne μ s β φ) * ((n : ℝ) + 1) / ((n : ℝ) + 2))
  else
    twoPointDist μ s β φ 0

/-- Definitional unfolding lemma for `worstCaseSeq`. -/
lemma worstCaseSeq_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) (n : ℕ) :
    worstCaseSeq μ s β φ p n =
      if p ≤ tauOne μ s β φ then
        twoPointDist μ s β φ (p * ((n : ℝ) + 1) / ((n : ℝ) + 2))
      else if p ≤ tauTwo μ s β φ then
        threePointDist μ s β φ
          (tauOne μ s β φ + (p - tauOne μ s β φ) * ((n : ℝ) + 1) / ((n : ℝ) + 2))
      else
        twoPointDist μ s β φ 0 := by rfl

/-! ### Elementary Analytic and Algebraic Helpers -/

private theorem div_max_eq_min_div {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    a / max b c = min (a / b) (a / c) := by
  rcases le_total b c with hbc | hcb
  · rw [max_eq_right hbc, min_eq_right (div_le_div_of_nonneg_left ha hb hbc)]
  · rw [max_eq_left hcb, min_eq_left (div_le_div_of_nonneg_left ha hc hcb)]

private theorem tendsto_nat_ratio :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (nhds 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h' := h.comp (tendsto_add_atTop_nat 1)
    refine h'.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub h0
  rw [sub_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hpos]
  ring

private theorem zero_approx_mem_Ioo {p : ℝ} (hp : 0 < p) (n : ℕ) :
    p * ((n : ℝ) + 1) / ((n : ℝ) + 2) ∈ Ioo 0 p := by
  have hr_lt : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  rw [mul_div_assoc]
  exact ⟨by positivity, mul_lt_of_lt_one_right hp hr_lt⟩

private theorem tendsto_zero_approx (p : ℝ) :
    Tendsto (fun n : ℕ ↦ p * ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (nhds p) := by
  have h := (tendsto_const_nhds (x := p)).mul tendsto_nat_ratio
  rw [mul_one] at h
  exact h.congr fun n ↦ (mul_div_assoc p _ _).symm

private theorem left_approx_mem_Ioo {a p : ℝ} (hap : a < p) (n : ℕ) :
    a + (p - a) * ((n : ℝ) + 1) / ((n : ℝ) + 2) ∈ Ioo a p := by
  have h := zero_approx_mem_Ioo (sub_pos.mpr hap) n
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem tendsto_left_approx (a p : ℝ) :
    Tendsto (fun n : ℕ ↦ a + (p - a) * ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (nhds p) := by
  have h := (tendsto_const_nhds (x := a)).add (tendsto_zero_approx (p - a))
  rwa [add_sub_cancel] at h

private theorem originSlope_le_deriv {β p : ℝ} {φ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hdiff : DifferentiableOn ℝ φ (Icc 0 β))
    (hp0 : 0 < p) (hpβ : p < β) :
    (φ p - φ 0) / p ≤ deriv φ p := by
  have hφ_diff : DifferentiableAt ℝ φ p := hdiff.differentiableAt (Icc_mem_nhds hp0 hpβ)
  have htend : Tendsto (slope φ p) (nhdsWithin p (Iio p)) (nhds (deriv φ p)) :=
    (hasDerivAt_iff_tendsto_slope.mp hφ_diff.hasDerivAt).mono_left
      (nhdsWithin_mono p fun _ hx ↦ ne_of_lt hx)
  have hev : ∀ᶠ x in nhdsWithin p (Iio p), (φ p - φ 0) / p ≤ slope φ p x := by
    refine eventually_of_mem (Ioo_mem_nhdsLT hp0) fun x hx ↦ ?_
    have hsec := hconv.secant_strict_mono_aux3 ⟨le_rfl, (hp0.trans hpβ).le⟩
      ⟨hp0.le, hpβ.le⟩ hx.1 hx.2
    rw [slope_def_field, ← neg_div_neg_eq (φ x - φ p), neg_sub, neg_sub]
    simpa only [sub_zero] using hsec.le
  exact ge_of_tendsto htend hev

private theorem bestCaseRev_deriv_num_nonneg {μ s β τ₂ p d : ℝ} {φ : ℝ → ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hp0 : 0 < p) (hpβ : p < β) (hτ₂0 : 0 < τ₂)
    (hs_eq : (s - φ 0) / μ = (φ τ₂ - φ 0) / τ₂)
    (hsec_pτ : (φ p - φ 0) / p ≤ (φ τ₂ - φ 0) / τ₂)
    (hsec_τβ : (φ τ₂ - φ 0) / τ₂ ≤ (φ β - φ 0) / β)
    (hsec_βp : (φ β - φ 0) / β ≤ (φ β - φ p) / (β - p))
    (hd : (φ p - φ 0) / p ≤ d) :
    0 ≤ (β * (φ 0 - φ p) + p * (φ β - φ 0)) *
        (((φ 0 - s) * (β - p) + μ * (φ β - φ p)) - p * ((φ 0 - s) + μ * d)) -
      (p * ((φ 0 - s) * (β - p) + μ * (φ β - φ p))) * ((φ β - φ 0) - β * d) := by
  let sec0β := (φ β - φ 0) / β
  let sec0p := (φ p - φ 0) / p
  let sec0τ := (φ τ₂ - φ 0) / τ₂
  let secpβ := (φ β - φ p) / (β - p)
  have hβp : 0 < β - p := sub_pos.mpr hpβ
  have hs0 : φ 0 - s = -(μ * sec0τ) := by
    have hmul := (div_eq_iff hμ.ne').mp hs_eq
    dsimp [sec0τ]
    linarith
  have hfactor :
      (β * (φ 0 - φ p) + p * (φ β - φ 0)) *
          (((φ 0 - s) * (β - p) + μ * (φ β - φ p)) - p * ((φ 0 - s) + μ * d)) -
        (p * ((φ 0 - s) * (β - p) + μ * (φ β - φ p))) * ((φ β - φ 0) - β * d) =
      μ * (β * p ^ 2 * (sec0β - sec0p) * (sec0τ - d) +
        β * p * (β - p) * (d - sec0p) * (secpβ - sec0τ)) := by
    rw [hs0]
    dsimp [sec0β, sec0p, sec0τ, secpβ]
    field_simp [hβ.ne', hp0.ne', hβp.ne', hτ₂0.ne']
    ring
  rw [hfactor]
  refine mul_nonneg hμ.le ?_
  have hsec_pβ_ge : 0 ≤ secpβ - sec0τ := sub_nonneg.mpr (hsec_τβ.trans hsec_βp)
  have hsec_0β_ge : 0 ≤ sec0β - sec0p := sub_nonneg.mpr (hsec_pτ.trans hsec_τβ)
  have hd_ge : 0 ≤ d - sec0p := sub_nonneg.mpr hd
  by_cases hF : 0 ≤ sec0τ - d
  · exact add_nonneg (by positivity) (by positivity)
  · push Not at hF
    have hd_sub : 0 < d - sec0τ := sub_pos.mpr (sub_neg.mp hF)
    have hstep1 :
        β * p * (β - p) * (d - sec0τ) * (secpβ - sec0τ) ≤
          β * p * (β - p) * (d - sec0p) * (secpβ - sec0τ) := by
      have hcmp : d - sec0τ ≤ d - sec0p := by dsimp [sec0τ, sec0p]; linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcmp (by positivity)) hsec_pβ_ge
    have hbracket :
        (β - p) * (secpβ - sec0τ) - p * (sec0β - sec0p) = (β - p) * (sec0β - sec0τ) := by
      dsimp [sec0β, sec0p, sec0τ, secpβ]
      field_simp [hβ.ne', hp0.ne', hβp.ne', hτ₂0.ne']
      ring
    have hcomb :
        β * p ^ 2 * (sec0β - sec0p) * (sec0τ - d) +
          β * p * (β - p) * (d - sec0τ) * (secpβ - sec0τ) =
        β * p * (d - sec0τ) * ((β - p) * (sec0β - sec0τ)) := by
      calc β * p ^ 2 * (sec0β - sec0p) * (sec0τ - d) +
            β * p * (β - p) * (d - sec0τ) * (secpβ - sec0τ)
          = β * p * (d - sec0τ) * ((β - p) * (secpβ - sec0τ) - p * (sec0β - sec0p)) := by ring
        _ = β * p * (d - sec0τ) * ((β - p) * (sec0β - sec0τ)) := by rw [hbracket]
    have hnonneg : 0 ≤ β * p * (d - sec0τ) * ((β - p) * (sec0β - sec0τ)) :=
      mul_nonneg (by positivity) (mul_nonneg hβp.le (sub_nonneg.mpr hsec_τβ))
    linarith

/-! ### Main Decomposition Results -/

section DecompositionTheorems

variable {μ s β : ℝ} {φ : ℝ → ℝ}
  (hμ : 0 < μ) (hμβ : μ < β)
  (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hdiff : DifferentiableOn ℝ φ (Icc 0 β))
  (hs_lo : φ μ < s) (hs_hi : (s - φ 0) / μ < (φ β - φ 0) / β)

include hμ hμβ hconv hdiff hs_lo hs_hi

private theorem bestCaseRev_eq_mid_quot {p : ℝ}
    (hp : p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ)) :
    bestCaseRev μ s β φ p =
      (p * ((φ 0 - s) * (β - p) + μ * (φ β - φ p))) /
        (β * (φ 0 - φ p) + p * (φ β - φ 0)) := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hp0 : 0 < p := hτ₁.1.trans_le hp.1
  have hpβ : p < β := hp.2.trans_lt hτ₂.2
  have hden : threePointDenom β φ p ≠ 0 := (threePointDenom_pos hp0 hpβ hconv).ne'
  rw [bestCaseRev_def,
    supTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi ⟨hp0, hpβ.le⟩,
    supTailFormula_eq_mid hμ hμβ hconv hcont hs_lo hs_hi hp,
    wP_def, wBeta_def]
  rw [← add_div, mul_div_assoc', threePointDenom_def]
  congr 1
  ring

private theorem monotoneOn_bestCaseRev_mid :
    MonotoneOn (bestCaseRev μ s β φ) (Icc (tauOne μ s β φ) (tauTwo μ s β φ)) := by
  have hcont := hdiff.continuousOn
  have hβ : 0 < β := hμ.trans hμβ
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂0 : 0 < tauTwo μ s β φ := hμ.trans hτ₂.1
  let q : ℝ → ℝ := fun x ↦ x * ((φ 0 - s) * (β - x) + μ * (φ β - φ x))
  let r : ℝ → ℝ := fun x ↦ β * (φ 0 - φ x) + x * (φ β - φ 0)
  have hdiv : ∀ p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ),
      HasDerivAt (fun x ↦ q x / r x)
        (((r p * (((φ 0 - s) * (β - p) + μ * (φ β - φ p)) -
              p * ((φ 0 - s) + μ * deriv φ p)) -
            q p * ((φ β - φ 0) - β * deriv φ p)) / r p ^ 2)) p := by
    intro p hp
    have hp0 : 0 < p := hτ₁.1.trans_le hp.1
    have hpβ : p < β := hp.2.trans_lt hτ₂.2
    have hφp : HasDerivAt φ (deriv φ p) p :=
      (hdiff.differentiableAt (Icc_mem_nhds hp0 hpβ)).hasDerivAt
    have hr : HasDerivAt r ((φ β - φ 0) - β * deriv φ p) p := by
      have h1 := ((hasDerivAt_const p (φ 0)).sub hφp).const_mul β
      have h2 := (hasDerivAt_id p).mul_const (φ β - φ 0)
      convert h1.add h2 using 1
      · ext x; simp [r]
      · ring
    have hq : HasDerivAt q
        (((φ 0 - s) * (β - p) + μ * (φ β - φ p)) - p * ((φ 0 - s) + μ * deriv φ p)) p := by
      have hu1 := ((hasDerivAt_const p β).sub (hasDerivAt_id p)).const_mul (φ 0 - s)
      have hu2 := ((hasDerivAt_const p (φ β)).sub hφp).const_mul μ
      convert (hasDerivAt_id p).mul (hu1.add hu2) using 1
      · ext x; simp [q]
      · simp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring
    have hr_ne : r p ≠ 0 := by
      have hden := (threePointDenom_pos hp0 hpβ hconv).ne'
      rwa [threePointDenom_def] at hden
    convert hq.div hr hr_ne using 1
    ring
  have hmono_qr : MonotoneOn (fun x ↦ q x / r x) (Icc (tauOne μ s β φ) (tauTwo μ s β φ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun p hp ↦ (hdiv p hp).continuousAt.continuousWithinAt)
      (fun p hp ↦ (hdiv p (interior_subset hp)).differentiableAt.differentiableWithinAt)
      fun p hp ↦ ?_
    have hp_mem : p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ) := interior_subset hp
    have hp0 : 0 < p := hτ₁.1.trans_le hp_mem.1
    have hpβ : p < β := hp_mem.2.trans_lt hτ₂.2
    rw [(hdiv p hp_mem).deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have hsec_pτ : (φ p - φ 0) / p ≤ (φ (tauTwo μ s β φ) - φ 0) / tauTwo μ s β φ := by
      rcases hp_mem.2.eq_or_lt with rfl | hlt
      · exact le_rfl
      · simpa only [sub_zero] using
          (hconv.secant_strict_mono_aux2 ⟨le_rfl, hβ.le⟩ ⟨hτ₂0.le, hτ₂.2.le⟩ hp0 hlt).le
    have hsec_τβ : (φ (tauTwo μ s β φ) - φ 0) / tauTwo μ s β φ ≤ (φ β - φ 0) / β := by
      rw [← tauTwo_eq hμ hμβ hcont hs_lo hs_hi]
      exact hs_hi.le
    have hsec_βp : (φ β - φ 0) / β ≤ (φ β - φ p) / (β - p) := by
      simpa only [sub_zero] using
        (hconv.secant_strict_mono_aux3 ⟨le_rfl, hβ.le⟩ ⟨hβ.le, le_rfl⟩ hp0 hpβ).le
    have hd : (φ p - φ 0) / p ≤ deriv φ p := originSlope_le_deriv hconv hdiff hp0 hpβ
    exact bestCaseRev_deriv_num_nonneg hμ hβ hp0 hpβ hτ₂0
      (tauTwo_eq hμ hμβ hcont hs_lo hs_hi) hsec_pτ hsec_τβ hsec_βp hd
  intro x hx y hy hxy
  rw [bestCaseRev_eq_mid_quot hμ hμβ hconv hdiff hs_lo hs_hi hx,
    bestCaseRev_eq_mid_quot hμ hμβ hconv hdiff hs_lo hs_hi hy]
  exact hmono_qr hx hy hxy

/-- Monotonicity of the best-case revenue function `bestCaseRev μ s β φ` on `(0, τ₂]`. -/
theorem monotoneOn_bestCaseRev :
    MonotoneOn (bestCaseRev μ s β φ) (Ioc 0 (tauTwo μ s β φ)) := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ := tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hlow : ∀ p ∈ Ioc 0 (tauOne μ s β φ), bestCaseRev μ s β φ p = p := fun p hp ↦ by
    rw [bestCaseRev_def,
      supTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi
        ⟨hp.1, hp.2.trans (hτ₁.2.le.trans hμβ.le)⟩,
      supTailFormula_low hp.2, mul_one]
  have hmid := monotoneOn_bestCaseRev_mid hμ hμβ hconv hdiff hs_lo hs_hi
  intro x hx y hy hxy
  by_cases hy₁ : y ≤ tauOne μ s β φ
  · rw [hlow x ⟨hx.1, hxy.trans hy₁⟩, hlow y ⟨hy.1, hy₁⟩]
    exact hxy
  · push Not at hy₁
    by_cases hx₁ : tauOne μ s β φ ≤ x
    · exact hmid ⟨hx₁, hx.2⟩ ⟨hy₁.le, hy.2⟩ hxy
    · push Not at hx₁
      calc bestCaseRev μ s β φ x
          = x := hlow x ⟨hx.1, hx₁.le⟩
        _ ≤ tauOne μ s β φ := hx₁.le
        _ = bestCaseRev μ s β φ (tauOne μ s β φ) := (hlow _ ⟨hτ₁.1, le_rfl⟩).symm
        _ ≤ bestCaseRev μ s β φ y := hmid ⟨le_rfl, hτ.le⟩ ⟨hy₁.le, hy.2⟩ hy₁.le

/-! ### Explicit Worst-Case Limiting Sequence -/

/-- Every element of `worstCaseSeq μ s β φ p` belongs to `ambiguitySet μ s β φ` for
`p ∈ (0, β]`. -/
theorem worstCaseSeq_mem {p : ℝ} (hp : p ∈ Ioc 0 β) (n : ℕ) :
    worstCaseSeq μ s β φ p n ∈ ambiguitySet μ s β φ := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  rw [worstCaseSeq_def]
  split_ifs with hp₁ hp₂
  · have hq := zero_approx_mem_Ioo hp.1 n
    exact twoPointDist_mem_low hμ hμβ hconv hcont hs_lo hs_hi ⟨hq.1.le, hq.2.le.trans hp₁⟩
  · push Not at hp₁
    have hq := left_approx_mem_Ioo hp₁ n
    exact threePointDist_mem_ambiguitySet hμ hμβ hconv hcont hs_lo hs_hi
      ⟨hq.1.le, hq.2.le.trans hp₂⟩
  · exact twoPointDist_mem_low hμ hμβ hconv hcont hs_lo hs_hi ⟨le_rfl, hτ₁.1.le⟩

/-- Along `worstCaseSeq μ s β φ p`, expected revenue converges to `p * infTail` for every
`p ∈ (0, β]`. -/
theorem tendsto_rev_worstCaseSeq {p : ℝ} (hp : p ∈ Ioc 0 β) :
    Tendsto (fun n ↦ rev p (worstCaseSeq μ s β φ p n)) atTop
      (nhds (p * infTail (ambiguitySet μ s β φ) p)) := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ := tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi
  rw [infTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp]
  by_cases hp₁ : p ≤ tauOne μ s β φ
  · rw [infTailFormula_low hp₁]
    let q : ℕ → ℝ := fun n ↦ p * ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have hq_mem : ∀ n, q n ∈ Icc 0 (tauOne μ s β φ) := fun n ↦
      ⟨(zero_approx_mem_Ioo hp.1 n).1.le, (zero_approx_mem_Ioo hp.1 n).2.le.trans hp₁⟩
    have hvα_tendsto : Tendsto (fun n ↦ vAlpha μ s β φ (q n)) atTop (nhds (vAlpha μ s β φ p)) :=
      ((continuousOn_vAlpha_low hμ hμβ hconv hcont hs_lo hs_hi) p ⟨hp.1.le, hp₁⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_zero_approx p)
          (Eventually.of_forall hq_mem))
    refine (tendsto_const_nhds.mul hvα_tendsto).congr fun n ↦ ?_
    rw [worstCaseSeq_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp₁ h), rev_def, twoPointDist_def]
    have hvp := vP_pos_low hμ hμβ hconv hcont hs_lo hs_hi (hq_mem n)
    have hvα := vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi (hq_mem n)
    have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi (hq_mem n)
    have hpα : p ≤ alphaParam μ s β φ (q n) := hp₁.trans (hτ.le.trans hα.1)
    rw [twoPointMeasure_real_Ici hvp.le hvα.le]
    simp [q, not_le.mpr (zero_approx_mem_Ioo hp.1 n).2, hpα]
  · push Not at hp₁
    by_cases hp₂ : p ≤ tauTwo μ s β φ
    · rw [infTailFormula_mid hp₁ hp₂]
      let q : ℕ → ℝ :=
        fun n ↦ tauOne μ s β φ + (p - tauOne μ s β φ) * ((n : ℝ) + 1) / ((n : ℝ) + 2)
      have hq_mem : ∀ n, q n ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ) := fun n ↦
        ⟨(left_approx_mem_Ioo hp₁ n).1.le, (left_approx_mem_Ioo hp₁ n).2.le.trans hp₂⟩
      have hwβ_tendsto : Tendsto (fun n ↦ wBeta μ s β φ (q n)) atTop (nhds (wBeta μ s β φ p)) :=
        ((continuousOn_wBeta hμ hμβ hconv hcont hs_lo hs_hi) p ⟨hp₁.le, hp₂⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_left_approx (tauOne μ s β φ) p) (Eventually.of_forall hq_mem))
      refine (tendsto_const_nhds.mul hwβ_tendsto).congr fun n ↦ ?_
      rw [worstCaseSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp₁)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp₂ h), rev_def, threePointDist_def]
      rcases threePointWeights_nonneg hμ hμβ hconv hcont hs_lo hs_hi (hq_mem n) with
        ⟨hw0, hwp, hwβ⟩
      rw [threePointMeasure_real_Ici hw0 hwp hwβ]
      simp [q, not_le.mpr hp.1, not_le.mpr (left_approx_mem_Ioo hp₁ n).2, hp.2]
    · push Not at hp₂
      rw [infTailFormula_high hτ.le hp₂, mul_zero]
      have h0_mem : (0 : ℝ) ∈ Icc 0 (tauOne μ s β φ) := ⟨le_rfl, hτ₁.1.le⟩
      have hvp := vP_pos_low hμ hμβ hconv hcont hs_lo hs_hi h0_mem
      have hvα := vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi h0_mem
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [worstCaseSeq_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp₁)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp₂)),
        rev_def, twoPointDist_def, twoPointMeasure_real_Ici hvp.le hvα.le,
        alphaParam_zero hμ hμβ hconv hcont hs_lo hs_hi]
      simp [not_le.mpr hp.1, not_le.mpr hp₂]

/-- Along `worstCaseSeq μ s β φ p`, the competitive ratio converges to the decomposition minimum
`min (infTail / supTail) (p / supCondExp)` for every `p ∈ (0, β]`. -/
theorem tendsto_compRatio_worstCaseSeq {p : ℝ} (hp : p ∈ Ioc 0 β) :
    Tendsto (fun n ↦ compRatio p (worstCaseSeq μ s β φ p n)) atTop
      (nhds (min (infTail (ambiguitySet μ s β φ) p / supTail (ambiguitySet μ s β φ) p)
        (p / supCondExp (ambiguitySet μ s β φ) p))) := by
  have hcont := hdiff.continuousOn
  have hβ : 0 < β := hμ.trans hμβ
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ := tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  rw [infTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp,
    supTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp,
    supCondExp_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp]
  by_cases hp₁ : p ≤ tauOne μ s β φ
  · rw [infTailFormula_low hp₁, supTailFormula_low hp₁, supCondExpFormula_low hp₁, div_one]
    let q : ℕ → ℝ := fun n ↦ p * ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have hq_mem : ∀ n, q n ∈ Icc 0 (tauOne μ s β φ) := fun n ↦
      ⟨(zero_approx_mem_Ioo hp.1 n).1.le, (zero_approx_mem_Ioo hp.1 n).2.le.trans hp₁⟩
    have hq_within : Tendsto q atTop (nhdsWithin p (Icc 0 (tauOne μ s β φ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_zero_approx p)
        (Eventually.of_forall hq_mem)
    have hvα_tendsto : Tendsto (fun n ↦ vAlpha μ s β φ (q n)) atTop (nhds (vAlpha μ s β φ p)) :=
      ((continuousOn_vAlpha_low hμ hμβ hconv hcont hs_lo hs_hi) p ⟨hp.1.le, hp₁⟩).tendsto.comp
        hq_within
    have hα_tendsto : Tendsto (fun n ↦ alphaParam μ s β φ (q n)) atTop
        (nhds (alphaParam μ s β φ p)) :=
      ((continuousOn_alphaParam_low hμ hμβ hconv hcont hs_lo hs_hi) p ⟨hp.1.le, hp₁⟩).tendsto.comp
        hq_within
    have hvα_pos : 0 < vAlpha μ s β φ p :=
      vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi ⟨hp.1.le, hp₁⟩
    have hα_pos : 0 < alphaParam μ s β φ p :=
      (hμ.trans hτ₂.1).trans_le
        (alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi ⟨hp.1.le, hp₁⟩).1
    have hden_pos : 0 < max p (alphaParam μ s β φ p * vAlpha μ s β φ p) :=
      lt_of_lt_of_le hp.1 (le_max_left _ _)
    have hlim :
        (p * vAlpha μ s β φ p) / max p (alphaParam μ s β φ p * vAlpha μ s β φ p) =
          min (vAlpha μ s β φ p) (p / alphaParam μ s β φ p) := by
      rw [div_max_eq_min_div (mul_pos hp.1 hvα_pos).le hp.1 (mul_pos hα_pos hvα_pos),
        mul_div_cancel_left₀ _ hp.1.ne', mul_div_mul_right _ _ hvα_pos.ne']
    have htend := ((tendsto_const_nhds (x := p)).mul hvα_tendsto).div
      ((tendsto_zero_approx p).max (hα_tendsto.mul hvα_tendsto)) hden_pos.ne'
    rw [hlim] at htend
    refine htend.congr fun n ↦ ?_
    rw [worstCaseSeq_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp₁ h), compRatio_def, rev_def,
      twoPointDist_def]
    have hvp := vP_pos_low hμ hμβ hconv hcont hs_lo hs_hi (hq_mem n)
    have hvα := vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi (hq_mem n)
    have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi (hq_mem n)
    have hq_lt : q n < p := (zero_approx_mem_Ioo hp.1 n).2
    have hqα : q n < alphaParam μ s β φ (q n) := hq_lt.trans_le (hp₁.trans (hτ.le.trans hα.1))
    have hpα : p ≤ alphaParam μ s β φ (q n) := hp₁.trans (hτ.le.trans hα.1)
    have htail : (twoPointMeasure (q n) (alphaParam μ s β φ (q n)) (vP μ s β φ (q n))
        (vAlpha μ s β φ (q n))).real (Ici p) = vAlpha μ s β φ (q n) := by
      rw [twoPointMeasure_real_Ici hvp.le hvα.le]
      simp [not_le.mpr hq_lt, hpα]
    have hopt : optRev (twoPointMeasure (q n) (alphaParam μ s β φ (q n)) (vP μ s β φ (q n))
        (vAlpha μ s β φ (q n))) =
          max (q n) (alphaParam μ s β φ (q n) * vAlpha μ s β φ (q n)) := by
      rw [optRev_twoPointMeasure (hq_mem n).1 hqα hvp.le hvα.le,
        vP_add_vAlpha hqα.ne', mul_one]
    change _ = (p * (twoPointMeasure (q n) _ _ _).real (Ici p)) / optRev (twoPointMeasure _ _ _ _)
    rw [htail, hopt]
    rfl
  · push Not at hp₁
    by_cases hp₂ : p ≤ tauTwo μ s β φ
    · rw [infTailFormula_mid hp₁ hp₂, supTailFormula_mid hp₁ hp₂, supCondExpFormula_high hp₁]
      let q : ℕ → ℝ :=
        fun n ↦ tauOne μ s β φ + (p - tauOne μ s β φ) * ((n : ℝ) + 1) / ((n : ℝ) + 2)
      have hq_mem : ∀ n, q n ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ) := fun n ↦
        ⟨(left_approx_mem_Ioo hp₁ n).1.le, (left_approx_mem_Ioo hp₁ n).2.le.trans hp₂⟩
      have hq_within : Tendsto q atTop (nhdsWithin p (Icc (tauOne μ s β φ) (tauTwo μ s β φ))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_left_approx (tauOne μ s β φ) p) (Eventually.of_forall hq_mem)
      have hwp_tendsto : Tendsto (fun n ↦ wP μ s β φ (q n)) atTop (nhds (wP μ s β φ p)) :=
        ((continuousOn_wP hμ hμβ hconv hcont hs_lo hs_hi) p ⟨hp₁.le, hp₂⟩).tendsto.comp hq_within
      have hwβ_tendsto : Tendsto (fun n ↦ wBeta μ s β φ (q n)) atTop (nhds (wBeta μ s β φ p)) :=
        ((continuousOn_wBeta hμ hμβ hconv hcont hs_lo hs_hi) p ⟨hp₁.le, hp₂⟩).tendsto.comp
          hq_within
      have hwp_pos : 0 < wP μ s β φ p := wP_pos hμ hμβ hconv hs_hi hp.1 (hp₂.trans_lt hτ₂.2)
      have hwβ_nonneg : 0 ≤ wBeta μ s β φ p :=
        (threePointWeights_nonneg hμ hμβ hconv hcont hs_lo hs_hi ⟨hp₁.le, hp₂⟩).2.2
      have hsum_pos : 0 < wP μ s β φ p + wBeta μ s β φ p := by linarith
      have hden_pos : 0 < max (p * (wP μ s β φ p + wBeta μ s β φ p)) (β * wBeta μ s β φ p) :=
        lt_of_lt_of_le (mul_pos hp.1 hsum_pos) (le_max_left _ _)
      have hlim :
          (p * wBeta μ s β φ p) /
              max (p * (wP μ s β φ p + wBeta μ s β φ p)) (β * wBeta μ s β φ p) =
            min (wBeta μ s β φ p / (wP μ s β φ p + wBeta μ s β φ p)) (p / β) := by
        rcases hwβ_nonneg.eq_or_lt with h0 | hwβ_pos
        · rw [← h0, mul_zero, zero_div, zero_div,
            min_eq_left (div_nonneg hp.1.le hβ.le)]
        · rw [div_max_eq_min_div (mul_pos hp.1 hwβ_pos).le (mul_pos hp.1 hsum_pos)
              (mul_pos hβ hwβ_pos),
            mul_div_mul_left _ _ hp.1.ne', mul_div_mul_right _ _ hwβ_pos.ne']
      have htend := ((tendsto_const_nhds (x := p)).mul hwβ_tendsto).div
        (((tendsto_left_approx (tauOne μ s β φ) p).mul (hwp_tendsto.add hwβ_tendsto)).max
          ((tendsto_const_nhds (x := β)).mul hwβ_tendsto))
        hden_pos.ne'
      rw [hlim] at htend
      refine htend.congr fun n ↦ ?_
      rw [worstCaseSeq_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp₁)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp₂ h),
        compRatio_def, rev_def, threePointDist_def]
      rcases threePointWeights_nonneg hμ hμβ hconv hcont hs_lo hs_hi (hq_mem n) with
        ⟨hw0, hwp, hwβ⟩
      have hq_Ioo := left_approx_mem_Ioo hp₁ n
      have hq0 : 0 < q n := hτ₁.1.trans hq_Ioo.1
      have hq_lt : q n < p := hq_Ioo.2
      have hqβ : q n < β := hq_lt.trans_le hp.2
      have htail : (threePointMeasure 0 (q n) β (wZero μ s β φ (q n)) (wP μ s β φ (q n))
          (wBeta μ s β φ (q n))).real (Ici p) = wBeta μ s β φ (q n) := by
        rw [threePointMeasure_real_Ici hw0 hwp hwβ]
        simp [not_le.mpr hp.1, not_le.mpr hq_lt, hp.2]
      have hopt : optRev (threePointMeasure 0 (q n) β (wZero μ s β φ (q n)) (wP μ s β φ (q n))
          (wBeta μ s β φ (q n))) =
            max (q n * (wP μ s β φ (q n) + wBeta μ s β φ (q n))) (β * wBeta μ s β φ (q n)) :=
        optRev_threePointMeasure hq0 hqβ hw0 hwp hwβ
      change _ = (p * (threePointMeasure 0 (q n) β _ _ _).real (Ici p)) /
        optRev (threePointMeasure 0 (q n) β _ _ _)
      rw [htail, hopt]
      rfl
    · push Not at hp₂
      rw [infTailFormula_high hτ.le hp₂, supCondExpFormula_high hp₁, zero_div,
        min_eq_left (div_nonneg hp.1.le hβ.le)]
      have h0_mem : (0 : ℝ) ∈ Icc 0 (tauOne μ s β φ) := ⟨le_rfl, hτ₁.1.le⟩
      have hvp := vP_pos_low hμ hμβ hconv hcont hs_lo hs_hi h0_mem
      have hvα := vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi h0_mem
      refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [worstCaseSeq_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp₁)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp₂)),
        compRatio_def, rev_def, twoPointDist_def, twoPointMeasure_real_Ici hvp.le hvα.le,
        alphaParam_zero hμ hμβ hconv hcont hs_lo hs_hi]
      simp [not_le.mpr hp.1, not_le.mpr hp₂]

/-! ### Competitive Ratio Decomposition -/

/-- Lower bound for every distribution `P ∈ P(μ, s, β, φ)` and price `p ∈ (0, β]`:
`min (infTail / supTail) (p / supCondExp) ≤ compRatio p P`. -/
theorem compRatio_ge_decomposition {p : ℝ} {P : Measure ℝ}
    (hp : p ∈ Ioc 0 β) (hP : P ∈ ambiguitySet μ s β φ) :
    min (infTail (ambiguitySet μ s β φ) p / supTail (ambiguitySet μ s β φ) p)
      (p / supCondExp (ambiguitySet μ s β φ) p) ≤ compRatio p P := by
  have hcont := hdiff.continuousOn
  have hβ : 0 < β := hμ.trans hμβ
  rcases (mem_ambiguitySet_iff.mp hP) with ⟨hprob, hsupp, _, hmean, _⟩
  have hopt_pos : 0 < optRev P := optRev_pos hμ hβ hsupp hmean
  by_cases hp₂ : tauTwo μ s β φ ≤ p
  · have hinf0 : infTail (ambiguitySet μ s β φ) p = 0 := by
      rw [infTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp,
        infTailFormula_eq_high hμ hμβ hcont hs_lo hs_hi hp₂]
    rw [hinf0, zero_div]
    exact (min_le_left _ _).trans (compRatio_nonneg hp.1.le hopt_pos.le)
  · push Not at hp₂
    have hinf_pos : 0 < infTail (ambiguitySet μ s β φ) p :=
      infTail_ambiguitySet_pos hμ hμβ hconv hdiff hs_lo hs_hi ⟨hp.1, hp₂⟩
    have hsup_pos : 0 < supTail (ambiguitySet μ s β φ) p :=
      supTail_ambiguitySet_pos hμ hμβ hconv hdiff hs_lo hs_hi hp
    have htail_ge : infTail (ambiguitySet μ s β φ) p ≤ P.real (Ici p) :=
      infTail_le_measureReal_Ici hP
    have htail_pos : 0 < P.real (Ici p) := hinf_pos.trans_le htail_ge
    have hce_pos : 0 < supCondExp (ambiguitySet μ s β φ) p :=
      hp.1.trans_le
        ((le_condExpTail hsupp htail_pos).trans (condExpTail_le_supCondExp hP htail_pos))
    let r₁ := supTail (ambiguitySet μ s β φ) p / infTail (ambiguitySet μ s β φ) p
    let r₂ := supCondExp (ambiguitySet μ s β φ) p / p
    let M := max r₁ r₂
    have hr₁_pos : 0 < r₁ := div_pos hsup_pos hinf_pos
    have hr₂_pos : 0 < r₂ := div_pos hce_pos hp.1
    have hM_pos : 0 < M := lt_of_lt_of_le hr₁_pos (le_max_left _ _)
    have hopt_le : optRev P ≤ rev p P * M := by
      rw [optRev_def]
      refine csSup_le (Nonempty.image _ ⟨1, zero_lt_one⟩) ?_
      rintro _ ⟨t, ht, rfl⟩
      have ht_pos : 0 < t := mem_Ioi.mp ht
      by_cases htp : t ≤ p
      · have hg_mono := monotoneOn_bestCaseRev hμ hμβ hconv hdiff hs_lo hs_hi
          ⟨ht_pos, htp.trans hp₂.le⟩ ⟨hp.1, hp₂.le⟩ htp
        have hrev_t : rev t P ≤ bestCaseRev μ s β φ t := by
          rw [rev_def, bestCaseRev_def]
          exact mul_le_mul_of_nonneg_left (measureReal_Ici_le_supTail hP) ht_pos.le
        have hstep : bestCaseRev μ s β φ p ≤ rev p P * r₁ := by
          rw [bestCaseRev_def, rev_def]
          dsimp [r₁]
          have hmul : p * supTail (ambiguitySet μ s β φ) p =
              p * infTail (ambiguitySet μ s β φ) p *
                (supTail (ambiguitySet μ s β φ) p / infTail (ambiguitySet μ s β φ) p) := by
            field_simp [hinf_pos.ne']
          rw [hmul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htail_ge hp.1.le) hr₁_pos.le
        exact hrev_t.trans (hg_mono.trans (hstep.trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (rev_nonneg hp.1.le P))))
      · push Not at htp
        have hrev_t : rev t P ≤ P.real (Ici p) * supCondExp (ambiguitySet μ s β φ) p :=
          (rev_le_tail_mul_condExpTail hsupp htp.le htail_pos).trans
            (mul_le_mul_of_nonneg_left
              (condExpTail_le_supCondExp hP htail_pos) measureReal_nonneg)
        have hstep : P.real (Ici p) * supCondExp (ambiguitySet μ s β φ) p = rev p P * r₂ := by
          rw [rev_def]
          dsimp [r₂]
          field_simp [hp.1.ne']
        exact hrev_t.trans (hstep.le.trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (rev_nonneg hp.1.le P)))
    have hmin_eq :
        min (infTail (ambiguitySet μ s β φ) p / supTail (ambiguitySet μ s β φ) p)
          (p / supCondExp (ambiguitySet μ s β φ) p) = 1 / M := by
      dsimp [M, r₁, r₂]
      rw [div_max_eq_min_div zero_le_one hr₁_pos hr₂_pos, one_div_div, one_div_div]
    rw [hmin_eq, compRatio_def, div_le_div_iff₀ hM_pos hopt_pos, one_mul]
    exact hopt_le

/-- Competitive ratio decomposition: for every `p ∈ (0, β]`, the worst-case competitive ratio
over `P(μ, s, β, φ)` equals `min (infTail / supTail) (p / supCondExp)`. -/
theorem compRatio_decomposition {p : ℝ} (hp : p ∈ Ioc 0 β) :
    infCompRatio (ambiguitySet μ s β φ) p =
      min (infTail (ambiguitySet μ s β φ) p / supTail (ambiguitySet μ s β φ) p)
        (p / supCondExp (ambiguitySet μ s β φ) p) := by
  have hβ : 0 < β := hμ.trans hμβ
  have hbdd : BddBelow ((fun P : Measure ℝ ↦ compRatio p P) '' ambiguitySet μ s β φ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    rcases (mem_ambiguitySet_iff.mp hP) with ⟨hprob, hsupp, _, hmean, _⟩
    exact compRatio_nonneg hp.1.le (optRev_pos hμ hβ hsupp hmean).le
  have hne : ((fun P : Measure ℝ ↦ compRatio p P) '' ambiguitySet μ s β φ).Nonempty :=
    ⟨_, ⟨worstCaseSeq μ s β φ p 0, worstCaseSeq_mem hμ hμβ hconv hdiff hs_lo hs_hi hp 0, rfl⟩⟩
  apply le_antisymm
  · refine ge_of_tendsto (tendsto_compRatio_worstCaseSeq hμ hμβ hconv hdiff hs_lo hs_hi hp)
      (Eventually.of_forall fun n ↦ ?_)
    rw [infCompRatio_def]
    exact csInf_le hbdd ⟨worstCaseSeq μ s β φ p n,
      worstCaseSeq_mem hμ hμβ hconv hdiff hs_lo hs_hi hp n, rfl⟩
  · rw [infCompRatio_def]
    refine le_csInf hne ?_
    rintro _ ⟨P, hP, rfl⟩
    exact compRatio_ge_decomposition hμ hμβ hconv hdiff hs_lo hs_hi hp hP

/-- Expression of `infCompRatio (ambiguitySet μ s β φ) p` in terms of the closed-form functions
`infTailFormula`, `supTailFormula`, and `supCondExpFormula` on `(0, β]`. -/
theorem infCompRatio_eq_formula_ratio {p : ℝ} (hp : p ∈ Ioc 0 β) :
    infCompRatio (ambiguitySet μ s β φ) p =
      min (infTailFormula μ s β φ p / supTailFormula μ s β φ p)
        (p / supCondExpFormula μ s β φ p) := by
  rw [compRatio_decomposition hμ hμβ hconv hdiff hs_lo hs_hi hp,
    infTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp,
    supTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp,
    supCondExp_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp]

/-- Explicit piecewise closed-form formula for `infCompRatio (ambiguitySet μ s β φ) p` on
`(0, β]`. -/
theorem infCompRatio_formula {p : ℝ} (hp : p ∈ Ioc 0 β) :
    infCompRatio (ambiguitySet μ s β φ) p =
      if p ≤ tauOne μ s β φ then
        min (vAlpha μ s β φ p) (p / alphaParam μ s β φ p)
      else if p ≤ tauTwo μ s β φ then
        min (wBeta μ s β φ p / (wP μ s β φ p + wBeta μ s β φ p)) (p / β)
      else
        0 := by
  have hcont := hdiff.continuousOn
  have hβ : 0 < β := hμ.trans hμβ
  have hτ := tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi
  rw [infCompRatio_eq_formula_ratio hμ hμβ hconv hdiff hs_lo hs_hi hp]
  split_ifs with hp₁ hp₂
  · rw [infTailFormula_low hp₁, supTailFormula_low hp₁, supCondExpFormula_low hp₁, div_one]
  · push Not at hp₁
    rw [infTailFormula_mid hp₁ hp₂, supTailFormula_mid hp₁ hp₂, supCondExpFormula_high hp₁]
  · push Not at hp₁ hp₂
    rw [infTailFormula_high hτ.le hp₂, supCondExpFormula_high hp₁, zero_div,
      min_eq_left (div_nonneg hp.1.le hβ.le)]

/-- Low-branch closed form of `infCompRatio (ambiguitySet μ s β φ) p` on `(0, τ₁]`. -/
theorem infCompRatio_eq_low {p : ℝ} (hp : p ∈ Ioc 0 (tauOne μ s β φ)) :
    infCompRatio (ambiguitySet μ s β φ) p =
      min (vAlpha μ s β φ p) (p / alphaParam μ s β φ p) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hdiff.continuousOn hs_lo hs_hi
  rw [infCompRatio_formula hμ hμβ hconv hdiff hs_lo hs_hi
      ⟨hp.1, hp.2.trans (hτ₁.2.le.trans hμβ.le)⟩,
    ite_eq_left_iff.mpr (fun h ↦ absurd hp.2 h)]

/-- Middle-branch closed form of `infCompRatio (ambiguitySet μ s β φ) p` on `[τ₁, τ₂]`,
including both endpoints. -/
theorem infCompRatio_eq_mid {p : ℝ} (hp : p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ)) :
    infCompRatio (ambiguitySet μ s β φ) p =
      min (wBeta μ s β φ p / (wP μ s β φ p + wBeta μ s β φ p)) (p / β) := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  rw [infCompRatio_eq_formula_ratio hμ hμβ hconv hdiff hs_lo hs_hi
      ⟨hτ₁.1.trans_le hp.1, hp.2.trans hτ₂.2.le⟩,
    infTailFormula_eq_mid hμ hμβ hconv hcont hs_lo hs_hi hp,
    supTailFormula_eq_mid hμ hμβ hconv hcont hs_lo hs_hi hp,
    supCondExpFormula_eq_high hμ hμβ hconv hcont hs_lo hs_hi hp.1]

/-- High-branch closed form of `infCompRatio (ambiguitySet μ s β φ) p` on `[τ₂, β]`,
including `τ₂`. -/
theorem infCompRatio_eq_high {p : ℝ} (hp : p ∈ Icc (tauTwo μ s β φ) β) :
    infCompRatio (ambiguitySet μ s β φ) p = 0 := by
  have hcont := hdiff.continuousOn
  have hβ : 0 < β := hμ.trans hμβ
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hp0 : 0 < p := (hμ.trans hτ₂.1).trans_le hp.1
  rw [infCompRatio_eq_formula_ratio hμ hμβ hconv hdiff hs_lo hs_hi ⟨hp0, hp.2⟩,
    infTailFormula_eq_high hμ hμβ hcont hs_lo hs_hi hp.1,
    supCondExpFormula_eq_high hμ hμβ hconv hcont hs_lo hs_hi
      ((tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi).le.trans hp.1),
    zero_div, min_eq_left (div_nonneg hp0.le hβ.le)]

/-- Continuity of the worst-case competitive ratio `infCompRatio (ambiguitySet μ s β φ)` on
`(0, β]`. -/
theorem continuousOn_infCompRatio :
    ContinuousOn (infCompRatio (ambiguitySet μ s β φ)) (Ioc 0 β) := by
  have hcont := hdiff.continuousOn
  have hβ : 0 < β := hμ.trans hμβ
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hce_ne : ∀ p ∈ Ioc 0 β, supCondExp (ambiguitySet μ s β φ) p ≠ 0 := fun p hp ↦ by
    rw [supCondExp_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp]
    by_cases hp₁ : p ≤ tauOne μ s β φ
    · rw [supCondExpFormula_low hp₁]
      have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi ⟨hp.1.le, hp₁⟩
      exact ((hμ.trans hτ₂.1).trans_le hα.1).ne'
    · push Not at hp₁
      rw [supCondExpFormula_high hp₁]
      exact hβ.ne'
  have h1 : ContinuousOn
      (fun p ↦ infTail (ambiguitySet μ s β φ) p / supTail (ambiguitySet μ s β φ) p) (Ioc 0 β) :=
    (continuousOn_infTail hμ hμβ hconv hdiff hs_lo hs_hi).div
      (continuousOn_supTail hμ hμβ hconv hdiff hs_lo hs_hi)
      fun p hp ↦ (supTail_ambiguitySet_pos hμ hμβ hconv hdiff hs_lo hs_hi hp).ne'
  have h2 : ContinuousOn
      (fun p ↦ p / supCondExp (ambiguitySet μ s β φ) p) (Ioc 0 β) :=
    continuousOn_id.div (continuousOn_supCondExp hμ hμβ hconv hdiff hs_lo hs_hi) hce_ne
  exact (h1.inf h2).congr fun _ hp ↦ compRatio_decomposition hμ hμβ hconv hdiff hs_lo hs_hi hp

/-! ### Robust Worst-Case Distribution -/

/-- Robust worst-case distribution: for every fixed `p ∈ (0, β]`, the worst-case competitive
ratio `inf_{P ∈ P} CR(p, P)` and the worst-case expected revenue `inf_{P ∈ P} REV(p, P)` are
asymptotically attained by the same sequence of distributions in `P(μ, s, β, φ)`. -/
theorem worstCase_distribution_same {p : ℝ} (hp : p ∈ Ioc 0 β) :
    ∃ P : ℕ → Measure ℝ,
      (∀ n, P n ∈ ambiguitySet μ s β φ) ∧
      Tendsto (fun n ↦ compRatio p (P n)) atTop
        (nhds (infCompRatio (ambiguitySet μ s β φ) p)) ∧
      Tendsto (fun n ↦ rev p (P n)) atTop
        (nhds (infRev (ambiguitySet μ s β φ) p)) := by
  refine ⟨worstCaseSeq μ s β φ p,
    worstCaseSeq_mem hμ hμβ hconv hdiff hs_lo hs_hi hp, ?_, ?_⟩
  · rw [compRatio_decomposition hμ hμβ hconv hdiff hs_lo hs_hi hp]
    exact tendsto_compRatio_worstCaseSeq hμ hμβ hconv hdiff hs_lo hs_hi hp
  · have hne : (ambiguitySet μ s β φ).Nonempty :=
      ⟨worstCaseSeq μ s β φ p 0, worstCaseSeq_mem hμ hμβ hconv hdiff hs_lo hs_hi hp 0⟩
    rw [infRev_eq_mul_infTail hp.1.le hne]
    exact tendsto_rev_worstCaseSeq hμ hμβ hconv hdiff hs_lo hs_hi hp

end DecompositionTheorems

end Papers.arxiv_2509_06619
