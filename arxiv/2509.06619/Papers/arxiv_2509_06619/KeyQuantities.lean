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
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Extremal Tail Probabilities and Conditional Tail Expectation

Formalizes the closed-form piecewise formulas, semi-infinite linear programming duality proofs,
positivity properties, and continuity on `(0, β]` for the three key extremal functionals over the
mean-dispersion-support ambiguity set `P(μ, s, β, φ)` under standard Lean axioms:

- Best-case tail probability `sup_{P ∈ P(μ, s, β, φ)} P(X ≥ p)`,
- Worst-case tail probability `inf_{P ∈ P(μ, s, β, φ)} P(X ≥ p)`,
- Best-case conditional tail expectation `sup_{P ∈ P(μ, s, β, φ)} E_P[X | X ≥ p]`.

## Main declarations

- `supTailFormula`, `infTailFormula`, `supCondExpFormula`: closed-form piecewise expressions and
  branch evaluation lemmas.
- `supTail_ambiguitySet`, `continuousOn_supTail`, `supTail_ambiguitySet_pos`: closed-form
  best-case tail probability, continuity on `(0, β]`, and strict positivity.
- `infTail_ambiguitySet`, `continuousOn_infTail`, `infTail_ambiguitySet_pos`: closed-form
  worst-case tail probability, continuity on `(0, β]`, and strict positivity on `(0, τ₂)`.
- `supCondExp_ambiguitySet`, `continuousOn_supCondExp`: closed-form best-case conditional tail
  expectation and continuity on `(0, β]`.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `sec23pointsfund`
  (Propositions `prop:sup_tp`, `prop:inf_tp`, `prop:sup_ce`), Appendix `ap:proof_pdproof2`,
  and Appendix `ap:proof_pdproof3`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_06619

open MeasureTheory Set Filter

/-! ### Piecewise Closed-Form Formulas -/

/-- Closed-form piecewise formula for the best-case tail probability `sup_{P ∈ P} P(X ≥ p)`. -/
noncomputable def supTailFormula (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  if p ≤ tauOne μ s β φ then 1
  else if p ≤ tauTwo μ s β φ then wP μ s β φ p + wBeta μ s β φ p
  else vP μ s β φ p

/-- Definitional unfolding lemma for `supTailFormula`. -/
lemma supTailFormula_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    supTailFormula μ s β φ p =
      if p ≤ tauOne μ s β φ then 1
      else if p ≤ tauTwo μ s β φ then wP μ s β φ p + wBeta μ s β φ p
      else vP μ s β φ p := by rfl

/-- Closed-form piecewise formula for the worst-case tail probability `inf_{P ∈ P} P(X ≥ p)`. -/
noncomputable def infTailFormula (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  if p ≤ tauOne μ s β φ then vAlpha μ s β φ p
  else if p ≤ tauTwo μ s β φ then wBeta μ s β φ p
  else 0

/-- Definitional unfolding lemma for `infTailFormula`. -/
lemma infTailFormula_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    infTailFormula μ s β φ p =
      if p ≤ tauOne μ s β φ then vAlpha μ s β φ p
      else if p ≤ tauTwo μ s β φ then wBeta μ s β φ p
      else 0 := by rfl

/-- Closed-form piecewise formula for the best-case conditional expectation
`sup_{P ∈ P} E_P[X | X ≥ p]`. -/
noncomputable def supCondExpFormula (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  if p ≤ tauOne μ s β φ then alphaParam μ s β φ p else β

/-- Definitional unfolding lemma for `supCondExpFormula`. -/
lemma supCondExpFormula_def (μ s β : ℝ) (φ : ℝ → ℝ) (p : ℝ) :
    supCondExpFormula μ s β φ p =
      if p ≤ tauOne μ s β φ then alphaParam μ s β φ p else β := by rfl

/-- Low-branch evaluation of `supTailFormula` for `p ≤ τ₁`. -/
theorem supTailFormula_low {μ s β p : ℝ} {φ : ℝ → ℝ} (hp : p ≤ tauOne μ s β φ) :
    supTailFormula μ s β φ p = 1 := by
  rw [supTailFormula_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]

/-- Middle-branch evaluation of `supTailFormula` for `τ₁ < p ≤ τ₂`. -/
theorem supTailFormula_mid {μ s β p : ℝ} {φ : ℝ → ℝ}
    (hp₁ : tauOne μ s β φ < p) (hp₂ : p ≤ tauTwo μ s β φ) :
    supTailFormula μ s β φ p = wP μ s β φ p + wBeta μ s β φ p := by
  rw [supTailFormula_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp₁)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hp₂ h)]

/-- High-branch evaluation of `supTailFormula` for `τ₁ ≤ τ₂ < p`. -/
theorem supTailFormula_high {μ s β p : ℝ} {φ : ℝ → ℝ}
    (hτ : tauOne μ s β φ ≤ tauTwo μ s β φ) (hp : tauTwo μ s β φ < p) :
    supTailFormula μ s β φ p = vP μ s β φ p := by
  rw [supTailFormula_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (hτ.trans_lt hp))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp))]

/-- Low-branch evaluation of `infTailFormula` for `p ≤ τ₁`. -/
theorem infTailFormula_low {μ s β p : ℝ} {φ : ℝ → ℝ} (hp : p ≤ tauOne μ s β φ) :
    infTailFormula μ s β φ p = vAlpha μ s β φ p := by
  rw [infTailFormula_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]

/-- Middle-branch evaluation of `infTailFormula` for `τ₁ < p ≤ τ₂`. -/
theorem infTailFormula_mid {μ s β p : ℝ} {φ : ℝ → ℝ}
    (hp₁ : tauOne μ s β φ < p) (hp₂ : p ≤ tauTwo μ s β φ) :
    infTailFormula μ s β φ p = wBeta μ s β φ p := by
  rw [infTailFormula_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp₁)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hp₂ h)]

/-- High-branch evaluation of `infTailFormula` for `τ₁ ≤ τ₂ < p`. -/
theorem infTailFormula_high {μ s β p : ℝ} {φ : ℝ → ℝ}
    (hτ : tauOne μ s β φ ≤ tauTwo μ s β φ) (hp : tauTwo μ s β φ < p) :
    infTailFormula μ s β φ p = 0 := by
  rw [infTailFormula_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (hτ.trans_lt hp))),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp))]

/-- Low-branch evaluation of `supCondExpFormula` for `p ≤ τ₁`. -/
theorem supCondExpFormula_low {μ s β p : ℝ} {φ : ℝ → ℝ} (hp : p ≤ tauOne μ s β φ) :
    supCondExpFormula μ s β φ p = alphaParam μ s β φ p := by
  rw [supCondExpFormula_def, ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]

/-- High-branch evaluation of `supCondExpFormula` for `τ₁ < p`. -/
theorem supCondExpFormula_high {μ s β p : ℝ} {φ : ℝ → ℝ} (hp : tauOne μ s β φ < p) :
    supCondExpFormula μ s β φ p = β := by
  rw [supCondExpFormula_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp))]

/-! ### Convexity, Supporting-Line, and Continuity Helpers -/

private theorem convexOn_affine_add_mul {s : Set ℝ} {φ : ℝ → ℝ} (hconv : ConvexOn ℝ s φ)
    (c₀ c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) :
    ConvexOn ℝ s (fun x ↦ c₀ + c₁ * x + c₂ * φ x) := by
  refine ⟨hconv.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hφ := hconv.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hφ ⊢
  have hmul := mul_le_mul_of_nonneg_left hφ hc₂
  calc c₀ + c₁ * (a * x + b * y) + c₂ * φ (a * x + b * y)
      ≤ c₀ + c₁ * (a * x + b * y) + c₂ * (a * φ x + b * φ y) := by linarith
    _ = a * (c₀ + c₁ * x + c₂ * φ x) + b * (c₀ + c₁ * y + c₂ * φ y) := by
        linear_combination -c₀ * hab

private theorem concaveOn_affine_add_mul {s : Set ℝ} {φ : ℝ → ℝ} (hconv : ConvexOn ℝ s φ)
    (c₀ c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≤ 0) :
    ConcaveOn ℝ s (fun x ↦ c₀ + c₁ * x + c₂ * φ x) := by
  refine ⟨hconv.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hφ := hconv.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hφ ⊢
  have hmul := mul_le_mul_of_nonpos_left hφ hc₂
  calc a * (c₀ + c₁ * x + c₂ * φ x) + b * (c₀ + c₁ * y + c₂ * φ y)
      = c₀ + c₁ * (a * x + b * y) + c₂ * (a * φ x + b * φ y) := by
        linear_combination c₀ * hab
    _ ≤ c₀ + c₁ * (a * x + b * y) + c₂ * φ (a * x + b * y) := by linarith

private theorem convexOn_le_on_Icc {s : Set ℝ} {f : ℝ → ℝ} {u v x M : ℝ}
    (hf : ConvexOn ℝ s f) (hu : u ∈ s) (hv : v ∈ s) (hx : x ∈ Icc u v)
    (hfu : f u ≤ M) (hfv : f v ≤ M) : f x ≤ M := by
  rcases (hx.1.trans hx.2).eq_or_lt with huv | huv
  · rwa [le_antisymm (huv ▸ hx.2) hx.1]
  · have hvu : 0 < v - u := sub_pos.mpr huv
    let t := (x - u) / (v - u)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hvu.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hvu).mpr (sub_le_sub_right hx.2 u))
    have hcomb : (1 - t) * u + t * v = x := by dsimp [t]; field_simp [hvu.ne']; ring
    have hle := hf.2 hu hv ht1 ht0 (by ring)
    simp only [smul_eq_mul, hcomb] at hle
    nlinarith

private theorem concaveOn_ge_on_Icc {s : Set ℝ} {f : ℝ → ℝ} {u v x m : ℝ}
    (hf : ConcaveOn ℝ s f) (hu : u ∈ s) (hv : v ∈ s) (hx : x ∈ Icc u v)
    (hfu : m ≤ f u) (hfv : m ≤ f v) : m ≤ f x := by
  have h := convexOn_le_on_Icc hf.neg hu hv hx (neg_le_neg hfu) (neg_le_neg hfv)
  simpa using h

private theorem convexOn_one_le_right {s : Set ℝ} {f : ℝ → ℝ} {u v x : ℝ}
    (hf : ConvexOn ℝ s f) (hu : u ∈ s) (hx : x ∈ s) (huv : u < v) (hvx : v ≤ x)
    (hfu : f u = 0) (hfv : f v = 1) : 1 ≤ f x := by
  have hxu : 0 < x - u := by linarith
  let t := (v - u) / (x - u)
  have ht0 : 0 < t := div_pos (sub_pos.mpr huv) hxu
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hxu).mpr (sub_le_sub_right hvx u))
  have hcomb : (1 - t) * u + t * x = v := by dsimp [t]; field_simp [hxu.ne']; ring
  have hle := hf.2 hu hx ht1 ht0.le (by ring)
  simp only [smul_eq_mul, hcomb, hfu, hfv, mul_zero, zero_add] at hle
  have hfx : 0 ≤ f x := by nlinarith
  nlinarith

private theorem convexOn_nonneg_left {s : Set ℝ} {f : ℝ → ℝ} {x u v : ℝ}
    (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hv : v ∈ s) (hxu : x ≤ u) (huv : u < v)
    (hfu : f u = 0) (hfv : f v = 0) : 0 ≤ f x := by
  have hvx : 0 < v - x := by linarith
  let t := (u - x) / (v - x)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxu) hvx.le
  have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hvx).mpr (sub_lt_sub_right huv x))
  have hcomb : (1 - t) * x + t * v = u := by dsimp [t]; field_simp [hvx.ne']; ring
  have hle := hf.2 hx hv ht1.le ht0 (by ring)
  simp only [smul_eq_mul, hcomb, hfu, hfv, mul_zero, add_zero] at hle
  nlinarith

private theorem concaveOn_nonpos_left {s : Set ℝ} {f : ℝ → ℝ} {x u v : ℝ}
    (hf : ConcaveOn ℝ s f) (hx : x ∈ s) (hv : v ∈ s) (hxu : x ≤ u) (huv : u < v)
    (hfu : f u = 0) (hfv : f v = 1) : f x ≤ 0 := by
  have hvx : 0 < v - x := by linarith
  let t := (u - x) / (v - x)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxu) hvx.le
  have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one hvx).mpr (sub_lt_sub_right huv x))
  have hcomb : (1 - t) * x + t * v = u := by dsimp [t]; field_simp [hvx.ne']; ring
  have hge := hf.2 hx hv ht1.le ht0 (by ring)
  simp only [smul_eq_mul, hcomb, hfu, hfv, mul_one] at hge
  nlinarith

private theorem strict_supporting_line {β a x : ℝ} {φ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hdiff : DifferentiableOn ℝ φ (Icc 0 β))
    (ha : a ∈ Icc 0 β) (hx : x ∈ Icc 0 β) (hne : x ≠ a) :
    φ a + derivWithin φ (Icc 0 β) a * (x - a) < φ x := by
  have hderiv : Tendsto (slope φ a) (nhdsWithin a (Icc 0 β \ {a}))
      (nhds (derivWithin φ (Icc 0 β) a)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hdiff a ha).hasDerivWithinAt
  rcases lt_or_gt_of_ne hne with hxa | hax
  · let m := (x + a) / 2
    have hxm : x < m := by dsimp [m]; linarith
    have hma : m < a := by dsimp [m]; linarith
    have hsub : Icc 0 β \ {a} ∈ nhdsWithin a (Iio a) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hma) fun y hy ↦
        ⟨⟨hx.1.trans (hxm.le.trans hy.1.le), hy.2.le.trans ha.2⟩, hy.2.ne⟩
    have htend := hderiv.mono_left (nhdsWithin_le_iff.mpr hsub)
    have hev : ∀ᶠ y in nhdsWithin a (Iio a), slope φ a m ≤ slope φ a y := by
      refine eventually_of_mem (Ioo_mem_nhdsLT hma) fun y hy ↦ ?_
      have hsec := hconv.secant_strict_mono_aux3
        ⟨hx.1.trans hxm.le, hma.le.trans ha.2⟩ ha hy.1 hy.2
      rw [slope_def_field, slope_def_field, ← neg_div_neg_eq (φ m - φ a),
        ← neg_div_neg_eq (φ y - φ a), neg_sub, neg_sub, neg_sub, neg_sub]
      exact hsec.le
    have hd_ge : slope φ a m ≤ derivWithin φ (Icc 0 β) a := ge_of_tendsto htend hev
    have hsec_xm := hconv.secant_strict_mono_aux3 hx ha hxm hma
    have hm_eq : slope φ a m = (φ a - φ m) / (a - m) := by
      rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hlt : (φ a - φ x) / (a - x) < derivWithin φ (Icc 0 β) a := by
      rw [← hm_eq] at hsec_xm; exact hsec_xm.trans_le hd_ge
    linarith [(div_lt_iff₀ (sub_pos.mpr hxa)).mp hlt]
  · let m := (a + x) / 2
    have ham : a < m := by dsimp [m]; linarith
    have hmx : m < x := by dsimp [m]; linarith
    have hsub : Icc 0 β \ {a} ∈ nhdsWithin a (Ioi a) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT ham) fun y hy ↦
        ⟨⟨ha.1.trans hy.1.le, hy.2.le.trans (hmx.le.trans hx.2)⟩, hy.1.ne'⟩
    have htend := hderiv.mono_left (nhdsWithin_le_iff.mpr hsub)
    have hev : ∀ᶠ y in nhdsWithin a (Ioi a), slope φ a y ≤ slope φ a m := by
      refine eventually_of_mem (Ioo_mem_nhdsGT ham) fun y hy ↦ ?_
      have hsec := hconv.secant_strict_mono_aux2
        ha ⟨ha.1.trans ham.le, hmx.le.trans hx.2⟩ hy.1 hy.2
      rw [slope_def_field, slope_def_field]
      exact hsec.le
    have hd_le : derivWithin φ (Icc 0 β) a ≤ slope φ a m := le_of_tendsto htend hev
    have hsec_mx := hconv.secant_strict_mono_aux2 ha hx ham hmx
    rw [slope_def_field] at hd_le
    linarith [(lt_div_iff₀ (sub_pos.mpr hax)).mp (hd_le.trans_lt hsec_mx)]

private theorem supporting_line {β a x : ℝ} {φ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hdiff : DifferentiableOn ℝ φ (Icc 0 β))
    (ha : a ∈ Icc 0 β) (hx : x ∈ Icc 0 β) :
    φ a + derivWithin φ (Icc 0 β) a * (x - a) ≤ φ x := by
  rcases eq_or_ne x a with rfl | hne
  · simp
  · exact (strict_supporting_line hconv hdiff ha hx hne).le

private theorem continuousOn_Icc_of_three {a b c d : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h1 : ContinuousOn f (Icc a b)) (h2 : ContinuousOn f (Icc b c))
    (h3 : ContinuousOn f (Icc c d)) :
    ContinuousOn f (Icc a d) := by
  have h12 : ContinuousOn f (Icc a c) := by
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  rw [← Icc_union_Icc_eq_Icc (hab.trans hbc) hcd]
  exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc

private theorem tendsto_nhdsLT_Icc {a b p : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hap : a < p) (hpb : p ≤ b) :
    Tendsto f (nhdsWithin p (Iio p)) (nhds (f p)) :=
  (hf p ⟨hap.le, hpb⟩).mono_left <| nhdsWithin_le_iff.mpr <|
    Filter.mem_of_superset (Ioo_mem_nhdsLT hap) fun _ hq ↦ ⟨hq.1.le, hq.2.le.trans hpb⟩

/-! ### Closed-Interval Branch Matching and Formula Continuity -/

section FormulaContinuity

variable {μ s β : ℝ} {φ : ℝ → ℝ}
  (hμ : 0 < μ) (hμβ : μ < β)
  (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hcont : ContinuousOn φ (Icc 0 β))
  (hs_lo : φ μ < s) (hs_hi : (s - φ 0) / μ < (φ β - φ 0) / β)

include hμ hμβ hconv hcont hs_lo hs_hi

/-- On `[τ₁, τ₂]`, `supTailFormula` equals `w_p(p) + w_β(p)`, including at `τ₁`. -/
theorem supTailFormula_eq_mid {p : ℝ} (hp : p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ)) :
    supTailFormula μ s β φ p = wP μ s β φ p + wBeta μ s β φ p := by
  rcases hp.1.eq_or_lt with rfl | hlt
  · rw [supTailFormula_low le_rfl, wP_add_wBeta_tauOne hμ hμβ hconv hcont hs_lo hs_hi]
  · exact supTailFormula_mid hlt hp.2

/-- For `τ₂ ≤ p`, `supTailFormula` equals `v_p(p)`, including at `τ₂`. -/
theorem supTailFormula_eq_high {p : ℝ} (hp : tauTwo μ s β φ ≤ p) :
    supTailFormula μ s β φ p = vP μ s β φ p := by
  have hτ := tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi
  rcases hp.eq_or_lt with rfl | hlt
  · rw [supTailFormula_mid hτ le_rfl, wP_add_wBeta_tauTwo hμ hμβ hconv hcont hs_lo hs_hi]
  · exact supTailFormula_high hτ.le hlt

/-- On `[τ₁, τ₂]`, `infTailFormula` equals `w_β(p)`, including at `τ₁`. -/
theorem infTailFormula_eq_mid {p : ℝ} (hp : p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ)) :
    infTailFormula μ s β φ p = wBeta μ s β φ p := by
  rcases hp.1.eq_or_lt with rfl | hlt
  · rw [infTailFormula_low le_rfl, wBeta_tauOne hμ hμβ hconv hcont hs_lo hs_hi]
  · exact infTailFormula_mid hlt hp.2

omit hconv in
/-- For `τ₂ ≤ p`, `infTailFormula` equals `0`, including at `τ₂`. -/
theorem infTailFormula_eq_high {p : ℝ} (hp : tauTwo μ s β φ ≤ p) :
    infTailFormula μ s β φ p = 0 := by
  have hτ := tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi
  rcases hp.eq_or_lt with rfl | hlt
  · rw [infTailFormula_mid hτ le_rfl, wBeta_tauTwo hμ hμβ hcont hs_lo hs_hi]
  · exact infTailFormula_high hτ.le hlt

/-- For `τ₁ ≤ p`, `supCondExpFormula` equals `β`, including at `τ₁`. -/
theorem supCondExpFormula_eq_high {p : ℝ} (hp : tauOne μ s β φ ≤ p) :
    supCondExpFormula μ s β φ p = β := by
  rcases hp.eq_or_lt with rfl | hlt
  · rw [supCondExpFormula_low le_rfl, alphaParam_tauOne hμ hμβ hconv hcont hs_lo hs_hi]
  · exact supCondExpFormula_high hlt

/-- Continuity of `supTailFormula` on `[0, β]`. -/
theorem continuousOn_supTailFormula :
    ContinuousOn (supTailFormula μ s β φ) (Icc 0 β) :=
  continuousOn_Icc_of_three
    (tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi).1.le
    (tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi).le
    (tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi).2.le
    (continuousOn_const.congr fun _ hp ↦ supTailFormula_low hp.2)
    (((continuousOn_wP hμ hμβ hconv hcont hs_lo hs_hi).add
      (continuousOn_wBeta hμ hμβ hconv hcont hs_lo hs_hi)).congr
      fun _ hp ↦ supTailFormula_eq_mid hμ hμβ hconv hcont hs_lo hs_hi hp)
    ((continuousOn_vP_high hμ hμβ hconv hcont hs_lo hs_hi).congr
      fun _ hp ↦ supTailFormula_eq_high hμ hμβ hconv hcont hs_lo hs_hi hp.1)

/-- Continuity of `infTailFormula` on `[0, β]`. -/
theorem continuousOn_infTailFormula :
    ContinuousOn (infTailFormula μ s β φ) (Icc 0 β) :=
  continuousOn_Icc_of_three
    (tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi).1.le
    (tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi).le
    (tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi).2.le
    ((continuousOn_vAlpha_low hμ hμβ hconv hcont hs_lo hs_hi).congr
      fun _ hp ↦ infTailFormula_low hp.2)
    ((continuousOn_wBeta hμ hμβ hconv hcont hs_lo hs_hi).congr
      fun _ hp ↦ infTailFormula_eq_mid hμ hμβ hconv hcont hs_lo hs_hi hp)
    (continuousOn_const.congr
      fun _ hp ↦ infTailFormula_eq_high hμ hμβ hcont hs_lo hs_hi hp.1)

/-- Continuity of `supCondExpFormula` on `[0, β]`. -/
theorem continuousOn_supCondExpFormula :
    ContinuousOn (supCondExpFormula μ s β φ) (Icc 0 β) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  rw [← Icc_union_Icc_eq_Icc hτ₁.1.le (hτ₁.2.le.trans hμβ.le)]
  exact ((continuousOn_alphaParam_low hμ hμβ hconv hcont hs_lo hs_hi).congr
    fun _ hp ↦ supCondExpFormula_low hp.2).union_of_isClosed
    (continuousOn_const.congr
      fun _ hp ↦ supCondExpFormula_eq_high hμ hμβ hconv hcont hs_lo hs_hi hp.1)
    isClosed_Icc isClosed_Icc

end FormulaContinuity

/-! ### General Extremal Comparison Lemmas -/

/-- Every `P ∈ ambiguitySet μ s β φ` satisfies `P(X ≥ p) ≤ supTail (ambiguitySet μ s β φ) p`. -/
theorem measureReal_Ici_le_supTail {μ s β p : ℝ} {φ : ℝ → ℝ} {P : Measure ℝ}
    (hP : P ∈ ambiguitySet μ s β φ) :
    P.real (Ici p) ≤ supTail (ambiguitySet μ s β φ) p := by
  rw [supTail_def]
  have hbdd : BddAbove ((fun Q : Measure ℝ ↦ Q.real (Ici p)) '' ambiguitySet μ s β φ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    rcases (mem_ambiguitySet_iff.mp hQ) with ⟨hprob, _, _, _, _⟩
    exact measureReal_Ici_le_one Q p
  exact le_csSup hbdd ⟨P, hP, rfl⟩

/-- Every `P ∈ ambiguitySet μ s β φ` satisfies `infTail (ambiguitySet μ s β φ) p ≤ P(X ≥ p)`. -/
theorem infTail_le_measureReal_Ici {μ s β p : ℝ} {φ : ℝ → ℝ} {P : Measure ℝ}
    (hP : P ∈ ambiguitySet μ s β φ) :
    infTail (ambiguitySet μ s β φ) p ≤ P.real (Ici p) := by
  rw [infTail_def]
  have hbdd : BddBelow ((fun Q : Measure ℝ ↦ Q.real (Ici p)) '' ambiguitySet μ s β φ) :=
    ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact measureReal_nonneg⟩
  exact csInf_le hbdd ⟨P, hP, rfl⟩

/-- Every `P ∈ ambiguitySet μ s β φ` with `P(X ≥ p) > 0` satisfies
`condExpTail p P ≤ supCondExp (ambiguitySet μ s β φ) p`. -/
theorem condExpTail_le_supCondExp {μ s β p : ℝ} {φ : ℝ → ℝ} {P : Measure ℝ}
    (hP : P ∈ ambiguitySet μ s β φ) (hpos : 0 < P.real (Ici p)) :
    condExpTail p P ≤ supCondExp (ambiguitySet μ s β φ) p := by
  rw [supCondExp_def]
  have hbdd : BddAbove ((fun Q : Measure ℝ ↦ condExpTail p Q) ''
      {Q ∈ ambiguitySet μ s β φ | 0 < Q.real (Ici p)}) := by
    refine ⟨β, ?_⟩
    rintro _ ⟨Q, ⟨hQ, hQpos⟩, rfl⟩
    rcases (mem_ambiguitySet_iff.mp hQ) with ⟨hprob, hsupp, _, _, _⟩
    exact condExpTail_le_beta hsupp hQpos
  exact le_csSup hbdd ⟨P, ⟨hP, hpos⟩, rfl⟩

/-! ### Main Extremal Characterizations -/

private theorem dual_obj_threePoint {μ s β p c₀ c₁ c₂ : ℝ} {φ : ℝ → ℝ}
    (hden : threePointDenom β φ p ≠ 0) :
    c₀ + c₁ * μ + c₂ * s =
      wZero μ s β φ p * (c₀ + c₁ * 0 + c₂ * φ 0) +
      wP μ s β φ p * (c₀ + c₁ * p + c₂ * φ p) +
      wBeta μ s β φ p * (c₀ + c₁ * β + c₂ * φ β) := by
  have h1 := wZero_add_wP_add_wBeta (μ := μ) (s := s) hden
  have h2 := wP_mul_add_wBeta_mul (μ := μ) (s := s) hden
  have h3 := wZero_phi_add_wP_phi_add_wBeta_phi (μ := μ) (s := s) hden
  calc c₀ + c₁ * μ + c₂ * s
      = c₀ * (wZero μ s β φ p + wP μ s β φ p + wBeta μ s β φ p) +
          c₁ * (p * wP μ s β φ p + β * wBeta μ s β φ p) +
          c₂ * (φ 0 * wZero μ s β φ p + φ p * wP μ s β φ p + φ β * wBeta μ s β φ p) := by
        rw [h1, h2, h3, mul_one]
    _ = _ := by ring

private theorem dual_obj_twoPoint {μ s β p c₀ c₁ c₂ : ℝ} {φ : ℝ → ℝ}
    (hne : alphaParam μ s β φ p ≠ p)
    (hdisp : φ (alphaParam μ s β φ p) * ((μ - p) / (alphaParam μ s β φ p - p)) +
      φ p * ((alphaParam μ s β φ p - μ) / (alphaParam μ s β φ p - p)) = s) :
    c₀ + c₁ * μ + c₂ * s =
      vP μ s β φ p * (c₀ + c₁ * p + c₂ * φ p) +
      vAlpha μ s β φ p * (c₀ + c₁ * alphaParam μ s β φ p + c₂ * φ (alphaParam μ s β φ p)) := by
  have h1 := vP_add_vAlpha (μ := μ) (s := s) (β := β) (φ := φ) hne
  have h2 : vP μ s β φ p * p + vAlpha μ s β φ p * alphaParam μ s β φ p = μ := by
    rw [vP_def, vAlpha_def]
    field_simp [sub_ne_zero.mpr hne]
    ring
  have h3 : vP μ s β φ p * φ p + vAlpha μ s β φ p * φ (alphaParam μ s β φ p) = s := by
    rw [vP_def, vAlpha_def]
    linarith
  calc c₀ + c₁ * μ + c₂ * s
      = c₀ * (vP μ s β φ p + vAlpha μ s β φ p) +
          c₁ * (vP μ s β φ p * p + vAlpha μ s β φ p * alphaParam μ s β φ p) +
          c₂ * (vP μ s β φ p * φ p + vAlpha μ s β φ p * φ (alphaParam μ s β φ p)) := by
        rw [h1, h2, h3, mul_one]
    _ = _ := by ring

section KeyExtremalQuantities

variable {μ s β : ℝ} {φ : ℝ → ℝ}
  (hμ : 0 < μ) (hμβ : μ < β)
  (hconv : StrictConvexOn ℝ (Icc 0 β) φ) (hdiff : DifferentiableOn ℝ φ (Icc 0 β))
  (hs_lo : φ μ < s) (hs_hi : (s - φ 0) / μ < (φ β - φ 0) / β)

include hμ hμβ hconv hdiff hs_lo hs_hi

private theorem supTail_dual_mid {p : ℝ} {P : Measure ℝ}
    (hp : p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ)) (hP : P ∈ ambiguitySet μ s β φ) :
    P.real (Ici p) ≤ wP μ s β φ p + wBeta μ s β φ p := by
  have hcont := hdiff.continuousOn
  have hp0 : 0 < p := (tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi).1.trans_le hp.1
  have hpβ : p < β := hp.2.trans_lt (tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi).2
  have hβ : 0 < β := hμ.trans hμβ
  have hden : 0 < threePointDenom β φ p := threePointDenom_pos hp0 hpβ hconv
  let D := threePointDenom β φ p
  let c₀ := φ 0 * (β - p) / D
  let c₁ := (φ β - φ p) / D
  let c₂ := (p - β) / D
  let F : ℝ → ℝ := fun x ↦ c₀ + c₁ * x + c₂ * φ x
  have hF0 : F 0 = 0 := by dsimp [F, c₀, c₁, c₂]; ring
  have hFp : F p = 1 := by
    have hne : D ≠ 0 := hden.ne'
    dsimp [F, c₀, c₁, c₂]; field_simp; dsimp [D]; rw [threePointDenom_def]; ring
  have hFβ : F β = 1 := by
    have hne : D ≠ 0 := hden.ne'
    dsimp [F, c₀, c₁, c₂]; field_simp; dsimp [D]; rw [threePointDenom_def]; ring
  have hFconc : ConcaveOn ℝ (Icc 0 β) F :=
    concaveOn_affine_add_mul hconv.convexOn c₀ c₁
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
  have hdom : ∀ x ∈ Icc 0 β, (if p ≤ x then (1 : ℝ) else 0) ≤ c₀ + c₁ * x + c₂ * φ x := by
    intro x hx
    change (if p ≤ x then (1 : ℝ) else 0) ≤ F x
    split_ifs with hpx
    · exact concaveOn_ge_on_Icc hFconc ⟨hp0.le, hpβ.le⟩ ⟨hβ.le, le_rfl⟩ ⟨hpx, hx.2⟩ hFp.ge hFβ.ge
    · exact concaveOn_ge_on_Icc hFconc ⟨le_rfl, hβ.le⟩ ⟨hp0.le, hpβ.le⟩
        ⟨hx.1, le_of_not_ge hpx⟩ hF0.ge (by linarith [hFp])
  rcases (mem_ambiguitySet_iff.mp hP) with ⟨hprob, hsupp, hφ, hmean, hdisp⟩
  have hdual := measureReal_Ici_le_of_dual hsupp hφ hdom
  rw [hmean, hdisp, dual_obj_threePoint (μ := μ) (s := s) hden.ne'] at hdual
  change P.real (Ici p) ≤ wZero μ s β φ p * F 0 + wP μ s β φ p * F p +
    wBeta μ s β φ p * F β at hdual
  rw [hF0, hFp, hFβ] at hdual
  linarith

private theorem supTail_dual_high {p : ℝ} {P : Measure ℝ}
    (hp : p ∈ Icc (tauTwo μ s β φ) β) (hP : P ∈ ambiguitySet μ s β φ) :
    P.real (Ici p) ≤ vP μ s β φ p := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hα := alphaParam_mem_high hμ hμβ hconv hcont hs_lo hs_hi hp
  let a := alphaParam μ s β φ p
  have hap : a < p := lt_of_le_of_lt hα.2 (hτ₁.2.trans (hτ₂.1.trans_le hp.1))
  have ha_mem : a ∈ Icc 0 β := ⟨hα.1, hα.2.trans (hτ₁.2.le.trans hμβ.le)⟩
  have hp_mem : p ∈ Icc 0 β := ⟨hμ.le.trans (hτ₂.1.le.trans hp.1), hp.2⟩
  let d := derivWithin φ (Icc 0 β) a
  let D := φ p - φ a - d * (p - a)
  have hD : 0 < D := by
    have hlt := strict_supporting_line hconv hdiff ha_mem hp_mem hap.ne'
    dsimp [D, d]; linarith
  let c₀ := (d * a - φ a) / D
  let c₁ := -d / D
  let c₂ := 1 / D
  let F : ℝ → ℝ := fun x ↦ c₀ + c₁ * x + c₂ * φ x
  have hF_eq : ∀ x, F x = (φ x - φ a - d * (x - a)) / D := fun x ↦ by
    dsimp [F, c₀, c₁, c₂]; ring
  have hFa : F a = 0 := by rw [hF_eq]; simp
  have hFp : F p = 1 := by rw [hF_eq]; exact div_self hD.ne'
  have hFconv : ConvexOn ℝ (Icc 0 β) F :=
    convexOn_affine_add_mul hconv.convexOn c₀ c₁ (div_nonneg zero_le_one hD.le)
  have hdom : ∀ x ∈ Icc 0 β, (if p ≤ x then (1 : ℝ) else 0) ≤ c₀ + c₁ * x + c₂ * φ x := by
    intro x hx
    change (if p ≤ x then (1 : ℝ) else 0) ≤ F x
    split_ifs with hpx
    · exact convexOn_one_le_right hFconv ha_mem hx hap hpx hFa hFp
    · rw [hF_eq]
      exact div_nonneg (by linarith [supporting_line hconv hdiff ha_mem hx]) hD.le
  rcases (mem_ambiguitySet_iff.mp hP) with ⟨hprob, hsupp, hφ, hmean, hdisp⟩
  have hdual := measureReal_Ici_le_of_dual hsupp hφ hdom
  rw [hmean, hdisp, dual_obj_twoPoint hap.ne
    (alphaParam_eq_high hμ hμβ hconv hcont hs_lo hs_hi hp)] at hdual
  change P.real (Ici p) ≤ vP μ s β φ p * F p + vAlpha μ s β φ p * F a at hdual
  rw [hFp, hFa] at hdual
  linarith

/-- Best-case tail probability `sup_{P ∈ P(μ, s, β, φ)} P(X ≥ p)` equals `supTailFormula` on
`(0, β]`. -/
theorem supTail_ambiguitySet {p : ℝ} (hp : p ∈ Ioc 0 β) :
    supTail (ambiguitySet μ s β φ) p = supTailFormula μ s β φ p := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ := tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi
  have hne : ((fun P : Measure ℝ ↦ P.real (Ici p)) '' ambiguitySet μ s β φ).Nonempty :=
    ⟨_, ⟨twoPointDist μ s β φ 0,
      twoPointDist_mem_low hμ hμβ hconv hcont hs_lo hs_hi ⟨le_rfl, hτ₁.1.le⟩, rfl⟩⟩
  apply le_antisymm
  · rw [supTail_def]
    refine csSup_le hne ?_
    rintro _ ⟨P, hP, rfl⟩
    by_cases hp₁ : p ≤ tauOne μ s β φ
    · rw [supTailFormula_low hp₁]
      rcases (mem_ambiguitySet_iff.mp hP) with ⟨hprob, _, _, _, _⟩
      exact measureReal_Ici_le_one P p
    · push Not at hp₁
      by_cases hp₂ : p ≤ tauTwo μ s β φ
      · rw [supTailFormula_mid hp₁ hp₂]
        exact supTail_dual_mid hμ hμβ hconv hdiff hs_lo hs_hi ⟨hp₁.le, hp₂⟩ hP
      · push Not at hp₂
        rw [supTailFormula_high hτ.le hp₂]
        exact supTail_dual_high hμ hμβ hconv hdiff hs_lo hs_hi ⟨hp₂.le, hp.2⟩ hP
  · by_cases hp₁ : p ≤ tauOne μ s β φ
    · rw [supTailFormula_low hp₁]
      have hp_mem : p ∈ Icc 0 (tauOne μ s β φ) := ⟨hp.1.le, hp₁⟩
      have hP := twoPointDist_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp_mem
      have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp_mem
      have hvp := vP_pos_low hμ hμβ hconv hcont hs_lo hs_hi hp_mem
      have hvα := vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi hp_mem
      have hpα : p < alphaParam μ s β φ p := lt_of_le_of_lt hp₁ (hτ.trans_le hα.1)
      have htail : (twoPointDist μ s β φ p).real (Ici p) = 1 := by
        rw [twoPointDist_def, twoPointMeasure_real_Ici hvp.le hvα.le]
        simp [hpα.le, vP_add_vAlpha hpα.ne']
      exact htail ▸ measureReal_Ici_le_supTail hP
    · push Not at hp₁
      by_cases hp₂ : p ≤ tauTwo μ s β φ
      · rw [supTailFormula_mid hp₁ hp₂]
        have hp_mem : p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ) := ⟨hp₁.le, hp₂⟩
        have hP := threePointDist_mem_ambiguitySet hμ hμβ hconv hcont hs_lo hs_hi hp_mem
        rcases threePointWeights_nonneg hμ hμβ hconv hcont hs_lo hs_hi hp_mem with ⟨hw0, hwp, hwβ⟩
        have htail : (threePointDist μ s β φ p).real (Ici p) =
            wP μ s β φ p + wBeta μ s β φ p := by
          rw [threePointDist_def, threePointMeasure_real_Ici hw0 hwp hwβ]
          simp [not_le.mpr hp.1, hp.2]
        exact htail ▸ measureReal_Ici_le_supTail hP
      · push Not at hp₂
        rw [supTailFormula_high hτ.le hp₂]
        have hp_mem : p ∈ Icc (tauTwo μ s β φ) β := ⟨hp₂.le, hp.2⟩
        have hP := twoPointDist_mem_high hμ hμβ hconv hcont hs_lo hs_hi hp_mem
        have hα := alphaParam_mem_high hμ hμβ hconv hcont hs_lo hs_hi hp_mem
        have hvp := vP_pos_high hμ hμβ hconv hcont hs_lo hs_hi hp_mem
        have hvα := vAlpha_pos_high hμ hμβ hconv hcont hs_lo hs_hi hp_mem
        have hαp : alphaParam μ s β φ p < p := hα.2.trans_lt (hτ.trans hp₂)
        have htail : (twoPointDist μ s β φ p).real (Ici p) = vP μ s β φ p := by
          rw [twoPointDist_def, twoPointMeasure_real_Ici hvp.le hvα.le]
          simp [not_le.mpr hαp]
        exact htail ▸ measureReal_Ici_le_supTail hP

/-- Continuity of the best-case tail probability `supTail (ambiguitySet μ s β φ)` on `(0, β]`. -/
theorem continuousOn_supTail :
    ContinuousOn (supTail (ambiguitySet μ s β φ)) (Ioc 0 β) :=
  ((continuousOn_supTailFormula hμ hμβ hconv hdiff.continuousOn hs_lo hs_hi).mono
    Ioc_subset_Icc_self).congr
    fun _ hp ↦ supTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp

/-- Strict positivity of the best-case tail probability on `(0, β]`. -/
theorem supTail_ambiguitySet_pos {p : ℝ} (hp : p ∈ Ioc 0 β) :
    0 < supTail (ambiguitySet μ s β φ) p := by
  have hcont := hdiff.continuousOn
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ := tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi
  rw [supTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp]
  by_cases hp₁ : p ≤ tauOne μ s β φ
  · rw [supTailFormula_low hp₁]; exact zero_lt_one
  · push Not at hp₁
    by_cases hp₂ : p ≤ tauTwo μ s β φ
    · rw [supTailFormula_mid hp₁ hp₂]
      have hwp := wP_pos hμ hμβ hconv hs_hi hp.1 (hp₂.trans_lt hτ₂.2)
      have hwβ := (threePointWeights_nonneg hμ hμβ hconv hcont hs_lo hs_hi ⟨hp₁.le, hp₂⟩).2.2
      linarith
    · push Not at hp₂
      rw [supTailFormula_high hτ.le hp₂]
      exact vP_pos_high hμ hμβ hconv hcont hs_lo hs_hi ⟨hp₂.le, hp.2⟩

private theorem infTail_dual_low {p : ℝ} {P : Measure ℝ}
    (hp : p ∈ Icc 0 (tauOne μ s β φ)) (hP : P ∈ ambiguitySet μ s β φ) :
    vAlpha μ s β φ p ≤ P.real (Ici p) := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp
  let a := alphaParam μ s β φ p
  have hpa : p < a := lt_of_le_of_lt hp.2 (hτ₁.2.trans (hτ₂.1.trans_le hα.1))
  have ha_mem : a ∈ Icc 0 β := ⟨hμ.le.trans (hτ₂.1.le.trans hα.1), hα.2⟩
  have hp_mem : p ∈ Icc 0 β := ⟨hp.1, hp.2.trans (hτ₁.2.le.trans hμβ.le)⟩
  let d := derivWithin φ (Icc 0 β) a
  let D := φ p - φ a - d * (p - a)
  have hD : 0 < D := by
    have hlt := strict_supporting_line hconv hdiff ha_mem hp_mem hpa.ne
    dsimp [D, d]; linarith
  let c₀ := (φ p - d * p) / D
  let c₁ := d / D
  let c₂ := -1 / D
  let F : ℝ → ℝ := fun x ↦ c₀ + c₁ * x + c₂ * φ x
  have hF_eq : ∀ x, F x = 1 - (φ x - φ a - d * (x - a)) / D := fun x ↦ by
    have hne : D ≠ 0 := hD.ne'
    dsimp [F, c₀, c₁, c₂]; field_simp; dsimp [D]; ring
  have hFa : F a = 1 := by rw [hF_eq]; simp
  have hFp : F p = 0 := by rw [hF_eq, div_self hD.ne', sub_self]
  have hFconc : ConcaveOn ℝ (Icc 0 β) F :=
    concaveOn_affine_add_mul hconv.convexOn c₀ c₁
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hD.le)
  have hdom : ∀ x ∈ Icc 0 β, c₀ + c₁ * x + c₂ * φ x ≤ if p < x then (1 : ℝ) else 0 := by
    intro x hx
    change F x ≤ if p < x then (1 : ℝ) else 0
    split_ifs with hpx
    · rw [hF_eq]
      have hnn : 0 ≤ (φ x - φ a - d * (x - a)) / D :=
        div_nonneg (by linarith [supporting_line hconv hdiff ha_mem hx]) hD.le
      linarith
    · exact concaveOn_nonpos_left hFconc hx ha_mem (le_of_not_gt hpx) hpa hFp hFa
  rcases (mem_ambiguitySet_iff.mp hP) with ⟨hprob, hsupp, hφ, hmean, hdisp⟩
  have hdual := dual_le_measureReal_Ioi hsupp hφ hdom
  rw [hmean, hdisp, dual_obj_twoPoint hpa.ne'
    (alphaParam_eq_low hμ hμβ hconv hcont hs_lo hs_hi hp)] at hdual
  change vP μ s β φ p * F p + vAlpha μ s β φ p * F a ≤ P.real (Ioi p) at hdual
  rw [hFp, hFa] at hdual
  exact (show vAlpha μ s β φ p ≤ P.real (Ioi p) by linarith).trans
    (measureReal_mono Ioi_subset_Ici_self)

private theorem infTail_dual_mid {p : ℝ} {P : Measure ℝ}
    (hp : p ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ)) (hP : P ∈ ambiguitySet μ s β φ) :
    wBeta μ s β φ p ≤ P.real (Ici p) := by
  have hcont := hdiff.continuousOn
  have hp0 : 0 < p := (tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi).1.trans_le hp.1
  have hpβ : p < β := hp.2.trans_lt (tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi).2
  have hβ : 0 < β := hμ.trans hμβ
  have hden : 0 < threePointDenom β φ p := threePointDenom_pos hp0 hpβ hconv
  let D := threePointDenom β φ p
  let c₀ := (-p * φ 0) / D
  let c₁ := (φ 0 - φ p) / D
  let c₂ := p / D
  let F : ℝ → ℝ := fun x ↦ c₀ + c₁ * x + c₂ * φ x
  have hF0 : F 0 = 0 := by dsimp [F, c₀, c₁, c₂]; ring
  have hFp : F p = 0 := by dsimp [F, c₀, c₁, c₂]; ring
  have hFβ : F β = 1 := by
    have hne : D ≠ 0 := hden.ne'
    dsimp [F, c₀, c₁, c₂]; field_simp; dsimp [D]; rw [threePointDenom_def]; ring
  have hFconv : ConvexOn ℝ (Icc 0 β) F :=
    convexOn_affine_add_mul hconv.convexOn c₀ c₁ (div_nonneg hp0.le hden.le)
  have hdom : ∀ x ∈ Icc 0 β, c₀ + c₁ * x + c₂ * φ x ≤ if p < x then (1 : ℝ) else 0 := by
    intro x hx
    change F x ≤ if p < x then (1 : ℝ) else 0
    split_ifs with hpx
    · exact convexOn_le_on_Icc hFconv ⟨hp0.le, hpβ.le⟩ ⟨hβ.le, le_rfl⟩ ⟨hpx.le, hx.2⟩
        (by linarith [hFp]) hFβ.le
    · exact convexOn_le_on_Icc hFconv ⟨le_rfl, hβ.le⟩ ⟨hp0.le, hpβ.le⟩
        ⟨hx.1, le_of_not_gt hpx⟩ hF0.le hFp.le
  rcases (mem_ambiguitySet_iff.mp hP) with ⟨hprob, hsupp, hφ, hmean, hdisp⟩
  have hdual := dual_le_measureReal_Ioi hsupp hφ hdom
  rw [hmean, hdisp, dual_obj_threePoint (μ := μ) (s := s) hden.ne'] at hdual
  change wZero μ s β φ p * F 0 + wP μ s β φ p * F p +
    wBeta μ s β φ p * F β ≤ P.real (Ioi p) at hdual
  rw [hF0, hFp, hFβ] at hdual
  exact (show wBeta μ s β φ p ≤ P.real (Ioi p) by linarith).trans
    (measureReal_mono Ioi_subset_Ici_self)

private theorem twoPointDist_real_Ici_of_lt {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q < p)
    (hp₁ : p ≤ tauOne μ s β φ) :
    (twoPointDist μ s β φ q).real (Ici p) = vAlpha μ s β φ q := by
  have hcont := hdiff.continuousOn
  have hq_mem : q ∈ Icc 0 (tauOne μ s β φ) := ⟨hq0, hqp.le.trans hp₁⟩
  have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hq_mem
  have hvp := vP_pos_low hμ hμβ hconv hcont hs_lo hs_hi hq_mem
  have hvα := vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi hq_mem
  have hpα : p ≤ alphaParam μ s β φ q :=
    hp₁.trans ((tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi).le.trans hα.1)
  rw [twoPointDist_def, twoPointMeasure_real_Ici hvp.le hvα.le]
  simp [not_le.mpr hqp, hpα]

/-- Worst-case tail probability `inf_{P ∈ P(μ, s, β, φ)} P(X ≥ p)` equals `infTailFormula` on
`(0, β]`. -/
theorem infTail_ambiguitySet {p : ℝ} (hp : p ∈ Ioc 0 β) :
    infTail (ambiguitySet μ s β φ) p = infTailFormula μ s β φ p := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ := tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi
  have hne : ((fun P : Measure ℝ ↦ P.real (Ici p)) '' ambiguitySet μ s β φ).Nonempty :=
    ⟨_, ⟨twoPointDist μ s β φ 0,
      twoPointDist_mem_low hμ hμβ hconv hcont hs_lo hs_hi ⟨le_rfl, hτ₁.1.le⟩, rfl⟩⟩
  apply le_antisymm
  · by_cases hp₁ : p ≤ tauOne μ s β φ
    · rw [infTailFormula_low hp₁]
      refine ge_of_tendsto
        (tendsto_nhdsLT_Icc (continuousOn_vAlpha_low hμ hμβ hconv hcont hs_lo hs_hi) hp.1 hp₁)
        (eventually_of_mem (Ioo_mem_nhdsLT hp.1) fun q hq ↦ ?_)
      have hP := twoPointDist_mem_low hμ hμβ hconv hcont hs_lo hs_hi ⟨hq.1.le, hq.2.le.trans hp₁⟩
      exact twoPointDist_real_Ici_of_lt hμ hμβ hconv hdiff hs_lo hs_hi hq.1.le hq.2 hp₁ ▸
        infTail_le_measureReal_Ici hP
    · push Not at hp₁
      by_cases hp₂ : p ≤ tauTwo μ s β φ
      · rw [infTailFormula_mid hp₁ hp₂]
        refine ge_of_tendsto
          (tendsto_nhdsLT_Icc (continuousOn_wBeta hμ hμβ hconv hcont hs_lo hs_hi) hp₁ hp₂)
          (eventually_of_mem (Ioo_mem_nhdsLT hp₁) fun q hq ↦ ?_)
        have hq_mem : q ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ) := ⟨hq.1.le, hq.2.le.trans hp₂⟩
        have hP := threePointDist_mem_ambiguitySet hμ hμβ hconv hcont hs_lo hs_hi hq_mem
        rcases threePointWeights_nonneg hμ hμβ hconv hcont hs_lo hs_hi hq_mem with ⟨hw0, hwp, hwβ⟩
        have htail : (threePointDist μ s β φ q).real (Ici p) = wBeta μ s β φ q := by
          rw [threePointDist_def, threePointMeasure_real_Ici hw0 hwp hwβ]
          simp [not_le.mpr hp.1, not_le.mpr hq.2, hp.2]
        exact htail ▸ infTail_le_measureReal_Ici hP
      · push Not at hp₂
        rw [infTailFormula_high hτ.le hp₂]
        have h0_mem : (0 : ℝ) ∈ Icc 0 (tauOne μ s β φ) := ⟨le_rfl, hτ₁.1.le⟩
        have hP := twoPointDist_mem_low hμ hμβ hconv hcont hs_lo hs_hi h0_mem
        have hvp := vP_pos_low hμ hμβ hconv hcont hs_lo hs_hi h0_mem
        have hvα := vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi h0_mem
        have htail : (twoPointDist μ s β φ 0).real (Ici p) = 0 := by
          rw [twoPointDist_def, twoPointMeasure_real_Ici hvp.le hvα.le,
            alphaParam_zero hμ hμβ hconv hcont hs_lo hs_hi]
          simp [not_le.mpr hp.1, not_le.mpr hp₂]
        exact htail ▸ infTail_le_measureReal_Ici hP
  · rw [infTail_def]
    refine le_csInf hne ?_
    rintro _ ⟨P, hP, rfl⟩
    by_cases hp₁ : p ≤ tauOne μ s β φ
    · rw [infTailFormula_low hp₁]
      exact infTail_dual_low hμ hμβ hconv hdiff hs_lo hs_hi ⟨hp.1.le, hp₁⟩ hP
    · push Not at hp₁
      by_cases hp₂ : p ≤ tauTwo μ s β φ
      · rw [infTailFormula_mid hp₁ hp₂]
        exact infTail_dual_mid hμ hμβ hconv hdiff hs_lo hs_hi ⟨hp₁.le, hp₂⟩ hP
      · push Not at hp₂
        rw [infTailFormula_high hτ.le hp₂]
        exact measureReal_nonneg

/-- Continuity of the worst-case tail probability `infTail (ambiguitySet μ s β φ)` on `(0, β]`. -/
theorem continuousOn_infTail :
    ContinuousOn (infTail (ambiguitySet μ s β φ)) (Ioc 0 β) :=
  ((continuousOn_infTailFormula hμ hμβ hconv hdiff.continuousOn hs_lo hs_hi).mono
    Ioc_subset_Icc_self).congr
    fun _ hp ↦ infTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp

/-- Strict positivity of the worst-case tail probability on `(0, τ₂)`. -/
theorem infTail_ambiguitySet_pos {p : ℝ} (hp : p ∈ Ioo 0 (tauTwo μ s β φ)) :
    0 < infTail (ambiguitySet μ s β φ) p := by
  have hcont := hdiff.continuousOn
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  rw [infTail_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi ⟨hp.1, hp.2.le.trans hτ₂.2.le⟩]
  by_cases hp₁ : p ≤ tauOne μ s β φ
  · rw [infTailFormula_low hp₁]
    exact vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi ⟨hp.1.le, hp₁⟩
  · push Not at hp₁
    rw [infTailFormula_mid hp₁ hp.2.le]
    exact wBeta_pos_of_lt_tauTwo hμ hμβ hconv hcont hs_lo hs_hi hp.1 hp.2

private theorem condExpTail_dual_low {p : ℝ} {P : Measure ℝ}
    (hp : p ∈ Icc 0 (tauOne μ s β φ)) (hP : P ∈ ambiguitySet μ s β φ)
    (hpos : 0 < P.real (Ici p)) :
    condExpTail p P ≤ alphaParam μ s β φ p := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp
  let a := alphaParam μ s β φ p
  have hpa : p < a := lt_of_le_of_lt hp.2 (hτ₁.2.trans (hτ₂.1.trans_le hα.1))
  have ha_mem : a ∈ Icc 0 β := ⟨hμ.le.trans (hτ₂.1.le.trans hα.1), hα.2⟩
  have hp_mem : p ∈ Icc 0 β := ⟨hp.1, hp.2.trans (hτ₁.2.le.trans hμβ.le)⟩
  let d := derivWithin φ (Icc 0 β) a
  let m := (φ a - φ p) / (a - p)
  let D := d - m
  have hD : 0 < D := by
    have hlt := strict_supporting_line hconv hdiff ha_mem hp_mem hpa.ne
    have hdm : m < d := (div_lt_iff₀ (sub_pos.mpr hpa)).mpr (by linarith)
    dsimp [D, d, m]; linarith
  let c₀ := (m * p - φ p) / D
  let c₁ := -m / D
  let c₂ := 1 / D
  let G : ℝ → ℝ := fun x ↦ c₀ + c₁ * x + c₂ * φ x
  have hG_eq : ∀ x, G x = (φ x - φ p - m * (x - p)) / D := fun x ↦ by
    dsimp [G, c₀, c₁, c₂]; ring
  have hma : m * (a - p) = φ a - φ p := div_mul_cancel₀ _ (sub_pos.mpr hpa).ne'
  have hGp : G p = 0 := by rw [hG_eq]; simp
  have hGa : G a = 0 := by rw [hG_eq, hma, sub_self, zero_div]
  have hGconv : ConvexOn ℝ (Icc 0 β) G :=
    convexOn_affine_add_mul hconv.convexOn c₀ c₁ (div_nonneg zero_le_one hD.le)
  have hdom : ∀ x ∈ Icc 0 β, indicator (Ici p) (fun t : ℝ ↦ t - a) x ≤ G x := by
    intro x hx
    by_cases hpx : p ≤ x
    · rw [indicator_of_mem (show x ∈ Ici p from hpx), hG_eq, le_div_iff₀ hD]
      have hsup := supporting_line hconv hdiff ha_mem hx
      have hsplit : m * (x - p) = m * (a - p) + m * (x - a) := by ring
      have hident : φ x - φ p - m * (x - p) - D * (x - a) = φ x - φ a - d * (x - a) := by
        rw [hsplit, hma]; dsimp [D]; ring
      linarith
    · rw [indicator_of_notMem (show x ∉ Ici p from hpx)]
      exact convexOn_nonneg_left hGconv hx ha_mem (le_of_not_ge hpx) hpa hGp hGa
  rcases (mem_ambiguitySet_iff.mp hP) with ⟨hprob, hsupp, hφ, hmean, hdisp⟩
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_of_support_Icc hsupp
  have hlhs_int : Integrable (indicator (Ici p) (fun t : ℝ ↦ t - a)) P :=
    (hid.sub (integrable_const a)).indicator measurableSet_Ici
  have hG01 : Integrable (fun x : ℝ ↦ c₀ + c₁ * x) P :=
    (integrable_const c₀).add (hid.const_mul c₁)
  have hG_int : Integrable G P := hG01.add (hφ.const_mul c₂)
  have hle := integral_mono_on_Icc hsupp hlhs_int hG_int hdom
  have hlhs_eq : ∫ x, indicator (Ici p) (fun t : ℝ ↦ t - a) x ∂P =
      (∫ x in Ici p, x ∂P) - a * P.real (Ici p) := by
    rw [integral_indicator measurableSet_Ici,
      integral_sub hid.integrableOn (integrableOn_const (by simp)),
      setIntegral_const, smul_eq_mul, mul_comm]
  have hrhs_eq : ∫ x, G x ∂P = 0 := by
    have hint : ∫ x, G x ∂P = c₀ + c₁ * μ + c₂ * s := by
      dsimp [G]
      rw [integral_add hG01 (hφ.const_mul c₂),
        integral_add (integrable_const c₀) (hid.const_mul c₁),
        integral_const, integral_const_mul, integral_const_mul, hmean, hdisp]
      simp [measureReal_def]
    rw [hint, dual_obj_twoPoint hpa.ne'
      (alphaParam_eq_low hμ hμβ hconv hcont hs_lo hs_hi hp)]
    change vP μ s β φ p * G p + vAlpha μ s β φ p * G a = 0
    rw [hGp, hGa]; ring
  rw [hlhs_eq, hrhs_eq] at hle
  rw [condExpTail_def, div_le_iff₀ hpos]
  linarith

/-- Best-case conditional tail expectation `sup_{P ∈ P(μ, s, β, φ)} E_P[X | X ≥ p]` equals
`supCondExpFormula` on `(0, β]`. -/
theorem supCondExp_ambiguitySet {p : ℝ} (hp : p ∈ Ioc 0 β) :
    supCondExp (ambiguitySet μ s β φ) p = supCondExpFormula μ s β φ p := by
  have hcont := hdiff.continuousOn
  have hτ₁ := tauOne_mem_Ioo hμ hμβ hcont hs_lo hs_hi
  have hτ := tauOne_lt_tauTwo hμ hμβ hcont hs_lo hs_hi
  by_cases hp₁ : p ≤ tauOne μ s β φ
  · rw [supCondExpFormula_low hp₁]
    have hp_mem : p ∈ Icc 0 (tauOne μ s β φ) := ⟨hp.1.le, hp₁⟩
    have hP₀ := twoPointDist_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp_mem
    have hα₀ := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hp_mem
    have hvp₀ := vP_pos_low hμ hμβ hconv hcont hs_lo hs_hi hp_mem
    have hvα₀ := vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi hp_mem
    have hpα₀ : p < alphaParam μ s β φ p := lt_of_le_of_lt hp₁ (hτ.trans_le hα₀.1)
    have htail₀ : 0 < (twoPointDist μ s β φ p).real (Ici p) := by
      rw [twoPointDist_def, twoPointMeasure_real_Ici hvp₀.le hvα₀.le]
      simp [hpα₀.le, vP_add_vAlpha hpα₀.ne']
    have hne : ((fun P : Measure ℝ ↦ condExpTail p P) ''
        {P ∈ ambiguitySet μ s β φ | 0 < P.real (Ici p)}).Nonempty :=
      ⟨_, ⟨twoPointDist μ s β φ p, ⟨hP₀, htail₀⟩, rfl⟩⟩
    apply le_antisymm
    · rw [supCondExp_def]
      refine csSup_le hne ?_
      rintro _ ⟨P, ⟨hP, hPpos⟩, rfl⟩
      exact condExpTail_dual_low hμ hμβ hconv hdiff hs_lo hs_hi hp_mem hP hPpos
    · refine le_of_tendsto
        (tendsto_nhdsLT_Icc (continuousOn_alphaParam_low hμ hμβ hconv hcont hs_lo hs_hi) hp.1 hp₁)
        (eventually_of_mem (Ioo_mem_nhdsLT hp.1) fun q hq ↦ ?_)
      have hq_mem : q ∈ Icc 0 (tauOne μ s β φ) := ⟨hq.1.le, hq.2.le.trans hp₁⟩
      have hP := twoPointDist_mem_low hμ hμβ hconv hcont hs_lo hs_hi hq_mem
      have hα := alphaParam_mem_low hμ hμβ hconv hcont hs_lo hs_hi hq_mem
      have hvp := vP_pos_low hμ hμβ hconv hcont hs_lo hs_hi hq_mem
      have hvα := vAlpha_pos_low hμ hμβ hconv hcont hs_lo hs_hi hq_mem
      have hpα : p ≤ alphaParam μ s β φ q := hp₁.trans (hτ.le.trans hα.1)
      have htail := twoPointDist_real_Ici_of_lt hμ hμβ hconv hdiff hs_lo hs_hi hq.1.le hq.2 hp₁
      have hce : condExpTail p (twoPointDist μ s β φ q) = alphaParam μ s β φ q := by
        rw [twoPointDist_def]
        exact condExpTail_twoPointMeasure_hi hvp.le hvα hq.2 hpα
      exact hce ▸ condExpTail_le_supCondExp hP (htail ▸ hvα)
  · push Not at hp₁
    rw [supCondExpFormula_high hp₁]
    let q := (tauOne μ s β φ + min p (tauTwo μ s β φ)) / 2
    have hτ₁_lt : tauOne μ s β φ < min p (tauTwo μ s β φ) := lt_min hp₁ hτ
    have hq_gt : tauOne μ s β φ < q := by dsimp [q]; linarith
    have hq_lt : q < min p (tauTwo μ s β φ) := by dsimp [q]; linarith
    have hqp : q < p := lt_of_lt_of_le hq_lt (min_le_left _ _)
    have hqτ₂ : q < tauTwo μ s β φ := lt_of_lt_of_le hq_lt (min_le_right _ _)
    have hq0 : 0 < q := hτ₁.1.trans hq_gt
    have hq_mem : q ∈ Icc (tauOne μ s β φ) (tauTwo μ s β φ) := ⟨hq_gt.le, hqτ₂.le⟩
    have hP := threePointDist_mem_ambiguitySet hμ hμβ hconv hcont hs_lo hs_hi hq_mem
    rcases threePointWeights_nonneg hμ hμβ hconv hcont hs_lo hs_hi hq_mem with ⟨hw0, hwp, _⟩
    have hwβ : 0 < wBeta μ s β φ q :=
      wBeta_pos_of_lt_tauTwo hμ hμβ hconv hcont hs_lo hs_hi hq0 hqτ₂
    have htail : (threePointDist μ s β φ q).real (Ici p) = wBeta μ s β φ q := by
      rw [threePointDist_def, threePointMeasure_real_Ici hw0 hwp hwβ.le]
      simp [not_le.mpr hp.1, not_le.mpr hqp, hp.2]
    have hce : condExpTail p (threePointDist μ s β φ q) = β := by
      rw [threePointDist_def]
      exact condExpTail_threePointMeasure_hi hq0.le hw0 hwp hwβ hqp hp.2
    have hne : ((fun P : Measure ℝ ↦ condExpTail p P) ''
        {P ∈ ambiguitySet μ s β φ | 0 < P.real (Ici p)}).Nonempty :=
      ⟨_, ⟨threePointDist μ s β φ q, ⟨hP, htail ▸ hwβ⟩, rfl⟩⟩
    apply le_antisymm
    · rw [supCondExp_def]
      refine csSup_le hne ?_
      rintro _ ⟨P, ⟨hP', hP'pos⟩, rfl⟩
      rcases (mem_ambiguitySet_iff.mp hP') with ⟨hprob, hsupp, _, _, _⟩
      exact condExpTail_le_beta hsupp hP'pos
    · calc β = condExpTail p (threePointDist μ s β φ q) := hce.symm
        _ ≤ supCondExp (ambiguitySet μ s β φ) p := condExpTail_le_supCondExp hP (htail ▸ hwβ)

/-- Continuity of the best-case conditional tail expectation `supCondExp (ambiguitySet μ s β φ)`
on `(0, β]`. -/
theorem continuousOn_supCondExp :
    ContinuousOn (supCondExp (ambiguitySet μ s β φ)) (Ioc 0 β) :=
  ((continuousOn_supCondExpFormula hμ hμβ hconv hdiff.continuousOn hs_lo hs_hi).mono
    Ioc_subset_Icc_self).congr
    fun _ hp ↦ supCondExp_ambiguitySet hμ hμβ hconv hdiff hs_lo hs_hi hp

end KeyExtremalQuantities

end Papers.arxiv_2509_06619
