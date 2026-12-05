module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Marcel T. Dje, Eyram A. K. Schwinger, and Benoit F.
Sehba, "Some inequalities for the beta function and its ratios", arXiv:2508.02327,
https://arxiv.org/abs/2508.02327. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_02327/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.BetaDeriv

/-!
# Parametric and Optimized Exponential Bounds for Beta-Function Ratios

Upper and lower exponential estimates for the beta-function ratio
`ProbabilityTheory.beta b y / ProbabilityTheory.beta a y` (`0 < a < b`, `0 < y`) from
Dje–Schwinger–Sehba (*Some inequalities for the beta function and its ratios*, `arXiv:2508.02327`,
`1_Revision_2_bis_final.tex`), together with an analytical
comparison against From–Ratnasingam's exponential bound.

Starting from the logarithmic beta integration-by-parts identity
`B(x, y + 1) + x ∂_x B(x, y + 1) = y ∫_0^1 t^x (1 - t)^(y - 1) log t dt`, concavity of `t ↦ log t`
yields the tangent-line bound `log t ≤ log c - 1 + t / c` (`c > 0`), while convexity of
`t ↦ t log t` yields `t log t ≥ (log c + 1) t - c` (`c > 0`). Integrating the resulting
logarithmic-derivative bounds from `a` to `b` and optimizing over `c > 0` establishes the upper
and lower exponential ratio bounds.

## Main declarations

- `Papers.arxiv_2508_02327.ratio_upper_exp_param`: parametric exponential upper bound on
  `beta b y / beta a y` for arbitrary `c > 0`.
- `Papers.arxiv_2508_02327.ratio_upper_exp_opt`: optimized exponential upper bound on
  `beta b y / beta a y` at `c = 1 - y / (b - a) * Real.log ((b + y + 1) / (a + y + 1))`.
- `Papers.arxiv_2508_02327.ratio_upper_exp_opt_lt_from317`: strict improvement of
  `ratio_upper_exp_opt` over From–Ratnasingam's exponential upper bound for all `0 < a < b` and
  `0 < y`.
- `Papers.arxiv_2508_02327.ratio_upper_exp_published_lt_from317_of_le_one`: comparison for the
  published formula with factor `((b + y) / (a + y)) ^ y` when `0 < y ≤ 1`.
- `Papers.arxiv_2508_02327.ratio_upper_exp_published_counterexample`: concrete witness
  `(a, b, y) = (1, 2, 1 / 2)` showing that the exponent `y` on `(b + y) / (a + y)` makes the
  unedited bound too small for `0 < y < 1`.
- `Papers.arxiv_2508_02327.ratio_upper_exp_published_of_one_le`: proof that the unedited bound
  with factor `((b + y) / (a + y)) ^ y` remains valid for `0 < a < b` and `1 ≤ y`.
- `Papers.arxiv_2508_02327.ratio_lower_exp_param`: parametric exponential lower bound on
  `beta b y / beta a y` for arbitrary `c > 0`.
- `Papers.arxiv_2508_02327.ratio_lower_exp_opt`: optimized exponential lower bound on
  `beta b y / beta a y` at `c = (b - a) / (b - a + y * Real.log (b / a))`.

## Source correspondence

Coverage of `1_Revision_2_bis_final.tex`:
- `\label{thm:main6}` (`\label{eq:main6}`, lines 594–625, repaired):
  `Papers.arxiv_2508_02327.ratio_upper_exp_param`,
  `Papers.arxiv_2508_02327.ratio_upper_exp_opt`,
  `Papers.arxiv_2508_02327.ratio_upper_exp_published_counterexample`,
  `Papers.arxiv_2508_02327.ratio_upper_exp_published_of_one_le`.
- `\label{rem:main6}` (lines 626–646):
  `Papers.arxiv_2508_02327.ratio_upper_exp_opt_lt_from317`,
  `Papers.arxiv_2508_02327.ratio_upper_exp_published_lt_from317_of_le_one`.
- `\label{thm:main7}` (`\label{eq:main7}`, lines 648–679):
  `Papers.arxiv_2508_02327.ratio_lower_exp_param`,
  `Papers.arxiv_2508_02327.ratio_lower_exp_opt`.

## Formalization Notes

In `\label{thm:main6}` (`\label{eq:main6}`, line 599, and `\label{eq:diffmain6}`, line 617),
dividing `B(x, y + 1) + x ∂_x B(x, y + 1) = (y / (x + y)) B(x, y) (y / (x + y) + x (ψ(x) -
ψ(x + y)))` by `x (y / (x + y)) B(x, y)` produces the partial-fraction term
`y / (x (x + y)) = 1 / x - 1 / (x + y)`. Moving this term to the right-hand side yields
`+ 1 / (x + y)` (as in `\label{eq:diffmain7}` on line 671) rather than `+ y / (x + y)` on line 617,
so the factor in `\label{eq:main6}` has exponent `1` (`(b + y) / (a + y)`) rather than `y`
(`((b + y) / (a + y)) ^ y`). For `0 < y < 1`, `((b + y) / (a + y)) ^ y < (b + y) / (a + y)` and
the unedited right-hand side fails at `(a, b, y) = (1, 2, 1 / 2)`
(`Papers.arxiv_2508_02327.ratio_upper_exp_published_counterexample`), whereas for `1 ≤ y`,
`(b + y) / (a + y) ≤ ((b + y) / (a + y)) ^ y` so the unedited upper bound still holds
(`Papers.arxiv_2508_02327.ratio_upper_exp_published_of_one_le`). Moreover, with the repaired
exponent `1`, the bound in `Papers.arxiv_2508_02327.ratio_upper_exp_opt` strictly improves
From–Ratnasingam's bound for every `0 < a < b` and `0 < y`
(`Papers.arxiv_2508_02327.ratio_upper_exp_opt_lt_from317`).
-/

public section

namespace Papers.arxiv_2508_02327

open MeasureTheory Set

/-! ### Private Calculus and Logarithmic-Integral Helpers -/

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 ≤ f' x) :
    MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt) hf'

private lemma strictMonoOn_of_hasDerivAt_pos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ interior D, 0 < f' x) :
    StrictMonoOn f D :=
  strictMonoOn_of_hasDerivWithinAt_pos hD
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).hasDerivWithinAt) hf'

private lemma hasDerivAt_log_add {c x : ℝ} (hx : x + c ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (t + c)) (1 / (x + c)) x := by
  refine (((hasDerivAt_id' x).add_const c).log hx).congr_deriv ?_
  ring

private lemma nonpole_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦ by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Integration-by-parts relation expressing `∫_0^1 t^x (1 - t)^(y - 1) log t dt` in terms of
`ProbabilityTheory.beta x y` and `Real.digamma x - Real.digamma (x + y)`. -/
private lemma beta_log_ibp_digamma {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ProbabilityTheory.beta x y / (x + y) *
        (y / (x + y) + x * (Real.digamma x - Real.digamma (x + y))) =
      ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 1) * Real.log t := by
  have hy1 : 0 < y + 1 := by linarith
  have hxy : 0 < x + y := add_pos hx hy
  have hibp := MeasureTheory.integral_beta_log_ibp hx (by linarith : -1 < y)
  have hint1 : ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ y =
      ProbabilityTheory.beta x (y + 1) := by
    simpa [add_sub_cancel_right] using TauCeti.integral_rpow_mul_one_sub_rpow hx hy1
  have hint2 : ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ y * Real.log t =
      ProbabilityTheory.beta x (y + 1) * (Real.digamma x - Real.digamma (x + (y + 1))) := by
    simpa [add_sub_cancel_right] using
      MeasureTheory.integral_rpow_mul_one_sub_rpow_mul_log hx hy1
  rw [hint1, hint2, ProbabilityTheory.beta_add_one_right_beta_deriv hy.ne' hxy.ne',
    show x + (y + 1) = (x + y) + 1 by ring,
    Real.digamma_apply_add_one (nonpole_of_pos hxy)] at hibp
  have hsimp : y / (x + y) * ProbabilityTheory.beta x y +
      x * (y / (x + y) * ProbabilityTheory.beta x y *
        (Real.digamma x - (Real.digamma (x + y) + 1 / (x + y)))) =
      y * (ProbabilityTheory.beta x y / (x + y) *
        (y / (x + y) + x * (Real.digamma x - Real.digamma (x + y)))) := by
    field_simp [hxy.ne']
    ring
  rw [hsimp] at hibp
  exact mul_left_cancel₀ hy.ne' hibp

/-! ### Section 1: Parametric and Optimized Exponential Upper Bounds -/

private lemma digamma_sub_le_of_pos {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    Real.digamma x - Real.digamma (x + y) ≤
      (Real.log c - 1 + 1 / c) - y * (1 / c) / (x + y + 1) - 1 / x + 1 / (x + y) := by
  let α : ℝ := Real.log c - 1
  let β : ℝ := 1 / c
  have hxy : 0 < x + y := add_pos hx hy
  have hxy1 : 0 < x + y + 1 := by linarith
  have hf_int : IntegrableOn (fun t : ℝ ↦ t ^ x * (1 - t) ^ (y - 1) * Real.log t)
      (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (MeasureTheory.intervalIntegrable_rpow_mul_rpow_sub_one_mul_log hx (by linarith))
  have hg1_int : IntegrableOn (fun t : ℝ ↦ t ^ x * (1 - t) ^ (y - 1))
      (Ioo (0 : ℝ) 1) volume := by
    simpa [add_sub_cancel_right] using
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨(by linarith : 0 < x + 1), hy⟩
  have hg2_int : IntegrableOn (fun t : ℝ ↦ t ^ (x + 1) * (1 - t) ^ (y - 1))
      (Ioo (0 : ℝ) 1) volume := by
    simpa [show x + 2 - 1 = x + 1 by ring] using
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨(by linarith : 0 < x + 2), hy⟩
  have hg_int : IntegrableOn
      (fun t : ℝ ↦ α * (t ^ x * (1 - t) ^ (y - 1)) + β * (t ^ (x + 1) * (1 - t) ^ (y - 1)))
      (Ioo (0 : ℝ) 1) volume :=
    (hg1_int.const_mul α).add (hg2_int.const_mul β)
  have hint_le : ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 1) * Real.log t ≤
      α * ProbabilityTheory.beta (x + 1) y + β * ProbabilityTheory.beta (x + 2) y := by
    have hmono : ∫ t in Ioo (0 : ℝ) 1, t ^ x * (1 - t) ^ (y - 1) * Real.log t ≤
        ∫ t in Ioo (0 : ℝ) 1,
          (α * (t ^ x * (1 - t) ^ (y - 1)) + β * (t ^ (x + 1) * (1 - t) ^ (y - 1))) := by
      refine setIntegral_mono_on hf_int hg_int measurableSet_Ioo fun t ht ↦ ?_
      have hlog : Real.log t ≤ α + β * t := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos ht.1 hc)
        rw [Real.log_div ht.1.ne' hc.ne'] at h1
        dsimp [α, β]
        linarith [show t / c = 1 / c * t by ring]
      have hker : 0 ≤ t ^ x * (1 - t) ^ (y - 1) :=
        mul_nonneg (Real.rpow_nonneg ht.1.le x) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      calc
        t ^ x * (1 - t) ^ (y - 1) * Real.log t
            ≤ t ^ x * (1 - t) ^ (y - 1) * (α + β * t) :=
          mul_le_mul_of_nonneg_left hlog hker
        _ = α * (t ^ x * (1 - t) ^ (y - 1)) + β * ((t ^ x * t) * (1 - t) ^ (y - 1)) := by ring
        _ = α * (t ^ x * (1 - t) ^ (y - 1)) + β * (t ^ (x + 1) * (1 - t) ^ (y - 1)) := by
          rw [← Real.rpow_add_one ht.1.ne' x]
    have h1 : ∫ t in Ioo (0 : ℝ) 1, t ^ x * (1 - t) ^ (y - 1) =
        ProbabilityTheory.beta (x + 1) y := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      simpa [add_sub_cancel_right] using
        TauCeti.integral_rpow_mul_one_sub_rpow (by linarith : 0 < x + 1) hy
    have h2 : ∫ t in Ioo (0 : ℝ) 1, t ^ (x + 1) * (1 - t) ^ (y - 1) =
        ProbabilityTheory.beta (x + 2) y := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      simpa [show x + 2 - 1 = x + 1 by ring] using
        TauCeti.integral_rpow_mul_one_sub_rpow (by linarith : 0 < x + 2) hy
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc
      ∫ t in Ioo (0 : ℝ) 1, t ^ x * (1 - t) ^ (y - 1) * Real.log t
          ≤ ∫ t in Ioo (0 : ℝ) 1,
              (α * (t ^ x * (1 - t) ^ (y - 1)) + β * (t ^ (x + 1) * (1 - t) ^ (y - 1))) := hmono
      _ = α * (∫ t in Ioo (0 : ℝ) 1, t ^ x * (1 - t) ^ (y - 1)) +
            β * (∫ t in Ioo (0 : ℝ) 1, t ^ (x + 1) * (1 - t) ^ (y - 1)) := by
          rw [integral_add (hg1_int.const_mul α) (hg2_int.const_mul β),
            integral_const_mul, integral_const_mul]
      _ = α * ProbabilityTheory.beta (x + 1) y + β * ProbabilityTheory.beta (x + 2) y := by
          rw [h1, h2]
  rw [← beta_log_ibp_digamma hx hy, show x + 2 = (x + 1) + 1 by ring,
    ProbabilityTheory.beta_add_one_left (a := x + 1) (by linarith) (by linarith),
    ProbabilityTheory.beta_add_one_left hx.ne' hxy.ne'] at hint_le
  have hB : 0 < ProbabilityTheory.beta x y := ProbabilityTheory.beta_pos hx hy
  have hfac : 0 < x * (ProbabilityTheory.beta x y / (x + y)) := by positivity
  have hrew : α * (x / (x + y) * ProbabilityTheory.beta x y) +
      β * ((x + 1) / (x + 1 + y) * (x / (x + y) * ProbabilityTheory.beta x y)) =
      x * (ProbabilityTheory.beta x y / (x + y)) *
        (α + β - y * β / (x + y + 1)) := by
    field_simp [hxy.ne', hxy1.ne', (show x + 1 + y = x + y + 1 by ring)]
    ring
  have hrew_lhs : ProbabilityTheory.beta x y / (x + y) *
      (y / (x + y) + x * (Real.digamma x - Real.digamma (x + y))) =
      x * (ProbabilityTheory.beta x y / (x + y)) *
        (1 / x - 1 / (x + y) + (Real.digamma x - Real.digamma (x + y))) := by
    field_simp [hx.ne', hxy.ne']
    ring
  rw [hrew, hrew_lhs] at hint_le
  have hdiv := le_of_mul_le_mul_left hint_le hfac
  dsimp [α, β] at hdiv ⊢
  linarith

/-- Parametric exponential upper bound on `ProbabilityTheory.beta b y / ProbabilityTheory.beta a y`
for `0 < a < b`, `0 < y`, and any tangent parameter `0 < c`. -/
theorem ratio_upper_exp_param {a b y c : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y)
    (hc : 0 < c) :
    ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ≤
      Real.exp ((Real.log c - 1 + 1 / c) * (b - a)) *
        ((a + y + 1) / (b + y + 1)) ^ (y * (1 / c)) * (a / b) * ((b + y) / (a + y)) := by
  have hb : 0 < b := lt_trans ha hab
  let s : ℝ := Real.log c - 1 + 1 / c
  let β : ℝ := 1 / c
  let G : ℝ → ℝ := fun x ↦
    s * x - y * β * Real.log (x + (y + 1)) - Real.log x + Real.log (x + y) -
      Real.log (ProbabilityTheory.beta x y)
  have hG_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G
      (s - y * β / (x + y + 1) - 1 / x + 1 / (x + y) -
        (Real.digamma x - Real.digamma (x + y))) x := fun x hx ↦ by
    have hx0 : 0 < x := hx
    have hd1 : HasDerivAt (fun t ↦ s * t) s x := by
      simpa using (hasDerivAt_id' x).const_mul s
    have hd2 := (hasDerivAt_log_add (c := y + 1) (x := x) (by linarith)).const_mul (y * β)
    have hd3 := Real.hasDerivAt_log hx0.ne'
    have hd4 := hasDerivAt_log_add (c := y) (x := x) (by linarith)
    have hd5 := ProbabilityTheory.hasDerivAt_log_beta_left hx0 hy
    refine ((((hd1.sub hd2).sub hd3).add hd4).sub hd5).congr_deriv ?_
    rw [show x + (y + 1) = x + y + 1 by ring]
    ring
  have hmono : MonotoneOn G (Ioi 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioi 0) hG_deriv fun x hx ↦ by
      have hx0 : 0 < x := by simpa using hx
      have hle := digamma_sub_le_of_pos hx0 hy hc
      dsimp [s, β]
      linarith
  have hGab : G a ≤ G b := hmono ha hb hab.le
  have hBa : 0 < ProbabilityTheory.beta a y := ProbabilityTheory.beta_pos ha hy
  have hBb : 0 < ProbabilityTheory.beta b y := ProbabilityTheory.beta_pos hb hy
  have hLHS : 0 < ProbabilityTheory.beta b y / ProbabilityTheory.beta a y := div_pos hBb hBa
  have hRHS : 0 < Real.exp (s * (b - a)) * ((a + y + 1) / (b + y + 1)) ^ (y * β) *
      (a / b) * ((b + y) / (a + y)) := by positivity
  refine (Real.log_le_log_iff hLHS hRHS).mp ?_
  rw [Real.log_div hBb.ne' hBa.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_div ha.ne' hb.ne',
    Real.log_div (by positivity) (by positivity)]
  dsimp [G] at hGab
  rw [show a + (y + 1) = a + y + 1 by ring, show b + (y + 1) = b + y + 1 by ring] at hGab
  linarith

private lemma opt_c_upper_bounds {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y)
    {s : ℝ} (hs : 0 ≤ s) :
    0 < 1 - y / (b - a) * Real.log ((b + y + s) / (a + y + s)) ∧
      1 - y / (b - a) * Real.log ((b + y + s) / (a + y + s)) < 1 := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hden : 0 < a + y + s := by linarith
  have hnum : 0 < b + y + s := by linarith
  have hgt1 : 1 < (b + y + s) / (a + y + s) := (one_lt_div hden).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((b + y + s) / (a + y + s)) := Real.log_pos hgt1
  have hlog_lt : Real.log ((b + y + s) / (a + y + s)) < (b - a) / (a + y + s) := by
    have h := Real.log_lt_sub_one_of_pos (div_pos hnum hden) hgt1.ne'
    have hsub : (b + y + s) / (a + y + s) - 1 = (b - a) / (a + y + s) := by
      field_simp [hden.ne']
      ring
    rwa [hsub] at h
  have hprod_lt : y / (b - a) * Real.log ((b + y + s) / (a + y + s)) < 1 := by
    calc
      y / (b - a) * Real.log ((b + y + s) / (a + y + s))
          < y / (b - a) * ((b - a) / (a + y + s)) :=
        mul_lt_mul_of_pos_left hlog_lt (div_pos hy hd)
      _ = y / (a + y + s) := by field_simp [hd.ne']
      _ < 1 := (div_lt_one hden).mpr (by linarith)
  have hprod_pos : 0 < y / (b - a) * Real.log ((b + y + s) / (a + y + s)) :=
    mul_pos (div_pos hy hd) hlog_pos
  exact ⟨by linarith, by linarith⟩

/-- Optimized exponential upper bound on `ProbabilityTheory.beta b y / ProbabilityTheory.beta a y`
for `0 < a < b` and `0 < y`, evaluated at the minimizing parameter
`c = 1 - y / (b - a) * Real.log ((b + y + 1) / (a + y + 1))`. -/
theorem ratio_upper_exp_opt {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    let c := 1 - y / (b - a) * Real.log ((b + y + 1) / (a + y + 1))
    let α := Real.log c - 1
    let β := 1 / c
    ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ≤
      Real.exp ((α + β) * (b - a)) * ((a + y + 1) / (b + y + 1)) ^ (y * β) *
        (a / b) * ((b + y) / (a + y)) := by
  intro c α β
  have hc : 0 < c := (opt_c_upper_bounds ha hab hy zero_le_one).1
  simpa [c, α, β, add_assoc] using ratio_upper_exp_param ha hab hy hc

/-! ### Section 2: Analytical Comparison with From–Ratnasingam's Bound and Counterexample -/

/-- For every `0 < a < b` and `0 < y`, the optimized exponential upper bound in
`ratio_upper_exp_opt` is strictly smaller than From–Ratnasingam's exponential upper bound. -/
theorem ratio_upper_exp_opt_lt_from317 {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    let c₁ := 1 - y / (b - a) * Real.log ((b + y + 1) / (a + y + 1))
    let α₁ := Real.log c₁ - 1
    let β₁ := 1 / c₁
    let c₂ := 1 - y / (b - a) * Real.log ((b + y) / (a + y))
    let α₂ := Real.log c₂ - 1
    let β₂ := 1 / c₂
    Real.exp ((α₁ + β₁) * (b - a)) * ((a + y + 1) / (b + y + 1)) ^ (y * β₁) *
        (a / b) * ((b + y) / (a + y)) <
      Real.exp ((α₂ + β₂) * (b - a)) * ((a + y) / (b + y)) ^ (y * β₂) := by
  intro c₁ α₁ β₁ c₂ α₂ β₂
  have hb : 0 < b := lt_trans ha hab
  have hd : 0 < b - a := sub_pos.mpr hab
  have hc₁_bd := opt_c_upper_bounds ha hab hy zero_le_one
  have hc₂_bd : 0 < c₂ ∧ c₂ < 1 := by
    simpa [c₂] using opt_c_upper_bounds ha hab hy le_rfl
  have hc₁ : 0 < c₁ := hc₁_bd.1
  have hc₂ : 0 < c₂ := hc₂_bd.1
  have h1mc₂ : 0 < 1 - c₂ := sub_pos.mpr hc₂_bd.2
  -- Step 1: `c₁` minimizes `c ↦ (log c - 1 + 1 / c) * (b - a) - (y / c) * log ((b+y+1)/(a+y+1))`.
  have hmin : (α₁ + β₁) * (b - a) + y * β₁ * Real.log ((a + y + 1) / (b + y + 1)) ≤
      (α₂ + β₂) * (b - a) + y * β₂ * Real.log ((a + y + 1) / (b + y + 1)) := by
    have hlog_inv : Real.log ((a + y + 1) / (b + y + 1)) =
        -Real.log ((b + y + 1) / (a + y + 1)) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      ring
    have hrel : y * Real.log ((b + y + 1) / (a + y + 1)) = (b - a) * (1 - c₁) := by
      dsimp [c₁]
      field_simp [hd.ne']
      ring
    have hle := Real.log_le_sub_one_of_pos (div_pos hc₁ hc₂)
    rw [Real.log_div hc₁.ne' hc₂.ne'] at hle
    have hdiff : ((α₂ + β₂) * (b - a) + y * β₂ * Real.log ((a + y + 1) / (b + y + 1))) -
        ((α₁ + β₁) * (b - a) + y * β₁ * Real.log ((a + y + 1) / (b + y + 1))) =
        (b - a) * (c₁ / c₂ - 1 - (Real.log c₁ - Real.log c₂)) := by
      rw [hlog_inv]
      dsimp [α₁, β₁, α₂, β₂]
      calc
        (Real.log c₂ - 1 + 1 / c₂) * (b - a) +
            y * (1 / c₂) * -Real.log ((b + y + 1) / (a + y + 1)) -
            ((Real.log c₁ - 1 + 1 / c₁) * (b - a) +
              y * (1 / c₁) * -Real.log ((b + y + 1) / (a + y + 1)))
            = (Real.log c₂ - 1 + 1 / c₂) * (b - a) -
                (y * Real.log ((b + y + 1) / (a + y + 1))) / c₂ -
              ((Real.log c₁ - 1 + 1 / c₁) * (b - a) -
                (y * Real.log ((b + y + 1) / (a + y + 1))) / c₁) := by ring
        _ = (Real.log c₂ - 1 + 1 / c₂) * (b - a) - ((b - a) * (1 - c₁)) / c₂ -
              ((Real.log c₁ - 1 + 1 / c₁) * (b - a) - ((b - a) * (1 - c₁)) / c₁) := by rw [hrel]
        _ = (b - a) * (c₁ / c₂ - 1 - (Real.log c₁ - Real.log c₂)) := by
              field_simp [hc₁.ne', hc₂.ne']
              ring
    have hnonneg : 0 ≤ (b - a) * (c₁ / c₂ - 1 - (Real.log c₁ - Real.log c₂)) :=
      mul_nonneg hd.le (by linarith)
    linarith
  -- Step 2: Strict Chebyshev comparison at `c₂` via explicit monotone primitive `Ω`.
  let m : ℝ := y * c₂ / (1 - c₂)
  have hm : 0 < m := div_pos (mul_pos hy hc₂) h1mc₂
  have hmy : m + y = y / (1 - c₂) := by
    dsimp [m]
    field_simp [h1mc₂.ne']
    ring
  have hmy_pos : 0 < m + y := add_pos hm hy
  let gm : ℝ := y / (m * (m + y))
  let Ω : ℝ → ℝ := fun x ↦
    c₂ * (Real.log x - Real.log (x + y)) + gm * ((1 - c₂) * x - y * Real.log (x + y)) -
      y * (Real.log (x + y) - Real.log (x + (y + 1)))
  let dΩ : ℝ → ℝ := fun x ↦
    c₂ * (1 / x - 1 / (x + y)) + gm * ((1 - c₂) - y / (x + y)) -
      y * (1 / (x + y) - 1 / (x + y + 1))
  have hΩ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt Ω (dΩ x) x := fun x hx ↦ by
    have hx0 : 0 < x := hx
    have h1 := ((Real.hasDerivAt_log hx0.ne').sub
      (hasDerivAt_log_add (c := y) (x := x) (by linarith))).const_mul c₂
    have h2a : HasDerivAt (fun t ↦ (1 - c₂) * t) (1 - c₂) x := by
      simpa using (hasDerivAt_id' x).const_mul (1 - c₂)
    have h2 := (h2a.sub
      ((hasDerivAt_log_add (c := y) (x := x) (by linarith)).const_mul y)).const_mul gm
    have h3 := ((hasDerivAt_log_add (c := y) (x := x) (by linarith)).sub
      (hasDerivAt_log_add (c := y + 1) (x := x) (by linarith))).const_mul y
    refine ((h1.add h2).sub h3).congr_deriv ?_
    dsimp [dΩ]
    rw [show x + (y + 1) = x + y + 1 by ring]
    ring
  have hΩ_pos : ∀ x ∈ interior (Ioi (0 : ℝ)), 0 < dΩ x := fun x hx ↦ by
    have hx0 : 0 < x := by simpa using hx
    have hxy : 0 < x + y := add_pos hx0 hy
    have hxy1 : 0 < x + y + 1 := by linarith
    have hc₂_eq : c₂ = m / (m + y) := by
      rw [hmy]
      dsimp [m]
      field_simp [hy.ne', h1mc₂.ne']
    have hcheb : c₂ * (1 / x - 1 / (x + y)) + gm * ((1 - c₂) - y / (x + y)) - y / (x + y) ^ 2 =
        y ^ 2 * (x - m) ^ 2 * (x + m + y) / (x * m * (x + y) ^ 2 * (m + y) ^ 2) := by
      dsimp [gm]
      rw [hc₂_eq]
      field_simp [hx0.ne', hm.ne', hxy.ne', hmy_pos.ne']
      ring
    have hcheb_nonneg :
        0 ≤ c₂ * (1 / x - 1 / (x + y)) + gm * ((1 - c₂) - y / (x + y)) - y / (x + y) ^ 2 := by
      rw [hcheb]
      positivity
    have hstrict : y * (1 / (x + y) - 1 / (x + y + 1)) < y / (x + y) ^ 2 := by
      have hdiff : y / (x + y) ^ 2 - y * (1 / (x + y) - 1 / (x + y + 1)) =
          y / ((x + y) ^ 2 * (x + y + 1)) := by
        field_simp [hxy.ne', hxy1.ne']
        ring
      linarith [show 0 < y / ((x + y) ^ 2 * (x + y + 1)) by positivity]
    dsimp [dΩ]
    linarith
  have hΩ_ab : Ω a < Ω b :=
    strictMonoOn_of_hasDerivAt_pos (convex_Ioi 0) hΩ_deriv hΩ_pos ha hb hab
  have hcancel_gm : (1 - c₂) * (b - a) - y * (Real.log (b + y) - Real.log (a + y)) = 0 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    dsimp [c₂]
    field_simp [hd.ne']
    ring
  have hΩ_diff : Ω b - Ω a =
      c₂ * (Real.log (b / a) - Real.log ((b + y) / (a + y))) -
        y * (Real.log ((b + y) / (a + y)) - Real.log ((b + y + 1) / (a + y + 1))) := by
    have hlin : (1 - c₂) * b - y * Real.log (b + y) - ((1 - c₂) * a - y * Real.log (a + y)) =
        (1 - c₂) * (b - a) - y * (Real.log (b + y) - Real.log (a + y)) := by ring
    dsimp [Ω]
    rw [show b + (y + 1) = b + y + 1 by ring, show a + (y + 1) = a + y + 1 by ring,
      Real.log_div hb.ne' ha.ne', Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    calc
      c₂ * (Real.log b - Real.log (b + y)) + gm * ((1 - c₂) * b - y * Real.log (b + y)) -
          y * (Real.log (b + y) - Real.log (b + y + 1)) -
        (c₂ * (Real.log a - Real.log (a + y)) + gm * ((1 - c₂) * a - y * Real.log (a + y)) -
          y * (Real.log (a + y) - Real.log (a + y + 1)))
          = c₂ * (Real.log b - Real.log a - (Real.log (b + y) - Real.log (a + y))) +
              gm * ((1 - c₂) * b - y * Real.log (b + y) -
                ((1 - c₂) * a - y * Real.log (a + y))) -
              y * (Real.log (b + y) - Real.log (a + y) -
                (Real.log (b + y + 1) - Real.log (a + y + 1))) := by ring
      _ = c₂ * (Real.log b - Real.log a - (Real.log (b + y) - Real.log (a + y))) -
            y * (Real.log (b + y) - Real.log (a + y) -
              (Real.log (b + y + 1) - Real.log (a + y + 1))) := by
            rw [hlin, hcancel_gm, mul_zero, add_zero]
  have hstep2_mul : y * (Real.log ((b + y) / (a + y)) - Real.log ((b + y + 1) / (a + y + 1))) <
      c₂ * (Real.log (b / a) - Real.log ((b + y) / (a + y))) := by
    linarith
  have hstep2 : y * β₂ * Real.log ((a + y + 1) / (b + y + 1)) +
      Real.log (a / b) + Real.log ((b + y) / (a + y)) <
      y * β₂ * Real.log ((a + y) / (b + y)) := by
    have hdiv := (div_lt_iff₀' hc₂).mpr hstep2_mul
    have h1 : Real.log ((a + y + 1) / (b + y + 1)) = -Real.log ((b + y + 1) / (a + y + 1)) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      ring
    have h2 : Real.log ((a + y) / (b + y)) = -Real.log ((b + y) / (a + y)) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      ring
    have h3 : Real.log (a / b) = -Real.log (b / a) := by
      rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
      ring
    rw [h1, h2, h3]
    dsimp [β₂]
    have hrew : y * (Real.log ((b + y) / (a + y)) - Real.log ((b + y + 1) / (a + y + 1))) / c₂ =
        y * (1 / c₂) * Real.log ((b + y) / (a + y)) -
          y * (1 / c₂) * Real.log ((b + y + 1) / (a + y + 1)) := by ring
    linarith
  have hLHS : 0 < Real.exp ((α₁ + β₁) * (b - a)) * ((a + y + 1) / (b + y + 1)) ^ (y * β₁) *
      (a / b) * ((b + y) / (a + y)) := by positivity
  have hRHS : 0 < Real.exp ((α₂ + β₂) * (b - a)) * ((a + y) / (b + y)) ^ (y * β₂) := by
    positivity
  refine (Real.log_lt_log_iff hLHS hRHS).mp ?_
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow (by positivity)]
  linarith

/-- For `0 < a < b` and `0 < y ≤ 1`, the published expression with factor
`((b + y) / (a + y)) ^ y` is strictly smaller than From–Ratnasingam's exponential upper bound. -/
theorem ratio_upper_exp_published_lt_from317_of_le_one {a b y : ℝ} (ha : 0 < a) (hab : a < b)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    let c₁ := 1 - y / (b - a) * Real.log ((b + y + 1) / (a + y + 1))
    let α₁ := Real.log c₁ - 1
    let β₁ := 1 / c₁
    let c₂ := 1 - y / (b - a) * Real.log ((b + y) / (a + y))
    let α₂ := Real.log c₂ - 1
    let β₂ := 1 / c₂
    Real.exp ((α₁ + β₁) * (b - a)) * ((a + y + 1) / (b + y + 1)) ^ (y * β₁) *
        (a / b) * ((b + y) / (a + y)) ^ y <
      Real.exp ((α₂ + β₂) * (b - a)) * ((a + y) / (b + y)) ^ (y * β₂) := by
  intro c₁ α₁ β₁ c₂ α₂ β₂
  have hb : 0 < b := lt_trans ha hab
  have hc₁ : 0 < c₁ := (opt_c_upper_bounds ha hab hy0 zero_le_one).1
  have h1le : 1 ≤ (b + y) / (a + y) := (one_le_div (by positivity)).mpr (by linarith)
  have hpow_le : ((b + y) / (a + y)) ^ y ≤ (b + y) / (a + y) := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1le hy1
  have hfac_pos : 0 ≤ Real.exp ((α₁ + β₁) * (b - a)) *
      ((a + y + 1) / (b + y + 1)) ^ (y * β₁) * (a / b) := by positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le hfac_pos)
    (ratio_upper_exp_opt_lt_from317 ha hab hy0)

/-- Concrete counterexample at `(a, b, y) = (1, 2, 1 / 2)` showing that replacing the factor
`(b + y) / (a + y)` in `ratio_upper_exp_opt` by `((b + y) / (a + y)) ^ y` violates the upper bound
on `ProbabilityTheory.beta b y / ProbabilityTheory.beta a y`. -/
theorem ratio_upper_exp_published_counterexample :
    ∃ a b y : ℝ, 0 < a ∧ a < b ∧ 0 < y ∧
      let c := 1 - y / (b - a) * Real.log ((b + y + 1) / (a + y + 1))
      let α := Real.log c - 1
      let β := 1 / c
      Real.exp ((α + β) * (b - a)) * ((a + y + 1) / (b + y + 1)) ^ (y * β) *
          (a / b) * ((b + y) / (a + y)) ^ y <
        ProbabilityTheory.beta b y / ProbabilityTheory.beta a y := by
  refine ⟨1, 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro c α β
  have hc_bd : 0 < c ∧ c < 1 :=
    opt_c_upper_bounds (a := 1) (b := 2) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      zero_le_one
  have hc0 : 0 < c := hc_bd.1
  have hc1 : c < 1 := hc_bd.2
  -- First factor equals `c < 1`.
  have hexp_eq : Real.exp ((α + β) * (2 - 1)) *
      ((1 + 1 / 2 + 1 : ℝ) / (2 + 1 / 2 + 1)) ^ ((1 / 2 : ℝ) * β) = c := by
    have hpos : 0 < Real.exp ((α + β) * (2 - 1)) *
        ((1 + 1 / 2 + 1 : ℝ) / (2 + 1 / 2 + 1)) ^ ((1 / 2 : ℝ) * β) := by positivity
    refine Real.log_injOn_pos hpos hc0 ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_rpow (by positivity),
      Real.log_div (by positivity) (by positivity)]
    have hrel : (1 / 2 : ℝ) * (Real.log (2 + 1 / 2 + 1) - Real.log (1 + 1 / 2 + 1)) = 1 - c := by
      dsimp [c]
      rw [Real.log_div (by positivity) (by positivity)]
      ring
    dsimp [α, β]
    calc
      (Real.log c - 1 + 1 / c) * (2 - 1) +
          (1 / 2 : ℝ) * (1 / c) * (Real.log (1 + 1 / 2 + 1) - Real.log (2 + 1 / 2 + 1))
          = Real.log c - 1 + 1 / c -
              ((1 / 2 : ℝ) * (Real.log (2 + 1 / 2 + 1) - Real.log (1 + 1 / 2 + 1))) / c := by
            ring
      _ = Real.log c - 1 + 1 / c - (1 - c) / c := by rw [hrel]
      _ = Real.log c := by field_simp [hc0.ne']; ring
  -- Beta ratio at `(1, 2, 1 / 2)` equals `2 / 3`.
  have hbeta_ratio : ProbabilityTheory.beta 2 (1 / 2) / ProbabilityTheory.beta 1 (1 / 2) =
      2 / 3 := by
    have hB1 : ProbabilityTheory.beta 1 (1 / 2) ≠ 0 :=
      (ProbabilityTheory.beta_pos zero_lt_one (by norm_num)).ne'
    have hstep : ProbabilityTheory.beta 2 (1 / 2) =
        (2 / 3 : ℝ) * ProbabilityTheory.beta 1 (1 / 2) := by
      have h := ProbabilityTheory.beta_add_one_left (a := (1 : ℝ)) (b := 1 / 2)
        one_ne_zero (by norm_num)
      norm_num at h ⊢
      exact h
    rw [hstep, mul_div_cancel_right₀ _ hB1]
  -- Algebraic bound `(1 / 2) * (5 / 3) ^ (1 / 2) < 2 / 3` by squaring.
  have hrad_lt : ((1 : ℝ) / 2) * ((2 + 1 / 2 : ℝ) / (1 + 1 / 2)) ^ (1 / 2 : ℝ) < 2 / 3 := by
    have hfrac : (2 + 1 / 2 : ℝ) / (1 + 1 / 2) = 5 / 3 := by norm_num
    rw [hfrac]
    have hrpow_pos : 0 ≤ (5 / 3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hsq : ((5 / 3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 5 / 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 3)]
      norm_num
    nlinarith [sq_nonneg ((2 / 3 : ℝ) - (1 / 2) * (5 / 3 : ℝ) ^ (1 / 2 : ℝ))]
  rw [hexp_eq, hbeta_ratio]
  calc
    c * (1 / 2) * ((2 + 1 / 2 : ℝ) / (1 + 1 / 2)) ^ (1 / 2 : ℝ)
        = c * ((1 / 2) * ((2 + 1 / 2 : ℝ) / (1 + 1 / 2)) ^ (1 / 2 : ℝ)) := by ring
    _ < 1 * (2 / 3) := by
        exact mul_lt_mul'' hc1 hrad_lt hc0.le (by positivity)
    _ = 2 / 3 := one_mul _

/-- For `0 < a < b` and `1 ≤ y`, the unedited upper bound of Theorem `\label{thm:main6}` with
factor `((b + y) / (a + y)) ^ y` does hold, because `(b + y) / (a + y) ≤ ((b + y) / (a + y)) ^ y`
makes it weaker than `ratio_upper_exp_opt`. -/
theorem ratio_upper_exp_published_of_one_le {a b y : ℝ} (ha : 0 < a) (hab : a < b)
    (hy : 1 ≤ y) :
    let c := 1 - y / (b - a) * Real.log ((b + y + 1) / (a + y + 1))
    let α := Real.log c - 1
    let β := 1 / c
    ProbabilityTheory.beta b y / ProbabilityTheory.beta a y ≤
      Real.exp ((α + β) * (b - a)) * ((a + y + 1) / (b + y + 1)) ^ (y * β) *
        (a / b) * ((b + y) / (a + y)) ^ y := by
  intro c α β
  have hb : 0 < b := lt_trans ha hab
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have h1le : 1 ≤ (b + y) / (a + y) := (one_le_div (by positivity)).mpr (by linarith)
  have hpow_le : (b + y) / (a + y) ≤ ((b + y) / (a + y)) ^ y := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1le hy
  have hfac_nonneg : 0 ≤ Real.exp ((α + β) * (b - a)) *
      ((a + y + 1) / (b + y + 1)) ^ (y * β) * (a / b) := by positivity
  exact le_trans (ratio_upper_exp_opt ha hab hy0) (mul_le_mul_of_nonneg_left hpow_le hfac_nonneg)

/-! ### Section 3: Parametric and Optimized Exponential Lower Bounds -/

private lemma le_digamma_sub_of_pos {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    (Real.log c + 1 - c) + (y * (-c) - 1) / x + 1 / (x + y) ≤
      Real.digamma x - Real.digamma (x + y) := by
  let α : ℝ := Real.log c + 1
  let β : ℝ := -c
  have hxy : 0 < x + y := add_pos hx hy
  have hf_int : IntegrableOn (fun t : ℝ ↦ t ^ x * (1 - t) ^ (y - 1) * Real.log t)
      (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (MeasureTheory.intervalIntegrable_rpow_mul_rpow_sub_one_mul_log hx (by linarith))
  have hg1_int : IntegrableOn (fun t : ℝ ↦ t ^ x * (1 - t) ^ (y - 1))
      (Ioo (0 : ℝ) 1) volume := by
    simpa [add_sub_cancel_right] using
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨(by linarith : 0 < x + 1), hy⟩
  have hg0_int : IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y - 1))
      (Ioo (0 : ℝ) 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hx, hy⟩
  have hg_int : IntegrableOn
      (fun t : ℝ ↦ α * (t ^ x * (1 - t) ^ (y - 1)) + β * (t ^ (x - 1) * (1 - t) ^ (y - 1)))
      (Ioo (0 : ℝ) 1) volume :=
    (hg1_int.const_mul α).add (hg0_int.const_mul β)
  have hint_ge : α * ProbabilityTheory.beta (x + 1) y + β * ProbabilityTheory.beta x y ≤
      ∫ t in (0 : ℝ)..1, t ^ x * (1 - t) ^ (y - 1) * Real.log t := by
    have hmono : ∫ t in Ioo (0 : ℝ) 1,
          (α * (t ^ x * (1 - t) ^ (y - 1)) + β * (t ^ (x - 1) * (1 - t) ^ (y - 1))) ≤
        ∫ t in Ioo (0 : ℝ) 1, t ^ x * (1 - t) ^ (y - 1) * Real.log t := by
      refine setIntegral_mono_on hg_int hf_int measurableSet_Ioo fun t ht ↦ ?_
      have htlog : α * t + β ≤ t * Real.log t := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hc ht.1)
        rw [Real.log_div hc.ne' ht.1.ne'] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 ht.1.le
        have hsimp : t * (c / t - 1) = c - t := by field_simp [ht.1.ne']
        have hsimpL : t * (Real.log c - Real.log t) = t * Real.log c - t * Real.log t := by ring
        rw [hsimp, hsimpL] at hmul
        dsimp [α, β]
        linarith
      have hker : 0 ≤ t ^ (x - 1) * (1 - t) ^ (y - 1) :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      have hpow : t ^ (x - 1) * t = t ^ x := by
        simpa using (Real.rpow_add_one ht.1.ne' (x - 1)).symm
      calc
        α * (t ^ x * (1 - t) ^ (y - 1)) + β * (t ^ (x - 1) * (1 - t) ^ (y - 1))
            = α * ((t ^ (x - 1) * t) * (1 - t) ^ (y - 1)) +
                β * (t ^ (x - 1) * (1 - t) ^ (y - 1)) := by rw [hpow]
        _ = t ^ (x - 1) * (1 - t) ^ (y - 1) * (α * t + β) := by ring
        _ ≤ t ^ (x - 1) * (1 - t) ^ (y - 1) * (t * Real.log t) :=
          mul_le_mul_of_nonneg_left htlog hker
        _ = (t ^ (x - 1) * t) * (1 - t) ^ (y - 1) * Real.log t := by ring
        _ = t ^ x * (1 - t) ^ (y - 1) * Real.log t := by rw [hpow]
    have h1 : ∫ t in Ioo (0 : ℝ) 1, t ^ x * (1 - t) ^ (y - 1) =
        ProbabilityTheory.beta (x + 1) y := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      simpa [add_sub_cancel_right] using
        TauCeti.integral_rpow_mul_one_sub_rpow (by linarith : 0 < x + 1) hy
    have h0 : ∫ t in Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (y - 1) =
        ProbabilityTheory.beta x y := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      exact TauCeti.integral_rpow_mul_one_sub_rpow hx hy
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc
      α * ProbabilityTheory.beta (x + 1) y + β * ProbabilityTheory.beta x y
          = α * (∫ t in Ioo (0 : ℝ) 1, t ^ x * (1 - t) ^ (y - 1)) +
              β * (∫ t in Ioo (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (y - 1)) := by rw [h1, h0]
      _ = ∫ t in Ioo (0 : ℝ) 1,
            (α * (t ^ x * (1 - t) ^ (y - 1)) + β * (t ^ (x - 1) * (1 - t) ^ (y - 1))) := by
          rw [integral_add (hg1_int.const_mul α) (hg0_int.const_mul β),
            integral_const_mul, integral_const_mul]
      _ ≤ ∫ t in Ioo (0 : ℝ) 1, t ^ x * (1 - t) ^ (y - 1) * Real.log t := hmono
  rw [← beta_log_ibp_digamma hx hy, ProbabilityTheory.beta_add_one_left hx.ne' hxy.ne'] at hint_ge
  have hB : 0 < ProbabilityTheory.beta x y := ProbabilityTheory.beta_pos hx hy
  have hfac : 0 < x * (ProbabilityTheory.beta x y / (x + y)) := by positivity
  have hrew : α * (x / (x + y) * ProbabilityTheory.beta x y) + β * ProbabilityTheory.beta x y =
      x * (ProbabilityTheory.beta x y / (x + y)) * (α + β + y * β / x) := by
    field_simp [hx.ne', hxy.ne']
    ring
  have hrew_rhs : ProbabilityTheory.beta x y / (x + y) *
      (y / (x + y) + x * (Real.digamma x - Real.digamma (x + y))) =
      x * (ProbabilityTheory.beta x y / (x + y)) *
        (1 / x - 1 / (x + y) + (Real.digamma x - Real.digamma (x + y))) := by
    field_simp [hx.ne', hxy.ne']
    ring
  rw [hrew, hrew_rhs] at hint_ge
  have hdiv := le_of_mul_le_mul_left hint_ge hfac
  have hsub : (y * β - 1) / x = y * β / x - 1 / x := sub_div (y * β) 1 x
  dsimp [α, β] at hdiv hsub ⊢
  linarith

/-- Parametric exponential lower bound on `ProbabilityTheory.beta b y / ProbabilityTheory.beta a y`
for `0 < a < b`, `0 < y`, and any tangent parameter `0 < c`. -/
theorem ratio_lower_exp_param {a b y c : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y)
    (hc : 0 < c) :
    Real.exp ((Real.log c + 1 - c) * (b - a)) * (b / a) ^ (y * (-c) - 1) *
        ((b + y) / (a + y)) ≤
      ProbabilityTheory.beta b y / ProbabilityTheory.beta a y := by
  have hb : 0 < b := lt_trans ha hab
  let s : ℝ := Real.log c + 1 - c
  let p : ℝ := y * (-c) - 1
  let G : ℝ → ℝ := fun x ↦
    Real.log (ProbabilityTheory.beta x y) - (s * x + p * Real.log x + Real.log (x + y))
  have hG_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G
      ((Real.digamma x - Real.digamma (x + y)) - (s + p / x + 1 / (x + y))) x := fun x hx ↦ by
    have hx0 : 0 < x := hx
    have hd0 := ProbabilityTheory.hasDerivAt_log_beta_left hx0 hy
    have hd1 : HasDerivAt (fun t ↦ s * t) s x := by
      simpa using (hasDerivAt_id' x).const_mul s
    have hd2 := (Real.hasDerivAt_log hx0.ne').const_mul p
    have hd3 := hasDerivAt_log_add (c := y) (x := x) (by linarith)
    refine (hd0.sub ((hd1.add hd2).add hd3)).congr_deriv ?_
    ring
  have hmono : MonotoneOn G (Ioi 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioi 0) hG_deriv fun x hx ↦ by
      have hx0 : 0 < x := by simpa using hx
      have hle := le_digamma_sub_of_pos hx0 hy hc
      dsimp [s, p]
      linarith
  have hGab : G a ≤ G b := hmono ha hb hab.le
  have hBa : 0 < ProbabilityTheory.beta a y := ProbabilityTheory.beta_pos ha hy
  have hBb : 0 < ProbabilityTheory.beta b y := ProbabilityTheory.beta_pos hb hy
  have hLHS : 0 < Real.exp (s * (b - a)) * (b / a) ^ p * ((b + y) / (a + y)) := by positivity
  have hRHS : 0 < ProbabilityTheory.beta b y / ProbabilityTheory.beta a y := div_pos hBb hBa
  refine (Real.log_le_log_iff hLHS hRHS).mp ?_
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow (div_pos hb ha),
    Real.log_div hb.ne' ha.ne',
    Real.log_div (by positivity) (by positivity),
    Real.log_div hBb.ne' hBa.ne']
  dsimp [G] at hGab
  linarith

/-- Optimized exponential lower bound on `ProbabilityTheory.beta b y / ProbabilityTheory.beta a y`
for `0 < a < b` and `0 < y`, evaluated at the maximizing parameter
`c = (b - a) / (b - a + y * Real.log (b / a))`. -/
theorem ratio_lower_exp_opt {a b y : ℝ} (ha : 0 < a) (hab : a < b) (hy : 0 < y) :
    let c := (b - a) / (b - a + y * Real.log (b / a))
    let α := Real.log c + 1
    let β := -c
    Real.exp ((α + β) * (b - a)) * (b / a) ^ (y * β - 1) * ((b + y) / (a + y)) ≤
      ProbabilityTheory.beta b y / ProbabilityTheory.beta a y := by
  intro c α β
  have hd : 0 < b - a := sub_pos.mpr hab
  have hlog : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hc : 0 < c := div_pos hd (by positivity)
  simpa [c, α, β, sub_eq_add_neg, add_assoc] using ratio_lower_exp_param ha hab hy hc

end Papers.arxiv_2508_02327
