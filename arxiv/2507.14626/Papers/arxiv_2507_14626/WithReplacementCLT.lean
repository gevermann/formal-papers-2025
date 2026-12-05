module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.WithReplacementConstantAS
public import Papers.arxiv_2507_14626.WithReplacementGrowingAS
public import Papers.arxiv_2507_14626.StochasticApproxCLT

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Fluctuations and Central Limit Theorems for With-Replacement Elephant Random Walks

Formalizes Theorem 4.5, Theorem 4.7, and
Corollary 4.8 for the with-replacement multiple-extraction elephant random
walk across all three contraction regimes (`0 < τ < 1/2`, `τ = 1/2`, and `τ > 1/2`), together with
positive-contraction helpers (`tau_pos_of_driftPoly_criteria`, `tau_pos_of_driftPoly_C`,
`tau_pos_of_driftPoly_D`, `tau_pos_of_driftPoly_E`, and `tau_pos_of_reinforcement_criteria`) under
the criteria `(B1)`–`(B3)`, `(C1)`–`(C2)`, `(D1)`–`(D2)`, `(E1)`–`(E2)`, and `(G1)`–`(G3)`.

## Main declarations

* `Papers.arxiv_2507_14626.thm_main_2`: Theorem 4.5 (`\label{thm:main_2}`, first part) for
  constant sample size `k ≥ 1` with explicit contraction rate `τ = 1 - H'(xStar) > 0`.
* `Papers.arxiv_2507_14626.tau_pos_of_driftPoly_criteria`,
  `Papers.arxiv_2507_14626.tau_pos_of_driftPoly_C`,
  `Papers.arxiv_2507_14626.tau_pos_of_driftPoly_D`,
  `Papers.arxiv_2507_14626.tau_pos_of_driftPoly_E`: unique interior fixed-point and `τ > 0`
  guarantees under `(B1)`–`(B3)`, `(C1)`–`(C2)`, `(D1)`–`(D2)`, and `(E1)`–`(E2)`.
* `Papers.arxiv_2507_14626.ConstantERWFluctuations`,
  `Papers.arxiv_2507_14626.thm_main_2_of_criteria`,
  `Papers.arxiv_2507_14626.thm_main_2_of_C`, `Papers.arxiv_2507_14626.thm_main_2_of_D`,
  `Papers.arxiv_2507_14626.thm_main_2_of_E`: Theorem 4.5 under the sufficient criteria.
* `Papers.arxiv_2507_14626.thm_main_4`, `Papers.arxiv_2507_14626.thm_main_4_lt_half_of_decay`:
  Theorem 4.7 and its post-theorem remark for `τ < 1/2`.
* `Papers.arxiv_2507_14626.tau_pos_of_reinforcement_criteria`,
  `Papers.arxiv_2507_14626.GrowingERWFluctuations`,
  `Papers.arxiv_2507_14626.thm_main_4_of_criteria`: `(G1)`–`(G3)` criteria for Theorem 4.7.
* `Papers.arxiv_2507_14626.cor_main_1`: Corollary 4.8 for polynomial
  sample growth `k(n) = Θ(n^α)`.

## Source correspondence

* `Revision_first_draft.tex`:
  - `\label{thm:main_2}`: `thm_main_2`, `thm_main_2_of_criteria`, `thm_main_2_of_C`,
    `thm_main_2_of_D`, `thm_main_2_of_E`.
  - `\label{thm:main_4}` (`\eqref{series_convergence_criterion_5}`–
    `\eqref{eq:distributional_convergence_with_replacement_growing_size}`):
    `thm_main_4`, `thm_main_4_lt_half_of_decay`, `thm_main_4_of_criteria`.
  - `\label{cor:main_1}`: `cor_main_1`.

## Formalization notes

* In `\label{thm:main_2}`, a unique fixed point `xStar ∈ [-1, 1]` of `H = driftPoly k p f` only
  guarantees `0 ≤ 1 - H'(xStar)`; `thm_main_2` states the sharp hypothesis `0 < 1 - H'(xStar)`
  (see `thm_main_2_inflection_fixedPoint_counterexample` in `ErrataCounterexamples.lean`), while
  `thm_main_2_of_criteria` and `thm_main_2_of_C`/`_D`/`_E` derive `0 < 1 - H'(xStar)` without
  assuming it.
* In `\label{thm:main_4}`, the corrected bias-decay hypothesis uses `DriftBiasDecay` (see
  `series_convergence_criterion_5_to_7_diverges` in `ErrataCounterexamples.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Derivative, Taylor Remainder, and `C^2` Strong Law Helpers -/

private lemma continuous_driftPoly_clt (k : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    Continuous (driftPoly k p f) := by
  have heq : driftPoly k p f =
      fun x ↦ (Polynomial.bernsteinOperator k (fun y ↦ 2 * reinforcementProb p f y - 1)).eval
        ((1 + x) / 2) := funext (driftPoly_eq_bernsteinOperator k p f)
  rw [heq]; fun_prop

private lemma hasDerivAt_driftPoly_poly (k : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    let P := Polynomial.bernsteinOperator k (fun y ↦ 2 * reinforcementProb p f y - 1)
    (∀ x : ℝ, HasDerivAt (driftPoly k p f) (P.derivative.eval ((1 + x) / 2) * (1 / 2)) x) ∧
    (∀ x : ℝ, HasDerivAt (deriv (driftPoly k p f))
      (P.derivative.derivative.eval ((1 + x) / 2) * (1 / 2) * (1 / 2)) x) := by
  intro P
  have heq : driftPoly k p f = fun x ↦ P.eval ((1 + x) / 2) :=
    funext (driftPoly_eq_bernsteinOperator k p f)
  have hd1 : ∀ x : ℝ,
      HasDerivAt (driftPoly k p f) (P.derivative.eval ((1 + x) / 2) * (1 / 2)) x := by
    intro x
    rw [heq]
    have h_inner : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).const_add 1).div_const 2
    exact (P.hasDerivAt ((1 + x) / 2)).comp x h_inner
  have hderiv_eq : deriv (driftPoly k p f) =
      fun x ↦ P.derivative.eval ((1 + x) / 2) * (1 / 2) :=
    funext fun x ↦ (hd1 x).deriv
  refine ⟨hd1, fun x ↦ ?_⟩
  rw [hderiv_eq]
  have h_inner : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).const_add 1).div_const 2
  exact ((P.derivative.hasDerivAt ((1 + x) / 2)).comp x h_inner).mul_const (1 / 2)

private lemma driftPoly_quadratic_remainder_Icc (k : ℕ) (p : ℝ) (f : ℝ → ℝ)
    {xStar τ : ℝ} (hxStar : xStar ∈ Icc (-1 : ℝ) 1) (hfix : driftPoly k p f xStar = xStar)
    (hτ : τ = 1 - deriv (driftPoly k p f) xStar) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, |driftPoly k p f y - y + τ * (y - xStar)| ≤ M * (y - xStar) ^ 2 := by
  let P := Polynomial.bernsteinOperator k (fun y ↦ 2 * reinforcementProb p f y - 1)
  obtain ⟨hd1, hd2⟩ := hasDerivAt_driftPoly_poly k p f
  let g'' : ℝ → ℝ := fun x ↦ P.derivative.derivative.eval ((1 + x) / 2) * (1 / 2) * (1 / 2)
  have hg''_cont : Continuous g'' := by dsimp [g'']; fun_prop
  obtain ⟨M₂, hM₂_bnd⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg''_cont.continuousOn
  have hM₂_nn : 0 ≤ M₂ :=
    (abs_nonneg (g'' 0)).trans
      (by simpa [Real.norm_eq_abs] using hM₂_bnd 0 ⟨by norm_num, zero_le_one⟩)
  have hg''_abs : ∀ x ∈ Icc (-1 : ℝ) 1, |g'' x| ≤ M₂ := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hM₂_bnd x hx
  refine ⟨M₂ / 2, by positivity, ?_⟩
  exact quadratic_taylor_remainder_Icc (g := driftPoly k p f) (g' := deriv (driftPoly k p f))
    (g'' := g'') hxStar hfix (by linarith)
    (fun x _ ↦ ((hd1 x).congr_deriv (hd1 x).deriv.symm).hasDerivWithinAt)
    (fun x _ ↦ (hd2 x).hasDerivWithinAt) hg''_abs

private lemma scaledReinforcement_quadratic_remainder_Icc {p : ℝ} {f f' f'' : ℝ → ℝ}
    {xStar τ M₂ : ℝ} (hxStar : xStar ∈ Icc (0 : ℝ) 1)
    (hfix : reinforcementProb p f xStar = xStar)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_bnd : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ M₂)
    (hτ : τ = 1 - (2 * p - 1) * f' xStar) :
    ∀ y ∈ Icc (-1 : ℝ) 1,
      |scaledReinforcement p f ((1 + y) / 2) - y + τ * (y - (2 * xStar - 1))| ≤
        (|2 * p - 1| * M₂ / 4) * (y - (2 * xStar - 1)) ^ 2 := by
  let G_inf : ℝ → ℝ := fun y ↦ scaledReinforcement p f ((1 + y) / 2)
  let G_inf' : ℝ → ℝ := fun y ↦ (2 * p - 1) * f' ((1 + y) / 2)
  let G_inf'' : ℝ → ℝ := fun y ↦ ((2 * p - 1) / 2) * f'' ((1 + y) / 2)
  let yStar : ℝ := 2 * xStar - 1
  have hyStar_mem : yStar ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hxStar.1], by linarith [hxStar.2]⟩
  have harg_star : (1 + yStar) / 2 = xStar := by dsimp [yStar]; ring
  have hG_fix : G_inf yStar = yStar := by
    dsimp [G_inf, yStar]; rw [harg_star, scaledReinforcement_def, hfix]
  have hG'_star : G_inf' yStar = 1 - τ := by
    dsimp [G_inf']; rw [harg_star, hτ]; ring
  have hmaps : MapsTo (fun y : ℝ ↦ (1 + y) / 2) (Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hinner : ∀ y ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) (Icc (-1 : ℝ) 1) y := fun y _ ↦ by
    simpa using (((hasDerivAt_id y).const_add 1).div_const 2).hasDerivWithinAt
  have hG_eq : G_inf = fun y ↦ (2 * (2 * p - 1)) * f ((1 + y) / 2) + (2 * (1 - p) - 1) := by
    ext y; dsimp [G_inf]; rw [scaledReinforcement_def, reinforcementProb_apply]; ring
  have hderiv1 : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt G_inf (G_inf' y) (Icc (-1 : ℝ) 1) y := by
    intro y hy
    have hcomp := (hf_deriv ((1 + y) / 2) (hmaps hy)).comp y (hinner y hy) hmaps
    have hmul := (hcomp.const_mul (2 * (2 * p - 1))).add_const (2 * (1 - p) - 1)
    rw [hG_eq]
    refine hmul.congr_deriv ?_
    dsimp [G_inf']; ring
  have hderiv2 : ∀ y ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt G_inf' (G_inf'' y) (Icc (-1 : ℝ) 1) y := by
    intro y hy
    have hcomp := (hf'_deriv ((1 + y) / 2) (hmaps hy)).comp y (hinner y hy) hmaps
    have hmul := hcomp.const_mul (2 * p - 1)
    refine hmul.congr_deriv ?_
    dsimp [G_inf'']; ring
  have hG''_bnd : ∀ y ∈ Icc (-1 : ℝ) 1, |G_inf'' y| ≤ |2 * p - 1| * M₂ / 2 := by
    intro y hy
    dsimp [G_inf'']
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |2 * p - 1| / 2 * |f'' ((1 + y) / 2)|
        ≤ |2 * p - 1| / 2 * M₂ :=
          mul_le_mul_of_nonneg_left (hf''_bnd ((1 + y) / 2) (hmaps hy)) (by positivity)
      _ = |2 * p - 1| * M₂ / 2 := by ring
  have hrem := quadratic_taylor_remainder_Icc hyStar_mem hG_fix hG'_star hderiv1 hderiv2 hG''_bnd
  intro y hy
  have hring : (|2 * p - 1| * M₂ / 2) / 2 = |2 * p - 1| * M₂ / 4 := by ring
  simpa only [G_inf, yStar, hring] using hrem y hy

private lemma driftPolySeq_sub_scaledReinforcement (k : ℕ → ℕ) (p : ℝ) (f : ℝ → ℝ)
    (n : ℕ) (z : ℝ) :
    driftPolySeq k p f n z - scaledReinforcement p f ((1 + z) / 2) =
      2 * (2 * p - 1) *
        ((Polynomial.bernsteinOperator (k n) f).eval ((1 + z) / 2) - f ((1 + z) / 2)) := by
  rw [driftPolySeq_def, driftPoly_eq_bernsteinOperator, scaledReinforcement_def,
    Polynomial.eval_bernsteinOperator, Polynomial.eval_bernsteinOperator]
  have hsum1 : ∑ j : Fin (k n + 1),
      (bernsteinPolynomial ℝ (k n) j).eval ((1 + z) / 2) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (bernsteinPolynomial ℝ (k n) j).eval _),
      ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]
  have hL : (∑ j : Fin (k n + 1),
      (2 * reinforcementProb p f ((j : ℝ) / k n) - 1) *
        (bernsteinPolynomial ℝ (k n) j).eval ((1 + z) / 2)) -
      (2 * reinforcementProb p f ((1 + z) / 2) - 1) =
      ∑ j : Fin (k n + 1),
        ((2 * reinforcementProb p f ((j : ℝ) / k n) - 1) -
          (2 * reinforcementProb p f ((1 + z) / 2) - 1)) *
          (bernsteinPolynomial ℝ (k n) j).eval ((1 + z) / 2) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
  have hR : (∑ j : Fin (k n + 1),
      f ((j : ℝ) / k n) * (bernsteinPolynomial ℝ (k n) j).eval ((1 + z) / 2)) -
      f ((1 + z) / 2) =
      ∑ j : Fin (k n + 1),
        (f ((j : ℝ) / k n) - f ((1 + z) / 2)) *
          (bernsteinPolynomial ℝ (k n) j).eval ((1 + z) / 2) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [reinforcementProb_apply, reinforcementProb_apply]
  ring

private lemma withReplacement_as_of_C2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ → ℕ} (hk : ∀ n ≥ 1, 1 ≤ k n)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f f' f'' : ℝ → ℝ} {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_abs : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ M₂)
    (hF4 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (k n : ℝ)⁻¹))
    (h : IsWithReplacementERW P ℱ X k U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (0 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 (2 * xStar - 1)) := by
  have hf_cont : ContinuousOn f (Icc 0 1) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  obtain ⟨_, hyStar_ioo, hh_attr⟩ :=
    limitDrift_attractor_of_unique_fixedPoint hp0 hp1 hf_cont hf hxStar_mem hxStar_uniq
  let yStar := 2 * xStar - 1
  let clamp : ℝ → ℝ := fun y ↦ max (-1) (min 1 y)
  have hclamp_mem : ∀ y : ℝ, clamp y ∈ Icc (-1 : ℝ) 1 := fun y ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → clamp y = y := by
    intro y hy; dsimp [clamp]; rw [min_eq_right hy.2, max_eq_right hy.1]
  let F : ℝ → ℝ := fun y ↦ limitDrift p f (clamp y) + (clamp y - y)
  have hF_eq : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → F y = limitDrift p f y := by
    intro y hy; dsimp [F]; rw [hclamp_eq hy, sub_self, add_zero]
  have hF_cont : Continuous F := by
    have hclamp_cont : Continuous clamp := by dsimp [clamp]; fun_prop
    let arg : ℝ → ℝ := fun y ↦ (1 + clamp y) / 2
    have harg_cont : Continuous arg := by dsimp [arg]; fun_prop
    have hf_comp : Continuous (fun y ↦ f (arg y)) :=
      hf_cont.comp_continuous harg_cont fun y ↦ by
        dsimp [arg]; exact ⟨by linarith [(hclamp_mem y).1], by linarith [(hclamp_mem y).2]⟩
    have hlim_cont : Continuous (fun y ↦ limitDrift p f (clamp y)) := by
      have heq : (fun y ↦ limitDrift p f (clamp y)) =
          fun y ↦ 2 * ((2 * p - 1) * f (arg y) + (1 - p)) - 1 - clamp y := by
        ext y; simp only [limitDrift_def, scaledReinforcement_def, reinforcementProb_apply, arg]
      rw [heq]
      exact ((continuous_const.mul ((continuous_const.mul hf_comp).add continuous_const)).sub
        continuous_const).sub hclamp_cont
    exact hlim_cont.add (hclamp_cont.sub continuous_id)
  have hh_neg1 : 0 < limitDrift p f (-1) := by
    rw [limitDrift_def, scaledReinforcement_def, show (1 + (-1 : ℝ)) / 2 = 0 by ring]
    linarith [reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
      (hf 0 ⟨le_rfl, zero_le_one⟩).2]
  have hh_one : limitDrift p f 1 < 0 := by
    rw [limitDrift_def, scaledReinforcement_def, show (1 + (1 : ℝ)) / 2 = 1 by ring]
    linarith [reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
      (hf 1 ⟨zero_le_one, le_rfl⟩).2]
  have hF_attr : ∀ y : ℝ, y ≠ yStar → F y * (y - yStar) < 0 := by
    intro y hy
    by_cases hlt : y < -1
    · have hcl : clamp y = -1 := by
        dsimp [clamp]; rw [min_eq_right (by linarith), max_eq_left hlt.le]
      have hFy : 0 < F y := by dsimp [F]; rw [hcl]; linarith
      nlinarith [hyStar_ioo.1]
    · by_cases hgt : 1 < y
      · have hcl : clamp y = 1 := by
          dsimp [clamp]; rw [min_eq_left hgt.le, max_eq_right (by norm_num)]
        have hFy : F y < 0 := by dsimp [F]; rw [hcl]; linarith
        nlinarith [hyStar_ioo.2]
      · push Not at hlt hgt
        rw [hF_eq ⟨hlt, hgt⟩]
        exact hh_attr y ⟨hlt, hgt⟩ hy
  have hF_bdd : ∀ y : ℝ, |F y| ≤ 3 * (1 + |y|) := by
    intro y
    have hb1 : |limitDrift p f (clamp y)| ≤ 2 := by
      have hb := limitDrift_bdd_linear hp0.le hp1.le hf (hclamp_mem y)
      have hcl_abs : |clamp y| ≤ 1 := abs_le.mpr (hclamp_mem y)
      linarith
    have hb2 : |clamp y - y| ≤ 1 + |y| := by
      have hcl_abs : |clamp y| ≤ 1 := abs_le.mpr (hclamp_mem y)
      calc |clamp y - y| ≤ |clamp y| + |y| := abs_sub _ _
        _ ≤ 1 + |y| := by linarith
    calc |F y| ≤ |limitDrift p f (clamp y)| + |clamp y - y| := abs_add_le _ _
      _ ≤ 2 + (1 + |y|) := add_le_add hb1 hb2
      _ ≤ 3 * (1 + |y|) := by linarith [abs_nonneg y]
  let Y : ℕ → Ω → ℝ := fun n ω ↦ walkPosition X n ω / n
  let D : ℕ → Ω → ℝ := fun n ω ↦
    P[X (n + 1) | ℱ n] ω - scaledReinforcement p f ((1 + Y n ω) / 2)
  have hce_all : ∀ᵐ ω ∂P, ∀ n ≥ 1,
      P[X (n + 1) | ℱ n] ω = driftPolySeq k p f n (Y n ω) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [condExp_step_withReplacement h hn] with ω hω _
      rw [driftPolySeq_def]; exact hω
    · exact ae_of_all P fun _ h1 ↦ absurd h1 hn
  have hD_conv : ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * D n ω) atTop (𝓝 L) := by
    filter_upwards [hce_all] with ω hω
    have hD_abs : Summable (fun n : ℕ ↦ |((n : ℝ) + 1)⁻¹ * D n ω|) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        (((summable_nat_add_iff 1).mpr hF4).mul_left (|2 * p - 1| * M₂ / 4))
      have hm1 : 1 ≤ m + 1 := by omega
      have hx_mem : Y (m + 1) ω ∈ Icc (-1 : ℝ) 1 :=
        walkPosition_div_mem_Icc h.step_pm_one hm1 ω
      have hy_mem : (1 + Y (m + 1) ω) / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
      have hbern := abs_eval_bernsteinOperator_sub_le_of_second_deriv (hk (m + 1) hm1) hM₂_nn
        hf_deriv hf'_deriv hf''_abs hy_mem
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) + 1)⁻¹)]
      dsimp [D]
      rw [hω (m + 1) hm1, driftPolySeq_sub_scaledReinforcement, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc (((m + 1 : ℕ) : ℝ) + 1)⁻¹ *
            (2 * |2 * p - 1| *
              |(Polynomial.bernsteinOperator (k (m + 1)) f).eval ((1 + Y (m + 1) ω) / 2) -
                f ((1 + Y (m + 1) ω) / 2)|)
          ≤ (((m + 1 : ℕ) : ℝ) + 1)⁻¹ *
              (2 * |2 * p - 1| * (M₂ / (8 * (k (m + 1) : ℝ)))) := by gcongr
        _ = |2 * p - 1| * M₂ / 4 * ((((m + 1 : ℕ) : ℝ) + 1)⁻¹ * (k (m + 1) : ℝ)⁻¹) := by
            ring
    exact ⟨∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * D n ω, (Summable.of_abs hD_abs).hasSum.tendsto_sum_nat⟩
  have hX_bdd : ∀ n ω, |X n ω| ≤ 1 := by
    intro n ω
    rcases n with _ | n
    · simp [h.step_zero ω]
    · rcases h.step_pm_one n ω with h1 | h1 <;> simp [h1]
  have hY_rec : ∀ n ≥ 1, ∀ ω,
      Y (n + 1) ω = Y n ω + ((n : ℝ) + 1)⁻¹ *
        (F (Y n ω) + D n ω + (X (n + 1) ω - P[X (n + 1) | ℱ n] ω)) := by
    intro n hn ω
    have hmem : Y n ω ∈ Icc (-1 : ℝ) 1 := walkPosition_div_mem_Icc h.step_pm_one hn ω
    rw [hF_eq hmem, limitDrift_def]
    dsimp [Y, D]
    rw [walkPosition_succ, Nat.cast_add_one]
    have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1pos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hnpos, hn1pos]
    ring
  exact ae_tendsto_sa_with_martingaleNoise h.adapted_X hX_bdd hF_cont hF_attr hF_bdd
    (by norm_num) hD_conv hY_rec

/-! ### Theorem 4.5: Fluctuations for Constant Sample Size -/

/-- **Theorem 4.5** (`\label{thm:main_2}`, first part): for the with-replacement elephant random
walk with constant sample size `k ≥ 1` and `p ∈ (0, 1) \ {1/2}`, if `H = driftPoly k p f` has a
unique fixed point `xStar ∈ [-1, 1]` with `τ := 1 - H'(xStar) > 0`, then:
* `n^τ (S_n / n - xStar)` converges a.s. to a finite random variable when `τ < 1/2`;
* `√(n / log n) (S_n / n - xStar) →ᵈ N(0, 1 - xStar^2)` when `τ = 1/2`;
* `√n (S_n / n - xStar) →ᵈ N(0, (1 - xStar^2) / (2τ - 1))` when `τ > 1/2`. -/
theorem thm_main_2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (_hp_half : p ≠ 1 / 2) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (-1 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar)
    (hτ_pos : 0 < 1 - deriv (driftPoly k p f) xStar) :
    let τ := 1 - deriv (driftPoly k p f) xStar
    (τ < 1 / 2 → ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * (walkPosition X n ω / n - xStar)) atTop (𝓝 (W ω))) ∧
    (τ = 1 / 2 → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
      HasLaw Z (gaussianReal 0 (1 - xStar ^ 2).toNNReal) P' →
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - xStar))
        atTop Z (fun _ ↦ P) P') ∧
    (1 / 2 < τ → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
      HasLaw Z (gaussianReal 0 ((1 - xStar ^ 2) / (2 * τ - 1)).toNNReal) P' →
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - xStar))
        atTop Z (fun _ ↦ P) P') := by
  dsimp only
  set τ : ℝ := 1 - deriv (driftPoly k p f) xStar
  obtain ⟨hxStar_ioo, _⟩ :=
    driftDiff_attractor_of_unique_fixedPoint hk hp0 hp1 hf hxStar_mem hxStar_uniq
  have hfix : driftPoly k p f xStar = xStar := (hxStar_uniq xStar hxStar_mem).mpr rfl
  obtain ⟨M, hM_nn, hquad⟩ :=
    driftPoly_quadratic_remainder_Icc k p f hxStar_mem hfix rfl
  have hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar) :=
    thm_main_1 hk hp0 hp1 hf h hxStar_mem hxStar_uniq
  have hH_cont : Continuous (driftPoly k p f) := continuous_driftPoly_clt k p f
  have hcond : ∀ n ≥ 1,
      P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ driftPoly k p f (walkPosition X n ω / n) :=
    fun n hn ↦ condExp_step_withReplacement h hn
  have hb_decay : DriftBiasDecay 1 τ (fun _ ↦ 0) := driftBiasDecay_zero 1 hτ_pos
  have hdiff : ∀ n ≥ 1, ∀ ω,
      |driftPoly k p f (walkPosition X n ω / n) - driftPoly k p f (walkPosition X n ω / n)| ≤
        (0 : ℝ) :=
    fun _ _ _ ↦ by simp
  refine ⟨fun hτ_lt ↦ ?_, fun hτ_eq _ _ _ _ _ hZ ↦ ?_, fun hτ_gt _ _ _ _ _ hZ ↦ ?_⟩
  · exact sa_rate_ae_of_lt_half le_rfl hxStar_ioo hτ_pos hM_nn h.step_zero h.step_pm_one
      h.adapted_X (fun _ _ ↦ hH_cont.measurable) hcond hdiff tendsto_const_nhds hb_decay
      hH_cont.continuousAt hfix hquad hAS hτ_lt
  · rw [Real.toNNReal_of_nonneg (by nlinarith [hxStar_mem.1, hxStar_mem.2])] at hZ
    exact sa_clt_of_eq_half le_rfl hxStar_ioo hτ_pos hM_nn h.step_zero h.step_pm_one
      h.adapted_X (fun _ _ ↦ hH_cont.measurable) hcond hdiff tendsto_const_nhds hb_decay
      hH_cont.continuousOn hfix hquad hAS hτ_eq hZ
  · rw [Real.toNNReal_of_nonneg
      (div_nonneg (by nlinarith [hxStar_mem.1, hxStar_mem.2]) (by linarith))] at hZ
    exact sa_clt_of_gt_half le_rfl hxStar_ioo hτ_pos hM_nn h.step_zero h.step_pm_one
      h.adapted_X (fun _ _ ↦ hH_cont.measurable) hcond hdiff tendsto_const_nhds hb_decay
      hH_cont.continuousOn hfix hquad hAS hτ_gt hZ

/-! ### Positive-Contraction Criteria `(B1)`–`(B3)` and `(C1)`–`(E2)` -/

/-- Unique interior fixed-point and positive contraction (`0 < 1 - H'(xStar)`) guarantee under
any of `(B1)` strictly decreasing `H`, `(B2)` strictly convex or strictly concave `H`, or `(B3)`
contracting `H` on `[-1, 1]`. -/
theorem tau_pos_of_driftPoly_criteria {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hcrit :
      StrictAntiOn (driftPoly k p f) (Icc (-1 : ℝ) 1) ∨
      (StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f) ∨
        StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f)) ∨
      ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
        |driftPoly k p f x - driftPoly k p f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) ∧
      0 < 1 - deriv (driftPoly k p f) xStar := by
  have hex : ∃ xStar ∈ Icc (-1 : ℝ) 1,
      ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar := by
    rcases hcrit with hanti | hconv | ⟨c, hc0, hc1, hlip⟩
    · exact existsUnique_fixedPoint_driftPoly_of_strictAnti hk hp0 hp1 hf hanti
    · exact existsUnique_fixedPoint_driftPoly_of_strictConvex_or_concave hk hp0 hp1 hf hconv
    · exact existsUnique_fixedPoint_driftPoly_of_contracting hp0.le hp1.le hf hc0 hc1 hlip
  obtain ⟨xStar, hxStar_mem, hxStar_uniq⟩ := hex
  obtain ⟨hxStar_ioo, _⟩ :=
    driftDiff_attractor_of_unique_fixedPoint hk hp0 hp1 hf hxStar_mem hxStar_uniq
  have hfix : driftPoly k p f xStar = xStar := (hxStar_uniq xStar hxStar_mem).mpr rfl
  have hd_at : HasDerivAt (driftPoly k p f) (deriv (driftPoly k p f) xStar) xStar :=
    (hasDerivAt_driftPoly hk p f xStar).differentiableAt.hasDerivAt
  refine ⟨xStar, hxStar_ioo, hxStar_uniq, ?_⟩
  rcases hcrit with hanti | hconv | ⟨c, hc0, hc1, hlip⟩
  · have hlim : Tendsto (slope (driftPoly k p f) xStar) (𝓝[>] xStar)
        (𝓝 (deriv (driftPoly k p f) xStar)) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hd_at.hasDerivWithinAt (s := Ioi xStar))
    have hle0 : ∀ᶠ y in 𝓝[>] xStar, slope (driftPoly k p f) xStar y ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hxStar_ioo.2] with y hy
      have hy_mem : y ∈ Icc (-1 : ℝ) 1 := ⟨hxStar_ioo.1.le.trans hy.1.le, hy.2.le⟩
      have hH_lt : driftPoly k p f y < driftPoly k p f xStar := hanti hxStar_mem hy_mem hy.1
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hH_lt.le) (sub_pos.mpr hy.1).le
    have hd_nonpos : deriv (driftPoly k p f) xStar ≤ 0 := le_of_tendsto hlim hle0
    linarith
  · rcases hconv with hc | hcc
    · have hsl : deriv (driftPoly k p f) xStar < slope (driftPoly k p f) xStar 1 :=
        hc.lt_slope_of_hasDerivAt hxStar_mem ⟨by norm_num, le_rfl⟩ hxStar_ioo.2 hd_at
      have hH1 : driftPoly k p f 1 < 1 := by
        rw [driftPoly_one hk]
        linarith [reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
          (hf 1 ⟨zero_le_one, le_rfl⟩).2]
      have hsl_lt : slope (driftPoly k p f) xStar 1 < 1 := by
        rw [slope_def_field, hfix, div_lt_one (by linarith [hxStar_ioo.2])]
        linarith
      linarith
    · have hsl : deriv (driftPoly k p f) xStar < slope (driftPoly k p f) (-1) xStar :=
        hcc.lt_slope_of_hasDerivAt ⟨le_rfl, by norm_num⟩ hxStar_mem hxStar_ioo.1 hd_at
      have hHm1 : -1 < driftPoly k p f (-1) := by
        rw [driftPoly_neg_one k]
        linarith [reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
          (hf 0 ⟨le_rfl, zero_le_one⟩).2]
      have hsl_lt : slope (driftPoly k p f) (-1) xStar < 1 := by
        rw [slope_def_field, hfix, div_lt_one (by linarith [hxStar_ioo.1])]
        linarith
      linarith
  · have hlim : Tendsto (fun y ↦ |slope (driftPoly k p f) xStar y|) (𝓝[>] xStar)
        (𝓝 |deriv (driftPoly k p f) xStar|) :=
      (continuous_abs.continuousAt.tendsto).comp
        ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
          (hd_at.hasDerivWithinAt (s := Ioi xStar)))
    have hlec : ∀ᶠ y in 𝓝[>] xStar, |slope (driftPoly k p f) xStar y| ≤ c := by
      filter_upwards [Ioo_mem_nhdsGT hxStar_ioo.2] with y hy
      have hy_mem : y ∈ Icc (-1 : ℝ) 1 := ⟨hxStar_ioo.1.le.trans hy.1.le, hy.2.le⟩
      have hy_pos : 0 < y - xStar := sub_pos.mpr hy.1
      rw [slope_def_field, abs_div, abs_of_pos hy_pos, div_le_iff₀ hy_pos]
      simpa only [abs_of_pos hy_pos] using hlip y hy_mem xStar hxStar_mem
    have hd_abs : |deriv (driftPoly k p f) xStar| ≤ c := le_of_tendsto hlim hlec
    linarith [(abs_le.mp hd_abs).2]

private lemma finset_sum_neg_of_nonpos_of_neg_clt {s : Finset ℕ} {g : ℕ → ℝ}
    (hle : ∀ i ∈ s, g i ≤ 0) (hex : ∃ i ∈ s, g i < 0) :
    ∑ i ∈ s, g i < 0 := by
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  obtain ⟨i₀, hi₀, hlt⟩ := hex
  exact Finset.sum_pos' (fun i hi ↦ neg_nonneg.mpr (hle i hi)) ⟨i₀, hi₀, neg_pos.mpr hlt⟩

private lemma driftPoly_strictAnti_of_C {k : ℕ} (hk : 1 ≤ k) {p : ℝ} {f : ℝ → ℝ}
    (hC :
      (1 / 2 < p ∧
        (∀ i ∈ Finset.Icc 1 k, f ((i : ℝ) / k) ≤ f (((i - 1 : ℕ) : ℝ) / k)) ∧
        (∃ i ∈ Finset.Icc 1 k, f ((i : ℝ) / k) < f (((i - 1 : ℕ) : ℝ) / k))) ∨
      (p < 1 / 2 ∧
        (∀ i ∈ Finset.Icc 1 k, f (((i - 1 : ℕ) : ℝ) / k) ≤ f ((i : ℝ) / k)) ∧
        (∃ i ∈ Finset.Icc 1 k, f (((i - 1 : ℕ) : ℝ) / k) < f ((i : ℝ) / k)))) :
    StrictAntiOn (driftPoly k p f) (Icc (-1 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1 : ℝ) 1)
    (continuous_driftPoly_clt k p f).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hcoeff_pos : 0 < (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  have hbin_pos : ∀ i ∈ Finset.range k,
      0 < ((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hch : 0 < (k - 1).choose i := Nat.choose_pos (by omega)
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have h2x : 0 < 1 - x := by linarith [hx.2]
    positivity
  have hsum_neg :
      ∑ i ∈ Finset.range k, (2 * p - 1) * ((f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) *
        (((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i))) < 0 := by
    refine finset_sum_neg_of_nonpos_of_neg_clt (fun i hi ↦ ?_) ?_
    · have hik : i < k := Finset.mem_range.mp hi
      have hi1_mem : i + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases hC with ⟨hp, hle, _⟩ | ⟨hp, hle, _⟩ <;>
        have hle' := hle (i + 1) hi1_mem <;>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hle'
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hbin_pos i hi).le)
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (mul_nonneg (by linarith) (hbin_pos i hi).le)
    · rcases hC with ⟨hp, _, ⟨i₀, hi₀, hlt⟩⟩ | ⟨hp, _, ⟨i₀, hi₀, hlt⟩⟩ <;>
        obtain ⟨hi₀_1, hi₀_k⟩ := Finset.mem_Icc.mp hi₀ <;>
        have hi_mem : i₀ - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega) <;>
        have hidx : ((i₀ - 1 : ℕ) : ℝ) + 1 = (i₀ : ℝ) :=
          by exact_mod_cast (by omega : i₀ - 1 + 1 = i₀)
      · refine ⟨i₀ - 1, hi_mem, ?_⟩; rw [hidx]
        exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith)
          (hbin_pos _ hi_mem))
      · refine ⟨i₀ - 1, hi_mem, ?_⟩; rw [hidx]
        exact mul_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith) (hbin_pos _ hi_mem))
  rw [(hasDerivAt_driftPoly hk p f x).deriv,
    show (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * (2 * p - 1) *
        ∑ i ∈ Finset.range k, (f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) *
          ((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i) =
      ((2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ)) *
        ∑ i ∈ Finset.range k, (2 * p - 1) * ((f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) *
          (((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i))) by
      rw [mul_assoc _ (2 * p - 1), Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring]
  exact mul_neg_of_pos_of_neg hcoeff_pos hsum_neg

private lemma driftPoly_strictConvex_or_concave_of_D {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp_half : p ≠ 1 / 2) {f : ℝ → ℝ}
    (hD :
      ((∀ j ∈ Finset.range (k - 1),
          2 * f (((j : ℝ) + 1) / k) ≤ f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k)) ∧
        (∃ j ∈ Finset.range (k - 1),
          2 * f (((j : ℝ) + 1) / k) < f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k))) ∨
      ((∀ j ∈ Finset.range (k - 1),
          f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k) ≤ 2 * f (((j : ℝ) + 1) / k)) ∧
        (∃ j ∈ Finset.range (k - 1),
          f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k) < 2 * f (((j : ℝ) + 1) / k)))) :
    StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f) ∨
      StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f) := by
  have hcoeff_pos : 0 < (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * ((k : ℝ) - 1) := by
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  have hbin_pos : ∀ (x : ℝ), x ∈ Ioo (-1 : ℝ) 1 → ∀ j ∈ Finset.range (k - 1),
      0 < ((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j) := by
    intro x hx j hj
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hch : 0 < (k - 2).choose j := Nat.choose_pos (by omega)
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have h2x : 0 < 1 - x := by linarith [hx.2]
    positivity
  have hsum_sgn :
      (∀ x ∈ Ioo (-1 : ℝ) 1, 0 < ∑ j ∈ Finset.range (k - 1),
        (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
          (((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j))) ∨
      (∀ x ∈ Ioo (-1 : ℝ) 1, ∑ j ∈ Finset.range (k - 1),
        (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
          (((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j)) < 0) := by
    rcases hD with ⟨hle, ⟨j₀, hj₀, hlt⟩⟩ | ⟨hle, ⟨j₀, hj₀, hlt⟩⟩
    · exact Or.inl fun x hx ↦ Finset.sum_pos'
        (fun j hj ↦ mul_nonneg (by linarith [hle j hj]) (hbin_pos x hx j hj).le)
        ⟨j₀, hj₀, mul_pos (by linarith) (hbin_pos x hx j₀ hj₀)⟩
    · exact Or.inr fun x hx ↦ finset_sum_neg_of_nonpos_of_neg_clt
        (fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hle j hj])
          (hbin_pos x hx j hj).le)
        ⟨j₀, hj₀, mul_neg_of_neg_of_pos (by linarith) (hbin_pos x hx j₀ hj₀)⟩
  have hderiv_eq : ∀ x : ℝ, deriv (deriv (driftPoly k p f)) x =
      ((2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * ((k : ℝ) - 1) * (2 * p - 1)) *
        ∑ j ∈ Finset.range (k - 1),
          (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
            (((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j)) := fun x ↦ by
    rw [(hasDerivAt_deriv_driftPoly hk p f x).deriv]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rcases lt_or_gt_of_ne hp_half with hp_lt | hp_gt <;> rcases hsum_sgn with hs_pos | hs_neg
  · exact Or.inr (strictConcaveOn_of_deriv2_neg (convex_Icc (-1 : ℝ) 1)
      (continuous_driftPoly_clt k p f).continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx
        change deriv (deriv (driftPoly k p f)) x < 0
        rw [hderiv_eq x]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcoeff_pos (by linarith)) (hs_pos x hx))
  · exact Or.inl (strictConvexOn_of_deriv2_pos (convex_Icc (-1 : ℝ) 1)
      (continuous_driftPoly_clt k p f).continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx
        change 0 < deriv (deriv (driftPoly k p f)) x
        rw [hderiv_eq x]
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcoeff_pos (by linarith)) (hs_neg x hx))
  · exact Or.inl (strictConvexOn_of_deriv2_pos (convex_Icc (-1 : ℝ) 1)
      (continuous_driftPoly_clt k p f).continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx
        change 0 < deriv (deriv (driftPoly k p f)) x
        rw [hderiv_eq x]
        exact mul_pos (mul_pos hcoeff_pos (by linarith)) (hs_pos x hx))
  · exact Or.inr (strictConcaveOn_of_deriv2_neg (convex_Icc (-1 : ℝ) 1)
      (continuous_driftPoly_clt k p f).continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx
        change deriv (deriv (driftPoly k p f)) x < 0
        rw [hderiv_eq x]
        exact mul_neg_of_pos_of_neg (mul_pos hcoeff_pos (by linarith)) (hs_neg x hx))

private lemma driftPoly_contracting_of_E {k : ℕ} (hk : 1 ≤ k) {p : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hE :
      (1 / 2 < p ∧ p < 1 / 2 + 1 / (2 * (k : ℝ)) ∧ f 1 < p / (2 * p - 1)) ∨
      (1 / 2 - 1 / (2 * (k : ℝ)) < p ∧ p < 1 / 2 ∧ f 0 < (1 - p) / (1 - 2 * p))) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |driftPoly k p f x - driftPoly k p f y| ≤ c * |x - y| := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let c := (k : ℝ) * |2 * p - 1|
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by
    dsimp [c]
    rcases hE with ⟨hp_gt, hp_lt, _⟩ | ⟨hp_gt, hp_lt, _⟩
    · rw [abs_of_pos (by linarith : 0 < 2 * p - 1)]
      have hsub : 2 * p - 1 < 1 / (k : ℝ) := by
        have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp (by linarith :
          p - 1 / 2 < 1 / (2 * (k : ℝ)))
        rw [lt_div_iff₀ hkpos]; linarith
      calc (k : ℝ) * (2 * p - 1) < (k : ℝ) * (1 / (k : ℝ)) := mul_lt_mul_of_pos_left hsub hkpos
        _ = 1 := mul_one_div_cancel hkpos.ne'
    · rw [abs_of_neg (by linarith : 2 * p - 1 < 0)]
      have hsub : -(2 * p - 1) < 1 / (k : ℝ) := by
        have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp (by linarith :
          1 / 2 - p < 1 / (2 * (k : ℝ)))
        rw [lt_div_iff₀ hkpos]; linarith
      calc (k : ℝ) * -(2 * p - 1) < (k : ℝ) * (1 / (k : ℝ)) := mul_lt_mul_of_pos_left hsub hkpos
        _ = 1 := mul_one_div_cancel hkpos.ne'
  have hderiv_bdd : ∀ x ∈ Icc (-1 : ℝ) 1, ‖deriv (driftPoly k p f) x‖ ≤ c := by
    intro x hx
    rw [(hasDerivAt_driftPoly hk p f x).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ))), abs_of_pos hkpos]
    have hsum_le : |∑ i ∈ Finset.range k,
        (f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) * ((k - 1).choose i : ℝ) *
          (1 + x) ^ i * (1 - x) ^ (k - 1 - i)| ≤ (2 : ℝ) ^ (k - 1) := by
      calc |∑ i ∈ Finset.range k,
            (f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) * ((k - 1).choose i : ℝ) *
              (1 + x) ^ i * (1 - x) ^ (k - 1 - i)|
          ≤ ∑ i ∈ Finset.range k,
              |(f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) * ((k - 1).choose i : ℝ) *
                (1 + x) ^ i * (1 - x) ^ (k - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range k,
              1 * (((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : i < k := Finset.mem_range.mp hi
            have hi0 : (i : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
              ⟨by positivity, (div_le_one hkpos).mpr (by exact_mod_cast hik.le)⟩
            have hi1 : ((i : ℝ) + 1) / k ∈ Icc (0 : ℝ) 1 :=
              ⟨by positivity, (div_le_one hkpos).mpr (by exact_mod_cast Nat.succ_le_of_lt hik)⟩
            have hf_diff : |f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith [(hf _ hi0).1, (hf _ hi0).2, (hf _ hi1).1, (hf _ hi1).2]
            have h1x : 0 ≤ 1 + x := by linarith [hx.1]
            have h2x : 0 ≤ 1 - x := by linarith [hx.2]
            have hch_nn : (0 : ℝ) ≤ ((k - 1).choose i : ℝ) := Nat.cast_nonneg _
            have hbin_nn : 0 ≤ ((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i) := by
              positivity
            simp only [abs_mul, abs_of_nonneg hch_nn,
              abs_of_nonneg (pow_nonneg h1x _), abs_of_nonneg (pow_nonneg h2x _)]
            simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hf_diff hbin_nn
        _ = ((1 + x) + (1 - x)) ^ (k - 1) := by
            rw [show Finset.range k = Finset.range (k - 1 + 1) by congr 1; omega, add_pow]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (2 : ℝ) ^ (k - 1) := by ring_nf
    have h2prod : (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (2 : ℝ) ^ (k - 1) = 1 := by
      have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hk
      rw [← zpow_natCast (2 : ℝ) (k - 1), hk_cast, ← zpow_add₀ (by norm_num),
        show (1 : ℤ) - (k : ℤ) + ((k : ℤ) - 1) = 0 by ring, zpow_zero]
    calc (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * |2 * p - 1| *
          |∑ i ∈ Finset.range k,
            (f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) * ((k - 1).choose i : ℝ) *
              (1 + x) ^ i * (1 - x) ^ (k - 1 - i)|
        ≤ (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * |2 * p - 1| * (2 : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (2 : ℝ) ^ (k - 1)) * c := by dsimp [c]; ring
      _ = c := by rw [h2prod, one_mul]
  refine ⟨c, hc0, hc1, fun x hx y hy ↦ ?_⟩
  have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ ((hasDerivAt_driftPoly hk p f z).congr_deriv
      (hasDerivAt_driftPoly hk p f z).deriv.symm).hasDerivWithinAt)
    hderiv_bdd hy hx
  simpa [Real.norm_eq_abs] using hmv

/-- Unique interior fixed-point and `0 < 1 - H'(xStar)` guarantee under Proposition 4.2
conditions `(C1)`–`(C2)`. -/
theorem tau_pos_of_driftPoly_C {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hC :
      (1 / 2 < p ∧
        (∀ i ∈ Finset.Icc 1 k, f ((i : ℝ) / k) ≤ f (((i - 1 : ℕ) : ℝ) / k)) ∧
        (∃ i ∈ Finset.Icc 1 k, f ((i : ℝ) / k) < f (((i - 1 : ℕ) : ℝ) / k))) ∨
      (p < 1 / 2 ∧
        (∀ i ∈ Finset.Icc 1 k, f (((i - 1 : ℕ) : ℝ) / k) ≤ f ((i : ℝ) / k)) ∧
        (∃ i ∈ Finset.Icc 1 k, f (((i - 1 : ℕ) : ℝ) / k) < f ((i : ℝ) / k)))) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) ∧
      0 < 1 - deriv (driftPoly k p f) xStar :=
  tau_pos_of_driftPoly_criteria hk hp0 hp1 hf (Or.inl (driftPoly_strictAnti_of_C hk hC))

/-- Unique interior fixed-point and `0 < 1 - H'(xStar)` guarantee under Proposition 4.3
conditions `(D1)`–`(D2)` (`k ≥ 2`). -/
theorem tau_pos_of_driftPoly_D {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hD :
      ((∀ j ∈ Finset.range (k - 1),
          2 * f (((j : ℝ) + 1) / k) ≤ f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k)) ∧
        (∃ j ∈ Finset.range (k - 1),
          2 * f (((j : ℝ) + 1) / k) < f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k))) ∨
      ((∀ j ∈ Finset.range (k - 1),
          f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k) ≤ 2 * f (((j : ℝ) + 1) / k)) ∧
        (∃ j ∈ Finset.range (k - 1),
          f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k) < 2 * f (((j : ℝ) + 1) / k)))) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) ∧
      0 < 1 - deriv (driftPoly k p f) xStar :=
  tau_pos_of_driftPoly_criteria (by omega) hp0 hp1 hf
    (Or.inr (Or.inl (driftPoly_strictConvex_or_concave_of_D hk hp_half hD)))

/-- Unique interior fixed-point and `0 < 1 - H'(xStar)` guarantee under Proposition 4.4
conditions `(E1)`–`(E2)`. -/
theorem tau_pos_of_driftPoly_E {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hE :
      (1 / 2 < p ∧ p < 1 / 2 + 1 / (2 * (k : ℝ)) ∧ f 1 < p / (2 * p - 1)) ∨
      (1 / 2 - 1 / (2 * (k : ℝ)) < p ∧ p < 1 / 2 ∧ f 0 < (1 - p) / (1 - 2 * p))) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) ∧
      0 < 1 - deriv (driftPoly k p f) xStar :=
  tau_pos_of_driftPoly_criteria hk hp0 hp1 hf
    (Or.inr (Or.inr (driftPoly_contracting_of_E hk hf hE)))

/-- **Theorem 4.5** (`\label{thm:main_2}`, second part): under any of `(B1)` strictly decreasing
`H`, `(B2)` strictly convex or strictly concave `H`, or `(B3)` contracting `H`, there exists a
unique fixed point `xStar ∈ (-1, 1)` with `τ := 1 - H'(xStar) > 0` satisfying all three fluctuation
regimes of Theorem 4.5. -/
theorem thm_main_2_of_criteria {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f)
    (hcrit :
      StrictAntiOn (driftPoly k p f) (Icc (-1 : ℝ) 1) ∨
      (StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f) ∨
        StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f)) ∨
      ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
        |driftPoly k p f x - driftPoly k p f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) ∧
      let τ := 1 - deriv (driftPoly k p f) xStar
      0 < τ ∧
      (τ < 1 / 2 → ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * (walkPosition X n ω / n - xStar)) atTop (𝓝 (W ω))) ∧
      (τ = 1 / 2 → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
        [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
        HasLaw Z (gaussianReal 0 (1 - xStar ^ 2).toNNReal) P' →
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - xStar))
          atTop Z (fun _ ↦ P) P') ∧
      (1 / 2 < τ → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
        [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
        HasLaw Z (gaussianReal 0 ((1 - xStar ^ 2) / (2 * τ - 1)).toNNReal) P' →
        TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - xStar))
          atTop Z (fun _ ↦ P) P') := by
  obtain ⟨xStar, hxStar_ioo, hxStar_uniq, hτ_pos⟩ :=
    tau_pos_of_driftPoly_criteria hk hp0 hp1 hf hcrit
  have h1 := thm_main_2 hk hp0 hp1 hp_half hf h (Ioo_subset_Icc_self hxStar_ioo) hxStar_uniq hτ_pos
  exact ⟨xStar, hxStar_ioo, hxStar_uniq, hτ_pos, h1.1, h1.2.1, h1.2.2⟩

/-- Combined subcritical, critical, and supercritical fluctuation conclusions of Theorem 4.5
for `S_n / n` around `xStar` with contraction rate `τ` and limiting variance numerator
`1 - xStar ^ 2`. -/
abbrev ConstantERWFluctuations {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (xStar τ : ℝ) : Prop :=
  (τ < 1 / 2 → ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * (walkPosition X n ω / n - xStar)) atTop (𝓝 (W ω))) ∧
  (τ = 1 / 2 → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
    HasLaw Z (gaussianReal 0 (1 - xStar ^ 2).toNNReal) P' →
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - xStar))
      atTop Z (fun _ ↦ P) P') ∧
  (1 / 2 < τ → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
    HasLaw Z (gaussianReal 0 ((1 - xStar ^ 2) / (2 * τ - 1)).toNNReal) P' →
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - xStar))
      atTop Z (fun _ ↦ P) P')

/-- **Theorem 4.5** (`\label{thm:main_2}`, Proposition 4.2 part): fluctuation regimes under
`(C1)` or `(C2)`. -/
theorem thm_main_2_of_C {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f)
    (hC :
      (1 / 2 < p ∧
        (∀ i ∈ Finset.Icc 1 k, f ((i : ℝ) / k) ≤ f (((i - 1 : ℕ) : ℝ) / k)) ∧
        (∃ i ∈ Finset.Icc 1 k, f ((i : ℝ) / k) < f (((i - 1 : ℕ) : ℝ) / k))) ∨
      (p < 1 / 2 ∧
        (∀ i ∈ Finset.Icc 1 k, f (((i - 1 : ℕ) : ℝ) / k) ≤ f ((i : ℝ) / k)) ∧
        (∃ i ∈ Finset.Icc 1 k, f (((i - 1 : ℕ) : ℝ) / k) < f ((i : ℝ) / k)))) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) ∧
      0 < 1 - deriv (driftPoly k p f) xStar ∧
      ConstantERWFluctuations P X xStar (1 - deriv (driftPoly k p f) xStar) := by
  have hp_half : p ≠ 1 / 2 := by rcases hC with ⟨hp, _⟩ | ⟨hp, _⟩ <;> linarith
  exact thm_main_2_of_criteria hk hp0 hp1 hp_half hf h (Or.inl (driftPoly_strictAnti_of_C hk hC))

/-- **Theorem 4.5** (`\label{thm:main_2}`, Proposition 4.3 part): fluctuation regimes under
`(D1)` or `(D2)` (`k ≥ 2`). -/
theorem thm_main_2_of_D {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 2 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f)
    (hD :
      ((∀ j ∈ Finset.range (k - 1),
          2 * f (((j : ℝ) + 1) / k) ≤ f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k)) ∧
        (∃ j ∈ Finset.range (k - 1),
          2 * f (((j : ℝ) + 1) / k) < f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k))) ∨
      ((∀ j ∈ Finset.range (k - 1),
          f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k) ≤ 2 * f (((j : ℝ) + 1) / k)) ∧
        (∃ j ∈ Finset.range (k - 1),
          f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k) < 2 * f (((j : ℝ) + 1) / k)))) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) ∧
      0 < 1 - deriv (driftPoly k p f) xStar ∧
      ConstantERWFluctuations P X xStar (1 - deriv (driftPoly k p f) xStar) :=
  thm_main_2_of_criteria (by omega) hp0 hp1 hp_half hf h
    (Or.inr (Or.inl (driftPoly_strictConvex_or_concave_of_D hk hp_half hD)))

/-- **Theorem 4.5** (`\label{thm:main_2}`, Proposition 4.4 part): fluctuation regimes under
`(E1)` or `(E2)`. -/
theorem thm_main_2_of_E {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f)
    (hE :
      (1 / 2 < p ∧ p < 1 / 2 + 1 / (2 * (k : ℝ)) ∧ f 1 < p / (2 * p - 1)) ∨
      (1 / 2 - 1 / (2 * (k : ℝ)) < p ∧ p < 1 / 2 ∧ f 0 < (1 - p) / (1 - 2 * p))) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) ∧
      0 < 1 - deriv (driftPoly k p f) xStar ∧
      ConstantERWFluctuations P X xStar (1 - deriv (driftPoly k p f) xStar) := by
  have hp_half : p ≠ 1 / 2 := by rcases hE with ⟨hp, _⟩ | ⟨_, hp, _⟩ <;> linarith
  exact thm_main_2_of_criteria hk hp0 hp1 hp_half hf h
    (Or.inr (Or.inr (driftPoly_contracting_of_E hk hf hE)))

/-! ### Theorem 4.7: Fluctuations for Growing Sample Sizes -/

/-- **Theorem 4.7**: for the with-replacement elephant random walk with
growing sample size `1 ≤ k(n)` (`k(n) → ∞`), `f ∈ C^2[0, 1]`, and unique fixed point
`xStar ∈ [0, 1]` of `g = reinforcementProb p f` with `τ := 1 - g'(xStar) > 0`, under the unified
bias-decay condition `DriftBiasDecay 1 τ (fun n ↦ (k n)⁻¹)` and `(F4)`
(`∑ (n + 1)⁻¹ (k n)⁻¹ < ∞`), we have:
* `n^τ (S_n / n - (2 xStar - 1))` converges a.s. when `τ < 1/2`;
* `√(n / log n) (S_n / n - (2 xStar - 1)) →ᵈ N(0, 4 xStar (1 - xStar))` when `τ = 1/2`;
* `√n (S_n / n - (2 xStar - 1)) →ᵈ N(0, 4 xStar (1 - xStar) / (2τ - 1))` when `τ > 1/2`. -/
theorem thm_main_4 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ → ℕ} (hk : ∀ n ≥ 1, 1 ≤ k n) (hk_top : Tendsto k atTop atTop)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (_hp_half : p ≠ 1 / 2) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (h : IsWithReplacementERW P ℱ X k U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (0 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar)
    (hτ_pos : 0 < 1 - (2 * p - 1) * f' xStar)
    (hb_decay : DriftBiasDecay 1 (1 - (2 * p - 1) * f' xStar) (fun n ↦ (k n : ℝ)⁻¹))
    (hF4 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (k n : ℝ)⁻¹)) :
    let τ := 1 - (2 * p - 1) * f' xStar
    let yStar := 2 * xStar - 1
    (τ < 1 / 2 → ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * (walkPosition X n ω / n - yStar)) atTop (𝓝 (W ω))) ∧
    (τ = 1 / 2 → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
      HasLaw Z (gaussianReal 0 (4 * xStar * (1 - xStar)).toNNReal) P' →
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - yStar))
        atTop Z (fun _ ↦ P) P') ∧
    (1 / 2 < τ → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
      HasLaw Z (gaussianReal 0 (4 * xStar * (1 - xStar) / (2 * τ - 1)).toNNReal) P' →
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - yStar))
        atTop Z (fun _ ↦ P) P') := by
  dsimp only
  set τ : ℝ := 1 - (2 * p - 1) * f' xStar
  set yStar : ℝ := 2 * xStar - 1
  have hf_cont : ContinuousOn f (Icc 0 1) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  obtain ⟨_, hyStar_ioo, _⟩ :=
    limitDrift_attractor_of_unique_fixedPoint hp0 hp1 hf_cont hf hxStar_mem hxStar_uniq
  obtain ⟨M₂, hM₂_bnd⟩ := isCompact_Icc.exists_bound_of_continuousOn hf''_cont
  have hM₂_nn : 0 ≤ M₂ :=
    (abs_nonneg (f'' 0)).trans
      (by simpa [Real.norm_eq_abs] using hM₂_bnd 0 ⟨le_rfl, zero_le_one⟩)
  have hf''_abs : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ M₂ := fun t ht ↦ by
    simpa [Real.norm_eq_abs] using hM₂_bnd t ht
  have hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 yStar) :=
    withReplacement_as_of_C2 hk hp0 hp1 hM₂_nn hf hf_deriv hf'_deriv hf''_abs hF4 h
      hxStar_mem hxStar_uniq
  let G : ℕ → ℝ → ℝ := driftPolySeq k p f
  let G_inf : ℝ → ℝ := fun y ↦ scaledReinforcement p f ((1 + y) / 2)
  let C_b : ℝ := |2 * p - 1| * M₂ / 4
  let b : ℕ → ℝ := fun n ↦ C_b * (k n : ℝ)⁻¹
  have hC_b : 0 ≤ C_b := by positivity
  have hG_meas : ∀ n ≥ 1, Measurable (G n) := fun n _ ↦ by
    dsimp [G]
    rw [show driftPolySeq k p f n = driftPoly (k n) p f from funext (driftPolySeq_def k p f n)]
    exact (continuous_driftPoly_clt (k n) p f).measurable
  have hcond : ∀ n ≥ 1, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n) := by
    intro n hn
    filter_upwards [condExp_step_withReplacement h hn] with ω hω
    dsimp [G]; rw [driftPolySeq_def]; exact hω
  have hG_diff : ∀ n ≥ 1, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n := by
    intro n hn ω
    have hx_mem := walkPosition_div_mem_Icc h.step_pm_one hn ω
    have hy_mem : (1 + walkPosition X n ω / n) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
    have hbern := abs_eval_bernsteinOperator_sub_le_of_second_deriv (hk n hn) hM₂_nn
      hf_deriv hf'_deriv hf''_abs hy_mem
    dsimp [G, G_inf]
    rw [driftPolySeq_sub_scaledReinforcement, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |2 * p - 1| *
          |(Polynomial.bernsteinOperator (k n) f).eval ((1 + walkPosition X n ω / n) / 2) -
            f ((1 + walkPosition X n ω / n) / 2)|
        ≤ 2 * |2 * p - 1| * (M₂ / (8 * (k n : ℝ))) :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
      _ = b n := by dsimp [b, C_b]; ring
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ (k n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk_top)
    simpa only [mul_zero] using hinv.const_mul C_b
  have hb_decay' : DriftBiasDecay 1 τ b := driftBiasDecay_mul_const 1 hτ_pos hC_b hb_decay
  have hGinf_contOn : ContinuousOn G_inf (Icc (-1) 1) := by
    dsimp [G_inf]
    have harg : Continuous (fun y : ℝ ↦ (1 + y) / 2) := by fun_prop
    have hf_comp : ContinuousOn (fun y ↦ f ((1 + y) / 2)) (Icc (-1) 1) :=
      hf_cont.comp harg.continuousOn fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [show (fun y ↦ scaledReinforcement p f ((1 + y) / 2)) =
        fun y ↦ 2 * ((2 * p - 1) * f ((1 + y) / 2) + (1 - p)) - 1 from
      funext fun y ↦ by rw [scaledReinforcement_def, reinforcementProb_apply]]
    exact ((continuousOn_const.mul ((continuousOn_const.mul hf_comp).add continuousOn_const)).sub
      continuousOn_const)
  have hfix : reinforcementProb p f xStar = xStar := (hxStar_uniq xStar hxStar_mem).mpr rfl
  have hGinf_fix : G_inf yStar = yStar := by
    dsimp [G_inf, yStar]
    rw [show (1 + (2 * xStar - 1)) / 2 = xStar by ring, scaledReinforcement_def, hfix]
  have hGinf_quad : ∀ y ∈ Icc (-1 : ℝ) 1,
      |G_inf y - y + τ * (y - yStar)| ≤ C_b * (y - yStar) ^ 2 :=
    scaledReinforcement_quadratic_remainder_Icc hxStar_mem hfix hf_deriv hf'_deriv hf''_abs rfl
  refine ⟨fun hτ_lt ↦ ?_, fun hτ_eq _ _ _ _ _ hZ ↦ ?_, fun hτ_gt _ _ _ _ _ hZ ↦ ?_⟩
  · exact sa_rate_ae_of_lt_half le_rfl hyStar_ioo hτ_pos hC_b h.step_zero h.step_pm_one
      h.adapted_X hG_meas hcond hG_diff hb_lim hb_decay'
      (hGinf_contOn.continuousAt (Icc_mem_nhds hyStar_ioo.1 hyStar_ioo.2)) hGinf_fix hGinf_quad hAS
      hτ_lt
  · have hv_eq : (4 * xStar * (1 - xStar)).toNNReal =
        ⟨1 - yStar ^ 2, by nlinarith [hyStar_ioo.1, hyStar_ioo.2]⟩ := by
      rw [Real.toNNReal_of_nonneg (by nlinarith [hxStar_mem.1, hxStar_mem.2])]
      exact Subtype.ext (by dsimp [yStar]; ring)
    rw [hv_eq] at hZ
    exact sa_clt_of_eq_half le_rfl hyStar_ioo hτ_pos hC_b h.step_zero h.step_pm_one
      h.adapted_X hG_meas hcond hG_diff hb_lim hb_decay' hGinf_contOn hGinf_fix hGinf_quad hAS
      hτ_eq hZ
  · have hv_eq : (4 * xStar * (1 - xStar) / (2 * τ - 1)).toNNReal =
        ⟨(1 - yStar ^ 2) / (2 * τ - 1),
          div_nonneg (by nlinarith [hyStar_ioo.1, hyStar_ioo.2]) (by linarith)⟩ := by
      rw [Real.toNNReal_of_nonneg
        (div_nonneg (by nlinarith [hxStar_mem.1, hxStar_mem.2]) (by linarith))]
      exact Subtype.ext (by dsimp [yStar]; ring)
    rw [hv_eq] at hZ
    exact sa_clt_of_gt_half le_rfl hyStar_ioo hτ_pos hC_b h.step_zero h.step_pm_one
      h.adapted_X hG_meas hcond hG_diff hb_lim hb_decay' hGinf_contOn hGinf_fix hGinf_quad hAS
      hτ_gt hZ

/-- Remark after Theorem 4.7: when `0 < τ < 1/2`, the first criterion of `DriftBiasDecay 1 τ`
already implies `(F4)` (`Summable (fun n ↦ ((n : ℝ) + 1)⁻¹ * (k n : ℝ)⁻¹)`), yielding the
subcritical almost-sure rate without assuming `(F4)` separately. -/
theorem thm_main_4_lt_half_of_decay {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ → ℕ} (hk : ∀ n ≥ 1, 1 ≤ k n) (hk_top : Tendsto k atTop atTop)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (h : IsWithReplacementERW P ℱ X k U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (0 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar)
    (hτ_pos : 0 < 1 - (2 * p - 1) * f' xStar)
    (hτ_lt : 1 - (2 * p - 1) * f' xStar < 1 / 2)
    (hb_decay : DriftBiasDecay 1 (1 - (2 * p - 1) * f' xStar) (fun n ↦ (k n : ℝ)⁻¹)) :
    ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - (2 * p - 1) * f' xStar) *
        (walkPosition X n ω / n - (2 * xStar - 1))) atTop (𝓝 (W ω)) :=
  (thm_main_4.{_, 0, 0} hk hk_top hp0 hp1 hp_half hf hf_deriv hf'_deriv hf''_cont h hxStar_mem
    hxStar_uniq hτ_pos hb_decay
    (summable_inv_succ_of_driftBiasDecay_lt_half hτ_pos hτ_lt hb_decay)).1 hτ_lt

/-! ### Criteria `(G1)`–`(G3)` and Corollary 4.8 -/

/-- Unique interior fixed-point and positive contraction (`0 < 1 - (2p - 1) f'(xStar)`) guarantee
for `g = reinforcementProb p f` under any of `(G1)`, `(G2)`, or `(G3)`. -/
theorem tau_pos_of_reinforcement_criteria {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hG :
      ((1 / 2 < p ∧ StrictAntiOn f (Icc 0 1)) ∨ (p < 1 / 2 ∧ StrictMonoOn f (Icc 0 1))) ∨
      (StrictConvexOn ℝ (Icc (0 : ℝ) 1) f ∨ StrictConcaveOn ℝ (Icc (0 : ℝ) 1) f) ∨
      ∃ c : ℝ, 0 ≤ c ∧ c * |2 * p - 1| < 1 ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Ioo (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar) ∧
      0 < 1 - (2 * p - 1) * f' xStar := by
  have hf_cont : ContinuousOn f (Icc 0 1) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  have hex : ∃ xStar ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar := by
    rcases hG with hmono | hconv | ⟨c, hc0, hc1, hlip⟩
    · exact existsUnique_fixedPoint_reinforcementProb_of_strictAnti hp0 hp1 hf_cont hf hmono
    · exact existsUnique_fixedPoint_reinforcementProb_of_strictConvex_or_concave hp0 hp1 hp_half
        hf_cont hf hconv
    · exact existsUnique_fixedPoint_reinforcementProb_of_lipschitz hp0 hp1 hc0 hc1 hf hlip
  obtain ⟨xStar, hxStar_mem, hxStar_uniq⟩ := hex
  obtain ⟨hxStar_ioo, _⟩ :=
    limitDrift_attractor_of_unique_fixedPoint hp0 hp1 hf_cont hf hxStar_mem hxStar_uniq
  have hfix : reinforcementProb p f xStar = xStar := (hxStar_uniq xStar hxStar_mem).mpr rfl
  have hf_at : HasDerivAt f (f' xStar) xStar :=
    (hf_deriv xStar hxStar_mem).hasDerivAt (Icc_mem_nhds hxStar_ioo.1 hxStar_ioo.2)
  refine ⟨xStar, hxStar_ioo, hxStar_uniq, ?_⟩
  rcases hG with hmono | hconv | ⟨c, hc0, hc1, hlip⟩
  · have hlim : Tendsto (slope f xStar) (𝓝[>] xStar) (𝓝 (f' xStar)) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hf_at.hasDerivWithinAt (s := Ioi xStar))
    rcases hmono with ⟨hp, hanti⟩ | ⟨hp, hmon⟩
    · have hle0 : ∀ᶠ y in 𝓝[>] xStar, slope f xStar y ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT hxStar_ioo.2] with y hy
        have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hxStar_ioo.1.le.trans hy.1.le, hy.2.le⟩
        have hlt : f y < f xStar := hanti hxStar_mem hy_mem hy.1
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (sub_pos.mpr hy.1).le
      have hf'_nonpos : f' xStar ≤ 0 := le_of_tendsto hlim hle0
      have hmul : (2 * p - 1) * f' xStar ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hf'_nonpos
      linarith
    · have hge0 : ∀ᶠ y in 𝓝[>] xStar, 0 ≤ slope f xStar y := by
        filter_upwards [Ioo_mem_nhdsGT hxStar_ioo.2] with y hy
        have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hxStar_ioo.1.le.trans hy.1.le, hy.2.le⟩
        have hlt : f xStar < f y := hmon hxStar_mem hy_mem hy.1
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr hlt.le) (sub_pos.mpr hy.1).le
      have hf'_nonneg : 0 ≤ f' xStar := ge_of_tendsto hlim hge0
      have hmul : (2 * p - 1) * f' xStar ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hf'_nonneg
      linarith
  · have hg_eq : reinforcementProb p f = fun x ↦ (2 * p - 1) * f x + (1 - p) :=
      funext (reinforcementProb_apply p f)
    have hg_at : HasDerivAt (reinforcementProb p f) ((2 * p - 1) * f' xStar) xStar := by
      rw [hg_eq]
      exact (hf_at.const_mul (2 * p - 1)).add_const (1 - p)
    have hg_conv : StrictConvexOn ℝ (Icc (0 : ℝ) 1) (reinforcementProb p f) ∨
        StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (reinforcementProb p f) := by
      rcases lt_or_gt_of_ne hp_half with hlt | hgt
      · have hneg : 2 * p - 1 < 0 := by linarith
        rcases hconv with hc | hcc
        · refine Or.inr ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
          have h1 := hc.2 hx hy hxy ha hb hab
          simp only [reinforcementProb_apply, smul_eq_mul] at h1 ⊢
          nlinarith
        · refine Or.inl ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
          have h1 := hcc.2 hx hy hxy ha hb hab
          simp only [reinforcementProb_apply, smul_eq_mul] at h1 ⊢
          nlinarith
      · have hpos : 0 < 2 * p - 1 := by linarith
        rcases hconv with hc | hcc
        · refine Or.inl ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
          have h1 := hc.2 hx hy hxy ha hb hab
          simp only [reinforcementProb_apply, smul_eq_mul] at h1 ⊢
          nlinarith
        · refine Or.inr ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
          have h1 := hcc.2 hx hy hxy ha hb hab
          simp only [reinforcementProb_apply, smul_eq_mul] at h1 ⊢
          nlinarith
    rcases hg_conv with hc | hcc
    · have hsl : (2 * p - 1) * f' xStar < slope (reinforcementProb p f) xStar 1 :=
        hc.lt_slope_of_hasDerivAt hxStar_mem ⟨zero_le_one, le_rfl⟩ hxStar_ioo.2 hg_at
      have hg1 : reinforcementProb p f 1 < 1 :=
        reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
          (hf 1 ⟨zero_le_one, le_rfl⟩).2
      have hsl_lt : slope (reinforcementProb p f) xStar 1 < 1 := by
        rw [slope_def_field, hfix, div_lt_one (by linarith [hxStar_ioo.2])]
        linarith
      linarith
    · have hsl : (2 * p - 1) * f' xStar < slope (reinforcementProb p f) 0 xStar :=
        hcc.lt_slope_of_hasDerivAt ⟨le_rfl, zero_le_one⟩ hxStar_mem hxStar_ioo.1 hg_at
      have hg0 : 0 < reinforcementProb p f 0 :=
        reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
          (hf 0 ⟨le_rfl, zero_le_one⟩).2
      have hsl_lt : slope (reinforcementProb p f) 0 xStar < 1 := by
        rw [slope_def_field, hfix, sub_zero, div_lt_one hxStar_ioo.1]
        linarith
      linarith
  · have hlim : Tendsto (fun y ↦ |slope f xStar y|) (𝓝[>] xStar) (𝓝 |f' xStar|) :=
      (continuous_abs.continuousAt.tendsto).comp
        ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
          (hf_at.hasDerivWithinAt (s := Ioi xStar)))
    have hlec : ∀ᶠ y in 𝓝[>] xStar, |slope f xStar y| ≤ c := by
      filter_upwards [Ioo_mem_nhdsGT hxStar_ioo.2] with y hy
      have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hxStar_ioo.1.le.trans hy.1.le, hy.2.le⟩
      have hy_pos : 0 < y - xStar := sub_pos.mpr hy.1
      rw [slope_def_field, abs_div, abs_of_pos hy_pos, div_le_iff₀ hy_pos]
      simpa only [abs_of_pos hy_pos] using hlip y hy_mem xStar hxStar_mem
    have hf'_abs : |f' xStar| ≤ c := le_of_tendsto hlim hlec
    have hprod_abs : |(2 * p - 1) * f' xStar| < 1 := by
      rw [abs_mul]
      calc |2 * p - 1| * |f' xStar| ≤ |2 * p - 1| * c :=
            mul_le_mul_of_nonneg_left hf'_abs (abs_nonneg _)
        _ = c * |2 * p - 1| := mul_comm _ _
        _ < 1 := hc1
    linarith [(abs_lt.mp hprod_abs).2]

/-- Combined subcritical, critical, and supercritical fluctuation conclusions of Theorem 4.7
for `S_n / n` around `2 xStar - 1` with contraction rate `τ` and limiting variance numerator
`4 xStar (1 - xStar)`. -/
abbrev GrowingERWFluctuations {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (xStar τ : ℝ) : Prop :=
  (τ < 1 / 2 → ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * (walkPosition X n ω / n - (2 * xStar - 1)))
      atTop (𝓝 (W ω))) ∧
  (τ = 1 / 2 → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
    HasLaw Z (gaussianReal 0 (4 * xStar * (1 - xStar)).toNNReal) P' →
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - (2 * xStar - 1)))
      atTop Z (fun _ ↦ P) P') ∧
  (1 / 2 < τ → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
    HasLaw Z (gaussianReal 0 (4 * xStar * (1 - xStar) / (2 * τ - 1)).toNNReal) P' →
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - (2 * xStar - 1)))
      atTop Z (fun _ ↦ P) P')

/-- Remark after Theorem 4.7 under criteria `(G1)`–`(G3)`: there exists a
unique fixed point `xStar ∈ (0, 1)` with `τ := 1 - (2p - 1) f'(xStar) > 0` such that if
`DriftBiasDecay 1 τ (fun n ↦ (k n)⁻¹)` holds at `xStar`, all three fluctuation regimes hold. -/
theorem thm_main_4_of_criteria {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ → ℕ} (hk : ∀ n ≥ 1, 1 ≤ k n) (hk_top : Tendsto k atTop atTop)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (h : IsWithReplacementERW P ℱ X k U p q f)
    (hF4 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (k n : ℝ)⁻¹))
    (hG :
      ((1 / 2 < p ∧ StrictAntiOn f (Icc 0 1)) ∨ (p < 1 / 2 ∧ StrictMonoOn f (Icc 0 1))) ∨
      (StrictConvexOn ℝ (Icc (0 : ℝ) 1) f ∨ StrictConcaveOn ℝ (Icc (0 : ℝ) 1) f) ∨
      ∃ c : ℝ, 0 ≤ c ∧ c * |2 * p - 1| < 1 ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Ioo (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar) ∧
      0 < 1 - (2 * p - 1) * f' xStar ∧
      (DriftBiasDecay 1 (1 - (2 * p - 1) * f' xStar) (fun n ↦ (k n : ℝ)⁻¹) →
        GrowingERWFluctuations P X xStar (1 - (2 * p - 1) * f' xStar)) := by
  obtain ⟨xStar, hxStar_ioo, hxStar_uniq, hτ_pos⟩ :=
    tau_pos_of_reinforcement_criteria hp0 hp1 hp_half hf hf_deriv hG
  refine ⟨xStar, hxStar_ioo, hxStar_uniq, hτ_pos, fun hb_decay ↦ ?_⟩
  have h4 := thm_main_4 hk hk_top hp0 hp1 hp_half hf hf_deriv hf'_deriv hf''_cont h
    (Ioo_subset_Icc_self hxStar_ioo) hxStar_uniq hτ_pos hb_decay hF4
  exact ⟨h4.1, h4.2.1, h4.2.2⟩

/-- **Corollary 4.8**: if `f ∈ C^2[0, 1]`, `g = reinforcementProb p f` has
a unique fixed point `xStar ∈ [0, 1]` with `τ := 1 - (2p - 1) f'(xStar) > 0`, and
`k(n) = Θ(n^α)` with `α > τ` when `τ ≤ 1/2` and `α > 1/2` when `τ > 1/2`, then all three
fluctuation regimes of Theorem 4.7 hold. -/
theorem cor_main_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ → ℕ} (hk : ∀ n ≥ 1, 1 ≤ k n)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (h : IsWithReplacementERW P ℱ X k U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (0 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar)
    (hτ_pos : 0 < 1 - (2 * p - 1) * f' xStar)
    {α : ℝ} (hα : (1 - (2 * p - 1) * f' xStar ≤ 1 / 2 → 1 - (2 * p - 1) * f' xStar < α) ∧
      (1 / 2 < 1 - (2 * p - 1) * f' xStar → 1 / 2 < α))
    (hΘ : IsTheta (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ α)) :
    let τ := 1 - (2 * p - 1) * f' xStar
    let yStar := 2 * xStar - 1
    (τ < 1 / 2 → ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * (walkPosition X n ω / n - yStar)) atTop (𝓝 (W ω))) ∧
    (τ = 1 / 2 → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
      HasLaw Z (gaussianReal 0 (4 * xStar * (1 - xStar)).toNNReal) P' →
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - yStar))
        atTop Z (fun _ ↦ P) P') ∧
    (1 / 2 < τ → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
      HasLaw Z (gaussianReal 0 (4 * xStar * (1 - xStar) / (2 * τ - 1)).toNNReal) P' →
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - yStar))
        atTop Z (fun _ ↦ P) P') := by
  have hα_pos : 0 < α := by
    rcases le_or_gt (1 - (2 * p - 1) * f' xStar) (1 / 2) with hle | hgt
    · linarith [hα.1 hle]
    · linarith [hα.2 hgt]
  have hk_top : Tendsto k atTop atTop := by
    rw [isTheta_def] at hΘ
    obtain ⟨C₁, _, hC₁, _, hEv⟩ := hΘ
    have hlim : Tendsto (fun n : ℕ ↦ C₁ * (n : ℝ) ^ α) atTop atTop :=
      ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop hC₁
    have hk_real : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hlim
      filter_upwards [hEv, eventually_ge_atTop 1] with n ⟨hlo, _⟩ hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hrpow_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
      rw [abs_of_pos hrpow_pos, abs_of_nonneg (Nat.cast_nonneg (k n))] at hlo
      exact hlo.le
    rw [tendsto_atTop]
    intro B
    filter_upwards [hk_real.eventually (eventually_ge_atTop (B : ℝ))] with n hn
    exact Nat.cast_le.mp hn
  obtain ⟨hb_decay, hF4⟩ := driftBiasDecay_of_isTheta_rpow 1 hτ_pos hα hΘ
  exact thm_main_4 hk hk_top hp0 hp1 hp_half hf hf_deriv hf'_deriv hf''_cont h
    hxStar_mem hxStar_uniq hτ_pos hb_decay hF4

end

end Papers.arxiv_2507_14626
