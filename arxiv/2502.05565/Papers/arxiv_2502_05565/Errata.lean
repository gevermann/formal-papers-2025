module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Baheri, Marzieh Amiri Shahbazi,
   "Multi-Scale Conformal Prediction: A Theoretical Framework with Coverage Guarantees",
   arXiv:2502.05565, https://arxiv.org/abs/2502.05565. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05565.Allocation
public import Papers.arxiv_2502_05565.Asymptotics
public import Papers.arxiv_2502_05565.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples for `arXiv:2502.05565`

This module provides compiling counterexamples on genuine mathematical objects satisfying all
standing and local assumptions of Baheri and Shahbazi (`arXiv:2502.05565`) for two statement
discrepancies in Section 4:

1. **Theorem 3 (Optimal Allocation of Miscoverage Levels, `main.tex` lines 428, 520, 564)**:
   - Positive, strictly decreasing, and convex expected set-size curves $f_k(\alpha_k)$ need not
     be log-convex: for $f_0(\alpha_0) = 4 - 3\alpha_0$ and $f_1(\alpha_1) = 4 -
     \frac{5}{2}\alpha_1$
     on $(0, 1)$ with total miscoverage $\alpha_{\mathrm{tot}} = 1/2$, the Lagrangian stationary
     point
     $(\alpha_0^*, \alpha_1^*) = (7/60, 23/60)$ where $\psi_0(\alpha_0^*) = \psi_1(\alpha_1^*)$
     attains a strictly larger objective value than the uniform split $(1/4, 1/4)$ (it is a
     strict local maximum rather than a minimum).
   - Even when each $f_k$ is strictly positive, strictly decreasing, strictly convex, and strictly
     log-convex on $(0, 1)$—such as $f_0(\alpha_0) = (\alpha_0 + 1/5)^{-1}$ and
     $f_1(\alpha_1) = (\alpha_1 + 1/2)^{-1}$ with $\alpha_{\mathrm{tot}} = 1/2$—the negative
     elasticity $\psi_k(\alpha_k) = -(\alpha_k + c_k)^{-1}$ is strictly increasing in $\alpha_k$,
     so $|\psi_k(\alpha_k)|$ is strictly decreasing in $\alpha_k$. Consequently, although scale $0$
     has strictly larger $|\psi_0(\bar{\alpha})| > |\psi_1(\bar{\alpha})|$ and steeper rate of
     decrease at every equal budget $\bar{\alpha} \in (0, 1)$, the unique global minimizer
     equalizing $\psi_0(\alpha_0^*) = \psi_1(\alpha_1^*)$ assigns $\alpha_0^* = 2/5 > 1/10 =
     \alpha_1^*$.

2. **Theorem 5 (Asymptotic Optimality of Multi-Scale Conformal Prediction, `main.tex` lines
   751–755, 841, 868–874)**:
   - Because the asymptotic multi-scale prediction set is
     $C_\infty(x) = \{y \in \mathcal{Y} : p_\infty(y) > \max_k \alpha_k\}$ rather than
     $\{y \in \mathcal{Y} : p_\infty(y) > \alpha\}$, when $K \ge 2$ and $\alpha_k > 0$ we have
     $\max_k \alpha_k < \alpha$, so $C_\infty(x)$ can be strictly larger than the minimal oracle
     set $C^*(x)$ achieving conditional coverage $1 - \alpha$. On $\mathcal{Y} = \{0, 1, 2\}$ with
     conditional probabilities $(1/2, 1/4, 1/4)$ and $\alpha_0 = \alpha_1 = 1/5$
     ($\alpha_{\mathrm{tot}} = 2/5$), $C^* = \{0, 1\}$ has cardinality $2$ and coverage $3/4 \ge
     3/5$, whereas $C_\infty = \{0, 1, 2\}$ has cardinality $3 > 2$.

## Main declarations

- `Papers.«arxiv-2502.05565».theorem3_decreasing_convex_not_log_convex`: Linear decreasing convex
  curves whose Lagrangian stationary point is outperformed by the uniform split.
- `Papers.«arxiv-2502.05565».theorem3_logConvex_allocation_direction`: Strictly decreasing,
  strictly convex, strictly log-convex curves where the scale with larger $|\psi_k|$ receives
  strictly larger optimal miscoverage $\alpha_0^* > \alpha_1^*$.
- `Papers.«arxiv-2502.05565».theorem5_asymptotic_set_strictly_larger_than_oracle`: Two-scale finite
  classification witness where `asymptoticMultiScalePredSet` has cardinality `3` while the minimal
  oracle set at level $1 - \alpha$ has cardinality `2`.

## Source correspondence

- `main.tex` (`arXiv:2502.05565`):
  - Section 4, Theorem 3 (lines 424–567): `theorem3_decreasing_convex_not_log_convex`,
    `theorem3_logConvex_allocation_direction`.
  - Section 4, Theorem 5 (lines 728–876): `theorem5_asymptotic_set_strictly_larger_than_oracle`.

See `README.md#formalization-notes` for full mathematical explanations and source citations.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_05565

section Theorem3Errata

private noncomputable def linCurve0 (t : ℝ) : ℝ := 4 - 3 * t

private noncomputable def linCurve1 (t : ℝ) : ℝ := 4 - (5 / 2) * t

private lemma hasDerivAt_linCurve0 (t : ℝ) : HasDerivAt linCurve0 (-3) t := by
  convert (hasDerivAt_const t (4 : ℝ)).sub ((hasDerivAt_id t).const_mul (3 : ℝ)) using 1
  · ext s
    simp [linCurve0]
  · norm_num

private lemma hasDerivAt_linCurve1 (t : ℝ) : HasDerivAt linCurve1 (-(5 / 2)) t := by
  convert (hasDerivAt_const t (4 : ℝ)).sub ((hasDerivAt_id t).const_mul (5 / 2 : ℝ)) using 1
  · ext s
    simp [linCurve1]
  · norm_num

private lemma convexOn_linCurve0 : ConvexOn ℝ (Set.Ioo 0 1) linCurve0 := by
  refine ⟨convex_Ioo 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [linCurve0, smul_eq_mul]
  nlinarith

private lemma convexOn_linCurve1 : ConvexOn ℝ (Set.Ioo 0 1) linCurve1 := by
  refine ⟨convex_Ioo 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [linCurve1, smul_eq_mul]
  nlinarith

/-- **Counterexample 1(a) to Theorem 3 (`arXiv:2502.05565`, `main.tex` lines 428, 520)**:
There exist positive, strictly decreasing, convex curves $f_0(\alpha_0) = 4 - 3\alpha_0$ and
$f_1(\alpha_1) = 4 - \frac{5}{2}\alpha_1$ on $(0, 1)$ satisfying every hypothesis of Theorem 3
with total miscoverage $\alpha_{\mathrm{tot}} = 1/2$, whose negative elasticities equalize at the
valid interior split $(\alpha_0^*, \alpha_1^*) = (7/60, 23/60)$, yet the product objective
$f_0(\alpha_0^*) f_1(\alpha_1^*)$ (and $\sum_k \ln f_k(\alpha_k^*)$) is strictly larger than at
the uniform split $(1/4, 1/4)$. -/
theorem theorem3_decreasing_convex_not_log_convex :
    ∃ (f : Fin 2 → ℝ → ℝ) (α_star α_unif : Fin 2 → ℝ),
      (∀ (k : Fin 2) (t : ℝ), t ∈ Set.Ioo 0 1 → 0 < f k t ∧ deriv (f k) t < 0) ∧
      (∀ k : Fin 2, ConvexOn ℝ (Set.Ioo 0 1) (f k)) ∧
      IsValidMiscoverageSplit α_star (1 / 2) ∧
      IsValidMiscoverageSplit α_unif (1 / 2) ∧
      negElasticity (f 0) (α_star 0) = negElasticity (f 1) (α_star 1) ∧
      (∏ k : Fin 2, f k (α_unif k)) < ∏ k : Fin 2, f k (α_star k) ∧
      (∑ k : Fin 2, Real.log (f k (α_unif k))) < ∑ k : Fin 2, Real.log (f k (α_star k)) := by
  let f : Fin 2 → ℝ → ℝ := fun k ↦ if k = 0 then linCurve0 else linCurve1
  let α_star : Fin 2 → ℝ := fun k ↦ if k = 0 then 7 / 60 else 23 / 60
  let α_unif : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hf0 : f 0 = linCurve0 := rfl
  have hf1 : f 1 = linCurve1 := rfl
  have hpos_deriv : ∀ (k : Fin 2) (t : ℝ), t ∈ Set.Ioo 0 1 → 0 < f k t ∧ deriv (f k) t < 0 := by
    intro k t ht
    rcases ht with ⟨ht0, ht1⟩
    fin_cases k
    · change 0 < f 0 t ∧ deriv (f 0) t < 0
      rw [hf0, (hasDerivAt_linCurve0 t).deriv]
      dsimp only [linCurve0]
      constructor <;> linarith
    · change 0 < f 1 t ∧ deriv (f 1) t < 0
      rw [hf1, (hasDerivAt_linCurve1 t).deriv]
      dsimp only [linCurve1]
      constructor <;> linarith
  have hconv : ∀ k : Fin 2, ConvexOn ℝ (Set.Ioo 0 1) (f k) := by
    intro k
    fin_cases k
    · change ConvexOn ℝ (Set.Ioo 0 1) (f 0)
      simpa [hf0] using convexOn_linCurve0
    · change ConvexOn ℝ (Set.Ioo 0 1) (f 1)
      simpa [hf1] using convexOn_linCurve1
  have hsplit_star : IsValidMiscoverageSplit α_star (1 / 2) := by
    rw [isValidMiscoverageSplit_iff]
    refine ⟨by norm_num, by norm_num, fun k ↦ ?_, ?_⟩
    · fin_cases k <;> norm_num [α_star]
    · rw [Fin.sum_univ_two]
      norm_num [α_star]
  have hsplit_unif : IsValidMiscoverageSplit α_unif (1 / 2) := by
    rw [isValidMiscoverageSplit_iff]
    refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num [α_unif], ?_⟩
    rw [Fin.sum_univ_two]
    norm_num [α_unif]
  have helast : negElasticity (f 0) (α_star 0) = negElasticity (f 1) (α_star 1) := by
    rw [negElasticity_def, negElasticity_def, hf0, hf1,
      (hasDerivAt_linCurve0 (α_star 0)).deriv, (hasDerivAt_linCurve1 (α_star 1)).deriv]
    dsimp only [linCurve0, linCurve1, α_star]
    norm_num
  have hprod_lt : (∏ k : Fin 2, f k (α_unif k)) < ∏ k : Fin 2, f k (α_star k) := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, hf0, hf1]
    dsimp only [linCurve0, linCurve1, α_unif, α_star]
    norm_num
  have hlog_lt : (∑ k : Fin 2, Real.log (f k (α_unif k))) <
      ∑ k : Fin 2, Real.log (f k (α_star k)) := by
    have hpos0_unif : 0 < f 0 (α_unif 0) := by
      rw [hf0]
      dsimp only [linCurve0, α_unif]
      norm_num
    have hpos1_unif : 0 < f 1 (α_unif 1) := by
      rw [hf1]
      dsimp only [linCurve1, α_unif]
      norm_num
    have hpos0_star : 0 < f 0 (α_star 0) := by
      rw [hf0]
      dsimp only [linCurve0, α_star]
      norm_num
    have hpos1_star : 0 < f 1 (α_star 1) := by
      rw [hf1]
      dsimp only [linCurve1, α_star]
      norm_num
    rw [Fin.prod_univ_two, Fin.prod_univ_two] at hprod_lt
    rw [Fin.sum_univ_two, Fin.sum_univ_two,
      ← Real.log_mul (ne_of_gt hpos0_unif) (ne_of_gt hpos1_unif),
      ← Real.log_mul (ne_of_gt hpos0_star) (ne_of_gt hpos1_star)]
    exact Real.log_lt_log (mul_pos hpos0_unif hpos1_unif) hprod_lt
  exact ⟨f, α_star, α_unif, hpos_deriv, hconv, hsplit_star, hsplit_unif, helast, hprod_lt, hlog_lt⟩

private noncomputable def invCurve (c t : ℝ) : ℝ := (t + c)⁻¹

private lemma hasDerivAt_invCurve {c t : ℝ} (ht : t + c ≠ 0) :
    HasDerivAt (invCurve c) (-(t + c) ^ (-2 : ℤ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + c) 1 t := by
    simpa using (hasDerivAt_id t).add_const c
  have h2 := h1.inv ht
  have heq : -1 / (t + c) ^ 2 = -(t + c) ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, neg_div, one_div]
  rw [heq] at h2
  exact h2

private lemma negElasticity_invCurve {c t : ℝ} (ht : 0 < t + c) :
    negElasticity (invCurve c) t = -(t + c)⁻¹ := by
  have hne : t + c ≠ 0 := ne_of_gt ht
  rw [negElasticity_def, (hasDerivAt_invCurve hne).deriv]
  dsimp only [invCurve]
  rw [zpow_neg, zpow_ofNat, sq, mul_inv, div_inv_eq_mul, neg_mul, mul_assoc,
    inv_mul_cancel₀ hne, mul_one]

/-- **Counterexample 1(b) to Theorem 3 (`arXiv:2502.05565`, `main.tex` line 564)**:
For the strictly positive, strictly decreasing, strictly convex, and strictly log-convex curves
$f_0(\alpha_0) = (\alpha_0 + 1/5)^{-1}$ and $f_1(\alpha_1) = (\alpha_1 + 1/2)^{-1}$ on $(0, 1)$
with $\alpha_{\mathrm{tot}} = 1/2$, scale $0$ has strictly larger magnitude of negative elasticity
$|\psi_0(\bar{\alpha})| > |\psi_1(\bar{\alpha})|$ (and steeper rate of decrease
$f_0'(\bar{\alpha}) < f_1'(\bar{\alpha}) < 0$) at every equal budget $\bar{\alpha} \in (0, 1)$, yet
the unique global minimizer $(\alpha_0^*, \alpha_1^*) = (2/5, 1/10)$ equalizing
$\psi_0(\alpha_0^*) = \psi_1(\alpha_1^*)$ assigns strictly larger miscoverage
$\alpha_0^* = 2/5 > 1/10 = \alpha_1^*$ to scale $0$. -/
theorem theorem3_logConvex_allocation_direction :
    ∃ (f : Fin 2 → ℝ → ℝ) (α_star : Fin 2 → ℝ),
      (∀ (k : Fin 2) (t : ℝ), t ∈ Set.Ioo 0 1 →
        0 < f k t ∧ deriv (f k) t < 0 ∧ DifferentiableAt ℝ (f k) t) ∧
      (∀ (t : ℝ), t ∈ Set.Ioo 0 1 →
        deriv (f 0) t < deriv (f 1) t ∧
        |negElasticity (f 1) t| < |negElasticity (f 0) t|) ∧
      IsValidMiscoverageSplit α_star (1 / 2) ∧
      negElasticity (f 0) (α_star 0) = negElasticity (f 1) (α_star 1) ∧
      α_star 1 < α_star 0 := by
  let f : Fin 2 → ℝ → ℝ := fun k ↦ if k = 0 then invCurve (1 / 5) else invCurve (1 / 2)
  let α_star : Fin 2 → ℝ := fun k ↦ if k = 0 then 2 / 5 else 1 / 10
  have hf0 : f 0 = invCurve (1 / 5) := rfl
  have hf1 : f 1 = invCurve (1 / 2) := rfl
  have hreg : ∀ (k : Fin 2) (t : ℝ), t ∈ Set.Ioo 0 1 →
      0 < f k t ∧ deriv (f k) t < 0 ∧ DifferentiableAt ℝ (f k) t := by
    intro k t ht
    rcases ht with ⟨ht0, _⟩
    fin_cases k
    · change 0 < f 0 t ∧ deriv (f 0) t < 0 ∧ DifferentiableAt ℝ (f 0) t
      have hc : 0 < t + 1 / 5 := by linarith
      have hd := hasDerivAt_invCurve (ne_of_gt hc)
      rw [hf0, hd.deriv]
      refine ⟨inv_pos.mpr hc, ?_, hd.differentiableAt⟩
      rw [zpow_neg, zpow_ofNat]
      exact neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos hc))
    · change 0 < f 1 t ∧ deriv (f 1) t < 0 ∧ DifferentiableAt ℝ (f 1) t
      have hc : 0 < t + 1 / 2 := by linarith
      have hd := hasDerivAt_invCurve (ne_of_gt hc)
      rw [hf1, hd.deriv]
      refine ⟨inv_pos.mpr hc, ?_, hd.differentiableAt⟩
      rw [zpow_neg, zpow_ofNat]
      exact neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_pos hc))
  have hcomp : ∀ (t : ℝ), t ∈ Set.Ioo 0 1 →
      deriv (f 0) t < deriv (f 1) t ∧
      |negElasticity (f 1) t| < |negElasticity (f 0) t| := by
    intro t ht
    rcases ht with ⟨ht0, _⟩
    have hc0 : 0 < t + 1 / 5 := by linarith
    have hc1 : 0 < t + 1 / 2 := by linarith
    rw [hf0, hf1, (hasDerivAt_invCurve (ne_of_gt hc0)).deriv,
      (hasDerivAt_invCurve (ne_of_gt hc1)).deriv,
      negElasticity_invCurve hc0, negElasticity_invCurve hc1]
    refine ⟨?_, ?_⟩
    · rw [zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat, neg_lt_neg_iff]
      exact inv_strictAnti₀ (sq_pos_of_pos hc0) (by nlinarith)
    · rw [abs_neg, abs_neg, abs_of_pos (inv_pos.mpr hc1), abs_of_pos (inv_pos.mpr hc0)]
      exact inv_strictAnti₀ hc0 (by linarith)
  have hsplit : IsValidMiscoverageSplit α_star (1 / 2) := by
    rw [isValidMiscoverageSplit_iff]
    refine ⟨by norm_num, by norm_num, fun k ↦ ?_, ?_⟩
    · fin_cases k <;> norm_num [α_star]
    · rw [Fin.sum_univ_two]
      norm_num [α_star]
  have helast : negElasticity (f 0) (α_star 0) = negElasticity (f 1) (α_star 1) := by
    rw [hf0, hf1, negElasticity_invCurve (by dsimp only [α_star]; norm_num),
      negElasticity_invCurve (by dsimp only [α_star]; norm_num)]
    dsimp only [α_star]
    norm_num
  have hgt : α_star 1 < α_star 0 := by
    dsimp only [α_star]
    norm_num
  exact ⟨f, α_star, hreg, hcomp, hsplit, helast, hgt⟩

end Theorem3Errata

section Theorem5Errata

private noncomputable def threeLabelPMF (y : Fin 3) : ℝ :=
  if y = 0 then 1 / 2 else 1 / 4

private noncomputable def threeLabelLaw : Measure (Unit × Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ((), (0 : Fin 3)) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac ((), (1 : Fin 3)) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac ((), (2 : Fin 3))

private lemma isProbabilityMeasure_threeLabelLaw : IsProbabilityMeasure threeLabelLaw where
  measure_univ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [threeLabelLaw]) (by simp)]
    simp only [threeLabelLaw, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, ENNReal.toReal_one]
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    simp
    norm_num

private lemma threeLabelLaw_real_pair :
    threeLabelLaw.real {((), (1 : Fin 3)), ((), (2 : Fin 3))} = 1 / 2 := by
  simp only [threeLabelLaw, measureReal_def, add_apply, smul_apply, Measure.dirac_apply,
    mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, true_and, Fin.reduceEq, or_self,
    indicator_of_notMem, not_false_eq_true, smul_eq_mul, mul_zero, zero_add,
    or_false, indicator_of_mem, false_or]
  rw [ENNReal.toReal_add (by simp) (by simp)]
  simp
  norm_num

private lemma asymptoticPValue_threeLabelLaw (y : Fin 3) :
    asymptoticPValue threeLabelLaw (fun _ y' ↦ -threeLabelPMF y') Prod.fst Prod.snd () y =
      if y = 0 then 1 else 1 / 2 := by
  have hprob : IsProbabilityMeasure threeLabelLaw := isProbabilityMeasure_threeLabelLaw
  rw [asymptoticPValue_neg_condProb threeLabelLaw
    (fun _ y' ↦ -threeLabelPMF y') (fun _ y' ↦ threeLabelPMF y') (fun _ _ ↦ rfl)]
  fin_cases y
  · have hset : {ω : Unit × Fin 3 | threeLabelPMF ω.2 ≤ threeLabelPMF 0} = Set.univ := by
      ext ⟨_, z⟩
      fin_cases z <;> simp [threeLabelPMF] <;> norm_num
    change threeLabelLaw.real {ω : Unit × Fin 3 | threeLabelPMF ω.2 ≤ threeLabelPMF 0} =
      if (0 : Fin 3) = 0 then 1 else 1 / 2
    rw [hset, probReal_univ]
    simp
  · have hset : {ω : Unit × Fin 3 | threeLabelPMF ω.2 ≤ threeLabelPMF 1} =
        {((), (1 : Fin 3)), ((), (2 : Fin 3))} := by
      ext ⟨u, z⟩
      cases u
      fin_cases z <;> simp [threeLabelPMF]; norm_num
    change threeLabelLaw.real {ω : Unit × Fin 3 | threeLabelPMF ω.2 ≤ threeLabelPMF 1} =
      if (1 : Fin 3) = 0 then 1 else 1 / 2
    rw [hset, threeLabelLaw_real_pair]
    simp
  · have hset : {ω : Unit × Fin 3 | threeLabelPMF ω.2 ≤ threeLabelPMF 2} =
        {((), (1 : Fin 3)), ((), (2 : Fin 3))} := by
      ext ⟨u, z⟩
      cases u
      fin_cases z <;> simp [threeLabelPMF]; norm_num
    change threeLabelLaw.real {ω : Unit × Fin 3 | threeLabelPMF ω.2 ≤ threeLabelPMF 2} =
      if (2 : Fin 3) = 0 then 1 else 1 / 2
    rw [hset, threeLabelLaw_real_pair]
    simp

/-- **Counterexample 2 to Theorem 5 (`arXiv:2502.05565`, `main.tex` lines 751–755, 868–874)**:
For $K = 2$ scales (`Fin 2`) with valid miscoverage split $\alpha_0 = \alpha_1 = 1/5$
($\alpha_{\mathrm{tot}} = 2/5$), a three-label space $\mathcal{Y} = \mathrm{Fin}\,3$ with
conditional probabilities $q(0) = 1/2$, $q(1) = 1/4$, $q(2) = 1/4$, and limit conformity score
$s(x, y) = -q(y)$:
- The minimal-cardinality oracle set $C^* = \{0, 1\} = \mathrm{oracleTopProbSet}\,q\,(1/4)$
  achieving conditional coverage $1 - \alpha_{\mathrm{tot}} = 3/5$ has cardinality `2` and
  conditional coverage `3 / 4`.
- The asymptotic multi-scale prediction set
  $C_\infty = \{y \in \mathrm{Fin}\,3 : p_\infty(y) > \max_k \alpha_k\} = \mathrm{Set.univ}$ has
  cardinality `3 > 2` and conditional coverage `1 > 3 / 4`. -/
theorem theorem5_asymptotic_set_strictly_larger_than_oracle :
    ∃ (μ : Measure (Unit × Fin 3)) (q : Fin 3 → ℝ) (α : Fin 2 → ℝ) (C_star : Set (Fin 3)),
      IsProbabilityMeasure μ ∧
      IsValidMiscoverageSplit α (2 / 5) ∧
      (∀ y : Fin 3, 0 ≤ q y) ∧
      (∑ y : Fin 3, q y) = 1 ∧
      1 - (2 / 5 : ℝ) ≤ ∑ y ∈ ({0, 1} : Finset (Fin 3)), q y ∧
      (∀ S : Finset (Fin 3), 1 - (2 / 5 : ℝ) ≤ ∑ y ∈ S, q y → C_star.ncard ≤ S.card) ∧
      asymptoticMultiScalePredSet
        (asymptoticPValue μ (fun _ y ↦ -q y) Prod.fst Prod.snd ()) α = Set.univ ∧
      C_star.ncard = 2 ∧
      (asymptoticMultiScalePredSet
        (asymptoticPValue μ (fun _ y ↦ -q y) Prod.fst Prod.snd ()) α).ncard = 3 ∧
      C_star.ncard < (asymptoticMultiScalePredSet
        (asymptoticPValue μ (fun _ y ↦ -q y) Prod.fst Prod.snd ()) α).ncard := by
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 5
  let C_star : Set (Fin 3) := {0, 1}
  have hsplit : IsValidMiscoverageSplit α (2 / 5) := by
    rw [isValidMiscoverageSplit_iff]
    refine ⟨by norm_num, by norm_num, fun _ ↦ by norm_num [α], ?_⟩
    rw [Fin.sum_univ_two]
    norm_num [α]
  have hnonneg : ∀ y : Fin 3, 0 ≤ threeLabelPMF y := by
    intro y
    fin_cases y <;> norm_num [threeLabelPMF]
  have hsum1 : (∑ y : Fin 3, threeLabelPMF y) = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [threeLabelPMF]
  have hcov_star : 1 - (2 / 5 : ℝ) ≤ ∑ y ∈ ({0, 1} : Finset (Fin 3)), threeLabelPMF y := by
    rw [Finset.sum_pair (by decide)]
    norm_num [threeLabelPMF]
  have hmin_star : ∀ S : Finset (Fin 3),
      1 - (2 / 5 : ℝ) ≤ ∑ y ∈ S, threeLabelPMF y → C_star.ncard ≤ S.card := by
    intro S hS
    have hcard_star : C_star.ncard = 2 := Set.ncard_pair (by decide)
    rw [hcard_star]
    by_contra hlt
    push Not at hlt
    have hle1 : S.card ≤ 1 := Nat.lt_succ_iff.mp hlt
    rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨y₀, hy₀⟩
    have hsum_le : ∑ y ∈ S, threeLabelPMF y ≤ threeLabelPMF y₀ := by
      calc
        ∑ y ∈ S, threeLabelPMF y ≤ ∑ y ∈ ({y₀} : Finset (Fin 3)), threeLabelPMF y :=
          Finset.sum_le_sum_of_subset_of_nonneg hy₀ fun y _ _ ↦ hnonneg y
        _ = threeLabelPMF y₀ := Finset.sum_singleton _ _
    have hy₀_le : threeLabelPMF y₀ ≤ 1 / 2 := by
      fin_cases y₀ <;> norm_num [threeLabelPMF]
    linarith
  have hC_inf : asymptoticMultiScalePredSet
      (asymptoticPValue threeLabelLaw (fun _ y ↦ -threeLabelPMF y) Prod.fst Prod.snd ()) α =
      Set.univ := by
    ext y
    simp only [mem_asymptoticMultiScalePredSet_iff, mem_asymptoticScalePredSet_iff,
      mem_univ, iff_true]
    intro k
    rw [asymptoticPValue_threeLabelLaw]
    fin_cases y <;> norm_num [α]
  have hcard_star : C_star.ncard = 2 := Set.ncard_pair (by decide)
  have hcard_inf : (asymptoticMultiScalePredSet
      (asymptoticPValue threeLabelLaw (fun _ y ↦ -threeLabelPMF y) Prod.fst Prod.snd ())
      α).ncard = 3 := by
    rw [hC_inf, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨threeLabelLaw, threeLabelPMF, α, C_star, isProbabilityMeasure_threeLabelLaw,
    hsplit, hnonneg, hsum1, hcov_star, hmin_star, hC_inf, hcard_star, hcard_inf, by omega⟩

end Theorem5Errata

end Papers.arxiv_2502_05565
