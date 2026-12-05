module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Aahmed, Partha Pratim Roy,
   "Bohr-Rogosinski Inequalities for bounded analytic functions", arXiv:2512.04768,
   https://arxiv.org/abs/2512.04768. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04768.Defs
public import Papers.arxiv_2512_04768.AreaBounds
public import Papers.arxiv_2512_04768.AlgebraicOptimaF
public import Papers.arxiv_2512_04768.AlgebraicOptimaHuang

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1.2 Area and Pseudo-Area Bohr Inequalities

This module formalizes the complex-analytic Section 1.2 area and pseudo-area Bohr inequalities on
`Complex.IsDiskSchur` under standard Lean axioms:

1. **Theorem F**: parts (i) and (ii) for $r \le 1/3$ with sharp weights
   `ismagilovLambdaOne` ($\approx 18.609549$) and `ismagilovLambdaTwo` ($\approx 16.461781$),
   exact equality on `Complex.diskMoebiusSub` at `ismagilovRootOne` and `ismagilovRootTwo`,
   sharpness of both weights, and an explicit refutation of the printed rounded weight `16.4618`
   in part (ii).
2. **Huang–Liu–Ponnusamy quadratic area inequalities** (Section 1.2 displays): both inequalities
   for $r \le 1/3$ and $r \le 1/(3 - \|f(0)\|)$ with sharp weights `huangLambdaOne` and
   `huangLambdaTwo`, equality at `huangRootOne` and `huangRootTwo`, sharpness, and errata witnesses
   showing strict inequality for `14.796883` and failure of `13.966088`.
3. **Theorem G**: parts (i) and (ii) for the pseudo-area ratio
   `pseudoAreaRatio f r` on $r \le 1/3$ and $r \le 1/2$, together with sharpness of the constants
   $16/9$ and $9/8$.

## Main declarations

- `Papers.arxiv_2512_04768.theoremF_one`,
  `Papers.arxiv_2512_04768.theoremF_one_eq_on_diskMoebiusSub`,
  `Papers.arxiv_2512_04768.theoremF_one_sharp_lambda`,
  `Papers.arxiv_2512_04768.theoremF_two`,
  `Papers.arxiv_2512_04768.theoremF_two_eq_on_diskMoebiusSub`,
  `Papers.arxiv_2512_04768.theoremF_two_sharp_lambda`,
  `Papers.arxiv_2512_04768.theoremF_two_printed_erratum`: Theorem F(i)–(ii), sharpness, and
  `16.4618` counterexample.
- `Papers.arxiv_2512_04768.refinedQuadTerm_mono`, `Papers.arxiv_2512_04768.huang_one`,
  `Papers.arxiv_2512_04768.huang_one_eq_on_diskMoebiusSub`,
  `Papers.arxiv_2512_04768.huang_one_sharp_lambda`,
  `Papers.arxiv_2512_04768.huang_one_printed_strict_of_norm_zero_lt_one`,
  `Papers.arxiv_2512_04768.huang_one_printed_not_eq_on_diskMoebiusSub`,
  `Papers.arxiv_2512_04768.huang_two`,
  `Papers.arxiv_2512_04768.huang_two_eq_on_diskMoebiusSub`,
  `Papers.arxiv_2512_04768.huang_two_sharp_lambda`,
  `Papers.arxiv_2512_04768.huang_two_printed_erratum`: Huang–Liu–Ponnusamy inequalities,
  sharpness, and printed-weight errata witnesses.
- `Papers.arxiv_2512_04768.theoremG_one`,
  `Papers.arxiv_2512_04768.theoremG_one_sharp_const`,
  `Papers.arxiv_2512_04768.theoremG_two`,
  `Papers.arxiv_2512_04768.theoremG_two_sharp_const`: Theorem G(i)–(ii) and sharpness of
  $16/9$ and $9/8$.

## Source correspondence

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`):

- Section 1.2: `theoremF_one`, `theoremF_one_eq_on_diskMoebiusSub`,
  `theoremF_one_sharp_lambda`, `theoremF_two`, `theoremF_two_eq_on_diskMoebiusSub`,
  `theoremF_two_sharp_lambda`, `theoremF_two_printed_erratum`.
- Section 1.2 (L394–400): `huang_one`, `huang_one_eq_on_diskMoebiusSub`,
  `huang_one_sharp_lambda`, `huang_one_printed_strict_of_norm_zero_lt_one`,
  `huang_one_printed_not_eq_on_diskMoebiusSub`, `huang_two`, `huang_two_eq_on_diskMoebiusSub`,
  `huang_two_sharp_lambda`, `huang_two_printed_erratum`.
- Section 1.2: `theoremG_one`, `theoremG_one_sharp_const`, `theoremG_two`,
  `theoremG_two_sharp_const`.

## Formalization Notes

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`):

1. In `\label{th-1.10}` part (ii), the printed rounded weight `16.4618` exceeds
   `ismagilovLambdaTwo` and violates the inequality at `ismagilovRootTwo`
   (`theoremF_two_printed_erratum`).
2. In the first Huang–Liu–Ponnusamy display (L394–396), the printed weight `14.796883` is strictly
   below `huangLambdaOne`, so the inequality holds strictly whenever `‖f 0‖ < 1` and equality is not
   attained on `Complex.diskMoebiusSub a` for `a ∈ [0, 1)`
   (`huang_one_printed_strict_of_norm_zero_lt_one`, `huang_one_printed_not_eq_on_diskMoebiusSub`).
3. In the second Huang–Liu–Ponnusamy display (L397–400), the printed weight `13.966088` exceeds
   `huangLambdaTwo` and violates the inequality at `huangRootTwo` (`huang_two_printed_erratum`).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_04768

/-! ### Shared Monotonicity, Tail, and Möbius Evaluation Helpers -/

private lemma inv_three_le_inv_sqrt_two : (1 / 3 : ℝ) ≤ 1 / Real.sqrt 2 :=
  one_div_le_one_div_of_le (Real.sqrt_pos.mpr two_pos)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

private lemma half_le_inv_sqrt_two : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 :=
  one_div_le_one_div_of_le (Real.sqrt_pos.mpr two_pos)
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

private lemma diskDirichletArea_div_pi_nonneg (f : ℂ → ℂ) (r : ℝ) :
    0 ≤ Complex.diskDirichletArea f r / Real.pi :=
  div_nonneg (Complex.diskDirichletArea_nonneg f r) Real.pi_pos.le

private lemma diskDirichletArea_div_pi_mono {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    Complex.diskDirichletArea f r₁ / Real.pi ≤ Complex.diskDirichletArea f r₂ / Real.pi :=
  div_le_div_of_nonneg_right (IsDiskSchur.diskDirichletArea_mono hf h12 hr₂) Real.pi_pos.le

private lemma bohrMajorantSum_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    Complex.bohrMajorantSum f r₁ ≤ Complex.bohrMajorantSum f r₂ := by
  rw [← bohrTail_zero_eq_bohrMajorantSum, ← bohrTail_zero_eq_bohrMajorantSum]
  exact bohrTail_mono hf 0 hr₁ h12 hr₂

private lemma normSqSubConst_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    normSqSubConst f r₁ ≤ normSqSubConst f r₂ := by
  have hs : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) := by
    intro r hr0 hr1
    have h0 : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)) := by
      simpa only [taylorCoeffAtZero_eq_taylorCoeffZero] using
        Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hf
          (by rw [abs_of_nonneg hr0]; exact hr1)
    exact (summable_nat_add_iff 1).mpr h0
  rw [normSqSubConst_def, normSqSubConst_def]
  exact (hs r₁ hr₁ (h12.trans_lt hr₂)).tsum_le_tsum
    (fun _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ h12 _) (sq_nonneg _))
    (hs r₂ (hr₁.trans h12) hr₂)

/-- Radial monotonicity of `refinedQuadTerm f r` for functions holomorphic on `Metric.ball 0 1`
and `0 ≤ r₁ ≤ r₂ < 1`. -/
theorem refinedQuadTerm_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    refinedQuadTerm f r₁ ≤ refinedQuadTerm f r₂ := by
  rw [refinedQuadTerm_def, refinedQuadTerm_def]
  have hns : normSqSubConst f r₁ ≤ normSqSubConst f r₂ := normSqSubConst_mono hf hr₁ h12 hr₂
  have hr₁_lt : r₁ < 1 := h12.trans_lt hr₂
  have hcoef : 1 / (1 + ‖f 0‖) + r₁ / (1 - r₁) ≤ 1 / (1 + ‖f 0‖) + r₂ / (1 - r₂) := by
    have hfrac : r₁ / (1 - r₁) ≤ r₂ / (1 - r₂) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hr₁_lt) (sub_pos.mpr hr₂)]; nlinarith
    linarith
  have hc0 : 0 ≤ 1 / (1 + ‖f 0‖) + r₁ / (1 - r₁) :=
    add_nonneg (by positivity) (div_nonneg hr₁ (sub_pos.mpr hr₁_lt).le)
  exact mul_le_mul hcoef hns (normSqSubConst_nonneg f r₁) (hc0.trans hcoef)

private lemma bohrTail_one_third_le_main {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    (ha : 1 / 3 ≤ ‖f 0‖) :
    bohrTail f 1 (1 / 3) ≤ (1 - ‖f 0‖ ^ 2) / (3 - ‖f 0‖) := by
  have h :=
    (IsDiskSchur.toBoundedByOne hf).tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
      (by norm_num) (by norm_num) ha
  rw [bohrTail_def]; simp only [taylorCoeffAtZero_eq_taylorCoeffZero] at h
  have h1a : ‖f 0‖ ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  exact h.trans_eq (by rw [div_eq_div_iff (by linarith) (by linarith)]; ring)

private lemma bohrTail_one_third_le_cs {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) :
    bohrTail f 1 (1 / 3) ≤ Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt 8 := by
  have h :=
    (IsDiskSchur.toBoundedByOne hf).tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt
      (r := 1 / 3) (by norm_num) (by norm_num)
  rw [bohrTail_def]; simp only [taylorCoeffAtZero_eq_taylorCoeffZero] at h
  have h8 : Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) = Real.sqrt 8 / 3 := by
    rw [show (1 : ℝ) - (1 / 3 : ℝ) ^ 2 = 8 / 9 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact h.trans_eq (by rw [h8, div_div_eq_mul_div]; ring)

private lemma bohrTail_half_le_main {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    (ha : 1 / 2 ≤ ‖f 0‖) :
    bohrTail f 1 (1 / 2) ≤ (1 - ‖f 0‖ ^ 2) / (2 - ‖f 0‖) := by
  have h :=
    (IsDiskSchur.toBoundedByOne hf).tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_of_le_norm_zero
      (by norm_num) (by norm_num) ha
  rw [bohrTail_def]; simp only [taylorCoeffAtZero_eq_taylorCoeffZero] at h
  have h1a : ‖f 0‖ ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  exact h.trans_eq (by rw [div_eq_div_iff (by linarith) (by linarith)]; ring)

private lemma bohrTail_half_le_cs {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) :
    bohrTail f 1 (1 / 2) ≤ Real.sqrt (1 - ‖f 0‖ ^ 2) / Real.sqrt 3 := by
  have h :=
    (IsDiskSchur.toBoundedByOne hf).tsum_norm_taylorCoeffAtZero_succ_mul_pow_le_sqrt
      (r := 1 / 2) (by norm_num) (by norm_num)
  rw [bohrTail_def]; simp only [taylorCoeffAtZero_eq_taylorCoeffZero] at h
  have h3 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact h.trans_eq (by rw [h3, div_div_eq_mul_div]; ring)

private lemma bohrTail_one_add_refinedQuadTerm_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    bohrTail f 1 r + refinedQuadTerm f r ≤ (1 - ‖f 0‖ ^ 2) * r / (1 - r) := by
  have h := hf.refined_bohr_tail_one_le ⟨hr₀, hr₁⟩
  rw [bohrTail_def, refinedQuadTerm_def, normSqSubConst_def]
  simpa only [Complex.taylorCoeffZero_zero] using h

private lemma areaBound_one_third {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 3 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 3 : ℝ) ^ 2) ^ 2 =
      9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
  rw [div_eq_div_iff (pow_ne_zero 2 (by linarith)) (pow_ne_zero 2 (by linarith))]; ring

private lemma area_one_third_terms_le {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r c lam : ℝ}
    (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hr : r ≤ 1 / 3) :
    c * (Complex.diskDirichletArea f r / Real.pi) +
        lam * (Complex.diskDirichletArea f r / Real.pi) ^ 2 ≤
      c * (9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2) +
        lam * (9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2) ^ 2 := by
  have hS : Complex.diskDirichletArea f r / Real.pi ≤
      9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 :=
    (diskDirichletArea_div_pi_mono hf hr (by norm_num)).trans
      ((IsDiskSchur.diskDirichletArea_div_pi_le hf (by norm_num) inv_three_le_inv_sqrt_two).trans_eq
        (areaBound_one_third ⟨norm_nonneg _, IsDiskSchur.norm_apply_zero_le_one hf⟩))
  have hS_sq : (Complex.diskDirichletArea f r / Real.pi) ^ 2 ≤
      (9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (diskDirichletArea_div_pi_nonneg f r) hS 2
  exact add_le_add (mul_le_mul_of_nonneg_left hS hc) (mul_le_mul_of_nonneg_left hS_sq hlam)

private lemma bohrTail_and_pseudoAreaRatio_zero_of_norm_zero_eq_one {f : ℂ → ℂ}
    (hf : Complex.IsDiskSchur f) (h0 : ‖f 0‖ = 1) {r : ℝ} (hr : r ≤ 1) :
    bohrTail f 1 r = 0 ∧ pseudoAreaRatio f r = 0 := by
  have htail0 : bohrTail f 1 r = 0 := by
    rw [bohrTail_def]
    have hz : (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) = fun _ ↦ 0 :=
      funext fun n ↦ by
        rw [IsDiskSchur.taylorCoeffZero_eq_zero_of_norm_zero_eq_one hf h0 (by omega),
          norm_zero, zero_mul]
    rw [hz, tsum_zero]
  have harea0 := IsDiskSchur.diskDirichletArea_eq_zero_of_norm_zero_eq_one hf h0 hr
  exact ⟨htail0, by rw [pseudoAreaRatio_def, harea0, zero_div]⟩

private lemma diskMoebiusSub_eval_one_third {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    Complex.IsDiskSchur (Complex.diskMoebiusSub a) ∧
      ‖Complex.diskMoebiusSub a 0‖ = a ∧
      Complex.bohrMajorantSum (Complex.diskMoebiusSub a) (1 / 3) = a + (1 - a ^ 2) / (3 - a) ∧
      bohrTail (Complex.diskMoebiusSub a) 1 (1 / 3) = (1 - a ^ 2) / (3 - a) ∧
      bohrTail (Complex.diskMoebiusSub a) 1 (1 / 3) +
        refinedQuadTerm (Complex.diskMoebiusSub a) (1 / 3) = (1 - a ^ 2) / 2 ∧
      Complex.diskDirichletArea (Complex.diskMoebiusSub a) (1 / 3) / Real.pi =
        9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 ∧
      pseudoAreaRatio (Complex.diskMoebiusSub a) (1 / 3) =
        9 * (1 - a ^ 2) ^ 2 / (8 * (9 - a ^ 4)) := by
  have hschur := Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩
  have hnorm0 : ‖Complex.diskMoebiusSub a 0‖ = a := by
    rw [Complex.diskMoebiusSub_zero, Complex.norm_real, Real.norm_of_nonneg ha.1]
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  have hr : (1 / 3 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h3a : 3 - a ≠ 0 := by linarith [ha.2]
  have h1a3 : 1 - a * (1 / 3 : ℝ) ≠ 0 := by linarith [ha.2]
  have ha4 : a ^ 4 < 1 := pow_lt_one₀ ha.1 ha.2 (by decide)
  have h9a4 : 9 - a ^ 4 ≠ 0 := by linarith
  have htail_eq : (1 - a ^ 2) * a ^ (1 - 1) * (1 / 3 : ℝ) ^ 1 / (1 - a * (1 / 3 : ℝ)) =
      (1 - a ^ 2) / (3 - a) := by
    simp only [Nat.sub_self, pow_zero, pow_one, mul_one]
    rw [div_eq_div_iff h1a3 h3a]; ring
  refine ⟨hschur, hnorm0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bohrMajorantSum_diskMoebiusSub ha hr,
      show (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - a * (1 / 3 : ℝ)) = (1 - a ^ 2) / (3 - a) by
        rw [div_eq_div_iff h1a3 h3a]; ring]
  · rw [bohrTail_diskMoebiusSub ha hr le_rfl, htail_eq]
  · rw [bohrTail_diskMoebiusSub ha hr le_rfl, htail_eq, refinedQuadTerm_diskMoebiusSub ha hr]
    have hden : (1 - (1 / 3 : ℝ)) * (1 - a * (1 / 3 : ℝ)) ≠ 0 :=
      mul_ne_zero (by norm_num) h1a3
    rw [div_add_div _ _ h3a hden, div_eq_div_iff (mul_ne_zero h3a hden) (by norm_num)]; ring
  · rw [diskDirichletArea_diskMoebiusSub_div_pi ha_abs (by norm_num) (by norm_num),
      areaBound_one_third ⟨ha.1, ha.2.le⟩]
  · rw [pseudoAreaRatio_diskMoebiusSub ha hr]
    have hden : (1 - (1 / 3 : ℝ) ^ 2) * (1 - (1 / 3 : ℝ) ^ 2 * a ^ 4) ≠ 0 :=
      mul_ne_zero (by norm_num) (by linarith)
    rw [div_eq_div_iff hden (mul_ne_zero (by norm_num) h9a4)]; ring

private lemma diskMoebiusSub_eval_neg_one_third {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    ‖Complex.diskMoebiusSub a (-(1 / 3 : ℂ))‖ ^ 2 = ((1 + 3 * a) / (3 + a)) ^ 2 := by
  have h13 : (-(1 / 3 : ℂ)) = (-((1 / 3 : ℝ) : ℂ)) := by push_cast; ring
  rw [h13, diskMoebiusSub_neg_ofReal, Complex.norm_real, Real.norm_of_nonneg (by
    have : 0 < 1 + a * (1 / 3 : ℝ) := by linarith [ha.1]
    exact div_nonneg (by linarith [ha.1]) this.le)]
  rw [show (a + 1 / 3) / (1 + a * (1 / 3)) = (1 + 3 * a) / (3 + a) by
    rw [div_eq_div_iff (by linarith [ha.1]) (by linarith [ha.1])]; ring]

/-! ### Theorem F Parts (i) and (ii) -/

/-- **Theorem F(i)** (`Ismagilov–Kayumov–Ponnusamy`): for `f ∈ IsDiskSchur` and `0 ≤ r ≤ 1/3`,
$B_0(f, r) + \frac{16}{9} \frac{S_r}{\pi} + \lambda_1 \left(\frac{S_r}{\pi}\right)^2 \le 1$. -/
theorem theoremF_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 3) :
    Complex.bohrMajorantSum f r +
      (16 / 9) * (Complex.diskDirichletArea f r / Real.pi) +
      ismagilovLambdaOne * (Complex.diskDirichletArea f r / Real.pi) ^ 2 ≤ 1 := by
  have hlam : 0 ≤ ismagilovLambdaOne := (lt_trans (by norm_num) ismagilovLambdaOne_bounds.1).le
  have harea := area_one_third_terms_le hf (by norm_num : (0 : ℝ) ≤ 16 / 9) hlam hr
  have hbm := (bohrMajorantSum_mono hf.differentiableOn hr₀ hr (by norm_num)).trans_eq
    (bohrMajorantSum_eq_norm_zero_add_bohrTail hf.differentiableOn
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1))
  have h16_eq : (16 / 9 : ℝ) * (9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2) =
      16 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 := by ring
  have ha₁ : ‖f 0‖ ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  rcases le_or_gt (1 / 3 : ℝ) ‖f 0‖ with ha_ge | ha_lt
  · have htail := bohrTail_one_third_le_main hf ha_ge
    exact (by rw [ismagilovOneMajorant_apply]; linarith :
      _ ≤ ismagilovOneMajorant ismagilovLambdaOne ‖f 0‖).trans
        (ismagilovOneMajorant_le_one ⟨ha_ge, ha₁⟩)
  · have htail := bohrTail_one_third_le_cs hf
    exact (by rw [ismagilovOneCSMajorant_apply]; linarith :
      _ ≤ ismagilovOneCSMajorant ismagilovLambdaOne ‖f 0‖).trans
        (ismagilovOneCSMajorant_le_one ⟨norm_nonneg _, ha_lt.le⟩)

private lemma theoremF_one_diskMoebiusSub_eq {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (lam : ℝ) :
    Complex.IsDiskSchur (Complex.diskMoebiusSub a) ∧
      Complex.bohrMajorantSum (Complex.diskMoebiusSub a) (1 / 3) +
        (16 / 9) *
          (Complex.diskDirichletArea (Complex.diskMoebiusSub a) (1 / 3) / Real.pi) +
        lam * (Complex.diskDirichletArea (Complex.diskMoebiusSub a) (1 / 3) / Real.pi) ^ 2 =
        ismagilovOneMajorant lam a := by
  obtain ⟨hschur, _, hbm, _, _, harea, _⟩ := diskMoebiusSub_eval_one_third ha
  refine ⟨hschur, ?_⟩
  rw [hbm, harea, show (16 / 9 : ℝ) * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) =
    16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 by ring, ← ismagilovOneMajorant_apply]

/-- Equality in Theorem F(i) at $r = 1/3$ for `Complex.diskMoebiusSub ismagilovRootOne`. -/
theorem theoremF_one_eq_on_diskMoebiusSub :
    Complex.IsDiskSchur (Complex.diskMoebiusSub ismagilovRootOne) ∧
      Complex.bohrMajorantSum (Complex.diskMoebiusSub ismagilovRootOne) (1 / 3) +
        (16 / 9) *
          (Complex.diskDirichletArea (Complex.diskMoebiusSub ismagilovRootOne) (1 / 3) /
            Real.pi) +
        ismagilovLambdaOne *
          (Complex.diskDirichletArea (Complex.diskMoebiusSub ismagilovRootOne) (1 / 3) /
            Real.pi) ^ 2 = 1 := by
  have hm := ismagilovRootOne_mem
  obtain ⟨hschur, heq⟩ := theoremF_one_diskMoebiusSub_eq ⟨hm.1.le, hm.2⟩ ismagilovLambdaOne
  exact ⟨hschur, heq.trans ismagilovOneMajorant_ismagilovRootOne_eq_one⟩

/-- Sharpness of `ismagilovLambdaOne` in Theorem F(i): no strictly larger constant holds on
`Complex.IsDiskSchur`. -/
theorem theoremF_one_sharp_lambda {lam : ℝ} (hlam : ismagilovLambdaOne < lam) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧
      1 < Complex.bohrMajorantSum f (1 / 3) +
        (16 / 9) * (Complex.diskDirichletArea f (1 / 3) / Real.pi) +
        lam * (Complex.diskDirichletArea f (1 / 3) / Real.pi) ^ 2 := by
  have hm := ismagilovRootOne_mem
  obtain ⟨hschur, heq⟩ := theoremF_one_diskMoebiusSub_eq ⟨hm.1.le, hm.2⟩ lam
  exact ⟨Complex.diskMoebiusSub ismagilovRootOne, hschur,
    heq ▸ ismagilovOneMajorant_sharp hlam⟩

/-- **Theorem F(ii)** (`Ismagilov–Kayumov–Ponnusamy`): for `f ∈ IsDiskSchur` and `‖z‖ ≤ r ≤ 1/3`,
$|f(z)|^2 + B_1(f, r) + \frac{16}{9}\frac{S_r}{\pi} + \lambda_2(\frac{S_r}{\pi})^2 \le 1$. -/
theorem theoremF_two {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r ≤ 1 / 3) :
    ‖f z‖ ^ 2 + bohrTail f 1 r +
      (16 / 9) * (Complex.diskDirichletArea f r / Real.pi) +
      ismagilovLambdaTwo * (Complex.diskDirichletArea f r / Real.pi) ^ 2 ≤ 1 := by
  have hr₀ : 0 ≤ r := (norm_nonneg z).trans hz
  have hr₁ : r < 1 := hr.trans_lt (by norm_num)
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hr₁)
  have hlam : 0 ≤ ismagilovLambdaTwo := (lt_trans (by norm_num) ismagilovLambdaTwo_bounds.1).le
  have hfz_sq : ‖f z‖ ^ 2 ≤ ((1 + 3 * ‖f 0‖) / (3 + ‖f 0‖)) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((hf.norm_le_add_div_one_add_mul hz_mem).trans ?_) 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha2 : 0 ≤ 1 - ‖f 0‖ ^ 2 := by
      nlinarith [IsDiskSchur.norm_apply_zero_le_one hf, norm_nonneg (f 0)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 3 * ‖z‖) ha2]
  have hbt := bohrTail_mono hf.differentiableOn 1 hr₀ hr (by norm_num)
  have harea := area_one_third_terms_le hf (by norm_num : (0 : ℝ) ≤ 16 / 9) hlam hr
  have h16_eq : (16 / 9 : ℝ) * (9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2) =
      16 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 := by ring
  have ha₁ : ‖f 0‖ ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  rcases le_or_gt (1 / 3 : ℝ) ‖f 0‖ with ha_ge | ha_lt
  · have htail := bohrTail_one_third_le_main hf ha_ge
    exact (by rw [ismagilovTwoMajorant_apply]; linarith :
      _ ≤ ismagilovTwoMajorant ismagilovLambdaTwo ‖f 0‖).trans
        (ismagilovTwoMajorant_le_one ⟨ha_ge, ha₁⟩)
  · have htail := bohrTail_one_third_le_cs hf
    exact (by rw [ismagilovTwoCSMajorant_apply]; linarith :
      _ ≤ ismagilovTwoCSMajorant ismagilovLambdaTwo ‖f 0‖).trans
        (ismagilovTwoCSMajorant_le_one ⟨norm_nonneg _, ha_lt.le⟩)

private lemma theoremF_two_diskMoebiusSub_eq {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (lam : ℝ) :
    let f := Complex.diskMoebiusSub a
    Complex.IsDiskSchur f ∧
      ‖-(1 / 3 : ℂ)‖ ≤ (1 / 3 : ℝ) ∧
      ‖f (-(1 / 3 : ℂ))‖ ^ 2 + bohrTail f 1 (1 / 3) +
        (16 / 9) * (Complex.diskDirichletArea f (1 / 3) / Real.pi) +
        lam * (Complex.diskDirichletArea f (1 / 3) / Real.pi) ^ 2 =
        ismagilovTwoMajorant lam a := by
  obtain ⟨hschur, _, _, htail, _, harea, _⟩ := diskMoebiusSub_eval_one_third ha
  refine ⟨hschur, by norm_num, ?_⟩
  rw [diskMoebiusSub_eval_neg_one_third ha, htail, harea,
    show (16 / 9 : ℝ) * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) =
      16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 by ring, ← ismagilovTwoMajorant_apply]

/-- Equality in Theorem F(ii) at $z = -1/3$, $r = 1/3$ for
`Complex.diskMoebiusSub ismagilovRootTwo`. -/
theorem theoremF_two_eq_on_diskMoebiusSub :
    let f := Complex.diskMoebiusSub ismagilovRootTwo
    Complex.IsDiskSchur f ∧
      ‖-(1 / 3 : ℂ)‖ ≤ (1 / 3 : ℝ) ∧
      ‖f (-(1 / 3 : ℂ))‖ ^ 2 + bohrTail f 1 (1 / 3) +
        (16 / 9) * (Complex.diskDirichletArea f (1 / 3) / Real.pi) +
        ismagilovLambdaTwo * (Complex.diskDirichletArea f (1 / 3) / Real.pi) ^ 2 = 1 := by
  have hm := ismagilovRootTwo_mem
  obtain ⟨hschur, hnorm, heq⟩ := theoremF_two_diskMoebiusSub_eq ⟨hm.1.le, hm.2⟩ ismagilovLambdaTwo
  exact ⟨hschur, hnorm, heq.trans ismagilovTwoMajorant_ismagilovRootTwo_eq_one⟩

/-- Sharpness of `ismagilovLambdaTwo` in Theorem F(ii): no strictly larger constant holds on
`Complex.IsDiskSchur`. -/
theorem theoremF_two_sharp_lambda {lam : ℝ} (hlam : ismagilovLambdaTwo < lam) :
    ∃ (f : ℂ → ℂ) (z : ℂ), Complex.IsDiskSchur f ∧ ‖z‖ ≤ (1 / 3 : ℝ) ∧
      1 < ‖f z‖ ^ 2 + bohrTail f 1 (1 / 3) +
        (16 / 9) * (Complex.diskDirichletArea f (1 / 3) / Real.pi) +
        lam * (Complex.diskDirichletArea f (1 / 3) / Real.pi) ^ 2 := by
  have hm := ismagilovRootTwo_mem
  obtain ⟨hschur, hnorm, heq⟩ := theoremF_two_diskMoebiusSub_eq ⟨hm.1.le, hm.2⟩ lam
  exact ⟨Complex.diskMoebiusSub ismagilovRootTwo, -(1 / 3 : ℂ), hschur, hnorm,
    heq ▸ ismagilovTwoMajorant_sharp hlam⟩

/-- Erratum witness for the printed rounded weight `16.4618` in Theorem F(ii): on
`Complex.diskMoebiusSub ismagilovRootTwo` at $z = -1/3$, $r = 1/3$, replacing `ismagilovLambdaTwo`
by `16.4618` yields a value strictly greater than `1`. -/
theorem theoremF_two_printed_erratum :
    let f := Complex.diskMoebiusSub ismagilovRootTwo
    Complex.IsDiskSchur f ∧
      ‖-(1 / 3 : ℂ)‖ ≤ (1 / 3 : ℝ) ∧
      1 < ‖f (-(1 / 3 : ℂ))‖ ^ 2 + bohrTail f 1 (1 / 3) +
        (16 / 9) * (Complex.diskDirichletArea f (1 / 3) / Real.pi) +
        (164618 / 10000 : ℝ) * (Complex.diskDirichletArea f (1 / 3) / Real.pi) ^ 2 := by
  have hm := ismagilovRootTwo_mem
  obtain ⟨hschur, hnorm, heq⟩ :=
    theoremF_two_diskMoebiusSub_eq ⟨hm.1.le, hm.2⟩ (164618 / 10000)
  exact ⟨hschur, hnorm, heq ▸ ismagilovTwoMajorant_rounded_gt_one⟩

/-! ### Huang–Liu–Ponnusamy Quadratic Area Inequalities -/

private lemma huang_one_le_majorant {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r lam : ℝ}
    (hlam : 0 ≤ lam) (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 3) :
    Complex.bohrMajorantSum f r + refinedQuadTerm f r +
      (8 / 9) * (Complex.diskDirichletArea f r / Real.pi) +
      lam * (Complex.diskDirichletArea f r / Real.pi) ^ 2 ≤
      huangOneMajorant lam ‖f 0‖ := by
  have hbm := bohrMajorantSum_mono hf.differentiableOn hr₀ hr (by norm_num)
  have hrq := refinedQuadTerm_mono hf.differentiableOn hr₀ hr (by norm_num)
  have hsplit := bohrMajorantSum_eq_norm_zero_add_bohrTail hf.differentiableOn
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have href := bohrTail_one_add_refinedQuadTerm_le hf (1 / 3) (by norm_num) (by norm_num)
  have hhalf : (1 - ‖f 0‖ ^ 2) * (1 / 3 : ℝ) / (1 - 1 / 3) = (1 - ‖f 0‖ ^ 2) / 2 := by ring
  have harea := area_one_third_terms_le hf (by norm_num : (0 : ℝ) ≤ 8 / 9) hlam hr
  have h8_eq : (8 / 9 : ℝ) * (9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2) =
      8 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 2) ^ 2 := by ring
  rw [huangOneMajorant_apply]; linarith

/-- **First Huang–Liu–Ponnusamy quadratic area inequality**: for `f ∈ IsDiskSchur` and
`0 ≤ r ≤ 1/3`, $B_0(f, r) + A(f_0, r) + \frac{8}{9} \frac{S_r}{\pi} + \lambda_1^H
\left(\frac{S_r}{\pi}\right)^2 \le 1$. -/
theorem huang_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 3) :
    Complex.bohrMajorantSum f r + refinedQuadTerm f r +
      (8 / 9) * (Complex.diskDirichletArea f r / Real.pi) +
      huangLambdaOne * (Complex.diskDirichletArea f r / Real.pi) ^ 2 ≤ 1 :=
  (huang_one_le_majorant hf (lt_trans (by norm_num) huangLambdaOne_bounds.1).le hr₀ hr).trans
    (huangOneMajorant_le_one ⟨norm_nonneg _, IsDiskSchur.norm_apply_zero_le_one hf⟩)

private lemma huang_one_diskMoebiusSub_eq {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (lam : ℝ) :
    let f := Complex.diskMoebiusSub a
    Complex.IsDiskSchur f ∧
      Complex.bohrMajorantSum f (1 / 3) + refinedQuadTerm f (1 / 3) +
        (8 / 9) * (Complex.diskDirichletArea f (1 / 3) / Real.pi) +
        lam * (Complex.diskDirichletArea f (1 / 3) / Real.pi) ^ 2 =
        huangOneMajorant lam a := by
  obtain ⟨hschur, hnorm0, _, _, href, harea, _⟩ := diskMoebiusSub_eval_one_third ha
  have hsplit := bohrMajorantSum_eq_norm_zero_add_bohrTail hschur.differentiableOn
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨hschur, ?_⟩
  rw [hsplit, hnorm0, harea, add_assoc a, href,
    show (8 / 9 : ℝ) * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) =
      8 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 by ring, ← huangOneMajorant_apply]

/-- Equality in the first Huang–Liu–Ponnusamy inequality at $r = 1/3$ for
`Complex.diskMoebiusSub huangRootOne`. -/
theorem huang_one_eq_on_diskMoebiusSub :
    let f := Complex.diskMoebiusSub huangRootOne
    Complex.IsDiskSchur f ∧
      Complex.bohrMajorantSum f (1 / 3) + refinedQuadTerm f (1 / 3) +
        (8 / 9) * (Complex.diskDirichletArea f (1 / 3) / Real.pi) +
        huangLambdaOne * (Complex.diskDirichletArea f (1 / 3) / Real.pi) ^ 2 = 1 := by
  have hm := huangRootOne_mem
  obtain ⟨hschur, heq⟩ := huang_one_diskMoebiusSub_eq ⟨hm.1.le, hm.2⟩ huangLambdaOne
  exact ⟨hschur, heq.trans huangOneMajorant_huangRootOne_eq_one⟩

/-- Sharpness of `huangLambdaOne` in the first Huang–Liu–Ponnusamy inequality: no strictly larger
constant holds on `Complex.IsDiskSchur`. -/
theorem huang_one_sharp_lambda {lam : ℝ} (hlam : huangLambdaOne < lam) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧
      1 < Complex.bohrMajorantSum f (1 / 3) + refinedQuadTerm f (1 / 3) +
        (8 / 9) * (Complex.diskDirichletArea f (1 / 3) / Real.pi) +
        lam * (Complex.diskDirichletArea f (1 / 3) / Real.pi) ^ 2 := by
  have hm := huangRootOne_mem
  obtain ⟨hschur, heq⟩ := huang_one_diskMoebiusSub_eq ⟨hm.1.le, hm.2⟩ lam
  exact ⟨Complex.diskMoebiusSub huangRootOne, hschur, heq ▸ huangOneMajorant_sharp hlam⟩

/-- Erratum strictness witness for the printed weight `14.796883` in the first
Huang–Liu–Ponnusamy inequality: whenever `‖f 0‖ < 1` and `0 ≤ r ≤ 1/3`, the inequality holds
strictly. -/
theorem huang_one_printed_strict_of_norm_zero_lt_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f)
    (h0 : ‖f 0‖ < 1) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 3) :
    Complex.bohrMajorantSum f r + refinedQuadTerm f r +
      (8 / 9) * (Complex.diskDirichletArea f r / Real.pi) +
      (14796883 / 1000000 : ℝ) * (Complex.diskDirichletArea f r / Real.pi) ^ 2 < 1 :=
  (huang_one_le_majorant hf (by norm_num) hr₀ hr).trans_lt
    (huangOneMajorant_printed_lt_one ⟨norm_nonneg _, h0⟩)

/-- Consequence of `huang_one_printed_strict_of_norm_zero_lt_one`: with the printed weight
`14.796883`, no function `Complex.diskMoebiusSub a` (`a ∈ [0, 1)`) attains equality at any
`r ∈ [0, 1/3]`. -/
theorem huang_one_printed_not_eq_on_diskMoebiusSub {a r : ℝ} (ha : a ∈ Set.Ico 0 1)
    (hr : r ∈ Set.Icc 0 (1 / 3)) :
    Complex.bohrMajorantSum (Complex.diskMoebiusSub a) r +
      refinedQuadTerm (Complex.diskMoebiusSub a) r +
      (8 / 9) * (Complex.diskDirichletArea (Complex.diskMoebiusSub a) r / Real.pi) +
      (14796883 / 1000000 : ℝ) *
        (Complex.diskDirichletArea (Complex.diskMoebiusSub a) r / Real.pi) ^ 2 ≠ 1 := by
  have hschur := Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩
  have h0 : ‖Complex.diskMoebiusSub a 0‖ < 1 := by
    rw [Complex.diskMoebiusSub_zero, Complex.norm_real, Real.norm_of_nonneg ha.1]; exact ha.2
  exact (huang_one_printed_strict_of_norm_zero_lt_one hschur h0 hr.1 hr.2).ne

private lemma huangTwo_radius_mem {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (0 : ℝ) ≤ 1 / (3 - a) ∧ 1 / (3 - a) ≤ 1 / 2 ∧
      1 / (3 - a) ≤ 1 / Real.sqrt 2 ∧ 1 / (3 - a) < 1 := by
  have hr0 : (0 : ℝ) ≤ 1 / (3 - a) := div_nonneg zero_le_one (by linarith [ha.2])
  have hr2 : 1 / (3 - a) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [ha.2])
  exact ⟨hr0, hr2, hr2.trans half_le_inv_sqrt_two, hr2.trans_lt (by norm_num)⟩

private lemma areaBound_huangTwo {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (1 / (3 - a)) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / (3 - a)) ^ 2) ^ 2 =
      (3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2 := by
  have h3a : 3 - a ≠ 0 := by linarith [ha.2]
  have h3a_gt : (3 - a) ^ 2 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  have h1 : 1 - a ^ 2 * (1 / (3 - a)) ^ 2 ≠ 0 := by
    have hsub : 0 < (3 - a) ^ 2 - a ^ 2 := by nlinarith [ha.1, ha.2]
    have hlt : a ^ 2 * (1 / (3 - a)) ^ 2 < 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos (by linarith [ha.2]) 2)]
      linarith
    linarith
  rw [div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h3a_gt)]
  field_simp [h3a]

/-- **Second Huang–Liu–Ponnusamy quadratic area inequality**: for `f ∈ IsDiskSchur` and
`0 ≤ r ≤ 1 / (3 - ‖f 0‖)`,
$|a_0|^2 + B_1(f, r) + A(f_0, r) + \frac{9}{8} \frac{S_r}{\pi} + \lambda_2^H
\left(\frac{S_r}{\pi}\right)^2 \le 1$. -/
theorem huang_two {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r ≤ 1 / (3 - ‖f 0‖)) :
    ‖f 0‖ ^ 2 + bohrTail f 1 r + refinedQuadTerm f r +
      (9 / 8) * (Complex.diskDirichletArea f r / Real.pi) +
      huangLambdaTwo * (Complex.diskDirichletArea f r / Real.pi) ^ 2 ≤ 1 := by
  let a : ℝ := ‖f 0‖
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, IsDiskSchur.norm_apply_zero_le_one hf⟩
  let R : ℝ := 1 / (3 - a)
  obtain ⟨hR0, _, hR_sqrt, hR1⟩ := huangTwo_radius_mem ha
  have hlam : 0 < huangLambdaTwo := lt_trans (by norm_num) huangLambdaTwo_bounds.1
  have hbt := bohrTail_mono hf.differentiableOn 1 hr₀ hr hR1
  have hrq := refinedQuadTerm_mono hf.differentiableOn hr₀ hr hR1
  have har := diskDirichletArea_div_pi_mono hf hr hR1
  have har_sq : (Complex.diskDirichletArea f r / Real.pi) ^ 2 ≤
      (Complex.diskDirichletArea f R / Real.pi) ^ 2 :=
    pow_le_pow_left₀ (diskDirichletArea_div_pi_nonneg f r) har 2
  have href : bohrTail f 1 R + refinedQuadTerm f R ≤ (1 - a ^ 2) * R / (1 - R) :=
    bohrTail_one_add_refinedQuadTerm_le hf R hR0 hR1
  have htail_eq : (1 - a ^ 2) * R / (1 - R) = (1 - a ^ 2) / (2 - a) := by
    rw [div_eq_div_iff (by linarith) (by linarith [ha.2])]
    dsimp only [R]; field_simp [show 3 - a ≠ 0 by linarith [ha.2]]; ring
  have hS : Complex.diskDirichletArea f R / Real.pi ≤
      (3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2 :=
    (IsDiskSchur.diskDirichletArea_div_pi_le hf hR0 hR_sqrt).trans_eq (areaBound_huangTwo ha)
  have hS_sq : (Complex.diskDirichletArea f R / Real.pi) ^ 2 ≤
      ((3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (diskDirichletArea_div_pi_nonneg f R) hS 2
  exact (by rw [huangTwoMajorant_apply]; nlinarith :
    _ ≤ huangTwoMajorant huangLambdaTwo a).trans (huangTwoMajorant_le_one ha)

private lemma huang_two_diskMoebiusSub_eq {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (lam : ℝ) :
    let f := Complex.diskMoebiusSub a
    let r := 1 / (3 - ‖f 0‖)
    Complex.IsDiskSchur f ∧
      0 ≤ r ∧ r ≤ 1 / (3 - ‖f 0‖) ∧
      ‖f 0‖ ^ 2 + bohrTail f 1 r + refinedQuadTerm f r +
        (9 / 8) * (Complex.diskDirichletArea f r / Real.pi) +
        lam * (Complex.diskDirichletArea f r / Real.pi) ^ 2 =
        huangTwoMajorant lam a := by
  have hschur := Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩
  have hnorm0 : ‖Complex.diskMoebiusSub a 0‖ = a := by
    rw [Complex.diskMoebiusSub_zero, Complex.norm_real, Real.norm_of_nonneg ha.1]
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  obtain ⟨hR0, _, _, hR1⟩ := huangTwo_radius_mem ⟨ha.1, ha.2.le⟩
  have hR : 1 / (3 - a) ∈ Set.Ico (0 : ℝ) 1 := ⟨hR0, hR1⟩
  have h1aR : 1 - a * (1 / (3 - a)) ≠ 0 := by nlinarith [ha.1, ha.2]
  have hden : (1 - 1 / (3 - a)) * (1 - a * (1 / (3 - a))) ≠ 0 := mul_ne_zero (by linarith) h1aR
  have href : bohrTail (Complex.diskMoebiusSub a) 1 (1 / (3 - a)) +
      refinedQuadTerm (Complex.diskMoebiusSub a) (1 / (3 - a)) = (1 - a ^ 2) / (2 - a) := by
    rw [bohrTail_diskMoebiusSub ha hR le_rfl, refinedQuadTerm_diskMoebiusSub ha hR]
    simp only [Nat.sub_self, pow_zero, pow_one, mul_one]
    rw [div_add_div _ _ h1aR hden, div_eq_div_iff (mul_ne_zero h1aR hden) (by linarith [ha.2])]
    field_simp [show 3 - a ≠ 0 by linarith [ha.2]]; ring
  have harea : Complex.diskDirichletArea (Complex.diskMoebiusSub a) (1 / (3 - a)) / Real.pi =
      (3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2 := by
    rw [diskDirichletArea_diskMoebiusSub_div_pi ha_abs hR0 hR1,
      areaBound_huangTwo ⟨ha.1, ha.2.le⟩]
  refine ⟨hschur, by rw [hnorm0]; exact hR0, le_rfl, ?_⟩
  rw [hnorm0, add_assoc (a ^ 2), href, harea, ← huangTwoMajorant_apply]

/-- Equality in the second Huang–Liu–Ponnusamy inequality at $r = 1 / (3 - a_2)$ for
`Complex.diskMoebiusSub huangRootTwo`. -/
theorem huang_two_eq_on_diskMoebiusSub :
    let f := Complex.diskMoebiusSub huangRootTwo
    let r := 1 / (3 - ‖f 0‖)
    Complex.IsDiskSchur f ∧
      0 ≤ r ∧ r ≤ 1 / (3 - ‖f 0‖) ∧
      ‖f 0‖ ^ 2 + bohrTail f 1 r + refinedQuadTerm f r +
        (9 / 8) * (Complex.diskDirichletArea f r / Real.pi) +
        huangLambdaTwo * (Complex.diskDirichletArea f r / Real.pi) ^ 2 = 1 := by
  have hm := huangRootTwo_mem
  obtain ⟨hschur, hr0, hrle, heq⟩ := huang_two_diskMoebiusSub_eq ⟨hm.1.le, hm.2⟩ huangLambdaTwo
  exact ⟨hschur, hr0, hrle, heq.trans huangTwoMajorant_huangRootTwo_eq_one⟩

/-- Sharpness of `huangLambdaTwo` in the second Huang–Liu–Ponnusamy inequality: no strictly larger
constant holds on `Complex.IsDiskSchur`. -/
theorem huang_two_sharp_lambda {lam : ℝ} (hlam : huangLambdaTwo < lam) :
    ∃ (f : ℂ → ℂ) (r : ℝ), Complex.IsDiskSchur f ∧ 0 ≤ r ∧ r ≤ 1 / (3 - ‖f 0‖) ∧
      1 < ‖f 0‖ ^ 2 + bohrTail f 1 r + refinedQuadTerm f r +
        (9 / 8) * (Complex.diskDirichletArea f r / Real.pi) +
        lam * (Complex.diskDirichletArea f r / Real.pi) ^ 2 := by
  have hm := huangRootTwo_mem
  obtain ⟨hschur, hr0, hrle, heq⟩ := huang_two_diskMoebiusSub_eq ⟨hm.1.le, hm.2⟩ lam
  exact ⟨Complex.diskMoebiusSub huangRootTwo,
    1 / (3 - ‖Complex.diskMoebiusSub huangRootTwo 0‖), hschur, hr0, hrle,
    heq ▸ huangTwoMajorant_sharp hlam⟩

/-- Erratum counterexample for the printed weight `13.966088` in the second Huang–Liu–Ponnusamy
inequality: on `Complex.diskMoebiusSub huangRootTwo` at $r = 1 / (3 - a_2)$, replacing
`huangLambdaTwo` by `13.966088` yields a value strictly greater than `1`. -/
theorem huang_two_printed_erratum :
    let f := Complex.diskMoebiusSub huangRootTwo
    let r := 1 / (3 - ‖f 0‖)
    Complex.IsDiskSchur f ∧
      0 ≤ r ∧ r ≤ 1 / (3 - ‖f 0‖) ∧
      1 < ‖f 0‖ ^ 2 + bohrTail f 1 r + refinedQuadTerm f r +
        (9 / 8) * (Complex.diskDirichletArea f r / Real.pi) +
        (13966088 / 1000000 : ℝ) * (Complex.diskDirichletArea f r / Real.pi) ^ 2 := by
  have hm := huangRootTwo_mem
  obtain ⟨hschur, hr0, hrle, heq⟩ :=
    huang_two_diskMoebiusSub_eq ⟨hm.1.le, hm.2⟩ (13966088 / 1000000)
  exact ⟨hschur, hr0, hrle, heq ▸ huangTwoMajorant_printed_gt_one⟩

/-! ### Theorem G Parts (i) and (ii) -/

/-- **Theorem G(i)** (`Ismagilov–Kayumov–Ponnusamy`): for `f ∈ IsDiskSchur` and `0 ≤ r ≤ 1/3`,
$B_0(f, r) + \frac{16}{9} \frac{S_r}{\pi - S_r} \le 1$. -/
theorem theoremG_one {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 3) :
    Complex.bohrMajorantSum f r + (16 / 9) * pseudoAreaRatio f r ≤ 1 := by
  have hlt_pi := IsDiskSchur.diskDirichletArea_lt_pi hf (by norm_num) inv_three_le_inv_sqrt_two
  have hbm := bohrMajorantSum_mono hf.differentiableOn hr₀ hr (by norm_num)
  have hpr := IsDiskSchur.pseudoAreaRatio_mono_of_lt_pi hf hr (by norm_num) hlt_pi
  have hsplit := bohrMajorantSum_eq_norm_zero_add_bohrTail hf.differentiableOn
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have ha₁ : ‖f 0‖ ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  rcases eq_or_lt_of_le ha₁ with ha_eq | ha_lt
  · obtain ⟨htail0, hpr0⟩ :=
      bohrTail_and_pseudoAreaRatio_zero_of_norm_zero_eq_one hf ha_eq (r := 1 / 3) (by norm_num)
    linarith
  · have ha4 : ‖f 0‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg _) ha_lt (by decide)
    have h9a4 : 9 - ‖f 0‖ ^ 4 ≠ 0 := by linarith
    have hp_le : pseudoAreaRatio f (1 / 3) ≤
        9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (8 * (9 - ‖f 0‖ ^ 4)) := by
      have hp := IsDiskSchur.pseudoAreaRatio_le hf (by norm_num) inv_three_le_inv_sqrt_two
      have hden : (1 - (1 / 3 : ℝ) ^ 2) * (1 - (1 / 3 : ℝ) ^ 2 * ‖f 0‖ ^ 4) ≠ 0 :=
        mul_ne_zero (by norm_num) (by linarith)
      exact hp.trans_eq (by rw [div_eq_div_iff hden (mul_ne_zero (by norm_num) h9a4)]; ring)
    have h16_eq : (16 / 9 : ℝ) * (9 * (1 - ‖f 0‖ ^ 2) ^ 2 / (8 * (9 - ‖f 0‖ ^ 4))) =
        2 * (1 - ‖f 0‖ ^ 2) ^ 2 / (9 - ‖f 0‖ ^ 4) := by
      rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (by norm_num) h9a4) h9a4]; ring
    have h16_le := (mul_le_mul_of_nonneg_left hp_le (by norm_num : (0 : ℝ) ≤ 16 / 9)).trans_eq
      h16_eq
    rcases le_or_gt (1 / 3 : ℝ) ‖f 0‖ with ha_ge | ha_lt'
    · have htail := bohrTail_one_third_le_main hf ha_ge
      linarith [thmG_one_main_le_one ⟨ha_ge, ha_lt⟩]
    · have href := bohrTail_one_add_refinedQuadTerm_le hf (1 / 3) (by norm_num) (by norm_num)
      have hq_nn := refinedQuadTerm_nonneg f (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
      have hhalf : (1 - ‖f 0‖ ^ 2) * (1 / 3 : ℝ) / (1 - 1 / 3) = (1 - ‖f 0‖ ^ 2) / 2 := by ring
      linarith [thmG_one_cs_le_one ⟨norm_nonneg _, ha_lt'.le⟩]

/-- Sharpness of `16/9` in Theorem G(i): for any `16/9 < lam`, some `f ∈ IsDiskSchur` violates
the bound at `r = 1/3`. -/
theorem theoremG_one_sharp_const {lam : ℝ} (hlam : 16 / 9 < lam) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧
      1 < Complex.bohrMajorantSum f (1 / 3) + lam * pseudoAreaRatio f (1 / 3) := by
  obtain ⟨a, ha, hgt⟩ := thmG_one_sharp hlam
  obtain ⟨hschur, _, hbm, _, _, _, hpr⟩ :=
    diskMoebiusSub_eval_one_third ⟨by linarith [ha.1], ha.2⟩
  refine ⟨Complex.diskMoebiusSub a, hschur, ?_⟩
  rw [hbm, hpr]; exact hgt

/-- **Theorem G(ii)** (`Ismagilov–Kayumov–Ponnusamy`): for `f ∈ IsDiskSchur` and `0 ≤ r ≤ 1/2`,
$|a_0|^2 + B_1(f, r) + \frac{9}{8} \frac{S_r}{\pi - S_r} \le 1$. -/
theorem theoremG_two {f : ℂ → ℂ} (hf : Complex.IsDiskSchur f) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ‖f 0‖ ^ 2 + bohrTail f 1 r + (9 / 8) * pseudoAreaRatio f r ≤ 1 := by
  have hlt_pi := IsDiskSchur.diskDirichletArea_lt_pi hf (by norm_num) half_le_inv_sqrt_two
  have hbt := bohrTail_mono hf.differentiableOn 1 hr₀ hr (by norm_num)
  have hpr := IsDiskSchur.pseudoAreaRatio_mono_of_lt_pi hf hr (by norm_num) hlt_pi
  have ha₁ : ‖f 0‖ ≤ 1 := IsDiskSchur.norm_apply_zero_le_one hf
  rcases eq_or_lt_of_le ha₁ with ha_eq | ha_lt
  · obtain ⟨htail0, hpr0⟩ :=
      bohrTail_and_pseudoAreaRatio_zero_of_norm_zero_eq_one hf ha_eq (r := 1 / 2) (by norm_num)
    have ha_sq : ‖f 0‖ ^ 2 = 1 := by simp [ha_eq]
    linarith
  · have ha4 : ‖f 0‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg _) ha_lt (by decide)
    have h4a4 : 4 - ‖f 0‖ ^ 4 ≠ 0 := by linarith
    have hp_le : pseudoAreaRatio f (1 / 2) ≤
        4 * (1 - ‖f 0‖ ^ 2) ^ 2 / (3 * (4 - ‖f 0‖ ^ 4)) := by
      have hp := IsDiskSchur.pseudoAreaRatio_le hf (by norm_num) half_le_inv_sqrt_two
      have hden : (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2 * ‖f 0‖ ^ 4) ≠ 0 :=
        mul_ne_zero (by norm_num) (by linarith)
      exact hp.trans_eq (by rw [div_eq_div_iff hden (mul_ne_zero (by norm_num) h4a4)]; ring)
    have h98_eq : (9 / 8 : ℝ) * (4 * (1 - ‖f 0‖ ^ 2) ^ 2 / (3 * (4 - ‖f 0‖ ^ 4))) =
        3 * (1 - ‖f 0‖ ^ 2) ^ 2 / (2 * (4 - ‖f 0‖ ^ 4)) := by
      rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (by norm_num) h4a4)
        (mul_ne_zero (by norm_num) h4a4)]; ring
    have h98_le := (mul_le_mul_of_nonneg_left hp_le (by norm_num : (0 : ℝ) ≤ 9 / 8)).trans_eq
      h98_eq
    rcases le_or_gt (1 / 2 : ℝ) ‖f 0‖ with ha_ge | ha_lt'
    · have htail := bohrTail_half_le_main hf ha_ge
      linarith [thmG_two_main_le_one ⟨ha_ge, ha_lt⟩]
    · have htail := bohrTail_half_le_cs hf
      linarith [thmG_two_cs_le_one ⟨norm_nonneg _, ha_lt'.le⟩]

/-- Sharpness of `9/8` in Theorem G(ii): for any `9/8 < lam`, some `f ∈ IsDiskSchur` violates
the bound at `r = 1/2`. -/
theorem theoremG_two_sharp_const {lam : ℝ} (hlam : 9 / 8 < lam) :
    ∃ f : ℂ → ℂ, Complex.IsDiskSchur f ∧
      1 < ‖f 0‖ ^ 2 + bohrTail f 1 (1 / 2) + lam * pseudoAreaRatio f (1 / 2) := by
  obtain ⟨a, ha, hgt⟩ := thmG_two_sharp hlam
  have ha_co : a ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
  have hschur := Complex.isDiskSchur_diskMoebiusSub ⟨by linarith [ha.1], ha.2.le⟩
  have hr : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnorm0 : ‖Complex.diskMoebiusSub a 0‖ = a := by
    rw [Complex.diskMoebiusSub_zero, Complex.norm_real, Real.norm_of_nonneg ha_co.1]
  have htail : bohrTail (Complex.diskMoebiusSub a) 1 (1 / 2) = (1 - a ^ 2) / (2 - a) := by
    rw [bohrTail_diskMoebiusSub ha_co hr le_rfl]
    simp only [Nat.sub_self, pow_zero, pow_one, mul_one]
    rw [div_eq_div_iff (by linarith [ha.2]) (by linarith [ha.2])]; ring
  have ha4 : a ^ 4 < 1 := pow_lt_one₀ ha_co.1 ha.2 (by decide)
  have h4a4 : 4 - a ^ 4 ≠ 0 := by linarith
  have hpr : pseudoAreaRatio (Complex.diskMoebiusSub a) (1 / 2) =
      4 * (1 - a ^ 2) ^ 2 / (3 * (4 - a ^ 4)) := by
    rw [pseudoAreaRatio_diskMoebiusSub ha_co hr]
    have hden : (1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 2 * a ^ 4) ≠ 0 :=
      mul_ne_zero (by norm_num) (by linarith)
    rw [div_eq_div_iff hden (mul_ne_zero (by norm_num) h4a4)]; ring
  refine ⟨Complex.diskMoebiusSub a, hschur, ?_⟩
  rw [hnorm0, htail, hpr]; exact hgt

end Papers.arxiv_2512_04768
