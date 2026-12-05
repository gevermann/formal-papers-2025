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

public import Papers.arxiv_2512_04768.AlgebraicOptimaBase

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Algebraic Optima for Theorem G and Huang–Liu–Ponnusamy Quadratic Area Bounds

This module formalizes the real-variable algebraic majorants, Cauchy–Schwarz bounds, polynomial
root existence and uniqueness theorems, rational brackets, quotient-extrema proofs, sharpness
witnesses, and numerical errata checks for Theorem G(i)–(ii) and the two Huang–Liu–Ponnusamy
quadratic area inequalities cited in the paper, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_04768.thmG_one_main_le_one`,
  `Papers.arxiv_2512_04768.thmG_one_cs_le_one`,
  `Papers.arxiv_2512_04768.thmG_one_sharp`,
  `Papers.arxiv_2512_04768.thmG_two_main_le_one`,
  `Papers.arxiv_2512_04768.thmG_two_cs_le_one`,
  `Papers.arxiv_2512_04768.thmG_two_sharp`: Theorem G(i)–(ii) algebraic majorant bounds and
  sharpness limits ($16 / 9$ at $r = 1 / 3$, $9 / 8$ at $r = 1 / 2$).
- `Papers.arxiv_2512_04768.huangPolyOne`,
  `Papers.arxiv_2512_04768.existsUnique_root_huangPolyOne_Ioo`,
  `Papers.arxiv_2512_04768.huangRootOne`,
  `Papers.arxiv_2512_04768.huangLambdaOne`,
  `Papers.arxiv_2512_04768.huangOneMajorant`,
  `Papers.arxiv_2512_04768.huangOneMajorant_le_one`,
  `Papers.arxiv_2512_04768.huangOneMajorant_sharp`,
  `Papers.arxiv_2512_04768.huangOneMajorant_printed_lt_one`: first Huang–Liu–Ponnusamy
  quadratic area optimum ($a_1 \approx 0.587459$, $\lambda_1^H \approx 14.796997$).
- `Papers.arxiv_2512_04768.huangPolyTwo`,
  `Papers.arxiv_2512_04768.existsUnique_root_huangPolyTwo_Ioo`,
  `Papers.arxiv_2512_04768.huangRootTwo`,
  `Papers.arxiv_2512_04768.huangLambdaTwo`,
  `Papers.arxiv_2512_04768.huangTwoMajorant`,
  `Papers.arxiv_2512_04768.huangTwoMajorant_le_one`,
  `Papers.arxiv_2512_04768.huangTwoMajorant_sharp`,
  `Papers.arxiv_2512_04768.huangTwoMajorant_printed_gt_one`: second Huang–Liu–Ponnusamy
  quadratic area optimum ($a_2 \approx 0.638302$, $\lambda_2^H \approx 13.966087$).

## Source correspondence

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`):

- Section 1.2 (Huang–Liu–Ponnusamy displays): `huangPolyOne`, `huangRootOne`, `huangLambdaOne`,
  `huangOneMajorant`, `huangOneMajorant_le_one`, `huangOneMajorant_huangRootOne_eq_one`,
  `huangOneMajorant_sharp`, `huangOneMajorant_printed_lt_one`, and `huangPolyTwo`, `huangRootTwo`,
  `huangLambdaTwo`, `huangTwoMajorant`, `huangTwoMajorant_le_one`,
  `huangTwoMajorant_huangRootTwo_eq_one`, `huangTwoMajorant_sharp`,
  `huangTwoMajorant_printed_gt_one`.
- Section 1.2 (`\label{th-1.18}`, Theorem G(i)–(ii)): `thmG_one_main_le_one`,
  `thmG_one_cs_le_one`, `thmG_one_sharp`, `thmG_two_main_le_one`, `thmG_two_cs_le_one`,
  `thmG_two_sharp`.

## Formalization Notes

In Section 1.2 of `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`), the two quoted
Huang–Liu–Ponnusamy quadratic area weights have minor decimal discrepancies relative to the
exact extremal values along $f_a(z) = (a - z) / (1 - a z)$:

1. In the first display ($r \le 1 / 3$), the printed weight $\lambda = 14.796883\ldots$ lies
   strictly below the exact critical weight $\lambda_1^H \in (14.796996, 14.796997)$, so the
   inequality holds strictly on $[0, 1)$ (`huangOneMajorant_printed_lt_one`) and does not attain
   equality at `huangRootOne`.
2. In the second display ($r \le 1 / (3 - |a_0|)$), the printed weight $\lambda = 13.966088\ldots$
   lies strictly above the exact critical weight $\lambda_2^H \in (13.966086, 13.966087)$, pushing
   the majorant strictly above $1$ at `huangRootTwo` (`huangTwoMajorant_printed_gt_one`).
-/

public section

open Set

namespace Papers.arxiv_2512_04768

/-! ### Theorem G Parts (i) and (ii) -/

/-- Theorem G(i) main branch ($a \in [1/3, 1)$, $r = 1/3$). -/
theorem thmG_one_main_le_one {a : ℝ} (ha : a ∈ Ico (1 / 3) 1) :
    a + (1 - a ^ 2) / (3 - a) + 2 * (1 - a ^ 2) ^ 2 / (9 - a ^ 4) ≤ 1 := by
  have h3a : 0 < 3 - a := by linarith [ha.2]
  have ha4 : a ^ 4 ≤ 1 := pow_le_one₀ (by linarith [ha.1]) (by linarith [ha.2])
  have h9a : 0 < 9 - a ^ 4 := by linarith
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have hid : (1 - (a + (1 - a ^ 2) / (3 - a) + 2 * (1 - a ^ 2) ^ 2 / (9 - a ^ 4))) *
      ((3 - a) * (9 - a ^ 4)) = 2 * (1 - a) ^ 3 * (a ^ 3 + a + 6) := by
    field_simp [h3a.ne', h9a.ne']; ring
  have hrhs : 0 ≤ 2 * (1 - a) ^ 3 * (a ^ 3 + a + 6) := by
    have : 0 ≤ a := by linarith [ha.1]
    positivity
  nlinarith [mul_pos h3a h9a]

/-- Theorem G(i) Wiener branch ($a \in [0, 1/3]$, $r = 1/3$). -/
theorem thmG_one_cs_le_one {a : ℝ} (ha : a ∈ Icc 0 (1 / 3)) :
    a + (1 - a ^ 2) / 2 + 2 * (1 - a ^ 2) ^ 2 / (9 - a ^ 4) ≤ 1 := by
  have ha2 : a ^ 2 ≤ 1 / 9 := by nlinarith [ha.1, ha.2]
  have ha4 : a ^ 4 ≤ 1 / 81 := by nlinarith [ha2, sq_nonneg a]
  have h9a : 0 < 9 - a ^ 4 := by linarith
  have hid : (1 - (a + (1 - a ^ 2) / 2 + 2 * (1 - a ^ 2) ^ 2 / (9 - a ^ 4))) *
      (2 * (9 - a ^ 4)) = (1 - a) ^ 2 * (5 - 8 * a - 4 * a ^ 2 - a ^ 4) := by
    field_simp [h9a.ne']; ring
  have hfac : 0 ≤ 5 - 8 * a - 4 * a ^ 2 - a ^ 4 := by linarith [ha.2, ha2, ha4]
  nlinarith [mul_nonneg (sq_nonneg (1 - a)) hfac]

/-- Sharpness of $16/9$ in Theorem G(i): for $16/9 < \lambda$, the pseudo-area majorant at
$r = 1/3$ exceeds $1$ for $a \in (1/3, 1)$ sufficiently close to $1$. -/
theorem thmG_one_sharp {lam : ℝ} (hlam : 16 / 9 < lam) :
    ∃ a ∈ Ioo (1 / 3) 1,
      1 < a + (1 - a ^ 2) / (3 - a) + lam * (9 * (1 - a ^ 2) ^ 2 / (8 * (9 - a ^ 4))) := by
  let g : ℝ → ℝ := fun a ↦ lam * (9 * (1 + a) ^ 2 / (8 * (9 - a ^ 4))) - 2 / (3 - a)
  have hcont : ContinuousAt g 1 := by dsimp only [g]; fun_prop (disch := norm_num)
  have hg1 : 0 < g 1 := by dsimp only [g]; norm_num; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (g 1) hg1
  let a : ℝ := max (1 / 2) (1 - δ / 2)
  have ha_mem : a ∈ Ioo (1 / 3) 1 := ⟨lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (by linarith)⟩
  have hga : 0 < g a := by
    have hdist : dist a 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_mem.2)]
      have : 1 - δ / 2 ≤ a := le_max_right _ _; linarith
    have := hδ hdist; rw [Real.dist_eq] at this; linarith [abs_lt.mp this]
  have h3a : 3 - a ≠ 0 := by linarith [ha_mem.2]
  have ha4 : a ^ 4 ≤ 1 := pow_le_one₀ (by linarith [ha_mem.1]) (by linarith [ha_mem.2])
  have h9a : 9 - a ^ 4 ≠ 0 := by linarith
  have hid : a + (1 - a ^ 2) / (3 - a) + lam * (9 * (1 - a ^ 2) ^ 2 / (8 * (9 - a ^ 4))) - 1 =
      (1 - a) ^ 2 * g a := by dsimp only [g]; field_simp [h3a, h9a]; ring
  exact ⟨a, ha_mem, by linarith [mul_pos (sq_pos_of_pos (sub_pos.mpr ha_mem.2)) hga]⟩

/-- Theorem G(ii) main branch ($a \in [1/2, 1)$, $r = 1/2$). -/
theorem thmG_two_main_le_one {a : ℝ} (ha : a ∈ Ico (1 / 2) 1) :
    a ^ 2 + (1 - a ^ 2) / (2 - a) + 3 * (1 - a ^ 2) ^ 2 / (2 * (4 - a ^ 4)) ≤ 1 := by
  have h2a : 0 < 2 - a := by linarith [ha.2]
  have ha4 : a ^ 4 ≤ 1 := pow_le_one₀ (by linarith [ha.1]) (by linarith [ha.2])
  have h4a : 0 < 4 - a ^ 4 := by linarith
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have hid : (1 - (a ^ 2 + (1 - a ^ 2) / (2 - a) + 3 * (1 - a ^ 2) ^ 2 / (2 * (4 - a ^ 4)))) *
      (2 * (2 - a) * (4 - a ^ 4)) =
      (1 - a) ^ 3 * (1 + a) * (2 * a ^ 3 + 2 * a ^ 2 - a + 2) := by
    field_simp [h2a.ne', h4a.ne']; ring
  have hfac : 0 ≤ 2 * a ^ 3 + 2 * a ^ 2 - a + 2 := by
    have : 0 ≤ a := by linarith [ha.1]
    nlinarith [sq_nonneg (a - 1 / 4)]
  have hrhs : 0 ≤ (1 - a) ^ 3 * (1 + a) * (2 * a ^ 3 + 2 * a ^ 2 - a + 2) := by
    have : 0 ≤ 1 + a := by linarith [ha.1]
    positivity
  nlinarith [mul_pos h2a h4a]

/-- Theorem G(ii) Cauchy–Schwarz branch ($a \in [0, 1/2]$, $r = 1/2$). -/
theorem thmG_two_cs_le_one {a : ℝ} (ha : a ∈ Icc 0 (1 / 2)) :
    a ^ 2 + Real.sqrt (1 - a ^ 2) / Real.sqrt 3 +
      3 * (1 - a ^ 2) ^ 2 / (2 * (4 - a ^ 4)) ≤ 1 := by
  have hsqrt : Real.sqrt (1 - a ^ 2) / Real.sqrt 3 ≤ (97 / 168 : ℝ) * (1 - a ^ 2 / 2) := by
    rw [div_eq_mul_one_div, mul_comm (97 / 168 : ℝ)]
    exact mul_le_mul (sqrt_one_sub_sq_le ha.1 (ha.2.trans (by norm_num))) inv_sqrt_three_le
      (by positivity) (by nlinarith [ha.1, ha.2])
  have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith [ha.1, ha.2]
  have ha4 : a ^ 4 ≤ 1 / 16 := by nlinarith [ha2, sq_nonneg a]
  have h4a : 0 < 4 - a ^ 4 := by linarith
  have hid : (1 - (a ^ 2 + (97 / 168 : ℝ) * (1 - a ^ 2 / 2) +
      3 * (1 - a ^ 2) ^ 2 / (2 * (4 - a ^ 4)))) * (336 * (4 - a ^ 4)) =
      64 + 52 * a ^ 2 - 646 * a ^ 4 + 239 * a ^ 6 := by
    field_simp [h4a.ne']; ring
  have hrhs : 0 ≤ 64 + 52 * a ^ 2 - 646 * a ^ 4 + 239 * a ^ 6 := by
    linarith [ha4, sq_nonneg a, sq_nonneg (a ^ 3)]
  nlinarith

/-- Sharpness of $9/8$ in Theorem G(ii): for $9/8 < \lambda$, the pseudo-area majorant at
$r = 1/2$ exceeds $1$ for $a \in (1/2, 1)$ sufficiently close to $1$. -/
theorem thmG_two_sharp {lam : ℝ} (hlam : 9 / 8 < lam) :
    ∃ a ∈ Ioo (1 / 2) 1,
      1 < a ^ 2 + (1 - a ^ 2) / (2 - a) + lam * (4 * (1 - a ^ 2) ^ 2 / (3 * (4 - a ^ 4))) := by
  let g : ℝ → ℝ := fun a ↦ lam * (4 * (1 + a) ^ 2 / (3 * (4 - a ^ 4))) - (1 + a) / (2 - a)
  have hcont : ContinuousAt g 1 := by dsimp only [g]; fun_prop (disch := norm_num)
  have hg1 : 0 < g 1 := by dsimp only [g]; norm_num; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (g 1) hg1
  let a : ℝ := max (3 / 4) (1 - δ / 2)
  have ha_mem : a ∈ Ioo (1 / 2) 1 := ⟨lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (by linarith)⟩
  have hga : 0 < g a := by
    have hdist : dist a 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_mem.2)]
      have : 1 - δ / 2 ≤ a := le_max_right _ _; linarith
    have := hδ hdist; rw [Real.dist_eq] at this; linarith [abs_lt.mp this]
  have h2a : 2 - a ≠ 0 := by linarith [ha_mem.2]
  have ha4 : a ^ 4 ≤ 1 := pow_le_one₀ (by linarith [ha_mem.1]) (by linarith [ha_mem.2])
  have h4a : 4 - a ^ 4 ≠ 0 := by linarith
  have hid : a ^ 2 + (1 - a ^ 2) / (2 - a) +
      lam * (4 * (1 - a ^ 2) ^ 2 / (3 * (4 - a ^ 4))) - 1 = (1 - a) ^ 2 * g a := by
    dsimp only [g]; field_simp [h2a, h4a]; ring
  exact ⟨a, ha_mem, by linarith [mul_pos (sq_pos_of_pos (sub_pos.mpr ha_mem.2)) hga]⟩

/-! ### First Huang–Liu–Ponnusamy Quadratic Area Optimum -/

/-- The degree-$6$ defining polynomial for the first Huang–Liu–Ponnusamy inequality ($r = 1/3$).
-/
noncomputable def huangPolyOne (t : ℝ) : ℝ :=
  t ^ 6 + 2 * t ^ 5 + 7 * t ^ 4 - 20 * t ^ 3 - 609 * t ^ 2 - 878 * t + 729

/-- Evaluation formula for `huangPolyOne`. -/
@[simp]
theorem huangPolyOne_apply (t : ℝ) :
    huangPolyOne t =
      t ^ 6 + 2 * t ^ 5 + 7 * t ^ 4 - 20 * t ^ 3 - 609 * t ^ 2 - 878 * t + 729 := by
  rfl

private lemma hasDerivAt_huangPolyOne (t : ℝ) :
    HasDerivAt huangPolyOne
      (6 * t ^ 5 + 10 * t ^ 4 + 28 * t ^ 3 - 60 * t ^ 2 - 1218 * t - 878) t := by
  have hfun : huangPolyOne = fun s ↦ 729 + (-878) * s + (-609) * s ^ 2 + (-20) * s ^ 3 +
      7 * s ^ 4 + 2 * s ^ 5 + 1 * s ^ 6 + 0 * s ^ 7 + 0 * s ^ 8 + 0 * s ^ 9 + 0 * s ^ 10 +
      0 * s ^ 11 + 0 * s ^ 12 := by
    funext s; rw [huangPolyOne_apply]; ring
  rw [hfun]
  exact (hasDerivAt_poly12 729 (-878) (-609) (-20) 7 2 1 0 0 0 0 0 0 t).congr_deriv (by ring)

private theorem strictAntiOn_huangPolyOne : StrictAntiOn huangPolyOne (Icc 0 1) := by
  refine strictAntiOn_Icc_of_hasDerivAt_neg hasDerivAt_huangPolyOne fun x hx ↦ ?_
  have hx5 : x ^ 5 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  linarith [hx.1]

private theorem huangPolyOne_root_spec :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ huangPolyOne t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → huangPolyOne t = 0 → 0.587458 < t ∧ t < 0.587460 :=
  existsUnique_and_bounds_of_strictAntiOn
    (fun t _ ↦ (hasDerivAt_huangPolyOne t).continuousAt.continuousWithinAt)
    strictAntiOn_huangPolyOne
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [huangPolyOne_apply]) (by norm_num [huangPolyOne_apply])

/-- Existence and uniqueness of the root of `huangPolyOne` in `(0, 1)`. -/
theorem existsUnique_root_huangPolyOne_Ioo :
    ∃! t : ℝ, t ∈ Ioo 0 1 ∧ huangPolyOne t = 0 :=
  huangPolyOne_root_spec.1

/-- The unique root $a_1 \in (0, 1)$ of `huangPolyOne`. -/
noncomputable def huangRootOne : ℝ :=
  Classical.choose existsUnique_root_huangPolyOne_Ioo.exists

/-- Membership `huangRootOne ∈ Ioo 0 1`. -/
theorem huangRootOne_mem : huangRootOne ∈ Ioo 0 1 :=
  (Classical.choose_spec existsUnique_root_huangPolyOne_Ioo.exists).1

/-- Root property `huangPolyOne huangRootOne = 0`. -/
theorem huangPolyOne_huangRootOne : huangPolyOne huangRootOne = 0 :=
  (Classical.choose_spec existsUnique_root_huangPolyOne_Ioo.exists).2

/-- Rational bracket `0.587458 < huangRootOne < 0.587460`. -/
theorem huangRootOne_bounds :
    0.587458 < huangRootOne ∧ huangRootOne < 0.587460 :=
  huangPolyOne_root_spec.2 huangRootOne huangRootOne_mem huangPolyOne_huangRootOne

private noncomputable def numH1 (a : ℝ) : ℝ :=
  (9 - a ^ 2) ^ 2 * (a + 5) * (13 + 4 * a - a ^ 2)

private noncomputable def denH1 (a : ℝ) : ℝ :=
  162 * (1 - a) * (1 + a) ^ 4

/-- The sharp quadratic area weight $\lambda_1^H \approx 14.796997$ in the first Huang et al.
inequality ($r = 1/3$). -/
noncomputable def huangLambdaOne : ℝ :=
  numH1 huangRootOne / denH1 huangRootOne

private lemma huangOne_R_pos {a : ℝ} (ha : a ∈ Ico 0 1) :
    0 < (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 := by
  have ha2 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
  have h1 : 0 < 1 - a ^ 2 := by linarith
  have h9 : 0 < 9 - a ^ 2 := by linarith
  positivity

private lemma huangOne_denH1_pos {a : ℝ} (ha : a ∈ Ico 0 1) : 0 < denH1 a := by
  dsimp only [denH1]
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1p : 0 < 1 + a := by linarith [ha.1]
  positivity

private lemma huangOne_fac_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 ≤ 324 * (3 - a) * (1 + a) ^ 3 * (3 + a) := by
  have h3a : 0 < 3 - a := by linarith
  have h1p : 0 < 1 + a := by linarith
  have h3p : 0 < 3 + a := by linarith
  positivity

private lemma hasDerivAt_numH1 (a : ℝ) :
    HasDerivAt numH1
      (-7 * a ^ 6 - 6 * a ^ 5 + 255 * a ^ 4 + 332 * a ^ 3 - 2025 * a ^ 2 - 2502 * a + 2673)
      a := by
  have h : numH1 = fun t ↦ 5265 + 2673 * t + (-1251) * t ^ 2 + (-675) * t ^ 3 +
      83 * t ^ 4 + 51 * t ^ 5 + (-1) * t ^ 6 + (-1) * t ^ 7 + 0 * t ^ 8 + 0 * t ^ 9 +
      0 * t ^ 10 + 0 * t ^ 11 + 0 * t ^ 12 := by
    funext t; dsimp only [numH1]; ring
  rw [h]
  exact (hasDerivAt_poly12 5265 2673 (-1251) (-675) 83 51 (-1) (-1) 0 0 0 0 0 a).congr_deriv
    (by ring)

private lemma hasDerivAt_denH1 (a : ℝ) :
    HasDerivAt denH1 (-810 * a ^ 4 - 1944 * a ^ 3 - 972 * a ^ 2 + 648 * a + 486) a := by
  have h : denH1 = fun t ↦ 162 + 486 * t + 324 * t ^ 2 + (-324) * t ^ 3 +
      (-486) * t ^ 4 + (-162) * t ^ 5 + 0 * t ^ 6 + 0 * t ^ 7 + 0 * t ^ 8 + 0 * t ^ 9 +
      0 * t ^ 10 + 0 * t ^ 11 + 0 * t ^ 12 := by
    funext t; dsimp only [denH1]; ring
  rw [h]
  exact (hasDerivAt_poly12 162 486 324 (-324) (-486) (-162) 0 0 0 0 0 0 0 a).congr_deriv
    (by ring)

private lemma huangOne_deriv_ge {a : ℝ} (ha : a ∈ Ioo 0.587458 huangRootOne) :
    -(1 / 10 : ℝ) ≤
      ((-7 * a ^ 6 - 6 * a ^ 5 + 255 * a ^ 4 + 332 * a ^ 3 - 2025 * a ^ 2 - 2502 * a + 2673) *
        denH1 a - numH1 a * (-810 * a ^ 4 - 1944 * a ^ 3 - 972 * a ^ 2 + 648 * a + 486)) /
        denH1 a ^ 2 := by
  have hrb := huangRootOne_bounds
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2, hrb.2]
  have hpl : huangPolyOne a ≤ 1 / 500 := by
    have h1 : huangPolyOne a ≤ huangPolyOne 0.587458 :=
      strictAntiOn_huangPolyOne.antitoneOn (by norm_num) ⟨ha0, ha1.le⟩ ha.1.le
    have h2 : huangPolyOne 0.587458 ≤ 1 / 500 := by norm_num [huangPolyOne_apply]
    linarith
  have hden : 0 < denH1 a ^ 2 := sq_pos_of_pos (huangOne_denH1_pos ⟨ha0, ha1⟩)
  have hfac_nn : 0 ≤ 324 * (3 - a) * (1 + a) ^ 3 * (3 + a) := huangOne_fac_nonneg ha0 ha1
  have hfac_ub : 324 * (3 - a) * (1 + a) ^ 3 * (3 + a) ≤ 32000 := by
    have h1 : 324 * (3 - a) ≤ 972 := by linarith
    have h1p3 : (1 + a) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h3p : 3 + a ≤ 4 := by linarith
    have h2 : (1 + a) ^ 3 * (3 + a) ≤ 32 := by
      have hmul := mul_le_mul h1p3 h3p (by linarith) (by norm_num)
      linarith
    have h2_nn : 0 ≤ (1 + a) ^ 3 * (3 + a) :=
      mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
    have hmul := mul_le_mul h1 h2 h2_nn (by norm_num)
    linarith
  have hden_lb : (160000 : ℝ) ≤ denH1 a ^ 2 := by
    have h1a : (0.41 : ℝ) ≤ 1 - a := by linarith [ha.2, hrb.2]
    have h1p : (1.58 : ℝ) ≤ 1 + a := by linarith [ha.1]
    have h1p4 : (6.2 : ℝ) ≤ (1 + a) ^ 4 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1p 4)
    have h1 : (66.42 : ℝ) ≤ 162 * (1 - a) := by linarith
    have hden1 : (400 : ℝ) ≤ denH1 a := by
      dsimp only [denH1]
      have hmul := mul_le_mul h1 h1p4 (by norm_num) (by linarith)
      linarith
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hden1 2)
  have hid :
      (-7 * a ^ 6 - 6 * a ^ 5 + 255 * a ^ 4 + 332 * a ^ 3 - 2025 * a ^ 2 - 2502 * a + 2673) *
        denH1 a - numH1 a * (-810 * a ^ 4 - 1944 * a ^ 3 - 972 * a ^ 2 + 648 * a + 486) =
      -(324 * (3 - a) * (1 + a) ^ 3 * (3 + a) * huangPolyOne a) := by
    dsimp only [numH1, denH1]; rw [huangPolyOne_apply]; ring
  have hmul : 324 * (3 - a) * (1 + a) ^ 3 * (3 + a) * huangPolyOne a ≤
      324 * (3 - a) * (1 + a) ^ 3 * (3 + a) * (1 / 500) :=
    mul_le_mul_of_nonneg_left hpl hfac_nn
  rw [hid, le_div_iff₀ hden]
  linarith

private theorem huangOne_pkg :
    (14.796996 < huangLambdaOne ∧ huangLambdaOne < 14.796997) ∧
      (∀ a ∈ Ico 0 1, 0 ≤ 1 - (a + (1 - a ^ 2) / 2 + 8 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) -
        huangLambdaOne * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2) ∧
      (1 - (huangRootOne + (1 - huangRootOne ^ 2) / 2 +
        8 * (1 - huangRootOne ^ 2) ^ 2 / (9 - huangRootOne ^ 2) ^ 2) -
        huangLambdaOne *
          (9 * (1 - huangRootOne ^ 2) ^ 2 / (9 - huangRootOne ^ 2) ^ 2) ^ 2 = 0) := by
  let dN : ℝ → ℝ := fun a ↦
    -7 * a ^ 6 - 6 * a ^ 5 + 255 * a ^ 4 + 332 * a ^ 3 - 2025 * a ^ 2 - 2502 * a + 2673
  let dD : ℝ → ℝ := fun a ↦ -810 * a ^ 4 - 1944 * a ^ 3 - 972 * a ^ 2 + 648 * a + 486
  have hr := huangRootOne_mem
  have hrb := huangRootOne_bounds
  have hid : ∀ a, dN a * denH1 a - numH1 a * dD a =
      -(324 * (3 - a) * (1 + a) ^ 3 * (3 + a) * huangPolyOne a) := fun a ↦ by
    dsimp only [dN, dD, numH1, denH1]; rw [huangPolyOne_apply]; ring
  exact quotient_optima hr (lo := 0.587458) (hi := 0.587460) (mid := 0.587459)
    (L := 14.796996) (U := 14.796997)
    (P := fun a ↦ 1 - (a + (1 - a ^ 2) / 2 + 8 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2))
    (R := fun a ↦ (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2) (N := numH1) (D := denH1)
    (dN := dN) (dD := dD) (by norm_num) hrb.1 hrb.2 (by norm_num) (by norm_num)
    (fun _ ha ↦ huangOne_R_pos ha) (fun _ ha ↦ huangOne_denH1_pos ha)
    (fun a ha ↦ by
      have ha2 : a ^ 2 < 1 := by nlinarith [ha.1, ha.2]
      have h9a : 9 - a ^ 2 ≠ 0 := by linarith
      have h1a : 1 - a ≠ 0 := by linarith [ha.2]
      have h1p : 1 + a ≠ 0 := by linarith [ha.1]
      have h1a2 : 1 - a ^ 2 ≠ 0 := by linarith
      dsimp only [numH1, denH1]; field_simp [h9a, h1a, h1p, h1a2]; ring)
    (fun a _ ↦ (hasDerivAt_numH1 a).continuousAt.continuousWithinAt)
    (fun a _ ↦ (hasDerivAt_denH1 a).continuousAt.continuousWithinAt)
    (fun a _ ↦ hasDerivAt_numH1 a) (fun a _ ↦ hasDerivAt_denH1 a)
    (fun a ha ↦ by
      have hpos : 0 < huangPolyOne a := huangPolyOne_huangRootOne ▸
        strictAntiOn_huangPolyOne ⟨ha.1.le, (ha.2.trans hr.2).le⟩ ⟨hr.1.le, hr.2.le⟩ ha.2
      have hfac := huangOne_fac_nonneg ha.1.le (ha.2.trans hr.2)
      rw [hid]; nlinarith)
    (fun a ha ↦ by
      have hneg : huangPolyOne a < 0 := huangPolyOne_huangRootOne ▸
        strictAntiOn_huangPolyOne ⟨hr.1.le, hr.2.le⟩ ⟨(hr.1.trans ha.1).le, ha.2.le⟩ ha.1
      have hfac := huangOne_fac_nonneg (hr.1.trans ha.1).le ha.2
      rw [hid]; nlinarith)
    (fun _ ha ↦ huangOne_deriv_ge ha)
    (by norm_num [numH1, denH1]) (by norm_num [numH1, denH1])

/-- Sharp rational bracket `14.796996 < huangLambdaOne < 14.796997`. -/
theorem huangLambdaOne_bounds :
    14.796996 < huangLambdaOne ∧ huangLambdaOne < 14.796997 :=
  huangOne_pkg.1

/-- The first Huang–Liu–Ponnusamy algebraic majorant at $r = 1/3$. -/
noncomputable def huangOneMajorant (lam a : ℝ) : ℝ :=
  a + (1 - a ^ 2) / 2 + 8 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
    lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2

/-- Evaluation formula for `huangOneMajorant`. -/
@[simp]
theorem huangOneMajorant_apply (lam a : ℝ) :
    huangOneMajorant lam a =
      a + (1 - a ^ 2) / 2 + 8 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
        lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 := by
  rfl

/-- First Huang–Liu–Ponnusamy majorant bound `huangOneMajorant huangLambdaOne a ≤ 1` on `[0, 1]`.
-/
theorem huangOneMajorant_le_one {a : ℝ} (ha : a ∈ Icc 0 1) :
    huangOneMajorant huangLambdaOne a ≤ 1 := by
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · simp [huangOneMajorant_apply]
  · have h := huangOne_pkg.2.1 a ⟨ha.1, ha1⟩
    rw [huangOneMajorant_apply]; linarith

/-- Equality holds in the first Huang–Liu–Ponnusamy bound at `a = huangRootOne`. -/
theorem huangOneMajorant_huangRootOne_eq_one :
    huangOneMajorant huangLambdaOne huangRootOne = 1 := by
  have h := huangOne_pkg.2.2
  rw [huangOneMajorant_apply]; linarith

/-- Sharpness of `huangLambdaOne`: any `lam > huangLambdaOne` violates the bound at
`huangRootOne`. -/
theorem huangOneMajorant_sharp {lam : ℝ} (hlam : huangLambdaOne < lam) :
    1 < huangOneMajorant lam huangRootOne := by
  have hr := huangRootOne_mem
  have hR := huangOne_R_pos ⟨hr.1.le, hr.2⟩
  have heq := huangOneMajorant_huangRootOne_eq_one
  simp only [huangOneMajorant_apply] at heq ⊢
  nlinarith [mul_pos (sub_pos.mpr hlam) hR]

/-- The printed weight `14.796883` is strictly below `huangLambdaOne`, so the majorant stays
strictly below `1` everywhere on `[0, 1)`. -/
theorem huangOneMajorant_printed_lt_one {a : ℝ} (ha : a ∈ Ico 0 1) :
    huangOneMajorant (14796883 / 1000000) a < 1 := by
  have hR := huangOne_R_pos ha
  have hlt : (14796883 / 1000000 : ℝ) < huangLambdaOne :=
    lt_trans (by norm_num) huangLambdaOne_bounds.1
  have hle : huangOneMajorant huangLambdaOne a ≤ 1 :=
    huangOneMajorant_le_one ⟨ha.1, ha.2.le⟩
  simp only [huangOneMajorant_apply] at hle ⊢
  nlinarith [mul_pos (sub_pos.mpr hlt) hR]

/-! ### Second Huang–Liu–Ponnusamy Quadratic Area Optimum -/

/-- The degree-$7$ defining polynomial for the second Huang–Liu–Ponnusamy inequality
($r = 1 / (3 - a)$). -/
noncomputable def huangPolyTwo (t : ℝ) : ℝ :=
  4 * t ^ 7 - 47 * t ^ 6 + 406 * t ^ 5 - 1856 * t ^ 4 + 4506 * t ^ 3 -
    5997 * t ^ 2 + 4104 * t - 1080

/-- Evaluation formula for `huangPolyTwo`. -/
@[simp]
theorem huangPolyTwo_apply (t : ℝ) :
    huangPolyTwo t =
      4 * t ^ 7 - 47 * t ^ 6 + 406 * t ^ 5 - 1856 * t ^ 4 + 4506 * t ^ 3 -
        5997 * t ^ 2 + 4104 * t - 1080 := by
  rfl

private lemma hasDerivAt_huangPolyTwo (t : ℝ) :
    HasDerivAt huangPolyTwo
      (28 * t ^ 6 - 282 * t ^ 5 + 2030 * t ^ 4 - 7424 * t ^ 3 +
        13518 * t ^ 2 - 11994 * t + 4104) t := by
  have hfun : huangPolyTwo = fun s ↦ (-1080) + 4104 * s + (-5997) * s ^ 2 + 4506 * s ^ 3 +
      (-1856) * s ^ 4 + 406 * s ^ 5 + (-47) * s ^ 6 + 4 * s ^ 7 + 0 * s ^ 8 + 0 * s ^ 9 +
      0 * s ^ 10 + 0 * s ^ 11 + 0 * s ^ 12 := by
    funext s; rw [huangPolyTwo_apply]; ring
  rw [hfun]
  exact (hasDerivAt_poly12 (-1080) 4104 (-5997) 4506 (-1856) 406 (-47) 4 0 0 0 0 0 t).congr_deriv
    (by ring)

private theorem strictMonoOn_huangPolyTwo : StrictMonoOn huangPolyTwo (Icc 0 (3 / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (3 / 4))
    (fun t _ ↦ (hasDerivAt_huangPolyTwo t).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_huangPolyTwo t).deriv]
  let x : ℝ := 4 * t / 3
  let y : ℝ := 1 - 4 * t / 3
  have hx : 0 < x := by dsimp only [x]; linarith [ht.1]
  have hy : 0 < y := by dsimp only [y]; linarith [ht.2]
  have hid : (28 * t ^ 6 - 282 * t ^ 5 + 2030 * t ^ 4 - 7424 * t ^ 3 +
      13518 * t ^ 2 - 11994 * t + 4104) * 1024 =
      4202496 * y ^ 6 + 16003584 * x * y ^ 5 + 24766848 * x ^ 2 * y ^ 4 +
        19874304 * x ^ 3 * y ^ 3 + 8677944 * x ^ 4 * y ^ 2 +
        1928898 * x ^ 5 * y + 164601 * x ^ 6 := by
    dsimp only [x, y]; ring
  nlinarith [pow_pos hy 6, mul_pos hx (pow_pos hy 5), mul_pos (pow_pos hx 2) (pow_pos hy 4),
    mul_pos (pow_pos hx 3) (pow_pos hy 3), mul_pos (pow_pos hx 4) (pow_pos hy 2),
    mul_pos (pow_pos hx 5) hy, pow_pos hx 6]

private theorem huangPolyTwo_pos_tail {t : ℝ} (ht : t ∈ Ico (3 / 4 : ℝ) 1) :
    0 < huangPolyTwo t := by
  let x : ℝ := 4 * t - 3
  let y : ℝ := 4 - 4 * t
  have hx : 0 ≤ x := by dsimp only [x]; linarith [ht.1]
  have hy : 0 < y := by dsimp only [y]; linarith [ht.2]
  have hid : huangPolyTwo t * 4096 =
      110268 * y ^ 7 + 936477 * x * y ^ 6 + 3146352 * x ^ 2 * y ^ 5 +
        5599632 * x ^ 3 * y ^ 4 + 5794432 * x ^ 4 * y ^ 3 +
        3518464 * x ^ 5 * y ^ 2 + 1167360 * x ^ 6 * y + 163840 * x ^ 7 := by
    dsimp only [x, y]; rw [huangPolyTwo_apply]; ring
  have h1 : 0 < 110268 * y ^ 7 := mul_pos (by norm_num) (pow_pos hy 7)
  have h2 : 0 ≤ 936477 * x * y ^ 6 + 3146352 * x ^ 2 * y ^ 5 + 5599632 * x ^ 3 * y ^ 4 +
      5794432 * x ^ 4 * y ^ 3 + 3518464 * x ^ 5 * y ^ 2 + 1167360 * x ^ 6 * y + 163840 * x ^ 7 :=
    by positivity
  nlinarith

private theorem huangPolyTwo_root_spec :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ huangPolyTwo t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → huangPolyTwo t = 0 → 0.638301 < t ∧ t < 0.638303 :=
  existsUnique_and_bounds_of_strictMonoOn
    (fun t _ ↦ (hasDerivAt_huangPolyTwo t).continuousAt.continuousWithinAt)
    strictMonoOn_huangPolyTwo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [huangPolyTwo_apply]) (by norm_num [huangPolyTwo_apply])
    (fun _ ht ↦ huangPolyTwo_pos_tail ht)

/-- Existence and uniqueness of the root of `huangPolyTwo` in `(0, 1)`. -/
theorem existsUnique_root_huangPolyTwo_Ioo :
    ∃! t : ℝ, t ∈ Ioo 0 1 ∧ huangPolyTwo t = 0 :=
  huangPolyTwo_root_spec.1

/-- The unique root $a_2 \in (0, 1)$ of `huangPolyTwo`. -/
noncomputable def huangRootTwo : ℝ :=
  Classical.choose existsUnique_root_huangPolyTwo_Ioo.exists

/-- Membership `huangRootTwo ∈ Ioo 0 1`. -/
theorem huangRootTwo_mem : huangRootTwo ∈ Ioo 0 1 :=
  (Classical.choose_spec existsUnique_root_huangPolyTwo_Ioo.exists).1

/-- Root property `huangPolyTwo huangRootTwo = 0`. -/
theorem huangPolyTwo_huangRootTwo : huangPolyTwo huangRootTwo = 0 :=
  (Classical.choose_spec existsUnique_root_huangPolyTwo_Ioo.exists).2

/-- Rational bracket `0.638301 < huangRootTwo < 0.638303`. -/
theorem huangRootTwo_bounds :
    0.638301 < huangRootTwo ∧ huangRootTwo < 0.638303 :=
  huangPolyTwo_root_spec.2 huangRootTwo huangRootTwo_mem huangPolyTwo_huangRootTwo

private noncomputable def numH2 (a : ℝ) : ℝ :=
  81 * (3 - 2 * a) ^ 2 * (54 - 39 * a + 6 * a ^ 2 - a ^ 3)

private noncomputable def denH2 (a : ℝ) : ℝ :=
  8 * (3 - a) ^ 4 * (2 - a) * (1 - a) * (1 + a) ^ 3

/-- The sharp quadratic area weight $\lambda_2^H \approx 13.966087$ in the second Huang et al.
inequality ($r = 1 / (3 - a)$). -/
noncomputable def huangLambdaTwo : ℝ :=
  numH2 huangRootTwo / denH2 huangRootTwo

private lemma huangTwo_R_pos {a : ℝ} (ha : a ∈ Ico 0 1) :
    0 < ((3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2) ^ 2 := by
  have h3a : 0 < 3 - a := by linarith [ha.2]
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hden : 0 < (3 - a) ^ 2 - a ^ 2 := by linarith [ha.2]
  positivity

private lemma huangTwo_denH2_pos {a : ℝ} (ha : a ∈ Ico 0 1) : 0 < denH2 a := by
  dsimp only [denH2]
  have h3a : 0 < 3 - a := by linarith [ha.2]
  have h2a : 0 < 2 - a := by linarith [ha.2]
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1p : 0 < 1 + a := by linarith [ha.1]
  positivity

private lemma huangTwo_fac_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 ≤ 1296 * (3 - a) ^ 3 * (1 + a) ^ 2 * (3 - 2 * a) := by
  have h3a : 0 < 3 - a := by linarith
  have h1p : 0 < 1 + a := by linarith
  have h32a : 0 < 3 - 2 * a := by linarith
  positivity

private lemma hasDerivAt_numH2 (a : ℝ) :
    HasDerivAt numH2
      (-1620 * a ^ 4 + 11664 * a ^ 3 - 57591 * a ^ 2 + 119556 * a - 80919) a := by
  have h : numH2 = fun t ↦ 39366 + (-80919) * t + 59778 * t ^ 2 + (-19197) * t ^ 3 +
      2916 * t ^ 4 + (-324) * t ^ 5 + 0 * t ^ 6 + 0 * t ^ 7 + 0 * t ^ 8 + 0 * t ^ 9 +
      0 * t ^ 10 + 0 * t ^ 11 + 0 * t ^ 12 := by
    funext t; dsimp only [numH2]; ring
  rw [h]
  exact (hasDerivAt_poly12 39366 (-80919) 59778 (-19197) 2916 (-324) 0 0 0 0 0 0 0 a).congr_deriv
    (by ring)

private lemma hasDerivAt_denH2 (a : ℝ) :
    HasDerivAt denH2
      (72 * a ^ 8 - 768 * a ^ 7 + 2800 * a ^ 6 - 2976 * a ^ 5 - 4320 * a ^ 4 + 9280 * a ^ 3 +
        720 * a ^ 2 - 6048 * a + 216) a := by
  have h : denH2 = fun t ↦ 1296 + 216 * t + (-3024) * t ^ 2 + 240 * t ^ 3 +
      2320 * t ^ 4 + (-864) * t ^ 5 + (-496) * t ^ 6 + 400 * t ^ 7 + (-96) * t ^ 8 +
      8 * t ^ 9 + 0 * t ^ 10 + 0 * t ^ 11 + 0 * t ^ 12 := by
    funext t; dsimp only [denH2]; ring
  rw [h]
  exact (hasDerivAt_poly12 1296 216 (-3024) 240 2320 (-864) (-496)
    400 (-96) 8 0 0 0 a).congr_deriv (by ring)

private lemma huangTwo_deriv_ge {a : ℝ} (ha : a ∈ Ioo 0.638301 huangRootTwo) :
    -(1 / 10 : ℝ) ≤
      ((-1620 * a ^ 4 + 11664 * a ^ 3 - 57591 * a ^ 2 + 119556 * a - 80919) * denH2 a -
        numH2 a * (72 * a ^ 8 - 768 * a ^ 7 + 2800 * a ^ 6 - 2976 * a ^ 5 - 4320 * a ^ 4 +
          9280 * a ^ 3 + 720 * a ^ 2 - 6048 * a + 216)) / denH2 a ^ 2 := by
  have hrb := huangRootTwo_bounds
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2, hrb.2]
  have hpl : -(1 / 1000 : ℝ) ≤ huangPolyTwo a := by
    have ha34 : a ≤ 3 / 4 := (ha.2.trans hrb.2).le.trans (by norm_num)
    have h1 : huangPolyTwo 0.638301 ≤ huangPolyTwo a :=
      strictMonoOn_huangPolyTwo.monotoneOn (by norm_num) ⟨ha0, ha34⟩ ha.1.le
    have h2 : -(1 / 1000 : ℝ) ≤ huangPolyTwo 0.638301 := by norm_num [huangPolyTwo_apply]
    linarith
  have hden : 0 < denH2 a ^ 2 := sq_pos_of_pos (huangTwo_denH2_pos ⟨ha0, ha1⟩)
  have hfac_nn : 0 ≤ 1296 * (3 - a) ^ 3 * (1 + a) ^ 2 * (3 - 2 * a) :=
    huangTwo_fac_nonneg ha0 ha1
  have hfac_ub : 1296 * (3 - a) ^ 3 * (1 + a) ^ 2 * (3 - 2 * a) ≤ 420000 := by
    have h3a3 : (3 - a) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h1 : 1296 * (3 - a) ^ 3 ≤ 34992 := by linarith
    have h1p2 : (1 + a) ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h32a : 3 - 2 * a ≤ 2 := by linarith [ha.1]
    have h2 : (1 + a) ^ 2 * (3 - 2 * a) ≤ 8 := by
      have hmul := mul_le_mul h1p2 h32a (by linarith) (by norm_num)
      linarith
    have hmul := mul_le_mul h1 h2 (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    linarith
  have hden_lb : (160000 : ℝ) ≤ denH2 a ^ 2 := by
    have h3a : (2.3 : ℝ) ≤ 3 - a := by linarith [ha.2, hrb.2]
    have h3a4 : (27.9 : ℝ) ≤ (3 - a) ^ 4 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h3a 4)
    have h2a : (1.3 : ℝ) ≤ 2 - a := by linarith [ha.2, hrb.2]
    have h1a : (0.36 : ℝ) ≤ 1 - a := by linarith [ha.2, hrb.2]
    have h1p : (1.63 : ℝ) ≤ 1 + a := by linarith [ha.1]
    have h1p3 : (4.3 : ℝ) ≤ (1 + a) ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1p 3)
    have hA : (36.27 : ℝ) ≤ (3 - a) ^ 4 * (2 - a) := by
      have hmul := mul_le_mul h3a4 h2a (by norm_num) (by linarith)
      linarith
    have hB : (1.548 : ℝ) ≤ (1 - a) * (1 + a) ^ 3 := by
      have hmul := mul_le_mul h1a h1p3 (by norm_num) (by linarith)
      linarith
    have hden1 : (400 : ℝ) ≤ denH2 a := by
      dsimp only [denH2]
      have hmul := mul_le_mul hA hB (by norm_num) (by linarith)
      linarith
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hden1 2)
  have hid :
      (-1620 * a ^ 4 + 11664 * a ^ 3 - 57591 * a ^ 2 + 119556 * a - 80919) * denH2 a -
        numH2 a * (72 * a ^ 8 - 768 * a ^ 7 + 2800 * a ^ 6 - 2976 * a ^ 5 - 4320 * a ^ 4 +
          9280 * a ^ 3 + 720 * a ^ 2 - 6048 * a + 216) =
      1296 * (3 - a) ^ 3 * (1 + a) ^ 2 * (3 - 2 * a) * huangPolyTwo a := by
    dsimp only [numH2, denH2]; rw [huangPolyTwo_apply]; ring
  have hmul : 1296 * (3 - a) ^ 3 * (1 + a) ^ 2 * (3 - 2 * a) * (-(1 / 1000 : ℝ)) ≤
      1296 * (3 - a) ^ 3 * (1 + a) ^ 2 * (3 - 2 * a) * huangPolyTwo a :=
    mul_le_mul_of_nonneg_left hpl hfac_nn
  rw [hid, le_div_iff₀ hden]
  linarith

private theorem huangTwo_pkg :
    (13.966086 < huangLambdaTwo ∧ huangLambdaTwo < 13.966087) ∧
      (∀ a ∈ Ico 0 1, 0 ≤ 1 - (a ^ 2 + (1 - a ^ 2) / (2 - a) +
        (9 / 8) * ((3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2)) -
        huangLambdaTwo * ((3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2) ^ 2) ∧
      (1 - (huangRootTwo ^ 2 + (1 - huangRootTwo ^ 2) / (2 - huangRootTwo) +
        (9 / 8) * ((3 - huangRootTwo) ^ 2 * (1 - huangRootTwo ^ 2) ^ 2 /
          ((3 - huangRootTwo) ^ 2 - huangRootTwo ^ 2) ^ 2)) -
        huangLambdaTwo * ((3 - huangRootTwo) ^ 2 * (1 - huangRootTwo ^ 2) ^ 2 /
          ((3 - huangRootTwo) ^ 2 - huangRootTwo ^ 2) ^ 2) ^ 2 = 0) := by
  let dN : ℝ → ℝ := fun a ↦
    -1620 * a ^ 4 + 11664 * a ^ 3 - 57591 * a ^ 2 + 119556 * a - 80919
  let dD : ℝ → ℝ := fun a ↦ 72 * a ^ 8 - 768 * a ^ 7 + 2800 * a ^ 6 - 2976 * a ^ 5 -
    4320 * a ^ 4 + 9280 * a ^ 3 + 720 * a ^ 2 - 6048 * a + 216
  have hr := huangRootTwo_mem
  have hrb := huangRootTwo_bounds
  have hid : ∀ a, dN a * denH2 a - numH2 a * dD a =
      1296 * (3 - a) ^ 3 * (1 + a) ^ 2 * (3 - 2 * a) * huangPolyTwo a := fun a ↦ by
    dsimp only [dN, dD, numH2, denH2]; rw [huangPolyTwo_apply]; ring
  exact quotient_optima hr (lo := 0.638301) (hi := 0.638303) (mid := 0.638302)
    (L := 13.966086) (U := 13.966087)
    (P := fun a ↦ 1 - (a ^ 2 + (1 - a ^ 2) / (2 - a) +
      (9 / 8) * ((3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2)))
    (R := fun a ↦ ((3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2) ^ 2)
    (N := numH2) (D := denH2) (dN := dN) (dD := dD)
    (by norm_num) hrb.1 hrb.2 (by norm_num) (by norm_num)
    (fun _ ha ↦ huangTwo_R_pos ha) (fun _ ha ↦ huangTwo_denH2_pos ha)
    (fun a ha ↦ by
      have h3a : 3 - a ≠ 0 := by linarith [ha.2]
      have h2a : 2 - a ≠ 0 := by linarith [ha.2]
      have h1a : 1 - a ≠ 0 := by linarith [ha.2]
      have h1p : 1 + a ≠ 0 := by linarith [ha.1]
      have h1a2 : 1 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
      have h32a : 3 - 2 * a ≠ 0 := by linarith [ha.2]
      have hden : (3 - a) ^ 2 - a ^ 2 ≠ 0 := by linarith [ha.2]
      dsimp only [numH2, denH2]; field_simp [h3a, h2a, h1a, h1p, h1a2, h32a, hden]; ring)
    (fun a _ ↦ (hasDerivAt_numH2 a).continuousAt.continuousWithinAt)
    (fun a _ ↦ (hasDerivAt_denH2 a).continuousAt.continuousWithinAt)
    (fun a _ ↦ hasDerivAt_numH2 a) (fun a _ ↦ hasDerivAt_denH2 a)
    (fun a ha ↦ by
      have hneg : huangPolyTwo a < 0 := huangPolyTwo_huangRootTwo ▸
        strictMonoOn_huangPolyTwo ⟨ha.1.le, ha.2.le.trans (hrb.2.le.trans (by norm_num))⟩
          ⟨hr.1.le, hrb.2.le.trans (by norm_num)⟩ ha.2
      have hfac := huangTwo_fac_nonneg ha.1.le (ha.2.trans hr.2)
      rw [hid]; nlinarith)
    (fun a ha ↦ by
      have hpos : 0 < huangPolyTwo a := by
        rcases lt_or_ge a (3 / 4 : ℝ) with ha34 | ha34
        · exact huangPolyTwo_huangRootTwo ▸ strictMonoOn_huangPolyTwo
            ⟨hr.1.le, hrb.2.le.trans (by norm_num)⟩ ⟨(hr.1.trans ha.1).le, ha34.le⟩ ha.1
        · exact huangPolyTwo_pos_tail ⟨ha34, ha.2⟩
      have hfac := huangTwo_fac_nonneg (hr.1.trans ha.1).le ha.2
      rw [hid]; nlinarith)
    (fun _ ha ↦ huangTwo_deriv_ge ha)
    (by norm_num [numH2, denH2]) (by norm_num [numH2, denH2])

/-- Sharp rational bracket `13.966086 < huangLambdaTwo < 13.966087`. -/
theorem huangLambdaTwo_bounds :
    13.966086 < huangLambdaTwo ∧ huangLambdaTwo < 13.966087 :=
  huangTwo_pkg.1

/-- The second Huang–Liu–Ponnusamy algebraic majorant at $r = 1 / (3 - a)$. -/
noncomputable def huangTwoMajorant (lam a : ℝ) : ℝ :=
  a ^ 2 + (1 - a ^ 2) / (2 - a) +
    (9 / 8) * ((3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2) +
    lam * ((3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2) ^ 2

/-- Evaluation formula for `huangTwoMajorant`. -/
@[simp]
theorem huangTwoMajorant_apply (lam a : ℝ) :
    huangTwoMajorant lam a =
      a ^ 2 + (1 - a ^ 2) / (2 - a) +
        (9 / 8) * ((3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2) +
        lam * ((3 - a) ^ 2 * (1 - a ^ 2) ^ 2 / ((3 - a) ^ 2 - a ^ 2) ^ 2) ^ 2 := by
  rfl

/-- Second Huang–Liu–Ponnusamy majorant bound `huangTwoMajorant huangLambdaTwo a ≤ 1` on `[0, 1]`.
-/
theorem huangTwoMajorant_le_one {a : ℝ} (ha : a ∈ Icc 0 1) :
    huangTwoMajorant huangLambdaTwo a ≤ 1 := by
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · simp [huangTwoMajorant_apply]
  · have h := huangTwo_pkg.2.1 a ⟨ha.1, ha1⟩
    rw [huangTwoMajorant_apply]; linarith

/-- Equality holds in the second Huang–Liu–Ponnusamy bound at `a = huangRootTwo`. -/
theorem huangTwoMajorant_huangRootTwo_eq_one :
    huangTwoMajorant huangLambdaTwo huangRootTwo = 1 := by
  have h := huangTwo_pkg.2.2
  rw [huangTwoMajorant_apply]; linarith

/-- Sharpness of `huangLambdaTwo`: any `lam > huangLambdaTwo` violates the bound at
`huangRootTwo`. -/
theorem huangTwoMajorant_sharp {lam : ℝ} (hlam : huangLambdaTwo < lam) :
    1 < huangTwoMajorant lam huangRootTwo := by
  have hr := huangRootTwo_mem
  have hR := huangTwo_R_pos ⟨hr.1.le, hr.2⟩
  have heq := huangTwoMajorant_huangRootTwo_eq_one
  simp only [huangTwoMajorant_apply] at heq ⊢
  nlinarith [mul_pos (sub_pos.mpr hlam) hR]

/-- The printed weight `13.966088` exceeds `huangLambdaTwo` and pushes the second
Huang–Liu–Ponnusamy majorant strictly above `1` at `huangRootTwo`. -/
theorem huangTwoMajorant_printed_gt_one :
    1 < huangTwoMajorant (13966088 / 1000000) huangRootTwo :=
  huangTwoMajorant_sharp (lt_trans huangLambdaTwo_bounds.2 (by norm_num))

end Papers.arxiv_2512_04768
