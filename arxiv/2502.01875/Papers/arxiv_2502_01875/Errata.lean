module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a formula of the $q$-series $_{2k+4}\phi_{2k+3}$ and its applications", arXiv:2502.01875
   (v1), https://arxiv.org/abs/2502.01875. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01875.BaseQ2Identities
public import Papers.arxiv_2502_01875.SingleSums

import PaperLib.Analysis.QCalculus.QGauss

/-!
# Counterexamples for Statement Discrepancies in Andrews--El Bachraoui (arXiv:2502.01875v1)

Concrete counterexamples at $q = 1 / 2 \in \mathbb{C}$ (satisfying the standing assumptions
$\lVert q \rVert < 1$ and, for the base-$q^2$ double sums, $q \ne 0$) refuting the mathematical
statement discrepancies in the compiled source of George E. Andrews and Mohamed El Bachraoui,
*On a formula of the $q$-series ${}_{2k+4}\phi_{2k+3}$ and its applications*
(`main.tex`, `arXiv:2502.01875v1`).

## Main declarations

* `Papers.arxiv_2502_01875.def2_line_186_counterexample`: refutes the printed equality
  $(-q; q)_\infty^2 / (-q; q)_\infty^2 = (-q; q)_\infty^4$ at $q = 1 / 2$.
* `Papers.arxiv_2502_01875.thmA'_1_a_missing_inf_counterexample`: refutes the printed
  right-hand side of `\label{thm A'-1}` (`\eqref{A'-id}`, missing subscript `_\infty` on
  `(q^2; q^2)`) at $q = 1 / 2$.
* `Papers.arxiv_2502_01875.thmA'_2_b_counterexample`: refutes the printed right-hand side of
  `\label{thm A'-2}`(b) (missing cube exponent on $(-q; q)_\infty$) at $q = 1 / 2$.
* `Papers.arxiv_2502_01875.thmDS_4_a_counterexample`: refutes the printed right-hand side of
  `\label{thm DS-4}`(a) (sign and denominator misprint in the middle term) at $q = 1 / 2$.
* `Papers.arxiv_2502_01875.thmDS_4_b_counterexample`: refutes the printed right-hand side of
  `\label{thm DS-4}`(b) (extraneous sign in $(-q^2; q^2)_\infty$ in the first denominator) at
  $q = 1 / 2$.
* `Papers.arxiv_2502_01875.thmDS_4_d_counterexample`: refutes the printed right-hand side of
  `\label{thm DS-4}`(d) at $q = 1 / 2$ even after restoring `\fr` in the second term (first-term
  misprint).
* `Papers.arxiv_2502_01875.thmDS_4_d_literal_product_counterexample`: refutes the literal
  compiled right-hand side of `\label{thm DS-4}`(d) (where the omitted `\fr` renders the second
  term as a product alongside the first-term misprint) at $q = 1 / 2$.

## Source correspondence

* `main.tex` (`arXiv:2502.01875v1`):
  - `\label{sec introduction}`, overpartition-pair generating function display (`main.tex:186`):
    `Papers.arxiv_2502_01875.def2_line_186_counterexample`.
  - `\label{sec results}`, `\eqref{A'-id}` (`main.tex:274--275`):
    `Papers.arxiv_2502_01875.thmA'_1_a_missing_inf_counterexample`.
  - `\label{sec results}`, `\label{thm A'-2}`(b) (`main.tex:301--303`):
    `Papers.arxiv_2502_01875.thmA'_2_b_counterexample`.
  - `\label{sec results}`, `\label{thm DS-4}`(a) (`main.tex:442--446`):
    `Papers.arxiv_2502_01875.thmDS_4_a_counterexample`.
  - `\label{sec results}`, `\label{thm DS-4}`(b) (`main.tex:447--451`):
    `Papers.arxiv_2502_01875.thmDS_4_b_counterexample`.
  - `\label{sec results}`, `\label{thm DS-4}`(d) (`main.tex:457--461`):
    `Papers.arxiv_2502_01875.thmDS_4_d_counterexample`,
    `Papers.arxiv_2502_01875.thmDS_4_d_literal_product_counterexample`.

## Formalization Notes

Each counterexample witnesses a statement discrepancy in `main.tex` (`arXiv:2502.01875v1`) under
its standing domain assumptions:
* `main.tex:186` prints `(-q; q)_\infty^2 / (-q; q)_\infty^2 = (-q; q)_\infty^4`, whose left-hand
  side equals `1` whereas `(-1/2; 1/2)_\infty > 1`.
* `main.tex:275` (`\eqref{A'-id}`) omits the subscript `_\infty` on the numerator `(q^2; q^2)`
  (which in standard $q$-series notation denotes `(q^2; q^2)_1 = 1 - q^2`, whereas the proof at
  `main.tex:492` gives `(q^2; q^2)_\infty`); the corrected identity is proved in
  `Papers.arxiv_2502_01875.tsum_thmA'_1_a`.
* `main.tex:303` omits the cube exponent on `(-q; q)_\infty` in the second fraction; the corrected
  identity is proved in `Papers.arxiv_2502_01875.tsum_thmA'_2_b`.
* `main.tex:445` prints `+ q (q^6; q^6)_\infty / ((1 + q^3)(q^2; q^2)_\infty (q^3; q^2)_\infty^2)`
  instead of `- q (q^6; q^6)_\infty / ((1 - q^3)(q^2; q^2)_\infty (q^3; q^2)_\infty^2)`; the
  corrected identity is proved in `Papers.arxiv_2502_01875.tsum_baseQ2_double_a`.
* `main.tex:450` prints `(-q^2; q^2)_\infty (q^4; q^4)_\infty` instead of
  `(q^2; q^2)_\infty (q^4; q^4)_\infty` in the first denominator; the corrected identity is proved
  in `Papers.arxiv_2502_01875.tsum_baseQ2_double_b`.
* `main.tex:460` contains two misprints on the right-hand side: it omits `\fr` before
  `{q(q; q)_\infty (q^{-1}; q^2)_\infty}{(1 + q + q^2)(q^6; q^6)_\infty}` (so the compiled
  expression renders as a product), and even with `\fr` restored it prints
  `(1/3)(q^6; q^6)_\infty / (q^2; q^2)_\infty^3` instead of
  `(1/3)(q, q^3; q^2)_\infty / (q^2; q^2)_\infty^2` in the first term; both printed forms are
  refuted (`Papers.arxiv_2502_01875.thmDS_4_d_literal_product_counterexample` and
  `Papers.arxiv_2502_01875.thmDS_4_d_counterexample`), and the corrected identity is proved in
  `Papers.arxiv_2502_01875.tsum_baseQ2_double_d`.
-/

public section

namespace Papers.arxiv_2502_01875

open TauCeti (qPochhammer qPochhammerInf)

/-! ### Private real-axis positivity, monotonicity, and real-to-complex lifting helpers -/

section Helpers

private lemma qPochhammerInf_ofReal (a : ℝ) {q : ℝ} (hq : |q| < 1) :
    ((qPochhammerInf a q : ℝ) : ℂ) = qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqR : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs] using hq
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  have h1 : Filter.Tendsto (fun m : ℕ ↦ ((qPochhammer a q m : ℝ) : ℂ)) Filter.atTop
      (nhds ((qPochhammerInf a q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hqR a)
  have h2 : Filter.Tendsto (fun m : ℕ ↦ ((qPochhammer a q m : ℝ) : ℂ)) Filter.atTop
      (nhds (qPochhammerInf (a : ℂ) (q : ℂ))) :=
    (TauCeti.tendsto_qPochhammer hqC (a : ℂ)).congr fun m ↦
      (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm
  exact tendsto_nhds_unique h1 h2

private lemma qPochhammerInf_ofReal_eq {a r : ℝ} (hr : |r| < 1) {a' r' : ℂ}
    (ha : (a : ℂ) = a') (hr' : (r : ℂ) = r') :
    ((qPochhammerInf a r : ℝ) : ℂ) = qPochhammerInf a' r' := by
  rw [← ha, ← hr', qPochhammerInf_ofReal a hr]

private lemma real_qPochhammerInf_neg_gt_one {a r : ℝ} (ha : a < 0) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : 1 < qPochhammerInf a r := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hprod : ∀ m : ℕ, 1 ≤ qPochhammer (a * r) r m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      have hnp : a * r * r ^ m ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha.le hr0)
          (pow_nonneg hr0 m)
      have hfac : 1 ≤ 1 - a * r * r ^ m := by linarith
      nlinarith
  have hle : 1 - a ≤ qPochhammerInf a r := by
    refine ge_of_tendsto
      ((TauCeti.tendsto_qPochhammer hr a).comp (Filter.tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall fun m ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [TauCeti.qPochhammer_succ_left]
    exact le_mul_of_one_le_right (by linarith) (hprod m)
  linarith

private lemma real_qPochhammerInf_bounds {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    0 < qPochhammerInf a r ∧
      1 - a / (1 - r) ≤ qPochhammerInf a r ∧
      qPochhammerInf a r ≤ 1 - a := by
  have ha : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha0.le]
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  have hge : 0 ≤ qPochhammerInf a r :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hr a)
      (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha1 hr0 hr1.le m).le)
  have hpos : 0 < qPochhammerInf a r :=
    lt_of_le_of_ne hge (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr ha).symm
  have hlow_fin : ∀ m : ℕ, 1 - a * (1 - r ^ m) / (1 - r) ≤ qPochhammer a r m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
      have hrm1 : r ^ m ≤ 1 := pow_le_one₀ hr0 hr1.le
      have harm0 : 0 ≤ a * r ^ m := mul_nonneg ha0.le hrm0
      have harm1 : a * r ^ m ≤ 1 := (mul_le_of_le_one_left hrm0 ha1.le).trans hrm1
      have hSm0 : 0 ≤ a * (1 - r ^ m) / (1 - r) :=
        div_nonneg (mul_nonneg ha0.le (sub_nonneg.mpr hrm1)) hsub.le
      have hstep :
          1 - a * (1 - r ^ (m + 1)) / (1 - r) ≤
            (1 - a * (1 - r ^ m) / (1 - r)) * (1 - a * r ^ m) := by
        have hid :
            a * (1 - r ^ (m + 1)) / (1 - r) = a * (1 - r ^ m) / (1 - r) + a * r ^ m := by
          rw [pow_succ]
          field_simp [hsub.ne']
          ring
        rw [hid]
        nlinarith
      exact hstep.trans (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr harm1))
  have hlow : 1 - a / (1 - r) ≤ qPochhammerInf a r := by
    refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hr a) (Filter.Eventually.of_forall fun m ↦ ?_)
    have hrm_ge : 1 - a / (1 - r) ≤ 1 - a * (1 - r ^ m) / (1 - r) := by
      have hmul : a * (1 - r ^ m) ≤ a :=
        mul_le_of_le_one_right ha0.le (by linarith [pow_nonneg hr0 m])
      linarith [div_le_div_of_nonneg_right hmul hsub.le]
    exact hrm_ge.trans (hlow_fin m)
  have hprod : ∀ m : ℕ, 0 ≤ qPochhammer (a * r) r m ∧ qPochhammer (a * r) r m ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      have har0 : 0 ≤ a * r * r ^ m := mul_nonneg (mul_nonneg ha0.le hr0) (pow_nonneg hr0 m)
      have har1 : a * r * r ^ m ≤ 1 :=
        (mul_le_of_le_one_left (pow_nonneg hr0 m)
          ((mul_le_of_le_one_left hr0 ha1.le).trans hr1.le)).trans (pow_le_one₀ hr0 hr1.le)
      exact ⟨by nlinarith, by nlinarith⟩
  have hle : qPochhammerInf a r ≤ 1 - a := by
    refine le_of_tendsto
      ((TauCeti.tendsto_qPochhammer hr a).comp (Filter.tendsto_add_atTop_nat 1))
      (Filter.Eventually.of_forall fun m ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [TauCeti.qPochhammer_succ_left]
    exact mul_le_of_le_one_right (by linarith) (hprod m).2
  exact ⟨hpos, hlow, hle⟩

private lemma real_qPochhammerInf_pos_lt_one {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) : 0 < qPochhammerInf a r ∧ qPochhammerInf a r < 1 := by
  obtain ⟨hpos, _, hle⟩ := real_qPochhammerInf_bounds ha0 ha1 hr0 hr1
  exact ⟨hpos, by linarith⟩

end Helpers

/-! ### Concrete counterexamples at `q = 1 / 2` -/

section Counterexamples

/-- Counterexample at $q = 1 / 2 \in \mathbb{C}$ to the overpartition-pair generating function
display `(-q; q)_\infty^2 / (-q; q)_\infty^2 = (-q; q)_\infty^4` (`main.tex:186`): the left-hand
side evaluates to `1`, whereas `(-1/2; 1/2)_\infty > 1`. -/
theorem def2_line_186_counterexample :
    let q : ℂ := 1 / 2
    ‖q‖ < 1 ∧
      qPochhammerInf (-q) q ^ 2 / qPochhammerInf (-q) q ^ 2 ≠ qPochhammerInf (-q) q ^ 4 := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  refine ⟨hq, ?_⟩
  have hne : qPochhammerInf (-q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [q])
  rw [div_self (pow_ne_zero 2 hne)]
  have hreal : ((qPochhammerInf (-1 / 2 : ℝ) (1 / 2) : ℝ) : ℂ) = qPochhammerInf (-q) q :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have hgt : (1 : ℝ) < qPochhammerInf (-1 / 2 : ℝ) (1 / 2) :=
    real_qPochhammerInf_neg_gt_one (by norm_num) (by norm_num) (by norm_num)
  have hgt4 : (1 : ℝ) < qPochhammerInf (-1 / 2 : ℝ) (1 / 2) ^ 4 := one_lt_pow₀ hgt (by norm_num)
  intro heq
  rw [← hreal, ← Complex.ofReal_pow, ← Complex.ofReal_one] at heq
  linarith [Complex.ofReal_injective heq]

/-- Counterexample at $q = 1 / 2 \in \mathbb{C}$ to the printed statement of `\label{thm A'-1}`
(`\eqref{A'-id}`, `main.tex:274--275`), where the numerator `(q^2; q^2)` omits the subscript
`_\infty` (denoting `(q^2; q^2)_1 = 1 - q^2` in standard $q$-series notation). -/
theorem thmA'_1_a_missing_inf_counterexample :
    let q : ℂ := 1 / 2
    ‖q‖ < 1 ∧
      (∑' n : ℕ,
          q ^ (n + 1) * qPochhammerInf (q ^ (n + 1)) q * qPochhammerInf (-q ^ (n + 2)) q ^ 2 *
            qPochhammer (q ^ 3) (q ^ 3) n) ≠
        (1 - q ^ 2) / qPochhammerInf q (q ^ 2) - qPochhammerInf (q ^ 3) (q ^ 3) := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  refine ⟨hq, ?_⟩
  rw [tsum_thmA'_1_a hq]
  intro heq
  have hp_odd : qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num [q]) (by norm_num [q])
  have hnum : qPochhammerInf (q ^ 2) (q ^ 2) = 1 - q ^ 2 := by
    have hdiv :
        qPochhammerInf (q ^ 2) (q ^ 2) / qPochhammerInf q (q ^ 2) =
          (1 - q ^ 2) / qPochhammerInf q (q ^ 2) := by
      linear_combination heq
    field_simp [hp_odd] at hdiv
    exact hdiv
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift (by norm_num [q] : ‖q ^ 2‖ < 1) (q ^ 2)
  rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring] at hshift
  have hq4_eq_one : qPochhammerInf (q ^ 4) (q ^ 2) = 1 := by
    have h1 : (1 - q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 2) = (1 - q ^ 2) * 1 := by
      rw [mul_one, ← hshift, hnum]
    exact mul_left_cancel₀ (by norm_num [q] : 1 - q ^ 2 ≠ 0) h1
  have hreal : ((qPochhammerInf (1 / 16 : ℝ) (1 / 4) : ℝ) : ℂ) = qPochhammerInf (q ^ 4) (q ^ 2) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  rw [← hreal, ← Complex.ofReal_one] at hq4_eq_one
  have hlt : qPochhammerInf (1 / 16 : ℝ) (1 / 4) < 1 :=
    (real_qPochhammerInf_pos_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  linarith [Complex.ofReal_injective hq4_eq_one]

/-- Counterexample at $q = 1 / 2 \in \mathbb{C}$ to the printed statement of `\label{thm A'-2}`(b)
(`main.tex:301--303`), where the second term omits the cube exponent on `(-q; q)_\infty`. -/
theorem thmA'_2_b_counterexample :
    let q : ℂ := 1 / 2
    ‖q‖ < 1 ∧
      (∑' n : ℕ,
          q ^ (n + 1) /
            (qPochhammerInf (-q ^ (n + 2)) q * qPochhammerInf (-q ^ (n + 1)) q ^ 2 *
              qPochhammer (-q ^ 3) (q ^ 3) (n + 1))) ≠
        (1 / 3) * (1 / qPochhammerInf (-q ^ 3) (q ^ 3) - 1 / qPochhammerInf (-q) q) := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  refine ⟨hq, ?_⟩
  rw [tsum_thmA'_2_b hq]
  intro heq
  have hne : qPochhammerInf (-q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [q])
  have hsq : qPochhammerInf (-q) q ^ 2 = 1 := by
    have hinv : 1 / qPochhammerInf (-q) q ^ 3 = 1 / qPochhammerInf (-q) q := by
      linear_combination -3 * heq
    field_simp [hne] at hinv
    exact hinv.symm
  have hreal : ((qPochhammerInf (-1 / 2 : ℝ) (1 / 2) : ℝ) : ℂ) = qPochhammerInf (-q) q :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have hgt : (1 : ℝ) < qPochhammerInf (-1 / 2 : ℝ) (1 / 2) :=
    real_qPochhammerInf_neg_gt_one (by norm_num) (by norm_num) (by norm_num)
  have hgt2 : (1 : ℝ) < qPochhammerInf (-1 / 2 : ℝ) (1 / 2) ^ 2 := one_lt_pow₀ hgt (by norm_num)
  rw [← hreal, ← Complex.ofReal_pow, ← Complex.ofReal_one] at hsq
  linarith [Complex.ofReal_injective hsq]

/-- Counterexample at $q = 1 / 2 \in \mathbb{C}$ to the printed statement of `\label{thm DS-4}`(a)
(`main.tex:442--446`), where the middle right-hand term carries the wrong sign and denominator
`1 + q^3` instead of `1 - q^3`. -/
theorem thmDS_4_a_counterexample :
    let q : ℂ := 1 / 2
    (‖q‖ < 1 ∧ q ≠ 0) ∧
      (∑' p : ℕ × ℕ,
          q ^ (4 * (p.1 + 1) + 2 * p.2) *
            (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
              qPochhammer (q ^ 6) (q ^ 6) (p.1 + p.2)) /
            (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
              qPochhammer (q ^ 2) (q ^ 2) (p.1 + p.2) *
              qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) *
              qPochhammer q (q ^ 2) (p.1 + 1 + p.2))) ≠
        (1 / 3) * (qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 3) +
          q * qPochhammerInf (q ^ 6) (q ^ 6) /
            ((1 + q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) -
          (1 - q) ^ 2 / (3 * (1 + q + q ^ 2)) := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq0 : q ≠ 0 := by norm_num [q]
  refine ⟨⟨hq, hq0⟩, ?_⟩
  rw [tsum_baseQ2_double_a hq hq0]
  intro heq
  have hp2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num [q]) (by norm_num [q])
  have hp3 : qPochhammerInf (q ^ 3) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num [q]) (by norm_num [q])
  have hp6 : qPochhammerInf (q ^ 6) (q ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num [q]) (by norm_num [q])
  have hp1 : 1 + q ^ 3 ≠ 0 := by norm_num [q]
  have hm1 : 1 - q ^ 3 ≠ 0 := by norm_num [q]
  have hm6 : 1 - q ^ 6 ≠ 0 := by norm_num [q]
  have hdiff :
      2 * q * qPochhammerInf (q ^ 6) (q ^ 6) /
        ((1 - q ^ 6) * qPochhammerInf (q ^ 2) (q ^ 2) *
          qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) = 0 := by
    have hsum :
        q * qPochhammerInf (q ^ 6) (q ^ 6) /
            ((1 + q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) +
          q * qPochhammerInf (q ^ 6) (q ^ 6) /
            ((1 - q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 2) *
              qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) = 0 := by
      linear_combination -heq
    have hcomb :
        q * qPochhammerInf (q ^ 6) (q ^ 6) /
            ((1 + q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) +
          q * qPochhammerInf (q ^ 6) (q ^ 6) /
            ((1 - q ^ 3) * qPochhammerInf (q ^ 2) (q ^ 2) *
              qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) =
          2 * q * qPochhammerInf (q ^ 6) (q ^ 6) /
            ((1 - q ^ 6) * qPochhammerInf (q ^ 2) (q ^ 2) *
              qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) := by
      rw [show (1 - q ^ 6) = (1 + q ^ 3) * (1 - q ^ 3) by ring]
      field_simp [hp1, hm1, hp2, hp3]
      ring
    rwa [← hcomb]
  have hne :
      2 * q * qPochhammerInf (q ^ 6) (q ^ 6) /
        ((1 - q ^ 6) * qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hq0) hp6)
      (mul_ne_zero (mul_ne_zero hm6 hp2) (pow_ne_zero 2 hp3))
  exact hne hdiff

/-- Counterexample at $q = 1 / 2 \in \mathbb{C}$ to the printed statement of `\label{thm DS-4}`(b)
(`main.tex:447--451`), where the first denominator prints `(-q^2; q^2)_\infty` instead of
`(q^2; q^2)_\infty`. -/
theorem thmDS_4_b_counterexample :
    let q : ℂ := 1 / 2
    (‖q‖ < 1 ∧ q ≠ 0) ∧
      (∑' p : ℕ × ℕ,
          q ^ (4 * (p.1 + 1) + 2 * p.2) *
            (qPochhammer q (q ^ 2) (p.1 + 1) * qPochhammer q⁻¹ (q ^ 2) (p.1 + 1) *
              qPochhammer (-q ^ 6) (q ^ 6) (p.1 + p.2)) /
            (qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
              qPochhammer (-q ^ 2) (q ^ 2) (p.1 + p.2) *
              qPochhammer (q ^ 3) (q ^ 2) (p.1 + 1 + p.2) *
              qPochhammer q (q ^ 2) (p.1 + 1 + p.2))) ≠
        qPochhammerInf (-q ^ 6) (q ^ 6) /
            (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 4)) -
          q * qPochhammerInf (-q ^ 6) (q ^ 6) /
            ((1 - q + q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) *
              qPochhammerInf (q ^ 3) (q ^ 2) * qPochhammerInf q (q ^ 2)) -
          (1 - q) ^ 2 / (1 - q + q ^ 2) := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq0 : q ≠ 0 := by norm_num [q]
  refine ⟨⟨hq, hq0⟩, ?_⟩
  rw [tsum_baseQ2_double_b hq hq0]
  intro heq
  have hp2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num [q]) (by norm_num [q])
  have hpn2 : qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num [q]) (by norm_num [q])
  have hp4 : qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num [q]) (by norm_num [q])
  have hpn6 : qPochhammerInf (-q ^ 6) (q ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num [q]) (by norm_num [q])
  have hfirst :
      qPochhammerInf (-q ^ 6) (q ^ 6) /
          (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 4)) =
        qPochhammerInf (-q ^ 6) (q ^ 6) /
          (qPochhammerInf (-q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 4) (q ^ 4)) := by
    linear_combination heq
  have heq_p2 : qPochhammerInf (-q ^ 2) (q ^ 2) = qPochhammerInf (q ^ 2) (q ^ 2) := by
    field_simp [hpn6, hp2, hpn2, hp4] at hfirst
    exact hfirst
  have hr1 : ((qPochhammerInf (-1 / 4 : ℝ) (1 / 4) : ℝ) : ℂ) = qPochhammerInf (-q ^ 2) (q ^ 2) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have hr2 : ((qPochhammerInf (1 / 4 : ℝ) (1 / 4) : ℝ) : ℂ) = qPochhammerInf (q ^ 2) (q ^ 2) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  rw [← hr1, ← hr2] at heq_p2
  have hgt : (1 : ℝ) < qPochhammerInf (-1 / 4 : ℝ) (1 / 4) :=
    real_qPochhammerInf_neg_gt_one (by norm_num) (by norm_num) (by norm_num)
  have hlt : qPochhammerInf (1 / 4 : ℝ) (1 / 4) < 1 :=
    (real_qPochhammerInf_pos_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  linarith [Complex.ofReal_injective heq_p2]

/-- Counterexample at $q = 1 / 2 \in \mathbb{C}$ to the printed statement of `\label{thm DS-4}`(d)
(`main.tex:457--461`) after restoring `\fr` in the second term of `main.tex:460`: even with `\fr`
restored, the printed first term `(1/3)(q^6; q^6)_\infty / (q^2; q^2)_\infty^3` differs from the
true first term `(1/3)(q, q^3; q^2)_\infty / (q^2; q^2)_\infty^2` and refutes the identity. -/
theorem thmDS_4_d_counterexample :
    let q : ℂ := 1 / 2
    (‖q‖ < 1 ∧ q ≠ 0) ∧
      (∑' p : ℕ × ℕ,
          q ^ (4 * (p.1 + 1) + 2 * p.2) *
            (qPochhammer (q ^ 6) (q ^ 6) p.1 * qPochhammer q (q ^ 2) (p.1 + 1 + p.2) *
              qPochhammer q⁻¹ (q ^ 2) (p.1 + 1 + p.2) *
              qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1 + p.2)) /
            (qPochhammer (q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
              qPochhammer (q ^ 6) (q ^ 6) (p.1 + 1 + p.2))) ≠
        (1 / 3) * (qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 3) +
          (1 / 3) * (q * qPochhammerInf q q * qPochhammerInf q⁻¹ (q ^ 2)) /
            ((1 + q + q ^ 2) * qPochhammerInf (q ^ 6) (q ^ 6)) -
          q / (1 + q + q ^ 2) := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq0 : q ≠ 0 := by norm_num [q]
  refine ⟨⟨hq, hq0⟩, ?_⟩
  rw [tsum_baseQ2_double_d hq hq0]
  intro heq
  have hp2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num [q]) (by norm_num [q])
  have hp6 : qPochhammerInf (q ^ 6) (q ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num [q]) (by norm_num [q])
  have hcube :
      qPochhammerInf (q ^ 2) (q ^ 2) =
        qPochhammerInf (q ^ 2) (q ^ 6) * qPochhammerInf (q ^ 4) (q ^ 6) *
          qPochhammerInf (q ^ 6) (q ^ 6) := by
    have hc := QCalculus.qPochhammerInf_eq_mul_cube (q ^ 2) (by norm_num [q] : ‖q ^ 2‖ < 1)
    rwa [show (q ^ 2) ^ 3 = q ^ 6 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring,
      show q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 by ring] at hc
  have hfirst :
      qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) /
          qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 =
        qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 := by
    linear_combination 3 * heq
  have hrel :
      qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) *
          (qPochhammerInf (q ^ 2) (q ^ 6) * qPochhammerInf (q ^ 4) (q ^ 6)) = 1 := by
    have hmul :
        qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2) =
          qPochhammerInf (q ^ 6) (q ^ 6) := by
      field_simp [hp2] at hfirst
      exact hfirst
    rw [hcube] at hmul
    have hmul' :
        qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) *
            (qPochhammerInf (q ^ 2) (q ^ 6) * qPochhammerInf (q ^ 4) (q ^ 6)) *
            qPochhammerInf (q ^ 6) (q ^ 6) =
          1 * qPochhammerInf (q ^ 6) (q ^ 6) := by
      linear_combination hmul
    exact mul_right_cancel₀ hp6 hmul'
  have hr1 : ((qPochhammerInf (1 / 2 : ℝ) (1 / 4) : ℝ) : ℂ) = qPochhammerInf q (q ^ 2) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have hr2 : ((qPochhammerInf (1 / 8 : ℝ) (1 / 4) : ℝ) : ℂ) = qPochhammerInf (q ^ 3) (q ^ 2) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have hr3 : ((qPochhammerInf (1 / 4 : ℝ) (1 / 64) : ℝ) : ℂ) = qPochhammerInf (q ^ 2) (q ^ 6) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have hr4 :
      ((qPochhammerInf (1 / 16 : ℝ) (1 / 64) : ℝ) : ℂ) = qPochhammerInf (q ^ 4) (q ^ 6) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  rw [← hr1, ← hr2, ← hr3, ← hr4] at hrel
  have hreal_rel :
      qPochhammerInf (1 / 2 : ℝ) (1 / 4) * qPochhammerInf (1 / 8 : ℝ) (1 / 4) *
          (qPochhammerInf (1 / 4 : ℝ) (1 / 64) * qPochhammerInf (1 / 16 : ℝ) (1 / 64)) = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact hrel
  obtain ⟨hp1_pos, hp1_lt⟩ := real_qPochhammerInf_pos_lt_one
    (a := 1 / 2) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hp2_pos, hp2_lt⟩ := real_qPochhammerInf_pos_lt_one
    (a := 1 / 8) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hp3_pos, hp3_lt⟩ := real_qPochhammerInf_pos_lt_one
    (a := 1 / 4) (r := 1 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hp4_pos, hp4_lt⟩ := real_qPochhammerInf_pos_lt_one
    (a := 1 / 16) (r := 1 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hprod1 : qPochhammerInf (1 / 2 : ℝ) (1 / 4) * qPochhammerInf (1 / 8 : ℝ) (1 / 4) < 1 :=
    (mul_le_of_le_one_left hp2_pos.le hp1_lt.le).trans_lt hp2_lt
  have hprod2 :
      qPochhammerInf (1 / 4 : ℝ) (1 / 64) * qPochhammerInf (1 / 16 : ℝ) (1 / 64) < 1 :=
    (mul_le_of_le_one_left hp4_pos.le hp3_lt.le).trans_lt hp4_lt
  have hprod_lt :
      qPochhammerInf (1 / 2 : ℝ) (1 / 4) * qPochhammerInf (1 / 8 : ℝ) (1 / 4) *
          (qPochhammerInf (1 / 4 : ℝ) (1 / 64) * qPochhammerInf (1 / 16 : ℝ) (1 / 64)) < 1 :=
    (mul_le_of_le_one_left (mul_pos hp3_pos hp4_pos).le hprod1.le).trans_lt hprod2
  exact hprod_lt.ne hreal_rel

/-- Counterexample at $q = 1 / 2 \in \mathbb{C}$ to the literal compiled right-hand side of
`\label{thm DS-4}`(d) (`main.tex:457--461`), where `main.tex:460` prints
`(1/3)(q^6; q^6)_\infty / (q^2; q^2)_\infty^3` in the first term and omits `\fr` before
`{q(q; q)_\infty(q^{-1}; q^2)_\infty}{(1 + q + q^2)(q^6; q^6)_\infty}` so that the second term
renders as a product. -/
theorem thmDS_4_d_literal_product_counterexample :
    let q : ℂ := 1 / 2
    (‖q‖ < 1 ∧ q ≠ 0) ∧
      (∑' p : ℕ × ℕ,
          q ^ (4 * (p.1 + 1) + 2 * p.2) *
            (qPochhammer (q ^ 6) (q ^ 6) p.1 * qPochhammer q (q ^ 2) (p.1 + 1 + p.2) *
              qPochhammer q⁻¹ (q ^ 2) (p.1 + 1 + p.2) *
              qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1 + p.2)) /
            (qPochhammer (q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) (p.1 + 1) ^ 2 *
              qPochhammer (q ^ 6) (q ^ 6) (p.1 + 1 + p.2))) ≠
        (1 / 3) * (qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 3) +
          (1 / 3) * (q * qPochhammerInf q q * qPochhammerInf q⁻¹ (q ^ 2)) *
            ((1 + q + q ^ 2) * qPochhammerInf (q ^ 6) (q ^ 6)) -
          q / (1 + q + q ^ 2) := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq0 : q ≠ 0 := by norm_num [q]
  refine ⟨⟨hq, hq0⟩, ?_⟩
  rw [tsum_baseQ2_double_d hq hq0]
  intro heq
  have h3 :
      qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 3) (q ^ 2) /
          qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 +
        q * qPochhammerInf q q * qPochhammerInf q⁻¹ (q ^ 2) /
          ((1 + q + q ^ 2) * qPochhammerInf (q ^ 6) (q ^ 6)) =
      qPochhammerInf (q ^ 6) (q ^ 6) / qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 +
        q * qPochhammerInf q q * qPochhammerInf q⁻¹ (q ^ 2) *
          ((1 + q + q ^ 2) * qPochhammerInf (q ^ 6) (q ^ 6)) := by
    linear_combination 3 * heq
  obtain ⟨hP1_pos, _, hP1_le⟩ := real_qPochhammerInf_bounds
    (a := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hP2_pos, hP2_ge, hP2_le⟩ := real_qPochhammerInf_bounds
    (a := 1 / 4) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hP6_pos, hP6_ge, hP6_le⟩ := real_qPochhammerInf_bounds
    (a := 1 / 64) (r := 1 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hPo1_pos, _, hPo1_le⟩ := real_qPochhammerInf_bounds
    (a := 1 / 2) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hPo3_pos, _, hPo3_le⟩ := real_qPochhammerInf_bounds
    (a := 1 / 8) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set P1 : ℝ := qPochhammerInf (1 / 2) (1 / 2)
  set P2 : ℝ := qPochhammerInf (1 / 4) (1 / 4)
  set P6 : ℝ := qPochhammerInf (1 / 64) (1 / 64)
  set Po1 : ℝ := qPochhammerInf (1 / 2) (1 / 4)
  set Po3 : ℝ := qPochhammerInf (1 / 8) (1 / 4)
  set Pinv : ℝ := qPochhammerInf 2 (1 / 4)
  have cP1 : (P1 : ℂ) = qPochhammerInf q q :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have cP2 : (P2 : ℂ) = qPochhammerInf (q ^ 2) (q ^ 2) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have cP6 : (P6 : ℂ) = qPochhammerInf (q ^ 6) (q ^ 6) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have cPo1 : (Po1 : ℂ) = qPochhammerInf q (q ^ 2) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have cPo3 : (Po3 : ℂ) = qPochhammerInf (q ^ 3) (q ^ 2) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have cPinv : (Pinv : ℂ) = qPochhammerInf q⁻¹ (q ^ 2) :=
    qPochhammerInf_ofReal_eq (by norm_num) (by norm_num [q]) (by norm_num [q])
  have hC_val : 1 + q + q ^ 2 = 7 / 4 := by norm_num [q]
  have hq_val : q = 1 / 2 := rfl
  rw [← cP1, ← cP2, ← cP6, ← cPo1, ← cPo3, ← cPinv, hC_val, hq_val] at h3
  have hreal :
      Po1 * Po3 / P2 ^ 2 + (1 / 2) * P1 * Pinv / ((7 / 4) * P6) =
        P6 / P2 ^ 3 + (1 / 2) * P1 * Pinv * ((7 / 4) * P6) := by
    apply Complex.ofReal_injective
    push_cast
    exact h3
  have hPinv : Pinv = -Po1 := by
    have hs := TauCeti.qPochhammerInf_eq_mul_shift (q := (1 / 4 : ℝ)) (by norm_num) (2 : ℝ)
    rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at hs
    change Pinv = (1 - 2) * Po1 at hs
    linarith
  have h_lhs1 : Po1 * Po3 / P2 ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hP2_pos 2)]
    nlinarith
  have h_lhs2 : 0 ≤ (1 / 2) * P1 * Po1 / ((7 / 4) * P6) := by positivity
  have h_rhs1 : 2 < P6 / P2 ^ 3 := by
    rw [lt_div_iff₀ (pow_pos hP2_pos 3)]
    have hP2_cube : P2 ^ 3 ≤ (3 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hP2_pos.le (by linarith) 3
    linarith
  have h_rhs2 : (1 / 2) * P1 * Po1 * ((7 / 4) * P6) ≤ 7 / 32 := by
    have h12 : P1 * Po1 ≤ 1 / 4 := by nlinarith
    nlinarith
  rw [hPinv, mul_neg, neg_div, neg_mul] at hreal
  linarith

end Counterexamples

end Papers.arxiv_2502_01875
