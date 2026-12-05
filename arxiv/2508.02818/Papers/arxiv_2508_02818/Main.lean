module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan, Laura Holmes, Michael Liu,
   Jose Villarreal, "Numbers with Four Close Factorizations", arXiv:2508.02818,
   https://arxiv.org/abs/2508.02818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02818.Asymptotics
public import Papers.arxiv_2508_02818.ExtremalFamily
public import Papers.arxiv_2508_02818.ThreeFactorizations
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic

/-!
# Main Theorem on Numbers with Four Close Factorizations

Global and asymptotic upper bounds for the closeness ratio $R_4 = A / a_2^3$ (in $0$-based indexing)
of integers $n$ admitting four close factorizations, optimality of the limiting constant
`optimalRatioConst` $= (6 + \sqrt{6}) / (9 (2 + \sqrt{6})^2)$ and of the $O(n^{-1/3})$ error
rate via the extremal Pell family, and explicit counterexamples on `CloseFactorizations 4`
witnessing two auxiliary proof/table slips in the source manuscript.

## Main declarations

- `Papers.arxiv_2508_02818.thm1_global`: global upper bound
  $R_4 \le \mathrm{optimalRatioConst} + c / n^{1/3}$ for all integers admitting four close
  factorizations.
- `Papers.arxiv_2508_02818.thm1`: asymptotic upper bound
  $R_4 \le \mathrm{optimalRatioConst} + c / n^{1/3}$ for all sufficiently large $n$ admitting four
  close factorizations.
- `Papers.arxiv_2508_02818.thm1_isBigO`: filter-asymptotic formulation with
  $f = O(n^{-1/3})$ along `Filter.atTop`.
- `Papers.arxiv_2508_02818.thm1_C_bound`: global $C$-bound
  $A \le \mathrm{optimalRatioConst} \cdot C^3 + c C$ from the abstract.
- `Papers.arxiv_2508_02818.optimalRatioConst_approx`: verified numerical bracket
  $4742 / 100000 < \mathrm{optimalRatioConst} < 4743 / 100000$.
- `Papers.arxiv_2508_02818.thm1_best_possible`: sharpness of `optimalRatioConst`, showing
  arbitrarily large $n$ achieve $R_4 > \mathrm{optimalRatioConst} - \varepsilon$.
- `Papers.arxiv_2508_02818.thm1_rate_best_possible`: sharpness of the $O(n^{-1/3})$ error
  rate along the extremal Pell family $(n_i)_{i \ge 1}$.
- `Papers.arxiv_2508_02818.lem8_nonvacuous`: concrete four-close-factorization instance with
  equal skews $D_{31} = D_{32} = 68$ witnessing joint-hypothesis non-vacuity of `lem8`.
- `Papers.arxiv_2508_02818.lem7_proof_step_counterexample`: concrete four-close-factorization
  instance with $(D_{21}, D_{31}, D_{32}) = (3, 5, 4)$ where $4 a_2 = 5 a_1$ (in $0$-based
  indexing), refuting the intermediate step $a_3 < \frac{5}{4} a_2$ in the source proof of
  `\label{lem7}` while $R_4 = 160 / 8000 = 1 / 50 \le 4 / 100$ still holds.
- `Papers.arxiv_2508_02818.table_header_ineq_counterexample`: concrete four-close-factorization
  instance with $(D_{21}, D_{31}, D_{32}) = (2, 3, 2)$ and $(d_a, d_b, k, m) = (2, 1, 3, 2)$
  where $k = 3 \not> \frac{2}{1} \cdot 2 = \frac{d_a}{d_b} m$, witnessing the column-header
  typographical slip in Tables 6--16 (which instead use the proved inequality
  $k > \frac{d_b}{d_a} m$).

## Source correspondence

- `4CloseFactors.tex` (`arXiv:2508.02818v1`):
  - Abstract, Section 1, & Section 9 (`\label{thm1}`, lines 52, 94--100, and 958--1049):
    `thm1_global`, `thm1`, `thm1_isBigO`, `thm1_C_bound`, `optimalRatioConst_approx`,
    `thm1_best_possible`, `thm1_rate_best_possible`.
  - Section 2 (`\label{lem7}`, line 241; `\label{lem8}`, lines 253--264):
    `lem7_proof_step_counterexample`, `lem8_nonvacuous`.
  - Section 4 (`\label{km-ineq-g}`, line 490) and Sections 5--7 (Tables 6--16):
    `table_header_ineq_counterexample`.

## Formalization notes

1. In `4CloseFactors.tex`, the prose proof of `\label{lem7}`
   (line 241) writes $D_{21} a_1 + 4 a_3 = 5 a_2$ (in $1$-based indexing) instead of
   $D_{21} a_3 + 4 a_1 = 5 a_2$ from `\label{lem3}`, and deduces $a_3 < \frac{5}{4} a_2$; when
   $(D_{21}, D_{31}, D_{32}) = (3, 5, 4)$ and $a_3 = 4 a_1$, one has $4 a_3 = 5 a_2$
   (`lem7_proof_step_counterexample`), though the stated bound $R_4 \le 4 / 100$ remains true.
2. In Sections 5--7 (Tables 6--16), the second column header prints $k > \frac{d_a}{d_b} m$ as a
   typographical slip for the proved inequality $k > \frac{d_b}{d_a} m$ (`\label{km-ineq-g}`,
   line 490), while the table entries themselves follow $k > \frac{d_b}{d_a} m$
   (`table_header_ineq_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2508_02818

private lemma one_div_twentyFour_le_optimalRatioConst :
    (1 : ℝ) / 24 ≤ optimalRatioConst := by
  rw [optimalRatioConst_def]
  set s : ℝ := Real.sqrt 6
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs_lt : s < 3 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num)
  have hden_pos : 0 < 9 * (2 + s) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 24) hden_pos]
  have hdiff : (6 + s) * 24 - 1 * (9 * (2 + s) ^ 2) = 54 - 12 * s := by
    linear_combination -9 * hs_sq
  linarith

private lemma inv_alpha1_sq_le_of_skew_le_five {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h21 : skew (k := 4) a b 1 0 ≤ 5)
    (h31 : skew (k := 4) a b 2 0 ≤ 5)
    (h32 : skew (k := 4) a b 2 1 ≤ 5) :
    1 / (alpha1 a : ℝ) ^ 2 ≤ 1148 ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr h.one_le_n
  have ha1_pos : (0 : ℝ) < alpha1 a := Int.cast_pos.mpr (one_le_alpha1 h)
  have h1148_pos : (0 : ℝ) < 1148 * (alpha1 a : ℝ) := by positivity
  have hn_lt : (n : ℝ) < (1148 * (alpha1 a : ℝ)) ^ 6 := n_lt_of_skew_le_five h h21 h31 h32
  have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((1148 * (alpha1 a : ℝ)) ^ 6) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hn_pos.le hn_lt.le (by norm_num)
  have hrpow_eq :
      ((1148 * (alpha1 a : ℝ)) ^ 6) ^ ((1 : ℝ) / 3) = 1148 ^ 2 * (alpha1 a : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (1148 * (alpha1 a : ℝ)) 6, ← Real.rpow_mul h1148_pos.le]
    norm_num
    ring
  have hn_rpow_le : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 1148 ^ 2 * (alpha1 a : ℝ) ^ 2 :=
    hrpow_le.trans_eq hrpow_eq
  have hn_rpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have ha1_sq_pos : (0 : ℝ) < (alpha1 a : ℝ) ^ 2 := sq_pos_of_pos ha1_pos
  rw [div_le_div_iff₀ ha1_sq_pos hn_rpow_pos]
  linarith

/-! ### Main theorem and optimality for four close factorizations -/

/-- Global upper bound on the closeness ratio for four close factorizations: there exists $c > 0$
such that every tuple satisfying `CloseFactorizations 4 n A B a b C` obeys
$R_4 \le \mathrm{optimalRatioConst} + c / n^{1/3}$. -/
theorem thm1_global :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n A B : ℤ) (a b : Fin 3 → ℤ) (C : ℝ),
        CloseFactorizations 4 n A B a b C →
        ratioFour A a ≤ optimalRatioConst + c / (n : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨C₀, hC₀_pos, hlem14⟩ := lem14
  refine ⟨1148 ^ 2 * C₀, by positivity, fun n A B a b C h ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Int.cast_pos.mpr h.one_le_n
  have hn_rpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have herr_pos : 0 < 1148 ^ 2 * C₀ / (n : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  by_cases hgt5 :
      5 < skew (k := 4) a b 1 0 ∨ 5 < skew (k := 4) a b 2 0 ∨
        5 < skew (k := 4) a b 2 1
  · have hr := ratioFour_le_of_skew_gt_five h hgt5
    linarith [one_div_twentyFour_le_optimalRatioConst]
  · push Not at hgt5
    rcases hgt5 with ⟨h21_le, h31_le, h32_le⟩
    by_cases h54 : skew (k := 4) a b 2 0 = 5 ∧ skew (k := 4) a b 2 1 = 4
    · have hr := lem7 h h54.1 h54.2
      linarith [one_div_twentyFour_le_optimalRatioConst]
    · by_cases heq : skew (k := 4) a b 2 0 = skew (k := 4) a b 2 1
      · have hr := ratioFour_le_of_skew_eq h heq
        linarith [one_div_twentyFour_le_optimalRatioConst]
      · have hp :
            (skew (k := 4) a b 1 0, skew (k := 4) a b 2 0, skew (k := 4) a b 2 1,
              da a, db b, pellK a b, pellM a b) ∈ solvablePellParams :=
          pell_params_mem_solvable
            (skew (k := 4) a b 1 0) (skew (k := 4) a b 2 0) (skew (k := 4) a b 2 1)
            (da a) (db b) (pellK a b) (pellM a b)
            (skew_pos h (by decide : (0 : Fin 3) < 1))
            (lem4 h) h31_le
            (skew_pos h (by decide : (1 : Fin 3) < 2))
            h32_le (lem5 h) heq h54
            (one_le_da h) (one_le_db h) (da_mul_db_dvd_D21 h)
            (one_le_pellK h) (one_le_pellM h)
            (D21_mul_pellK_mul_pellM h) (pellM_mul_db_lt_pellK_mul_da h)
            ⟨beta1 b, alpha1 a, pell_eq h⟩
        have hlim :
            limitRatioFour (skew (k := 4) a b 1 0) (skew (k := 4) a b 2 0)
              (skew (k := 4) a b 2 1) (da a) (db b) (pellK a b) (pellM a b) ≤
              optimalRatioConst :=
          limitRatioFour_le_optimal _ hp
        have hasymp := hlem14 n A B a b C h h21_le h31_le h32_le
        rw [abs_sub_le_iff] at hasymp
        have hinv := inv_alpha1_sq_le_of_skew_le_five h h21_le h31_le h32_le
        have hC₀_mul :
            C₀ / (alpha1 a : ℝ) ^ 2 ≤ 1148 ^ 2 * C₀ / (n : ℝ) ^ ((1 : ℝ) / 3) := by
          calc
            C₀ / (alpha1 a : ℝ) ^ 2
              = C₀ * (1 / (alpha1 a : ℝ) ^ 2) := by ring
            _ ≤ C₀ * (1148 ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 3)) :=
                mul_le_mul_of_nonneg_left hinv hC₀_pos.le
            _ = 1148 ^ 2 * C₀ / (n : ℝ) ^ ((1 : ℝ) / 3) := by ring
        linarith [hasymp.1, hlim, hC₀_mul]

/-- Asymptotic upper bound on the closeness ratio for four close factorizations: there exist
$c > 0$ and $N_0 \in \mathbb{Z}$ such that for all $n \ge N_0$ admitting four close factorizations,
$R_4 \le \mathrm{optimalRatioConst} + c / n^{1/3}$. -/
theorem thm1 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℤ,
      ∀ (n A B : ℤ) (a b : Fin 3 → ℤ) (C : ℝ),
        N₀ ≤ n → CloseFactorizations 4 n A B a b C →
        ratioFour A a ≤ optimalRatioConst + c / (n : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨c, hc, hglobal⟩ := thm1_global
  exact ⟨c, hc, 1, fun n A B a b C _ h ↦ hglobal n A B a b C h⟩

/-- Big-$O$ asymptotic upper bound on the closeness ratio for four close factorizations along
`Filter.atTop`. -/
theorem thm1_isBigO :
    ∃ f : ℤ → ℝ,
      (f =O[Filter.atTop] fun n : ℤ ↦ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) ∧
      ∀ᶠ n : ℤ in Filter.atTop,
        ∀ (A B : ℤ) (a b : Fin 3 → ℤ) (C : ℝ),
          CloseFactorizations 4 n A B a b C →
          ratioFour A a ≤ optimalRatioConst + f n := by
  obtain ⟨c, hc, hglobal⟩ := thm1_global
  refine ⟨fun n : ℤ ↦ c / (n : ℝ) ^ ((1 : ℝ) / 3), ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound c (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, div_eq_mul_one_div, abs_mul, abs_of_pos hc]
  · exact Filter.Eventually.of_forall fun n A B a b C h ↦ hglobal n A B a b C h

/-- Global closeness-parameter upper bound $A \le \mathrm{optimalRatioConst} \cdot C^3 + c C$
stated in the abstract for all four close factorizations. -/
theorem thm1_C_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n A B : ℤ) (a b : Fin 3 → ℤ) (C : ℝ),
        CloseFactorizations 4 n A B a b C →
        (A : ℝ) ≤ optimalRatioConst * C ^ 3 + c * C := by
  obtain ⟨C₀, hC₀_pos, hlem14⟩ := lem14
  refine ⟨1148 ^ 2 * C₀, by positivity, fun n A B a b C h ↦ ?_⟩
  have ha2_pos : (0 : ℝ) < a 2 := Int.cast_pos.mpr (h.one_le_a 2)
  have ha2_le_C : (a 2 : ℝ) ≤ C := h.a_le_C 2
  have hC_pos : 0 < C := lt_of_lt_of_le ha2_pos ha2_le_C
  have ha2_cube_pos : (0 : ℝ) < (a 2 : ℝ) ^ 3 := pow_pos ha2_pos 3
  have ha2_cube_le : (a 2 : ℝ) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ ha2_pos.le ha2_le_C 3
  have hopt_pos : 0 < optimalRatioConst := optimalRatioConst_pos
  have hopt_mul : optimalRatioConst * (a 2 : ℝ) ^ 3 ≤ optimalRatioConst * C ^ 3 :=
    mul_le_mul_of_nonneg_left ha2_cube_le hopt_pos.le
  have herr_pos : 0 < 1148 ^ 2 * C₀ * C := by positivity
  by_cases hgt5 :
      5 < skew (k := 4) a b 1 0 ∨ 5 < skew (k := 4) a b 2 0 ∨
        5 < skew (k := 4) a b 2 1
  · have hr := ratioFour_le_of_skew_gt_five h hgt5
    rw [ratioFour_def, div_le_iff₀ ha2_cube_pos] at hr
    have hA_le : (A : ℝ) ≤ optimalRatioConst * (a 2 : ℝ) ^ 3 := by
      nlinarith [one_div_twentyFour_le_optimalRatioConst]
    linarith
  · push Not at hgt5
    rcases hgt5 with ⟨h21_le, h31_le, h32_le⟩
    by_cases h54 : skew (k := 4) a b 2 0 = 5 ∧ skew (k := 4) a b 2 1 = 4
    · have hr := lem7 h h54.1 h54.2
      rw [ratioFour_def, div_le_iff₀ ha2_cube_pos] at hr
      have hA_le : (A : ℝ) ≤ optimalRatioConst * (a 2 : ℝ) ^ 3 := by
        nlinarith [one_div_twentyFour_le_optimalRatioConst]
      linarith
    · by_cases heq : skew (k := 4) a b 2 0 = skew (k := 4) a b 2 1
      · have hr := ratioFour_le_of_skew_eq h heq
        rw [ratioFour_def, div_le_iff₀ ha2_cube_pos] at hr
        have hA_le : (A : ℝ) ≤ optimalRatioConst * (a 2 : ℝ) ^ 3 := by
          nlinarith [one_div_twentyFour_le_optimalRatioConst]
        linarith
      · have hp :
            (skew (k := 4) a b 1 0, skew (k := 4) a b 2 0, skew (k := 4) a b 2 1,
              da a, db b, pellK a b, pellM a b) ∈ solvablePellParams :=
          pell_params_mem_solvable
            (skew (k := 4) a b 1 0) (skew (k := 4) a b 2 0) (skew (k := 4) a b 2 1)
            (da a) (db b) (pellK a b) (pellM a b)
            (skew_pos h (by decide : (0 : Fin 3) < 1))
            (lem4 h) h31_le
            (skew_pos h (by decide : (1 : Fin 3) < 2))
            h32_le (lem5 h) heq h54
            (one_le_da h) (one_le_db h) (da_mul_db_dvd_D21 h)
            (one_le_pellK h) (one_le_pellM h)
            (D21_mul_pellK_mul_pellM h) (pellM_mul_db_lt_pellK_mul_da h)
            ⟨beta1 b, alpha1 a, pell_eq h⟩
        have hlim := limitRatioFour_le_optimal _ hp
        have hasymp := hlem14 n A B a b C h h21_le h31_le h32_le
        rw [abs_sub_le_iff] at hasymp
        have hr_le : ratioFour A a ≤ optimalRatioConst + C₀ / (alpha1 a : ℝ) ^ 2 := by
          linarith [hasymp.1, hlim]
        rw [ratioFour_def, div_le_iff₀ ha2_cube_pos] at hr_le
        have ha1_pos : (0 : ℝ) < alpha1 a := Int.cast_pos.mpr (one_le_alpha1 h)
        have ha2_le_alpha : (a 2 : ℝ) ≤ 1148 * (alpha1 a : ℝ) := by
          exact_mod_cast a2_le_of_skew_le_five h h21_le h31_le h32_le
        have ha2_sq_le : (a 2 : ℝ) ^ 2 ≤ 1148 ^ 2 * (alpha1 a : ℝ) ^ 2 := by
          nlinarith
        have hfrac_le : (a 2 : ℝ) ^ 3 / (alpha1 a : ℝ) ^ 2 ≤ 1148 ^ 2 * C := by
          rw [div_le_iff₀ (sq_pos_of_pos ha1_pos)]
          calc
            (a 2 : ℝ) ^ 3 = (a 2 : ℝ) ^ 2 * (a 2 : ℝ) := by ring
            _ ≤ (1148 ^ 2 * (alpha1 a : ℝ) ^ 2) * C :=
                mul_le_mul ha2_sq_le ha2_le_C ha2_pos.le (by positivity)
            _ = 1148 ^ 2 * C * (alpha1 a : ℝ) ^ 2 := by ring
        have hC₀_mul :
            C₀ / (alpha1 a : ℝ) ^ 2 * (a 2 : ℝ) ^ 3 ≤ 1148 ^ 2 * C₀ * C := by
          calc
            C₀ / (alpha1 a : ℝ) ^ 2 * (a 2 : ℝ) ^ 3
              = C₀ * ((a 2 : ℝ) ^ 3 / (alpha1 a : ℝ) ^ 2) := by ring
            _ ≤ C₀ * (1148 ^ 2 * C) := mul_le_mul_of_nonneg_left hfrac_le hC₀_pos.le
            _ = 1148 ^ 2 * C₀ * C := by ring
        nlinarith

/-- Verified five-digit numerical bracket $0.04742 < \mathrm{optimalRatioConst} < 0.04743$. -/
theorem optimalRatioConst_approx :
    (4742 : ℝ) / 100000 < optimalRatioConst ∧ optimalRatioConst < 4743 / 100000 := by
  rw [optimalRatioConst_def]
  set s : ℝ := Real.sqrt 6
  have hs_lo : (244948 : ℝ) / 100000 < s :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs_hi : s < 244949 / 100000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs_pos : 0 < s := by linarith
  have hden_pos : 0 < 9 * (2 + s) ^ 2 := by positivity
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    nlinarith
  · rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    nlinarith

/-- Sharpness of `optimalRatioConst`: for every $\varepsilon > 0$ and $N_0 \in \mathbb{Z}$, there
exists $n \ge N_0$ admitting four close factorizations with
$R_4 > \mathrm{optimalRatioConst} - \varepsilon$. -/
theorem thm1_best_possible :
    ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℤ,
      ∃ (n A B : ℤ) (a b : Fin 3 → ℤ) (C : ℝ),
        N₀ ≤ n ∧ CloseFactorizations 4 n A B a b C ∧
          optimalRatioConst - ε < ratioFour A a :=
  exists_closeFactorizations_gt_sub

/-- Sharpness of the $O(n^{-1/3})$ error rate along the extremal Pell family $(n_i)_{i \ge 1}$. -/
theorem thm1_rate_best_possible :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
      ∀ i : ℕ, 1 ≤ i →
        c₁ / (extremalN i : ℝ) ^ ((1 : ℝ) / 3) ≤
          |ratioFour (extremalA i) (extremalASeq i) - optimalRatioConst| ∧
        |ratioFour (extremalA i) (extremalASeq i) - optimalRatioConst| ≤
          C₁ / (extremalN i : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hasymp⟩ := extremal_ratioFour_asymptotic
  refine ⟨c₁, C₁, hc₁, hC₁, fun i hi ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hasymp i hi
  have hn_pos : (0 : ℝ) < (extremalN i : ℝ) :=
    Int.cast_pos.mpr (extremal_closeFactorizations i hi).one_le_n
  have hrpow_pos : (0 : ℝ) < (extremalN i : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hn_pos _
  have hnonneg : 0 ≤ optimalRatioConst - ratioFour (extremalA i) (extremalASeq i) :=
    le_trans (div_nonneg hc₁.le hrpow_pos.le) hlo
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  exact ⟨hlo, hhi⟩

/-! ### Non-vacuity witness and auxiliary counterexamples on CloseFactorizations 4 -/

private lemma closeFactorizations_four_of_int {n A B c : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (hc : (c : ℝ) = C)
    (hB : 1 ≤ B := by decide) (hBA : B ≤ A := by decide)
    (ha : ∀ i : Fin 3, 1 ≤ a i ∧ a i ≤ c := by decide)
    (ha_mono : StrictMono a := by decide)
    (hb : ∀ i : Fin 3, 1 ≤ b i ∧ b i ≤ c := by decide)
    (hb_mono : StrictMono b := by decide)
    (hn : n = A * B := by decide)
    (hshift : ∀ i : Fin 3, n = (A + a i) * (B - b i) := by decide) :
    CloseFactorizations 4 n A B a b C := by
  subst hc
  exact ⟨hB, hBA, fun i ↦ ⟨(ha i).1, Int.cast_le.mpr (ha i).2⟩, ha_mono,
    fun i ↦ ⟨(hb i).1, Int.cast_le.mpr (hb i).2⟩, hb_mono, hn, hshift⟩

/-- Non-vacuity witness for `lem8`: the four close factorizations
$159600 = 532 \cdot 300 = 560 \cdot 285 = 570 \cdot 280 = 600 \cdot 266$ satisfy
$D_{31} = D_{32} = 68$. -/
theorem lem8_nonvacuous :
    CloseFactorizations 4 159600 532 300 ![28, 38, 68] ![15, 20, 34] 68 ∧
      skew (k := 4) ![28, 38, 68] ![15, 20, 34] 2 0 =
        skew (k := 4) ![28, 38, 68] ![15, 20, 34] 2 1 :=
  ⟨closeFactorizations_four_of_int (c := 68) (by norm_num), by decide⟩

/-- Counterexample witnessing that when $(D_{21}, D_{31}, D_{32}) = (3, 5, 4)$ and $a_2 = 4 a_0$
(in $0$-based indexing), one has $4 a_2 = 5 a_1$, refuting the intermediate step
$a_3 < \frac{5}{4} a_2$ in the source proof while preserving $R_4 \le 4 / 100$. -/
theorem lem7_proof_step_counterexample :
    CloseFactorizations 4 15840 160 99 ![5, 16, 20] ![3, 9, 11] 20 ∧
      skew (k := 4) ![5, 16, 20] ![3, 9, 11] 2 0 = 5 ∧
      skew (k := 4) ![5, 16, 20] ![3, 9, 11] 2 1 = 4 ∧
      ¬ (4 * (20 : ℤ) < 5 * 16) :=
  ⟨closeFactorizations_four_of_int (c := 20) (by norm_num),
    by decide, by decide, by decide⟩

/-- Counterexample witnessing that for $(D_{21}, D_{31}, D_{32}) = (2, 3, 2)$ and
$(d_a, d_b, k, m) = (2, 1, 3, 2)$, one has $k = 3 \not> \frac{2}{1} \cdot 2 = \frac{d_a}{d_b} m$,
confirming that the table headers printing $k > \frac{d_a}{d_b} m$ are a typographical slip for
$k > \frac{d_b}{d_a} m$. -/
theorem table_header_ineq_counterexample :
    CloseFactorizations 4 6846840 3420 2002 ![12, 38, 45] ![7, 22, 26] 45 ∧
      da ![12, 38, 45] = 2 ∧
      db ![7, 22, 26] = 1 ∧
      pellK ![12, 38, 45] ![7, 22, 26] = 3 ∧
      pellM ![12, 38, 45] ![7, 22, 26] = 2 ∧
      ¬ ((pellK ![12, 38, 45] ![7, 22, 26] : ℝ) >
        ((da ![12, 38, 45] : ℝ) / (db ![7, 22, 26] : ℝ)) *
          (pellM ![12, 38, 45] ![7, 22, 26] : ℝ)) := by
  have hclose : CloseFactorizations 4 6846840 3420 2002 ![12, 38, 45] ![7, 22, 26] 45 :=
    closeFactorizations_four_of_int (c := 45) (by norm_num)
  have hda : da ![12, 38, 45] = 2 := by decide
  have hdb : db ![7, 22, 26] = 1 := by decide
  have hk : pellK ![12, 38, 45] ![7, 22, 26] = 3 := by decide
  have hm : pellM ![12, 38, 45] ![7, 22, 26] = 2 := by decide
  refine ⟨hclose, hda, hdb, hk, hm, ?_⟩
  rw [hda, hdb, hk, hm]
  norm_num

end Papers.arxiv_2508_02818

end
