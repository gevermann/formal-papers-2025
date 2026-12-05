module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamal Agbanwa, "A Closed-Form Symbolic
   Generator: $A^n + B^n = C^n + D^n$, for $n = 2,3$", arXiv:2506.19173 (v1),
   https://arxiv.org/abs/2506.19173v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2506_19173.CubicDivisor
public import Papers.arxiv_2506_19173.SymbolicGenerator

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth Rate Analysis, Digit Counts, and Cubic-Divisor Unification

Formalizes the asymptotic growth rate of the closed-form symbolic generator for
$A^3 + B^3 = C^3 + D^3$, base-10 digit counts for small indices and $c_1 = 100$, the algebraic
unification between the divisor-radical and closed-form parameterizations, and arithmetic
clarifications on the paper's growth constants and tabulated digit counts.

## Main declarations

* **Root bounds and asymptotic growth**: `betaRoot_gt_thirteen`, `betaRoot_lt_fourteen`,
  `alphaRoot_pos`, `alphaRoot_lt_one`, `alphaRoot_decimal_bounds`, `betaRoot_decimal_bounds`,
  `alphaRoot_pow_tendsto_zero`, `genA_bounds`, `genA_div_betaRoot_tendsto`,
  `log_genA_div_tendsto`, `log10_genA_div_tendsto`, `log10_betaRoot_bounds`,
  `log10_betaRoot_sharp_bounds`, `log10_prefactor_bounds`, `log10_genA_sub_affine_tendsto`.
* **Base-10 digit counts**: `fig_digit_growth_points`, `genIntA_100_digit_count`,
  `genIntB_100_digit_count`, `genIntC_100_digit_count`, `genIntD_100_digit_count`,
  `digits_genIntA_div_tendsto`.
* **Divisor-radical and closed-form unification**: `genC_ge_six`, `genB_ge_neg_one`,
  `genC_eq_cubicParamCPlus`, `genB_eq_cubicParamCPlus`, `genA_eq_cubicParamAPlus`,
  `genD_eq_cubicParamAPlus`, `genIntDelta3`, `genIntDelta3_def`, `genIntDelta3_eq_B`,
  `genIntDelta3_pos`, `dvd_genIntDelta3`, `theorem_3_1_unification`.
* **Source arithmetic clarifications**: `erratum_headline_alpha_power`,
  `erratum_growth_constants`, `erratum_table2_digit_count`.

## Source correspondence

* `main.tex` (`arXiv:2506.19173v1`): Headline Result, Growth Rate
  Analysis, digit-growth table and plot, and the unification of the two formulations in the main
  generator theorem.

## Formalization Notes

* In the headline formula, placing the prefactor $(15 \mp 7\sqrt{3})$ inside the $c_1$-th power
  yields $2 \neq 9 = A(0)$ at $c_1 = 0$ and disagrees with $A(2) = 1317$ at $c_1 = 2$
  (`erratum_headline_alpha_power`).
* In the growth-rate derivation, $\beta = 7 + 4\sqrt{3} \approx 13.9282 < 13.93$ (rather than
  $14.928$), $\log_{10}(\beta) \approx 1.1439 < 1.15$ (rather than $1.1739$), and
  $\log_{10}((15 + 7\sqrt{3})/4) \approx 0.8313 > 0.83$ (rather than $0.253$)
  (`erratum_growth_constants`).
* In the digit-growth table and plot at $c_1 = 2$, $A(2) = 1317$ has $4$ decimal digits rather
  than $3$, while $B(2) = 755$ has $3$ digits (`erratum_table2_digit_count`).
-/

public section

namespace Papers.arxiv_2506_19173

/-! ### Rational bounds on `Real.sqrt 3` and conjugate roots -/

private lemma sqrt_three_gt_of_sq_lt {q : ℝ} (hq : q ^ 2 < 3) : q < Real.sqrt 3 := by
  by_cases hq0 : 0 ≤ q
  · exact Real.lt_sqrt_of_sq_lt hq
  · exact lt_of_lt_of_le (not_le.mp hq0) (Real.sqrt_nonneg 3)

private lemma sqrt_three_lt_of_lt_sq {q : ℝ} (hq0 : 0 < q) (hq : 3 < q ^ 2) :
    Real.sqrt 3 < q :=
  (Real.sqrt_lt' hq0).2 hq

private lemma sqrt_three_gt_three_halves : (3 : ℝ) / 2 < Real.sqrt 3 :=
  sqrt_three_gt_of_sq_lt (by norm_num)

private lemma sqrt_three_lt_seven_fourths : Real.sqrt 3 < (7 : ℝ) / 4 :=
  sqrt_three_lt_of_lt_sq (by norm_num) (by norm_num)

private lemma sqrt_three_gt_1732 : (1732 : ℝ) / 1000 < Real.sqrt 3 :=
  sqrt_three_gt_of_sq_lt (by norm_num)

private lemma sqrt_three_lt_173206 : Real.sqrt 3 < (173206 : ℝ) / 100000 :=
  sqrt_three_lt_of_lt_sq (by norm_num) (by norm_num)

private lemma sqrt_three_lt_693_400 : Real.sqrt 3 < (693 : ℝ) / 400 :=
  sqrt_three_lt_of_lt_sq (by norm_num) (by norm_num)

private lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- Strict lower bound $\beta > 13$ for the dominant quadratic conjugate root
$\beta = 7 + 4\sqrt{3}$. -/
theorem betaRoot_gt_thirteen : (13 : ℝ) < betaRoot := by
  rw [betaRoot_def]; linarith [sqrt_three_gt_three_halves]

/-- Strict upper bound $\beta < 14$ for the dominant quadratic conjugate root
$\beta = 7 + 4\sqrt{3}$. -/
theorem betaRoot_lt_fourteen : betaRoot < 14 := by
  rw [betaRoot_def]; linarith [sqrt_three_lt_seven_fourths]

/-- Positivity $\alpha > 0$ of the smaller quadratic conjugate root $\alpha = 7 - 4\sqrt{3}$. -/
theorem alphaRoot_pos : 0 < alphaRoot := by
  rw [alphaRoot_def]; linarith [sqrt_three_lt_seven_fourths]

/-- Strict upper bound $\alpha < 1$ for the smaller quadratic conjugate root
$\alpha = 7 - 4\sqrt{3}$. -/
theorem alphaRoot_lt_one : alphaRoot < 1 := by
  rw [alphaRoot_def]; linarith [sqrt_three_gt_three_halves]

/-- Decimal bounds $0.0717 < \alpha < 0.0718$ for $\alpha = 7 - 4\sqrt{3}$. -/
theorem alphaRoot_decimal_bounds :
    (717 : ℝ) / 10000 < alphaRoot ∧ alphaRoot < 718 / 10000 := by
  have hlo : (34641 : ℝ) / 20000 < Real.sqrt 3 := sqrt_three_gt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 3 < (69283 : ℝ) / 40000 :=
    sqrt_three_lt_of_lt_sq (by norm_num) (by norm_num)
  rw [alphaRoot_def]
  constructor <;> linarith

/-- Decimal bounds $13.928 < \beta < 13.929$ for $\beta = 7 + 4\sqrt{3}$. -/
theorem betaRoot_decimal_bounds :
    (13928 : ℝ) / 1000 < betaRoot ∧ betaRoot < 13929 / 1000 := by
  rw [betaRoot_def]
  exact ⟨by linarith [sqrt_three_gt_1732], by linarith [sqrt_three_lt_173206]⟩

/-- Exponential decay $\alpha^{c_1} \to 0$ as $c_1 \to \infty$. -/
theorem alphaRoot_pow_tendsto_zero :
    Filter.Tendsto (fun c₁ : ℕ ↦ alphaRoot ^ c₁) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt alphaRoot_pos) alphaRoot_lt_one

/-! ### Asymptotic bounds and logarithmic growth rate -/

private lemma prefactor_pos : 0 < (15 + 7 * Real.sqrt 3) / 4 := by
  have h := Real.sqrt_nonneg 3; linarith

private lemma minor_coeff_pos : 0 < 15 - 7 * Real.sqrt 3 := by
  linarith [sqrt_three_lt_seven_fourths]

/-- Two-sided exponential bounds on $A(c_1)$ for all $c_1 \in \mathbb{N}$:
$\frac{15 + 7\sqrt{3}}{4}\beta^{c_1} < A(c_1) \le
\frac{15 + 7\sqrt{3}}{4}\beta^{c_1} + \frac{21 - 7\sqrt{3}}{4}$. -/
theorem genA_bounds (c₁ : ℕ) :
    ((15 + 7 * Real.sqrt 3) / 4) * betaRoot ^ c₁ < genA c₁ ∧
      genA c₁ ≤ ((15 + 7 * Real.sqrt 3) / 4) * betaRoot ^ c₁ + (21 - 7 * Real.sqrt 3) / 4 := by
  have hdecomp :
      genA c₁ =
        ((15 + 7 * Real.sqrt 3) / 4) * betaRoot ^ c₁ +
          (6 + (15 - 7 * Real.sqrt 3) * alphaRoot ^ c₁) / 4 := by
    rw [genA_def, genC_def]; ring
  have ha_pos : 0 < alphaRoot ^ c₁ := pow_pos alphaRoot_pos c₁
  have ha_le : alphaRoot ^ c₁ ≤ 1 :=
    pow_le_one₀ (le_of_lt alphaRoot_pos) (le_of_lt alphaRoot_lt_one)
  have hm_pos : 0 < (15 - 7 * Real.sqrt 3) * alphaRoot ^ c₁ :=
    mul_pos minor_coeff_pos ha_pos
  have hm_le : (15 - 7 * Real.sqrt 3) * alphaRoot ^ c₁ ≤ 15 - 7 * Real.sqrt 3 := by
    simpa using mul_le_mul_of_nonneg_left ha_le (le_of_lt minor_coeff_pos)
  rw [hdecomp]
  constructor <;> linarith

/-- Normalized sequence $A(c_1) / \beta^{c_1}$ converges to $(15 + 7\sqrt{3}) / 4$ as
$c_1 \to \infty$. -/
theorem genA_div_betaRoot_tendsto :
    Filter.Tendsto (fun c₁ : ℕ ↦ genA c₁ / betaRoot ^ c₁)
      Filter.atTop (nhds ((15 + 7 * Real.sqrt 3) / 4)) := by
  set P : ℝ := (15 + 7 * Real.sqrt 3) / 4
  set M : ℝ := (21 - 7 * Real.sqrt 3) / 4
  have hb_pos : 0 < betaRoot := lt_trans (by norm_num) betaRoot_gt_thirteen
  have hinv_nonneg : 0 ≤ betaRoot⁻¹ := inv_nonneg.mpr (le_of_lt hb_pos)
  have hinv_lt : betaRoot⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [betaRoot_gt_thirteen])
  have hpow_tendsto : Filter.Tendsto (fun c₁ : ℕ ↦ (betaRoot⁻¹) ^ c₁) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt
  have hupper_tendsto :
      Filter.Tendsto (fun c₁ : ℕ ↦ P + M * (betaRoot⁻¹) ^ c₁) Filter.atTop (nhds P) := by
    simpa [P, M] using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto ?_ ?_
  · intro c₁
    exact le_of_lt ((lt_div_iff₀ (pow_pos hb_pos c₁)).mpr (genA_bounds c₁).1)
  · intro c₁
    have hbc_pos : 0 < betaRoot ^ c₁ := pow_pos hb_pos c₁
    rw [div_le_iff₀ hbc_pos]
    calc
      genA c₁ ≤ P * betaRoot ^ c₁ + M := (genA_bounds c₁).2
      _ = (P + M * (betaRoot⁻¹) ^ c₁) * betaRoot ^ c₁ := by
        rw [inv_pow, add_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hbc_pos), mul_one]

/-- Natural logarithmic growth rate $\ln(A(c_1)) / c_1 \to \ln \beta$ as $c_1 \to \infty$. -/
theorem log_genA_div_tendsto :
    Filter.Tendsto (fun c₁ : ℕ ↦ Real.log (genA c₁) / c₁)
      Filter.atTop (nhds (Real.log betaRoot)) := by
  set P : ℝ := (15 + 7 * Real.sqrt 3) / 4
  have hP_pos : 0 < P := prefactor_pos
  have hb_pos : 0 < betaRoot := lt_trans (by norm_num) betaRoot_gt_thirteen
  have hlog_ratio :
      Filter.Tendsto (fun c₁ : ℕ ↦ Real.log (genA c₁ / betaRoot ^ c₁))
        Filter.atTop (nhds (Real.log P)) :=
    (Real.continuousAt_log (ne_of_gt hP_pos)).tendsto.comp genA_div_betaRoot_tendsto
  have hdiv_zero :
      Filter.Tendsto (fun c₁ : ℕ ↦ Real.log (genA c₁ / betaRoot ^ c₁) / (c₁ : ℝ))
        Filter.atTop (nhds 0) :=
    hlog_ratio.div_atTop tendsto_natCast_atTop_atTop
  have hsum_tendsto :
      Filter.Tendsto
        (fun c₁ : ℕ ↦ Real.log (genA c₁ / betaRoot ^ c₁) / (c₁ : ℝ) + Real.log betaRoot)
        Filter.atTop (nhds (Real.log betaRoot)) := by
    simpa using hdiv_zero.add tendsto_const_nhds
  refine hsum_tendsto.congr' ((Filter.eventually_ge_atTop 1).mono fun c₁ hc₁ ↦ ?_)
  have hc₁_ne : (c₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbc_pos : 0 < betaRoot ^ c₁ := pow_pos hb_pos c₁
  have hga_pos : 0 < genA c₁ := lt_trans (mul_pos hP_pos hbc_pos) (genA_bounds c₁).1
  rw [Real.log_div (ne_of_gt hga_pos) (ne_of_gt hbc_pos), Real.log_pow, sub_div,
    mul_div_cancel_left₀ _ hc₁_ne, sub_add_cancel]

/-- Base-10 logarithmic growth rate $\log_{10}(A(c_1)) / c_1 \to \log_{10} \beta$ as
$c_1 \to \infty$. -/
theorem log10_genA_div_tendsto :
    Filter.Tendsto (fun c₁ : ℕ ↦ (Real.log (genA c₁) / Real.log 10) / c₁)
      Filter.atTop (nhds (Real.log betaRoot / Real.log 10)) := by
  refine (log_genA_div_tendsto.div_const (Real.log 10)).congr fun c₁ ↦ ?_
  exact div_right_comm (Real.log (genA c₁)) (c₁ : ℝ) (Real.log 10)

/-- Sharp rational bounds $111/100 < \log_{10} \beta < 115/100$. -/
theorem log10_betaRoot_bounds :
    (111 : ℝ) / 100 < Real.log betaRoot / Real.log 10 ∧
      Real.log betaRoot / Real.log 10 < 115 / 100 := by
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hb_pos : 0 < betaRoot := lt_trans (by norm_num) betaRoot_gt_thirteen
  have hpow_lo : (10 : ℝ) ^ 111 < betaRoot ^ 100 := by
    calc
      (10 : ℝ) ^ 111 < (13 : ℝ) ^ 100 := by norm_num
      _ < betaRoot ^ 100 := by gcongr; exact betaRoot_gt_thirteen
  have hpow_hi : betaRoot ^ 100 < (10 : ℝ) ^ 115 := by
    calc
      betaRoot ^ 100 < (14 : ℝ) ^ 100 := by gcongr; exact betaRoot_lt_fourteen
      _ < (10 : ℝ) ^ 115 := by norm_num
  have hlog_lo : (111 : ℝ) * Real.log 10 < 100 * Real.log betaRoot := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hpow_lo
  have hlog_hi : 100 * Real.log betaRoot < (115 : ℝ) * Real.log 10 := by
    simpa [Real.log_pow] using Real.log_lt_log (pow_pos hb_pos 100) hpow_hi
  exact ⟨(lt_div_iff₀ hlog10_pos).mpr (by linarith), (div_lt_iff₀ hlog10_pos).mpr (by linarith)⟩

/-- Sharp rational bounds $114/100 < \log_{10} \beta < 115/100$ confirming
$\log_{10} \beta \approx 1.1439$. -/
theorem log10_betaRoot_sharp_bounds :
    (114 : ℝ) / 100 < Real.log betaRoot / Real.log 10 ∧
      Real.log betaRoot / Real.log 10 < 115 / 100 := by
  refine ⟨?_, log10_betaRoot_bounds.2⟩
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hpow_lo : (10 : ℝ) ^ 114 < betaRoot ^ 100 := by
    calc
      (10 : ℝ) ^ 114 < ((13928 : ℝ) / 1000) ^ 100 := by norm_num
      _ < betaRoot ^ 100 := by gcongr; exact betaRoot_decimal_bounds.1
  have hlog_lo : (114 : ℝ) * Real.log 10 < 100 * Real.log betaRoot := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hpow_lo
  rw [lt_div_iff₀ hlog10_pos]
  linarith

/-- Sharp rational bounds $83/100 < \log_{10}((15 + 7\sqrt{3})/4) < 84/100$. -/
theorem log10_prefactor_bounds :
    (83 : ℝ) / 100 < Real.log ((15 + 7 * Real.sqrt 3) / 4) / Real.log 10 ∧
      Real.log ((15 + 7 * Real.sqrt 3) / 4) / Real.log 10 < 84 / 100 := by
  set P : ℝ := (15 + 7 * Real.sqrt 3) / 4
  have hP_pos : 0 < P := prefactor_pos
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hP_lo : (678 : ℝ) / 100 < P := by dsimp only [P]; linarith [sqrt_three_gt_1732]
  have hP_hi : P < (679 : ℝ) / 100 := by dsimp only [P]; linarith [sqrt_three_lt_173206]
  have hpow_lo : (10 : ℝ) ^ 83 < P ^ 100 := by
    calc
      (10 : ℝ) ^ 83 < ((678 : ℝ) / 100) ^ 100 := by norm_num
      _ < P ^ 100 := by gcongr
  have hpow_hi : P ^ 100 < (10 : ℝ) ^ 84 := by
    calc
      P ^ 100 < ((679 : ℝ) / 100) ^ 100 := by gcongr
      _ < (10 : ℝ) ^ 84 := by norm_num
  have hlog_lo : (83 : ℝ) * Real.log 10 < 100 * Real.log P := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hpow_lo
  have hlog_hi : 100 * Real.log P < (84 : ℝ) * Real.log 10 := by
    simpa [Real.log_pow] using Real.log_lt_log (pow_pos hP_pos 100) hpow_hi
  exact ⟨(lt_div_iff₀ hlog10_pos).mpr (by linarith), (div_lt_iff₀ hlog10_pos).mpr (by linarith)⟩

/-- Affine asymptotic approximation $\log_{10}(A(c_1)) -
(\log_{10}((15 + 7\sqrt{3})/4) + c_1 \log_{10} \beta) \to 0$ as $c_1 \to \infty$. -/
theorem log10_genA_sub_affine_tendsto :
    Filter.Tendsto
      (fun c₁ : ℕ ↦
        Real.log (genA c₁) / Real.log 10 -
          (Real.log ((15 + 7 * Real.sqrt 3) / 4) / Real.log 10 +
            (c₁ : ℝ) * (Real.log betaRoot / Real.log 10)))
      Filter.atTop (nhds 0) := by
  set P : ℝ := (15 + 7 * Real.sqrt 3) / 4
  have hP_pos : 0 < P := prefactor_pos
  have hb_pos : 0 < betaRoot := lt_trans (by norm_num) betaRoot_gt_thirteen
  have h1 : P / P = 1 := div_self (ne_of_gt hP_pos)
  have hratio :
      Filter.Tendsto (fun c₁ : ℕ ↦ (genA c₁ / betaRoot ^ c₁) / P) Filter.atTop (nhds 1) := by
    rw [← h1]
    exact genA_div_betaRoot_tendsto.div_const P
  have hlog_tendsto :
      Filter.Tendsto (fun c₁ : ℕ ↦ Real.log ((genA c₁ / betaRoot ^ c₁) / P) / Real.log 10)
        Filter.atTop (nhds 0) := by
    have hlog1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simpa using hlog1.div_const (Real.log 10)
  refine hlog_tendsto.congr fun c₁ ↦ ?_
  have hbc_pos : 0 < betaRoot ^ c₁ := pow_pos hb_pos c₁
  have hga_pos : 0 < genA c₁ := lt_trans (mul_pos hP_pos hbc_pos) (genA_bounds c₁).1
  rw [Real.log_div (ne_of_gt (div_pos hga_pos hbc_pos)) (ne_of_gt hP_pos),
    Real.log_div (ne_of_gt hga_pos) (ne_of_gt hbc_pos), Real.log_pow]
  ring

/-! ### Unification of divisor-radical and closed-form parameterizations -/

private lemma int_rec_step_pos (f : ℕ → ℤ) (K : ℤ) (hK : 0 ≤ K)
    (h01 : f 0 < f 1) (h1 : 0 < f 1)
    (hrec : ∀ n, f (n + 2) = 14 * f (n + 1) - f n + K) :
    ∀ n, f n < f (n + 1) ∧ 0 < f (n + 1)
  | 0 => ⟨h01, h1⟩
  | n + 1 => by
    obtain ⟨hlt, hpos⟩ := int_rec_step_pos f K hK h01 h1 hrec n
    have hstep : f (n + 1 + 1) = 14 * f (n + 1) - f n + K := hrec n
    omega

private lemma int_rec_ge_of_step {f : ℕ → ℤ} {L : ℤ} (h0 : L ≤ f 0)
    (hstep : ∀ n, f n < f (n + 1)) : ∀ n, L ≤ f n
  | 0 => h0
  | n + 1 => by
    have hn := int_rec_ge_of_step h0 hstep n
    have hlt := hstep n
    omega

/-- Lower bound $6 \le C_{\mathbb{Z}}(c_1)$ for all $c_1 \in \mathbb{N}$. -/
theorem genC_ge_six (c₁ : ℕ) : 6 ≤ genIntC c₁ :=
  int_rec_ge_of_step (by norm_num [genIntC_zero])
    (fun n ↦ (int_rec_step_pos genIntC 18 (by norm_num)
      (by norm_num [genIntC_zero, genIntC_one]) (by norm_num [genIntC_one])
      genIntC_succ_succ n).1) c₁

/-- Lower bound $-1 \le B_{\mathbb{Z}}(c_1)$ for all $c_1 \in \mathbb{N}$. -/
theorem genB_ge_neg_one (c₁ : ℕ) : -1 ≤ genIntB c₁ :=
  int_rec_ge_of_step (by norm_num [genIntB_zero])
    (fun n ↦ (int_rec_step_pos genIntB 54 (by norm_num)
      (by norm_num [genIntB_zero, genIntB_one]) (by norm_num [genIntB_one])
      genIntB_succ_succ n).1) c₁

/-- Recovery of $C(c_1)$ as the positive-branch cubic-divisor parameter at $r = 3$ and
$\Delta = 9 C(c_1)^2 + 27 C(c_1) + 27$. -/
theorem genC_eq_cubicParamCPlus (c₁ : ℕ) :
    genC c₁ = cubicParamCPlus (9 * (genC c₁) ^ 2 + 27 * genC c₁ + 27) 3 := by
  have hc_ge : (6 : ℝ) ≤ genC c₁ := by rw [genC_eq_int]; exact_mod_cast genC_ge_six c₁
  have hnonneg : 0 ≤ 18 * genC c₁ + 27 := by linarith
  have hdisc :
      cubicDisc (9 * (genC c₁) ^ 2 + 27 * genC c₁ + 27) 3 = (18 * genC c₁ + 27) ^ 2 := by
    rw [cubicDisc_def]; ring
  rw [cubicParamCPlus_def, cubicParamC_def, hdisc, Real.sqrt_sq hnonneg]
  ring

/-- Recovery of $B(c_1)$ as the positive-branch cubic-divisor parameter at $r = 9$ and
$\Delta = 9 C(c_1)^2 + 27 C(c_1) + 27$. -/
theorem genB_eq_cubicParamCPlus (c₁ : ℕ) :
    genB c₁ = cubicParamCPlus (9 * (genC c₁) ^ 2 + 27 * genC c₁ + 27) 9 := by
  have hb_ge : (-1 : ℝ) ≤ genB c₁ := by rw [genB_eq_int]; exact_mod_cast genB_ge_neg_one c₁
  have hnonneg : 0 ≤ 54 * genB c₁ + 243 := by linarith
  have hcoupled := gen_coupled_quadratic c₁
  have hdisc :
      cubicDisc (9 * (genC c₁) ^ 2 + 27 * genC c₁ + 27) 9 = (54 * genB c₁ + 243) ^ 2 := by
    rw [cubicDisc_def, hcoupled]; ring
  rw [cubicParamCPlus_def, cubicParamC_def, hdisc, Real.sqrt_sq hnonneg]
  ring

/-- Recovery of $A(c_1)$ as the positive-branch companion cubic-divisor parameter at $r = 3$ and
$\Delta = 9 C(c_1)^2 + 27 C(c_1) + 27$. -/
theorem genA_eq_cubicParamAPlus (c₁ : ℕ) :
    genA c₁ = cubicParamAPlus (9 * (genC c₁) ^ 2 + 27 * genC c₁ + 27) 3 := by
  rw [cubicParamAPlus_def, cubicParamA_def, ← cubicParamCPlus_def, ← genC_eq_cubicParamCPlus,
    genA_def]

/-- Recovery of $D(c_1)$ as the positive-branch companion cubic-divisor parameter at $r = 9$ and
$\Delta = 9 C(c_1)^2 + 27 C(c_1) + 27$. -/
theorem genD_eq_cubicParamAPlus (c₁ : ℕ) :
    genD c₁ = cubicParamAPlus (9 * (genC c₁) ^ 2 + 27 * genC c₁ + 27) 9 := by
  rw [cubicParamAPlus_def, cubicParamA_def, ← cubicParamCPlus_def, ← genB_eq_cubicParamCPlus,
    genD_def]

/-- Integer discriminant parameter $\Delta_3(c_1) = 9 C_{\mathbb{Z}}(c_1)^2 + 27 C_{\mathbb{Z}}(c_1)
+ 27$ for the closed-form family. -/
@[expose] def genIntDelta3 (c₁ : ℕ) : ℤ := 9 * (genIntC c₁) ^ 2 + 27 * genIntC c₁ + 27

/-- Definitional equation for `genIntDelta3`. -/
theorem genIntDelta3_def (c₁ : ℕ) :
    genIntDelta3 c₁ = 9 * (genIntC c₁) ^ 2 + 27 * genIntC c₁ + 27 :=
  rfl

/-- Equivalent expression for $\Delta_3(c_1)$ in terms of $B_{\mathbb{Z}}(c_1)$. -/
theorem genIntDelta3_eq_B (c₁ : ℕ) :
    genIntDelta3 c₁ = 27 * (genIntB c₁) ^ 2 + 243 * genIntB c₁ + 729 := by
  refine Int.cast_injective (α := ℝ) ?_
  rw [genIntDelta3_def]
  push_cast
  rw [← genC_eq_int, ← genB_eq_int]
  exact gen_coupled_quadratic c₁

/-- Positivity $\Delta_3(c_1) > 0$ for all $c_1 \in \mathbb{N}$. -/
theorem genIntDelta3_pos (c₁ : ℕ) : 0 < genIntDelta3 c₁ := by
  rw [genIntDelta3_def]
  have hc := genC_ge_six c₁
  nlinarith

/-- Divisibility of $\Delta_3(c_1)$ by $r_{3,1} = 3$ and $r_{3,2} = 9$. -/
theorem dvd_genIntDelta3 (c₁ : ℕ) :
    (3 : ℤ) ∣ genIntDelta3 c₁ ∧ (9 : ℤ) ∣ genIntDelta3 c₁ := by
  rw [genIntDelta3_def]
  exact ⟨⟨3 * (genIntC c₁) ^ 2 + 9 * genIntC c₁ + 9, by ring⟩,
    ⟨(genIntC c₁) ^ 2 + 3 * genIntC c₁ + 3, by ring⟩⟩

/-- Unification of the divisor-radical and closed-form generator parameterizations for all
$c_1 \in \mathbb{N}$: positivity and divisibility of $\Delta_3(c_1)$, the cube-root divisor
bounds $3^3 \le 4\Delta_3(c_1)$ and $9^3 \le 4\Delta_3(c_1)$, and recovery of
$A(c_1), B(c_1), C(c_1), D(c_1)$ from the positive radical branches at $r \in \{3, 9\}$. -/
theorem theorem_3_1_unification (c₁ : ℕ) :
    0 < genIntDelta3 c₁ ∧
      (3 : ℤ) ∣ genIntDelta3 c₁ ∧
      (9 : ℤ) ∣ genIntDelta3 c₁ ∧
      (3 : ℤ) ^ 3 ≤ 4 * genIntDelta3 c₁ ∧
      (9 : ℤ) ^ 3 ≤ 4 * genIntDelta3 c₁ ∧
      genA c₁ = cubicParamAPlus (genIntDelta3 c₁) 3 ∧
      genB c₁ = cubicParamCPlus (genIntDelta3 c₁) 9 ∧
      genC c₁ = cubicParamCPlus (genIntDelta3 c₁) 3 ∧
      genD c₁ = cubicParamAPlus (genIntDelta3 c₁) 9 := by
  have hc := genC_ge_six c₁
  have hcast : ((genIntDelta3 c₁ : ℤ) : ℝ) = 9 * (genC c₁) ^ 2 + 27 * genC c₁ + 27 := by
    rw [genIntDelta3_def]; push_cast; rw [← genC_eq_int]
  refine ⟨genIntDelta3_pos c₁, (dvd_genIntDelta3 c₁).1, (dvd_genIntDelta3 c₁).2, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [genIntDelta3_def]; nlinarith
  · rw [genIntDelta3_def]; nlinarith
  · rw [hcast]; exact genA_eq_cubicParamAPlus c₁
  · rw [hcast]; exact genB_eq_cubicParamCPlus c₁
  · rw [hcast]; exact genC_eq_cubicParamCPlus c₁
  · rw [hcast]; exact genD_eq_cubicParamAPlus c₁

/-! ### Base-10 digit counts -/

private lemma nat_digits_length_eq_of_bounds {n d : ℕ} (hlo : 10 ^ d ≤ n) (hhi : n < 10 ^ (d + 1)) :
    (Nat.digits 10 n).length = d + 1 := by
  have hlt : d < (Nat.digits 10 n).length := (Nat.lt_digits_length_iff (by norm_num) n).2 hlo
  have hle : (Nat.digits 10 n).length ≤ d + 1 := (Nat.digits_length_le_iff (by norm_num) n).2 hhi
  omega

private lemma nat_digits_length_of_int_eq {z : ℤ} {val d : ℕ} (hz : z = (val : ℤ))
    (hlo : 10 ^ d ≤ val) (hhi : val < 10 ^ (d + 1)) :
    (Nat.digits 10 z.toNat).length = d + 1 := by
  rw [hz, Int.toNat_natCast]
  exact nat_digits_length_eq_of_bounds hlo hhi

/-- Exact base-10 digit counts of $A_{\mathbb{Z}}(c_1)$ for $1 \le c_1 \le 8$:
$2, 4, 5, 6, 7, 8, 9, 10$. -/
theorem fig_digit_growth_points :
    (Nat.digits 10 (genIntA 1).toNat).length = 2 ∧
      (Nat.digits 10 (genIntA 2).toNat).length = 4 ∧
      (Nat.digits 10 (genIntA 3).toNat).length = 5 ∧
      (Nat.digits 10 (genIntA 4).toNat).length = 6 ∧
      (Nat.digits 10 (genIntA 5).toNat).length = 7 ∧
      (Nat.digits 10 (genIntA 6).toNat).length = 8 ∧
      (Nat.digits 10 (genIntA 7).toNat).length = 9 ∧
      (Nat.digits 10 (genIntA 8).toNat).length = 10 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := table_1_solutions
  exact ⟨nat_digits_length_of_int_eq (congrArg (fun t ↦ t.1) h1) (by norm_num) (by norm_num),
    nat_digits_length_of_int_eq (congrArg (fun t ↦ t.1) h2) (by norm_num) (by norm_num),
    nat_digits_length_of_int_eq (congrArg (fun t ↦ t.1) h3) (by norm_num) (by norm_num),
    nat_digits_length_of_int_eq (congrArg (fun t ↦ t.1) h4) (by norm_num) (by norm_num),
    nat_digits_length_of_int_eq (congrArg (fun t ↦ t.1) h5) (by norm_num) (by norm_num),
    nat_digits_length_of_int_eq (congrArg (fun t ↦ t.1) h6) (by norm_num) (by norm_num),
    nat_digits_length_of_int_eq (congrArg (fun t ↦ t.1) h7) (by norm_num) (by norm_num),
    nat_digits_length_of_int_eq record_c1_8_example.1 (by norm_num) (by norm_num)⟩

private lemma genIntC_100_bounds :
    10 ^ 115 ≤ (genIntC 100).toNat ∧ (genIntC 100).toNat + 3 < 10 ^ 116 := by
  have hc := genC_ge_six 100
  have hc_cast : ((genIntC 100).toNat : ℝ) = genC 100 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ← genC_eq_int]
  have hP_lo : (678 : ℝ) / 100 < (15 + 7 * Real.sqrt 3) / 4 := by
    linarith [sqrt_three_gt_1732]
  have hP_hi : (15 + 7 * Real.sqrt 3) / 4 < (679 : ℝ) / 100 := by
    linarith [sqrt_three_lt_173206]
  have hM_lt : (21 - 7 * Real.sqrt 3) / 4 < (6 : ℝ) := by
    have h := Real.sqrt_nonneg 3; linarith
  have hb_lo : (13928 : ℝ) / 1000 < betaRoot := betaRoot_decimal_bounds.1
  have hreal_lo : (10 : ℝ) ^ 115 ≤ ((genIntC 100).toNat : ℝ) := by
    rw [hc_cast]
    have hga : ((15 + 7 * Real.sqrt 3) / 4) * betaRoot ^ 100 < genC 100 + 3 := by
      rw [← genA_def]; exact (genA_bounds 100).1
    calc
      (10 : ℝ) ^ 115 ≤ ((678 : ℝ) / 100) * ((13928 : ℝ) / 1000) ^ 100 - 3 := by norm_num
      _ ≤ ((15 + 7 * Real.sqrt 3) / 4) * betaRoot ^ 100 - 3 := by gcongr
      _ ≤ genC 100 := by linarith
  have hreal_hi : (((genIntC 100).toNat + 3 : ℕ) : ℝ) < (10 : ℝ) ^ 116 := by
    push_cast; rw [hc_cast, ← genA_def]
    calc
      genA 100
        ≤ ((15 + 7 * Real.sqrt 3) / 4) * betaRoot ^ 100 + (21 - 7 * Real.sqrt 3) / 4 :=
          (genA_bounds 100).2
      _ < ((679 : ℝ) / 100) * (14 : ℝ) ^ 100 + 6 := by gcongr; exact betaRoot_lt_fourteen
      _ < (10 : ℝ) ^ 116 := by norm_num
  exact ⟨by exact_mod_cast hreal_lo, by exact_mod_cast hreal_hi⟩

/-- Base-10 digit count of $A_{\mathbb{Z}}(100)$, equal to $116$. -/
theorem genIntA_100_digit_count : (Nat.digits 10 (genIntA 100).toNat).length = 116 := by
  have hc := genC_ge_six 100
  have hlo := genIntC_100_bounds.1
  have ha_eq : (genIntA 100).toNat = (genIntC 100).toNat + 3 := by rw [genIntA_def]; omega
  rw [ha_eq]
  exact nat_digits_length_eq_of_bounds (by omega) genIntC_100_bounds.2

/-- Base-10 digit count of $C_{\mathbb{Z}}(100)$, equal to $116$. -/
theorem genIntC_100_digit_count : (Nat.digits 10 (genIntC 100).toNat).length = 116 := by
  have hhi := genIntC_100_bounds.2
  exact nat_digits_length_eq_of_bounds genIntC_100_bounds.1 (by omega)

private lemma genIntB_100_nonneg : 0 ≤ genIntB 100 :=
  le_of_lt (int_rec_step_pos genIntB 54 (by norm_num)
    (by norm_num [genIntB_zero, genIntB_one]) (by norm_num [genIntB_one])
    genIntB_succ_succ 99).2

private lemma genIntB_100_bounds :
    10 ^ 114 ≤ (genIntB 100).toNat ∧ (genIntB 100).toNat + 9 < 10 ^ 115 := by
  have hb_cast : ((genIntB 100).toNat : ℝ) = genB 100 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg genIntB_100_nonneg, ← genB_eq_int]
  have hdecomp :
      genB 100 =
        ((7 + 5 * Real.sqrt 3) / 4) * betaRoot ^ 100 +
          (-18 + (7 - 5 * Real.sqrt 3) * alphaRoot ^ 100) / 4 := by
    rw [genB_def]; ring
  have hneg_coeff : 7 - 5 * Real.sqrt 3 < 0 := by linarith [sqrt_three_gt_three_halves]
  have ha_pos : 0 < alphaRoot ^ 100 := pow_pos alphaRoot_pos 100
  have ha_le : alphaRoot ^ 100 ≤ 1 :=
    pow_le_one₀ (le_of_lt alphaRoot_pos) (le_of_lt alphaRoot_lt_one)
  have hQ_lo : (3915 : ℝ) / 1000 < (7 + 5 * Real.sqrt 3) / 4 := by linarith [sqrt_three_gt_1732]
  have hQ_hi : (7 + 5 * Real.sqrt 3) / 4 < (3915075 : ℝ) / 1000000 := by
    linarith [sqrt_three_lt_173206]
  have hb_lo : (13928 : ℝ) / 1000 < betaRoot := betaRoot_decimal_bounds.1
  have hb_hi : betaRoot < (1392824 : ℝ) / 100000 := by
    rw [betaRoot_def]; linarith [sqrt_three_lt_173206]
  have hrem_lo : (-6 : ℝ) ≤ (-18 + (7 - 5 * Real.sqrt 3) * alphaRoot ^ 100) / 4 := by
    have hmul : 7 - 5 * Real.sqrt 3 ≤ (7 - 5 * Real.sqrt 3) * alphaRoot ^ 100 :=
      le_mul_of_le_one_right (le_of_lt hneg_coeff) ha_le
    linarith [sqrt_three_lt_seven_fourths]
  have hrem_hi : (-18 + (7 - 5 * Real.sqrt 3) * alphaRoot ^ 100) / 4 < 0 := by
    have hmul := mul_neg_of_neg_of_pos hneg_coeff ha_pos; linarith
  have hreal_lo : (10 : ℝ) ^ 114 ≤ ((genIntB 100).toNat : ℝ) := by
    rw [hb_cast, hdecomp]
    calc
      (10 : ℝ) ^ 114 ≤ ((3915 : ℝ) / 1000) * ((13928 : ℝ) / 1000) ^ 100 + (-6) := by norm_num
      _ ≤ ((7 + 5 * Real.sqrt 3) / 4) * betaRoot ^ 100 +
            (-18 + (7 - 5 * Real.sqrt 3) * alphaRoot ^ 100) / 4 := by gcongr
  have hreal_hi : (((genIntB 100).toNat + 9 : ℕ) : ℝ) < (10 : ℝ) ^ 115 := by
    push_cast; rw [hb_cast, hdecomp]
    calc
      ((7 + 5 * Real.sqrt 3) / 4) * betaRoot ^ 100 +
          (-18 + (7 - 5 * Real.sqrt 3) * alphaRoot ^ 100) / 4 + 9
        < ((7 + 5 * Real.sqrt 3) / 4) * betaRoot ^ 100 + 9 := by linarith
      _ < ((3915075 : ℝ) / 1000000) * ((1392824 : ℝ) / 100000) ^ 100 + 9 := by gcongr
      _ < (10 : ℝ) ^ 115 := by norm_num
  exact ⟨by exact_mod_cast hreal_lo, by exact_mod_cast hreal_hi⟩

/-- Base-10 digit count of $B_{\mathbb{Z}}(100)$, equal to $115$. -/
theorem genIntB_100_digit_count : (Nat.digits 10 (genIntB 100).toNat).length = 115 := by
  have hhi := genIntB_100_bounds.2
  exact nat_digits_length_eq_of_bounds genIntB_100_bounds.1 (by omega)

/-- Base-10 digit count of $D_{\mathbb{Z}}(100)$, equal to $115$. -/
theorem genIntD_100_digit_count : (Nat.digits 10 (genIntD 100).toNat).length = 115 := by
  have hb := genIntB_100_nonneg
  have hlo := genIntB_100_bounds.1
  have hd_eq : (genIntD 100).toNat = (genIntB 100).toNat + 9 := by rw [genIntD_def]; omega
  rw [hd_eq]
  exact nat_digits_length_eq_of_bounds (by omega) genIntB_100_bounds.2

/-- Asymptotic linear digit-growth rate $\mathrm{Digits}(A_{\mathbb{Z}}(c_1)) / c_1 \to
\log_{10} \beta$ as $c_1 \to \infty$. -/
theorem digits_genIntA_div_tendsto :
    Filter.Tendsto
      (fun c₁ : ℕ ↦ ((Nat.digits 10 (genIntA c₁).toNat).length : ℝ) / c₁)
      Filter.atTop (nhds (Real.log betaRoot / Real.log 10)) := by
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hbounds : ∀ c₁ : ℕ,
      Real.log (genA c₁) / Real.log 10 ≤ ((Nat.digits 10 (genIntA c₁).toNat).length : ℝ) ∧
        ((Nat.digits 10 (genIntA c₁).toNat).length : ℝ) ≤
          Real.log (genA c₁) / Real.log 10 + 1 := by
    intro c₁
    set n : ℕ := (genIntA c₁).toNat
    set L : ℕ := (Nat.digits 10 n).length
    have ha_ge : 1 ≤ genIntA c₁ := by rw [genIntA_def]; have hc := genC_ge_six c₁; omega
    have hn_pos : 0 < n := by dsimp only [n]; omega
    have hn_cast : (n : ℝ) = genA c₁ := by
      dsimp only [n]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), ← genA_eq_int]
    have hL_pos : 1 ≤ L := by
      have h0 : 0 < L := (Nat.lt_digits_length_iff (by norm_num) n).2 (by omega)
      omega
    have hpow_lo : (10 : ℝ) ^ (L - 1) ≤ genA c₁ := by
      rw [← hn_cast]; exact_mod_cast (Nat.lt_digits_length_iff (by norm_num) n).1 (by omega)
    have hpow_hi : genA c₁ < (10 : ℝ) ^ L := by
      rw [← hn_cast]; exact_mod_cast (Nat.digits_length_le_iff (by norm_num) n).1 le_rfl
    have hlog_lo : ((L - 1 : ℕ) : ℝ) * Real.log 10 ≤ Real.log (genA c₁) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow_lo
    have hlog_hi : Real.log (genA c₁) < (L : ℝ) * Real.log 10 := by
      have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      simpa [Real.log_pow] using Real.log_lt_log (by rw [← hn_cast]; exact hpos) hpow_hi
    have hL_sub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by simp [Nat.cast_sub hL_pos]
    rw [hL_sub] at hlog_lo
    exact ⟨(div_le_iff₀ hlog10_pos).mpr (le_of_lt hlog_hi),
      by have h1 : (L : ℝ) - 1 ≤ Real.log (genA c₁) / Real.log 10 :=
           (le_div_iff₀ hlog10_pos).mpr hlog_lo
         linarith⟩
  have hupper :
      Filter.Tendsto
        (fun c₁ : ℕ ↦ (Real.log (genA c₁) / Real.log 10) / c₁ + 1 / (c₁ : ℝ))
        Filter.atTop (nhds (Real.log betaRoot / Real.log 10)) := by
    simpa using log10_genA_div_tendsto.add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le log10_genA_div_tendsto hupper ?_ ?_
  · intro c₁; exact div_le_div_of_nonneg_right (hbounds c₁).1 (Nat.cast_nonneg c₁)
  · intro c₁
    calc
      ((Nat.digits 10 (genIntA c₁).toNat).length : ℝ) / c₁
        ≤ (Real.log (genA c₁) / Real.log 10 + 1) / c₁ :=
          div_le_div_of_nonneg_right (hbounds c₁).2 (Nat.cast_nonneg c₁)
      _ = (Real.log (genA c₁) / Real.log 10) / c₁ + 1 / (c₁ : ℝ) := add_div _ _ _

/-! ### Source arithmetic clarifications -/

/-- Counterexample showing that placing the prefactor $(15 \mp 7\sqrt{3})$ inside the exponent
yields $2 \neq A(0)$ at $c_1 = 0$ and also disagrees with $A(2)$ at $c_1 = 2$. -/
theorem erratum_headline_alpha_power :
    (-6 + ((15 - 7 * Real.sqrt 3) * alphaRoot) ^ 0 +
        ((15 + 7 * Real.sqrt 3) * betaRoot) ^ 0) / 4 + 3 = 2 ∧
      (2 : ℝ) ≠ genA 0 ∧
      (-6 + ((15 - 7 * Real.sqrt 3) * alphaRoot) ^ 2 +
        ((15 + 7 * Real.sqrt 3) * betaRoot) ^ 2) / 4 + 3 ≠ genA 2 := by
  have ha0 : genA 0 = 9 := by rw [genA_eq_int, genIntA_def, genIntC_zero]; norm_num
  have ha2 : genA 2 = 1317 := by
    rw [genA_eq_int, genIntA_def, genIntC_succ_succ, genIntC_one, genIntC_zero]; norm_num
  refine ⟨by norm_num, by rw [ha0]; norm_num, ?_⟩
  rw [alphaRoot_def, betaRoot_def, ha2]
  have hprod1 : (15 - 7 * Real.sqrt 3) * (7 - 4 * Real.sqrt 3) = 189 - 109 * Real.sqrt 3 := by
    calc
      (15 - 7 * Real.sqrt 3) * (7 - 4 * Real.sqrt 3)
        = 105 - 109 * Real.sqrt 3 + 28 * Real.sqrt 3 ^ 2 := by ring
      _ = 189 - 109 * Real.sqrt 3 := by rw [sqrt_three_sq]; ring
  have hprod2 : (15 + 7 * Real.sqrt 3) * (7 + 4 * Real.sqrt 3) = 189 + 109 * Real.sqrt 3 := by
    calc
      (15 + 7 * Real.sqrt 3) * (7 + 4 * Real.sqrt 3)
        = 105 + 109 * Real.sqrt 3 + 28 * Real.sqrt 3 ^ 2 := by ring
      _ = 189 + 109 * Real.sqrt 3 := by rw [sqrt_three_sq]; ring
  have hval :
      (-6 + ((15 - 7 * Real.sqrt 3) * (7 - 4 * Real.sqrt 3)) ^ 2 +
          ((15 + 7 * Real.sqrt 3) * (7 + 4 * Real.sqrt 3)) ^ 2) / 4 + 3 =
        (71367 : ℝ) / 2 := by
    rw [hprod1, hprod2]
    calc
      (-6 + (189 - 109 * Real.sqrt 3) ^ 2 + (189 + 109 * Real.sqrt 3) ^ 2) / 4 + 3
        = 17862 + (11881 : ℝ) / 2 * Real.sqrt 3 ^ 2 := by ring
      _ = (71367 : ℝ) / 2 := by rw [sqrt_three_sq]; norm_num
  rw [hval]
  norm_num

/-- Sharp bounds refuting the paper's numerical approximations $\beta \approx 14.928$,
$\log_{10}(\beta) \approx 1.1739$, and $\log_{10}((15 + 7\sqrt{3})/4) \approx 0.253$. -/
theorem erratum_growth_constants :
    betaRoot < 1393 / 100 ∧
      Real.log betaRoot / Real.log 10 < 115 / 100 ∧
      (83 : ℝ) / 100 < Real.log ((15 + 7 * Real.sqrt 3) / 4) / Real.log 10 := by
  refine ⟨?_, log10_betaRoot_bounds.2, log10_prefactor_bounds.1⟩
  rw [betaRoot_def]; linarith [sqrt_three_lt_693_400]

/-- Verification that $A_{\mathbb{Z}}(2) = 1317$ has $4$ base-10 digits rather than $3$, while
$B_{\mathbb{Z}}(2) = 755$ has $3$ base-10 digits. -/
theorem erratum_table2_digit_count :
    genIntA 2 = 1317 ∧
      (Nat.digits 10 (genIntA 2).toNat).length = 4 ∧
      (Nat.digits 10 (genIntA 2).toNat).length ≠ 3 ∧
      (Nat.digits 10 (genIntB 2).toNat).length = 3 := by
  have ha2 : genIntA 2 = 1317 := congrArg (fun t ↦ t.1) table_1_solutions.2.1
  have hb2 : genIntB 2 = 755 := congrArg (fun t ↦ t.2.1) table_1_solutions.2.1
  have hlenA : (Nat.digits 10 (genIntA 2).toNat).length = 4 :=
    nat_digits_length_of_int_eq ha2 (by norm_num) (by norm_num)
  have hlenB : (Nat.digits 10 (genIntB 2).toNat).length = 3 :=
    nat_digits_length_of_int_eq hb2 (by norm_num) (by norm_num)
  exact ⟨ha2, hlenA, by omega, hlenB⟩

end Papers.arxiv_2506_19173
