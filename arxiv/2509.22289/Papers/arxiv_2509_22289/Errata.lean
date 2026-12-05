module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Nagai, "Beyond the Euler--Mascheroni
   Constant: A Family of Functionals", arXiv:2509.22289 (v1), https://arxiv.org/abs/2509.22289.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22289.Defs
public import Papers.arxiv_2509_22289.Generating
public import Papers.arxiv_2509_22289.Identities
public import Papers.arxiv_2509_22289.TrigSeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Machine-Checked Counterexamples to Preprint Errata (`arXiv:2509.22289v1`)

This module proves explicit, self-contained counterexamples to each discrepancy identified in
`backup00_beyond_gamma_v1.0.tex` (`arXiv:2509.22289v1`):

1. **Proposition 2.1 (sign error)**: at $n = 1, x = 1/2$, the paper's unflipped integral expression
   $H_n - \log(2\pi x) - n \int_0^1 (1 - u)^{n-1}\log(2\sin(\pi x u))\,du$ (`gPaperIntegral`)
   differs from $g_n(x)$ by $2(1 - \log\pi) < 0$ (`erratum_prop_integral_sign`).
2. **Proposition 2.1 & Corollary 2.5 (domain omission)**: at $x = 2 > 1$, the defining series of
   $g_1(2)$ diverges (`erratum_prop_integral_domain`).
3. **Proposition 2.3 (extraneous $-1$)**: for all $n \ge 1$ and $0 < x < 1$, both right-hand
   expressions of Proposition 2.3 exceed $x\,g_n'(x)$ by $-1 \ne 0$
   (`erratum_prop_differential_const`).
4. **Proposition 2.4 (sign error)**: for all $n \ge 1$ and $0 < x < 1$, the paper's ladder
   right-hand side with $+\frac{1}{n+1}$ exceeds $g_{n+1}(x) - g_n(x)$ by $\frac{2}{n+1} > 0$
   (`erratum_prop_ladder_sign`).
5. **Section 3 cotangent display (missing factor of $\pi$)**: at $z = 1/4$, replacing
   $\pi^{2m} z^{2m-1}$ by $(\pi z)^{2m-1}$ gives $5 - 4/\pi \ne \pi = \pi\cot(\pi/4)$
   (`erratum_section3_cotangent_pi_factor`).
6. **Proposition 4.1 (sign error)**: at $x = 1/2, z = 1/2$, the paper's generating-function
   right-hand side differs from $\sum_{n=0}^\infty g_{n+1}(1/2)(1/2)^{n+1}$ by
   $-2\log(\pi/4) > 0$ (`erratum_prop_generating_sign`).
7. **Appendix Table 1 (numerical sign error)**: Table 1 lists negative values for
   $(n, x) \in \{(2, 0.5), (3, 0.5), (2, 1.0)\}$, whereas $g_2(1/2) > 0$, $g_3(1/2) > 0$, and
   $g_2(1) \ge 0$ (`erratum_appendix_table_pos`).

## Main declarations

* `Papers.arxiv_2509_22289.erratum_prop_integral_sign`
* `Papers.arxiv_2509_22289.erratum_prop_integral_domain`
* `Papers.arxiv_2509_22289.erratum_prop_differential_const`
* `Papers.arxiv_2509_22289.erratum_prop_ladder_sign`
* `Papers.arxiv_2509_22289.erratum_section3_cotangent_pi_factor`
* `Papers.arxiv_2509_22289.erratum_prop_generating_sign`
* `Papers.arxiv_2509_22289.erratum_appendix_table_pos`
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2509_22289

/-! ### 1. Proposition 2.1: Sign Error in Integral Representation -/

/-- Counterexample to Proposition 2.1 of `arXiv:2509.22289v1`: at $n = 1, x = 1/2$, the paper's
unflipped integral formula `gPaperIntegral 1 (1 / 2)` is strictly less than `g 1 (1 / 2)`
(differing by $2(1 - \log\pi) < 0$). -/
theorem erratum_prop_integral_sign :
    gPaperIntegral 1 (1 / 2) < g 1 (1 / 2) ∧ gPaperIntegral 1 (1 / 2) ≠ g 1 (1 / 2) := by
  have heq := gPaperIntegral_eq (by decide : 1 ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hharm : (harmonic 1 : ℝ) = 1 := by simp [harmonic_succ, harmonic_zero]
  have harg : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have hlog : 1 < Real.log Real.pi := by
    rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_trans hexp Real.pi_gt_three
  have hlt : gPaperIntegral 1 (1 / 2) < g 1 (1 / 2) := by
    rw [heq, hharm, harg]
    linarith
  exact ⟨hlt, hlt.ne⟩

/-! ### 2. Proposition 2.1 & Corollary 2.5: Divergence for $x > 1$ -/

private lemma one_le_riemannZeta_two_mul_add_one_re (k : ℕ) :
    1 ≤ (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re := by
  have hs : (1 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < 2 * (k + 1))
  have hsC : 1 < (((2 * (k + 1) : ℕ) : ℝ) : ℂ).re := by simpa using hs
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hsC
  have hsum : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (2 * (k + 1)))⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2 * (k + 1))).mpr (by omega))
    exact h.congr fun m ↦ by push_cast; rw [one_div]
  have hcast : ∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + 1) ^ (((2 * (k + 1) : ℕ) : ℝ) : ℂ) =
      ((∑' m : ℕ, ((m + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    have hnat : (((2 * (k + 1) : ℕ) : ℝ) : ℂ) = ((2 * (k + 1) : ℕ) : ℂ) := by norm_cast
    rw [hnat, Complex.cpow_natCast]
    push_cast
    rw [one_div]
  rw [hz, hcast, Complex.ofReal_re]
  calc (1 : ℝ) = (((0 : ℕ) + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ := by simp
    _ ≤ ∑' m : ℕ, ((m + 1 : ℝ) ^ (2 * (k + 1)))⁻¹ := hsum.le_tsum 0 (fun m _ ↦ by positivity)

private lemma nat_poly_le_four_pow (k : ℕ) : (k + 1) * (2 * k + 3) ≤ 4 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc (k + 1 + 1) * (2 * (k + 1) + 3)
        ≤ 4 * ((k + 1) * (2 * k + 3)) := by nlinarith
      _ ≤ 4 * 4 ^ (k + 1) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 1 + 1) := by ring

/-- Counterexample to the unrestricted domain $x > 0$ stated in Proposition 2.1 and Corollary 2.5
of `arXiv:2509.22289v1`: at $n = 1, x = 2$, the terms of the defining series of $g_1(2)$ are bounded
below by $1$, so the series diverges. -/
theorem erratum_prop_integral_domain :
    ¬ Summable fun k : ℕ ↦
      (((2 * (k + 1)).factorial : ℝ) /
        (((k + 1 : ℝ) * ((2 * (k + 1) + 1).factorial : ℝ)))) *
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * (2 : ℝ) ^ (2 * (k + 1)) := by
  intro hsum
  have hlim := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (1 / 2) (by norm_num)
  have hge1 : 1 ≤ (((2 * (N + 1)).factorial : ℝ) /
      (((N + 1 : ℝ) * ((2 * (N + 1) + 1).factorial : ℝ)))) *
      (riemannZeta ((2 * (N + 1) : ℕ) : ℝ)).re * (2 : ℝ) ^ (2 * (N + 1)) := by
    have hfac : ((2 * (N + 1) + 1).factorial : ℝ) =
        ((2 * N + 3 : ℕ) : ℝ) * ((2 * (N + 1)).factorial : ℝ) := by
      have heq : 2 * (N + 1) + 1 = (2 * N + 2) + 1 := by omega
      have heq2 : 2 * (N + 1) = 2 * N + 2 := by omega
      rw [heq, Nat.factorial_succ, heq2, Nat.cast_mul]
    have hfac_ne : ((2 * (N + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hratio : (((2 * (N + 1)).factorial : ℝ) /
        (((N + 1 : ℝ) * ((2 * (N + 1) + 1).factorial : ℝ)))) =
        1 / (((N : ℝ) + 1) * (2 * (N : ℝ) + 3)) := by
      rw [hfac]
      push_cast
      field_simp [hfac_ne]
    have hpow : (2 : ℝ) ^ (2 * (N + 1)) = (4 : ℝ) ^ (N + 1) := by
      rw [pow_mul]
      norm_num
    have hpoly : ((N : ℝ) + 1) * (2 * (N : ℝ) + 3) ≤ (4 : ℝ) ^ (N + 1) := by
      exact_mod_cast nat_poly_le_four_pow N
    have h1 : 1 ≤ (1 / (((N : ℝ) + 1) * (2 * (N : ℝ) + 3))) * (4 : ℝ) ^ (N + 1) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hz := one_le_riemannZeta_two_mul_add_one_re N
    rw [hratio, hpow]
    nlinarith [show (0 : ℝ) ≤ 1 / (((N : ℝ) + 1) * (2 * (N : ℝ) + 3)) by positivity,
      show (0 : ℝ) ≤ (4 : ℝ) ^ (N + 1) by positivity]
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hlt
  linarith

/-! ### 3. Proposition 2.3: Extraneous $-1$ in Differential Form -/

/-- Counterexample to Proposition 2.3 of `arXiv:2509.22289v1`: for every $n \ge 1$ and
$0 < x < 1$, both right-hand expressions stated in Proposition 2.3 differ from $x\,g_n'(x)$ by
$-1 \ne 0$. -/
theorem erratum_prop_differential_const {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x * deriv (g n) x ≠
      2 * (n.factorial : ℝ) *
        (∑' k : ℕ, (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
          (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1))) - 1) ∧
    (x * deriv (g n) x ≠
      -(n : ℝ) * (∫ u in (0 : ℝ)..1,
        (1 - u) ^ (n - 1) * (Real.pi * x * u * Real.cot (Real.pi * x * u))) - 1) := by
  refine ⟨?_, ?_⟩
  · rw [x_mul_deriv_g_eq_series n (abs_lt.mpr ⟨by linarith, hx1⟩)]
    linarith
  · rw [x_mul_deriv_g_eq_integral hn hx0 hx1]
    linarith

/-! ### 4. Proposition 2.4: Sign Error in Ladder Relation -/

/-- Counterexample to Proposition 2.4 of `arXiv:2509.22289v1`: for every $n \ge 1$ and
$0 < x < 1$, the paper's ladder right-hand side with $+\frac{1}{n+1}$ is strictly greater than
$g_{n+1}(x) - g_n(x)$ (differing by $\frac{2}{n+1} > 0$). -/
theorem erratum_prop_ladder_sign {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    g (n + 1) x - g n x <
      (1 / ((n : ℝ) + 1)) -
        ∫ u in (0 : ℝ)..1,
          (((n + 1 : ℕ) : ℝ) * (1 - u) ^ n - (n : ℝ) * (1 - u) ^ (n - 1)) *
            Real.log (2 * Real.sin (Real.pi * x * u)) := by
  rw [g_succ_sub_g_integral hn hx0 hx1]
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-! ### 5. Section 3 Cotangent Display: Missing Factor of $\pi$ -/

/-- Counterexample to the cotangent display in Section 3 of `arXiv:2509.22289v1`: writing
$(\pi z)^{2m-1}$ instead of $\pi^{2m} z^{2m-1}$ evaluates at $z = 1/4$ to $5 - 4/\pi$, which does
not equal $\pi\cot(\pi/4) = \pi$. -/
theorem erratum_section3_cotangent_pi_factor :
    (1 / (1 / 4 : ℝ) +
      ∑' k : ℕ,
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * (Real.pi * (1 / 4 : ℝ)) ^ (2 * k + 1)) ≠
      Real.pi * Real.cot (Real.pi * (1 / 4 : ℝ)) := by
  have hcot := (hasSum_bernoulli_cot (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)).div_const Real.pi
  have hrew :
      (fun k : ℕ ↦
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * (Real.pi * (1 / 4 : ℝ)) ^ (2 * k + 1)) =
      (fun k : ℕ ↦
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * Real.pi ^ (2 * (k + 1)) * (1 / 4 : ℝ) ^ (2 * k + 1) /
          Real.pi) := by
    ext k
    rw [mul_pow, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ Real.pi (2 * k + 1)]
    field_simp [Real.pi_ne_zero]
  rw [hrew, hcot.tsum_eq]
  have hcot_val : Real.cot (Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (by positivity)
  rw [hcot_val]
  intro heq
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hmul : (1 / (1 / 4 : ℝ) + (Real.pi * 1 - 1 / (1 / 4 : ℝ)) / Real.pi) * Real.pi =
      (Real.pi * 1) * Real.pi := congrArg (· * Real.pi) heq
  have hsimp : (1 / (1 / 4 : ℝ) + (Real.pi * 1 - 1 / (1 / 4 : ℝ)) / Real.pi) * Real.pi =
      5 * Real.pi - 4 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hsimp] at hmul
  nlinarith

/-! ### 6. Proposition 4.1: Sign Error in Generating Function -/

/-- Counterexample to Proposition 4.1 of `arXiv:2509.22289v1`: at $x = 1/2, z = 1/2$, the paper's
generating-function expression with negated leading terms exceeds
$\sum_{n=0}^\infty g_{n+1}(1/2)(1/2)^{n+1}$ by $-2\log(\pi/4) > 0$. -/
theorem erratum_prop_generating_sign :
    (∑' n : ℕ, g (n + 1) (1 / 2) * (1 / 2 : ℝ) ^ (n + 1)) <
      -((1 / 2 : ℝ) / (1 - 1 / 2)) * Real.log (2 * Real.pi * (1 / 2)) -
        Real.log (1 - 1 / 2) / (1 - 1 / 2) -
        ∫ u in (0 : ℝ)..1,
          Real.log (2 * Real.sin (Real.pi * (1 / 2) * u)) *
            ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * (1 - u)) ^ 2) := by
  have hgen := (hasSum_g_mul_pow_real (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : |(1 / 2 : ℝ)| < 1)).tsum_eq
  have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
  have hlog_neg : Real.log (Real.pi / 4) < 0 :=
    Real.log_neg (by positivity) hpi4
  have hlog_eq : Real.log (2 * Real.pi * (1 / 2 : ℝ)) + 2 * Real.log (1 - 1 / 2 : ℝ) =
      Real.log (Real.pi / 4) := by
    have h1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    have h2 : (1 - 1 / 2 : ℝ) = 1 / 2 := by ring
    rw [h1, h2, show Real.pi / 4 = Real.pi * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) by ring,
      Real.log_mul Real.pi_ne_zero (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hgen]
  have halg1 :
      (1 / 2 : ℝ) / (1 - 1 / 2) * Real.log (2 * Real.pi * (1 / 2)) +
        Real.log (1 - 1 / 2) / (1 - 1 / 2) =
      Real.log (Real.pi / 4) := by
    have hden : (1 - 1 / 2 : ℝ) = 1 / 2 := by ring
    rw [hden]
    linarith
  have halg2 :
      -((1 / 2 : ℝ) / (1 - 1 / 2)) * Real.log (2 * Real.pi * (1 / 2)) -
        Real.log (1 - 1 / 2) / (1 - 1 / 2) =
      -Real.log (Real.pi / 4) := by
    have hden : (1 - 1 / 2 : ℝ) = 1 / 2 := by ring
    rw [hden]
    linarith
  linarith

/-! ### 7. Appendix Table 1: Positivity Refuting Negative Table Entries -/

/-- Counterexample to Appendix Table 1 of `arXiv:2509.22289v1`: the table reports negative values
$-0.0619$, $-0.0597$, and $-0.1639$ for $(2, 0.5)$, $(3, 0.5)$, and $(2, 1.0)$, whereas
$g_2(1/2) > 0$, $g_3(1/2) > 0$, and $g_2(1) \ge 0$. -/
theorem erratum_appendix_table_pos :
    0 < g 2 (1 / 2) ∧ 0 < g 3 (1 / 2) ∧ 0 ≤ g 2 1 :=
  ⟨g_pos 2 (by norm_num) (by norm_num),
   g_pos 3 (by norm_num) (by norm_num),
   g_nonneg 2 1⟩

end Papers.arxiv_2509_22289
