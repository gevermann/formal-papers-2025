module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meryem Bouzeraib, Ali Boussayoud, Salah
   Boulaaras, "The new combinatorial identities of symmetric functions", arXiv:2504.20219,
   https://arxiv.org/abs/2504.20219. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20219.NumberConvolutions
public import Papers.arxiv_2504_20219.PolynomialConvolutions

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:2504.20219v1`)

This module provides explicit counterexamples over $\mathbb{Q}$, $\mathbb{R}$, and $\mathbb{C}$ for
all 16 statement discrepancies in Bouzeraib, Boussayoud, and Boulaaras, *"The new combinatorial
identities of symmetric functions"* (`arXiv:2504.20219v1`), together with `nonvacuity_witnesses`
verifying joint satisfiability of all main theorem hypotheses on non-degenerate inputs.

## Main declarations

* `Papers.arxiv_2504_20219.erratum_sec1_rem1_rem2_degree_two_subscript`,
  `Papers.arxiv_2504_20219.erratum_sec1_lem2_egf_denom_typo`,
  `Papers.arxiv_2504_20219.erratum_sec1_def4_binet_repeat`,
  `Papers.arxiv_2504_20219.erratum_sec1_def5_binet_sign`: Section 1 counterexamples.
* `Papers.arxiv_2504_20219.erratum_sec2_cor1_eq2_fib_for_lucas`,
  `Papers.arxiv_2504_20219.erratum_sec2_cor4_eq2_var_typo`: Section 2 counterexamples.
* `Papers.arxiv_2504_20219.erratum_sec3_thm5_genocchi_rhs_and_index`,
  `Papers.arxiv_2504_20219.erratum_sec3_thm7_eq2_bernoulli_factor_and_sign`,
  `Papers.arxiv_2504_20219.erratum_sec3_thm8_bernoulli_eq1_and_eq2`: Section 3.1 counterexamples.
* `Papers.arxiv_2504_20219.erratum_sec3_case1_cor1_cor2_var_typo`,
  `Papers.arxiv_2504_20219.erratum_sec3_case1_cor3_genocchi_index_and_rhs`,
  `Papers.arxiv_2504_20219.erratum_sec3_case1_cor4_unfiltered_and_lucas_rhs`,
  `Papers.arxiv_2504_20219.erratum_sec3_case1_cor5_sq_discriminant`,
  `Papers.arxiv_2504_20219.erratum_sec3_case1_cor6_bernoulli_parenthesis`,
  `Papers.arxiv_2504_20219.erratum_sec3_case2_corollaries_typos`: Section 3.2 counterexamples.
* `Papers.arxiv_2504_20219.erratum_sec4_case1_cor1_and_case2_cor2_cor3`: Section 4.2
  counterexamples.
* `Papers.arxiv_2504_20219.nonvacuity_witnesses`: joint non-vacuity of all main theorem
  hypotheses over $\mathbb{Q}$ and $\mathbb{R}$.

## Source correspondence

- `main.tex`:
  - Section 1, Remarks 1 and 2 (`main.tex:163, 179`): `erratum_sec1_rem1_rem2_degree_two_subscript`
  - Section 1, Lemma 2 (`main.tex:203–204`): `erratum_sec1_lem2_egf_denom_typo`
  - Section 1, Definition 4 Binet formulas (`main.tex:241–243`): `erratum_sec1_def4_binet_repeat`
  - Section 1, Definition 5 Binet formulas (`main.tex:269–274`): `erratum_sec1_def5_binet_sign`
  - Section 2.2, Case 1, Corollary 1 (`main.tex:400`): `erratum_sec2_cor1_eq2_fib_for_lucas`
  - Section 2.2, Case 2, Corollary 4 (`main.tex:433`):
    `erratum_sec2_cor4_eq2_var_typo`
  - Section 3.1, Theorem 5 (`main.tex:520`):
    `erratum_sec3_thm5_genocchi_rhs_and_index`
  - Section 3.1, Theorem 7 (`main.tex:591`, `\eqref{dw}`):
    `erratum_sec3_thm7_eq2_bernoulli_factor_and_sign`
  - Section 3.1, Theorem 8 (`main.tex:626–631`, `\eqref{wcx}`, `\eqref{qm}`):
    `erratum_sec3_thm8_bernoulli_eq1_and_eq2`
  - Section 3.2, Case 1, Corollaries 1–6 (`main.tex:699–734`):
    `erratum_sec3_case1_cor1_cor2_var_typo`, `erratum_sec3_case1_cor3_genocchi_index_and_rhs`,
    `erratum_sec3_case1_cor4_unfiltered_and_lucas_rhs`, `erratum_sec3_case1_cor5_sq_discriminant`,
    `erratum_sec3_case1_cor6_bernoulli_parenthesis`
  - Section 3.2, Case 2, Corollaries 1 and 3–6 (`main.tex:754–799`):
    `erratum_sec3_case2_corollaries_typos`
  - Section 4.2, Case 1 Corollary 1 and Case 2 Corollaries 2–3 (`main.tex:928–979`):
    `erratum_sec4_case1_cor1_and_case2_cor2_cor3`

## Formalization Notes

See `README.md#formalization-notes` for the full itemized catalogue of all 16 source
discrepancies paired with the counterexamples below and their repaired theorems.
-/

public section

namespace Papers.arxiv_2504_20219

open Finset Nat

section Helpers

private lemma symmPhi_two {R : Type*} [Semiring R] (x₁ x₂ : R) :
    symmPhi x₁ x₂ 2 = x₁ ^ 2 + x₂ ^ 2 :=
  symmPhi_def x₁ x₂ 2

private lemma sub_two_index_zero_and_neg {m : ℕ} (hm : 2 ≤ m) :
    (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) = 0) ∧
    (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) < 0) := by
  refine ⟨⟨m - 2, ?_, by omega⟩, ⟨m, ?_, by omega⟩⟩
  · rw [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    change m % 2 = (m - 2) % 2
    omega
  · rw [mem_filter, mem_range]
    exact ⟨by omega, Nat.ModEq.rfl⟩

end Helpers

/-! ### Section 1 Errata -/

section Section1Errata

/-- Counterexamples over $\mathbb{Q}$ showing that fixing the symmetric-polynomial degree subscript
to $2$ ($S_n(x_1 + x_2) = h_2(x_1, x_2)$ and $\phi_n(x_1 + x_2) = p_2(x_1, x_2)$) fails at $n = 1$
($2 \neq 3$ for $(x_1, x_2) = (1, 1)$ and $3 \neq 5$ for $(x_1, x_2) = (2, 1)$). -/
theorem erratum_sec1_rem1_rem2_degree_two_subscript :
    (∃ (x₁ x₂ : ℚ) (n : ℕ), 1 ≤ n ∧
      symmSA x₁ x₂ n ≠ MvPolynomial.eval ![x₁, x₂] (MvPolynomial.hsymm (Fin 2) ℚ 2)) ∧
    (∃ (x₁ x₂ : ℚ) (n : ℕ), 1 ≤ n ∧
      symmPhi x₁ x₂ n ≠ MvPolynomial.eval ![x₁, x₂] (MvPolynomial.psum (Fin 2) ℚ 2)) := by
  refine ⟨⟨1, 1, 1, le_rfl, ?_⟩, ⟨2, 1, 1, le_rfl, ?_⟩⟩
  · rw [← symmSA_eq_eval_hsymm]
    simp [symmSA_def]
  · rw [← symmPhi_eq_eval_psum, symmPhi_one, symmPhi_two]
    norm_num

/-- Counterexamples over $\mathbb{Q}$ (formal exponential generating series) and $\mathbb{C}$
(convergent `HasSum` series) showing that replacing the denominator $x_1 - x_2$ by $e_1 - e_2$ in
the exponential generating series of $S_{n-1}(x_1 + x_2)$ fails at $(x_1, x_2) = (3, 1)$ even when
$e_1 = x_1 + x_2 = 4$ and $e_2 = x_1 x_2 = 3$ ($e_1 \neq e_2$). -/
theorem erratum_sec1_lem2_egf_denom_typo :
    (∃ (x₁ x₂ e₁ e₂ : ℚ), x₁ ≠ x₂ ∧ e₁ ≠ e₂ ∧ e₁ = x₁ + x₂ ∧ e₂ = x₁ * x₂ ∧
      egfSymmS x₁ x₂ ≠
        (e₁ - e₂)⁻¹ •
          (PowerSeries.rescale x₁ (PowerSeries.exp ℚ) -
            PowerSeries.rescale x₂ (PowerSeries.exp ℚ))) ∧
    (∃ (x₁ x₂ e₁ e₂ z : ℂ), x₁ ≠ x₂ ∧ e₁ ≠ e₂ ∧ e₁ = x₁ + x₂ ∧ e₂ = x₁ * x₂ ∧ z ≠ 0 ∧
      ¬ HasSum (fun n : ℕ ↦ symmS x₁ x₂ ((n : ℤ) - 1) * (z ^ n / (n.factorial : ℂ)))
          ((Complex.exp (x₁ * z) - Complex.exp (x₂ * z)) / (e₁ - e₂))) := by
  refine ⟨⟨3, 1, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨3, 1, 4, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · intro h
    rw [egfSymmS_def] at h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp [PowerSeries.coeff_egf, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at h1
    norm_num at h1
  · intro hbad
    have hgood := hasSum_symmS_mul_pow_div_factorial (x₁ := (3 : ℂ)) (x₂ := (1 : ℂ))
      (by norm_num) (1 : ℂ)
    have heq := hgood.unique hbad
    norm_num at heq
    have hexp_eq : Complex.exp 3 = Complex.exp 1 := by linear_combination -2 * heq
    have hreal : Real.exp 3 = Real.exp 1 := by
      have hc : ((Real.exp 3 : ℝ) : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_exp] using hexp_eq
      exact Complex.ofReal_injective hc
    exact (Real.exp_strictMono (by norm_num : (1 : ℝ) < 3)).ne' hreal

/-- Counterexample showing that repeating the root $\lambda_1 = \frac{y + \sqrt{y^2 + 4t}}{2}$
for both characteristic roots in the bivariate Lucas Binet formula fails already at
$y = 1, t = 1, n = 1$ over $\mathbb{R}$ ($1 + \sqrt{5} \neq 1$). -/
theorem erratum_sec1_def4_binet_repeat :
    ∃ (y t : ℝ) (n : ℕ), 0 < y ^ 2 + 4 * t ∧ 1 ≤ n ∧
      let lam1 : ℝ := (y + √(y ^ 2 + 4 * t)) / 2
      lam1 ^ n + lam1 ^ n ≠ bivLucas y t n := by
  refine ⟨1, 1, 1, by norm_num, le_rfl, ?_⟩
  simp only [pow_one, bivLucas_one]
  intro h
  have hsqrt : 0 < √((1 : ℝ) ^ 2 + 4 * 1) := Real.sqrt_pos.mpr (by norm_num)
  have h0 : √((1 : ℝ) ^ 2 + 4 * 1) = 0 := by linear_combination h
  exact hsqrt.ne' h0

/-- Counterexample showing that the bivariate Lucas-balancing Binet formula
$\frac{1}{2}(\lambda_1^n - \lambda_2^n)$ fails at $y = 1, t = 1, n = 1$ ($\sqrt{8} \neq 3$), and
that repeating $\lambda_2 = 3y + \sqrt{9y^2 - t}$ with a plus sign also fails at $n = 1$
($3 + \sqrt{8} \neq 3$). -/
theorem erratum_sec1_def5_binet_sign :
    (∃ (y t : ℝ) (n : ℕ), 0 < 9 * y ^ 2 - t ∧ 1 ≤ n ∧
      let lam1 : ℝ := 3 * y + √(9 * y ^ 2 - t)
      let lam2 : ℝ := 3 * y - √(9 * y ^ 2 - t)
      (lam1 ^ n - lam2 ^ n) / 2 ≠ bivLucasBalancing y t n) ∧
    (∃ (y t : ℝ) (n : ℕ), 0 < 9 * y ^ 2 - t ∧ 1 ≤ n ∧
      let lam1 : ℝ := 3 * y + √(9 * y ^ 2 - t)
      let lam2Rep : ℝ := 3 * y + √(9 * y ^ 2 - t)
      (lam1 ^ n + lam2Rep ^ n) / 2 ≠ bivLucasBalancing y t n) := by
  refine ⟨⟨1, 1, 1, by norm_num, le_rfl, ?_⟩, ⟨1, 1, 1, by norm_num, le_rfl, ?_⟩⟩
  · simp only [pow_one, bivLucasBalancing_one]
    intro h
    have hlt : √(9 * (1 : ℝ) ^ 2 - 1) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h3 : √(9 * (1 : ℝ) ^ 2 - 1) = 3 := by linear_combination h
    exact hlt.ne h3
  · simp only [pow_one, bivLucasBalancing_one]
    intro h
    have hpos : 0 < √(9 * (1 : ℝ) ^ 2 - 1) := Real.sqrt_pos.mpr (by norm_num)
    have h0 : √(9 * (1 : ℝ) ^ 2 - 1) = 0 := by linear_combination h
    exact hpos.ne' h0

end Section1Errata

/-! ### Section 2 Errata -/

section Section2Errata

/-- Counterexample showing that replacing $L_n(y, t)$ by $F_n(y, t)$ in the binomial convolution
of $L_{n-k}(y, t)$ and $L_k(y, t)$ fails over $\mathbb{Q}$ at $y = 1, t = 1, n = 2$ ($14 \neq 6$).
-/
theorem erratum_sec2_cor1_eq2_fib_for_lucas :
    ∃ (y t : ℚ) (n : ℕ), 1 ≤ n ∧
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) * bivLucas y t (n - k) * bivLucas y t k ≠
        2 ^ n * bivFibonacci y t n + 2 * y ^ n := by
  refine ⟨1, 1, 2, by decide, ?_⟩
  simp [sum_range_succ]
  norm_num

/-- Counterexample showing that printing $B^*_{n+1}(x, y)$ instead of $B^*_{n+1}(y, t)$ in the
ordinary convolution of bivariate Lucas-balancing sequences fails over $\mathbb{Q}$ both for
general $x \neq y$ at $(y, t, x, n) = (1, 5, 0, 1)$ ($12 \neq 6$) and on the diagonal $x = y$ at
$(y, t, n) = (2, 5, 2)$ ($340 \neq 343$). -/
theorem erratum_sec2_cor4_eq2_var_typo :
    (∃ (y t x : ℚ) (n : ℕ), x ≠ y ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1), 2 * bivLucasBalancing y t (n - k) * bivLucasBalancing y t k ≠
        (n + 1 : ℚ) * bivLucasBalancing y t n + bivBalancing x y (n + 1)) ∧
    (∃ (y t : ℚ) (n : ℕ), t ≠ y ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1), 2 * bivLucasBalancing y t (n - k) * bivLucasBalancing y t k ≠
        (n + 1 : ℚ) * bivLucasBalancing y t n + bivBalancing y y (n + 1)) := by
  refine ⟨⟨1, 5, 0, 1, by norm_num, le_rfl, ?_⟩, ⟨2, 5, 2, by norm_num, by decide, ?_⟩⟩
  · simp [sum_range_succ]
    norm_num
  · simp [sum_range_succ]
    norm_num

end Section2Errata

/-! ### Section 3.1 Errata -/

section Section3MainErrata

/-- Domain and algebraic counterexample for the divided Genocchi convolution over $\mathbb{Q}$:
the printed denominator $m - k - 2$ vanishes at $k = m - 2$ and is negative at $k = m$ for every
$m \ge 2$, and keeping the stray factor $(x_1 - x_2)^2$ on the right-hand side of the
index-repaired $m + 2 - k$ sum fails at $x_1 = 2, x_2 = 0, m = 1$ ($-4 \neq -16$). -/
theorem erratum_sec3_thm5_genocchi_rhs_and_index :
    (∀ m : ℕ, 2 ≤ m →
      (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) = 0) ∧
      (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) < 0)) ∧
    (∃ (x₁ x₂ : ℚ) (m : ℕ), x₁ ≠ x₂ ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * (x₁ - x₂) ^ (m - k) *
            (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) ≠
        -2 * (x₁ - x₂) ^ 2 * (x₁ + x₂) ^ m) := by
  refine ⟨fun m hm ↦ sub_two_index_zero_and_neg hm,
    ⟨2, 0, 1, by norm_num, le_rfl, ?_⟩⟩
  rw [Finset.sum_filter]
  simp [Nat.ModEq, sum_range_succ]
  norm_num

/-- Counterexample showing that in the weighted Bernoulli convolution over $\mathbb{Q}$, omitting
$(1 - 2^{n-k})$ and negating the right-hand side fails at $x_1 = 2, x_2 = 0, n = 2$
($-64/3 \neq 8$), as does either discrepancy individually ($-64/3 \neq -8$ and $-8 \neq 8$). -/
theorem erratum_sec3_thm7_eq2_bernoulli_factor_and_sign :
    (∃ (x₁ x₂ : ℚ) (n : ℕ), x₁ ≠ x₂ ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * (x₁ - x₂) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
            _root_.bernoulli (n - k) ≠
        -(n : ℚ) * (1 - (n : ℚ)) * (x₁ - x₂) ^ 2 * (x₁ + x₂) ^ (n - 2)) ∧
    (∃ (x₁ x₂ : ℚ) (n : ℕ), x₁ ≠ x₂ ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * (x₁ - x₂) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
            _root_.bernoulli (n - k) ≠
        (n : ℚ) * (1 - (n : ℚ)) * (x₁ - x₂) ^ 2 * (x₁ + x₂) ^ (n - 2)) ∧
    (∃ (x₁ x₂ : ℚ) (n : ℕ), x₁ ≠ x₂ ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * (x₁ - x₂) ^ (n - k) * (1 - 2 ^ (n - k)) *
            ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) *
            _root_.bernoulli (n - k) ≠
        -(n : ℚ) * (1 - (n : ℚ)) * (x₁ - x₂) ^ 2 * (x₁ + x₂) ^ (n - 2)) := by
  refine ⟨⟨2, 0, 2, by norm_num, by decide, ?_⟩, ⟨2, 0, 2, by norm_num, by decide, ?_⟩,
    ⟨2, 0, 2, by norm_num, by decide, ?_⟩⟩
  · simp [sum_range_succ, symmPhi_two, bernoulli_two]
    norm_num
  · simp [sum_range_succ, symmPhi_two, bernoulli_two]
    norm_num
  · simp [sum_range_succ, symmPhi_two, bernoulli_two]
    norm_num

/-- Domain and algebraic counterexamples for the two divided Bernoulli convolutions over
$\mathbb{Q}$: the printed denominator $m - k - 2$ vanishes at $k = m - 2$ and is negative at
$k = m$ for $m \ge 2$, the mis-parenthesized right-hand side
$2^{m+2}(\phi_{m+2}(x_1 + x_2) - 2(x_1 + x_2)^{m+2})$ with $-2(x_1 + x_2)^m$ fails at
$x_1 = 2, x_2 = 0, m = 1$ ($0 \neq -20/3$), and $(e_1 + e_2)^m$ on the right-hand side of the
second identity fails at $x_1 = 2, x_2 = 1, e_1 = 3, e_2 = 2, m = 1$ ($3 \neq 5$). -/
theorem erratum_sec3_thm8_bernoulli_eq1_and_eq2 :
    (∀ m : ℕ, 2 ≤ m →
      (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) = 0) ∧
      (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) < 0)) ∧
    (∃ (x₁ x₂ : ℚ) (m : ℕ), x₁ ≠ x₂ ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * (x₁ - x₂) ^ (m - k) *
            (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) ≠
        2 ^ (m + 2) * (symmPhi x₁ x₂ (m + 2) - 2 * (x₁ + x₂) ^ (m + 2)) /
          ((x₁ - x₂) ^ 2 * ((m : ℚ) + 2) * ((m : ℚ) + 1)) - 2 * (x₁ + x₂) ^ m) ∧
    (∃ (x₁ x₂ e₁ e₂ : ℚ) (m : ℕ),
      x₁ ≠ x₂ ∧ e₁ = x₁ + x₂ ∧ e₂ = x₁ * x₂ ∧ e₁ + e₂ ≠ x₁ + x₂ ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * (x₁ - x₂) ^ (m - k) * (2 ^ (m - k + 2) - 1) *
            (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) ≠
        (e₁ + e₂) ^ m) := by
  refine ⟨fun m hm ↦ sub_two_index_zero_and_neg hm,
    ⟨2, 0, 1, by norm_num, le_rfl, ?_⟩,
    ⟨2, 1, 3, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_⟩⟩
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, symmPhi_def, bernoulli_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num

end Section3MainErrata

/-! ### Section 3.2, Case 1 Errata (Bivariate Fibonacci and Lucas) -/

section Section3Case1Errata

/-- Counterexample showing that substituting an unbound variable $x$ for $y$ in the first two
bivariate Lucas–Genocchi convolutions fails when $x \neq y$, witnessed at
$y = 1, t = 2, x = 0, n = 3$ over both $\mathbb{Q}$ ($\delta = 3$) and $\mathbb{R}$
($-54 \neq -108$ and $-54 \neq 0$). -/
theorem erratum_sec3_case1_cor1_cor2_var_typo :
    (∃ (y t δ x : ℚ) (n : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ x ≠ y ∧ 1 ≤ n ∧
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : ℚ) * δ ^ (n - k) * (2 ^ k * bivLucas y t k + 2 * x ^ k) *
            genocchiNumber (n - k) ≠
        -(n : ℚ) * 2 ^ (n - 1) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1)) ∧
    (∃ (y t δ x : ℚ) (n : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ x ≠ y ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * δ ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * bivLucas y t k + 2 * x ^ k) * genocchiNumber (n - k) ≠
        2 * (n : ℚ) * (1 - (n : ℚ)) * (y ^ 2 + 4 * t) * x ^ (n - 2)) ∧
    (∃ (y t x : ℝ) (n : ℕ), 0 < y ^ 2 + 4 * t ∧ x ≠ y ∧ 1 ≤ n ∧
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (n - k) *
            (2 ^ k * bivLucas y t k + 2 * x ^ k) *
            algebraMap ℚ ℝ (genocchiNumber (n - k)) ≠
        -(n : ℝ) * 2 ^ (n - 1) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1)) ∧
    (∃ (y t x : ℝ) (n : ℕ), 0 < y ^ 2 + 4 * t ∧ x ≠ y ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * bivLucas y t k + 2 * x ^ k) *
            algebraMap ℚ ℝ (genocchiNumber (n - k)) ≠
        2 * (n : ℝ) * (1 - (n : ℝ)) * (y ^ 2 + 4 * t) * x ^ (n - 2)) := by
  refine ⟨⟨1, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num, by decide, ?_⟩,
    ⟨1, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num, by decide, ?_⟩,
    ⟨1, 2, 0, 3, by norm_num, by norm_num, by decide, ?_⟩,
    ⟨1, 2, 0, 3, by norm_num, by norm_num, by decide, ?_⟩⟩
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ]
    norm_num
  · simp [sum_range_succ]
    norm_num
  · rw [show (1 : ℝ) ^ 2 + 4 * 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ]
    norm_num
  · rw [show (1 : ℝ) ^ 2 + 4 * 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [sum_range_succ]
    norm_num

/-- Domain and algebraic counterexample for the divided Genocchi convolution for bivariate Lucas
sequences over $\mathbb{Q}$: the unshifted index $m - k - 2$ vanishes at $k = m - 2$ and is
negative at $k = m$ for $m \ge 2$, and both the stray $(y^2 + 4t)$ factor ($-2 \neq -18$) and the
unbound variable $x^m$ at $x = 0$ ($-2 \neq 0$) fail at $y = 1, t = 2, \delta = 3, m = 1$. -/
theorem erratum_sec3_case1_cor3_genocchi_index_and_rhs :
    (∀ m : ℕ, 2 ≤ m →
      (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) = 0) ∧
      (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) < 0)) ∧
    (∃ (y t δ : ℚ) (m : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * δ ^ (m - k) *
            (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * bivLucas y t k + 2 * y ^ k) ≠
        -2 * (y ^ 2 + 4 * t) * y ^ m) ∧
    (∃ (y t δ x : ℚ) (m : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ x ≠ y ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * δ ^ (m - k) *
            (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * bivLucas y t k + 2 * y ^ k) ≠
        -2 * (y ^ 2 + 4 * t) * x ^ m) := by
  refine ⟨fun m hm ↦ sub_two_index_zero_and_neg hm,
    ⟨1, 2, 3, 1, by norm_num, by norm_num, le_rfl, ?_⟩,
    ⟨1, 2, 3, 0, 1, by norm_num, by norm_num, by norm_num, le_rfl, ?_⟩⟩
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ]

/-- Counterexample showing that in the bivariate Lucas–Bernoulli convolutions over $\mathbb{Q}$,
omitting the parity filter $n \equiv k \pmod 2$ and writing $L_{n-1}(y, t)$ instead of
$F_{n-1}(y, t)$ on the right-hand side fails at $y = 1, t = 2, \delta = 3, n = 1$ ($0 \neq 9$ and
$6 \neq -9$), as does omitting the parity filter even with $F_{n-1}(y, t)$ restored ($6 \neq 0$
at $n = 1$ and $-27 \neq 54$ at $n = 3$). -/
theorem erratum_sec3_case1_cor4_unfiltered_and_lucas_rhs :
    (∃ (y t δ : ℚ) (n : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * δ ^ (n - k) * (2 ^ k * bivLucas y t k - 2 * y ^ k) *
            _root_.bernoulli (n - k) ≠
        (n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4 * t) * bivLucas y t (n - 1)) ∧
    (∃ (y t δ : ℚ) (n : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * δ ^ (n - k) * (1 - 2 ^ (n - k)) *
            (2 ^ k * bivLucas y t k + 2 * y ^ k) * _root_.bernoulli (n - k) ≠
        -(n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4 * t) * bivLucas y t (n - 1)) ∧
    (∃ (y t δ : ℚ) (n : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * δ ^ (n - k) * (1 - 2 ^ (n - k)) *
            (2 ^ k * bivLucas y t k + 2 * y ^ k) * _root_.bernoulli (n - k) ≠
        -(n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1)) ∧
    (∃ (y t δ : ℚ) (n : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * δ ^ (n - k) * (2 ^ k * bivLucas y t k - 2 * y ^ k) *
            _root_.bernoulli (n - k) ≠
        (n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 2) * (y ^ 2 + 4 * t) * bivFibonacci y t (n - 1)) := by
  refine ⟨⟨1, 2, 3, 1, by norm_num, by norm_num, le_rfl, ?_⟩,
    ⟨1, 2, 3, 1, by norm_num, by norm_num, le_rfl, ?_⟩,
    ⟨1, 2, 3, 1, by norm_num, by norm_num, le_rfl, ?_⟩,
    ⟨1, 2, 3, 3, by norm_num, by norm_num, by decide, ?_⟩⟩
  · simp [sum_range_succ]
    norm_num
  · simp [sum_range_succ]
    norm_num
  · simp [sum_range_succ]
    norm_num
  · simp [sum_range_succ, bernoulli_two]
    norm_num

/-- Counterexample showing that squaring $(y^2 + 4t)$ on the right-hand side of the weighted
bivariate Lucas–Bernoulli convolutions fails over $\mathbb{Q}$ at $y = 1, t = 2, \delta = 3, n = 2$
($-18 \neq -162$ and $18 \neq 162$), and that printing $x^{n-2}$ for $y^{n-2}$ also fails at
$x = 0, n = 3$ ($-54 \neq 0$). -/
theorem erratum_sec3_case1_cor5_sq_discriminant :
    (∃ (y t δ : ℚ) (n : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : ℚ) * δ ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * bivLucas y t k - 2 * y ^ k) * _root_.bernoulli (n - k) ≠
        (n : ℚ) * (1 - (n : ℚ)) * (y ^ 2 + 4 * t) ^ 2 * y ^ (n - 2)) ∧
    (∃ (y t δ x : ℚ) (n : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ x ≠ y ∧ 1 ≤ n ∧
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : ℚ) * δ ^ (n - k) * ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * bivLucas y t k - 2 * y ^ k) * _root_.bernoulli (n - k) ≠
        (n : ℚ) * (1 - (n : ℚ)) * (y ^ 2 + 4 * t) ^ 2 * x ^ (n - 2)) ∧
    (∃ (y t δ : ℚ) (n : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : ℚ) * δ ^ (n - k) * (2 ^ (n - k) - 1) * ((n : ℤ) - k - 1 : ℤ) *
            (2 ^ k * bivLucas y t k + 2 * y ^ k) * _root_.bernoulli (n - k) ≠
        -(n : ℚ) * (1 - (n : ℚ)) * (y ^ 2 + 4 * t) ^ 2 * y ^ (n - 2)) := by
  refine ⟨⟨1, 2, 3, 2, by norm_num, by norm_num, by decide, ?_⟩,
    ⟨1, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num, by decide, ?_⟩,
    ⟨1, 2, 3, 2, by norm_num, by norm_num, by decide, ?_⟩⟩
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num

/-- Domain and algebraic counterexamples for the divided bivariate Lucas–Bernoulli convolutions over
$\mathbb{Q}$: the unshifted index $m - k - 2$ vanishes at $k = m - 2$ and is negative at $k = m$
for $m \ge 2$, and at $y = 1, t = 2, \delta = 3, m = 1$ both the mis-parenthesized numerator
$2^{m+2}(L_{m+2}(y, t) - 2y^{m+2})$ ($0 \neq -7/27$, or $0 \neq 1/27$ with $2x^{m+2}$ at $x = 0$)
and the unshifted factor $2^{m-k} - 1$ in place of $2^{m-k+2} - 1$ ($0 \neq 1$) fail. -/
theorem erratum_sec3_case1_cor6_bernoulli_parenthesis :
    (∀ m : ℕ, 2 ≤ m →
      (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) = 0) ∧
      (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) < 0)) ∧
    (∃ (y t δ : ℚ) (m : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * δ ^ (m - k) *
            (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * bivLucas y t k - 2 * y ^ k) ≠
        2 ^ (m + 2) * (bivLucas y t (m + 2) - 2 * y ^ (m + 2)) /
          ((y ^ 2 + 4 * t) * ((m : ℚ) + 2) * ((m : ℚ) + 1)) - y ^ m) ∧
    (∃ (y t δ x : ℚ) (m : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ x ≠ y ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * δ ^ (m - k) *
            (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * bivLucas y t k - 2 * y ^ k) ≠
        2 ^ (m + 2) * (bivLucas y t (m + 2) - 2 * x ^ (m + 2)) /
          ((y ^ 2 + 4 * t) * ((m : ℚ) + 2) * ((m : ℚ) + 1)) - y ^ m) ∧
    (∃ (y t δ : ℚ) (m : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * (2 ^ (m - k) - 1) * δ ^ (m - k) *
            (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * bivLucas y t k + 2 * y ^ k) ≠
        y ^ m) := by
  refine ⟨fun m hm ↦ sub_two_index_zero_and_neg hm,
    ⟨1, 2, 3, 1, by norm_num, by norm_num, le_rfl, ?_⟩,
    ⟨1, 2, 3, 0, 1, by norm_num, by norm_num, by norm_num, le_rfl, ?_⟩,
    ⟨1, 2, 3, 1, by norm_num, by norm_num, le_rfl, ?_⟩⟩
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ]

end Section3Case1Errata

/-! ### Section 3.2, Case 2 Errata (Bivariate Balancing and Lucas-Balancing) -/

section Section3Case2Errata

/-- Domain and algebraic counterexamples over $\mathbb{Q}$ at $x = 1, y = 5, \delta = 2$
($\delta^2 = 9x^2 - y = 4$) for discrepancies in the bivariate balancing and Lucas-balancing number
convolutions:
1. Unshifted denominator $m - k - 2$ vanishes at $k = m - 2$ and is negative at $k = m$ for
   $m \ge 2$.
2. Stray square $(9x^2 - y)^2$ on the right-hand side of the Genocchi convolution ($-64 \neq -256$
   at $n = 2$).
3. Stray factor $4(9x^2 - y)$ in $-8(9x^2 - y)(6x)^m$ in the divided Genocchi convolution
   ($-12 \neq -192$ at $m = 1$).
4. Omitting the parity filter and the factor $2$ in $(2\delta)^{n-k}$ in the Bernoulli convolution
   ($20 \neq -16$ and $-8 \neq -16$ at $n = 2$).
5. Negating the right-hand side to $-2n(1 - n)(9x^2 - y)(6x)^{n-2}$ in the weighted Bernoulli
   convolution ($-16 \neq 16$ at $n = 2$).
6. Mis-parenthesized numerator and tail $-(6x)^m$ in the first divided Bernoulli convolution
   ($0 \neq -75/4$ at $m = 1$) and negated right-hand side $-2(6x)^m$ in the second
   ($6 \neq -12$ at $m = 1$). -/
theorem erratum_sec3_case2_corollaries_typos :
    (∀ m : ℕ, 2 ≤ m →
      (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) = 0) ∧
      (∃ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]), ((m : ℤ) - k - 2) < 0)) ∧
    (∃ (x y δ : ℚ) (n : ℕ), δ ^ 2 = 9 * x ^ 2 - y ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : ℚ) * (2 * δ) ^ (n - k) *
            (2 ^ (k + 1) * bivLucasBalancing x y k + 2 * (6 * x) ^ k) *
            genocchiNumber (n - k) ≠
        -(n : ℚ) * 2 ^ (n + 1) * (9 * x ^ 2 - y) ^ 2 * bivBalancing x y (n - 1)) ∧
    (∃ (x y δ : ℚ) (m : ℕ), δ ^ 2 = 9 * x ^ 2 - y ∧ δ ≠ 0 ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * (2 * δ) ^ (m - k) *
            (genocchiNumber (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ (k + 1) * bivLucasBalancing x y k + 2 * (6 * x) ^ k) ≠
        -8 * (9 * x ^ 2 - y) * (6 * x) ^ m) ∧
    (∃ (x y δ : ℚ) (n : ℕ), δ ^ 2 = 9 * x ^ 2 - y ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * (1 - 2 ^ (n - k)) * δ ^ (n - k) *
            (2 ^ k * bivLucasBalancing x y k + (6 * x) ^ k) * _root_.bernoulli (n - k) ≠
        -(n : ℚ) * 2 ^ (n - 1) * (9 * x ^ 2 - y) * bivBalancing x y (n - 1)) ∧
    (∃ (x y δ : ℚ) (n : ℕ), δ ^ 2 = 9 * x ^ 2 - y ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : ℚ) * (1 - 2 ^ (n - k)) * δ ^ (n - k) *
            (2 ^ (k + 1) * bivLucasBalancing x y k + 2 * (6 * x) ^ k) *
            _root_.bernoulli (n - k) ≠
        -(n : ℚ) * 2 ^ (n - 1) * (9 * x ^ 2 - y) * bivBalancing x y (n - 1)) ∧
    (∃ (x y δ : ℚ) (n : ℕ), δ ^ 2 = 9 * x ^ 2 - y ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : ℚ) * (1 - 2 ^ (n - k)) * (2 * δ) ^ (n - k) *
            ((n : ℤ) - k - 1 : ℤ) * (2 ^ k * bivLucasBalancing x y k + (6 * x) ^ k) *
            _root_.bernoulli (n - k) ≠
        -2 * (n : ℚ) * (1 - (n : ℚ)) * (9 * x ^ 2 - y) * (6 * x) ^ (n - 2)) ∧
    (∃ (x y δ : ℚ) (n : ℕ), δ ^ 2 = 9 * x ^ 2 - y ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ (range (n + 1)).filter (fun k ↦ n ≡ k [MOD 2]),
          (n.choose k : ℚ) * (1 - 2 ^ (n - k)) * (2 * δ) ^ (n - k) *
            ((n : ℤ) - k - 1 : ℤ) * (2 ^ (k + 1) * bivLucasBalancing x y k + 2 * (6 * x) ^ k) *
            _root_.bernoulli (n - k) ≠
        -2 * (n : ℚ) * (1 - (n : ℚ)) * (9 * x ^ 2 - y) * (6 * x) ^ (n - 2)) ∧
    (∃ (x y δ : ℚ) (m : ℕ), δ ^ 2 = 9 * x ^ 2 - y ∧ δ ≠ 0 ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * (2 * δ) ^ (m - k) *
            (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ k * bivLucasBalancing x y k - (6 * x) ^ k) ≠
        2 ^ (m + 2) * (bivLucasBalancing x y (m + 2) - (6 * x) ^ (m + 2)) /
          (4 * (9 * x ^ 2 - y) * ((m : ℚ) + 2) * ((m : ℚ) + 1)) - (6 * x) ^ m) ∧
    (∃ (x y δ : ℚ) (m : ℕ), δ ^ 2 = 9 * x ^ 2 - y ∧ δ ≠ 0 ∧ 1 ≤ m ∧
      ∑ k ∈ (range (m + 1)).filter (fun k ↦ m ≡ k [MOD 2]),
          (m.choose k : ℚ) * (2 ^ (m - k + 2) - 1) * (2 * δ) ^ (m - k) *
            (_root_.bernoulli (m + 2 - k) / ((m + 2 - k : ℕ) : ℚ)) *
            (2 ^ (k + 1) * bivLucasBalancing x y k + 2 * (6 * x) ^ k) ≠
        -2 * (6 * x) ^ m) := by
  refine ⟨fun m hm ↦ sub_two_index_zero_and_neg hm,
    ⟨1, 5, 2, 2, by norm_num, by norm_num, by decide, ?_⟩,
    ⟨1, 5, 2, 1, by norm_num, by norm_num, le_rfl, ?_⟩,
    ⟨1, 5, 2, 2, by norm_num, by norm_num, by decide, ?_⟩,
    ⟨1, 5, 2, 2, by norm_num, by norm_num, by decide, ?_⟩,
    ⟨1, 5, 2, 2, by norm_num, by norm_num, by decide, ?_⟩,
    ⟨1, 5, 2, 2, by norm_num, by norm_num, by decide, ?_⟩,
    ⟨1, 5, 2, 1, by norm_num, by norm_num, le_rfl, ?_⟩,
    ⟨1, 5, 2, 1, by norm_num, by norm_num, le_rfl, ?_⟩⟩
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ]
    norm_num
  · simp [sum_range_succ, bernoulli_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [Nat.ModEq, sum_range_succ, bernoulli_two]
    norm_num

end Section3Case2Errata

/-! ### Section 4 Errata -/

section Section4Errata

/-- Counterexamples over $\mathbb{Q}$ for the three polynomial-convolution specialization
discrepancies:
1. Omitting $\delta = \sqrt{y^2 + 4t}$ on the right-hand side of the bivariate Lucas–Genocchi
   polynomial convolution ($8 \neq 4$ at $y = 0, t = 1, \delta = 2, x = 0, n = 1$).
2. Printing $2^{k+1} C_k(y, t) - (6y)^k$ instead of $2^{k+1} C_k(y, t) - 2(6y)^k$ in the bivariate
   Lucas-balancing–Bernoulli polynomial convolution ($1 \neq 0$ at
   $y = 1, t = 5, \delta = 2, x = 0, n = 1$).
3. Printing $6y + (x - 2)\delta$ instead of $6y + (2x - 2)\delta$ in the bivariate
   Lucas-balancing–Euler polynomial convolution ($32 \neq 28$ at
   $y = 1, t = 5, \delta = 2, x = 1, n = 1$). -/
theorem erratum_sec4_case1_cor1_and_case2_cor2_cor3 :
    (∃ (y t δ x : ℚ) (n : ℕ), δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * δ ^ (n - k) * (2 ^ k * bivLucas y t k + 2 * y ^ k) *
            Polynomial.aeval x (Polynomial.genocchi (n - k)) ≠
        2 * (n : ℚ) * ((y + x * δ) ^ (n - 1) + (y + (x - 1) * δ) ^ (n - 1))) ∧
    (∃ (y t δ x : ℚ) (n : ℕ), δ ^ 2 = 9 * y ^ 2 - t ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * (2 * δ) ^ ((n : ℤ) - k - 1) *
            (2 ^ (k + 1) * bivLucasBalancing y t k - (6 * y) ^ k) *
            Polynomial.aeval x (Polynomial.bernoulli (n - k)) ≠
        (n : ℚ) * ((6 * y + 2 * x * δ) ^ (n - 1) - (6 * y + (2 * x - 2) * δ) ^ (n - 1))) ∧
    (∃ (y t δ x : ℚ) (n : ℕ), δ ^ 2 = 9 * y ^ 2 - t ∧ δ ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * (2 * δ) ^ (n - k) *
            (2 ^ (k + 1) * bivLucasBalancing y t k + 2 * (6 * y) ^ k) *
            Polynomial.aeval x (Polynomial.euler (n - k)) ≠
        2 * ((6 * y + 2 * δ * x) ^ n + (6 * y + (x - 2) * δ) ^ n)) := by
  refine ⟨⟨0, 1, 2, 0, 1, by norm_num, by norm_num, le_rfl, ?_⟩,
    ⟨1, 5, 2, 0, 1, by norm_num, by norm_num, le_rfl, ?_⟩,
    ⟨1, 5, 2, 1, 1, by norm_num, by norm_num, le_rfl, ?_⟩⟩
  · simp [sum_range_succ, Polynomial.aeval_genocchi]
    norm_num
  · simp [sum_range_succ, Polynomial.bernoulli_def]
    norm_num
  · simp [sum_range_succ, Polynomial.aeval_euler, Polynomial.bernoulli_def]
    norm_num

end Section4Errata

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity witnesses verifying that all hypotheses of the main theorems are
simultaneously satisfied on non-degenerate $\mathbb{Q}$ and $\mathbb{R}$ inputs:
- over $\mathbb{Q}$: $(x_1, x_2) = (3, 1)$ ($x_1 \neq x_2$, $x_1 + x_2 = 4 \neq 0$,
  $x_1 x_2 = 3 \neq 0$), $(y, t, \delta) = (1, 2, 3)$ ($\delta^2 = y^2 + 4t = 9 \neq 0$ and
  $9y^2 - t = 7 \neq 0$), and $(y, t, \delta) = (1, 5, 2)$ ($\delta^2 = 9y^2 - t = 4 \neq 0$ and
  $y^2 + 4t = 21 \neq 0$) with $n = 2 \ge 1$;
- over $\mathbb{R}$: $(y, t) = (1, 2)$ with $y^2 + 4t = 9 > 0$, $9y^2 - t = 7 > 0$,
  $9y^2 - 1 = 8 > 0$, and $n = 2 \ge 1$, together with concrete instantiated identities. -/
theorem nonvacuity_witnesses :
    (∃ (x₁ x₂ : ℚ) (n : ℕ), x₁ ≠ x₂ ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * symmS x₁ x₂ ((n : ℤ) - k - 1) * symmS x₁ x₂ ((k : ℤ) - 1) =
        (2 ^ n * symmPhi x₁ x₂ n - 2 * (x₁ + x₂) ^ n) / (x₁ - x₂) ^ 2) ∧
    (∃ (y t δ : ℚ) (n : ℕ),
      δ ^ 2 = y ^ 2 + 4 * t ∧ δ ≠ 0 ∧ y ^ 2 + 4 * t ≠ 0 ∧ 9 * y ^ 2 - t ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) * bivFibonacci y t (n - k) * bivFibonacci y t k =
        (2 ^ n * bivLucas y t n - 2 * y ^ n) / (y ^ 2 + 4 * t) ∧
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) * bivBalancing y t (n - k) * bivBalancing y t k =
        (2 ^ n * bivLucasBalancing y t n - (6 * y) ^ n) / (2 * (9 * y ^ 2 - t))) ∧
    (∃ (y t δ : ℚ) (n : ℕ),
      δ ^ 2 = 9 * y ^ 2 - t ∧ δ ≠ 0 ∧ y ^ 2 + 4 * t ≠ 0 ∧ 9 * y ^ 2 - t ≠ 0 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℚ) * (2 * δ) ^ ((n : ℤ) - k - 1) *
            (2 ^ (k + 1) * bivLucasBalancing y t k - 2 * (6 * y) ^ k) *
            Polynomial.aeval (1 : ℚ) (Polynomial.bernoulli (n - k)) =
        (n : ℚ) * ((6 * y + 2 * 1 * δ) ^ (n - 1) - (6 * y + (2 * 1 - 2) * δ) ^ (n - 1))) ∧
    (∃ (y t : ℝ) (n : ℕ),
      0 < y ^ 2 + 4 * t ∧ 0 < 9 * y ^ 2 - t ∧ 0 < 9 * y ^ 2 - 1 ∧ 1 ≤ n ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * √(y ^ 2 + 4 * t) ^ ((n : ℤ) - k - 1) *
            (2 ^ k * bivLucas y t k - 2 * y ^ k) *
            Polynomial.aeval (1 : ℝ) (Polynomial.bernoulli (n - k)) =
        (n : ℝ) *
          ((y + √(y ^ 2 + 4 * t) * 1) ^ (n - 1) -
            (y + (1 - 1) * √(y ^ 2 + 4 * t)) ^ (n - 1)) ∧
      ∑ k ∈ range (n + 1),
          (n.choose k : ℝ) * (2 * √(9 * y ^ 2 - t)) ^ ((n : ℤ) - k - 1) *
            (2 ^ (k + 1) * bivLucasBalancing y t k - 2 * (6 * y) ^ k) *
            Polynomial.aeval (1 : ℝ) (Polynomial.bernoulli (n - k)) =
        (n : ℝ) *
          ((6 * y + 2 * 1 * √(9 * y ^ 2 - t)) ^ (n - 1) -
            (6 * y + (2 * 1 - 2) * √(9 * y ^ 2 - t)) ^ (n - 1))) := by
  refine ⟨⟨3, 1, 2, by norm_num, by decide, theorem1_part1 (by norm_num) 2⟩,
    ⟨1, 2, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
      corollary1_part1 (by norm_num) 2, corollary3_part1 (by norm_num) 2⟩,
    ⟨1, 5, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
      section4_case2_corollary2_of_sq (by norm_num) (by norm_num) 1 2⟩,
    ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by decide,
      section4_case1_corollary2_real (by norm_num) 1 2,
      section4_case2_corollary2_real (by norm_num) 1 2⟩⟩

end NonVacuity

end Papers.arxiv_2504_20219

end
