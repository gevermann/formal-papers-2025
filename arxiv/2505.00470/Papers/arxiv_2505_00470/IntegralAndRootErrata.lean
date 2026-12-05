module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "On incomplete Gamma and Beta
   integrals", arXiv:2505.00470 (v1), https://arxiv.org/abs/2505.00470. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00470.CentralWishartAndErrata
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Formal Refutations for Incomplete Integrals and Latent-Root Formulas

Formal Case-2 counterexamples for four claims in Haoming Wang, *"On incomplete Gamma and Beta
integrals"* (`arXiv:2505.00470`):

* **Lemma 2.1 (`\label{lem: constantine}`, `main.tex` lines 257–263)** — in the $p = 1$, $A = 0$,
  $R = (1)$, $a = 2$, $b = 1$ specialization, both the incomplete Gamma integral
  $\int_0^1 e^{-0 \cdot s} s^{2 - 1}\, ds = 1/2$ and the incomplete Beta integral
  $\int_0^1 s^{2 - 1}(1 - s)^{1 - 1}\, ds = 1/2$, whereas the right-hand side written in Lemma 2.1,
  $|R|^a / B_p(a, \frac{p+1}{2}) \cdot 1 = 1^2 / B_1(2, 1) = 2 \neq 1/2$ (missing the factor
  $a^{-1}$ in $1 / (a B_1(a, 1)) = 1/2$).
* **Lemma 2.2 (`\label{lem: davis}`, `main.tex` lines 265–292)** — in the $p = 1$, $c = 2$, $d = 1$,
  $r = 1$, $A = 0$, $B = 0$ specialization (with unbound exponent $a = c = 2$), both the incomplete
  Gamma integral and the incomplete Beta integral evaluate to $1/2$, whereas the right-hand side
  written in Lemma 2.2 equals $1^2 / B_1(2, 1) = 2 \neq 1/2$.
* **Theorem 5.1 (`\label{eq: S1S0-1 unequal}`, `main.tex` lines 467–476)** — defines the $p = 1$
  claimed density `theorem5_1_claimed_density_one_dim` and exhibits an explicit valid $T_1$ model
  with distinct precision matrices ($p = 1$, $n_1 = n_2 = 2$, $b = (1)$, $A_1 = I_2$,
  $A_2 = \frac{1}{2} I_2$, $\varTheta_1 = I_2 \neq \frac{1}{2} I_2 = \varTheta_2$, $U_1 = 2 I_1$,
  $U_2 = I_1$) where the claimed density is strictly negative for all $s > 0$ (and equals
  $-\frac{3}{32} e^{-5/2} < 0$ at $s = 3$).
* **Theorem 6.1 (`\label{thm: non-central means}`, `main.tex` lines 517–542)** — defines the central
  ($M = 0$) specializations `theorem6_1_claimed_central_root_density`,
  `theorem6_1_claimed_central_largest_root_cdf`, and
  `theorem6_1_claimed_central_smallest_root_sf`, and exhibits an explicit valid $T_1$ model
  ($p = 1$, $n_1 = n_2 = 2$, $b = (1)$, $A = I_2$, $\varTheta = I_2$, $U = 2 I_1$, $M = 0$) where
  the claimed joint root density equals $\frac{1}{64} f_0$ on $(0, 1)$ and integrates to
  $\frac{1}{128} \neq 1$, the claimed largest-root CDF is $x / 64$ (taking value
  $\frac{1}{64} \neq 1$ at $x = 1$), and $P_{\mathrm{claim}}(f_1 < x) + P_{\mathrm{claim}}(f_p > x)
  = \frac{1}{64} \neq 1$ identically.

## Main declarations

* `Papers.arxiv_2505_00470.lemma2_1_constantine_refutation` — formal refutation of Lemma 2.1.
* `Papers.arxiv_2505_00470.lemma2_2_davis_refutation` — formal refutation of Lemma 2.2.
* `Papers.arxiv_2505_00470.theorem5_1_claimed_density_one_dim` — exact $p = 1$ claimed density of
  Theorem 5.1, eq. (5.1).
* `Papers.arxiv_2505_00470.theorem5_1_refutation` — full $T_1$ counterexample with distinct
  precisions $\varTheta_1 \neq \varTheta_2$ proving negativity of
  `theorem5_1_claimed_density_one_dim` for all $s > 0$.
* `Papers.arxiv_2505_00470.theorem6_1_claimed_central_root_density` — central ($M = 0$) claimed
  joint latent-root density in Theorem 6.1, eq. (6.1).
* `Papers.arxiv_2505_00470.theorem6_1_claimed_central_largest_root_cdf` — central claimed
  largest-root CDF in Theorem 6.1, eq. (6.2).
* `Papers.arxiv_2505_00470.theorem6_1_claimed_central_smallest_root_sf` — central claimed
  smallest-root survival function in Theorem 6.1, eq. (6.3).
* `Papers.arxiv_2505_00470.theorem6_1_refutation` — full $T_1$ counterexample refuting eqs.
  (6.1)–(6.3) of Theorem 6.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Kronecker Matrix ENNReal

namespace Papers.arxiv_2505_00470

section SectionIncompleteIntegralErrata

private theorem integral_constantine_gamma_one_dim :
    (∫ s in (0 : ℝ)..1, Real.exp (-(0 : ℝ) * s) * s ^ ((2 : ℝ) - (1 + 1 : ℝ) / 2)) = 1 / 2 := by
  have hfun :
      (fun s : ℝ => Real.exp (-(0 : ℝ) * s) * s ^ ((2 : ℝ) - (1 + 1 : ℝ) / 2)) =
        fun s : ℝ => s := by
    funext s
    have hexp : (2 : ℝ) - (1 + 1 : ℝ) / 2 = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    simp
  rw [hfun, integral_id]
  norm_num

private theorem integral_constantine_beta_one_dim :
    (∫ s in (0 : ℝ)..1,
      s ^ ((2 : ℝ) - (1 + 1 : ℝ) / 2) * (1 - s) ^ ((1 : ℝ) - (1 + 1 : ℝ) / 2)) = 1 / 2 := by
  have hfun :
      (fun s : ℝ =>
          s ^ ((2 : ℝ) - (1 + 1 : ℝ) / 2) * (1 - s) ^ ((1 : ℝ) - (1 + 1 : ℝ) / 2)) =
        fun s : ℝ => s := by
    funext s
    have he1 : (2 : ℝ) - (1 + 1 : ℝ) / 2 = 1 := by norm_num
    have he2 : (1 : ℝ) - (1 + 1 : ℝ) / 2 = 0 := by norm_num
    rw [he1, he2, Real.rpow_one, Real.rpow_zero, mul_one]
  rw [hfun, integral_id]
  norm_num

private theorem gamma_one_eq : Real.Gamma 1 = 1 :=
  Real.Gamma_one

private theorem gamma_two_eq : Real.Gamma 2 = 1 := by
  norm_num

private theorem gamma_three_eq : Real.Gamma 3 = 2 := by
  norm_num

private theorem multivariateBeta_one_two_one :
    multivariateBeta 1 2 ((1 + 1 : ℝ) / 2) = 1 / 2 := by
  rw [multivariateBeta_one]
  have h1 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
  have h2 : (2 : ℝ) + 1 = 3 := by norm_num
  rw [h1, h2, gamma_one_eq, gamma_two_eq, gamma_three_eq]
  norm_num

/-- **Case-2 refutation of Lemma 2.1 (`\label{lem: constantine}`, `main.tex` lines 257–263)**:
in the $p = 1$, $A = 0$, $R = (1)$, $a = 2$, $b = 1$ specialization (where $0 < S < R$ is
$s \in (0, 1)$, $|S| = s$, $|R| = 1$, ${}_1F_1(2; 3; 0) = 1$, and ${}_2F_1(2, 0; 3; 1) = 1$),
both the incomplete Gamma integral and the incomplete Beta integral equal $1 / 2$, whereas the
right-hand side written in Lemma 2.1 equals $|R|^a / B_1(2, 1) \cdot 1 = 2 \neq 1 / 2$. -/
theorem lemma2_1_constantine_refutation :
    let gammaLHS : ℝ :=
      ∫ s in (0 : ℝ)..1, Real.exp (-(0 : ℝ) * s) * s ^ ((2 : ℝ) - (1 + 1 : ℝ) / 2)
    let betaLHS : ℝ :=
      ∫ s in (0 : ℝ)..1,
        s ^ ((2 : ℝ) - (1 + 1 : ℝ) / 2) * (1 - s) ^ ((1 : ℝ) - (1 + 1 : ℝ) / 2)
    let claimedRHS : ℝ :=
      (1 : ℝ) ^ (2 : ℝ) / multivariateBeta 1 2 ((1 + 1 : ℝ) / 2) * 1
    gammaLHS = 1 / 2 ∧ betaLHS = 1 / 2 ∧ claimedRHS = 2 ∧
      gammaLHS ≠ claimedRHS ∧ betaLHS ≠ claimedRHS := by
  intro gammaLHS betaLHS claimedRHS
  have hgamma : gammaLHS = 1 / 2 := integral_constantine_gamma_one_dim
  have hbeta : betaLHS = 1 / 2 := integral_constantine_beta_one_dim
  have hrhs : claimedRHS = 2 := by
    dsimp only [claimedRHS]
    rw [multivariateBeta_one_two_one]
    norm_num
  refine ⟨hgamma, hbeta, hrhs, ?_, ?_⟩ <;> linarith

/-- **Case-2 refutation of Lemma 2.2 (`\label{lem: davis}`, `main.tex` lines 265–292)**:
in the $p = 1$, $c = 2$, $d = 1$, $r = 1$, $A = 0$, $B = 0$ specialization (with unbound exponent
$a = c = 2$, where ${}_pF_q(\dots; 0) = 1$ and ${}_{p+1}F_{q+1}(\dots; 0, 0) = 1$), both the
incomplete Gamma integral and the incomplete Beta integral equal $1 / 2$, whereas the right-hand
side written in Lemma 2.2 equals $|R|^a / B_1(2, 1) \cdot 1 = 2 \neq 1 / 2$. -/
theorem lemma2_2_davis_refutation :
    let gammaLHS : ℝ :=
      ∫ s in (0 : ℝ)..1, Real.exp (-(0 : ℝ) * s) * s ^ ((2 : ℝ) - (1 + 1 : ℝ) / 2) * 1
    let betaLHS : ℝ :=
      ∫ s in (0 : ℝ)..1,
        s ^ ((2 : ℝ) - (1 + 1 : ℝ) / 2) * (1 - s) ^ ((1 : ℝ) - (1 + 1 : ℝ) / 2) * 1
    let claimedRHS : ℝ :=
      (1 : ℝ) ^ (2 : ℝ) / multivariateBeta 1 2 ((1 + 1 : ℝ) / 2) * 1
    gammaLHS = 1 / 2 ∧ betaLHS = 1 / 2 ∧ claimedRHS = 2 ∧
      gammaLHS ≠ claimedRHS ∧ betaLHS ≠ claimedRHS := by
  intro gammaLHS betaLHS claimedRHS
  have hgamma : gammaLHS = 1 / 2 := by
    simpa [gammaLHS, mul_one] using integral_constantine_gamma_one_dim
  have hbeta : betaLHS = 1 / 2 := by
    simpa [betaLHS, mul_one] using integral_constantine_beta_one_dim
  have hrhs : claimedRHS = 2 := by
    dsimp only [claimedRHS]
    rw [multivariateBeta_one_two_one]
    norm_num
  refine ⟨hgamma, hbeta, hrhs, ?_, ?_⟩ <;> linarith

end SectionIncompleteIntegralErrata

section SectionUnequalCovarianceErrata

/-- The exact $p = 1$ claimed probability density formula of $S = S_1 S_2^{-1}$ written in
Theorem 5.1 (`\label{eq: S1S0-1 unequal}`, `main.tex` lines 470–472):
$$p_{\mathrm{claim}}(s) =
\frac{|\varTheta_1|^{1/2} |\varTheta_2|^{1/2} \Gamma_1(\frac{n_1+n_2+2}{2})}
     {2^{n_1+n_2} B_1(\frac{n_1}{2}, \frac{n_2}{2}) \Gamma_1(1) |U_2|^{(n_1+n_2)/2}}
s^{(n_1-2)/2} \, {}_1F_1\!\left(\frac{n_1+n_2}{2}; 1; -\frac{1}{2}(u_1 u_2^{-1} + s)\right).$$ -/
def theorem5_1_claimed_density_one_dim (n₁ n₂ : ℕ)
    (Θ₁ : Matrix (Fin n₁ × Fin 1) (Fin n₁ × Fin 1) ℝ)
    (Θ₂ : Matrix (Fin n₂ × Fin 1) (Fin n₂ × Fin 1) ℝ)
    (U₁ U₂ : Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ) : ℝ :=
  let pref : ℝ :=
    Θ₁.det ^ ((1 : ℝ) / 2) * Θ₂.det ^ ((1 : ℝ) / 2) *
        TauCeti.multivariateGamma 1 (((n₁ : ℝ) + (n₂ : ℝ) + 1 + 1) / 2) /
      ((2 : ℝ) ^ (((n₁ : ℝ) + (n₂ : ℝ)) * 1) *
        multivariateBeta 1 ((n₁ : ℝ) / 2) ((n₂ : ℝ) / 2) *
        TauCeti.multivariateGamma 1 ((1 + 1 : ℝ) / 2) *
        (U₂ 0 0) ^ (((n₁ : ℝ) + (n₂ : ℝ)) / 2))
  let z : ℝ := -(1 / 2 : ℝ) * (U₁ 0 0 * (U₂ 0 0)⁻¹ + s)
  let f11 : ℝ :=
    ∑' k : ℕ, (ascPochhammer ℝ k).eval (((n₁ : ℝ) + (n₂ : ℝ)) / 2) /
      ((k.factorial : ℝ) ^ 2) * z ^ k
  pref * s ^ (((n₁ : ℝ) - 1 - 1) / 2) * f11

theorem theorem5_1_claimed_density_one_dim_def (n₁ n₂ : ℕ)
    (Θ₁ : Matrix (Fin n₁ × Fin 1) (Fin n₁ × Fin 1) ℝ)
    (Θ₂ : Matrix (Fin n₂ × Fin 1) (Fin n₂ × Fin 1) ℝ)
    (U₁ U₂ : Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ) :
    theorem5_1_claimed_density_one_dim n₁ n₂ Θ₁ Θ₂ U₁ U₂ s =
      (Θ₁.det ^ ((1 : ℝ) / 2) * Θ₂.det ^ ((1 : ℝ) / 2) *
          TauCeti.multivariateGamma 1 (((n₁ : ℝ) + (n₂ : ℝ) + 1 + 1) / 2) /
        ((2 : ℝ) ^ (((n₁ : ℝ) + (n₂ : ℝ)) * 1) *
          multivariateBeta 1 ((n₁ : ℝ) / 2) ((n₂ : ℝ) / 2) *
          TauCeti.multivariateGamma 1 ((1 + 1 : ℝ) / 2) *
          (U₂ 0 0) ^ (((n₁ : ℝ) + (n₂ : ℝ)) / 2))) *
      s ^ (((n₁ : ℝ) - 1 - 1) / 2) *
      (∑' k : ℕ, (ascPochhammer ℝ k).eval (((n₁ : ℝ) + (n₂ : ℝ)) / 2) /
        ((k.factorial : ℝ) ^ 2) * (-(1 / 2 : ℝ) * (U₁ 0 0 * (U₂ 0 0)⁻¹ + s)) ^ k) := by
  rfl

private theorem ascPochhammer_eval_two (k : ℕ) :
    (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hfac2 : (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih, hfac2, hfac1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring

private theorem hasSum_pow_div_factorial (z : ℝ) :
    HasSum (fun k : ℕ => z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable (𝔸 := ℝ) z).hasSum

private theorem hasSum_mul_pow_div_factorial (z : ℝ) :
    HasSum (fun k : ℕ => ((k : ℝ) / (k.factorial : ℝ)) * z ^ k) (z * Real.exp z) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, zero_mul, sub_zero]
  have hshift :
      (fun k : ℕ => (((k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) * z ^ (k + 1)) =
        fun k : ℕ => z * (z ^ k / (k.factorial : ℝ)) := by
    funext k
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk1, hfac]
  rw [hshift]
  exact (hasSum_pow_div_factorial z).mul_left z

private theorem tsum_confluent_two_one (z : ℝ) :
    (∑' k : ℕ, (ascPochhammer ℝ k).eval (2 : ℝ) / ((k.factorial : ℝ) ^ 2) * z ^ k) =
      (1 + z) * Real.exp z := by
  have hterm :
      (fun k : ℕ => (ascPochhammer ℝ k).eval (2 : ℝ) / ((k.factorial : ℝ) ^ 2) * z ^ k) =
        fun k : ℕ =>
          z ^ k / (k.factorial : ℝ) + ((k : ℝ) / (k.factorial : ℝ)) * z ^ k := by
    funext k
    rw [ascPochhammer_eval_two, Nat.factorial_succ]
    push_cast
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac]
    ring
  rw [hterm, ((hasSum_pow_div_factorial z).add (hasSum_mul_pow_div_factorial z)).tsum_eq]
  ring

/-- Closed-form specialization of `theorem5_1_claimed_density_one_dim` at $n_1 = n_2 = 2$,
using ${}_1F_1(2; 1; z) = (1 + z) e^z$. -/
theorem theorem5_1_claimed_density_one_dim_two_two
    (Θ₁ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
    (Θ₂ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
    (U₁ U₂ : Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ) :
    theorem5_1_claimed_density_one_dim 2 2 Θ₁ Θ₂ U₁ U₂ s =
      (Θ₁.det ^ ((1 : ℝ) / 2) * Θ₂.det ^ ((1 : ℝ) / 2) /
          (8 * (U₂ 0 0) ^ (2 : ℝ))) *
        ((1 - (U₁ 0 0 / U₂ 0 0 + s) / 2) *
          Real.exp (-(U₁ 0 0 / U₂ 0 0 + s) / 2)) := by
  rw [theorem5_1_claimed_density_one_dim_def]
  have h1 : (((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) + 1 + 1) / 2 = 3 := by norm_num
  have h2 : (((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * 1 = 4 := by norm_num
  have h3 : (((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
  have h4 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
  have h5 : (((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) / 2 = 2 := by norm_num
  have h6 : (((2 : ℕ) : ℝ) - 1 - 1) / 2 = 0 := by norm_num
  rw [h1, h2, h3, h4, h5, h6, Real.rpow_zero, mul_one,
    TauCeti.multivariateGamma_one, TauCeti.multivariateGamma_one, multivariateBeta_one]
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h11, gamma_one_eq, gamma_two_eq, gamma_three_eq, tsum_confluent_two_one]
  have hz :
      -(1 / 2 : ℝ) * (U₁ 0 0 * (U₂ 0 0)⁻¹ + s) = -(U₁ 0 0 / U₂ 0 0 + s) / 2 := by
    rw [div_eq_mul_inv]
    ring
  rw [hz]
  have h1z : 1 + -(U₁ 0 0 / U₂ 0 0 + s) / 2 = 1 - (U₁ 0 0 / U₂ 0 0 + s) / 2 := by ring
  rw [h1z]
  by_cases hU : (U₂ 0 0) ^ (2 : ℝ) = 0
  · simp [hU]
  · field_simp [hU]
    ring

/-- **Case-2 refutation of Theorem 5.1 (`\label{eq: S1S0-1 unequal}`, `main.tex` lines 467–476)**:
for $p = 1$, $n_1 = n_2 = 2$, $b = (1)$, $A_1 = I_2$, $A_2 = \frac{1}{2} I_2$,
$\varTheta_1 = I_2 \neq \frac{1}{2} I_2 = \varTheta_2$, $U_1 = 2 I_1$, and $U_2 = I_1$:
1. All standing and local hypotheses of Theorem 5.1 hold (`Θ₁.PosDef`, `Θ₂.PosDef`, `Θ₁ ≠ Θ₂`,
   `IsTypeT1 Θ₁`, `IsTypeT1 Θ₂`, `IsOrthonormalFamily b`, `0 < U₁ 0 0`, `0 < U₂ 0 0`,
   `n₁ > 0`, `n₂ > 0`).
2. Yet `theorem5_1_claimed_density_one_dim 2 2 Θ₁ Θ₂ U₁ U₂ s < 0` for every $s > 0$, and at
   $s = 3$ equals $-\frac{3}{32} e^{-5/2} < 0$,
   contradicting nonnegativity of a probability density. -/
theorem theorem5_1_refutation :
    let b : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
    let A₁ : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A₂ : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ _ => (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Θ₁ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
    let Θ₂ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
    let U₁ : Matrix (Fin 1) (Fin 1) ℝ := quadFormRateMatrix A₁
    let U₂ : Matrix (Fin 1) (Fin 1) ℝ := quadFormRateMatrix A₂
    Θ₁.PosDef ∧ Θ₂.PosDef ∧ Θ₁ ≠ Θ₂ ∧ IsTypeT1 Θ₁ ∧ IsTypeT1 Θ₂ ∧ IsOrthonormalFamily b ∧
      0 < U₁ 0 0 ∧ 0 < U₂ 0 0 ∧ 0 < (2 : ℕ) ∧
      (∀ s : ℝ, 0 < s → theorem5_1_claimed_density_one_dim 2 2 Θ₁ Θ₂ U₁ U₂ s < 0) ∧
      theorem5_1_claimed_density_one_dim 2 2 Θ₁ Θ₂ U₁ U₂ 3 =
        -(3 / 32 : ℝ) * Real.exp (-(5 / 2 : ℝ)) := by
  intro b A₁ A₂ Θ₁ Θ₂ U₁ U₂
  have hb : IsOrthonormalFamily b := by
    intro i j
    fin_cases i; fin_cases j
    simp [b, dotProduct]
  have hΘ₁_pos : Θ₁.PosDef := Matrix.PosDef.one
  have hΘ₂_pos : Θ₂.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hΘ_ne : Θ₁ ≠ Θ₂ := by
    intro heq
    have h0 := congrFun (congrFun heq (0, 0)) (0, 0)
    simp [Θ₁, Θ₂] at h0
  have hΘ₁_T1 : IsTypeT1 Θ₁ := by
    refine ⟨hΘ₁_pos, b, A₁, hb, ?_, ?_, ?_⟩
    · intro j j' k l
      fin_cases j; fin_cases j'; fin_cases k <;> fin_cases l <;>
        simp [A₁, b, Θ₁, blockPrecision_apply, dotProduct, Matrix.mulVec]
    · intro j j' k hjj'
      fin_cases j; fin_cases j'
      exact absurd rfl hjj'
    · ext ⟨k, u⟩ ⟨l, v⟩
      fin_cases k <;> fin_cases l <;> fin_cases u <;> fin_cases v <;>
        simp [Θ₁, A₁, b]
  have hΘ₂_T1 : IsTypeT1 Θ₂ := by
    refine ⟨hΘ₂_pos, b, A₂, hb, ?_, ?_, ?_⟩
    · intro j j' k l
      fin_cases j; fin_cases j'; fin_cases k <;> fin_cases l <;>
        simp [A₂, b, Θ₂, blockPrecision_apply, dotProduct, Matrix.mulVec]
    · intro j j' k hjj'
      fin_cases j; fin_cases j'
      exact absurd rfl hjj'
    · ext ⟨k, u⟩ ⟨l, v⟩
      fin_cases k <;> fin_cases l <;> fin_cases u <;> fin_cases v <;>
        simp [Θ₂, A₂, b]
  have hU₁00 : U₁ 0 0 = 2 := by
    simp [U₁, quadFormRateMatrix_apply, A₁, Matrix.trace]
  have hU₂00 : U₂ 0 0 = 1 := by
    simp [U₂, quadFormRateMatrix_apply, A₂, Matrix.trace]
  have hΘ₁_det : Θ₁.det = 1 := by
    simp [Θ₁]
  have hΘ₂_det : Θ₂.det = 1 / 4 := by
    simp [Θ₂, Fintype.card_prod]
    norm_num
  have hΘ₁_rpow : Θ₁.det ^ ((1 : ℝ) / 2) = 1 := by
    rw [hΘ₁_det]
    norm_num
  have hΘ₂_rpow : Θ₂.det ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [hΘ₂_det]
    norm_num
  have hform :
      ∀ s : ℝ, theorem5_1_claimed_density_one_dim 2 2 Θ₁ Θ₂ U₁ U₂ s =
        (1 / 16 : ℝ) * ((1 - (2 + s) / 2) * Real.exp (-(2 + s) / 2)) := by
    intro s
    rw [theorem5_1_claimed_density_one_dim_two_two, hΘ₁_rpow, hΘ₂_rpow, hU₁00, hU₂00]
    norm_num
  refine ⟨hΘ₁_pos, hΘ₂_pos, hΘ_ne, hΘ₁_T1, hΘ₂_T1, hb, by linarith, by linarith, by norm_num,
    ?_, ?_⟩
  · intro s hs
    rw [hform s]
    have hlin : 1 - (2 + s) / 2 < 0 := by linarith
    have hexp : 0 < Real.exp (-(2 + s) / 2) := Real.exp_pos _
    nlinarith
  · rw [hform 3]
    ring_nf

end SectionUnequalCovarianceErrata

section SectionNonCentralRootsErrata

/-- Central ($M = 0$) specialization of the claimed joint latent-root density of
$S = S_1 (S_1 + S_2)^{-1}$ written in Theorem 6.1 (`\label{thm: non-central means}`, eq. (6.1),
`main.tex` line 523), for ordered roots $f_1 > f_2 > \dots > f_p$ with
$F = \mathrm{diag}(f_1, \dots, f_p)$. -/
def theorem6_1_claimed_central_root_density (n₁ n₂ p : ℕ)
    (Θ : Matrix (Fin n₁ × Fin p) (Fin n₁ × Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) (f : Fin p → ℝ) : ℝ :=
  let F : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal f
  let pref : ℝ :=
    Real.pi ^ (((p : ℝ) ^ 2) / 2) * Θ.det /
      ((2 : ℝ) ^ (((n₁ : ℝ) + (n₂ : ℝ)) * (p : ℝ)) *
        multivariateBeta p ((n₁ : ℝ) / 2) ((n₂ : ℝ) / 2) *
        TauCeti.multivariateGamma p ((p : ℝ) / 2) *
        U.det ^ (((n₁ : ℝ) + (n₂ : ℝ)) / 2))
  let vandermonde : ℝ :=
    ∏ i : Fin p, ∏ j ∈ Finset.univ.filter (fun j : Fin p => i < j), (f i - f j)
  pref * vandermonde *
    F.det ^ ((n₁ : ℝ) / 2) *
    ((1 : Matrix (Fin p) (Fin p) ℝ) - F).det ^ (((n₁ : ℝ) - (p : ℝ) - 1) / 2)

theorem theorem6_1_claimed_central_root_density_def (n₁ n₂ p : ℕ)
    (Θ : Matrix (Fin n₁ × Fin p) (Fin n₁ × Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) (f : Fin p → ℝ) :
    theorem6_1_claimed_central_root_density n₁ n₂ p Θ U f =
      (Real.pi ^ (((p : ℝ) ^ 2) / 2) * Θ.det /
          ((2 : ℝ) ^ (((n₁ : ℝ) + (n₂ : ℝ)) * (p : ℝ)) *
            multivariateBeta p ((n₁ : ℝ) / 2) ((n₂ : ℝ) / 2) *
            TauCeti.multivariateGamma p ((p : ℝ) / 2) *
            U.det ^ (((n₁ : ℝ) + (n₂ : ℝ)) / 2))) *
        (∏ i : Fin p, ∏ j ∈ Finset.univ.filter (fun j : Fin p => i < j), (f i - f j)) *
        (Matrix.diagonal f).det ^ ((n₁ : ℝ) / 2) *
        ((1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.diagonal f).det ^
          (((n₁ : ℝ) - (p : ℝ) - 1) / 2) := by
  rfl

/-- Central ($M = 0$) specialization of the claimed largest-root cumulative distribution function
$P(f_1 < x)$ written in Theorem 6.1 (`\label{thm: non-central means}`, eq. (6.2),
`main.tex` line 533). -/
def theorem6_1_claimed_central_largest_root_cdf (n₁ n₂ p : ℕ)
    (Θ : Matrix (Fin n₁ × Fin p) (Fin n₁ × Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) (x : ℝ) : ℝ :=
  Θ.det * x ^ ((n₁ : ℝ) * (p : ℝ) / 2) /
    ((2 : ℝ) ^ (((n₁ : ℝ) + (n₂ : ℝ)) * (p : ℝ)) *
      multivariateBeta p ((n₁ : ℝ) / 2) ((n₂ : ℝ) / 2) *
      multivariateBeta p ((n₁ : ℝ) / 2) (((p : ℝ) + 1) / 2) *
      U.det ^ (((n₁ : ℝ) + (n₂ : ℝ)) / 2))

theorem theorem6_1_claimed_central_largest_root_cdf_def (n₁ n₂ p : ℕ)
    (Θ : Matrix (Fin n₁ × Fin p) (Fin n₁ × Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) (x : ℝ) :
    theorem6_1_claimed_central_largest_root_cdf n₁ n₂ p Θ U x =
      Θ.det * x ^ ((n₁ : ℝ) * (p : ℝ) / 2) /
        ((2 : ℝ) ^ (((n₁ : ℝ) + (n₂ : ℝ)) * (p : ℝ)) *
          multivariateBeta p ((n₁ : ℝ) / 2) ((n₂ : ℝ) / 2) *
          multivariateBeta p ((n₁ : ℝ) / 2) (((p : ℝ) + 1) / 2) *
          U.det ^ (((n₁ : ℝ) + (n₂ : ℝ)) / 2)) := by
  rfl

/-- Central ($M = 0$) specialization of the claimed smallest-root survival function
$1 - P(f_p \le y) = P(f_p > y)$ written in Theorem 6.1 (`\label{thm: non-central means}`,
eq. (6.3), `main.tex` line 538). -/
def theorem6_1_claimed_central_smallest_root_sf (n₁ n₂ p : ℕ)
    (Θ : Matrix (Fin n₁ × Fin p) (Fin n₁ × Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) (y : ℝ) : ℝ :=
  Θ.det * (1 - y) ^ ((n₂ : ℝ) * (p : ℝ) / 2) /
    ((2 : ℝ) ^ (((n₁ : ℝ) + (n₂ : ℝ)) * (p : ℝ)) *
      multivariateBeta p ((n₁ : ℝ) / 2) ((n₂ : ℝ) / 2) *
      multivariateBeta p ((n₂ : ℝ) / 2) (((p : ℝ) + 1) / 2) *
      U.det ^ (((n₁ : ℝ) + (n₂ : ℝ)) / 2))

theorem theorem6_1_claimed_central_smallest_root_sf_def (n₁ n₂ p : ℕ)
    (Θ : Matrix (Fin n₁ × Fin p) (Fin n₁ × Fin p) ℝ)
    (U : Matrix (Fin p) (Fin p) ℝ) (y : ℝ) :
    theorem6_1_claimed_central_smallest_root_sf n₁ n₂ p Θ U y =
      Θ.det * (1 - y) ^ ((n₂ : ℝ) * (p : ℝ) / 2) /
        ((2 : ℝ) ^ (((n₁ : ℝ) + (n₂ : ℝ)) * (p : ℝ)) *
          multivariateBeta p ((n₁ : ℝ) / 2) ((n₂ : ℝ) / 2) *
          multivariateBeta p ((n₂ : ℝ) / 2) (((p : ℝ) + 1) / 2) *
          U.det ^ (((n₁ : ℝ) + (n₂ : ℝ)) / 2)) := by
  rfl

/-- **Case-2 refutation of Theorem 6.1 (`\label{thm: non-central means}`, `main.tex`
lines 517–542)**: for $p = 1$, $n_1 = n_2 = 2$, $b = (1)$, $A = I_2$, $\varTheta = I_2$,
$U = \mathrm{quadFormRateMatrix}\, A = 2 \cdot I_1$, and $M = 0$ ($\varOmega = 0$, $\varDelta = 0$):
1. All standing and local hypotheses of Theorem 6.1 hold (`Θ.PosDef`, `IsTypeT1 Θ`,
   `IsOrthonormalFamily b`, `0 < U 0 0`, `n₁ > 0`, `n₂ > 0`).
2. The claimed joint root density eq. (6.1) equals $\frac{1}{64} f_0$ on $(0, 1)$, so its integral
   over $(0, 1)$ is $\frac{1}{128} \neq 1$.
3. The claimed largest-root CDF eq. (6.2) equals $x / 64$ (taking value $\frac{1}{64} \neq 1$ at
   $x = 1$), and $P_{\mathrm{claim}}(f_1 < x) + P_{\mathrm{claim}}(f_p > x) = \frac{1}{64} \neq 1$
   for all $x \in \mathbb{R}$. -/
theorem theorem6_1_refutation :
    let b : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
    let A : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1
    let Θ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
    let U : Matrix (Fin 1) (Fin 1) ℝ := quadFormRateMatrix A
    let M : Matrix (Fin 2) (Fin 1) ℝ := 0
    Θ.PosDef ∧ IsTypeT1 Θ ∧ IsOrthonormalFamily b ∧ 0 < U 0 0 ∧ 0 < (2 : ℕ) ∧
      nonCentralShiftMatrix A (fun i j => outerMat (b i) (b j)) M = 0 ∧
      nonCentralityMatrix A (fun i j => outerMat (b i) (b j)) M = 0 ∧
      (∀ f₀ ∈ Set.Ioo (0 : ℝ) 1,
        theorem6_1_claimed_central_root_density 2 2 1 Θ U ![f₀] = (1 / 64 : ℝ) * f₀) ∧
      (∫ f₀ in (0 : ℝ)..1,
        theorem6_1_claimed_central_root_density 2 2 1 Θ U ![f₀]) = 1 / 128 ∧
      (∫ f₀ in (0 : ℝ)..1,
        theorem6_1_claimed_central_root_density 2 2 1 Θ U ![f₀]) ≠ 1 ∧
      (∀ x : ℝ, theorem6_1_claimed_central_largest_root_cdf 2 2 1 Θ U x = x / 64) ∧
      (∀ x : ℝ,
        theorem6_1_claimed_central_largest_root_cdf 2 2 1 Θ U x +
          theorem6_1_claimed_central_smallest_root_sf 2 2 1 Θ U x = 1 / 64) ∧
      (∀ x : ℝ,
        theorem6_1_claimed_central_largest_root_cdf 2 2 1 Θ U x +
          theorem6_1_claimed_central_smallest_root_sf 2 2 1 Θ U x ≠ 1) := by
  intro b A Θ U M
  have hb : IsOrthonormalFamily b := by
    intro i j
    fin_cases i; fin_cases j
    simp [b, dotProduct]
  have hΘ_pos : Θ.PosDef := Matrix.PosDef.one
  have hΘ_T1 : IsTypeT1 Θ := by
    refine ⟨hΘ_pos, b, A, hb, ?_, ?_, ?_⟩
    · intro j j' k l
      fin_cases j; fin_cases j'; fin_cases k <;> fin_cases l <;>
        simp [A, b, Θ, blockPrecision_apply, dotProduct, Matrix.mulVec]
    · intro j j' k hjj'
      fin_cases j; fin_cases j'
      exact absurd rfl hjj'
    · ext ⟨k, u⟩ ⟨l, v⟩
      fin_cases k <;> fin_cases l <;> fin_cases u <;> fin_cases v <;>
        simp [Θ, A, b]
  have hU_det : U.det = 2 := by
    simp [U, quadFormRateMatrix_apply, A, Matrix.trace]
  have hU00 : 0 < U 0 0 := by
    have hdet : U.det = U 0 0 := Matrix.det_fin_one U
    linarith
  have hbeta11 : multivariateBeta 1 ((2 : ℝ) / 2) ((2 : ℝ) / 2) = 1 := by
    have h1 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h1, multivariateBeta_one]
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11, gamma_one_eq, gamma_two_eq]
    norm_num
  have hΘ_det : Θ.det = 1 := by
    simp [Θ]
  have hdens :
      ∀ f₀ ∈ Set.Ioo (0 : ℝ) 1,
        theorem6_1_claimed_central_root_density 2 2 1 Θ U ![f₀] = (1 / 64 : ℝ) * f₀ := by
    intro f₀ _
    rw [theorem6_1_claimed_central_root_density_def]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    rw [hΘ_det, hbeta11, hU_det, TauCeti.multivariateGamma_one, Real.Gamma_one_half_eq]
    have hpi : Real.pi ^ ((1 : ℝ) ^ 2 / 2) = Real.sqrt Real.pi := by
      have he : (1 : ℝ) ^ 2 / 2 = 1 / 2 := by norm_num
      rw [he, ← Real.sqrt_eq_rpow]
    have hvand :
        (∏ i : Fin 1, ∏ j ∈ Finset.univ.filter (fun j : Fin 1 => i < j),
          ((![f₀] : Fin 1 → ℝ) i - (![f₀] : Fin 1 → ℝ) j)) = 1 := by
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
      fin_cases i
      fin_cases j
      simp at hj
    have hFdet : (Matrix.diagonal (![f₀] : Fin 1 → ℝ)).det = f₀ := by
      simp
    have hIFdet :
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) - Matrix.diagonal (![f₀] : Fin 1 → ℝ)).det = 1 - f₀ := by
      simp
    have he1 : (2 : ℝ) / 2 = 1 := by norm_num
    have he2 : (2 : ℝ) - 1 - 1 = 0 := by norm_num
    have he3 : (0 : ℝ) / 2 = 0 := by norm_num
    rw [hpi, hvand, hFdet, hIFdet, he1, he2, he3, Real.rpow_one, Real.rpow_zero]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2pow : (2 : ℝ) ^ ((2 + 2 : ℝ) * 1) = 16 := by norm_num
    have hU2pow : (2 : ℝ) ^ ((2 + 2 : ℝ) / 2) = 4 := by norm_num
    rw [h2pow, hU2pow]
    field_simp [hsqrt_ne]
    ring
  have hint :
      (∫ f₀ in (0 : ℝ)..1,
        theorem6_1_claimed_central_root_density 2 2 1 Θ U ![f₀]) = 1 / 128 := by
    have hae :
        ∀ᵐ f₀ ∂volume, f₀ ∈ Set.uIoc (0 : ℝ) 1 →
          theorem6_1_claimed_central_root_density 2 2 1 Θ U ![f₀] = (1 / 64 : ℝ) * f₀ := by
      have hne1 : ∀ᵐ f₀ ∂volume, f₀ ≠ (1 : ℝ) :=
        ae_iff.mpr (by simp)
      filter_upwards [hne1] with f₀ hf1 hfmem
      rw [Set.uIoc_of_le zero_le_one] at hfmem
      exact hdens f₀ ⟨hfmem.1, lt_of_le_of_ne hfmem.2 hf1⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hcdf :
      ∀ x : ℝ, theorem6_1_claimed_central_largest_root_cdf 2 2 1 Θ U x = x / 64 := by
    intro x
    rw [theorem6_1_claimed_central_largest_root_cdf_def]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have h11 : (1 + 1 : ℝ) / 2 = (2 : ℝ) / 2 := by norm_num
    rw [hΘ_det, h11, hbeta11, hU_det]
    have he1 : (2 : ℝ) * 1 / 2 = 1 := by norm_num
    have h2pow : (2 : ℝ) ^ ((2 + 2 : ℝ) * 1) = 16 := by norm_num
    have hU2pow : (2 : ℝ) ^ ((2 + 2 : ℝ) / 2) = 4 := by norm_num
    rw [he1, Real.rpow_one, h2pow, hU2pow]
    ring
  have hsf :
      ∀ y : ℝ, theorem6_1_claimed_central_smallest_root_sf 2 2 1 Θ U y = (1 - y) / 64 := by
    intro y
    rw [theorem6_1_claimed_central_smallest_root_sf_def]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have h11 : (1 + 1 : ℝ) / 2 = (2 : ℝ) / 2 := by norm_num
    rw [hΘ_det, h11, hbeta11, hU_det]
    have he1 : (2 : ℝ) * 1 / 2 = 1 := by norm_num
    have h2pow : (2 : ℝ) ^ ((2 + 2 : ℝ) * 1) = 16 := by norm_num
    have hU2pow : (2 : ℝ) ^ ((2 + 2 : ℝ) / 2) = 4 := by norm_num
    rw [he1, Real.rpow_one, h2pow, hU2pow]
    ring
  have hsum_eq :
      ∀ x : ℝ,
        theorem6_1_claimed_central_largest_root_cdf 2 2 1 Θ U x +
          theorem6_1_claimed_central_smallest_root_sf 2 2 1 Θ U x = 1 / 64 := by
    intro x
    rw [hcdf x, hsf x]
    ring
  refine ⟨hΘ_pos, hΘ_T1, hb, hU00, by norm_num,
    nonCentralShiftMatrix_zero A (fun i j => outerMat (b i) (b j)),
    nonCentralityMatrix_zero A (fun i j => outerMat (b i) (b j)),
    hdens, hint, by linarith, hcdf, hsum_eq, fun x => by rw [hsum_eq x]; norm_num⟩

end SectionNonCentralRootsErrata

end Papers.arxiv_2505_00470
