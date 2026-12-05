module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, Luca Sabatini,
   "Probabilistic construction of some extremal p-groups", arXiv:2502.05821,
   https://arxiv.org/abs/2502.05821, DOI: https://doi.org/10.1016/j.jalgebra.2025.06.013.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Analysis.SpecificLimits.Basic

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

/-!
# Poisson Parameter and Neumann–Praeger Gaussian Binomial Bounds

This module formalizes the limiting Poisson parameter $\lambda_p$, its finite-$n$ Gaussian
binomial approximation $\lambda_p(n)$, the normalized falling-factorial moment convergence
$\lim_{n \to \infty} (\binom{n}{3}_p)_k p^{-3k(n-3)} = \lambda_p^k$, and the uniform
Neumann–Praeger upper bounds on $\binom{n}{d}_p$ from Eberhard and Sabatini's
*"Probabilistic construction of some extremal $p$-groups"*.

## Main declarations

- **Arithmetic and power helpers**:
  - `one_lt_natCast_of_two_le`, `nat_pow_inv_le_of_le`, `zpow_le_zpow_anti`,
    `inv_pow_add_le_inv_pow`, `two_mul_choose_two_nat`, `two_mul_tri_nat`,
    `nat_sub_le_pow_sub`: auxiliary power monotonicity, binomial/triangular cancellation, and
    linear-versus-exponential induction lemmas.
- **Poisson parameter $\lambda_p$ and approximation $\lambda_p(n)$**:
  - `poissonLambda`, `poissonLambda_def`, `poissonLambda_pos`, `poissonLambda_nonneg`,
    `poissonLambda_antitone`, `poissonLambda_two_eq`, `poissonLambda_le_two`,
    `poissonLambdaNNReal`, `coe_poissonLambdaNNReal`: defining equation, positivity,
    monotonicity in $p$, evaluation at $p = 2$, and `ℝ≥0` coercion.
  - `poissonLambdaSeq`, `poissonLambdaSeq_def`, `poissonLambdaSeq_eq`, `poissonLambdaSeq_nonneg`,
    `poissonLambdaSeq_le_poissonLambda`, `tendsto_poissonLambdaSeq_atTop`: finite-$n$ product
    formula, upper bound by $\lambda_p$, and convergence to $\lambda_p$.
  - `descFactorial_qBinom_three_lower`, `descFactorial_qBinom_three_upper`,
    `tendsto_descFactorial_qBinom_three_atTop`: two-sided falling-factorial moment estimates and
    convergence of $(\binom{n}{3}_p)_k p^{-3k(n-3)}$ to $\lambda_p^k$.
- **Neumann–Praeger Gaussian binomial bounds**:
  - `one_sub_inv_sub_inv_sq_pos`, `inv_one_sub_inv_sub_inv_sq_le_four`,
    `qBinom_le_neumannPraeger`, `qBinom_le_four_mul_pow`: denominator positivity, prefactor
    bound $(1 - p^{-1} - p^{-2})^{-1} \le 4$, and uniform upper bounds on $\binom{n}{d}_p$.

## Source correspondence

- `main.tex` (`arXiv:2502.05821`):
  - Section 4 (`\label{prop:alt-1}`, `\label{eq:gbinom-bounds}`, ll. 457, 540–555, 635):
    `poissonLambda`, `poissonLambdaSeq`, `tendsto_descFactorial_qBinom_three_atTop`,
    `one_sub_inv_sub_inv_sq_pos`, `inv_one_sub_inv_sub_inv_sq_le_four`,
    `qBinom_le_neumannPraeger`, `qBinom_le_four_mul_pow`.
  - Appendix A.1 (`\label{appendix-1}`, ll. 826–830, 855–862): `poissonLambdaSeq_eq`,
    `poissonLambdaSeq_le_poissonLambda`, `descFactorial_qBinom_three_lower`,
    `descFactorial_qBinom_three_upper`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

open Filter Topology
open scoped NNReal

section Helpers

/-- For any natural number $p \ge 2$, its real cast satisfies $1 < (p : \mathbb{R})$. -/
theorem one_lt_natCast_of_two_le {p : ℕ} (hp : 2 ≤ p) : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast (by omega : 1 < p)

/-- Antitonicity of reciprocal natural powers: if $1 \le a \le b$ and $m \le n$, then
$b^{-n} \le a^{-m}$. -/
theorem nat_pow_inv_le_of_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {m n : ℕ}
    (hmn : m ≤ n) : (b ^ n)⁻¹ ≤ (a ^ m)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) _)
    ((pow_le_pow_right₀ ha hmn).trans (pow_le_pow_left₀ (by linarith) hab n))

/-- Antitonicity of nonpositive integer powers: if $1 \le a \le b$ and $e_1 \le e_2 \le 0$, then
$b^{e_1} \le a^{e_2}$. -/
theorem zpow_le_zpow_anti {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {e₁ e₂ : ℤ}
    (he : e₁ ≤ e₂) (he₂ : e₂ ≤ 0) : b ^ e₁ ≤ a ^ e₂ := by
  have hb1 : 1 ≤ b := ha.trans hab
  refine (zpow_le_zpow_right₀ hb1 he).trans ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, e₂ = -(m : ℤ) := ⟨(-e₂).toNat, by omega⟩
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hab m)

/-- Product-reciprocal power bound: for $p \ge 2$ and $a + b + c \le d$,
$p^a p^b p^{-d} \le p^{-c}$. -/
theorem inv_pow_add_le_inv_pow {p : ℕ} (hp : 2 ≤ p) {a b c d : ℕ} (h : a + b + c ≤ d) :
    (p : ℝ) ^ a * (p : ℝ) ^ b * ((p : ℝ) ^ d)⁻¹ ≤ ((p : ℝ) ^ c)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hpow := pow_le_pow_right₀ hp1 h
  rw [pow_add, pow_add] at hpow
  have hden : (p : ℝ) ^ d ≠ 0 := by positivity
  have hdiv : (p : ℝ) ^ c ≠ 0 := by positivity
  calc (p : ℝ) ^ a * (p : ℝ) ^ b * ((p : ℝ) ^ d)⁻¹
      = ((p : ℝ) ^ a * (p : ℝ) ^ b * (p : ℝ) ^ c) / ((p : ℝ) ^ d * (p : ℝ) ^ c) := by
        field_simp [hden, hdiv]
    _ ≤ (p : ℝ) ^ d / ((p : ℝ) ^ d * (p : ℝ) ^ c) :=
        div_le_div_of_nonneg_right hpow (by positivity)
    _ = ((p : ℝ) ^ c)⁻¹ := by field_simp [hden, hdiv]

/-- Double of the binomial coefficient $\binom{h}{2}$ in $\mathbb{N}$:
$2 \binom{h}{2} = h(h - 1)$. -/
theorem two_mul_choose_two_nat (h : ℕ) : 2 * h.choose 2 = h * (h - 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add]
    rcases h with _ | h
    · simp
    · simp_all; ring

/-- Cancellation of division by $2$ in the triangular number identity:
$2 (h(h + 1) / 2) = h(h + 1)$. -/
theorem two_mul_tri_nat (h : ℕ) : 2 * (h * (h + 1) / 2) = h * (h + 1) := by
  rcases Nat.even_or_odd h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨m, hm⟩ : ∃ m, (k + k) * (k + k + 1) = 2 * m := ⟨k * (2 * k + 1), by ring⟩
    rw [hm]; omega
  · obtain ⟨m, hm⟩ : ∃ m, (2 * k + 1) * (2 * k + 1 + 1) = 2 * m :=
      ⟨(2 * k + 1) * (k + 1), by ring⟩
    rw [hm]; omega

/-- Exponential domination of shifted linear growth by base $b \ge 2$: if $s < t$, $a \le t$,
and $t - s \le b^{t - a}$, then $n - s \le b^{n - a}$ for all $n \ge t$. -/
theorem nat_sub_le_pow_sub {a b s t : ℕ} (hb : 2 ≤ b) (hst : s < t) (hat : a ≤ t)
    (hbase : ((t - s : ℕ) : ℝ) ≤ (b : ℝ) ^ (t - a)) :
    ∀ n, t ≤ n → ((n - s : ℕ) : ℝ) ≤ (b : ℝ) ^ (n - a) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hns : (1 : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - s)
    have hstep : ((n + 1 - s : ℕ) : ℝ) ≤ (b : ℝ) * ((n - s : ℕ) : ℝ) := by
      have h1 : ((n + 1 - s : ℕ) : ℝ) = ((n - s : ℕ) : ℝ) + 1 := by
        rw [show n + 1 - s = (n - s) + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [h1]; nlinarith
    calc ((n + 1 - s : ℕ) : ℝ) ≤ (b : ℝ) * ((n - s : ℕ) : ℝ) := hstep
      _ ≤ (b : ℝ) * (b : ℝ) ^ (n - a) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (b : ℝ) ^ (n + 1 - a) := by
          rw [show n + 1 - a = (n - a) + 1 by omega, pow_succ']

end Helpers

section PoissonLambda

private lemma one_sub_inv_pow_pos_nat {p : ℕ} (hp : 2 ≤ p) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - ((p : ℝ) ^ k)⁻¹ := by
  have hpow : (1 : ℝ) < (p : ℝ) ^ k := one_lt_pow₀ (one_lt_natCast_of_two_le hp) (by omega)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hpow)

private lemma one_sub_inv_pow_anti_nat {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) {k : ℕ}
    (hk : 1 ≤ k) : (1 - ((q : ℝ) ^ k)⁻¹)⁻¹ ≤ (1 - ((p : ℝ) ^ k)⁻¹)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by positivity) k
  have hpow_le : (p : ℝ) ^ k ≤ (q : ℝ) ^ k := by gcongr
  exact inv_anti₀ (one_sub_inv_pow_pos_nat hp hk) (by linarith [inv_anti₀ hp_pos hpow_le])

/-- The limiting Poisson parameter $\lambda_p = (1 - p^{-1})^{-1} (1 - p^{-2})^{-1}
(1 - p^{-3})^{-1}$ governing totally isotropic $3$-dimensional subspaces of $\mathbb{F}_p^n$. -/
noncomputable def poissonLambda (p : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹)⁻¹ * (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ * (1 - ((p : ℝ) ^ 3)⁻¹)⁻¹

/-- Definitional unfolding of `poissonLambda`. -/
theorem poissonLambda_def (p : ℕ) :
    poissonLambda p =
      (1 - (p : ℝ)⁻¹)⁻¹ * (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ * (1 - ((p : ℝ) ^ 3)⁻¹)⁻¹ := rfl

/-- For every $p \ge 2$, the Poisson parameter $\lambda_p$ is strictly positive. -/
theorem poissonLambda_pos {p : ℕ} (hp : 2 ≤ p) : 0 < poissonLambda p := by
  rw [poissonLambda_def]
  have h1 : 0 < 1 - (p : ℝ)⁻¹ := by simpa using one_sub_inv_pow_pos_nat hp (k := 1) (by decide)
  have h2 : 0 < 1 - ((p : ℝ) ^ 2)⁻¹ := one_sub_inv_pow_pos_nat hp (k := 2) (by decide)
  have h3 : 0 < 1 - ((p : ℝ) ^ 3)⁻¹ := one_sub_inv_pow_pos_nat hp (k := 3) (by decide)
  positivity

/-- For every $p \ge 2$, the Poisson parameter $\lambda_p$ is nonnegative. -/
theorem poissonLambda_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ poissonLambda p :=
  (poissonLambda_pos hp).le

/-- The Poisson parameter $\lambda_p$ is antitone in $p \ge 2$: if $2 \le p \le q$, then
$\lambda_q \le \lambda_p$. -/
theorem poissonLambda_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    poissonLambda q ≤ poissonLambda p := by
  rw [poissonLambda_def, poissonLambda_def]
  have hq : 2 ≤ q := hp.trans hpq
  have h1 : (1 - (q : ℝ)⁻¹)⁻¹ ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    simpa using one_sub_inv_pow_anti_nat hp hpq (k := 1) (by decide)
  have h2 := one_sub_inv_pow_anti_nat hp hpq (k := 2) (by decide)
  have h3 := one_sub_inv_pow_anti_nat hp hpq (k := 3) (by decide)
  have hp1 : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ :=
    (inv_pos.mpr (by simpa using one_sub_inv_pow_pos_nat hp (k := 1) (by decide))).le
  have hp2 : 0 ≤ (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ :=
    (inv_pos.mpr (one_sub_inv_pow_pos_nat hp (k := 2) (by decide))).le
  have hq2 : 0 ≤ (1 - ((q : ℝ) ^ 2)⁻¹)⁻¹ :=
    (inv_pos.mpr (one_sub_inv_pow_pos_nat hq (k := 2) (by decide))).le
  have hq3 : 0 ≤ (1 - ((q : ℝ) ^ 3)⁻¹)⁻¹ :=
    (inv_pos.mpr (one_sub_inv_pow_pos_nat hq (k := 3) (by decide))).le
  exact mul_le_mul (mul_le_mul h1 h2 hq2 hp1) h3 hq3 (mul_nonneg hp1 hp2)

/-- Exact rational value of the Poisson parameter at $p = 2$: $\lambda_2 = 64 / 21$. -/
theorem poissonLambda_two_eq : poissonLambda 2 = 64 / 21 := by
  rw [poissonLambda_def]; norm_num

/-- For every $p \ge 2$, the Poisson parameter satisfies $\lambda_p \le 64 / 21$. -/
theorem poissonLambda_le_two {p : ℕ} (hp : 2 ≤ p) : poissonLambda p ≤ 64 / 21 :=
  (poissonLambda_antitone (by decide) hp).trans_eq poissonLambda_two_eq

/-- The nonnegative real Poisson parameter $\lambda_p$ as an element of $\mathbb{R}_{\ge 0}$. -/
noncomputable def poissonLambdaNNReal (p : ℕ) : ℝ≥0 := Real.toNNReal (poissonLambda p)

/-- Coercion of `poissonLambdaNNReal p` back to `ℝ` equals `poissonLambda p` for $p \ge 2$. -/
@[simp, grind =]
theorem coe_poissonLambdaNNReal {p : ℕ} (hp : 2 ≤ p) :
    (poissonLambdaNNReal p : ℝ) = poissonLambda p :=
  Real.coe_toNNReal (poissonLambda p) (poissonLambda_nonneg hp)

/-- The finite-$n$ normalized Gaussian binomial parameter
$\lambda_p(n) = \binom{n}{3}_p p^{-3(n-3)}$. -/
noncomputable def poissonLambdaSeq (p n : ℕ) : ℝ :=
  qBinom (p : ℝ) n 3 * ((p : ℝ) ^ (3 * (n - 3)))⁻¹

/-- Definitional unfolding of `poissonLambdaSeq`. -/
theorem poissonLambdaSeq_def (p n : ℕ) :
    poissonLambdaSeq p n = qBinom (p : ℝ) n 3 * ((p : ℝ) ^ (3 * (n - 3)))⁻¹ := rfl

/-- Exact product formula for $\lambda_p(n)$ when $p \ge 2$ and $n \ge 3$:
$\lambda_p(n) = \lambda_p (1 - p^{-n})(1 - p^{-(n-1)})(1 - p^{-(n-2)})$. -/
theorem poissonLambdaSeq_eq {p n : ℕ} (hp : 2 ≤ p) (hn : 3 ≤ n) :
    poissonLambdaSeq p n =
      poissonLambda p * (1 - ((p : ℝ) ^ n)⁻¹) * (1 - ((p : ℝ) ^ (n - 1))⁻¹) *
        (1 - ((p : ℝ) ^ (n - 2))⁻¹) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := one_lt_natCast_of_two_le hp
  have hpow_ne : (p : ℝ) ^ (3 * (n - 3)) ≠ 0 := by positivity
  rw [poissonLambdaSeq_def, qBinom_eq_pow_mul_prod_div_prod hp1 hn, poissonLambda_def]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero, inv_pow]
  have hden1 : 1 - (p : ℝ)⁻¹ ≠ 0 := by
    simpa using (one_sub_inv_pow_pos_nat hp (k := 1) (by decide)).ne'
  have hden2 : 1 - ((p : ℝ) ^ 2)⁻¹ ≠ 0 := (one_sub_inv_pow_pos_nat hp (k := 2) (by decide)).ne'
  have hden3 : 1 - ((p : ℝ) ^ 3)⁻¹ ≠ 0 := (one_sub_inv_pow_pos_nat hp (k := 3) (by decide)).ne'
  norm_num only
  rw [pow_one]
  field_simp [hpow_ne, hden1, hden2, hden3]

/-- For all $p, n \in \mathbb{N}$, $\lambda_p(n) \ge 0$. -/
theorem poissonLambdaSeq_nonneg (p n : ℕ) : 0 ≤ poissonLambdaSeq p n :=
  mul_nonneg (qBinom_nonneg (Nat.cast_nonneg p) n 3)
    (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg p) _))

/-- For all $p \ge 2$ and $n \ge 3$, $\lambda_p(n) \le \lambda_p$. -/
theorem poissonLambdaSeq_le_poissonLambda {p n : ℕ} (hp : 2 ≤ p) (hn : 3 ≤ n) :
    poissonLambdaSeq p n ≤ poissonLambda p := by
  rw [poissonLambdaSeq_eq hp hn]
  have hlam : 0 ≤ poissonLambda p := poissonLambda_nonneg hp
  have hb : ∀ m, 1 ≤ m → 0 ≤ 1 - ((p : ℝ) ^ m)⁻¹ ∧ 1 - ((p : ℝ) ^ m)⁻¹ ≤ 1 := fun m hm ↦
    ⟨(one_sub_inv_pow_pos_nat hp hm).le, by linarith [show 0 ≤ ((p : ℝ) ^ m)⁻¹ by positivity]⟩
  obtain ⟨h0p, h0l⟩ := hb n (by omega)
  obtain ⟨h1p, h1l⟩ := hb (n - 1) (by omega)
  obtain ⟨h2p, h2l⟩ := hb (n - 2) (by omega)
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h0l hlam) h1l h1p
    (mul_nonneg hlam zero_le_one)) h2l h2p (by positivity)).trans_eq (by ring)

private lemma tendsto_one_sub_inv_pow_sub {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ 1 - ((p : ℝ) ^ (n - j))⁻¹) atTop (𝓝 1) := by
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_natCast_of_two_le hp)
  have hpow : Tendsto (fun m : ℕ ↦ ((p : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt
  simpa using tendsto_const_nhds.sub
    (hpow.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + j, fun n hn ↦ by omega⟩))

/-- For fixed $p \ge 2$, $\lim_{n \to \infty} \lambda_p(n) = \lambda_p$. -/
theorem tendsto_poissonLambdaSeq_atTop {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (poissonLambdaSeq p) atTop (𝓝 (poissonLambda p)) := by
  have hlim :
      Tendsto (fun n : ℕ ↦ poissonLambda p * (1 - ((p : ℝ) ^ n)⁻¹) *
        (1 - ((p : ℝ) ^ (n - 1))⁻¹) * (1 - ((p : ℝ) ^ (n - 2))⁻¹))
        atTop (𝓝 (poissonLambda p)) := by
    simpa [Nat.sub_zero] using ((tendsto_const_nhds.mul (tendsto_one_sub_inv_pow_sub hp 0)).mul
      (tendsto_one_sub_inv_pow_sub hp 1)).mul (tendsto_one_sub_inv_pow_sub hp 2)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (poissonLambdaSeq_eq hp hn).symm

private lemma pow_sub_choose_two_le_cast_descFactorial (m k : ℕ) :
    (m : ℝ) ^ k - (k.choose 2 : ℝ) * (m : ℝ) ^ (k - 1) ≤
      ((Nat.descFactorial m k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge m (k + 1) with hlt | hle
    · have hchoose : m ≤ (k + 1).choose 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hlt; omega
        · rcases eq_or_ne k 1 with rfl | hk1
          · simp; omega
          · have hk2 : 2 ≤ k := by omega
            have hmul : 2 * (k + 1) ≤ (k + 1) * k := by nlinarith
            omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, Nat.add_sub_cancel]
      have hsub_le : (m : ℝ) - ((k + 1).choose 2 : ℝ) ≤ 0 := by
        have : (m : ℝ) ≤ ((k + 1).choose 2 : ℝ) := by exact_mod_cast hchoose
        linarith
      rw [show (m : ℝ) ^ (k + 1) - ((k + 1).choose 2 : ℝ) * (m : ℝ) ^ k =
        (m : ℝ) ^ k * ((m : ℝ) - ((k + 1).choose 2 : ℝ)) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub_le
    · have hmk_pos : 0 ≤ (m : ℝ) - (k : ℝ) := by
        have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
        linarith
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ m)]
      have hmul := mul_le_mul_of_nonneg_left ih hmk_pos
      rcases k with _ | k
      · simp
      · have hch : ((k + 2).choose 2 : ℝ) = (k + 1 : ℝ) + ((k + 1).choose 2 : ℝ) := by
          norm_cast; rw [Nat.choose_succ_succ, Nat.choose_one_right]
        have hrem : 0 ≤ (k + 1 : ℝ) * ((k + 1).choose 2 : ℝ) * (m : ℝ) ^ k := by positivity
        calc (m : ℝ) ^ (k + 2) - ((k + 2).choose 2 : ℝ) * (m : ℝ) ^ (k + 1)
            ≤ (m : ℝ) ^ (k + 2) - ((k + 2).choose 2 : ℝ) * (m : ℝ) ^ (k + 1) +
                (k + 1 : ℝ) * ((k + 1).choose 2 : ℝ) * (m : ℝ) ^ k := le_add_of_nonneg_right hrem
          _ = ((m : ℝ) - ((k + 1 : ℕ) : ℝ)) *
                ((m : ℝ) ^ (k + 1) - ((k + 1).choose 2 : ℝ) * (m : ℝ) ^ k) := by
                rw [hch, Nat.cast_add, Nat.cast_one]; ring
          _ ≤ ((m : ℝ) - ((k + 1 : ℕ) : ℝ)) *
                ((Nat.descFactorial m (k + 1) : ℕ) : ℝ) := hmul

/-- Lower bound on the normalized $k$-th falling-factorial moment of $\binom{n}{3}_p$ for
$p \ge 1$ and $k \ge 1$:
$\lambda_p(n)^k - \binom{k}{2} \lambda_p(n)^{k-1} p^{-3(n-3)} \le (\binom{n}{3}_p)_k p^{-3k(n-3)}$.
-/
theorem descFactorial_qBinom_three_lower {p n k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) :
    poissonLambdaSeq p n ^ k -
      (k.choose 2 : ℝ) * poissonLambdaSeq p n ^ (k - 1) * ((p : ℝ) ^ (3 * (n - 3)))⁻¹ ≤
      ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ := by
  have hbound := pow_sub_choose_two_le_cast_descFactorial (qBinom p n 3) k
  rw [qBinom_natCast] at hbound
  have hdiv : 0 ≤ ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_right hbound hdiv
  let N : ℝ := (p : ℝ) ^ (3 * (n - 3))
  have hN_pos : 0 < N := by
    have : 0 < (p : ℝ) := by exact_mod_cast hp
    positivity
  have hpow_eq : (p : ℝ) ^ ((n - 3) * (3 * k)) = N ^ k := by
    dsimp only [N]; rw [← pow_mul]; congr 1; ring
  have hpow_split : N ^ k = N ^ (k - 1) * N := by
    nth_rw 1 [show k = (k - 1) + 1 by omega]; rw [pow_succ]
  have halg : poissonLambdaSeq p n ^ k -
      (k.choose 2 : ℝ) * poissonLambdaSeq p n ^ (k - 1) * N⁻¹ =
      (qBinom (p : ℝ) n 3 ^ k - (k.choose 2 : ℝ) * qBinom (p : ℝ) n 3 ^ (k - 1)) *
        (N ^ k)⁻¹ := by
    rw [poissonLambdaSeq_def]
    change (qBinom (p : ℝ) n 3 * N⁻¹) ^ k -
        (k.choose 2 : ℝ) * (qBinom (p : ℝ) n 3 * N⁻¹) ^ (k - 1) * N⁻¹ =
      (qBinom (p : ℝ) n 3 ^ k - (k.choose 2 : ℝ) * qBinom (p : ℝ) n 3 ^ (k - 1)) * (N ^ k)⁻¹
    rw [mul_pow, mul_pow, inv_pow, inv_pow, hpow_split]
    field_simp [hN_pos.ne']
  have hle : poissonLambdaSeq p n ^ k -
      (k.choose 2 : ℝ) * poissonLambdaSeq p n ^ (k - 1) * N⁻¹ ≤
      ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * (N ^ k)⁻¹ := by
    exact halg.trans_le (by rwa [hpow_eq] at hmul)
  rwa [← hpow_eq] at hle

/-- Upper bound on the normalized $k$-th falling-factorial moment of $\binom{n}{3}_p$:
$(\binom{n}{3}_p)_k p^{-3k(n-3)} \le \lambda_p(n)^k$. -/
theorem descFactorial_qBinom_three_upper (p n k : ℕ) :
    ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ ≤
      poissonLambdaSeq p n ^ k := by
  have hpow_eq : (p : ℝ) ^ ((n - 3) * (3 * k)) = ((p : ℝ) ^ (3 * (n - 3))) ^ k := by
    rw [← pow_mul]; congr 1; ring
  have hle : ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) ≤ (qBinom (p : ℝ) n 3) ^ k := by
    rw [← qBinom_natCast]
    exact_mod_cast Nat.descFactorial_le_pow (qBinom p n 3) k
  calc ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹
      ≤ (qBinom (p : ℝ) n 3) ^ k * (((p : ℝ) ^ (3 * (n - 3))) ^ k)⁻¹ := by
        rw [hpow_eq]; exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ = poissonLambdaSeq p n ^ k := by rw [poissonLambdaSeq_def, mul_pow, inv_pow]

/-- For fixed $p \ge 2$ and every $k \in \mathbb{N}$, the normalized falling-factorial moment of
$\binom{n}{3}_p$ converges to $\lambda_p^k$ as $n \to \infty$. -/
theorem tendsto_descFactorial_qBinom_three_atTop {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    Tendsto (fun n : ℕ ↦
      ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹)
      atTop (𝓝 (poissonLambda p ^ k)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := one_lt_natCast_of_two_le hp
  have hlam : Tendsto (poissonLambdaSeq p) atTop (𝓝 (poissonLambda p)) :=
    tendsto_poissonLambdaSeq_atTop hp
  have hupper : Tendsto (fun n : ℕ ↦ poissonLambdaSeq p n ^ k) atTop (𝓝 (poissonLambda p ^ k)) :=
    hlam.pow k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hinv_pow : Tendsto (fun n : ℕ ↦ ((p : ℝ) ^ (3 * (n - 3)))⁻¹) atTop (𝓝 0) := by
    have hbase : Tendsto (fun m : ℕ ↦ ((p : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
    exact hbase.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 3, fun n hn ↦ by omega⟩)
  have hlower :
      Tendsto (fun n : ℕ ↦ poissonLambdaSeq p n ^ k -
        (k.choose 2 : ℝ) * poissonLambdaSeq p n ^ (k - 1) * ((p : ℝ) ^ (3 * (n - 3)))⁻¹)
        atTop (𝓝 (poissonLambda p ^ k)) := by
    have hsub :=
      ((tendsto_const_nhds (x := (k.choose 2 : ℝ))).mul (hlam.pow (k - 1))).mul hinv_pow
    simpa using hupper.sub hsub
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    (Eventually.of_forall fun _ ↦ descFactorial_qBinom_three_lower (by omega) hk)
    (Eventually.of_forall fun n ↦ descFactorial_qBinom_three_upper p n k)

end PoissonLambda

section NeumannPraeger

private lemma one_sub_add_pow_le_prod_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ d : ℕ, 1 ≤ d → 1 - x - x ^ 2 + x ^ (d + 1) ≤ ∏ j ∈ Finset.range d, (1 - x ^ (j + 1))
  | 0, hd => absurd hd (by omega)
  | 1, _ => by rw [Finset.prod_range_one]; ring_nf; rfl
  | d + 2, _ => by
    have ih := one_sub_add_pow_le_prod_one_sub hx0 hx1 (d + 1) (by omega)
    have hfac : 0 ≤ 1 - x ^ (d + 2) := by linarith [pow_le_one₀ hx0 hx1 (n := d + 2)]
    have hpow : x ^ (d + 2) ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx1 (by omega : 2 ≤ d + 2)
    have hrem : 0 ≤ x ^ (d + 2) * (x ^ 2 - x ^ (d + 2)) :=
      mul_nonneg (pow_nonneg hx0 _) (sub_nonneg.mpr hpow)
    have hdiff : (1 - x - x ^ 2 + x ^ (d + 2)) * (1 - x ^ (d + 2)) -
        (1 - x - x ^ 2 + x ^ (d + 3)) = x ^ (d + 2) * (x ^ 2 - x ^ (d + 2)) := by
      rw [show d + 3 = (d + 2) + 1 by omega, pow_succ']; ring
    rw [Finset.prod_range_succ]
    exact (by linarith : 1 - x - x ^ 2 + x ^ (d + 3) ≤ _).trans
      (mul_le_mul_of_nonneg_right ih hfac)

private lemma one_sub_sub_sq_le_prod_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    1 - x - x ^ 2 ≤ ∏ j ∈ Finset.range d, (1 - x ^ (j + 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Finset.prod_range_zero]; nlinarith [sq_nonneg x]
  · linarith [one_sub_add_pow_le_prod_one_sub hx0 hx1 d hd, pow_nonneg hx0 (d + 1)]

/-- Positivity of the Neumann–Praeger denominator $1 - p^{-1} - p^{-2}$ for $p \ge 2$. -/
theorem one_sub_inv_sub_inv_sq_pos {p : ℕ} (hp : 2 ≤ p) :
    0 < 1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h2 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := inv_le_of_inv_le₀ (by norm_num) (by nlinarith)
  linarith

/-- Uniform bound on the Neumann–Praeger prefactor:
$(1 - p^{-1} - p^{-2})^{-1} \le 4$ for every $p \ge 2$. -/
theorem inv_one_sub_inv_sub_inv_sq_le_four {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ ≤ 4 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h2 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := inv_le_of_inv_le₀ (by norm_num) (by nlinarith)
  have hlow : (1 / 4 : ℝ) ≤ 1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹ := by linarith
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hlow
  norm_num at hinv
  exact hinv

/-- Neumann–Praeger upper bound on the Gaussian binomial coefficient: for $p \ge 2$ and all
$n, d \in \mathbb{N}$, $\binom{n}{d}_p \le (1 - p^{-1} - p^{-2})^{-1} p^{d(n-d)}$. -/
theorem qBinom_le_neumannPraeger {p : ℕ} (hp : 2 ≤ p) (n d : ℕ) :
    qBinom (p : ℝ) n d ≤
      (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ * (p : ℝ) ^ (d * (n - d)) := by
  have hc_pos : 0 < 1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹ := one_sub_inv_sub_inv_sq_pos hp
  rcases lt_or_ge n d with hnd | hdn
  · rw [qBinom_eq_zero_of_lt _ hnd]; positivity
  · have hp1 : (1 : ℝ) < (p : ℝ) := one_lt_natCast_of_two_le hp
    have hinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hinv1 : (p : ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hp1).le
    rw [qBinom_eq_pow_mul_prod_div_prod hp1 hdn]
    have hnum_le : ∏ j ∈ Finset.range d, (1 - (p : ℝ)⁻¹ ^ (n - j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ by linarith [pow_le_one₀ hinv0 hinv1 (n := n - j)])
        (fun j _ ↦ by linarith [pow_nonneg hinv0 (n - j)])
    have hden_ge : 1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹ ≤
        ∏ j ∈ Finset.range d, (1 - (p : ℝ)⁻¹ ^ (j + 1)) := by
      simpa [inv_pow] using one_sub_sub_sq_le_prod_one_sub hinv0 hinv1 d
    have hpow_nonneg : 0 ≤ (p : ℝ) ^ (d * (n - d)) := by positivity
    calc (p : ℝ) ^ (d * (n - d)) * (∏ j ∈ Finset.range d, (1 - (p : ℝ)⁻¹ ^ (n - j))) /
          ∏ j ∈ Finset.range d, (1 - (p : ℝ)⁻¹ ^ (j + 1))
        ≤ (p : ℝ) ^ (d * (n - d)) / ∏ j ∈ Finset.range d, (1 - (p : ℝ)⁻¹ ^ (j + 1)) :=
          div_le_div_of_nonneg_right
            (by simpa using mul_le_mul_of_nonneg_left hnum_le hpow_nonneg)
            (hc_pos.le.trans hden_ge)
      _ ≤ (p : ℝ) ^ (d * (n - d)) / (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹) :=
          div_le_div_of_nonneg_left hpow_nonneg hc_pos hden_ge
      _ = (1 - (p : ℝ)⁻¹ - ((p : ℝ) ^ 2)⁻¹)⁻¹ * (p : ℝ) ^ (d * (n - d)) := by
          rw [div_eq_mul_inv, mul_comm]

/-- Uniform factor-$4$ upper bound on the Gaussian binomial coefficient: for $p \ge 2$ and all
$n, d \in \mathbb{N}$, $\binom{n}{d}_p \le 4 p^{d(n-d)}$. -/
theorem qBinom_le_four_mul_pow {p : ℕ} (hp : 2 ≤ p) (n d : ℕ) :
    qBinom (p : ℝ) n d ≤ 4 * (p : ℝ) ^ (d * (n - d)) :=
  (qBinom_le_neumannPraeger hp n d).trans
    (mul_le_mul_of_nonneg_right (inv_one_sub_inv_sub_inv_sq_le_four hp) (by positivity))

end NeumannPraeger

end Papers.arxiv_2502_05821
