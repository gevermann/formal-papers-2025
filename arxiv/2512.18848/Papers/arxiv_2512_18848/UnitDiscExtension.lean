module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurgül Gökgöz, "Generalized Chebyshev
   Acceleration on the unit disc", arXiv:2512.18848 (v1), https://arxiv.org/abs/2512.18848v1.
   Original paper copyright (c) 2025 Nurgül Gökgöz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18848.GeneralizedChebyshev

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral Unit-Disc Extension of Generalized $A_2$ Chebyshev Acceleration

Formalization of Section 3 of Nurgül Gökgöz, *Generalized Chebyshev Acceleration on the unit disc*
(`arXiv:2512.18848v1`, `chebydisc.tex`):

1. **Deltoid spectral applicability and power-stepped convergence**: the spectral inclusion
   predicate `Papers.arxiv_2512_18848.IsDeltoidApplicable M lam₁` requiring $\lambda_1 \in S(M)$,
   $\lambda_1 \ne 0$, and $\mu / \lambda_1 \in \Delta$ for all $\mu \in \sigma(M)$, its power-map
   characterization `IsDeltoidApplicable (M ^ k) (lam₁ ^ k) ↔ ∀ μ ∈ spectrum ℂ M,
   (μ / lam₁) ^ k ∈ Δ`, and end-to-end convergence of both
   `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter` and
   `Papers.arxiv_2512_18848.a2ChebyshevExactIter` applied to $M^k$ toward
   `Papers.arxiv_2512_18848.stationarySol M g` (including normal-matrix specializations with
   $\widetilde{M} = M^*$).
2. **Unique dominant eigenvalue (Section 3.1, Theorem 1, and Table )**:
   - existence of the least positive integer $k$ such that
     $\|\mu / \lambda_1\| \le 1 / 3^{1/k}$ for all non-dominant eigenvalues $\mu \ne \lambda_1$
     (`Papers.arxiv_2512_18848.exists_least_pos_forall_ne_dominant_norm_div_le`);
   - repaired sharp Theorem 1
     (`Papers.arxiv_2512_18848.isDeltoidApplicable_pow_of_unique_dominant`,
     `Papers.arxiv_2512_18848.tendsto_a2Chebyshev_pow_of_unique_dominant`, and
     `Papers.arxiv_2512_18848.exists_least_pos_isDeltoidApplicable_and_tendsto_of_unique_dominant`
     ) establishing deltoid applicability and semi-iterative convergence for **all** $m \ge k$;
   - verified three-decimal truncation bounds for all seven entries $k = 1, \dots, 7$ of
      (`Papers.arxiv_2512_18848.inv_rpow_three_table_bounds`);
   - verified counterexample to the literal unguarded quantifier in
     (`Papers.arxiv_2512_18848.not_exists_pos_forall_mem_spectrum_norm_div_le_rpow_three` and
     `Papers.arxiv_2512_18848.exists_unique_dominant_not_forall_spectrum_le_inv_rpow_three`).
3. **Several dominant eigenvalues (Section 3.2, Theorem 2)**:
   - characterization of complex roots of unity via Mathlib's `IsOfFinOrder`
     (`∃ d > 0, z ^ d = 1`) and non-root-of-unity of $(3 + 4i) / 5$
     (`Papers.arxiv_2512_18848.not_isOfFinOrder_three_add_four_I_div_five`);
   - Theorem 2, Part (1)
     (`Papers.arxiv_2512_18848.exists_pos_isDeltoidApplicable_pow_of_pairwise_rootOfUnity` and
     `Papers.arxiv_2512_18848.exists_pos_isDeltoidApplicable_and_tendsto_of_pairwise_rootOfUnity`)
     together with a concrete $3 \times 3$ non-degenerate witness
     (`Papers.arxiv_2512_18848.exists_several_dominant_pairwise_rootOfUnity_witness`): when
     $|S| \ge 2$ and all pairwise ratios in $S$ have finite multiplicative order, some $k > 0$
     renders $M^k$ deltoid applicable for every $\lambda_1 \in S$;
   - Theorem 2, Part (2)
     (`Papers.arxiv_2512_18848.not_isDeltoidApplicable_pow_of_not_rootOfUnity` and
     `Papers.arxiv_2512_18848.forall_not_isDeltoidApplicable_pow_of_exists_not_rootOfUnity`):
     when some ratio $\lambda_1 / \lambda_2$ in $S$ is not a root of unity,
     $(\lambda_2 / \lambda_1)^k \notin \Delta$, $\|f_m((\lambda_2 / \lambda_1)^k)\| \to \infty$, and
     `IsDeltoidApplicable (M ^ k) Λ₁` fails for every $k > 0$ and every scale $\Lambda_1 \in
     \mathbb{C}$;
   - verified convergence counterexample
     (`Papers.arxiv_2512_18848.exists_several_dominant_not_rootOfUnity_yet_a2Chebyshev_converges`)
     showing that the semi-iterative sequence can still converge when $\rho(M)^k$ is small enough
     that denominator growth dominates numerator growth, alongside a genuine divergence witness
     (`Papers.arxiv_2512_18848.exists_several_dominant_not_rootOfUnity_a2Chebyshev_diverges`)
     when $\rho(M)$ is close to $1$.

## Main declarations

- `Papers.arxiv_2512_18848.inv_rpow_three_table_bounds`,
  `Papers.arxiv_2512_18848.not_isOfFinOrder_three_add_four_I_div_five`.
- `Papers.arxiv_2512_18848.IsDeltoidApplicable`,
  `Papers.arxiv_2512_18848.isDeltoidApplicable_def`,
  `Papers.arxiv_2512_18848.isDeltoidApplicable_iff`,
  `Papers.arxiv_2512_18848.isDeltoidApplicable_pow_iff`,
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_pow_of_isDeltoidApplicable`,
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevExactIter_pow_of_isDeltoidApplicable`, and
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_pow_conjTranspose_of_isDeltoidApplicable`
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevExactIter_pow_conjTranspose_of_isDeltoidApplicable`.
- `Papers.arxiv_2512_18848.not_exists_pos_forall_mem_spectrum_norm_div_le_rpow_three`,
  `Papers.arxiv_2512_18848.exists_unique_dominant_not_forall_spectrum_le_inv_rpow_three`,
  `Papers.arxiv_2512_18848.exists_least_pos_forall_ne_dominant_norm_div_le`,
  `Papers.arxiv_2512_18848.isDeltoidApplicable_pow_of_unique_dominant`,
  `Papers.arxiv_2512_18848.tendsto_a2Chebyshev_pow_of_unique_dominant`,
  `Papers.arxiv_2512_18848.exists_least_pos_isDeltoidApplicable_and_tendsto_of_unique_dominant`.
- `Papers.arxiv_2512_18848.exists_pos_isDeltoidApplicable_pow_of_pairwise_rootOfUnity`,
  `Papers.arxiv_2512_18848.exists_pos_isDeltoidApplicable_and_tendsto_of_pairwise_rootOfUnity`,
  `Papers.arxiv_2512_18848.exists_several_dominant_pairwise_rootOfUnity_witness`,
  `Papers.arxiv_2512_18848.not_isDeltoidApplicable_pow_of_not_rootOfUnity`,
  `Papers.arxiv_2512_18848.forall_not_isDeltoidApplicable_pow_of_exists_not_rootOfUnity`,
  `Papers.arxiv_2512_18848.exists_several_dominant_not_rootOfUnity_yet_a2Chebyshev_converges`,
  `Papers.arxiv_2512_18848.exists_several_dominant_not_rootOfUnity_a2Chebyshev_diverges`.

## Source correspondence

- `chebydisc.tex` (`arXiv:2512.18848v1`):
  - Section 3, restrictions (1)–(2) and power-preimage observation (lines 194–216):
  `Papers.arxiv_2512_18848.IsDeltoidApplicable`,
  `Papers.arxiv_2512_18848.isDeltoidApplicable_pow_iff`,
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_pow_of_isDeltoidApplicable`,
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevExactIter_pow_of_isDeltoidApplicable`, and
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevSimpleIter_pow_conjTranspose_of_isDeltoidApplicable`
  `Papers.arxiv_2512_18848.tendsto_a2ChebyshevExactIter_pow_conjTranspose_of_isDeltoidApplicable`.
  - Section 3.1, Theorem 1 (, lines 228–241) and Table (,
    lines 244–249): `Papers.arxiv_2512_18848.exists_least_pos_forall_ne_dominant_norm_div_le`,
    `Papers.arxiv_2512_18848.isDeltoidApplicable_pow_of_unique_dominant`,
    `Papers.arxiv_2512_18848.tendsto_a2Chebyshev_pow_of_unique_dominant`,
    `Papers.arxiv_2512_18848.exists_least_pos_isDeltoidApplicable_and_tendsto_of_unique_dominant`,
    `Papers.arxiv_2512_18848.inv_rpow_three_table_bounds`,
    `Papers.arxiv_2512_18848.not_exists_pos_forall_mem_spectrum_norm_div_le_rpow_three`,
    `Papers.arxiv_2512_18848.exists_unique_dominant_not_forall_spectrum_le_inv_rpow_three`.
  - Section 3.2, Theorem 2 (, lines 340–353):
    `Papers.arxiv_2512_18848.not_isOfFinOrder_three_add_four_I_div_five`,
    `Papers.arxiv_2512_18848.exists_pos_isDeltoidApplicable_pow_of_pairwise_rootOfUnity`,
    `Papers.arxiv_2512_18848.exists_pos_isDeltoidApplicable_and_tendsto_of_pairwise_rootOfUnity`,
    `Papers.arxiv_2512_18848.exists_several_dominant_pairwise_rootOfUnity_witness`,
    `Papers.arxiv_2512_18848.not_isDeltoidApplicable_pow_of_not_rootOfUnity`,
    `Papers.arxiv_2512_18848.forall_not_isDeltoidApplicable_pow_of_exists_not_rootOfUnity`,
    `Papers.arxiv_2512_18848.exists_several_dominant_not_rootOfUnity_yet_a2Chebyshev_converges`,
    `Papers.arxiv_2512_18848.exists_several_dominant_not_rootOfUnity_a2Chebyshev_diverges`.

## Formalization Notes

- Formalization notes on `arXiv:2512.18848v1`:
  - In Section 3 (line 212), the inline definition of dominant eigenvalue writes
    $\lambda = \rho(M)$ rather than $|\lambda| = \rho(M)$ (used in lines 72, 179, 196, 235, 349).
  - In Section 3.1, Theorem 1 (, line 229), the literal inequality
    $1 / \sqrt[k]{3} \ge |\lambda / \lambda_1|$ quantified over *all* eigenvalues $\lambda$ of $M$
    is impossible at $\lambda = \lambda_1 \ne 0$ since $|\lambda_1 / \lambda_1| = 1 >
    1 / \sqrt[k]{3}$ for every $k \ge 1$
    (`Papers.arxiv_2512_18848.not_exists_pos_forall_mem_spectrum_norm_div_le_rpow_three` and
    `Papers.arxiv_2512_18848.exists_unique_dominant_not_forall_spectrum_le_inv_rpow_three`). As
    the proof of Theorem 1 makes explicit (lines 234–240), the condition applies to all eigenvalues
    $\lambda \ne \lambda_1$ (while $(\lambda_1 / \lambda_1)^m = 1 \in \Delta$ holds automatically),
    which we formalize in
    `Papers.arxiv_2512_18848.exists_least_pos_forall_ne_dominant_norm_div_le` and
    `Papers.arxiv_2512_18848.isDeltoidApplicable_pow_of_unique_dominant`.
  - In Section 3.2, Theorem 2(2) (, lines 344–345 and 351–353), the statement
    that the spectral deltoid hypothesis is never satisfied for any $M^k$ ($k \ge 1$) holds for
    every choice of scale $\Lambda_1$
    (`Papers.arxiv_2512_18848.not_isDeltoidApplicable_pow_of_not_rootOfUnity`). However, the
    final sentence of the proof claiming that the semi-iterative sequence itself never converges
    because $\|f_m((\lambda_2 / \lambda_1)^k)\| \to \infty$ overlooks division by the denominator
    $f_m(1 / \lambda_1^k)$: when $\rho(M)^k$ is small (e.g., $\rho(M) = 3 / 10$),
    $|f_m(1 / \lambda_1^k)|$ grows faster than $|f_m((\lambda_2 / \lambda_1)^k)|$ and the iterates
    converge for every initial vector
    (`Papers.arxiv_2512_18848.exists_several_dominant_not_rootOfUnity_yet_a2Chebyshev_converges`),
    whereas genuine divergence occurs when $\rho(M)$ is close to $1$ (e.g., $\rho(M) = 9 / 10$,
    `Papers.arxiv_2512_18848.exists_several_dominant_not_rootOfUnity_a2Chebyshev_diverges`).
-/

public section

namespace Papers.arxiv_2512_18848

open Filter Matrix
open scoped NNReal ENNReal Topology

private lemma one_div_rpow_three_pow {k : ℕ} (hk : 0 < k) :
    (1 / (3 : ℝ) ^ ((1 : ℝ) / k)) ^ k = 1 / 3 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [_root_.one_div_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / k)) k,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), one_div_mul_cancel hk_pos.ne', Real.rpow_one]

private lemma nat_ind3_local (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hstep : ∀ m, P m → P (m + 1) → P (m + 2) → P (m + 3)) (m : ℕ) : P m := by
  suffices hall : ∀ n, P n ∧ P (n + 1) ∧ P (n + 2) from (hall m).1
  intro n
  induction n with
  | zero => exact ⟨h0, h1, h2⟩
  | succ k ih => exact ⟨ih.2.1, ih.2.2, hstep k ih.1 ih.2.1 ih.2.2⟩

/-! ### Cube-root threshold table bounds -/

private lemma inv_rpow_three_bounds_of_pow {k : ℕ} {val : ℝ} (hk : 0 < k) (hv₀ : 0 ≤ val)
    (hlo : val ^ k < 1 / 3) (hhi : 1 / 3 < (val + 1 / 1000) ^ k) :
    val < 1 / (3 : ℝ) ^ ((1 : ℝ) / k) ∧
      1 / (3 : ℝ) ^ ((1 : ℝ) / k) < val + 1 / 1000 := by
  have hpow := one_div_rpow_three_pow hk
  have hr_nn : 0 ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / k) := by positivity
  have hv₁_nn : 0 ≤ val + 1 / 1000 := by linarith
  exact ⟨lt_of_pow_lt_pow_left₀ k hr_nn (hpow.symm ▸ hlo),
    lt_of_pow_lt_pow_left₀ k hv₁_nn (hpow.symm ▸ hhi)⟩

/-- Verification of all seven three-decimal truncations of $1 / 3^{1/k}$ for $1 \le k \le 7$:
each pair `(k, val)` satisfies `val < 1 / 3 ^ (1 / k) < val + 1 / 1000`. -/
theorem inv_rpow_three_table_bounds :
    ∀ k val, (k, val) ∈
        ([(1, (333 : ℝ) / 1000), (2, 577 / 1000), (3, 693 / 1000),
          (4, 759 / 1000), (5, 802 / 1000), (6, 832 / 1000), (7, 854 / 1000)] :
          List (ℕ × ℝ)) →
      val < 1 / (3 : ℝ) ^ ((1 : ℝ) / k) ∧
        1 / (3 : ℝ) ^ ((1 : ℝ) / k) < val + 1 / 1000 := by
  intro k val hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact inv_rpow_three_bounds_of_pow (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Non-root-of-unity witness $(3 + 4i) / 5$ -/

private lemma re_im_three_add_four_I_pow_succ (n : ℕ) :
    ∃ a b : ℤ, (((3 : ℂ) + 4 * Complex.I) ^ (n + 1)).re = (5 * a + 3 : ℤ) ∧
      (((3 : ℂ) + 4 * Complex.I) ^ (n + 1)).im = (5 * b + 4 : ℤ) := by
  induction n with
  | zero =>
    refine ⟨0, 0, ?_, ?_⟩ <;> simp
  | succ m ih =>
    rcases ih with ⟨a, b, hre, him⟩
    refine ⟨3 * a - 4 * b - 2, 4 * a + 3 * b + 4, ?_, ?_⟩
    · rw [pow_succ, Complex.mul_re, hre, him]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.add_im,
        Complex.mul_im, Complex.I_im, mul_one]
      norm_num
      ring
    · rw [pow_succ, Complex.mul_im, hre, him]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.add_im,
        Complex.mul_im, Complex.I_im, mul_one]
      norm_num
      ring

/-- The unit-modulus rational Gaussian point $(3 + 4i) / 5$ is not a root of unity. -/
theorem not_isOfFinOrder_three_add_four_I_div_five :
    ¬ IsOfFinOrder (((3 : ℂ) + 4 * Complex.I) / 5) := by
  intro hfin
  obtain ⟨d, hd, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h5 : (5 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
  rw [div_pow, div_eq_one_iff_eq h5] at hpow
  have him_eq := congr_arg Complex.im hpow
  have hrhs : ((5 : ℂ) ^ (n + 1)).im = 0 := by
    have hcast : (5 : ℂ) ^ (n + 1) = (((5 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  obtain ⟨_, b, _, him⟩ := re_im_three_add_four_I_pow_succ n
  rw [him, hrhs] at him_eq
  have hb : 5 * b + 4 = 0 := Int.cast_eq_zero.mp him_eq
  omega

/-! ### Deltoid spectral applicability and power-stepped convergence -/

section DeltoidApplicable

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma nonempty_of_mem_spectrum {M : Matrix n n ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    Nonempty n := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  have hunit : IsUnit (algebraMap ℂ (Matrix n n ℂ) μ - M) :=
    ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  exact spectrum.notMem_iff.mpr hunit hμ

private lemma mulVec_pow_add_powerIterRhs_of_fixed {A : Matrix n n ℂ} {b x : n → ℂ}
    (hx : x = A *ᵥ x + b) (k : ℕ) :
    x = (A ^ k) *ᵥ x + powerIterRhs A b k := by
  have hsub : (1 - A) *ᵥ x = b := by
    rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add']
    exact hx
  have hpow : (1 - A ^ k) *ᵥ x = powerIterRhs A b k := by
    rw [← geom_sum_mul_neg A k, ← mulVec_mulVec, hsub, powerIterRhs_def]
  rwa [sub_mulVec, one_mulVec, sub_eq_iff_eq_add'] at hpow

/-- Spectral applicability condition for generalized $A_2$ Chebyshev acceleration on a complex
matrix $M$ with scale eigenvalue $\lambda_1$: $\lambda_1$ is a nonzero dominant eigenvalue of $M$
and $\mu / \lambda_1 \in \Delta$ for every eigenvalue $\mu \in \sigma(M)$. -/
def IsDeltoidApplicable (M : Matrix n n ℂ) (lam₁ : ℂ) : Prop :=
  lam₁ ∈ dominantEigenvalues M ∧ lam₁ ≠ 0 ∧ ∀ μ ∈ spectrum ℂ M, μ / lam₁ ∈ Complex.steinerDeltoid

/-- Definitional formula for `Papers.arxiv_2512_18848.IsDeltoidApplicable`. -/
theorem isDeltoidApplicable_def (M : Matrix n n ℂ) (lam₁ : ℂ) :
    IsDeltoidApplicable M lam₁ ↔
      lam₁ ∈ dominantEigenvalues M ∧ lam₁ ≠ 0 ∧
        ∀ μ ∈ spectrum ℂ M, μ / lam₁ ∈ Complex.steinerDeltoid :=
  Iff.rfl

@[simp, grind =]
theorem isDeltoidApplicable_iff {M : Matrix n n ℂ} {lam₁ : ℂ} :
    IsDeltoidApplicable M lam₁ ↔
      lam₁ ∈ dominantEigenvalues M ∧ lam₁ ≠ 0 ∧
        ∀ μ ∈ spectrum ℂ M, μ / lam₁ ∈ Complex.steinerDeltoid :=
  Iff.rfl

private lemma norm_pos_and_lt_one_of_isDeltoidApplicable {M : Matrix n n ℂ} {lam₁ : ℂ}
    (hρ : spectralRadius ℂ M < 1) (h : IsDeltoidApplicable M lam₁) :
    0 < ‖lam₁‖ ∧ ‖lam₁‖ < 1 := by
  obtain ⟨hdom, hne, _⟩ := isDeltoidApplicable_iff.mp h
  have hρ_eq := (mem_dominantEigenvalues_iff_spectralRadius.mp hdom).2
  have hlt : (‖lam₁‖₊ : ℝ≥0∞) < 1 := hρ_eq ▸ hρ
  exact ⟨norm_pos_iff.mpr hne, by exact_mod_cast hlt⟩

/-- Power-preimage characterization of `Papers.arxiv_2512_18848.IsDeltoidApplicable`: for
$k > 0$ and a nonzero dominant eigenvalue $\lambda_1$ of $M$, $M^k$ is deltoid-applicable with
scale $\lambda_1^k$ if and only if $(\mu / \lambda_1)^k \in \Delta$ for every
$\mu \in \sigma(M)$. -/
theorem isDeltoidApplicable_pow_iff {M : Matrix n n ℂ} {k : ℕ} (hk : 0 < k) {lam₁ : ℂ}
    (hdom : lam₁ ∈ dominantEigenvalues M) (hne : lam₁ ≠ 0) :
    IsDeltoidApplicable (M ^ k) (lam₁ ^ k) ↔
      ∀ μ ∈ spectrum ℂ M, (μ / lam₁) ^ k ∈ Complex.steinerDeltoid := by
  have : Nonempty n := nonempty_of_mem_spectrum (mem_dominantEigenvalues_iff.mp hdom).1
  rw [isDeltoidApplicable_iff, dominantEigenvalues_pow M hk, spectrum_pow_matrix M k]
  refine ⟨fun ⟨_, _, hall⟩ μ hμ ↦ ?_, fun hall ↦ ⟨⟨lam₁, hdom, rfl⟩, pow_ne_zero k hne, ?_⟩⟩
  · rw [div_pow]
    exact hall (μ ^ k) ⟨μ, hμ, rfl⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    rw [← div_pow]
    exact hall μ hμ

/-- Power-stepped convergence for `Papers.arxiv_2512_18848.a2ChebyshevSimpleIter`: if
$\rho(M) < 1$, $k > 0$, `Papers.arxiv_2512_18848.IsConjugateEigenPartner M Mtilde`, and
`IsDeltoidApplicable (M ^ k) Λ₁`, then the simplified generalized $A_2$ Chebyshev sequence applied
to $M^k$ and $\widetilde{M}^k$ converges to `Papers.arxiv_2512_18848.stationarySol M g` for
every initial vector $x_0$. -/
theorem tendsto_a2ChebyshevSimpleIter_pow_of_isDeltoidApplicable {M Mtilde : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) {k : ℕ} (hk : 0 < k)
    (hpartner : IsConjugateEigenPartner M Mtilde) {Λ₁ : ℂ}
    (hdeltoid : IsDeltoidApplicable (M ^ k) Λ₁) {g gtilde : n → ℂ}
    (hxtilde : stationarySol M g = Mtilde *ᵥ stationarySol M g + gtilde) (x₀ : n → ℂ) :
    Tendsto (a2ChebyshevSimpleIter (M ^ k) (Mtilde ^ k) (powerIterRhs M g k)
      (powerIterRhs Mtilde gtilde k) Λ₁ x₀) atTop (nhds (stationarySol M g)) := by
  obtain ⟨h0, h1⟩ :=
    norm_pos_and_lt_one_of_isDeltoidApplicable (spectralRadius_pow_lt_one hρ hk) hdeltoid
  exact tendsto_a2ChebyshevSimpleIter_of_mem_steinerDeltoid h0 h1 (hpartner.pow k)
    (isDeltoidApplicable_iff.mp hdeltoid).2.2
    (mulVec_pow_add_powerIterRhs_of_fixed (stationarySol_eq_mulVec_add hρ g) k)
    (mulVec_pow_add_powerIterRhs_of_fixed hxtilde k) x₀

/-- Power-stepped convergence for `Papers.arxiv_2512_18848.a2ChebyshevExactIter`: if
$\rho(M) < 1$, $k > 0$, `Papers.arxiv_2512_18848.IsConjugateEigenPartner M Mtilde`, and
`IsDeltoidApplicable (M ^ k) Λ₁`, then the exact $f_2$-initialized generalized $A_2$ Chebyshev
sequence applied to $M^k$ and $\widetilde{M}^k$ converges to
`Papers.arxiv_2512_18848.stationarySol M g` for every initial vector $x_0$. -/
theorem tendsto_a2ChebyshevExactIter_pow_of_isDeltoidApplicable {M Mtilde : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) {k : ℕ} (hk : 0 < k)
    (hpartner : IsConjugateEigenPartner M Mtilde) {Λ₁ : ℂ}
    (hdeltoid : IsDeltoidApplicable (M ^ k) Λ₁) {g gtilde : n → ℂ}
    (hxtilde : stationarySol M g = Mtilde *ᵥ stationarySol M g + gtilde) (x₀ : n → ℂ) :
    Tendsto (a2ChebyshevExactIter (M ^ k) (Mtilde ^ k) (powerIterRhs M g k)
      (powerIterRhs Mtilde gtilde k) Λ₁ x₀) atTop (nhds (stationarySol M g)) := by
  obtain ⟨h0, h1⟩ :=
    norm_pos_and_lt_one_of_isDeltoidApplicable (spectralRadius_pow_lt_one hρ hk) hdeltoid
  exact tendsto_a2ChebyshevExactIter_of_mem_steinerDeltoid h0 h1 (hpartner.pow k)
    (isDeltoidApplicable_iff.mp hdeltoid).2.2
    (mulVec_pow_add_powerIterRhs_of_fixed (stationarySol_eq_mulVec_add hρ g) k)
    (mulVec_pow_add_powerIterRhs_of_fixed hxtilde k) x₀

/-- Normal-matrix specialization of `tendsto_a2ChebyshevSimpleIter_pow_of_isDeltoidApplicable` using
$\widetilde{M} = M^*$ and $\widetilde{\mathbf{g}} = (I - M^*)\mathbf{x}$. -/
theorem tendsto_a2ChebyshevSimpleIter_pow_conjTranspose_of_isDeltoidApplicable
    (M : Matrix n n ℂ) [IsStarNormal M] (hρ : spectralRadius ℂ M < 1) {k : ℕ} (hk : 0 < k)
    {Λ₁ : ℂ} (hdeltoid : IsDeltoidApplicable (M ^ k) Λ₁) (g x₀ : n → ℂ) :
    Tendsto (a2ChebyshevSimpleIter (M ^ k) ((Mᴴ) ^ k) (powerIterRhs M g k)
      (powerIterRhs Mᴴ ((1 - Mᴴ) *ᵥ stationarySol M g) k) Λ₁ x₀)
      atTop (nhds (stationarySol M g)) := by
  have hxtilde : stationarySol M g =
      Mᴴ *ᵥ stationarySol M g + (1 - Mᴴ) *ᵥ stationarySol M g := by
    rw [sub_mulVec, one_mulVec, add_sub_cancel]
  exact tendsto_a2ChebyshevSimpleIter_pow_of_isDeltoidApplicable hρ hk
    (isConjugateEigenPartner_conjTranspose_of_isStarNormal M) hdeltoid hxtilde x₀

/-- Normal-matrix specialization of `tendsto_a2ChebyshevExactIter_pow_of_isDeltoidApplicable` using
$\widetilde{M} = M^*$ and $\widetilde{\mathbf{g}} = (I - M^*)\mathbf{x}$. -/
theorem tendsto_a2ChebyshevExactIter_pow_conjTranspose_of_isDeltoidApplicable
    (M : Matrix n n ℂ) [IsStarNormal M] (hρ : spectralRadius ℂ M < 1) {k : ℕ} (hk : 0 < k)
    {Λ₁ : ℂ} (hdeltoid : IsDeltoidApplicable (M ^ k) Λ₁) (g x₀ : n → ℂ) :
    Tendsto (a2ChebyshevExactIter (M ^ k) ((Mᴴ) ^ k) (powerIterRhs M g k)
      (powerIterRhs Mᴴ ((1 - Mᴴ) *ᵥ stationarySol M g) k) Λ₁ x₀)
      atTop (nhds (stationarySol M g)) := by
  have hxtilde : stationarySol M g =
      Mᴴ *ᵥ stationarySol M g + (1 - Mᴴ) *ᵥ stationarySol M g := by
    rw [sub_mulVec, one_mulVec, add_sub_cancel]
  exact tendsto_a2ChebyshevExactIter_pow_of_isDeltoidApplicable hρ hk
    (isConjugateEigenPartner_conjTranspose_of_isStarNormal M) hdeltoid hxtilde x₀

end DeltoidApplicable

/-! ### Unique dominant eigenvalue: threshold existence, sharp applicability, and refutation -/

section UniqueDominant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For any matrix $M$ and nonzero eigenvalue $\lambda_1 \in \sigma(M)$, no positive integer $k > 0$
can satisfy $\|\mu / \lambda_1\| \le 1 / 3^{1/k}$ for *every* $\mu \in \sigma(M)$, because at
$\mu = \lambda_1$ one has $\|\lambda_1 / \lambda_1\| = 1 > 1 / 3^{1/k}$. -/
theorem not_exists_pos_forall_mem_spectrum_norm_div_le_rpow_three {M : Matrix n n ℂ} {lam₁ : ℂ}
    (hlam₁ : lam₁ ∈ spectrum ℂ M) (hne : lam₁ ≠ 0) :
    ¬ ∃ k : ℕ, 0 < k ∧ ∀ μ ∈ spectrum ℂ M, ‖μ / lam₁‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / k) := by
  rintro ⟨k, hk, hall⟩
  have hle := hall lam₁ hlam₁
  rw [div_self hne, norm_one] at hle
  have hpow : (1 : ℝ) ≤ (1 / (3 : ℝ) ^ ((1 : ℝ) / k)) ^ k := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hle k
  rw [one_div_rpow_three_pow hk] at hpow
  norm_num at hpow

/-- Existence of the least positive exponent $k > 0$ contracting all non-dominant eigenvalue ratios
of a matrix with a unique nonzero dominant eigenvalue into the closed disc of radius
$1 / 3^{1/k}$. -/
theorem exists_least_pos_forall_ne_dominant_norm_div_le {M : Matrix n n ℂ} {lam₁ : ℂ}
    (hρ₀ : 0 < spectralRadius ℂ M) (hdom : dominantEigenvalues M = {lam₁}) :
    ∃ k : ℕ, IsLeast {k : ℕ | 0 < k ∧
      ∀ μ ∈ spectrum ℂ M, μ ≠ lam₁ → ‖μ / lam₁‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / k)} k := by
  classical
  have hlam₁_dom : lam₁ ∈ dominantEigenvalues M := hdom ▸ Set.mem_singleton lam₁
  obtain ⟨_, hmax⟩ := mem_dominantEigenvalues_iff.mp hlam₁_dom
  have hρ_eq := (mem_dominantEigenvalues_iff_spectralRadius.mp hlam₁_dom).2
  have hlam₁_pos : 0 < ‖lam₁‖ := by
    have hpos : (0 : ℝ≥0∞) < (‖lam₁‖₊ : ℝ≥0∞) := hρ_eq ▸ hρ₀
    exact_mod_cast hpos
  let S : Set ℕ :=
    {k : ℕ | 0 < k ∧ ∀ μ ∈ spectrum ℂ M, μ ≠ lam₁ → ‖μ / lam₁‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / k)}
  suffices hne_S : S.Nonempty from ⟨sInf S, Nat.sInf_mem hne_S, fun a ha ↦ Nat.sInf_le ha⟩
  let F : Finset ℂ := (finite_spectrum M).toFinset.erase lam₁
  rcases F.eq_empty_or_nonempty with hF_empty | hF_ne
  · refine ⟨1, Nat.one_pos, fun μ hμ hne_μ ↦ ?_⟩
    have hmemF : μ ∈ F := Finset.mem_erase.mpr ⟨hne_μ, (finite_spectrum M).mem_toFinset.mpr hμ⟩
    rw [hF_empty] at hmemF
    exact absurd hmemF (Finset.notMem_empty μ)
  · obtain ⟨μ₂, hμ₂_F, hμ₂_max⟩ := F.exists_max_image (fun μ ↦ ‖μ / lam₁‖) hF_ne
    obtain ⟨hne₂, hμ₂_fin⟩ := Finset.mem_erase.mp hμ₂_F
    have hμ₂_spec : μ₂ ∈ spectrum ℂ M := (finite_spectrum M).mem_toFinset.mp hμ₂_fin
    have hlt_norm : ‖μ₂‖ < ‖lam₁‖ := by
      refine lt_of_le_of_ne (hmax μ₂ hμ₂_spec) fun heq ↦ hne₂ ?_
      have hμ₂_dom : μ₂ ∈ dominantEigenvalues M :=
        mem_dominantEigenvalues_iff.mpr ⟨hμ₂_spec, fun ν hν ↦ (hmax ν hν).trans_eq heq.symm⟩
      rwa [hdom, Set.mem_singleton_iff] at hμ₂_dom
    have hq_lt : ‖μ₂ / lam₁‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one hlam₁_pos).mpr hlt_norm
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (μ₂ / lam₁)) hq_lt
    have hev : ∀ᶠ k : ℕ in atTop, ‖μ₂ / lam₁‖ ^ k < 1 / 3 :=
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let k : ℕ := max 1 N
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos (le_max_left 1 N)
    have hqk_le : ‖μ₂ / lam₁‖ ^ k ≤ (1 / (3 : ℝ) ^ ((1 : ℝ) / k)) ^ k := by
      rw [one_div_rpow_three_pow hk_pos]
      exact (hN k (le_max_right 1 N)).le
    have hq_le : ‖μ₂ / lam₁‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / k) :=
      le_of_pow_le_pow_left₀ hk_pos.ne' (by positivity) hqk_le
    refine ⟨k, hk_pos, fun μ hμ hne_μ ↦ ?_⟩
    have hmemF : μ ∈ F := Finset.mem_erase.mpr ⟨hne_μ, (finite_spectrum M).mem_toFinset.mpr hμ⟩
    exact (hμ₂_max μ hmemF).trans hq_le

/-- Sharp spectral unit-disc extension for a unique dominant eigenvalue: if
`dominantEigenvalues M = {lam₁}` with $\lambda_1 \ne 0$ and $k > 0$ satisfies
$\|\mu / \lambda_1\| \le 1 / 3^{1/k}$ for all $\mu \in \sigma(M) \setminus \{\lambda_1\}$, then
`IsDeltoidApplicable (M ^ m) (lam₁ ^ m)` holds for **every** integer $m \ge k$. -/
theorem isDeltoidApplicable_pow_of_unique_dominant {M : Matrix n n ℂ} {lam₁ : ℂ}
    (hdom : dominantEigenvalues M = {lam₁}) (hne : lam₁ ≠ 0) {k : ℕ} (hk : 0 < k)
    (hle : ∀ μ ∈ spectrum ℂ M, μ ≠ lam₁ → ‖μ / lam₁‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / k))
    {m : ℕ} (hm : k ≤ m) :
    IsDeltoidApplicable (M ^ m) (lam₁ ^ m) := by
  have hlam₁_dom : lam₁ ∈ dominantEigenvalues M := hdom ▸ Set.mem_singleton lam₁
  have hm_pos : 0 < m := lt_of_lt_of_le hk hm
  rw [isDeltoidApplicable_pow_iff hm_pos hlam₁_dom hne]
  intro μ hμ
  by_cases hμ_eq : μ = lam₁
  · rw [hμ_eq, div_self hne, one_pow]
    exact Complex.one_mem_steinerDeltoid
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hpow_k : ‖μ / lam₁‖ ^ k ≤ 1 / 3 := by
      calc
        ‖μ / lam₁‖ ^ k ≤ (1 / (3 : ℝ) ^ ((1 : ℝ) / k)) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) (hle μ hμ hμ_eq) k
        _ = 1 / 3 := one_div_rpow_three_pow hk
    have hnorm_le_one : ‖μ / lam₁‖ ≤ 1 := by
      have h1 : ‖μ / lam₁‖ ^ k ≤ (1 : ℝ) ^ k := by rw [one_pow]; linarith
      exact le_of_pow_le_pow_left₀ hk.ne' zero_le_one h1
    have hpow_d : ‖μ / lam₁‖ ^ d ≤ 1 := pow_le_one₀ (norm_nonneg _) hnorm_le_one
    refine Complex.mem_steinerDeltoid_of_norm_le_one_third ?_
    rw [norm_pow, pow_add]
    calc
      ‖μ / lam₁‖ ^ k * ‖μ / lam₁‖ ^ d ≤ (1 / 3) * 1 :=
        mul_le_mul hpow_k hpow_d (pow_nonneg (norm_nonneg _) d) (by norm_num)
      _ = 1 / 3 := mul_one _

/-- End-to-end convergence for a unique dominant eigenvalue: under $\rho(M) < 1$,
`dominantEigenvalues M = {lam₁}` with $\lambda_1 \ne 0$, `IsConjugateEigenPartner M Mtilde`, and
$\|\mu / \lambda_1\| \le 1 / 3^{1/k}$ for all $\mu \ne \lambda_1$, both `a2ChebyshevSimpleIter` and
`a2ChebyshevExactIter` applied to $M^m$ converge to `stationarySol M g` for every $m \ge k$. -/
theorem tendsto_a2Chebyshev_pow_of_unique_dominant {M Mtilde : Matrix n n ℂ}
    (hρ : spectralRadius ℂ M < 1) {lam₁ : ℂ} (hdom : dominantEigenvalues M = {lam₁})
    (hne : lam₁ ≠ 0) (hpartner : IsConjugateEigenPartner M Mtilde) {k : ℕ} (hk : 0 < k)
    (hle : ∀ μ ∈ spectrum ℂ M, μ ≠ lam₁ → ‖μ / lam₁‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / k))
    {m : ℕ} (hm : k ≤ m) {g gtilde : n → ℂ}
    (hxtilde : stationarySol M g = Mtilde *ᵥ stationarySol M g + gtilde) (x₀ : n → ℂ) :
    IsDeltoidApplicable (M ^ m) (lam₁ ^ m) ∧
      Tendsto (a2ChebyshevSimpleIter (M ^ m) (Mtilde ^ m) (powerIterRhs M g m)
        (powerIterRhs Mtilde gtilde m) (lam₁ ^ m) x₀) atTop (nhds (stationarySol M g)) ∧
      Tendsto (a2ChebyshevExactIter (M ^ m) (Mtilde ^ m) (powerIterRhs M g m)
        (powerIterRhs Mtilde gtilde m) (lam₁ ^ m) x₀) atTop (nhds (stationarySol M g)) := by
  have hm_pos : 0 < m := lt_of_lt_of_le hk hm
  have hdel := isDeltoidApplicable_pow_of_unique_dominant hdom hne hk hle hm
  exact ⟨hdel,
    tendsto_a2ChebyshevSimpleIter_pow_of_isDeltoidApplicable hρ hm_pos hpartner hdel hxtilde x₀,
    tendsto_a2ChebyshevExactIter_pow_of_isDeltoidApplicable hρ hm_pos hpartner hdel hxtilde x₀⟩

/-- Packaged threshold-existence and convergence theorem for a unique dominant eigenvalue: if
$0 < \rho(M) < 1$, `dominantEigenvalues M = {lam₁}`, and `IsConjugateEigenPartner M Mtilde`, then
there exists a least positive integer $k$ with $\|\mu / \lambda_1\| \le 1 / 3^{1/k}$ for all
$\mu \in \sigma(M) \setminus \{\lambda_1\}$, and for every $m \ge k$ both generalized Chebyshev
semi-iterative schemes on $M^m$ are deltoid-applicable and converge to `stationarySol M g`. -/
theorem exists_least_pos_isDeltoidApplicable_and_tendsto_of_unique_dominant
    {M Mtilde : Matrix n n ℂ} (hρ₀ : 0 < spectralRadius ℂ M) (hρ₁ : spectralRadius ℂ M < 1)
    {lam₁ : ℂ} (hdom : dominantEigenvalues M = {lam₁})
    (hpartner : IsConjugateEigenPartner M Mtilde) :
    ∃ k : ℕ,
      IsLeast {j : ℕ | 0 < j ∧
        ∀ μ ∈ spectrum ℂ M, μ ≠ lam₁ → ‖μ / lam₁‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / j)} k ∧
      ∀ ⦃m : ℕ⦄, k ≤ m →
        IsDeltoidApplicable (M ^ m) (lam₁ ^ m) ∧
          ∀ {g gtilde : n → ℂ},
            stationarySol M g = Mtilde *ᵥ stationarySol M g + gtilde →
            ∀ x₀ : n → ℂ,
              Tendsto (a2ChebyshevSimpleIter (M ^ m) (Mtilde ^ m) (powerIterRhs M g m)
                (powerIterRhs Mtilde gtilde m) (lam₁ ^ m) x₀) atTop (nhds (stationarySol M g)) ∧
              Tendsto (a2ChebyshevExactIter (M ^ m) (Mtilde ^ m) (powerIterRhs M g m)
                (powerIterRhs Mtilde gtilde m) (lam₁ ^ m) x₀) atTop (nhds (stationarySol M g)) := by
  obtain ⟨k, hk_least⟩ := exists_least_pos_forall_ne_dominant_norm_div_le hρ₀ hdom
  have hlam₁_dom : lam₁ ∈ dominantEigenvalues M := hdom ▸ Set.mem_singleton lam₁
  have hne : lam₁ ≠ 0 := by
    rintro rfl
    have hρ_eq := (mem_dominantEigenvalues_iff_spectralRadius.mp hlam₁_dom).2
    simp only [nnNorm_zero, ENNReal.coe_zero] at hρ_eq
    exact hρ₀.ne hρ_eq
  refine ⟨k, hk_least, fun m hm ↦ ⟨?_, fun {g gtilde} hxtilde x₀ ↦ ?_⟩⟩
  · exact isDeltoidApplicable_pow_of_unique_dominant hdom hne hk_least.1.1 hk_least.1.2 hm
  · exact (tendsto_a2Chebyshev_pow_of_unique_dominant hρ₁ hdom hne hpartner hk_least.1.1
      hk_least.1.2 hm hxtilde x₀).2

end UniqueDominant

/-! ### Several dominant eigenvalues: root-of-unity dichotomy -/

section SeveralDominant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Multiple dominant eigenvalues with pairwise root-of-unity ratios: if $|S| \ge 2$ and
$\lambda_1 / \lambda_2$ has finite multiplicative order for all $\lambda_1, \lambda_2 \in S$, then
there exists a positive integer $k > 0$ such that `IsDeltoidApplicable (M ^ k) (lam₁ ^ k)` holds
for every $\lambda_1 \in S$. -/
theorem exists_pos_isDeltoidApplicable_pow_of_pairwise_rootOfUnity {M : Matrix n n ℂ}
    (hcard : 2 ≤ (dominantEigenvalues M).ncard)
    (hroot : ∀ lam₁ ∈ dominantEigenvalues M, ∀ lam₂ ∈ dominantEigenvalues M,
      IsOfFinOrder (lam₁ / lam₂)) :
    ∃ k : ℕ, 0 < k ∧ ∀ lam₁ ∈ dominantEigenvalues M, IsDeltoidApplicable (M ^ k) (lam₁ ^ k) := by
  classical
  have hS_ne : (dominantEigenvalues M).Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [hE, Set.ncard_empty] at hcard
    omega
  obtain ⟨lam₀, hlam₀⟩ := hS_ne
  obtain ⟨hlam₀_ne, _⟩ := ne_zero_of_mem_dominantEigenvalues_of_two_le_ncard hcard hlam₀
  have hlam₀_pos : 0 < ‖lam₀‖ := norm_pos_iff.mpr hlam₀_ne
  have hnorm_eq : ∀ μ ∈ dominantEigenvalues M, ‖μ‖ = ‖lam₀‖ := fun μ hμ ↦
    le_antisymm ((mem_dominantEigenvalues_iff.mp hlam₀).2 μ (mem_dominantEigenvalues_iff.mp hμ).1)
      ((mem_dominantEigenvalues_iff.mp hμ).2 lam₀ (mem_dominantEigenvalues_iff.mp hlam₀).1)
  have hroot_pow : ∀ lam₁ ∈ dominantEigenvalues M, ∀ lam₂ ∈ dominantEigenvalues M,
      ∃ d : ℕ, 0 < d ∧ (lam₁ / lam₂) ^ d = 1 :=
    fun lam₁ h1 lam₂ h2 ↦ isOfFinOrder_iff_pow_eq_one.mp (hroot lam₁ h1 lam₂ h2)
  let F : Finset ℂ := (finite_dominantEigenvalues M).toFinset
  let ordPair : ℂ × ℂ → ℕ := fun p ↦
    if hp : p.1 ∈ dominantEigenvalues M ∧ p.2 ∈ dominantEigenvalues M then
      (hroot_pow p.1 hp.1 p.2 hp.2).choose
    else 1
  have hord_pos : ∀ p : ℂ × ℂ, 0 < ordPair p := fun p ↦ by
    dsimp [ordPair]
    split_ifs with hp
    · exact (hroot_pow p.1 hp.1 p.2 hp.2).choose_spec.1
    · exact Nat.one_pos
  let k₀ : ℕ := ∏ p ∈ F ×ˢ F, ordPair p
  have hk₀_pos : 0 < k₀ := Finset.prod_pos fun p _ ↦ hord_pos p
  have hk₀_pow : ∀ μ ∈ dominantEigenvalues M, ∀ lam₁ ∈ dominantEigenvalues M,
      (μ / lam₁) ^ k₀ = 1 := by
    intro μ hμ lam₁ hlam₁
    have hmem : (μ, lam₁) ∈ F ×ˢ F := Finset.mem_product.mpr
      ⟨(finite_dominantEigenvalues M).mem_toFinset.mpr hμ,
        (finite_dominantEigenvalues M).mem_toFinset.mpr hlam₁⟩
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem ordPair hmem
    have hspec : (μ / lam₁) ^ ordPair (μ, lam₁) = 1 := by
      have hp_mem : μ ∈ dominantEigenvalues M ∧ lam₁ ∈ dominantEigenvalues M := ⟨hμ, hlam₁⟩
      dsimp [ordPair]
      simp only [hp_mem]
      exact (hroot_pow μ hμ lam₁ hlam₁).choose_spec.2
    dsimp [k₀]
    rw [hq, pow_mul, hspec, one_pow]
  let R : Finset ℂ := (finite_spectrum M).toFinset \ F
  have hk₁_exists : ∃ k₁ : ℕ, 0 < k₁ ∧ ∀ γ ∈ R, (‖γ‖ / ‖lam₀‖) ^ k₁ ≤ 1 / 3 := by
    rcases R.eq_empty_or_nonempty with hR_empty | hR_ne
    · refine ⟨1, Nat.one_pos, fun γ hγ ↦ ?_⟩
      rw [hR_empty] at hγ
      exact absurd hγ (Finset.notMem_empty γ)
    · obtain ⟨γ₀, hγ₀_R, hγ₀_max⟩ := R.exists_max_image (fun γ ↦ ‖γ‖ / ‖lam₀‖) hR_ne
      obtain ⟨hγ₀_fin, hγ₀_not_F⟩ := Finset.mem_sdiff.mp hγ₀_R
      have hγ₀_spec : γ₀ ∈ spectrum ℂ M := (finite_spectrum M).mem_toFinset.mp hγ₀_fin
      have hγ₀_not_dom : γ₀ ∉ dominantEigenvalues M := fun hdom ↦
        hγ₀_not_F ((finite_dominantEigenvalues M).mem_toFinset.mpr hdom)
      have hγ₀_lt : ‖γ₀‖ < ‖lam₀‖ := by
        refine lt_of_le_of_ne ((mem_dominantEigenvalues_iff.mp hlam₀).2 γ₀ hγ₀_spec) fun heq ↦
          hγ₀_not_dom ?_
        exact mem_dominantEigenvalues_iff.mpr ⟨hγ₀_spec, fun ν hν ↦
          ((mem_dominantEigenvalues_iff.mp hlam₀).2 ν hν).trans_eq heq.symm⟩
      have hq_lt : ‖γ₀‖ / ‖lam₀‖ < 1 := (div_lt_one hlam₀_pos).mpr hγ₀_lt
      have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
      refine ⟨max 1 N, lt_of_lt_of_le Nat.one_pos (le_max_left 1 N), fun γ hγ ↦ ?_⟩
      calc
        (‖γ‖ / ‖lam₀‖) ^ max 1 N ≤ (‖γ₀‖ / ‖lam₀‖) ^ max 1 N :=
          pow_le_pow_left₀ (by positivity) (hγ₀_max γ hγ) _
        _ ≤ 1 / 3 := (hN (max 1 N) (le_max_right 1 N)).le
  obtain ⟨k₁, hk₁_pos, hk₁_bound⟩ := hk₁_exists
  refine ⟨k₀ * k₁, Nat.mul_pos hk₀_pos hk₁_pos, fun lam₁ hlam₁ ↦ ?_⟩
  obtain ⟨hlam₁_ne, _⟩ := ne_zero_of_mem_dominantEigenvalues_of_two_le_ncard hcard hlam₁
  rw [isDeltoidApplicable_pow_iff (Nat.mul_pos hk₀_pos hk₁_pos) hlam₁ hlam₁_ne]
  intro μ hμ
  by_cases hμ_dom : μ ∈ dominantEigenvalues M
  · rw [pow_mul, hk₀_pow μ hμ_dom lam₁ hlam₁, one_pow]
    exact Complex.one_mem_steinerDeltoid
  · have hμ_R : μ ∈ R := Finset.mem_sdiff.mpr ⟨(finite_spectrum M).mem_toFinset.mpr hμ,
      fun hF ↦ hμ_dom ((finite_dominantEigenvalues M).mem_toFinset.mp hF)⟩
    have hnorm_div : ‖μ / lam₁‖ = ‖μ‖ / ‖lam₀‖ := by rw [norm_div, hnorm_eq lam₁ hlam₁]
    have hpow_k₁ : ‖μ / lam₁‖ ^ k₁ ≤ 1 / 3 := hnorm_div ▸ hk₁_bound μ hμ_R
    have hle_one : ‖μ / lam₁‖ ^ k₁ ≤ 1 := by linarith
    refine Complex.mem_steinerDeltoid_of_norm_le_one_third ?_
    rw [norm_pow, mul_comm k₀ k₁, pow_mul]
    obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
    rw [hm₀, pow_succ']
    calc
      ‖μ / lam₁‖ ^ k₁ * (‖μ / lam₁‖ ^ k₁) ^ m₀ ≤ (1 / 3) * 1 :=
        mul_le_mul hpow_k₁ (pow_le_one₀ (pow_nonneg (norm_nonneg _) k₁) hle_one)
          (pow_nonneg (pow_nonneg (norm_nonneg _) k₁) m₀) (by norm_num)
      _ = 1 / 3 := mul_one _

/-- End-to-end convergence when all dominant eigenvalue ratios are roots of unity: under
$\rho(M) < 1$, $|S| \ge 2$, pairwise finite-order ratios on $S$, and
`IsConjugateEigenPartner M Mtilde`, there exists $k > 0$ such that for every $\lambda_1 \in S$,
`M ^ k` is deltoid-applicable with scale $\lambda_1^k$ and both generalized Chebyshev schemes on
`M ^ k` converge to `stationarySol M g`. -/
theorem exists_pos_isDeltoidApplicable_and_tendsto_of_pairwise_rootOfUnity
    {M Mtilde : Matrix n n ℂ} (hρ : spectralRadius ℂ M < 1)
    (hcard : 2 ≤ (dominantEigenvalues M).ncard)
    (hroot : ∀ lam₁ ∈ dominantEigenvalues M, ∀ lam₂ ∈ dominantEigenvalues M,
      IsOfFinOrder (lam₁ / lam₂))
    (hpartner : IsConjugateEigenPartner M Mtilde) :
    ∃ k : ℕ, 0 < k ∧
      ∀ lam₁ ∈ dominantEigenvalues M,
        IsDeltoidApplicable (M ^ k) (lam₁ ^ k) ∧
          ∀ {g gtilde : n → ℂ},
            stationarySol M g = Mtilde *ᵥ stationarySol M g + gtilde →
            ∀ x₀ : n → ℂ,
              Tendsto (a2ChebyshevSimpleIter (M ^ k) (Mtilde ^ k) (powerIterRhs M g k)
                (powerIterRhs Mtilde gtilde k) (lam₁ ^ k) x₀) atTop (nhds (stationarySol M g)) ∧
              Tendsto (a2ChebyshevExactIter (M ^ k) (Mtilde ^ k) (powerIterRhs M g k)
                (powerIterRhs Mtilde gtilde k) (lam₁ ^ k) x₀) atTop (nhds (stationarySol M g)) := by
  obtain ⟨k, hk, hdel⟩ := exists_pos_isDeltoidApplicable_pow_of_pairwise_rootOfUnity hcard hroot
  refine ⟨k, hk, fun lam₁ hlam₁ ↦ ⟨hdel lam₁ hlam₁, fun {g gtilde} hxtilde x₀ ↦
    ⟨tendsto_a2ChebyshevSimpleIter_pow_of_isDeltoidApplicable hρ hk hpartner (hdel lam₁ hlam₁)
      hxtilde x₀,
    tendsto_a2ChebyshevExactIter_pow_of_isDeltoidApplicable hρ hk hpartner (hdel lam₁ hlam₁)
      hxtilde x₀⟩⟩⟩

/-- Obstruction to deltoid spectral applicability when a dominant eigenvalue ratio is not a root of
unity: if $|S| \ge 2$, $\lambda_1, \lambda_2 \in S$, and $\lambda_1 / \lambda_2$ is not a root of
unity, then for **every** $k > 0$:
1. $(\lambda_2 / \lambda_1)^k \notin \Delta$;
2. $\|f_m((\lambda_2 / \lambda_1)^k)\| \to \infty$ as $m \to \infty$; and
3. `¬ IsDeltoidApplicable (M ^ k) Λ₁` for **every** scale $\Lambda_1 \in \mathbb{C}$. -/
theorem not_isDeltoidApplicable_pow_of_not_rootOfUnity {M : Matrix n n ℂ}
    (hcard : 2 ≤ (dominantEigenvalues M).ncard) {lam₁ lam₂ : ℂ}
    (hlam₁ : lam₁ ∈ dominantEigenvalues M) (hlam₂ : lam₂ ∈ dominantEigenvalues M)
    (hnot : ¬ IsOfFinOrder (lam₁ / lam₂)) {k : ℕ} (hk : 0 < k) :
    (lam₂ / lam₁) ^ k ∉ Complex.steinerDeltoid ∧
      Tendsto (fun m : ℕ ↦ ‖Complex.chebyshevA2 m ((lam₂ / lam₁) ^ k)‖) atTop atTop ∧
      ∀ Λ₁ : ℂ, ¬ IsDeltoidApplicable (M ^ k) Λ₁ := by
  have : Nonempty n := nonempty_of_mem_spectrum (mem_dominantEigenvalues_iff.mp hlam₁).1
  obtain ⟨hlam₁_ne, _⟩ := ne_zero_of_mem_dominantEigenvalues_of_two_le_ncard hcard hlam₁
  obtain ⟨hlam₂_ne, _⟩ := ne_zero_of_mem_dominantEigenvalues_of_two_le_ncard hcard hlam₂
  have hnorm_eq : ‖lam₂‖ = ‖lam₁‖ :=
    le_antisymm
      ((mem_dominantEigenvalues_iff.mp hlam₁).2 lam₂ (mem_dominantEigenvalues_iff.mp hlam₂).1)
      ((mem_dominantEigenvalues_iff.mp hlam₂).2 lam₁ (mem_dominantEigenvalues_iff.mp hlam₁).1)
  have hnot_mem : (lam₂ / lam₁) ^ k ∉ Complex.steinerDeltoid := by
    intro hmem
    have hnorm1 : ‖(lam₂ / lam₁) ^ k‖ = 1 := by
      rw [norm_pow, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hlam₁_ne), one_pow]
    have hpow3 : ((lam₂ / lam₁) ^ k) ^ 3 = 1 :=
      Complex.mem_steinerDeltoid_and_norm_eq_one_iff.mp ⟨hmem, hnorm1⟩
    rw [← pow_mul] at hpow3
    have hinv : (lam₁ / lam₂) ^ (k * 3) = 1 := by
      have heq : lam₁ / lam₂ = (lam₂ / lam₁)⁻¹ := (inv_div lam₂ lam₁).symm
      rw [heq, inv_pow, hpow3, inv_one]
    exact hnot (isOfFinOrder_iff_pow_eq_one.mpr ⟨k * 3, Nat.mul_pos hk (by norm_num), hinv⟩)
  refine ⟨hnot_mem, Complex.tendsto_norm_chebyshevA2_atTop_of_notMem_steinerDeltoid hnot_mem,
    fun Λ₁ hdel ↦ ?_⟩
  obtain ⟨hΛ_dom, hΛ_ne, hall⟩ := isDeltoidApplicable_iff.mp hdel
  have hlam₁k_dom : lam₁ ^ k ∈ dominantEigenvalues (M ^ k) := by
    rw [dominantEigenvalues_pow M hk]; exact ⟨lam₁, hlam₁, rfl⟩
  have hlam₂k_dom : lam₂ ^ k ∈ dominantEigenvalues (M ^ k) := by
    rw [dominantEigenvalues_pow M hk]; exact ⟨lam₂, hlam₂, rfl⟩
  have hnorm_Λ1 : ‖lam₁ ^ k‖ = ‖Λ₁‖ :=
    le_antisymm
      ((mem_dominantEigenvalues_iff.mp hΛ_dom).2 (lam₁ ^ k)
        (mem_dominantEigenvalues_iff.mp hlam₁k_dom).1)
      ((mem_dominantEigenvalues_iff.mp hlam₁k_dom).2 Λ₁ (mem_dominantEigenvalues_iff.mp hΛ_dom).1)
  have hnorm_Λ2 : ‖lam₂ ^ k‖ = ‖Λ₁‖ :=
    le_antisymm
      ((mem_dominantEigenvalues_iff.mp hΛ_dom).2 (lam₂ ^ k)
        (mem_dominantEigenvalues_iff.mp hlam₂k_dom).1)
      ((mem_dominantEigenvalues_iff.mp hlam₂k_dom).2 Λ₁ (mem_dominantEigenvalues_iff.mp hΛ_dom).1)
  have hΛ_norm_ne : ‖Λ₁‖ ≠ 0 := norm_ne_zero_iff.mpr hΛ_ne
  have hcube1 : (lam₁ ^ k / Λ₁) ^ 3 = 1 := by
    refine Complex.mem_steinerDeltoid_and_norm_eq_one_iff.mp ⟨hall (lam₁ ^ k)
      (mem_dominantEigenvalues_iff.mp hlam₁k_dom).1, ?_⟩
    rw [norm_div, hnorm_Λ1, div_self hΛ_norm_ne]
  have hcube2 : (lam₂ ^ k / Λ₁) ^ 3 = 1 := by
    refine Complex.mem_steinerDeltoid_and_norm_eq_one_iff.mp ⟨hall (lam₂ ^ k)
      (mem_dominantEigenvalues_iff.mp hlam₂k_dom).1, ?_⟩
    rw [norm_div, hnorm_Λ2, div_self hΛ_norm_ne]
  have hratio : (lam₁ / lam₂) ^ (k * 3) = 1 := by
    have hlam₂k_ne : lam₂ ^ k ≠ 0 := pow_ne_zero k hlam₂_ne
    have hstep_div : (lam₁ / lam₂) ^ k = (lam₁ ^ k / Λ₁) / (lam₂ ^ k / Λ₁) := by
      rw [div_pow]
      field_simp [hlam₂k_ne, hΛ_ne]
    rw [pow_mul, hstep_div, div_pow, hcube1, hcube2, div_one]
  exact hnot (isOfFinOrder_iff_pow_eq_one.mpr ⟨k * 3, Nat.mul_pos hk (by norm_num), hratio⟩)

/-- Existential form of the non-root-of-unity obstruction: if $|S| \ge 2$ and some pair of dominant
eigenvalues has a non-root-of-unity ratio, then `IsDeltoidApplicable (M ^ k) Λ₁` fails for every
$k > 0$ and every $\Lambda_1 \in \mathbb{C}$. -/
theorem forall_not_isDeltoidApplicable_pow_of_exists_not_rootOfUnity {M : Matrix n n ℂ}
    (hcard : 2 ≤ (dominantEigenvalues M).ncard)
    (hex : ∃ lam₁ ∈ dominantEigenvalues M, ∃ lam₂ ∈ dominantEigenvalues M,
      ¬ IsOfFinOrder (lam₁ / lam₂)) :
    ∀ k : ℕ, 0 < k → ∀ Λ₁ : ℂ, ¬ IsDeltoidApplicable (M ^ k) Λ₁ := by
  obtain ⟨lam₁, hlam₁, lam₂, hlam₂, hnot⟩ := hex
  exact fun k hk Λ₁ ↦
    (not_isDeltoidApplicable_pow_of_not_rootOfUnity hcard hlam₁ hlam₂ hnot hk).2.2 Λ₁

end SeveralDominant

/-! ### Non-degenerate witness and concrete counterexamples -/

section Counterexamples

private lemma isStarNormal_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    IsStarNormal (diagonal d) := by
  refine ⟨?_⟩
  rw [commute_iff_eq, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _

/-- Non-degenerate $3 \times 3$ normal witness satisfying all joint hypotheses of Theorem 2(1)
(`exists_pos_isDeltoidApplicable_and_tendsto_of_pairwise_rootOfUnity`):
$M = \mathrm{diag}(1/2, -1/2, 1/4)$ has $0 < \rho(M) = 1/2 < 1$, dominant spectrum
$S = \{1/2, -1/2\}$ with $|S| = 2$ and pairwise finite-order ratios $\{\pm 1\}$, and a nonzero
subdominant eigenvalue $1/4 \in \sigma(M) \setminus S$. -/
theorem exists_several_dominant_pairwise_rootOfUnity_witness :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ,
      IsStarNormal M ∧ IsConjugateEigenPartner M Mᴴ ∧
        0 < spectralRadius ℂ M ∧ spectralRadius ℂ M < 1 ∧
        2 ≤ (dominantEigenvalues M).ncard ∧
        (∀ lam₁ ∈ dominantEigenvalues M, ∀ lam₂ ∈ dominantEigenvalues M,
          IsOfFinOrder (lam₁ / lam₂)) ∧
        ∃ μ ∈ spectrum ℂ M, μ ∉ dominantEigenvalues M ∧ μ ≠ 0 := by
  let d : Fin 3 → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ), (1 / 4 : ℂ)]
  let M : Matrix (Fin 3) (Fin 3) ℂ := diagonal d
  have hnorm : IsStarNormal M := isStarNormal_diagonal d
  have hspec : spectrum ℂ M = Set.range d := spectrum_diagonal d
  have hdom : dominantEigenvalues M = {(1 / 2 : ℂ), -(1 / 2 : ℂ)} := by
    ext μ
    rw [mem_dominantEigenvalues_iff, hspec, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, hmax⟩
      fin_cases i
      · left; rfl
      · right; rfl
      · exfalso
        have hle := hmax (d 0) ⟨0, rfl⟩
        norm_num [d] at hle
    · rintro (rfl | rfl)
      · refine ⟨⟨0, rfl⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> norm_num [d]
      · refine ⟨⟨1, rfl⟩, ?_⟩
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> norm_num [d]
  have hlam₀_dom : (1 / 2 : ℂ) ∈ dominantEigenvalues M := by
    rw [hdom]; exact Set.mem_insert _ _
  have hρ_eq := (mem_dominantEigenvalues_iff_spectralRadius.mp hlam₀_dom).2
  have hρ₀ : 0 < spectralRadius ℂ M := by
    rw [← hρ_eq]
    exact ENNReal.coe_pos.mpr (nnNorm_pos.mpr (by norm_num))
  have hρ₁ : spectralRadius ℂ M < 1 := by
    rw [← hρ_eq]
    have hnn : ‖(1 / 2 : ℂ)‖₊ < 1 := by norm_num
    exact_mod_cast hnn
  have hncard : 2 ≤ (dominantEigenvalues M).ncard := by
    rw [hdom, Set.ncard_pair (by norm_num)]
  have hroot : ∀ lam₁ ∈ dominantEigenvalues M, ∀ lam₂ ∈ dominantEigenvalues M,
      IsOfFinOrder (lam₁ / lam₂) := by
    intro lam₁ h1 lam₂ h2
    rw [hdom, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact ⟨1, Nat.one_pos, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, Nat.one_pos, by norm_num⟩
  refine ⟨M, hnorm, isConjugateEigenPartner_conjTranspose_of_isStarNormal M, hρ₀, hρ₁,
    hncard, hroot, (1 / 4 : ℂ), ?_, ?_, by norm_num⟩
  · rw [hspec]; exact ⟨2, rfl⟩
  · rw [hdom, Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num

private lemma norm_three_add_four_I_div_five :
    ‖((3 : ℂ) + 4 * Complex.I) / 5‖ = 1 := by
  have hsq : Complex.normSq (((3 : ℂ) + 4 * Complex.I) / 5) = 1 := by
    rw [Complex.normSq_apply]
    norm_num
  rw [Complex.norm_def, hsq, Real.sqrt_one]

private lemma diagonal_pair_dominant_props {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {ζ : ℂ} (hζ_norm : ‖ζ‖ = 1) (hζ_not_root : ¬ IsOfFinOrder ζ) :
    let d : Fin 2 → ℂ := ![(r : ℂ), (r : ℂ) * ζ]
    IsStarNormal (diagonal d) ∧
      0 < spectralRadius ℂ (diagonal d) ∧
      spectralRadius ℂ (diagonal d) < 1 ∧
      (r : ℂ) ∈ dominantEigenvalues (diagonal d) ∧
      (r : ℂ) * ζ ∈ dominantEigenvalues (diagonal d) ∧
      ¬ IsOfFinOrder ((r : ℂ) / ((r : ℂ) * ζ)) ∧
      2 ≤ (dominantEigenvalues (diagonal d)).ncard := by
  intro d
  have hζ_ne : ζ ≠ 1 := fun h ↦
    hζ_not_root (h ▸ isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩)
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀.le]
  have hd0_norm : ‖d 0‖ = r := hr_norm
  have hd1_norm : ‖d 1‖ = r := by
    change ‖(r : ℂ) * ζ‖ = r
    rw [norm_mul, hr_norm, hζ_norm, mul_one]
  have hspec : spectrum ℂ (diagonal d) = Set.range d := spectrum_diagonal d
  have hdom_eq : dominantEigenvalues (diagonal d) = {(r : ℂ), (r : ℂ) * ζ} := by
    ext μ
    rw [mem_dominantEigenvalues_iff, hspec]
    constructor
    · rintro ⟨⟨i, rfl⟩, _⟩
      fin_cases i <;> simp [d]
    · intro hmem
      have hμ_range_and_norm : (∃ i : Fin 2, d i = μ) ∧ ‖μ‖ = r := by
        rcases Set.mem_insert_iff.mp hmem with rfl | h2
        · exact ⟨⟨0, rfl⟩, hr_norm⟩
        · rw [Set.mem_singleton_iff.mp h2]
          exact ⟨⟨1, rfl⟩, hd1_norm⟩
      refine ⟨hμ_range_and_norm.1, ?_⟩
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact (hd0_norm.trans hμ_range_and_norm.2.symm).le
      · exact (hd1_norm.trans hμ_range_and_norm.2.symm).le
  have hd0_dom : (r : ℂ) ∈ dominantEigenvalues (diagonal d) := by
    rw [hdom_eq]; exact Set.mem_insert _ _
  have hd1_dom : (r : ℂ) * ζ ∈ dominantEigenvalues (diagonal d) := by
    rw [hdom_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hρ_eq := (mem_dominantEigenvalues_iff_spectralRadius.mp hd0_dom).2
  have hρ_pos : 0 < spectralRadius ℂ (diagonal d) := by
    rw [← hρ_eq]
    exact ENNReal.coe_pos.mpr (nnNorm_pos.mpr hrc_ne)
  have hρ_lt : spectralRadius ℂ (diagonal d) < 1 := by
    rw [← hρ_eq]
    have hlt : ‖(r : ℂ)‖ < 1 := hr_norm.trans_lt hr₁
    exact_mod_cast hlt
  have hnot_ratio : ¬ IsOfFinOrder ((r : ℂ) / ((r : ℂ) * ζ)) := by
    intro hroot
    have hdiv : (r : ℂ) / ((r : ℂ) * ζ) = ζ⁻¹ := by field_simp [hrc_ne]
    rw [hdiv] at hroot
    obtain ⟨d, hd, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hroot
    rw [inv_pow, inv_eq_one] at hp
    exact hζ_not_root (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, hp⟩)
  have hne_pair : (r : ℂ) ≠ (r : ℂ) * ζ := fun heq ↦
    hζ_ne (mul_left_cancel₀ hrc_ne (by simpa using heq.symm))
  have hncard : 2 ≤ (dominantEigenvalues (diagonal d)).ncard := by
    rw [hdom_eq, Set.ncard_pair hne_pair]
  exact ⟨isStarNormal_diagonal d, hρ_pos, hρ_lt, hd0_dom, hd1_dom, hnot_ratio, hncard⟩

/-- Concrete $2 \times 2$ normal matrix with $0 < \rho(M) < 1$ and a unique dominant eigenvalue
$\lambda_1 = 9 / 10$ refuting the unguarded literal inequality
$\forall \mu \in \sigma(M),\; \|\mu / \lambda_1\| \le 1 / 3^{1/k}$. -/
theorem exists_unique_dominant_not_forall_spectrum_le_inv_rpow_three :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (lam₁ : ℂ),
      IsStarNormal M ∧ 0 < spectralRadius ℂ M ∧ spectralRadius ℂ M < 1 ∧
        dominantEigenvalues M = {lam₁} ∧
        ¬ ∃ k : ℕ, 0 < k ∧
          ∀ μ ∈ spectrum ℂ M, ‖μ / lam₁‖ ≤ 1 / (3 : ℝ) ^ ((1 : ℝ) / k) := by
  let d : Fin 2 → ℂ := ![(9 / 10 : ℂ), 1 / 10]
  let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
  let lam₁ : ℂ := 9 / 10
  have hspec : spectrum ℂ M = Set.range d := spectrum_diagonal d
  have hdom : dominantEigenvalues M = {lam₁} := by
    ext μ
    rw [mem_dominantEigenvalues_iff, hspec, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, hmax⟩
      fin_cases i
      · rfl
      · exfalso
        have hle := hmax (d 0) ⟨0, rfl⟩
        norm_num [d] at hle
    · rintro rfl
      refine ⟨⟨0, rfl⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> norm_num [d]
  have hlam₁_dom : lam₁ ∈ dominantEigenvalues M := hdom ▸ Set.mem_singleton lam₁
  have hρ_eq := (mem_dominantEigenvalues_iff_spectralRadius.mp hlam₁_dom).2
  have hρ_pos : 0 < spectralRadius ℂ M := by
    rw [← hρ_eq]
    exact ENNReal.coe_pos.mpr (nnNorm_pos.mpr (by norm_num [lam₁]))
  have hρ_lt : spectralRadius ℂ M < 1 := by
    rw [← hρ_eq]
    have hnn : ‖lam₁‖₊ < 1 := by norm_num [lam₁]
    exact_mod_cast hnn
  exact ⟨M, lam₁, isStarNormal_diagonal d, hρ_pos, hρ_lt, hdom,
    not_exists_pos_forall_mem_spectrum_norm_div_le_rpow_three
      (mem_dominantEigenvalues_iff.mp hlam₁_dom).1 (by norm_num [lam₁])⟩

private lemma norm_seq_le_six_pow_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℕ → ℂ}
    (hq : ∀ m : ℕ, q (m + 3) = 3 * z * q (m + 2) - 3 * star z * q (m + 1) + q m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖q m‖ ≤ C * (6 : ℝ) ^ m := by
  let C : ℝ := ‖q 0‖ + ‖q 1‖ + ‖q 2‖
  refine ⟨C, by positivity, fun m ↦ ?_⟩
  refine nat_ind3_local (fun n ↦ ‖q n‖ ≤ C * (6 : ℝ) ^ n)
    (by dsimp [C]; linarith [norm_nonneg (q 1), norm_nonneg (q 2)])
    (by dsimp [C]; linarith [norm_nonneg (q 0), norm_nonneg (q 1), norm_nonneg (q 2)])
    (by dsimp [C]; linarith [norm_nonneg (q 0), norm_nonneg (q 1), norm_nonneg (q 2)])
    (fun k hk0 hk1 hk2 ↦ ?_) m
  rw [hq k]
  have htri : ‖3 * z * q (k + 2) - 3 * star z * q (k + 1) + q k‖ ≤
      3 * ‖z‖ * ‖q (k + 2)‖ + 3 * ‖z‖ * ‖q (k + 1)‖ + ‖q k‖ := by
    calc
      ‖3 * z * q (k + 2) - 3 * star z * q (k + 1) + q k‖
        ≤ ‖3 * z * q (k + 2) - 3 * star z * q (k + 1)‖ + ‖q k‖ := norm_add_le _ _
      _ ≤ ‖3 * z * q (k + 2)‖ + ‖3 * star z * q (k + 1)‖ + ‖q k‖ := by
        gcongr; exact norm_sub_le _ _
      _ = 3 * ‖z‖ * ‖q (k + 2)‖ + 3 * ‖z‖ * ‖q (k + 1)‖ + ‖q k‖ := by simp
  have h1 : 3 * ‖z‖ * ‖q (k + 2)‖ ≤ 3 * 1 * (C * (6 : ℝ) ^ (k + 2)) := by gcongr
  have h2 : 3 * ‖z‖ * ‖q (k + 1)‖ ≤ 3 * 1 * (C * (6 : ℝ) ^ (k + 1)) := by gcongr
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have h6k : 0 ≤ C * (6 : ℝ) ^ k := by positivity
  have hsum : 3 * 1 * (C * (6 : ℝ) ^ (k + 2)) + 3 * 1 * (C * (6 : ℝ) ^ (k + 1)) +
      C * (6 : ℝ) ^ k = 127 * (C * (6 : ℝ) ^ k) := by ring
  have hrhs : C * (6 : ℝ) ^ (k + 3) = 216 * (C * (6 : ℝ) ^ k) := by ring
  linarith

/-- Convergence counterexample when a dominant eigenvalue ratio is not a root of unity: for
$M = \mathrm{diag}(3/10, (9 + 12i)/50)$, $M$ is normal with $0 < \rho(M) = 3 / 10 < 1$,
$|S| = 2$, and non-root-of-unity dominant ratio $(3 + 4i) / 5$ (so `IsDeltoidApplicable (M ^ k) Λ₁`
never holds for any $k > 0$), yet for **every** $\lambda_1 \in S$, **every** $k > 0$, **every** $g$,
and **every** initial vector $x_0$, both `a2ChebyshevSimpleIter` and `a2ChebyshevExactIter` applied
to $M^k$ with scale $\lambda_1^k$ converge to `stationarySol M g`. -/
theorem exists_several_dominant_not_rootOfUnity_yet_a2Chebyshev_converges :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      IsStarNormal M ∧ 0 < spectralRadius ℂ M ∧ spectralRadius ℂ M < 1 ∧
        2 ≤ (dominantEigenvalues M).ncard ∧
        (∃ lam₁ ∈ dominantEigenvalues M, ∃ lam₂ ∈ dominantEigenvalues M,
          ¬ IsOfFinOrder (lam₁ / lam₂)) ∧
        ∀ lam₁ ∈ dominantEigenvalues M, ∀ ⦃k : ℕ⦄, 0 < k → ∀ (g x₀ : Fin 2 → ℂ),
          Tendsto (a2ChebyshevSimpleIter (M ^ k) ((Mᴴ) ^ k) (powerIterRhs M g k)
            (powerIterRhs Mᴴ ((1 - Mᴴ) *ᵥ stationarySol M g) k) (lam₁ ^ k) x₀)
            atTop (nhds (stationarySol M g)) ∧
          Tendsto (a2ChebyshevExactIter (M ^ k) ((Mᴴ) ^ k) (powerIterRhs M g k)
            (powerIterRhs Mᴴ ((1 - Mᴴ) *ᵥ stationarySol M g) k) (lam₁ ^ k) x₀)
            atTop (nhds (stationarySol M g)) := by
  let ζ : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5
  obtain ⟨hnorm, hρ₀, hρ₁, hlam₀_mem, hlam₂_mem, hnot_root, hncard⟩ :=
    diagonal_pair_dominant_props (by norm_num : (0 : ℝ) < 3 / 10)
      (by norm_num : (3 : ℝ) / 10 < 1) norm_three_add_four_I_div_five
      not_isOfFinOrder_three_add_four_I_div_five
  let d : Fin 2 → ℂ := ![((3 / 10 : ℝ) : ℂ), ((3 / 10 : ℝ) : ℂ) * ζ]
  let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
  let lam₀ : ℂ := ((3 / 10 : ℝ) : ℂ)
  refine ⟨M, hnorm, hρ₀, hρ₁, hncard, ⟨lam₀, hlam₀_mem, lam₀ * ζ, hlam₂_mem, hnot_root⟩,
    fun lam₁ hlam₁_dom {k} hk g x₀ ↦ ?_⟩
  have hlam₁_norm : ‖lam₁‖ = 3 / 10 := by
    have heq : ‖lam₁‖ = ‖lam₀‖ := le_antisymm
      ((mem_dominantEigenvalues_iff.mp hlam₀_mem).2 lam₁
        (mem_dominantEigenvalues_iff.mp hlam₁_dom).1)
      ((mem_dominantEigenvalues_iff.mp hlam₁_dom).2 lam₀
        (mem_dominantEigenvalues_iff.mp hlam₀_mem).1)
    rw [heq]
    dsimp [lam₀]
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  let x : Fin 2 → ℂ := stationarySol M g
  let gtilde : Fin 2 → ℂ := (1 - Mᴴ) *ᵥ x
  let h : Fin 2 → ℂ := powerIterRhs M g k
  let htilde : Fin 2 → ℂ := powerIterRhs Mᴴ gtilde k
  let Λ₁ : ℂ := lam₁ ^ k
  have hΛ_norm : ‖Λ₁‖ = (3 / 10 : ℝ) ^ k := by rw [norm_pow, hlam₁_norm]
  have hΛ₀ : 0 < ‖Λ₁‖ := by rw [hΛ_norm]; positivity
  have hΛ₁ : ‖Λ₁‖ < 1 := by
    rw [hΛ_norm]
    exact pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
  have hx_M : x = (M ^ k) *ᵥ x + h :=
    mulVec_pow_add_powerIterRhs_of_fixed (stationarySol_eq_mulVec_add hρ₁ g) k
  have hxtilde_base : x = Mᴴ *ᵥ x + gtilde := by
    dsimp [gtilde]; rw [sub_mulVec, one_mulVec, add_sub_cancel]
  have hx_Mt : x = ((Mᴴ) ^ k) *ᵥ x + htilde :=
    mulVec_pow_add_powerIterRhs_of_fixed hxtilde_base k
  have hw_ge3 : 3 ≤ ‖(1 : ℂ) / Λ₁‖ := by
    rw [norm_div, norm_one, hΛ_norm]
    have hdiv : (1 : ℝ) / ((3 / 10 : ℝ) ^ k) = (10 / 3 : ℝ) ^ k := by
      rw [one_div, ← inv_pow]
      norm_num
    rw [hdiv]
    calc
      (3 : ℝ) ≤ (10 / 3 : ℝ) ^ 1 := by norm_num
      _ ≤ (10 / 3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hiter : ∀ y₀ y₁ y₂ : Fin 2 → ℂ,
      Tendsto (a2ChebyshevIter (M ^ k) ((Mᴴ) ^ k) h htilde Λ₁ y₀ y₁ y₂) atTop (nhds x) := by
    intro y₀ y₁ y₂
    set y := a2ChebyshevIter (M ^ k) ((Mᴴ) ^ k) h htilde Λ₁ y₀ y₁ y₂
    let η : ℕ → Fin 2 → ℂ := fun m ↦ x - y m
    let w : ℕ → ℂ := fun m ↦ Complex.chebyshevA2 m (1 / Λ₁)
    have hMk : M ^ k = diagonal (d ^ k) := diagonal_pow d k
    have hMtk : (Mᴴ) ^ k = diagonal (star d ^ k) := by
      rw [show Mᴴ = diagonal (star d) from diagonal_conjTranspose d, diagonal_pow]
    have hη_lim : Tendsto η atTop (nhds 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      let z : ℂ := d i ^ k / Λ₁
      have hz_norm : ‖z‖ ≤ 1 := by
        have hdi_norm : ‖d i‖ = 3 / 10 := by
          fin_cases i
          · simp [d]
          · change ‖((3 / 10 : ℝ) : ℂ) * ζ‖ = 3 / 10
            rw [norm_mul, norm_three_add_four_I_div_five, mul_one]
            simp
        dsimp [z]
        rw [norm_div, norm_pow, hdi_norm, hΛ_norm, div_self (pow_ne_zero k (by norm_num))]
      let q : ℕ → ℂ := fun m ↦ w m * η m i
      have hq_rec : ∀ m : ℕ, q (m + 3) = 3 * z * q (m + 2) - 3 * star z * q (m + 1) + q m := by
        intro m
        have hstep : w (m + 3) • η (m + 3) =
            (3 / Λ₁) • ((M ^ k) *ᵥ (w (m + 2) • η (m + 2))) -
              (3 / star Λ₁) • (((Mᴴ) ^ k) *ᵥ (w (m + 1) • η (m + 1))) + w m • η m :=
          chebyshevA2_smul_sub_a2ChebyshevIter_add_three hΛ₀ hΛ₁ hx_M hx_Mt y₀ y₁ y₂ m
        rw [hMk, hMtk] at hstep
        have hev := congr_fun hstep i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
          Pi.pow_apply, Pi.star_apply] at hev
        have hst : star z = star (d i) ^ k / star Λ₁ := by
          change star (d i ^ k / Λ₁) = _
          rw [star_div₀, star_pow]
        rw [hst]
        change w (m + 3) * η (m + 3) i =
          3 * (d i ^ k / Λ₁) * (w (m + 2) * η (m + 2) i) -
            3 * (star (d i) ^ k / star Λ₁) * (w (m + 1) * η (m + 1) i) + w m * η m i
        linear_combination hev
      obtain ⟨C, hC_nn, hC_bound⟩ := norm_seq_le_six_pow_of_norm_le_one hz_norm hq_rec
      have hw_lb : ∀ m : ℕ, ((7 : ℝ) ^ m - 2) / 3 ≤ ‖w m‖ :=
        Complex.seven_pow_sub_two_div_three_le_norm_chebyshevA2 hw_ge3
      have hupper : ∀ᶠ m : ℕ in atTop, ‖η m i‖ ≤ 6 * C * ((6 / 7 : ℝ) ^ m) := by
        refine (eventually_ge_atTop 1).mono fun m hm ↦ ?_
        have h7m : (7 : ℝ) ≤ (7 : ℝ) ^ m := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7) hm
        have hw_ge : (7 : ℝ) ^ m / 6 ≤ ‖w m‖ := by linarith [hw_lb m]
        have hw_pos : 0 < ‖w m‖ := lt_of_lt_of_le (by positivity) hw_ge
        have hq_le := hC_bound m
        rw [show ‖q m‖ = ‖w m‖ * ‖η m i‖ from norm_mul _ _] at hq_le
        have hdiv1 : ‖η m i‖ ≤ C * (6 : ℝ) ^ m / ‖w m‖ := (le_div_iff₀' hw_pos).mpr hq_le
        have hdiv2 : C * (6 : ℝ) ^ m / ‖w m‖ ≤ C * (6 : ℝ) ^ m / ((7 : ℝ) ^ m / 6) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hw_ge
        refine hdiv1.trans (hdiv2.trans_eq ?_)
        rw [div_pow]
        field_simp
      have hlim_rhs : Tendsto (fun m : ℕ ↦ 6 * C * ((6 / 7 : ℝ) ^ m)) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
          (6 * C)
      rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hupper
    have hy_lim : Tendsto (fun m ↦ x - η m) atTop (nhds x) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub hη_lim
    simpa [η, sub_sub_cancel] using hy_lim
  exact ⟨by rw [a2ChebyshevSimpleIter_def]; exact hiter _ _ _,
    by rw [a2ChebyshevExactIter_def]; exact hiter _ _ _⟩

private noncomputable def chebyshevTenDivNineSeq : ℕ → ℝ
  | 0 => 1
  | 1 => 10 / 9
  | 2 => 40 / 27
  | k + 3 =>
      (10 / 3) * chebyshevTenDivNineSeq (k + 2) -
        (10 / 3) * chebyshevTenDivNineSeq (k + 1) + chebyshevTenDivNineSeq k

private lemma norm_chebyshevA2_ten_div_nine_le_two_pow (m : ℕ) :
    ‖Complex.chebyshevA2 m (10 / 9 : ℂ)‖ ≤ (2 : ℝ) ^ m := by
  have ha_eq : ∀ n : ℕ, Complex.chebyshevA2 n (10 / 9 : ℂ) = (chebyshevTenDivNineSeq n : ℂ) := by
    intro n
    refine nat_ind3_local
      (fun l ↦ Complex.chebyshevA2 l (10 / 9 : ℂ) = (chebyshevTenDivNineSeq l : ℂ))
      (by simp [chebyshevTenDivNineSeq]) (by norm_num [chebyshevTenDivNineSeq])
      (by rw [Complex.chebyshevA2_two]; norm_num [chebyshevTenDivNineSeq])
      (fun k hk0 hk1 hk2 ↦ ?_) n
    rw [Complex.chebyshevA2_add_three, hk2, hk1, hk0]
    change 3 * (10 / 9 : ℂ) * (chebyshevTenDivNineSeq (k + 2) : ℂ) -
        3 * star (10 / 9 : ℂ) * (chebyshevTenDivNineSeq (k + 1) : ℂ) +
        (chebyshevTenDivNineSeq k : ℂ) =
      (((10 / 3) * chebyshevTenDivNineSeq (k + 2) -
        (10 / 3) * chebyshevTenDivNineSeq (k + 1) + chebyshevTenDivNineSeq k : ℝ) : ℂ)
    have hst : star (10 / 9 : ℂ) = (10 / 9 : ℂ) := by simp
    rw [hst]
    push_cast
    ring
  have ha_rec2 : ∀ k : ℕ,
      chebyshevTenDivNineSeq (k + 2) - (7 / 3) * chebyshevTenDivNineSeq (k + 1) +
        chebyshevTenDivNineSeq k = -1 / 9 := by
    intro k
    induction k with
    | zero => norm_num [chebyshevTenDivNineSeq]
    | succ k ih =>
      have hstep : chebyshevTenDivNineSeq (k + 3) =
          (10 / 3) * chebyshevTenDivNineSeq (k + 2) -
            (10 / 3) * chebyshevTenDivNineSeq (k + 1) + chebyshevTenDivNineSeq k := rfl
      linarith
  have ha_bounds : ∀ k : ℕ,
      1 ≤ chebyshevTenDivNineSeq k ∧
        chebyshevTenDivNineSeq k ≤ chebyshevTenDivNineSeq (k + 1) ∧
        chebyshevTenDivNineSeq (k + 1) ≤ 2 * chebyshevTenDivNineSeq k ∧
        chebyshevTenDivNineSeq k ≤ (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num [chebyshevTenDivNineSeq]
    | succ k ih =>
      obtain ⟨h1, hmono, h2x, hpow⟩ := ih
      have hrec := ha_rec2 k
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      calc
        chebyshevTenDivNineSeq (k + 1) ≤ 2 * chebyshevTenDivNineSeq k := h2x
        _ ≤ 2 * (2 : ℝ) ^ k := by linarith
        _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
  rw [ha_eq m, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (ha_bounds m).1)]
  exact (ha_bounds m).2.2.2

private lemma three_pow_sub_two_div_three_le_norm_chebyshevA2_three_four_five (m : ℕ) :
    ((3 : ℝ) ^ m - 2) / 3 ≤ ‖Complex.chebyshevA2 m (((3 : ℂ) + 4 * Complex.I) / 5)‖ := by
  let z : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5
  have hz_not : z ∉ Complex.steinerDeltoid := by
    intro hmem
    have hpow3 : z ^ 3 = 1 :=
      Complex.mem_steinerDeltoid_and_norm_eq_one_iff.mp ⟨hmem, norm_three_add_four_I_div_five⟩
    exact not_isOfFinOrder_three_add_four_I_div_five
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, hpow3⟩)
  obtain ⟨u₁, u₃, hu₁_gt, hu₃_eq, hfac⟩ :=
    Complex.exists_roots_steinerCubic_of_notMem_steinerDeltoid hz_not
  let u₂ : ℂ := (star u₁)⁻¹
  have hexpand :
      (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) =
        Polynomial.X ^ 3 - Polynomial.C (u₁ + u₂ + u₃) * Polynomial.X ^ 2 +
          Polynomial.C (u₁ * u₂ + u₂ * u₃ + u₃ * u₁) * Polynomial.X -
          Polynomial.C (u₁ * u₂ * u₃) := by
    simp only [map_add, map_mul]; ring
  have hpoly : Complex.steinerCubic z =
      Polynomial.X ^ 3 - Polynomial.C (u₁ + u₂ + u₃) * Polynomial.X ^ 2 +
        Polynomial.C (u₁ * u₂ + u₂ * u₃ + u₃ * u₁) * Polynomial.X -
        Polynomial.C (u₁ * u₂ * u₃) := by
    dsimp [u₂]; exact hfac.trans hexpand
  rw [Complex.steinerCubic_def] at hpoly
  have hc2 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 2) hpoly
  have hc1 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 1) hpoly
  have hc0 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 0) hpoly
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one,
    Polynomial.coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  have h₁ : u₁ + u₂ + u₃ = 3 * z := by linear_combination hc2
  have h₂ : u₁ * u₂ + u₂ * u₃ + u₃ * u₁ = 3 * star z := hc1.symm
  have h₃ : u₁ * u₂ * u₃ = 1 := hc0.symm
  have hfm : ∀ n : ℕ, Complex.chebyshevA2 n z = (u₁ ^ n + u₂ ^ n + u₃ ^ n) / 3 := fun n ↦ by
    rw [Complex.chebyshevA2_def]
    exact Complex.chebyshevA2Bivar_eq_power_sum n h₁ h₂ h₃
  have hu₂_norm : ∀ n : ℕ, ‖u₂ ^ n‖ ≤ 1 := fun n ↦ by
    change ‖(star u₁)⁻¹ ^ n‖ ≤ 1
    rw [norm_pow, norm_inv, norm_star]
    exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg u₁)) (inv_le_one_of_one_le₀ hu₁_gt.le)
  have hf2_val : Complex.chebyshevA2 2 z = ((-51 : ℂ) + 112 * Complex.I) / 25 := by
    rw [Complex.chebyshevA2_two]
    dsimp [z]
    simp only [map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
    linear_combination ((48 : ℂ) / 25) * Complex.I_sq
  have hf2_lb : (24 : ℝ) / 5 ≤ ‖Complex.chebyshevA2 2 z‖ := by
    rw [hf2_val, Complex.norm_def]
    refine (Real.le_sqrt (by norm_num) (Complex.normSq_nonneg _)).mpr ?_
    rw [Complex.normSq_apply]
    norm_num
  have hu₁_sq : 9 ≤ ‖u₁‖ ^ 2 := by
    have h2 := hfm 2
    have htri := norm_add₃_le (a := u₁ ^ 2) (b := u₂ ^ 2) (c := u₃ ^ 2)
    rw [norm_pow u₁ 2] at htri
    have hn3 : ‖u₃ ^ 2‖ = 1 := by rw [norm_pow, hu₃_eq, one_pow]
    have hn2 := hu₂_norm 2
    have h3f2 : 3 * ‖Complex.chebyshevA2 2 z‖ = ‖u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2‖ := by
      rw [h2, norm_div, Complex.norm_ofNat]
      ring
    linarith
  have hu₁_ge3 : 3 ≤ ‖u₁‖ := by nlinarith [norm_nonneg u₁]
  have hpow3 : (3 : ℝ) ^ m ≤ ‖u₁‖ ^ m := pow_le_pow_left₀ (by norm_num) hu₁_ge3 m
  rw [hfm m, norm_div, Complex.norm_ofNat]
  have hn3m : ‖u₃ ^ m‖ = 1 := by rw [norm_pow, hu₃_eq, one_pow]
  have hsum23 : ‖u₂ ^ m + u₃ ^ m‖ ≤ 2 := by
    linarith [norm_add_le (u₂ ^ m) (u₃ ^ m), hu₂_norm m]
  have hrev : ‖u₁‖ ^ m - ‖u₂ ^ m + u₃ ^ m‖ ≤ ‖u₁ ^ m + u₂ ^ m + u₃ ^ m‖ := by
    rw [add_assoc, ← norm_pow u₁ m]
    simpa only [norm_neg, sub_neg_eq_add] using norm_sub_norm_le (u₁ ^ m) (-(u₂ ^ m + u₃ ^ m))
  linarith

/-- Genuine divergence witness when a dominant eigenvalue ratio is not a root of unity and
$\rho(M)$ is close to $1$: for $M = \mathrm{diag}(9/10, (27 + 36i)/50)$ at $\lambda_1 = 9 / 10$,
$g = 0$, and $x_0 = (0, 1)$, the generalized Chebyshev iterates diverge in norm to $+\infty$. -/
theorem exists_several_dominant_not_rootOfUnity_a2Chebyshev_diverges :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (lam₁ : ℂ) (x₀ : Fin 2 → ℂ),
      IsStarNormal M ∧ 0 < spectralRadius ℂ M ∧ spectralRadius ℂ M < 1 ∧
        2 ≤ (dominantEigenvalues M).ncard ∧ lam₁ ∈ dominantEigenvalues M ∧
        (∃ lam₂ ∈ dominantEigenvalues M, ¬ IsOfFinOrder (lam₁ / lam₂)) ∧
        Tendsto (fun m : ℕ ↦ ‖a2ChebyshevExactIter M Mᴴ 0 0 lam₁ x₀ m‖) atTop atTop := by
  let ζ : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5
  obtain ⟨hnorm, hρ₀, hρ₁, hlam₁_mem, hlam₂_mem, hnot_root, hncard⟩ :=
    diagonal_pair_dominant_props (by norm_num : (0 : ℝ) < 9 / 10)
      (by norm_num : (9 : ℝ) / 10 < 1) norm_three_add_four_I_div_five
      not_isOfFinOrder_three_add_four_I_div_five
  let d : Fin 2 → ℂ := ![((9 / 10 : ℝ) : ℂ), ((9 / 10 : ℝ) : ℂ) * ζ]
  let M : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
  let lam₁ : ℂ := ((9 / 10 : ℝ) : ℂ)
  let x₀ : Fin 2 → ℂ := ![0, 1]
  refine ⟨M, lam₁, x₀, hnorm, hρ₀, hρ₁, hncard, hlam₁_mem, ⟨lam₁ * ζ, hlam₂_mem, hnot_root⟩, ?_⟩
  have h0 : 0 < ‖lam₁‖ := by norm_num [lam₁]
  have h1 : ‖lam₁‖ < 1 := by norm_num [lam₁]
  have herr : ∀ m : ℕ,
      a2ChebyshevExactIter M Mᴴ 0 0 lam₁ x₀ m = a2SemiMatrixPoly M Mᴴ lam₁ m *ᵥ x₀ := fun m ↦ by
    have hsub := sub_a2ChebyshevExactIter_eq_a2SemiMatrixPoly_mulVec h0 h1
      (by simp : (0 : Fin 2 → ℂ) = M *ᵥ 0 + 0) (by simp : (0 : Fin 2 → ℂ) = Mᴴ *ᵥ 0 + 0) x₀ m
    rw [zero_sub, zero_sub, mulVec_neg] at hsub
    exact neg_inj.mp hsub
  have hdiag_poly : ∀ m : ℕ,
      a2SemiMatrixPoly M Mᴴ lam₁ m = diagonal (fun i ↦ a2SemiScalar lam₁ m (d i)) :=
    fun m ↦ by
      have h := a2SemiMatrixPoly_eq_conj_diagonal (M := M) (Mtilde := Mᴴ)
        (P := (1 : Matrix (Fin 2) (Fin 2) ℂ)) isUnit_one (d := d) (by simp [M])
        (by simp [M, diagonal_conjTranspose]) lam₁ m
      simpa using h
  have hlower : ∀ᶠ m : ℕ in atTop,
      (1 / 6 : ℝ) * ((3 / 2 : ℝ) ^ m) ≤ ‖a2ChebyshevExactIter M Mᴴ 0 0 lam₁ x₀ m‖ := by
    refine (eventually_ge_atTop 2).mono fun m hm ↦ ?_
    have hcoord : (a2ChebyshevExactIter M Mᴴ 0 0 lam₁ x₀ m) 1 =
        Complex.chebyshevA2 m ζ / Complex.chebyshevA2 m (10 / 9 : ℂ) := by
      rw [herr m, hdiag_poly m, mulVec_diagonal]
      have hd1 : d 1 / lam₁ = ζ := by
        change (lam₁ * ζ) / lam₁ = ζ
        have hne : lam₁ ≠ 0 := by norm_num [lam₁]
        exact mul_div_cancel_left₀ ζ hne
      have hinv : (1 : ℂ) / lam₁ = (10 / 9 : ℂ) := by norm_num [lam₁]
      simp only [x₀, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, a2SemiScalar_def,
        hd1, hinv]
    have hpi : ‖(a2ChebyshevExactIter M Mᴴ 0 0 lam₁ x₀ m) 1‖ ≤
        ‖a2ChebyshevExactIter M Mᴴ 0 0 lam₁ x₀ m‖ :=
      norm_le_pi_norm (a2ChebyshevExactIter M Mᴴ 0 0 lam₁ x₀ m) 1
    rw [hcoord, norm_div] at hpi
    have hden_pos : 0 < ‖Complex.chebyshevA2 m (10 / 9 : ℂ)‖ := by
      have hinv : (10 / 9 : ℂ) = 1 / lam₁ := by norm_num [lam₁]
      rw [hinv]
      exact norm_pos_iff.mpr (chebyshevA2_one_div_ne_zero h0 h1 m)
    have hden_le : ‖Complex.chebyshevA2 m (10 / 9 : ℂ)‖ ≤ (2 : ℝ) ^ m :=
      norm_chebyshevA2_ten_div_nine_le_two_pow m
    have h3m_ge9 : (9 : ℝ) ≤ (3 : ℝ) ^ m := by
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm]
    have hnum_ge : (3 : ℝ) ^ m / 6 ≤ ‖Complex.chebyshevA2 m ζ‖ := by
      linarith [three_pow_sub_two_div_three_le_norm_chebyshevA2_three_four_five m]
    have hquo : (1 / 6 : ℝ) * ((3 / 2 : ℝ) ^ m) ≤
        ‖Complex.chebyshevA2 m ζ‖ / ‖Complex.chebyshevA2 m (10 / 9 : ℂ)‖ := by
      calc
        (1 / 6 : ℝ) * ((3 / 2 : ℝ) ^ m) = ((3 : ℝ) ^ m / 6) / (2 : ℝ) ^ m := by
          rw [div_pow]; ring
        _ ≤ ‖Complex.chebyshevA2 m ζ‖ / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ ≤ ‖Complex.chebyshevA2 m ζ‖ / ‖Complex.chebyshevA2 m (10 / 9 : ℂ)‖ :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    exact hquo.trans hpi
  have hdiv : Tendsto (fun m : ℕ ↦ (1 / 6 : ℝ) * ((3 / 2 : ℝ) ^ m)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).const_mul_atTop
      (by norm_num)
  exact tendsto_atTop_mono' atTop hlower hdiv

end Counterexamples

end Papers.arxiv_2512_18848
