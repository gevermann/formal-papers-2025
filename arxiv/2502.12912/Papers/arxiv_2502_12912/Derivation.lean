module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Zammit, Christopher Zerafa, "A
   Simplified and Numerically Stable Approach to the BG/NBD Churn Prediction model",
   arXiv:2502.12912 (v1), https://arxiv.org/abs/2502.12912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12912.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Algebraic Derivation and Asymptotic Properties of the BG/NBD Churn Probability

This module formalizes Section 2 of Zammit and Zerafa (`arXiv:2502.12912v1`), deriving the
simplified negative-exponent BG/NBD zero-purchase probability from the ratio of marginal integrals,
establishing probability bounds, monotonicity, and the permanent-dropout limit as $t \to \infty$,
and analyzing the inactivity window formula.

## Main declarations

- `Papers.arxiv_2502_12912.dropoutNumeratorTerm_add_aliveNoPurchaseNumeratorTerm`: factors the
  common normalizing prefactor out of $A + B$.
- `Papers.arxiv_2502_12912.churnProbOrig_eq_churnProbSimplified`: cancels common prefactors in
  $(A + B) / L$ to derive the negative-exponent form.
- `Papers.arxiv_2502_12912.churnProbOrig_eq_churnProbSimple`: rewrites the simplified ratio in
  shorthand notation.
- `Papers.arxiv_2502_12912.churnProbSimplified_zero`,
  `Papers.arxiv_2502_12912.churnProbSimplified_pos`,
  `Papers.arxiv_2502_12912.churnProbSimplified_le_one`,
  `Papers.arxiv_2502_12912.churnProbSimplified_eq_one_iff`,
  `Papers.arxiv_2502_12912.churnProbSimplified_anti`: unit boundary value, strict positivity,
  upper bound $1$, and monotonicity in the forecast horizon $t \ge 0$.
- `Papers.arxiv_2502_12912.tendsto_churnProbSimplified_atTop`: convergence of $P_t$ as
  $t \to \infty$ to the BG/NBD posterior probability of having dropped out by time $T$.
- `Papers.arxiv_2502_12912.churnProbOrig_inactivityWindow_eq_one`,
  `Papers.arxiv_2502_12912.churnProbOrig_inactivityWindowRaw_lt_one`: proof of the $M$-day
  inactivity guarantee for the sign-corrected window $\tilde{t} = \max(0, M - (T - t_x))$ and
  disproof for the literal sign-flipped Equation (1).

## Source correspondence

- `gig_churn_prediction_numerical_stability.tex`:
  - Section 2, Equation (1) and prose claim (lines 69–73): `inactivityWindow_eq_zero_of_le`,
    `inactivityWindow_example`, `churnProbOrig_inactivityWindow_eq_one`, and
    `churnProbOrig_inactivityWindowRaw_lt_one` (see `README.md#formalization-notes`).
  - Section 2, Equation (6) (line 91):
    `dropoutNumeratorTerm_add_aliveNoPurchaseNumeratorTerm`.
  - Section 2, Equation (7) (line 95):
    `churnProbOrig_eq_churnProbSimplified`.
  - Section 3, Equation (8) (line 100):
    `churnProbSimplified_eq_churnProbSimple` and `churnProbOrig_eq_churnProbSimple`.
-/

public section

namespace Papers.arxiv_2502_12912

open Filter ProbabilityTheory Real Topology

/-! ### Algebraic simplification of $(A + B) / L$ -/

/-- Factoring out the common prefactor $\frac{\Gamma(r+x)\alpha^r}{B(a,b)\Gamma(r)}$ from
$A + B$. -/
theorem dropoutNumeratorTerm_add_aliveNoPurchaseNumeratorTerm (r a b α x tx T t : ℝ) :
    dropoutNumeratorTerm r a b α x tx + aliveNoPurchaseNumeratorTerm r a b α x T t =
      commonPrefactor r a b α x *
        (ProbabilityTheory.beta (a + 1) (b + x - 1) / (α + tx) ^ (r + x) +
          ProbabilityTheory.beta a (b + x) / (α + T + t) ^ (r + x)) := by
  rw [dropoutNumeratorTerm_def, aliveNoPurchaseNumeratorTerm_def, commonPrefactor_def]
  ring

/-- Cancelling common factors in $(A + B) / L$ and converting reciprocal powers to negative
exponents equates `churnProbOrig` with `churnProbSimplified`. -/
theorem churnProbOrig_eq_churnProbSimplified {r a b α x tx T t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hα : 0 < α) (hrx : 0 < r + x) (hE : 0 < α + tx) (hG : 0 < α + T)
    (hFt : 0 < α + T + t) :
    churnProbOrig r a b α x tx T t = churnProbSimplified r a b α x tx T t := by
  rw [churnProbOrig_def, dropoutNumeratorTerm_add_aliveNoPurchaseNumeratorTerm,
    bgnbdLikelihood_def, churnProbSimplified_def, commonPrefactor_def]
  have hpre_pos : 0 < commonPrefactor r a b α x := commonPrefactor_pos ha hb hr hα hrx
  have hpre_ne : commonPrefactor r a b α x ≠ 0 := hpre_pos.ne'
  rw [commonPrefactor_def] at hpre_ne
  rw [mul_div_mul_left _ _ hpre_ne]
  simp only [div_eq_mul_inv, ← Real.rpow_neg hE.le, ← Real.rpow_neg hG.le,
    ← Real.rpow_neg hFt.le]
  simp only [add_comm]

/-- Rewriting `churnProbSimplified` in the shorthand notation $B_1, B_2, E, F_t, G, \phi$ yields
`churnProbSimple`. -/
theorem churnProbSimplified_eq_churnProbSimple (r a b α x tx T t : ℝ) :
    churnProbSimplified r a b α x tx T t = churnProbSimple r a b α x tx T t := by
  rw [churnProbSimplified_def, churnProbSimple_def, betaAliveDropoutCoeff_def,
    betaAliveCoeff_def]
  simp only [recencyOffset_apply, horizonOffset_apply, observationOffset_apply,
    negShapePlusCount_apply]

/-- End-to-end equivalence between the unsimplified ratio `churnProbOrig` and the shorthand
expression `churnProbSimple`. -/
theorem churnProbOrig_eq_churnProbSimple {r a b α x tx T t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hα : 0 < α) (hrx : 0 < r + x) (hE : 0 < α + tx) (hG : 0 < α + T)
    (hFt : 0 < α + T + t) :
    churnProbOrig r a b α x tx T t = churnProbSimple r a b α x tx T t :=
  (churnProbOrig_eq_churnProbSimplified ha hb hr hα hrx hE hG hFt).trans
    (churnProbSimplified_eq_churnProbSimple r a b α x tx T t)

/-! ### Probabilistic properties and permanent-dropout asymptotics of $P_t$ -/

private lemma simplified_den_pos {r a b α x tx T : ℝ} (ha : 0 < a) (hbx1 : 0 < b + x - 1)
    (hbx : 0 < b + x) (hE : 0 < α + tx) (hG : 0 < α + T) :
    0 < ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)) +
      ProbabilityTheory.beta a (b + x) * (α + T) ^ (-(r + x)) :=
  add_pos
    (mul_pos (ProbabilityTheory.beta_pos (by linarith) hbx1)
      (Real.rpow_pos_of_pos hE (-(r + x))))
    (mul_pos (ProbabilityTheory.beta_pos ha hbx)
      (Real.rpow_pos_of_pos hG (-(r + x))))

/-- At zero forecast horizon ($t = 0$), the zero-purchase probability equals $1$. -/
theorem churnProbSimplified_zero {r a b α x tx T : ℝ} (ha : 0 < a) (hbx1 : 0 < b + x - 1)
    (hbx : 0 < b + x) (hE : 0 < α + tx) (hG : 0 < α + T) :
    churnProbSimplified r a b α x tx T 0 = 1 := by
  have hden : ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)) +
      ProbabilityTheory.beta a (b + x) * (α + T) ^ (-(r + x)) ≠ 0 :=
    (simplified_den_pos ha hbx1 hbx hE hG).ne'
  rw [churnProbSimplified_def, add_zero]
  exact div_self hden

/-- Under standard BG/NBD positivity assumptions, $P_t > 0$. -/
theorem churnProbSimplified_pos {r a b α x tx T t : ℝ} (ha : 0 < a) (hbx1 : 0 < b + x - 1)
    (hbx : 0 < b + x) (hE : 0 < α + tx) (hG : 0 < α + T) (hFt : 0 < α + T + t) :
    0 < churnProbSimplified r a b α x tx T t := by
  have hnum : 0 < ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)) +
      ProbabilityTheory.beta a (b + x) * (α + T + t) ^ (-(r + x)) := by
    simpa only [add_assoc] using
      simplified_den_pos (r := r) (x := x) ha hbx1 hbx hE (by linarith)
  rw [churnProbSimplified_def]
  exact div_pos hnum (simplified_den_pos ha hbx1 hbx hE hG)

/-- For nonnegative horizon $t \ge 0$ and exponent $r + x \ge 0$, $P_t \le 1$. -/
theorem churnProbSimplified_le_one {r a b α x tx T t : ℝ} (ha : 0 < a) (hbx1 : 0 < b + x - 1)
    (hbx : 0 < b + x) (hrx : 0 ≤ r + x) (hE : 0 < α + tx) (hG : 0 < α + T) (ht : 0 ≤ t) :
    churnProbSimplified r a b α x tx T t ≤ 1 := by
  have hden_pos := simplified_den_pos (r := r) (x := x) ha hbx1 hbx hE hG
  rw [churnProbSimplified_def, div_le_one hden_pos]
  have hpow : (α + T + t) ^ (-(r + x)) ≤ (α + T) ^ (-(r + x)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hG.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hG (r + x))
      (Real.rpow_le_rpow hG.le (by linarith) hrx)
  have hB2 : 0 ≤ ProbabilityTheory.beta a (b + x) := (ProbabilityTheory.beta_pos ha hbx).le
  linarith [mul_le_mul_of_nonneg_left hpow hB2]

/-- For $t \ge 0$ and $r + x > 0$, $P_t = 1$ holds if and only if $t = 0$. -/
theorem churnProbSimplified_eq_one_iff {r a b α x tx T t : ℝ} (ha : 0 < a) (hbx1 : 0 < b + x - 1)
    (hbx : 0 < b + x) (hrx : 0 < r + x) (hE : 0 < α + tx) (hG : 0 < α + T) (ht : 0 ≤ t) :
    churnProbSimplified r a b α x tx T t = 1 ↔ t = 0 := by
  refine ⟨fun h1 ↦ ?_, fun ht0 ↦ ht0 ▸ churnProbSimplified_zero ha hbx1 hbx hE hG⟩
  by_contra ht_ne
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_ne)
  have hden_pos := simplified_den_pos (r := r) (x := x) ha hbx1 hbx hE hG
  rw [churnProbSimplified_def, div_eq_one_iff_eq hden_pos.ne'] at h1
  have hB2_pos : 0 < ProbabilityTheory.beta a (b + x) := ProbabilityTheory.beta_pos ha hbx
  have hpow_lt : (α + T + t) ^ (-(r + x)) < (α + T) ^ (-(r + x)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hG.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hG (r + x))
      (Real.rpow_lt_rpow hG.le (by linarith) hrx)
  linarith [mul_lt_mul_of_pos_left hpow_lt hB2_pos]

/-- Monotonicity of $P_t$: for $0 \le t_1 \le t_2$, $P_{t_2} \le P_{t_1}$. -/
theorem churnProbSimplified_anti {r a b α x tx T t₁ t₂ : ℝ} (ha : 0 < a) (hbx1 : 0 < b + x - 1)
    (hbx : 0 < b + x) (hrx : 0 ≤ r + x) (hE : 0 < α + tx) (hG : 0 < α + T)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    churnProbSimplified r a b α x tx T t₂ ≤ churnProbSimplified r a b α x tx T t₁ := by
  have hden_pos := simplified_den_pos (r := r) (x := x) ha hbx1 hbx hE hG
  rw [churnProbSimplified_def, churnProbSimplified_def, div_le_div_iff_of_pos_right hden_pos]
  have hFt1 : 0 < α + T + t₁ := by linarith
  have hpow : (α + T + t₂) ^ (-(r + x)) ≤ (α + T + t₁) ^ (-(r + x)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg hFt1.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hFt1 (r + x))
      (Real.rpow_le_rpow hFt1.le (by linarith) hrx)
  have hB2 : 0 ≤ ProbabilityTheory.beta a (b + x) := (ProbabilityTheory.beta_pos ha hbx).le
  linarith [mul_le_mul_of_nonneg_left hpow hB2]

/-- BG/NBD posterior probability that the customer has already permanently dropped out by
observation time $T$: $\frac{B(a+1, b+x-1)(\alpha+t_x)^{-(r+x)}}{B(a+1, b+x-1)(\alpha+t_x)^{-(r+x)}
+ B(a, b+x)(\alpha+T)^{-(r+x)}}$. -/
noncomputable def dropoutProbAtObservation (r a b α x tx T : ℝ) : ℝ :=
  (ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x))) /
    (ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)) +
      ProbabilityTheory.beta a (b + x) * (α + T) ^ (-(r + x)))

/-- As the forecast horizon $t \to \infty$, the zero-purchase probability $P_t$ converges to the
BG/NBD posterior permanent-dropout probability `dropoutProbAtObservation`. -/
theorem tendsto_churnProbSimplified_atTop {r a b α x tx T : ℝ} (ha : 0 < a) (hbx1 : 0 < b + x - 1)
    (hbx : 0 < b + x) (hrx : 0 < r + x) (hE : 0 < α + tx) (hG : 0 < α + T) :
    Tendsto (fun t ↦ churnProbSimplified r a b α x tx T t) atTop
      (𝓝 (dropoutProbAtObservation r a b α x tx T)) := by
  have hshift : Tendsto (fun t : ℝ ↦ α + T + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop (α + T) tendsto_id
  have hrpow : Tendsto (fun t : ℝ ↦ (α + T + t) ^ (-(r + x))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hrx).comp hshift
  have hnum : Tendsto
      (fun t : ℝ ↦ ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)) +
        ProbabilityTheory.beta a (b + x) * (α + T + t) ^ (-(r + x)))
      atTop
      (𝓝 (ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)))) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (hrpow.const_mul (ProbabilityTheory.beta a (b + x)))
  have hden : ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)) +
      ProbabilityTheory.beta a (b + x) * (α + T) ^ (-(r + x)) ≠ 0 :=
    (simplified_den_pos ha hbx1 hbx hE hG).ne'
  simp only [churnProbSimplified_def, dropoutProbAtObservation]
  exact hnum.div_const _

/-! ### Inactivity horizon window -/

/-- When the customer has had at least $M$ days of inactivity ($M \le T - t_x$), the sign-corrected
remaining horizon $\tilde{t} = \max(0, M - (T - t_x))$ equals $0$. -/
theorem inactivityWindow_eq_zero_of_le {M tx T : ℝ} (h : M ≤ T - tx) :
    inactivityWindow M tx T = 0 := by
  rw [inactivityWindow_def]
  exact max_eq_left (by linarith)

/-- When the threshold is $M = 30$ days and the last purchase occurred $20$ days ago
($T - t_x = 20$), the sign-corrected remaining inactivity horizon is $\tilde{t} = 10$. -/
theorem inactivityWindow_example {tx T : ℝ} (h : T - tx = 20) :
    inactivityWindow 30 tx T = 10 := by
  rw [inactivityWindow_def]
  norm_num [h]

/-- Under the sign-corrected horizon $\tilde{t} = \max(0, M - (T - t_x))$, any customer with at
least $M$ days of inactivity ($M \le T - t_x$) has churn probability $1$. -/
theorem churnProbOrig_inactivityWindow_eq_one {r a b α x tx T M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hα : 0 < α) (hbx1 : 0 < b + x - 1) (hbx : 0 < b + x) (hrx : 0 < r + x)
    (hE : 0 < α + tx) (hG : 0 < α + T) (hM : M ≤ T - tx) :
    churnProbOrig r a b α x tx T (inactivityWindow M tx T) = 1 := by
  have ht0 : inactivityWindow M tx T = 0 := inactivityWindow_eq_zero_of_le hM
  rw [ht0, churnProbOrig_eq_churnProbSimplified ha hb hr hα hrx hE hG (by linarith),
    churnProbSimplified_zero ha hbx1 hbx hE hG]

/-- For $0 < M$ and $t_x \le T$, the uncorrected horizon
$\tilde{t}_{\mathrm{raw}} = \max(0, M - t_x + T)$ is strictly positive. -/
theorem inactivityWindowRaw_pos_of_pos {M tx T : ℝ} (hM : 0 < M) (htxT : tx ≤ T) :
    0 < inactivityWindowRaw M tx T := by
  rw [inactivityWindowRaw_def]
  exact lt_max_of_lt_right (by linarith)

/-- Whenever $M > 0$ and $t_x \le T$ (including $M \le T - t_x$), the uncorrected horizon
$\tilde{t}_{\mathrm{raw}} = \max(0, M - t_x + T)$ yields a churn probability strictly less
than $1$. -/
theorem churnProbOrig_inactivityWindowRaw_lt_one {r a b α x tx T M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hα : 0 < α) (hbx1 : 0 < b + x - 1) (hbx : 0 < b + x) (hrx : 0 < r + x)
    (hE : 0 < α + tx) (hG : 0 < α + T) (hM : 0 < M) (htxT : tx ≤ T) :
    churnProbOrig r a b α x tx T (inactivityWindowRaw M tx T) < 1 := by
  have ht_pos : 0 < inactivityWindowRaw M tx T := inactivityWindowRaw_pos_of_pos hM htxT
  rw [churnProbOrig_eq_churnProbSimplified ha hb hr hα hrx hE hG (by linarith)]
  have hle : churnProbSimplified r a b α x tx T (inactivityWindowRaw M tx T) ≤ 1 :=
    churnProbSimplified_le_one ha hbx1 hbx hrx.le hE hG ht_pos.le
  have hne : churnProbSimplified r a b α x tx T (inactivityWindowRaw M tx T) ≠ 1 := by
    rw [ne_eq, churnProbSimplified_eq_one_iff ha hbx1 hbx hrx hE hG ht_pos.le]
    exact ht_pos.ne'
  exact lt_of_le_of_ne hle hne

end Papers.arxiv_2502_12912
