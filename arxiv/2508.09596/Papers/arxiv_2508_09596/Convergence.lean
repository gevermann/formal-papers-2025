module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Ding, Dongling Wang, "Random Greedy
   Fast Block Kaczmarz Method for Solving Large-Scale Nonlinear Systems", arXiv:2508.09596 (v1),
   https://arxiv.org/abs/2508.09596. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09596.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Convergence Theory of the Random Greedy Fast Block Kaczmarz (RGFBK) Method

This module formalizes the convergence analysis in Section 2 of Renjie Ding and Dongling Wang,
*"Random Greedy Fast Block Kaczmarz Method for Solving Large-Scale Nonlinear Systems"*
(`arXiv:2508.09596v1`, `AML25.tex`, Lines 159–265).

## Main declarations

* `Papers.arxiv_2508_09596.LocalTangentialCone`,
  `Papers.arxiv_2508_09596.RowBoundedFullRankJacobian`,
  `Papers.arxiv_2508_09596.StandingAssumptions`:
  Assumption 2.1 (`AML25.tex` Lines 161–173), comprising the componentwise local tangential cone
  condition (i) with $\eta < 1/2$ and the uniform row-norm lower bound and full column rank of
  $F'(x)$ on the closed set $D$ (ii).
* `Papers.arxiv_2508_09596.tangentialCone_subvector_sq_le`,
  `Papers.arxiv_2508_09596.tangentialCone_subvector_diff_sq_ge`:
  Proposition 2.1 (`AML25.tex` Lines 176–187), establishing inequalities (3.1) and the sharp
  repaired form of (3.2) with factor $\frac{1}{(1 + \eta)^2}$.
* `Papers.arxiv_2508_09596.norm_rgfbkStep_sub_sq_eq`,
  `Papers.arxiv_2508_09596.lemma_2_1_general_weight_exact`,
  `Papers.arxiv_2508_09596.lemma_2_1_general_weight_sigmaMax`,
  `Papers.arxiv_2508_09596.lemma_2_1_aligned_weight`,
  `Papers.arxiv_2508_09596.lemma_2_1_residual_weight`:
  Lemma 2.1 (`AML25.tex` Lines 189–225), proving the exact one-step squared error expansion, the
  general-weight bound, the aligned-weight bound, and the residual-weight contraction estimate.
* `Papers.arxiv_2508_09596.expectedStepErrorSq`,
  `Papers.arxiv_2508_09596.expectedIterErrorSq`,
  `Papers.arxiv_2508_09596.theorem_2_1_conditional_block_orthKer`,
  `Papers.arxiv_2508_09596.theorem_2_1_conditional_block_fullRank`,
  `Papers.arxiv_2508_09596.theorem_2_1_multistep_step`,
  `Papers.arxiv_2508_09596.theorem_2_1_multistep_expectation`,
  `Papers.arxiv_2508_09596.theorem_2_1_random_greedy_subsampling`,
  `Papers.arxiv_2508_09596.theorem_2_1_converges_in_expectation`,
  `Papers.arxiv_2508_09596.theorem_2_1_converges_in_expectation_of_standingAssumptions`,
  `Papers.arxiv_2508_09596.theorem_2_1_converges_in_expectation_block_fullRank`,
  `Papers.arxiv_2508_09596.theorem_2_1_converges_in_expectation_block_fullRank_exists`:
  Theorem 2.1 (`AML25.tex` Lines 228–256), proving linear convergence in expectation both in the
  block row-space / full-column-rank regime (matching Eq. (10) with factor
  $(1 + \eta)^2 \kappa_{\alpha, \beta}^2$) and in the general $1 \le \beta \le \alpha \le m$
  random-greedy subsampling regime under Assumption 2.1 alone.
* `Papers.arxiv_2508_09596.convergenceRateDrop`,
  `Papers.arxiv_2508_09596.convergenceRateFactor`,
  `Papers.arxiv_2508_09596.convergenceRateDrop_le_at_one_sub_eta`,
  `Papers.arxiv_2508_09596.convergenceRateFactor_ge_at_one_sub_eta`:
  the post-Theorem 2.1 remark (`AML25.tex` Lines 259–263) establishing that the relaxation
  parameter $\gamma = 1 - \eta \in (0, 2(1 - \eta))$ optimizes the convergence rate bound.

## Source correspondence

* `AML25.tex`, Section 2:
  - Assumption 2.1 (Lines 161–173) -> `LocalTangentialCone`,
    `RowBoundedFullRankJacobian`, `StandingAssumptions`
  - Proposition 2.1 (Lines 176–187) -> `tangentialCone_subvector_sq_le` (Eq. 3.1),
    `tangentialCone_subvector_diff_sq_ge` (Eq. 3.2)
  - Lemma 2.1 (Lines 189–225) -> `lemma_2_1_general_weight_exact`,
    `lemma_2_1_general_weight_sigmaMax`, `lemma_2_1_aligned_weight`, `lemma_2_1_residual_weight`
  - Theorem 2.1 (Lines 228–256) -> `theorem_2_1_conditional_block_orthKer`,
    `theorem_2_1_conditional_block_fullRank`, `theorem_2_1_multistep_step`,
    `theorem_2_1_multistep_expectation`, `theorem_2_1_random_greedy_subsampling`,
    `theorem_2_1_converges_in_expectation`,
    `theorem_2_1_converges_in_expectation_of_standingAssumptions`,
    `theorem_2_1_converges_in_expectation_block_fullRank`,
    `theorem_2_1_converges_in_expectation_block_fullRank_exists`
  - Convergence-rate remark (Lines 259–263) -> `convergenceRateDrop`, `convergenceRateFactor`,
    `convergenceRateDrop_eq_at_one_sub_eta`, `convergenceRateDrop_le_at_one_sub_eta`,
    `convergenceRateFactor_ge_at_one_sub_eta`

## Mathematical notes

1. In Proposition 2.1 Eq. (3.2) (`AML25.tex` Line 185) and consequently in Theorem 2.1 Eq. (10)
   (`AML25.tex` Lines 232, 249–252) and the Remark (`AML25.tex` Lines 259–262), the denominator
   factor $(1 + \eta)^2 = 1 + 2\eta + \eta^2$ from squaring the triangle inequality
   $\|F'_I(x_1)(x_1 - x_2)\|_2 \le (1 + \eta)\|F_I(x_1) - F_I(x_2)\|_2$ is printed as $1 + \eta^2$.
2. In Lemma 2.1 (`AML25.tex` Line 192 and Line 212), passing from Line 211 to Line 212 replaces
   $(\gamma^2 - 2\gamma)|\omega_k^T F_I(x_k)|^2$ by
   $(\gamma^2 - 2\gamma)|\omega_k^T F_I(x_k)| \cdot \|\omega_k\|_2 \cdot \|F_I(x_k)\|_2$; since
   $\gamma^2 - 2\gamma < 0$ for $\gamma \in (0, 2)$, Cauchy-Schwarz goes in the opposite direction
   unless $\omega_k$ is collinear with $F_I(x_k)$ (which holds with equality in the residual-weight
   case $\omega_k = F_I(x_k)$ used in Eq. (9) and Theorem 2.1).
3. In the proof of Theorem 2.1 (`AML25.tex` Lines 250–251), the lower bound
   $\|F'_I(x_k)(x_k - x_*)\|_2^2 \ge \sigma_{\min}^2(F'_I(x_k))\|x_k - x_*\|_2^2$ requires
   $x_k - x_* \in (\ker F'_I(x_k))^\perp$ (in particular $\mathrm{rank}(F'_I(x_k)) = n$, which
   cannot hold when $\beta < n$); under Assumption 2.1 alone (full column rank of the full Jacobian
   $F'(x_k)$), the random-greedy expectation bound `expectation_norm_subvector_greedyBlock_sq_ge`
   yields linear convergence with the subsampling factor $\beta / m$.
   Counterexamples on genuine carriers satisfying all of Assumption 2.1 are proved in
   `Papers.arxiv_2508_09596.Counterexamples` and documented in
   `README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2508_09596

/-! ### 1. Standing Assumptions (Assumption 2.1) -/

section Assumptions

variable {m n : ℕ}

/-- **Assumption 2.1(i) — Local tangential cone condition** (`AML25.tex` Lines 164–169):
for each $i \in [m]$, $0 \le \eta_i \le \eta < 1/2$, and for all $x_1, x_2 \in \mathbb{R}^n$,
$|F_i(x_1) - F_i(x_2) - \nabla F_i(x_1)(x_1 - x_2)| \le \eta_i |F_i(x_1) - F_i(x_2)|$. -/
@[nolint defsWithUnderscore] def LocalTangentialCone
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (η_vec : Fin m → ℝ) (η : ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ η_vec i) ∧
  (∀ i : Fin m, η_vec i ≤ η) ∧
  0 ≤ η ∧
  η < 1 / 2 ∧
  ∀ (i : Fin m) (x₁ x₂ : EuclideanSpace ℝ (Fin n)),
    |F x₁ i - F x₂ i - fderiv ℝ F x₁ (x₁ - x₂) i| ≤ η_vec i * |F x₁ i - F x₂ i|

/-- Definitional expansion of `LocalTangentialCone`. -/
theorem localTangentialCone_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (η_vec : Fin m → ℝ) (η : ℝ) :
    LocalTangentialCone F η_vec η ↔
      (∀ i : Fin m, 0 ≤ η_vec i) ∧
      (∀ i : Fin m, η_vec i ≤ η) ∧
      0 ≤ η ∧
      η < 1 / 2 ∧
      ∀ (i : Fin m) (x₁ x₂ : EuclideanSpace ℝ (Fin n)),
        |F x₁ i - F x₂ i - fderiv ℝ F x₁ (x₁ - x₂) i| ≤ η_vec i * |F x₁ i - F x₂ i| := by rfl

theorem localTangentialCone_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (η_vec : Fin m → ℝ) (η : ℝ) :
    LocalTangentialCone F η_vec η ↔
      (∀ i : Fin m, 0 ≤ η_vec i) ∧
      (∀ i : Fin m, η_vec i ≤ η) ∧
      0 ≤ η ∧
      η < 1 / 2 ∧
      ∀ (i : Fin m) (x₁ x₂ : EuclideanSpace ℝ (Fin n)),
        |F x₁ i - F x₂ i - fderiv ℝ F x₁ (x₁ - x₂) i| ≤ η_vec i * |F x₁ i - F x₂ i| := by rfl

theorem LocalTangentialCone.eta_nonneg
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (h : LocalTangentialCone F η_vec η) : 0 ≤ η :=
  h.2.2.1

theorem LocalTangentialCone.eta_lt_half
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (h : LocalTangentialCone F η_vec η) : η < 1 / 2 :=
  h.2.2.2.1

theorem LocalTangentialCone.component_le_eta
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (h : LocalTangentialCone F η_vec η)
    (i : Fin m) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    |F x₁ i - F x₂ i - fderiv ℝ F x₁ (x₁ - x₂) i| ≤ η * |F x₁ i - F x₂ i| :=
  (h.2.2.2.2 i x₁ x₂).trans (mul_le_mul_of_nonneg_right (h.2.1 i) (abs_nonneg _))

/-- Componentwise tangential cone inequality expressed in terms of the $i$-th Jacobian row
$\nabla F_i(x_1)$. -/
theorem LocalTangentialCone.component_le_eta_jacobianRow
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (h : LocalTangentialCone F η_vec η)
    (i : Fin m) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    |F x₁ i - F x₂ i - ⟪jacobianRow F x₁ i, x₁ - x₂⟫_ℝ| ≤ η * |F x₁ i - F x₂ i| := by
  rw [inner_jacobianRow_eq_fderiv_apply]
  exact h.component_le_eta i x₁ x₂

/-- **Assumption 2.1(ii) — Row-bounded below and full-column-rank Jacobian** (`AML25.tex`
Lines 75, 170–172): on the closed set $D \subseteq \mathbb{R}^n$, $F$ is
continuously differentiable and there exists $\varepsilon > 0$ such that for all $x \in D$,
$\|F'_i(x)\|_2 \ge \varepsilon$ for every $i \in [m]$ and $\mathrm{rank}(F'(x)) = n$. -/
@[nolint defsWithUnderscore] def RowBoundedFullRankJacobian
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) : Prop :=
  IsClosed D ∧
  ContDiff ℝ 1 F ∧
  0 < ε ∧
  (∀ x ∈ D, ∀ i : Fin m, ε ≤ ‖jacobianRow F x i‖) ∧
  (∀ x ∈ D, (jacobianMatrix F x).rank = n)

/-- Definitional expansion of `RowBoundedFullRankJacobian`. -/
theorem rowBoundedFullRankJacobian_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    RowBoundedFullRankJacobian F D ε ↔
      IsClosed D ∧
      ContDiff ℝ 1 F ∧
      0 < ε ∧
      (∀ x ∈ D, ∀ i : Fin m, ε ≤ ‖jacobianRow F x i‖) ∧
      (∀ x ∈ D, (jacobianMatrix F x).rank = n) := by rfl

theorem rowBoundedFullRankJacobian_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    RowBoundedFullRankJacobian F D ε ↔
      IsClosed D ∧
      ContDiff ℝ 1 F ∧
      0 < ε ∧
      (∀ x ∈ D, ∀ i : Fin m, ε ≤ ‖jacobianRow F x i‖) ∧
      (∀ x ∈ D, (jacobianMatrix F x).rank = n) := by rfl

/-- Full **Assumption 2.1** (`AML25.tex` Lines 161–173) combining Conditions (i)
and (ii). -/
@[nolint defsWithUnderscore] def StandingAssumptions
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (η_vec : Fin m → ℝ) (η ε : ℝ) : Prop :=
  LocalTangentialCone F η_vec η ∧ RowBoundedFullRankJacobian F D ε

/-- Definitional expansion of `StandingAssumptions`. -/
theorem standingAssumptions_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (η_vec : Fin m → ℝ) (η ε : ℝ) :
    StandingAssumptions F D η_vec η ε ↔
      LocalTangentialCone F η_vec η ∧ RowBoundedFullRankJacobian F D ε := by rfl

theorem standingAssumptions_iff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) (η_vec : Fin m → ℝ) (η ε : ℝ) :
    StandingAssumptions F D η_vec η ε ↔
      LocalTangentialCone F η_vec η ∧ RowBoundedFullRankJacobian F D ε := by rfl

end Assumptions

/-! ### 2. Proposition 2.1: Subvector Tangential Cone Bounds -/

section Proposition2_1

variable {m n : ℕ}

/-- **Proposition 2.1, Eq. (3.1)** (`AML25.tex` Line 180): if $F$ satisfies the
local tangential cone condition, then for any $x_1, x_2 \in \mathbb{R}^n$ and any index subset
$I \subseteq [m]$,
$\|F_I(x_1) - F_I(x_2) - F'_I(x_1)(x_1 - x_2)\|_2^2 \le \eta^2 \|F_I(x_1) - F_I(x_2)\|_2^2$. -/
theorem tangentialCone_subvector_sq_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    ‖subvector (F x₁) I - subvector (F x₂) I -
        (blockJacobian F x₁ I).toEuclideanLin (x₁ - x₂)‖ ^ 2 ≤
      η ^ 2 * ‖subvector (F x₁) I - subvector (F x₂) I‖ ^ 2 := by
  rw [blockJacobian_toEuclideanLin_apply, ← subvector_sub, ← subvector_sub,
    norm_subvector_sq_eq, norm_subvector_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomp := hF.component_le_eta i x₁ x₂
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcomp 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  exact hsq

/-- Unsophisticated norm form of Proposition 2.1, Eq. (3.1):
$\|F_I(x_1) - F_I(x_2) - F'_I(x_1)(x_1 - x_2)\|_2 \le \eta \|F_I(x_1) - F_I(x_2)\|_2$. -/
theorem tangentialCone_subvector_norm_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    ‖subvector (F x₁) I - subvector (F x₂) I -
        (blockJacobian F x₁ I).toEuclideanLin (x₁ - x₂)‖ ≤
      η * ‖subvector (F x₁) I - subvector (F x₂) I‖ := by
  have hsq := tangentialCone_subvector_sq_le hF x₁ x₂ I
  rw [← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hF.eta_nonneg (norm_nonneg _))).mp hsq

/-- **Proposition 2.1, Eq. (3.2) (repaired)** (`AML25.tex` Line 185): if $F$
satisfies the local tangential cone condition, then for any $x_1, x_2 \in \mathbb{R}^n$ and
$I \subseteq [m]$,
$\|F_I(x_1) - F_I(x_2)\|_2^2 \ge \frac{1}{(1 + \eta)^2} \|F'_I(x_1)(x_1 - x_2)\|_2^2$.
(In `AML25.tex` Line 185, $(1 + \eta)^2$ is misprinted as $1 + \eta^2$; see
`README.md#formalization-notes` and
`counterexample_prop_2_1_literal_denom`.) -/
theorem tangentialCone_subvector_diff_sq_ge
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    (1 / (1 + η) ^ 2) * ‖(blockJacobian F x₁ I).toEuclideanLin (x₁ - x₂)‖ ^ 2 ≤
      ‖subvector (F x₁) I - subvector (F x₂) I‖ ^ 2 := by
  set u := subvector (F x₁) I - subvector (F x₂) I
  set v := (blockJacobian F x₁ I).toEuclideanLin (x₁ - x₂)
  have htan : ‖u - v‖ ≤ η * ‖u‖ := tangentialCone_subvector_norm_le hF x₁ x₂ I
  have htri : ‖v‖ ≤ (1 + η) * ‖u‖ := by
    have h1 : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le u (u - v)
    linarith
  have h1η_pos : 0 < 1 + η := by linarith [hF.eta_nonneg]
  have hsq : ‖v‖ ^ 2 ≤ (1 + η) ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg v) htri 2
  rw [one_div_mul_eq_div, div_le_iff₀ (pow_pos h1η_pos 2), mul_comm]
  exact hsq

end Proposition2_1

/-! ### 3. Lemma 2.1: One-Step Contraction Estimates -/

section Lemma2_1

variable {m n : ℕ}

/-- Under the local tangential cone condition and $F(x_*) = 0$, the inner product of
$F'_I(x)^T F_I(x)$ with $x - x_*$ is at least $(1 - \eta)\|F_I(x)\|_2^2$. -/
theorem one_sub_eta_mul_norm_subvector_sq_le_inner
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    (x : EuclideanSpace ℝ (Fin n)) {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    (I : Finset (Fin m)) :
    (1 - η) * ‖subvector (F x) I‖ ^ 2 ≤
      ⟪(blockJacobian F x I)ᵀ.toEuclideanLin (subvector (F x) I), x - x_star⟫_ℝ := by
  set u := subvector (F x) I
  set v := (blockJacobian F x I).toEuclideanLin (x - x_star)
  have htan : ‖u - v‖ ≤ η * ‖u‖ := by
    simpa [u, v, hx_star] using tangentialCone_subvector_norm_le hF x x_star I
  have hcs : ⟪u, u - v⟫_ℝ ≤ η * ‖u‖ ^ 2 := by
    calc
      ⟪u, u - v⟫_ℝ ≤ ‖u‖ * ‖u - v‖ := real_inner_le_norm u (u - v)
      _ ≤ ‖u‖ * (η * ‖u‖) := mul_le_mul_of_nonneg_left htan (norm_nonneg u)
      _ = η * ‖u‖ ^ 2 := by ring
  rw [inner_blockJacobian_transpose_left]
  have hsplit : ⟪u, v⟫_ℝ = ‖u‖ ^ 2 - ⟪u, u - v⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_sub_cancel]
  linarith

/-- Whenever the block residual $F_I(x) \ne 0$, the local tangential cone condition and
$F(x_*) = 0$ guarantee that $F'_I(x)^T F_I(x) \ne 0$ and $\sigma_{\max}(F'_I(x)) > 0$. -/
theorem blockJacobian_transpose_subvector_ne_zero_of_ne_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {x x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    {I : Finset (Fin m)} (hu : subvector (F x) I ≠ 0) :
    (blockJacobian F x I)ᵀ.toEuclideanLin (subvector (F x) I) ≠ 0 ∧
      0 < sigmaMax (blockJacobian F x I) := by
  have hpos : 0 < (1 - η) * ‖subvector (F x) I‖ ^ 2 :=
    mul_pos (by linarith [hF.eta_lt_half]) (sq_pos_of_pos (norm_pos_iff.mpr hu))
  have hinner := (one_sub_eta_mul_norm_subvector_sq_le_inner hF x hx_star I).trans_lt' hpos
  have hv_ne : (blockJacobian F x I)ᵀ.toEuclideanLin (subvector (F x) I) ≠ 0 := by
    intro hzero
    rw [hzero, inner_zero_left] at hinner
    exact lt_irrefl 0 hinner
  refine ⟨hv_ne, ?_⟩
  have hnorm_pos : 0 < ‖(blockJacobian F x I)ᵀ.toEuclideanLin (subvector (F x) I)‖ :=
    norm_pos_iff.mpr hv_ne
  have hle := norm_transpose_toEuclideanLin_le_sigmaMax (blockJacobian F x I) (subvector (F x) I)
  exact pos_of_mul_pos_left (hnorm_pos.trans_le hle) (norm_nonneg _)

/-- **Exact one-step squared error identity** (`AML25.tex` Lines 202–206, proof of Lemma 2.1):
for any weight vector $\omega_k \in \mathbb{R}^{|I|}$ and $x_* \in \mathbb{R}^n$ with
$F(x_*) = 0$, the update $x_{k+1} = \mathrm{rgfbkStep}(F, \gamma, x_k, I, \omega_k)$ satisfies
$\|x_{k+1} - x_*\|_2^2 = \|x_k - x_*\|_2^2 +
2\gamma \frac{\langle \omega_k, F_I(x_k) \rangle}{\|F'_I(x_k)^T \omega_k\|_2^2}
\langle \omega_k, F_I(x_k) - F_I(x_*) - F'_I(x_k)(x_k - x_*) \rangle +
(\gamma^2 - 2\gamma) \frac{\langle \omega_k, F_I(x_k) \rangle^2}{\|F'_I(x_k)^T \omega_k\|_2^2}$. -/
theorem norm_rgfbkStep_sub_sq_eq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : F x_star = 0) (I : Finset (Fin m)) (ω : EuclideanSpace ℝ I) :
    ‖rgfbkStep F γ x I ω - x_star‖ ^ 2 =
      ‖x - x_star‖ ^ 2 +
        2 * γ * (⟪ω, subvector (F x) I⟫_ℝ / ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ ^ 2) *
          ⟪ω, subvector (F x) I - subvector (F x_star) I -
            (blockJacobian F x I).toEuclideanLin (x - x_star)⟫_ℝ +
        (γ ^ 2 - 2 * γ) *
          (⟪ω, subvector (F x) I⟫_ℝ ^ 2 / ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ ^ 2) := by
  set u := subvector (F x) I
  set v := (blockJacobian F x I)ᵀ.toEuclideanLin ω
  set c := γ * ⟪ω, u⟫_ℝ / ‖v‖ ^ 2
  have hstep_eq : rgfbkStep F γ x I ω = x - c • v := rgfbkStep_def F γ x I ω
  by_cases hv : v = 0
  · rw [hstep_eq, hv, smul_zero, sub_zero]; simp
  · have hnorm2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hdiff : rgfbkStep F γ x I ω - x_star = (x - x_star) - c • v := by
      rw [hstep_eq, sub_right_comm]
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm v (x - x_star),
      inner_blockJacobian_transpose_left F x (x - x_star) I ω]
    have hinner : ⟪ω, (blockJacobian F x I).toEuclideanLin (x - x_star)⟫_ℝ =
        ⟪ω, u⟫_ℝ - ⟪ω, u - subvector (F x_star) I -
          (blockJacobian F x I).toEuclideanLin (x - x_star)⟫_ℝ := by
      rw [hx_star, subvector_zero, sub_zero, inner_sub_right, sub_sub_cancel]
    have hc_sq : c ^ 2 * ‖v‖ ^ 2 = γ ^ 2 * (⟪ω, u⟫_ℝ ^ 2 / ‖v‖ ^ 2) := by
      dsimp [c]; field_simp [hnorm2]
    rw [hinner, hc_sq]; dsimp [c]; ring

/-- **Lemma 2.1, general-weight Cauchy-Schwarz + tangential-cone bound** (`AML25.tex`
Lines 210–211): for $\gamma \ge 0$, any weight vector
$\omega_k \in \mathbb{R}^{|I|}$, and $F(x_*) = 0$,
$\|x_{k+1} - x_*\|_2^2 \le \|x_k - x_*\|_2^2 +
2\gamma\eta \frac{|\omega_k^T F_I(x_k)| \cdot \|\omega_k\|_2 \cdot \|F_I(x_k)\|_2}
{\|F'_I(x_k)^T \omega_k\|_2^2} +
(\gamma^2 - 2\gamma) \frac{|\omega_k^T F_I(x_k)|^2}{\|F'_I(x_k)^T \omega_k\|_2^2}$. -/
theorem lemma_2_1_general_weight_exact
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {γ : ℝ} (hγ : 0 ≤ γ) (x : EuclideanSpace ℝ (Fin n))
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    (I : Finset (Fin m)) (ω : EuclideanSpace ℝ I) :
    ‖rgfbkStep F γ x I ω - x_star‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 +
        2 * γ * η * (|⟪ω, subvector (F x) I⟫_ℝ| * ‖ω‖ * ‖subvector (F x) I‖ /
          ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ ^ 2) +
        (γ ^ 2 - 2 * γ) * (|⟪ω, subvector (F x) I⟫_ℝ| ^ 2 /
          ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ ^ 2) := by
  rw [norm_rgfbkStep_sub_sq_eq F γ x hx_star I ω, sq_abs]
  set u := subvector (F x) I
  set e := u - subvector (F x_star) I - (blockJacobian F x I).toEuclideanLin (x - x_star)
  set d := ‖(blockJacobian F x I)ᵀ.toEuclideanLin ω‖ ^ 2
  have he : ‖e‖ ≤ η * ‖u‖ := by
    simpa [e, u, hx_star] using tangentialCone_subvector_norm_le hF x x_star I
  have hprod : ⟪ω, u⟫_ℝ * ⟪ω, e⟫_ℝ ≤ |⟪ω, u⟫_ℝ| * (‖ω‖ * (η * ‖u‖)) :=
    (le_abs_self _).trans_eq (abs_mul _ _) |>.trans
      (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ω e).trans
        (mul_le_mul_of_nonneg_left he (norm_nonneg ω))) (abs_nonneg _))
  have hmid : 2 * γ * (⟪ω, u⟫_ℝ / d) * ⟪ω, e⟫_ℝ ≤
      2 * γ * η * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖ / d) := by
    calc 2 * γ * (⟪ω, u⟫_ℝ / d) * ⟪ω, e⟫_ℝ
        = 2 * γ * ((⟪ω, u⟫_ℝ * ⟪ω, e⟫_ℝ) / d) := by ring
      _ ≤ 2 * γ * ((|⟪ω, u⟫_ℝ| * (‖ω‖ * (η * ‖u‖))) / d) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod (sq_nonneg _)) (by positivity)
      _ = 2 * γ * η * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖ / d) := by ring
  linarith

/-- **Lemma 2.1, general-weight spectral-norm bound** (`AML25.tex` Lines 210–213):
for any weight vector $\omega_k \in \mathbb{R}^{|I|}$ satisfying
$F'_I(x_k)^T \omega_k \ne 0$ and
$(2\gamma - \gamma^2)|\omega_k^T F_I(x_k)|^2 \ge
2\gamma\eta |\omega_k^T F_I(x_k)| \cdot \|\omega_k\|_2 \cdot \|F_I(x_k)\|_2$,
$\|x_{k+1} - x_*\|_2^2 \le \|x_k - x_*\|_2^2 -
\frac{(2\gamma - \gamma^2)|\omega_k^T F_I(x_k)|^2 -
2\gamma\eta |\omega_k^T F_I(x_k)| \cdot \|\omega_k\|_2 \cdot \|F_I(x_k)\|_2}
{\sigma_{\max}^2(F'_I(x_k)) \cdot \|\omega_k\|_2^2}$. -/
theorem lemma_2_1_general_weight_sigmaMax
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (x : EuclideanSpace ℝ (Fin n))
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    (I : Finset (Fin m)) (ω : EuclideanSpace ℝ I)
    (hω : (blockJacobian F x I)ᵀ.toEuclideanLin ω ≠ 0)
    (hnum : 2 * γ * η * (|⟪ω, subvector (F x) I⟫_ℝ| * ‖ω‖ * ‖subvector (F x) I‖) ≤
      (2 * γ - γ ^ 2) * |⟪ω, subvector (F x) I⟫_ℝ| ^ 2) :
    ‖rgfbkStep F γ x I ω - x_star‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 -
        ((2 * γ - γ ^ 2) * |⟪ω, subvector (F x) I⟫_ℝ| ^ 2 -
          2 * γ * η * (|⟪ω, subvector (F x) I⟫_ℝ| * ‖ω‖ * ‖subvector (F x) I‖)) /
          (sigmaMax (blockJacobian F x I) ^ 2 * ‖ω‖ ^ 2) := by
  set u := subvector (F x) I
  set J := blockJacobian F x I
  have hv_pos : 0 < ‖Jᵀ.toEuclideanLin ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hω)
  have hstep := lemma_2_1_general_weight_exact hF hγ0 x hx_star I ω
  have hstep_rw :
      ‖x - x_star‖ ^ 2 + 2 * γ * η * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖ / ‖Jᵀ.toEuclideanLin ω‖ ^ 2) +
          (γ ^ 2 - 2 * γ) * (|⟪ω, u⟫_ℝ| ^ 2 / ‖Jᵀ.toEuclideanLin ω‖ ^ 2) =
        ‖x - x_star‖ ^ 2 - ((2 * γ - γ ^ 2) * |⟪ω, u⟫_ℝ| ^ 2 -
          2 * γ * η * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖)) / ‖Jᵀ.toEuclideanLin ω‖ ^ 2 := by ring
  have hdiv :
      ((2 * γ - γ ^ 2) * |⟪ω, u⟫_ℝ| ^ 2 - 2 * γ * η * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖)) /
        (sigmaMax J ^ 2 * ‖ω‖ ^ 2) ≤
      ((2 * γ - γ ^ 2) * |⟪ω, u⟫_ℝ| ^ 2 - 2 * γ * η * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖)) /
        ‖Jᵀ.toEuclideanLin ω‖ ^ 2 :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hnum) hv_pos
      (norm_transpose_toEuclideanLin_sq_le_sigmaMax_sq J ω)
  linarith

/-- **Lemma 2.1, Eq. (8) for aligned weights** (`AML25.tex` Line 192):
when $\omega_k$ is collinear with $F_I(x_k)$ (so that
$|\omega_k^T F_I(x_k)| = \|\omega_k\|_2 \|F_I(x_k)\|_2$), $F'_I(x_k)^T \omega_k \ne 0$, and
$2\gamma(1 - \eta) - \gamma^2 \ge 0$,
$\|x_{k+1} - x_*\|_2^2 \le \|x_k - x_*\|_2^2 -
(2\gamma(1 - \eta) - \gamma^2) \frac{|\omega_k^T F_I(x_k)| \cdot \|F_I(x_k)\|_2}
{\sigma_{\max}^2(F'_I(x_k)) \cdot \|\omega_k\|_2}$. -/
theorem lemma_2_1_aligned_weight
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : 0 ≤ 2 * γ * (1 - η) - γ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    (I : Finset (Fin m)) (ω : EuclideanSpace ℝ I)
    (hω : (blockJacobian F x I)ᵀ.toEuclideanLin ω ≠ 0)
    (halign : |⟪ω, subvector (F x) I⟫_ℝ| = ‖ω‖ * ‖subvector (F x) I‖) :
    ‖rgfbkStep F γ x I ω - x_star‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 -
        (2 * γ * (1 - η) - γ ^ 2) *
          (|⟪ω, subvector (F x) I⟫_ℝ| * ‖subvector (F x) I‖ /
            (sigmaMax (blockJacobian F x I) ^ 2 * ‖ω‖)) := by
  set u := subvector (F x) I
  set J := blockJacobian F x I
  have hω_ne : ω ≠ 0 := by
    intro h0; apply hω; simp [h0]
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω_ne
  have hnum : 2 * γ * η * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖) ≤ (2 * γ - γ ^ 2) * |⟪ω, u⟫_ℝ| ^ 2 := by
    have hdiff : (2 * γ - γ ^ 2) * |⟪ω, u⟫_ℝ| ^ 2 - 2 * γ * η * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖) =
        (2 * γ * (1 - η) - γ ^ 2) * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖) := by
      rw [sq, halign]; ring
    have hprod_nonneg : 0 ≤ (2 * γ * (1 - η) - γ ^ 2) * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖) :=
      mul_nonneg hγ (by positivity)
    linarith
  have hgen := lemma_2_1_general_weight_sigmaMax hF hγ0 x hx_star I ω hω hnum
  have hsimp :
      ((2 * γ - γ ^ 2) * |⟪ω, u⟫_ℝ| ^ 2 -
        2 * γ * η * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖)) / (sigmaMax J ^ 2 * ‖ω‖ ^ 2) =
      (2 * γ * (1 - η) - γ ^ 2) *
        (|⟪ω, u⟫_ℝ| * ‖u‖ / (sigmaMax J ^ 2 * ‖ω‖)) := by
    have hnum_eq :
        (2 * γ - γ ^ 2) * |⟪ω, u⟫_ℝ| ^ 2 - 2 * γ * η * (|⟪ω, u⟫_ℝ| * ‖ω‖ * ‖u‖) =
        ((2 * γ * (1 - η) - γ ^ 2) * (|⟪ω, u⟫_ℝ| * ‖u‖)) * ‖ω‖ := by
      rw [sq, halign]; ring
    rw [hnum_eq, sq ‖ω‖, ← mul_assoc (sigmaMax J ^ 2),
      mul_div_mul_right _ _ hω_pos.ne', mul_div_assoc]
  rwa [hsimp] at hgen

/-- **Lemma 2.1, Eq. (9) — Residual-weight contraction estimate** (`AML25.tex` Line 196):
when the weight vector is chosen as the block residual
$\omega_k = F_{\mathcal{I}_k}(x_k)$ and $\gamma \in [0, 2(1 - \eta)]$, the update
$x_{k+1} = \mathrm{rgfbkResidualStep}(F, \gamma, x_k, \mathcal{I}_k)$ satisfies
$\|x_{k+1} - x_*\|_2^2 \le \|x_k - x_*\|_2^2 -
(2\gamma(1 - \eta) - \gamma^2) \frac{\|F_{\mathcal{I}_k}(x_k)\|_2^2}
{\sigma_{\max}^2(F'_{\mathcal{I}_k}(x_k))}$. -/
theorem lemma_2_1_residual_weight
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : 0 ≤ 2 * γ * (1 - η) - γ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    (I : Finset (Fin m)) :
    ‖rgfbkResidualStep F γ x I - x_star‖ ^ 2 ≤
      ‖x - x_star‖ ^ 2 -
        (2 * γ * (1 - η) - γ ^ 2) *
          (‖subvector (F x) I‖ ^ 2 / sigmaMax (blockJacobian F x I) ^ 2) := by
  set u := subvector (F x) I
  set J := blockJacobian F x I
  by_cases hu : u = 0
  · simp [rgfbkResidualStep_def, rgfbkStep_def, u, hu]
  · obtain ⟨hv_ne, _⟩ := blockJacobian_transpose_subvector_ne_zero_of_ne_zero hF hx_star hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have halign : |⟪u, u⟫_ℝ| = ‖u‖ * ‖u‖ := by
      rw [real_inner_self_eq_norm_sq, abs_of_pos (sq_pos_of_pos hu_pos), sq]
    have hstep := lemma_2_1_aligned_weight hF hγ0 hγ x hx_star I u hv_ne halign
    rw [← rgfbkResidualStep_def, halign] at hstep
    have hcancel : ‖u‖ * ‖u‖ * ‖u‖ / (sigmaMax J ^ 2 * ‖u‖) = ‖u‖ ^ 2 / sigmaMax J ^ 2 := by
      rw [← sq ‖u‖, mul_div_mul_right _ _ hu_pos.ne']
    rwa [hcancel] at hstep

end Lemma2_1

/-! ### 4. Theorem 2.1: Linear Convergence in Expectation -/

section Theorem2_1

variable {m n : ℕ}

/-- The conditional expectation $\mathbb{E}_k[\|x_{k+1} - x_*\|_2^2]$ of the squared Euclidean
error after one RGFBK iteration from $x_k = x$ with uniform random sampling over
$J \in \Omega^\alpha$ and greedy block selection $\mathcal{I}_k(J)$ (`AML25.tex` Lines 246–248). -/
@[nolint defsWithUnderscore] noncomputable def expectedStepErrorSq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x x_star : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (Nat.choose m α : ℝ)) *
    ∑ J ∈ sampleSpace m α,
      ‖rgfbkResidualStep F γ x (greedyBlock (F x) β J) - x_star‖ ^ 2

/-- Definitional expansion of `expectedStepErrorSq`. -/
theorem expectedStepErrorSq_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x x_star : EuclideanSpace ℝ (Fin n)) :
    expectedStepErrorSq F γ α β x x_star =
      (1 / (Nat.choose m α : ℝ)) *
        ∑ J ∈ sampleSpace m α,
          ‖rgfbkResidualStep F γ x (greedyBlock (F x) β J) - x_star‖ ^ 2 := by rfl

theorem expectedStepErrorSq_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x x_star : EuclideanSpace ℝ (Fin n)) :
    0 ≤ expectedStepErrorSq F γ α β x x_star :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The full expectation $\mathbb{E}[\|x_k - x_*\|_2^2]$ after $k \in \mathbb{N}$ independent
uniform random-greedy RGFBK iterations starting from $x_0 = x$ (`AML25.tex` Lines 232, 255). -/
@[nolint defsWithUnderscore] noncomputable def expectedIterErrorSq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0, x => ‖x - x_star‖ ^ 2
  | k + 1, x =>
      (1 / (Nat.choose m α : ℝ)) *
        ∑ J ∈ sampleSpace m α,
          expectedIterErrorSq F γ α β x_star k
            (rgfbkResidualStep F γ x (greedyBlock (F x) β J))

@[simp]
theorem expectedIterErrorSq_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star x : EuclideanSpace ℝ (Fin n)) :
    expectedIterErrorSq F γ α β x_star 0 x = ‖x - x_star‖ ^ 2 := by rfl

theorem expectedIterErrorSq_succ
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    expectedIterErrorSq F γ α β x_star (k + 1) x =
      (1 / (Nat.choose m α : ℝ)) *
        ∑ J ∈ sampleSpace m α,
          expectedIterErrorSq F γ α β x_star k
            (rgfbkResidualStep F γ x (greedyBlock (F x) β J)) := by rfl

@[simp]
theorem expectedIterErrorSq_one
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star x : EuclideanSpace ℝ (Fin n)) :
    expectedIterErrorSq F γ α β x_star 1 x = expectedStepErrorSq F γ α β x x_star := by rfl

theorem expectedIterErrorSq_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ expectedIterErrorSq F γ α β x_star k x := by
  induction k generalizing x with
  | zero => exact sq_nonneg _
  | succ k ih =>
    rw [expectedIterErrorSq_succ]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ih _)

/-- Block lower bound used in Lines 249–252 of the proof of Theorem 2.1: whenever
$\mathrm{rank}(F'_I(x)) > 0$ and $x - x_* \in (\ker F'_I(x))^\perp$,
$\frac{\|x - x_*\|_2^2}{(1 + \eta)^2 \kappa(F'_I(x))^2} \le
\frac{\|F_I(x)\|_2^2}{\sigma_{\max}(F'_I(x))^2}$. -/
theorem block_residual_div_sigmaMax_sq_ge_of_mem_orthKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {x x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    {I : Finset (Fin m)} (hrank : 0 < (blockJacobian F x I).rank)
    (horth : x - x_star ∈ (LinearMap.ker (blockJacobian F x I).toEuclideanLin)ᗮ) :
    ‖x - x_star‖ ^ 2 / ((1 + η) ^ 2 * matrixCondNum (blockJacobian F x I) ^ 2) ≤
      ‖subvector (F x) I‖ ^ 2 / sigmaMax (blockJacobian F x I) ^ 2 := by
  set J := blockJacobian F x I
  have htan : (1 / (1 + η) ^ 2) * ‖J.toEuclideanLin (x - x_star)‖ ^ 2 ≤
      ‖subvector (F x) I‖ ^ 2 := by
    simpa [J, hx_star] using tangentialCone_subvector_diff_sq_ge hF x x_star I
  have hstretch : sigmaMin J ^ 2 * ‖x - x_star‖ ^ 2 ≤ ‖J.toEuclideanLin (x - x_star)‖ ^ 2 :=
    sigmaMin_sq_mul_norm_sq_le_of_mem_orthKer J horth
  have hcomb :
      ((sigmaMin J ^ 2 * ‖x - x_star‖ ^ 2) / (1 + η) ^ 2) / sigmaMax J ^ 2 ≤
      ‖subvector (F x) I‖ ^ 2 / sigmaMax J ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg (sigmaMax J))
    calc
      (sigmaMin J ^ 2 * ‖x - x_star‖ ^ 2) / (1 + η) ^ 2
        ≤ ‖J.toEuclideanLin (x - x_star)‖ ^ 2 / (1 + η) ^ 2 :=
          div_le_div_of_nonneg_right hstretch (sq_nonneg (1 + η))
      _ = (1 / (1 + η) ^ 2) * ‖J.toEuclideanLin (x - x_star)‖ ^ 2 := by ring
      _ ≤ ‖subvector (F x) I‖ ^ 2 := htan
  have hσmin_pos : 0 < sigmaMin J := sigmaMin_pos_of_rank_pos hrank
  have hσmax_pos : 0 < sigmaMax J := lt_of_lt_of_le hσmin_pos (sigmaMin_le_sigmaMax J)
  have h1η_pos : 0 < 1 + η := by linarith [hF.eta_nonneg]
  have hκ_eq :
      ‖x - x_star‖ ^ 2 / ((1 + η) ^ 2 * matrixCondNum J ^ 2) =
      ((sigmaMin J ^ 2 * ‖x - x_star‖ ^ 2) / (1 + η) ^ 2) / sigmaMax J ^ 2 := by
    rw [matrixCondNum_def, div_pow]
    field_simp [hσmin_pos.ne', hσmax_pos.ne', h1η_pos.ne']
  rwa [hκ_eq]

/-- **Theorem 2.1 — Conditional expectation bound on block row spaces** (`AML25.tex`
Lines 228–253, Eq. (10)): suppose $F$ satisfies the local tangential cone condition,
$F(x_*) = 0$, $\gamma \in [0, 2(1 - \eta)]$, $\alpha \le m$, and for every realized block
$I \in \mathcal{I}^{\alpha, \beta}$, $\mathrm{rank}(F'_I(x_k)) > 0$ and
$x_k - x_* \in (\ker F'_I(x_k))^\perp$. Then
$\mathbb{E}_k[\|x_{k+1} - x_*\|_2^2] \le
\left(1 - \frac{2\gamma(1 - \eta) - \gamma^2}{(1 + \eta)^2 \kappa_{\alpha, \beta}^2(F'(x_k))}\right)
\|x_k - x_*\|_2^2$. -/
theorem theorem_2_1_conditional_block_orthKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : 0 ≤ 2 * γ * (1 - η) - γ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    {α β : ℕ} (hαm : α ≤ m)
    (hrank : ∀ I ∈ greedyRealizations (F x) α β, 0 < (blockJacobian F x I).rank)
    (horth : ∀ I ∈ greedyRealizations (F x) α β,
      x - x_star ∈ (LinearMap.ker (blockJacobian F x I).toEuclideanLin)ᗮ) :
    expectedStepErrorSq F γ α β x x_star ≤
      (1 - (2 * γ * (1 - η) - γ ^ 2) /
        ((1 + η) ^ 2 * stochasticGreedyCondNum (jacobianMatrix F x) (F x) α β ^ 2)) *
        ‖x - x_star‖ ^ 2 := by
  have hchoose_pos : 0 < (Nat.choose m α : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hαm)
  have h1η_pos : 0 < (1 + η) ^ 2 := sq_pos_of_pos (by linarith [hF.eta_nonneg])
  set κ := stochasticGreedyCondNum (jacobianMatrix F x) (F x) α β
  have hterm : ∀ J ∈ sampleSpace m α,
      ‖rgfbkResidualStep F γ x (greedyBlock (F x) β J) - x_star‖ ^ 2 ≤
        (1 - (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ ^ 2)) * ‖x - x_star‖ ^ 2 := by
    intro J hJ
    set I := greedyBlock (F x) β J
    have hI : I ∈ greedyRealizations (F x) α β := greedyBlock_mem_greedyRealizations (F x) hJ
    have hlem := lemma_2_1_residual_weight hF hγ0 hγ x hx_star I
    have hblk := block_residual_div_sigmaMax_sq_ge_of_mem_orthKer hF hx_star
      (hrank I hI) (horth I hI)
    have hκI_pos : 0 < matrixCondNum (blockJacobian F x I) :=
      lt_of_lt_of_le zero_lt_one (one_le_matrixCondNum (hrank I hI))
    have hκ_le : matrixCondNum (blockJacobian F x I) ≤ κ := by
      rw [blockJacobian_def]
      exact matrixCondNum_le_stochasticGreedyCondNum (jacobianMatrix F x) (F x) hI
    have hκ_sq_le : matrixCondNum (blockJacobian F x I) ^ 2 ≤ κ ^ 2 :=
      pow_le_pow_left₀ hκI_pos.le hκ_le 2
    have hdiv_κ :
        ‖x - x_star‖ ^ 2 / ((1 + η) ^ 2 * κ ^ 2) ≤
        ‖x - x_star‖ ^ 2 / ((1 + η) ^ 2 * matrixCondNum (blockJacobian F x I) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos h1η_pos (sq_pos_of_pos hκI_pos))
        (mul_le_mul_of_nonneg_left hκ_sq_le h1η_pos.le)
    have hLower := hdiv_κ.trans hblk
    have hmul := mul_le_mul_of_nonneg_left hLower hγ
    have hrew :
        (2 * γ * (1 - η) - γ ^ 2) * (‖x - x_star‖ ^ 2 / ((1 + η) ^ 2 * κ ^ 2)) =
        (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ ^ 2) * ‖x - x_star‖ ^ 2 := by
      ring
    linarith
  rw [expectedStepErrorSq_def]
  calc
    (1 / (Nat.choose m α : ℝ)) *
        ∑ J ∈ sampleSpace m α,
          ‖rgfbkResidualStep F γ x (greedyBlock (F x) β J) - x_star‖ ^ 2
      ≤ (1 / (Nat.choose m α : ℝ)) *
          ∑ _J ∈ sampleSpace m α,
            (1 - (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ ^ 2)) * ‖x - x_star‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (1 - (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ ^ 2)) * ‖x - x_star‖ ^ 2 := by
        rw [Finset.sum_const, card_sampleSpace, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hchoose_pos.ne', one_mul]

/-- **Theorem 2.1 — Conditional expectation bound for full-column-rank blocks** (`AML25.tex`
Lines 228–253, Eq. (10)): when $n \ge 1$ and every realized block Jacobian
$F'_I(x_k)$ ($I \in \mathcal{I}^{\alpha, \beta}$) has full column rank $n$,
$\mathbb{E}_k[\|x_{k+1} - x_*\|_2^2] \le
\left(1 - \frac{2\gamma(1 - \eta) - \gamma^2}{(1 + \eta)^2 \kappa_{\alpha, \beta}^2(F'(x_k))}\right)
\|x_k - x_*\|_2^2$. -/
theorem theorem_2_1_conditional_block_fullRank
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : 0 ≤ 2 * γ * (1 - η) - γ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    (hn : 1 ≤ n) {α β : ℕ} (hαm : α ≤ m)
    (hfull : ∀ I ∈ greedyRealizations (F x) α β, (blockJacobian F x I).rank = n) :
    expectedStepErrorSq F γ α β x x_star ≤
      (1 - (2 * γ * (1 - η) - γ ^ 2) /
        ((1 + η) ^ 2 * stochasticGreedyCondNum (jacobianMatrix F x) (F x) α β ^ 2)) *
        ‖x - x_star‖ ^ 2 := by
  refine theorem_2_1_conditional_block_orthKer hF hγ0 hγ x hx_star hαm
    (fun I hI ↦ by rw [hfull I hI]; omega) (fun I hI ↦ ?_)
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have hstretch := sigmaMin_mul_norm_le_norm_toEuclideanLin_of_rank_eq hn (hfull I hI) u
  rw [hu, norm_zero] at hstretch
  have hσ_pos : 0 < sigmaMin (blockJacobian F x I) :=
    sigmaMin_pos_of_rank_pos (by rw [hfull I hI]; omega)
  have hu0 : ‖u‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hstretch hσ_pos) (norm_nonneg u)
  rw [norm_eq_zero.mp hu0, inner_zero_left]

/-- The spectral norm of any row submatrix $A_I$ is bounded above by the spectral norm of the full
matrix $A$: $\sigma_{\max}(A_I) \le \sigma_{\max}(A)$. -/
theorem sigmaMax_rowSubmatrix_le (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) :
    sigmaMax (rowSubmatrix A I) ≤ sigmaMax A := by
  rw [sigmaMax_def, Matrix.spectralNorm_le_iff (sigmaMax_nonneg A)]
  intro v
  rw [rowSubmatrix_toEuclideanLin_apply]
  have hsub : ‖subvector (A.toEuclideanLin v) I‖ ≤ ‖A.toEuclideanLin v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_subvector_sq_le _ I)
  exact hsub.trans (norm_toEuclideanLin_le_sigmaMax A v)

/-- **Theorem 2.1 — Unconditional random-greedy subsampling bound for arbitrary
$1 \le \beta \le \alpha \le m$ under Assumption 2.1 alone**: if $F$ satisfies
`LocalTangentialCone`, $F(x_*) = 0$, $n \ge 1$, $\mathrm{rank}(F'(x)) = n$,
$1 \le \beta \le \alpha \le m$, and $\gamma \in [0, 2(1 - \eta)]$, then
$\mathbb{E}_k[\|x_{k+1} - x_*\|_2^2] \le
\left(1 - \frac{\beta}{m} \cdot
\frac{2\gamma(1 - \eta) - \gamma^2}{(1 + \eta)^2 \kappa(F'(x))^2}\right) \|x - x_*\|_2^2$. -/
theorem theorem_2_1_random_greedy_subsampling
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : 0 ≤ 2 * γ * (1 - η) - γ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    (hn : 1 ≤ n) (hrank : (jacobianMatrix F x).rank = n)
    {α β : ℕ} (hβpos : 1 ≤ β) (hβα : β ≤ α) (hαm : α ≤ m) :
    expectedStepErrorSq F γ α β x x_star ≤
      (1 - ((β : ℝ) / (m : ℝ)) *
        ((2 * γ * (1 - η) - γ ^ 2) /
          ((1 + η) ^ 2 * matrixCondNum (jacobianMatrix F x) ^ 2))) *
        ‖x - x_star‖ ^ 2 := by
  have hchoose_pos : 0 < (Nat.choose m α : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hαm)
  set A := jacobianMatrix F x
  have hA_rank : 0 < A.rank := by rw [hrank]; omega
  have hσmin_pos : 0 < sigmaMin A := sigmaMin_pos_of_rank_pos hA_rank
  have hσmax_pos : 0 < sigmaMax A := lt_of_lt_of_le hσmin_pos (sigmaMin_le_sigmaMax A)
  have hstep_le : ∀ J ∈ sampleSpace m α,
      ‖rgfbkResidualStep F γ x (greedyBlock (F x) β J) - x_star‖ ^ 2 ≤
        ‖x - x_star‖ ^ 2 - (2 * γ * (1 - η) - γ ^ 2) *
          (‖subvector (F x) (greedyBlock (F x) β J)‖ ^ 2 / sigmaMax A ^ 2) := by
    intro J _
    set I := greedyBlock (F x) β J
    have hlem := lemma_2_1_residual_weight hF hγ0 hγ x hx_star I
    by_cases hu : subvector (F x) I = 0
    · rw [hu, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, sub_zero] at hlem ⊢
      exact hlem
    · obtain ⟨_, hσI_pos⟩ := blockJacobian_transpose_subvector_ne_zero_of_ne_zero hF hx_star hu
      have hσI_le : sigmaMax (blockJacobian F x I) ^ 2 ≤ sigmaMax A ^ 2 := by
        rw [blockJacobian_def] at hσI_pos ⊢
        exact pow_le_pow_left₀ hσI_pos.le (sigmaMax_rowSubmatrix_le A I) 2
      have hdiv : ‖subvector (F x) I‖ ^ 2 / sigmaMax A ^ 2 ≤
          ‖subvector (F x) I‖ ^ 2 / sigmaMax (blockJacobian F x I) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hσI_pos) hσI_le
      linarith [mul_le_mul_of_nonneg_left hdiv hγ]
  have havg :
      expectedStepErrorSq F γ α β x x_star ≤ ‖x - x_star‖ ^ 2 -
        ((2 * γ * (1 - η) - γ ^ 2) / sigmaMax A ^ 2) * ((1 / (Nat.choose m α : ℝ)) *
          ∑ J ∈ sampleSpace m α, ‖subvector (F x) (greedyBlock (F x) β J)‖ ^ 2) := by
    rw [expectedStepErrorSq_def]
    calc (1 / (Nat.choose m α : ℝ)) * ∑ J ∈ sampleSpace m α,
            ‖rgfbkResidualStep F γ x (greedyBlock (F x) β J) - x_star‖ ^ 2
        ≤ (1 / (Nat.choose m α : ℝ)) * ∑ J ∈ sampleSpace m α, (‖x - x_star‖ ^ 2 -
            (2 * γ * (1 - η) - γ ^ 2) *
              (‖subvector (F x) (greedyBlock (F x) β J)‖ ^ 2 / sigmaMax A ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_le) (by positivity)
      _ = ‖x - x_star‖ ^ 2 - ((2 * γ * (1 - η) - γ ^ 2) / sigmaMax A ^ 2) *
            ((1 / (Nat.choose m α : ℝ)) *
              ∑ J ∈ sampleSpace m α, ‖subvector (F x) (greedyBlock (F x) β J)‖ ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, card_sampleSpace, nsmul_eq_mul]
          have hpull : ∑ J ∈ sampleSpace m α, (2 * γ * (1 - η) - γ ^ 2) *
                (‖subvector (F x) (greedyBlock (F x) β J)‖ ^ 2 / sigmaMax A ^ 2) =
              ((2 * γ * (1 - η) - γ ^ 2) / sigmaMax A ^ 2) *
                ∑ J ∈ sampleSpace m α, ‖subvector (F x) (greedyBlock (F x) β J)‖ ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ ↦ by ring
          rw [hpull, mul_sub, ← mul_assoc, one_div_mul_cancel hchoose_pos.ne', one_mul]; ring
  have hexp := expectation_norm_subvector_greedyBlock_sq_ge (F x) hβpos hβα hαm
  have hnorm_univ : ∀ w : EuclideanSpace ℝ (Fin m), ‖subvector w Finset.univ‖ ^ 2 = ‖w‖ ^ 2 := by
    intro w; rw [norm_subvector_sq_eq, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have htan_full : (1 / (1 + η) ^ 2) * ‖A.toEuclideanLin (x - x_star)‖ ^ 2 ≤ ‖F x‖ ^ 2 := by
    have h := tangentialCone_subvector_diff_sq_ge hF x x_star Finset.univ
    rwa [hx_star, subvector_zero, sub_zero, hnorm_univ (F x),
      blockJacobian_def, rowSubmatrix_toEuclideanLin_apply, hnorm_univ] at h
  have hstretch_full : sigmaMin A ^ 2 * ‖x - x_star‖ ^ 2 ≤ ‖A.toEuclideanLin (x - x_star)‖ ^ 2 :=
    sigmaMin_sq_mul_norm_sq_le_of_rank_eq hn hrank (x - x_star)
  have hFx_ge : (sigmaMin A ^ 2 / (1 + η) ^ 2) * ‖x - x_star‖ ^ 2 ≤ ‖F x‖ ^ 2 := by
    calc (sigmaMin A ^ 2 / (1 + η) ^ 2) * ‖x - x_star‖ ^ 2
        = (1 / (1 + η) ^ 2) * (sigmaMin A ^ 2 * ‖x - x_star‖ ^ 2) := by ring
      _ ≤ (1 / (1 + η) ^ 2) * ‖A.toEuclideanLin (x - x_star)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hstretch_full (by positivity)
      _ ≤ ‖F x‖ ^ 2 := htan_full
  have hexp_ge :
      ((β : ℝ) / (m : ℝ)) * ((sigmaMin A ^ 2 / (1 + η) ^ 2) * ‖x - x_star‖ ^ 2) ≤
        (1 / (Nat.choose m α : ℝ)) *
          ∑ J ∈ sampleSpace m α, ‖subvector (F x) (greedyBlock (F x) β J)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hFx_ge (by positivity)).trans hexp
  have hmul := mul_le_mul_of_nonneg_left hexp_ge (div_nonneg hγ (sq_nonneg (sigmaMax A)))
  have hκ_ident :
      ((2 * γ * (1 - η) - γ ^ 2) / sigmaMax A ^ 2) *
        (((β : ℝ) / (m : ℝ)) * ((sigmaMin A ^ 2 / (1 + η) ^ 2) * ‖x - x_star‖ ^ 2)) =
      ((β : ℝ) / (m : ℝ)) * ((2 * γ * (1 - η) - γ ^ 2) /
        ((1 + η) ^ 2 * matrixCondNum A ^ 2)) * ‖x - x_star‖ ^ 2 := by
    rw [matrixCondNum_def, div_pow]
    have hσmin2_ne : sigmaMin A ^ 2 ≠ 0 := (sq_pos_of_pos hσmin_pos).ne'
    field_simp [hσmin2_ne]
  linarith

/-- Every residual-weighted RGFBK step with $\gamma \in [0, 2(1 - \eta)]$ never increases distance
to $x_*$, so any closed Euclidean ball centered at $x_*$ is invariant under the iteration. -/
theorem rgfbkResidualStep_mem_closedBall
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : 0 ≤ 2 * γ * (1 - η) - γ ^ 2)
    {x x_star : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    {R : ℝ} (hx : x ∈ Metric.closedBall x_star R) (I : Finset (Fin m)) :
    rgfbkResidualStep F γ x I ∈ Metric.closedBall x_star R := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  have hlem := lemma_2_1_residual_weight hF hγ0 hγ x hx_star I
  have hnonneg : 0 ≤ (2 * γ * (1 - η) - γ ^ 2) *
      (‖subvector (F x) I‖ ^ 2 / sigmaMax (blockJacobian F x I) ^ 2) :=
    mul_nonneg hγ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsq : ‖rgfbkResidualStep F γ x I - x_star‖ ^ 2 ≤ ‖x - x_star‖ ^ 2 := by linarith
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hx

/-- **Law of total expectation on an invariant set** (`AML25.tex` Lines 232, 255): if $S$ is
invariant under every random-greedy RGFBK step and a single-step expected contraction holds on $S$,
then at every iteration $k \in \mathbb{N}$ starting from $x_0 \in S$,
$\mathbb{E}[\|x_{k+1} - x_*\|_2^2] \le \rho \mathbb{E}[\|x_k - x_*\|_2^2]$. -/
theorem theorem_2_1_multistep_step_on
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ x ∈ S, ∀ J ∈ sampleSpace m α,
      rgfbkResidualStep F γ x (greedyBlock (F x) β J) ∈ S)
    {ρ : ℝ} (hstep : ∀ x ∈ S, expectedStepErrorSq F γ α β x x_star ≤ ρ * ‖x - x_star‖ ^ 2)
    (k : ℕ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S) :
    expectedIterErrorSq F γ α β x_star (k + 1) x₀ ≤
      ρ * expectedIterErrorSq F γ α β x_star k x₀ := by
  induction k generalizing x₀ with
  | zero => rw [expectedIterErrorSq_one, expectedIterErrorSq_zero]; exact hstep x₀ hx₀
  | succ k ih =>
    calc expectedIterErrorSq F γ α β x_star (k + 2) x₀
        = (1 / (Nat.choose m α : ℝ)) * ∑ J ∈ sampleSpace m α,
            expectedIterErrorSq F γ α β x_star (k + 1)
              (rgfbkResidualStep F γ x₀ (greedyBlock (F x₀) β J)) := by
          rw [expectedIterErrorSq_succ]
      _ ≤ (1 / (Nat.choose m α : ℝ)) * ∑ J ∈ sampleSpace m α, (ρ * expectedIterErrorSq F γ α β
            x_star k (rgfbkResidualStep F γ x₀ (greedyBlock (F x₀) β J))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun J hJ ↦ ih (hS x₀ hx₀ J hJ)) (by positivity)
      _ = ρ * expectedIterErrorSq F γ α β x_star (k + 1) x₀ := by
          rw [← Finset.mul_sum, expectedIterErrorSq_succ]; ring

/-- **Law of total expectation for multi-step RGFBK iterations** (`AML25.tex` Lines 232, 255):
if a single-step expected contraction `expectedStepErrorSq F γ α β x x_star ≤ ρ * ‖x - x_star‖ ^ 2`
holds for all $x \in \mathbb{R}^n$, then at every iteration $k \in \mathbb{N}$,
$\mathbb{E}[\|x_{k+1} - x_*\|_2^2] \le \rho \mathbb{E}[\|x_k - x_*\|_2^2]$. -/
theorem theorem_2_1_multistep_step
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hstep : ∀ x, expectedStepErrorSq F γ α β x x_star ≤ ρ * ‖x - x_star‖ ^ 2)
    (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    expectedIterErrorSq F γ α β x_star (k + 1) x₀ ≤
      ρ * expectedIterErrorSq F γ α β x_star k x₀ :=
  theorem_2_1_multistep_step_on F γ α β x_star Set.univ
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun x _ ↦ hstep x) k (Set.mem_univ x₀)

/-- **Multi-step geometric decay in expectation on an invariant set** (`AML25.tex` Lines 230–233):
for $x_0 \in S$, $\mathbb{E}[\|x_k - x_*\|_2^2] \le \rho^k \|x_0 - x_*\|_2^2$ for all
$k \in \mathbb{N}$. -/
theorem theorem_2_1_multistep_expectation_on
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ x ∈ S, ∀ J ∈ sampleSpace m α,
      rgfbkResidualStep F γ x (greedyBlock (F x) β J) ∈ S)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ x ∈ S, expectedStepErrorSq F γ α β x x_star ≤ ρ * ‖x - x_star‖ ^ 2)
    (k : ℕ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S) :
    expectedIterErrorSq F γ α β x_star k x₀ ≤ ρ ^ k * ‖x₀ - x_star‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc expectedIterErrorSq F γ α β x_star (k + 1) x₀
        ≤ ρ * expectedIterErrorSq F γ α β x_star k x₀ :=
          theorem_2_1_multistep_step_on F γ α β x_star S hS hstep k hx₀
      _ ≤ ρ * (ρ ^ k * ‖x₀ - x_star‖ ^ 2) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (k + 1) * ‖x₀ - x_star‖ ^ 2 := by ring

/-- **Multi-step geometric decay in expectation** (`AML25.tex` Lines 230–233): under a uniform
single-step expected contraction factor $\rho \ge 0$, the $k$-step expected squared error satisfies
$\mathbb{E}[\|x_k - x_*\|_2^2] \le \rho^k \|x_0 - x_*\|_2^2$ for all $k \in \mathbb{N}$. -/
theorem theorem_2_1_multistep_expectation
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ x, expectedStepErrorSq F γ α β x x_star ≤ ρ * ‖x - x_star‖ ^ 2)
    (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    expectedIterErrorSq F γ α β x_star k x₀ ≤ ρ ^ k * ‖x₀ - x_star‖ ^ 2 :=
  theorem_2_1_multistep_expectation_on F γ α β x_star Set.univ
    (fun _ _ _ _ ↦ Set.mem_univ _) hρ (fun x _ ↦ hstep x) k (Set.mem_univ x₀)

end Theorem2_1

/-! ### 5. Remark on the Optimal Relaxation Parameter $\gamma = 1 - \eta$ -/

section OptimalRelaxationRemark

/-- The subtracted convergence rate term
$\frac{2\gamma(1 - \eta) - \gamma^2}{(1 + \eta)^2 \kappa_{\alpha, \beta}^2}$ in Theorem 2.1
(`AML25.tex` Lines 259–262). -/
@[nolint defsWithUnderscore] noncomputable def convergenceRateDrop (η κ_sq γ : ℝ) : ℝ :=
  (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ_sq)

/-- Definitional expansion of `convergenceRateDrop`. -/
theorem convergenceRateDrop_def (η κ_sq γ : ℝ) :
    convergenceRateDrop η κ_sq γ =
      (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ_sq) := by rfl

/-- The upper bound $\rho_k(\kappa_{\alpha, \beta}^2, \gamma) =
1 - \frac{2\gamma(1 - \eta) - \gamma^2}{(1 + \eta)^2 \kappa_{\alpha, \beta}^2}$ on the
per-iteration convergence factor of the RGFBK method (`AML25.tex` Line 259). -/
@[nolint defsWithUnderscore] noncomputable def convergenceRateFactor (η κ_sq γ : ℝ) : ℝ :=
  1 - convergenceRateDrop η κ_sq γ

/-- Definitional expansion of `convergenceRateFactor`. -/
theorem convergenceRateFactor_def (η κ_sq γ : ℝ) :
    convergenceRateFactor η κ_sq γ = 1 - convergenceRateDrop η κ_sq γ := by rfl

/-- For $\eta < 1$, the optimal relaxation parameter $\gamma = 1 - \eta$ lies strictly inside the
admissible interval $(0, 2(1 - \eta))$ (`AML25.tex` Lines 229, 259–261). -/
theorem one_sub_eta_mem_Ioo {η : ℝ} (hη : η < 1) :
    1 - η ∈ Set.Ioo 0 (2 * (1 - η)) := by
  constructor <;> linarith

/-- Evaluating `convergenceRateDrop` at $\gamma = 1 - \eta$ yields
$\frac{1 - 2\eta + \eta^2}{(1 + \eta)^2 \kappa_{\alpha, \beta}^2}$ (`AML25.tex` Line 261). -/
theorem convergenceRateDrop_eq_at_one_sub_eta (η κ_sq : ℝ) :
    convergenceRateDrop η κ_sq (1 - η) =
      (1 - 2 * η + η ^ 2) / ((1 + η) ^ 2 * κ_sq) := by
  rw [convergenceRateDrop_def]
  congr 1
  ring

/-- The relaxation parameter $\gamma = 1 - \eta$ maximizes `convergenceRateDrop η κ_sq γ` over all
$\gamma \in \mathbb{R}$ when $\kappa_{\alpha, \beta}^2 \ge 0$ (`AML25.tex` Lines 260–262). -/
theorem convergenceRateDrop_le_at_one_sub_eta (η : ℝ) {κ_sq : ℝ} (hκ : 0 ≤ κ_sq) (γ : ℝ) :
    convergenceRateDrop η κ_sq γ ≤ convergenceRateDrop η κ_sq (1 - η) := by
  rw [convergenceRateDrop_def, convergenceRateDrop_def]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) hκ)
  have hsq : 0 ≤ (γ - (1 - η)) ^ 2 := sq_nonneg _
  linarith

/-- Consequently, $\gamma = 1 - \eta$ minimizes the convergence factor
$\rho_k(\kappa_{\alpha, \beta}^2, \gamma)$ over all $\gamma \in \mathbb{R}$ when
$\kappa_{\alpha, \beta}^2 \ge 0$ (`AML25.tex` Lines 259–262). -/
theorem convergenceRateFactor_ge_at_one_sub_eta (η : ℝ) {κ_sq : ℝ} (hκ : 0 ≤ κ_sq) (γ : ℝ) :
    convergenceRateFactor η κ_sq (1 - η) ≤ convergenceRateFactor η κ_sq γ := by
  rw [convergenceRateFactor_def, convergenceRateFactor_def]
  linarith [convergenceRateDrop_le_at_one_sub_eta η hκ γ]

/-- When $0 \le \eta$, $\kappa_{\alpha, \beta}^2 \ge 1$, and $\gamma \in (0, 2(1 - \eta))$,
the convergence factor satisfies $\rho_k(\kappa_{\alpha, \beta}^2, \gamma) \in [0, 1)$. -/
theorem convergenceRateFactor_mem_Ico
    {η κ_sq γ : ℝ} (hη0 : 0 ≤ η) (hκ : 1 ≤ κ_sq)
    (hγ : γ ∈ Set.Ioo 0 (2 * (1 - η))) :
    convergenceRateFactor η κ_sq γ ∈ Set.Ico 0 1 := by
  rcases hγ with ⟨hγ_pos, hγ_lt⟩
  have hnum_pos : 0 < 2 * γ * (1 - η) - γ ^ 2 := by
    have hfactor : 2 * γ * (1 - η) - γ ^ 2 = γ * (2 * (1 - η) - γ) := by ring
    rw [hfactor]
    exact mul_pos hγ_pos (by linarith)
  have hnum_le : 2 * γ * (1 - η) - γ ^ 2 ≤ (1 - η) ^ 2 := by
    have hsq : 0 ≤ (γ - (1 - η)) ^ 2 := sq_nonneg _
    linarith
  have hden_pos : 0 < (1 + η) ^ 2 * κ_sq :=
    mul_pos (sq_pos_of_pos (by linarith)) (lt_of_lt_of_le zero_lt_one hκ)
  have hnum_le_den : 2 * γ * (1 - η) - γ ^ 2 ≤ (1 + η) ^ 2 * κ_sq := by
    have h1 : (1 - η) ^ 2 ≤ (1 + η) ^ 2 := by nlinarith
    have h2 : (1 + η) ^ 2 ≤ (1 + η) ^ 2 * κ_sq :=
      le_mul_of_one_le_right (sq_nonneg _) hκ
    linarith
  rw [Set.mem_Ico, convergenceRateFactor_def, convergenceRateDrop_def]
  constructor
  · rw [sub_nonneg, div_le_one hden_pos]
    exact hnum_le_den
  · rw [sub_lt_self_iff]
    exact div_pos hnum_pos hden_pos

/-- **Convergence in expectation to $x_*$ on an invariant set** (`AML25.tex` Line 230): whenever
$S$ is invariant under the RGFBK step and the per-step expected contraction factor on $S$ satisfies
$\rho \in [0, 1)$, then for every $x_0 \in S$, $\mathbb{E}[\|x_k - x_*\|_2^2] \to 0$ as
$k \to \infty$. -/
theorem tendsto_expectedIterErrorSq_zero_on
    {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ x ∈ S, ∀ J ∈ sampleSpace m α,
      rgfbkResidualStep F γ x (greedyBlock (F x) β J) ∈ S)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ x ∈ S, expectedStepErrorSq F γ α β x x_star ≤ ρ * ‖x - x_star‖ ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S) :
    Filter.Tendsto (fun k ↦ expectedIterErrorSq F γ α β x_star k x₀) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun k ↦ expectedIterErrorSq_nonneg F γ α β x_star k x₀)
    (fun k ↦ theorem_2_1_multistep_expectation_on F γ α β x_star S hS hρ0 hstep k hx₀) ?_
  have hpow : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  simpa using hpow.mul_const (‖x₀ - x_star‖ ^ 2)

/-- **Convergence in expectation to $x_*$** (`AML25.tex` Line 230): whenever the uniform
per-step expected contraction factor satisfies $\rho \in [0, 1)$, the expected squared error
$\mathbb{E}[\|x_k - x_*\|_2^2]$ converges to $0$ as $k \to \infty$. -/
theorem tendsto_expectedIterErrorSq_zero
    {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (γ : ℝ) (α β : ℕ) (x_star : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ x, expectedStepErrorSq F γ α β x x_star ≤ ρ * ‖x - x_star‖ ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun k ↦ expectedIterErrorSq F γ α β x_star k x₀) Filter.atTop (nhds 0) :=
  tendsto_expectedIterErrorSq_zero_on F γ α β x_star Set.univ
    (fun _ _ _ _ ↦ Set.mem_univ _) hρ0 hρ1 (fun x _ ↦ hstep x) (Set.mem_univ x₀)

private lemma mem_ker_blockJacobian_of_mem_ker
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m))
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ LinearMap.ker (blockJacobian F x₁ I).toEuclideanLin) :
    v ∈ LinearMap.ker (blockJacobian F x₂ I).toEuclideanLin := by
  rw [LinearMap.mem_ker] at hv ⊢
  have hF_const : ∀ t : ℝ, subvector (F (x₁ - t • v)) I = subvector (F x₁) I := by
    intro t; ext i
    have hcomp := hF.component_le_eta i.1 x₁ (x₁ - t • v)
    have hfderiv : fderiv ℝ F x₁ (x₁ - (x₁ - t • v)) i.1 = 0 := by
      have hi0 : fderiv ℝ F x₁ v i.1 = 0 := by
        simpa [blockJacobian_toEuclideanLin_apply] using
          congrArg (fun w : EuclideanSpace ℝ I ↦ w i) hv
      rw [show x₁ - (x₁ - t • v) = t • v by abel, map_smul, PiLp.smul_apply, smul_eq_mul, hi0,
        mul_zero]
    rw [hfderiv, sub_zero] at hcomp
    have hlt := hF.eta_lt_half
    have hzero : |F x₁ i.1 - F (x₁ - t • v) i.1| = 0 := by
      nlinarith [abs_nonneg (F x₁ i.1 - F (x₁ - t • v) i.1)]
    rw [subvector_apply, subvector_apply]
    exact (sub_eq_zero.mp (abs_eq_zero.mp hzero)).symm
  by_contra hne
  set w := (blockJacobian F x₂ I).toEuclideanLin v
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hne
  set C : ℝ := (1 + η) * ‖subvector (F x₂) I - subvector (F x₁) I‖
  set b : EuclideanSpace ℝ I := (blockJacobian F x₂ I).toEuclideanLin (x₂ - x₁)
  set t : ℝ := (C + ‖b‖ + 1) / ‖w‖
  have h1η_pos : 0 < 1 + η := by linarith [hF.eta_nonneg]
  have htan := tangentialCone_subvector_diff_sq_ge hF x₂ (x₁ - t • v) I
  have hlin : (blockJacobian F x₂ I).toEuclideanLin (x₂ - (x₁ - t • v)) = b + t • w := by
    rw [show x₂ - (x₁ - t • v) = (x₂ - x₁) + t • v by abel, map_add, map_smul]
  rw [hF_const t, hlin, one_div_mul_eq_div, div_le_iff₀ (pow_pos h1η_pos 2), mul_comm] at htan
  have hle_norm : ‖b + t • w‖ ≤ C := by
    have hsq : ‖b + t • w‖ ^ 2 ≤ C ^ 2 := by
      have hC : C ^ 2 = (1 + η) ^ 2 * ‖subvector (F x₂) I - subvector (F x₁) I‖ ^ 2 := by
        dsimp [C]; ring
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1η_pos.le (norm_nonneg _))).mp hsq
  have ht_pos : 0 ≤ t := by have hC0 : 0 ≤ C := mul_nonneg h1η_pos.le (norm_nonneg _); positivity
  have hrev : t * ‖w‖ - ‖b‖ ≤ ‖b + t • w‖ := by
    have h1 := norm_sub_le (b + t • w) b
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos] at h1
    linarith
  have htw : t * ‖w‖ = C + ‖b‖ + 1 := div_mul_cancel₀ _ hw_pos.ne'
  linarith

/-- Under `LocalTangentialCone`, the kernel of any block Jacobian $F'_I(x)$ is independent of
$x \in \mathbb{R}^n$. -/
theorem ker_blockJacobian_eq_of_localTangentialCone
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    LinearMap.ker (blockJacobian F x₁ I).toEuclideanLin =
      LinearMap.ker (blockJacobian F x₂ I).toEuclideanLin :=
  le_antisymm (fun _ hv ↦ mem_ker_blockJacobian_of_mem_ker hF x₁ x₂ I hv)
    (fun _ hv ↦ mem_ker_blockJacobian_of_mem_ker hF x₂ x₁ I hv)

private lemma rank_eq_of_ker_toEuclideanLin_eq
    {I₁ I₂ : Type*} [Finite I₁] [Finite I₂] {n : ℕ}
    {A : Matrix I₁ (Fin n) ℝ} {B : Matrix I₂ (Fin n) ℝ}
    (hker : LinearMap.ker A.toEuclideanLin = LinearMap.ker B.toEuclideanLin) :
    A.rank = B.rank := by
  let _ := Fintype.ofFinite I₁
  let _ := Fintype.ofFinite I₂
  have hrA := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  have hrB := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
  rw [hker] at hrA
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  omega

/-- Under `LocalTangentialCone`, the rank of any block Jacobian $F'_I(x)$ is constant in
$x \in \mathbb{R}^n$. -/
theorem rank_blockJacobian_eq_of_localTangentialCone
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    (blockJacobian F x₁ I).rank = (blockJacobian F x₂ I).rank :=
  rank_eq_of_ker_toEuclideanLin_eq (ker_blockJacobian_eq_of_localTangentialCone hF x₁ x₂ I)

/-- Under `StandingAssumptions` with $x_* \in D$, the full Jacobian $F'(x)$ has full column rank
$n$ everywhere on $\mathbb{R}^n$. -/
theorem rank_jacobianMatrix_eq_n_of_standingAssumptions
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {η_vec : Fin m → ℝ} {η ε : ℝ}
    (hAssump : StandingAssumptions F D η_vec η ε)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star_mem : x_star ∈ D)
    (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix F x).rank = n := by
  have hker_univ : ∀ y : EuclideanSpace ℝ (Fin n),
      LinearMap.ker (jacobianMatrix F y).toEuclideanLin =
        LinearMap.ker (blockJacobian F y Finset.univ).toEuclideanLin := by
    intro y; ext v
    simp only [LinearMap.mem_ker, blockJacobian_toEuclideanLin_apply, jacobianMatrix_toEuclideanLin]
    exact ⟨fun hv ↦ by
      ext i
      simpa [subvector_apply] using congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i.1) hv,
      fun hv ↦ by
      ext i
      simpa [subvector_apply] using congrArg
        (fun w : EuclideanSpace ℝ (Finset.univ : Finset (Fin m)) ↦ w ⟨i, Finset.mem_univ i⟩) hv⟩
  have hr_eq : (jacobianMatrix F x).rank = (jacobianMatrix F x_star).rank := by
    refine rank_eq_of_ker_toEuclideanLin_eq ?_
    rw [hker_univ x, hker_univ x_star]
    exact ker_blockJacobian_eq_of_localTangentialCone hAssump.1 x x_star Finset.univ
  exact hr_eq.trans (hAssump.2.2.2.2.2 x_star hx_star_mem)

private lemma spectralNorm_jacobianMatrix_sub_eq
    {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin n)) :
    Matrix.spectralNorm (jacobianMatrix F x - jacobianMatrix F y) =
      ‖fderiv ℝ F x - fderiv ℝ F y‖ := by
  rw [Matrix.spectralNorm_def]; congr 1; ext v; simp [map_sub]

private lemma spectralNorm_blockJacobian_sub_le
    {m n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin m)) :
    Matrix.spectralNorm (blockJacobian F x I - blockJacobian F y I) ≤
      ‖fderiv ℝ F x - fderiv ℝ F y‖ := by
  have hsub : blockJacobian F x I - blockJacobian F y I =
      rowSubmatrix (jacobianMatrix F x - jacobianMatrix F y) I := by
    ext i j; simp [blockJacobian_def, rowSubmatrix_apply]
  rw [hsub, ← sigmaMax_def]
  exact (sigmaMax_rowSubmatrix_le (jacobianMatrix F x - jacobianMatrix F y) I).trans_eq
    (by rw [sigmaMax_def]; exact spectralNorm_jacobianMatrix_sub_eq F x y)

private lemma continuous_condNum_of_lipschitz
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hC1 : ContDiff ℝ 1 F) (hn : 1 ≤ n)
    {I : Type*} [Fintype I] (M : EuclideanSpace ℝ (Fin n) → Matrix I (Fin n) ℝ)
    (hdiff : ∀ x y, Matrix.spectralNorm (M x - M y) ≤ ‖fderiv ℝ F x - fderiv ℝ F y‖)
    (hrank : ∀ x, (M x).rank = n) :
    Continuous (fun x ↦ matrixCondNum (M x)) := by
  have hcont_sv : ∀ k : ℕ, Continuous (fun x ↦ (M x).singularValue k) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ :=
      Metric.continuousAt_iff.mp ((hC1.continuous_fderiv (by norm_num)).continuousAt (x := x)) ε hε
    refine ⟨δ, hδpos, fun {y} hy ↦ ?_⟩
    have hd : ‖fderiv ℝ F y - fderiv ℝ F x‖ < ε := by simpa [dist_eq_norm] using hδ hy
    exact ((Matrix.abs_singularValue_sub_le (M y) (M x) k).trans (hdiff y x)).trans_lt hd
  have hσmax : Continuous (fun x ↦ sigmaMax (M x)) := by
    simpa only [sigmaMax_eq_singularValue_zero] using hcont_sv 0
  have hσmin : Continuous (fun x ↦ sigmaMin (M x)) := by
    have hfun : (fun x ↦ sigmaMin (M x)) = (fun x ↦ (M x).singularValue (n - 1)) := by
      ext x; rw [sigmaMin_def, hrank x]
    rw [hfun]; exact hcont_sv (n - 1)
  have hfun : (fun x ↦ matrixCondNum (M x)) = fun x ↦ sigmaMax (M x) / sigmaMin (M x) := by
    ext x; rw [matrixCondNum_def]
  rw [hfun]
  exact hσmax.div hσmin fun x ↦ (sigmaMin_pos_of_rank_pos (by rw [hrank x]; omega)).ne'

private lemma exists_uniform_condNum_bound_closedBall
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {η_vec : Fin m → ℝ} {η ε : ℝ}
    (hAssump : StandingAssumptions F D η_vec η ε)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star_mem : x_star ∈ D)
    (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    ∃ κ_bar : ℝ, 1 ≤ κ_bar ∧
      ∀ x ∈ Metric.closedBall x_star R, matrixCondNum (jacobianMatrix F x) ≤ κ_bar := by
  have hcont : Continuous (fun x ↦ matrixCondNum (jacobianMatrix F x)) :=
    continuous_condNum_of_lipschitz hAssump.2.2.1 hn (jacobianMatrix F)
      (fun x y ↦ (spectralNorm_jacobianMatrix_sub_eq F x y).le)
      (rank_jacobianMatrix_eq_n_of_standingAssumptions hAssump hx_star_mem)
  obtain ⟨x_max, -, hmax⟩ := (isCompact_closedBall x_star R).exists_isMaxOn
    ⟨x_star, Metric.mem_closedBall_self hR⟩ hcont.continuousOn
  exact ⟨max 1 (matrixCondNum (jacobianMatrix F x_max)), le_max_left _ _,
    fun x hx ↦ (hmax hx).trans (le_max_right _ _)⟩

private lemma exists_uniform_stochasticGreedyCondNum_bound_closedBall
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    (hC1 : ContDiff ℝ 1 F) (hn : 1 ≤ n) {α β : ℕ} (hαm : α ≤ m)
    (x_star : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (hfull : ∀ x ∈ Metric.closedBall x_star R,
      ∀ I ∈ greedyRealizations (F x) α β, (blockJacobian F x I).rank = n) :
    ∃ κ_bar : ℝ, 1 ≤ κ_bar ∧
      ∀ x ∈ Metric.closedBall x_star R,
        stochasticGreedyCondNum (jacobianMatrix F x) (F x) α β ≤ κ_bar := by
  classical
  let S := Metric.closedBall x_star R
  have hS_ne : S.Nonempty := ⟨x_star, Metric.mem_closedBall_self hR⟩
  let 𝒥 : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun I ↦ ∃ x ∈ S, I ∈ greedyRealizations (F x) α β)
  have h𝒥_ne : 𝒥.Nonempty := by
    obtain ⟨I₀, hI₀⟩ := greedyRealizations_nonempty (F x_star) (β := β) hαm
    exact ⟨I₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, x_star, Metric.mem_closedBall_self hR, hI₀⟩⟩
  have hblock_bnd : ∀ I ∈ 𝒥, ∃ κ_I : ℝ, ∀ x ∈ S, matrixCondNum (blockJacobian F x I) ≤ κ_I := by
    intro I hI
    obtain ⟨x_I, hx_I, hI_mem⟩ := (Finset.mem_filter.mp hI).2
    have hrank_I : ∀ y, (blockJacobian F y I).rank = n := fun y ↦
      (rank_blockJacobian_eq_of_localTangentialCone hF y x_I I).trans (hfull x_I hx_I I hI_mem)
    have hcont := continuous_condNum_of_lipschitz hC1 hn (fun x ↦ blockJacobian F x I)
      (fun x y ↦ spectralNorm_blockJacobian_sub_le F x y I) hrank_I
    obtain ⟨x_max, -, hmax⟩ := (isCompact_closedBall x_star R).exists_isMaxOn
      hS_ne hcont.continuousOn
    exact ⟨matrixCondNum (blockJacobian F x_max I), fun x hx ↦ hmax hx⟩
  choose κ_I hκ_I using fun I (hI : I ∈ 𝒥) ↦ hblock_bnd I hI
  let κ_bar : ℝ := max 1 (𝒥.attach.sup' (Finset.attach_nonempty_iff.mpr h𝒥_ne)
    fun I ↦ κ_I I.1 I.2)
  refine ⟨κ_bar, le_max_left _ _, fun x hx ↦ ?_⟩
  rw [stochasticGreedyCondNum_eq_sup' (jacobianMatrix F x) (F x) hαm]
  refine Finset.sup'_le _ _ fun I hI ↦ ?_
  have hI𝒥 : I ∈ 𝒥 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hI⟩
  have hsup : κ_I I hI𝒥 ≤ 𝒥.attach.sup' (Finset.attach_nonempty_iff.mpr h𝒥_ne)
      fun K ↦ κ_I K.1 K.2 :=
    Finset.le_sup' (fun K : {K // K ∈ 𝒥} ↦ κ_I K.1 K.2) (Finset.mem_attach 𝒥 ⟨I, hI𝒥⟩)
  rw [← blockJacobian_def]
  exact ((hκ_I I hI𝒥 x hx).trans hsup).trans (le_max_right _ _)

private lemma converges_in_expectation_of_closedBall_step
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ} (hF : LocalTangentialCone F η_vec η)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγq : 0 ≤ 2 * γ * (1 - η) - γ ^ 2)
    {x_star x₀ : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    (α β : ℕ) {ρ : ℝ} (hρ_mem : ρ ∈ Set.Ico 0 1)
    (hstep : ∀ x ∈ Metric.closedBall x_star ‖x₀ - x_star‖,
      expectedStepErrorSq F γ α β x x_star ≤ ρ * ‖x - x_star‖ ^ 2) :
    ρ ∈ Set.Ico 0 1 ∧
      (∀ k, expectedIterErrorSq F γ α β x_star (k + 1) x₀ ≤
        ρ * expectedIterErrorSq F γ α β x_star k x₀) ∧
      (∀ k, expectedIterErrorSq F γ α β x_star k x₀ ≤ ρ ^ k * ‖x₀ - x_star‖ ^ 2) ∧
      Filter.Tendsto (fun k ↦ expectedIterErrorSq F γ α β x_star k x₀) Filter.atTop (nhds 0) := by
  set S := Metric.closedBall x_star ‖x₀ - x_star‖
  have hS : ∀ x ∈ S, ∀ J ∈ sampleSpace m α,
      rgfbkResidualStep F γ x (greedyBlock (F x) β J) ∈ S :=
    fun x hx J _ ↦ rgfbkResidualStep_mem_closedBall hF hγ0 hγq hx_star hx _
  have hx₀ : x₀ ∈ S := by rw [Metric.mem_closedBall, dist_eq_norm]
  exact ⟨hρ_mem,
    fun k ↦ theorem_2_1_multistep_step_on F γ α β x_star S hS hstep k hx₀,
    fun k ↦ theorem_2_1_multistep_expectation_on F γ α β x_star S hS hρ_mem.1 hstep k hx₀,
    tendsto_expectedIterErrorSq_zero_on F γ α β x_star S hS hρ_mem.1 hρ_mem.2 hstep hx₀⟩

/-- **Explicit-rate Theorem 2.1 under Assumption 2.1**: if $F$ satisfies
`StandingAssumptions F D η_vec η ε` on a closed set $D \subseteq \mathbb{R}^n$, $x_* \in D$
with $F(x_*) = 0$, $n \ge 1$, $1 \le \beta \le \alpha \le m$, $\gamma \in (0, 2(1 - \eta))$, and
$\kappa(F'(x)) \le \bar{\kappa}$ on the invariant closed ball $\overline{B}(x_*, \|x_0 - x_*\|_2)$
(with $1 \le \bar{\kappa}$), then with
$\rho = 1 - \frac{\beta}{m} \cdot \frac{2\gamma(1 - \eta) - \gamma^2}{(1 + \eta)^2 \bar{\kappa}^2}
\in [0, 1)$, the RGFBK sequence satisfies
$\mathbb{E}[\|x_{k+1} - x_*\|_2^2] \le \rho \mathbb{E}[\|x_k - x_*\|_2^2]$,
$\mathbb{E}[\|x_k - x_*\|_2^2] \le \rho^k \|x_0 - x_*\|_2^2$, and
$\lim_{k \to \infty} \mathbb{E}[\|x_k - x_*\|_2^2] = 0$. -/
theorem theorem_2_1_converges_in_expectation_of_standingAssumptions
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {η_vec : Fin m → ℝ} {η ε κ_bar : ℝ}
    (hAssump : StandingAssumptions F D η_vec η ε)
    {x_star x₀ : EuclideanSpace ℝ (Fin n)} (hx_star_mem : x_star ∈ D) (hx_star : F x_star = 0)
    (hn : 1 ≤ n) {α β : ℕ} (hβpos : 1 ≤ β) (hβα : β ≤ α) (hαm : α ≤ m)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * (1 - η))) (hκ1 : 1 ≤ κ_bar)
    (hκ_bound : ∀ x ∈ Metric.closedBall x_star ‖x₀ - x_star‖,
      matrixCondNum (jacobianMatrix F x) ≤ κ_bar) :
    let ρ := 1 - ((β : ℝ) / (m : ℝ)) *
      ((2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ_bar ^ 2))
    ρ ∈ Set.Ico 0 1 ∧
      (∀ k, expectedIterErrorSq F γ α β x_star (k + 1) x₀ ≤
        ρ * expectedIterErrorSq F γ α β x_star k x₀) ∧
      (∀ k, expectedIterErrorSq F γ α β x_star k x₀ ≤ ρ ^ k * ‖x₀ - x_star‖ ^ 2) ∧
      Filter.Tendsto (fun k ↦ expectedIterErrorSq F γ α β x_star k x₀) Filter.atTop (nhds 0) := by
  intro ρ
  have hF := hAssump.1
  have hγq_pos : 0 < 2 * γ * (1 - η) - γ ^ 2 := by
    rw [show 2 * γ * (1 - η) - γ ^ 2 = γ * (2 * (1 - η) - γ) by ring]
    exact mul_pos hγ.1 (by linarith [hγ.2])
  have hm_pos : (0 : ℝ) < m :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hβpos (le_trans hβα hαm)))
  have hβm_pos : 0 < (β : ℝ) / (m : ℝ) :=
    div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hβpos)) hm_pos
  have hβm_le_one : (β : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]; exact_mod_cast le_trans hβα hαm
  have h1η_pos : 0 < (1 + η) ^ 2 := sq_pos_of_pos (by linarith [hF.eta_nonneg])
  have hκ_sq_ge : 1 ≤ κ_bar ^ 2 := by nlinarith
  have hdrop_le_one : (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ_bar ^ 2) ≤ 1 := by
    have h0 := (convergenceRateFactor_mem_Ico hF.eta_nonneg hκ_sq_ge hγ).1
    rw [convergenceRateFactor_def, convergenceRateDrop_def] at h0; linarith
  have hdrop_pos : 0 < (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ_bar ^ 2) :=
    div_pos hγq_pos (mul_pos h1η_pos (lt_of_lt_of_le zero_lt_one hκ_sq_ge))
  have hρ_mem : ρ ∈ Set.Ico 0 1 := ⟨by nlinarith, by
    have hprod : 0 < ((β : ℝ) / (m : ℝ)) *
        ((2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ_bar ^ 2)) := mul_pos hβm_pos hdrop_pos
    linarith⟩
  refine converges_in_expectation_of_closedBall_step hF hγ.1.le hγq_pos.le hx_star α β hρ_mem
    fun x hx ↦ ?_
  have hrank : (jacobianMatrix F x).rank = n :=
    rank_jacobianMatrix_eq_n_of_standingAssumptions hAssump hx_star_mem x
  have hsub := theorem_2_1_random_greedy_subsampling hF hγ.1.le hγq_pos.le x hx_star hn hrank
    hβpos hβα hαm
  have hκx_pos : 0 < matrixCondNum (jacobianMatrix F x) :=
    lt_of_lt_of_le zero_lt_one (one_le_matrixCondNum (by rw [hrank]; omega))
  have hdiv_le :
      (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ_bar ^ 2) ≤
      (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * matrixCondNum (jacobianMatrix F x) ^ 2) :=
    div_le_div_of_nonneg_left hγq_pos.le (mul_pos h1η_pos (sq_pos_of_pos hκx_pos))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκx_pos.le (hκ_bound x hx) 2) h1η_pos.le)
  have hcoef :
      1 - ((β : ℝ) / (m : ℝ)) *
        ((2 * γ * (1 - η) - γ ^ 2) /
          ((1 + η) ^ 2 * matrixCondNum (jacobianMatrix F x) ^ 2)) ≤ ρ := by
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hβm_pos.le
    dsimp only [ρ]; linarith
  exact hsub.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

/-- **Theorem 2.1 under Assumption 2.1 alone (without extra ball or condition-number hypotheses)**
(`AML25.tex` Lines 228–256): if $F$ satisfies `StandingAssumptions F D η_vec η ε`, $x_* \in D$
with $F(x_*) = 0$, $n \ge 1$, $1 \le \beta \le \alpha \le m$, and $\gamma \in (0, 2(1 - \eta))$,
then for every initial point $x_0 \in \mathbb{R}^n$ there exists $\rho \in [0, 1)$ giving
geometric decay and convergence in expectation to $x_*$. -/
theorem theorem_2_1_converges_in_expectation
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {η_vec : Fin m → ℝ} {η ε : ℝ}
    (hAssump : StandingAssumptions F D η_vec η ε)
    {x_star x₀ : EuclideanSpace ℝ (Fin n)} (hx_star_mem : x_star ∈ D) (hx_star : F x_star = 0)
    (hn : 1 ≤ n) {α β : ℕ} (hβpos : 1 ≤ β) (hβα : β ≤ α) (hαm : α ≤ m)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * (1 - η))) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      (∀ k, expectedIterErrorSq F γ α β x_star (k + 1) x₀ ≤
        ρ * expectedIterErrorSq F γ α β x_star k x₀) ∧
      (∀ k, expectedIterErrorSq F γ α β x_star k x₀ ≤ ρ ^ k * ‖x₀ - x_star‖ ^ 2) ∧
      Filter.Tendsto (fun k ↦ expectedIterErrorSq F γ α β x_star k x₀) Filter.atTop (nhds 0) := by
  obtain ⟨κ_bar, hκ1, hκ_bound⟩ :=
    exists_uniform_condNum_bound_closedBall hAssump hx_star_mem hn (norm_nonneg (x₀ - x_star))
  exact ⟨_, theorem_2_1_converges_in_expectation_of_standingAssumptions hAssump hx_star_mem
    hx_star hn hβpos hβα hαm hγ hκ1 hκ_bound⟩

/-- **Explicit-rate Theorem 2.1 in the full-column-rank block regime**: if $F$ satisfies
`LocalTangentialCone F η_vec η`, $F(x_*) = 0$, $n \ge 1$, $\alpha \le m$,
$\gamma \in (0, 2(1 - \eta))$, every realized block Jacobian $F'_I(x)$ on
$\overline{B}(x_*, \|x_0 - x_*\|_2)$ has full column rank $n$, and
$\kappa_{\alpha, \beta}(F'(x)) \le \bar{\kappa}$ on $\overline{B}(x_*, \|x_0 - x_*\|_2)$
(with $1 \le \bar{\kappa}$), then with
$\rho = \mathrm{convergenceRateFactor}\ \eta\ (\bar{\kappa}^2)\ \gamma \in [0, 1)$, the
RGFBK sequence decays geometrically at rate $\rho$ and converges to $x_*$ in expectation. -/
theorem theorem_2_1_converges_in_expectation_block_fullRank
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η κ_bar : ℝ} (hF : LocalTangentialCone F η_vec η)
    {x_star x₀ : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    (hn : 1 ≤ n) {α β : ℕ} (hαm : α ≤ m)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * (1 - η)))
    (hfull : ∀ x ∈ Metric.closedBall x_star ‖x₀ - x_star‖,
      ∀ I ∈ greedyRealizations (F x) α β, (blockJacobian F x I).rank = n)
    (hκ1 : 1 ≤ κ_bar)
    (hκ_bound : ∀ x ∈ Metric.closedBall x_star ‖x₀ - x_star‖,
      stochasticGreedyCondNum (jacobianMatrix F x) (F x) α β ≤ κ_bar) :
    let ρ := convergenceRateFactor η (κ_bar ^ 2) γ
    ρ ∈ Set.Ico 0 1 ∧
      (∀ k, expectedIterErrorSq F γ α β x_star (k + 1) x₀ ≤
        ρ * expectedIterErrorSq F γ α β x_star k x₀) ∧
      (∀ k, expectedIterErrorSq F γ α β x_star k x₀ ≤ ρ ^ k * ‖x₀ - x_star‖ ^ 2) ∧
      Filter.Tendsto (fun k ↦ expectedIterErrorSq F γ α β x_star k x₀) Filter.atTop (nhds 0) := by
  intro ρ
  have hγq_pos : 0 < 2 * γ * (1 - η) - γ ^ 2 := by
    rw [show 2 * γ * (1 - η) - γ ^ 2 = γ * (2 * (1 - η) - γ) by ring]
    exact mul_pos hγ.1 (by linarith [hγ.2])
  have h1η_pos : 0 < (1 + η) ^ 2 := sq_pos_of_pos (by linarith [hF.eta_nonneg])
  have hρ_mem : ρ ∈ Set.Ico 0 1 := convergenceRateFactor_mem_Ico hF.eta_nonneg (by nlinarith) hγ
  refine converges_in_expectation_of_closedBall_step hF hγ.1.le hγq_pos.le hx_star α β hρ_mem
    fun x hx ↦ ?_
  have hcond := theorem_2_1_conditional_block_fullRank hF hγ.1.le hγq_pos.le x hx_star hn hαm
    (hfull x hx)
  obtain ⟨I₀, hI₀⟩ := greedyRealizations_nonempty (F x) (β := β) hαm
  have hκI_ge : 1 ≤ matrixCondNum (blockJacobian F x I₀) :=
    one_le_matrixCondNum (by rw [hfull x hx I₀ hI₀]; omega)
  have hκx_pos : 0 < stochasticGreedyCondNum (jacobianMatrix F x) (F x) α β := by
    have hle : matrixCondNum (blockJacobian F x I₀) ≤
        stochasticGreedyCondNum (jacobianMatrix F x) (F x) α β := by
      rw [blockJacobian_def]
      exact matrixCondNum_le_stochasticGreedyCondNum (jacobianMatrix F x) (F x) hI₀
    linarith
  have hdiv_le :
      (2 * γ * (1 - η) - γ ^ 2) / ((1 + η) ^ 2 * κ_bar ^ 2) ≤
      (2 * γ * (1 - η) - γ ^ 2) /
        ((1 + η) ^ 2 * stochasticGreedyCondNum (jacobianMatrix F x) (F x) α β ^ 2) :=
    div_le_div_of_nonneg_left hγq_pos.le (mul_pos h1η_pos (sq_pos_of_pos hκx_pos))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκx_pos.le (hκ_bound x hx) 2) h1η_pos.le)
  have hcoef :
      1 - (2 * γ * (1 - η) - γ ^ 2) /
        ((1 + η) ^ 2 * stochasticGreedyCondNum (jacobianMatrix F x) (F x) α β ^ 2) ≤ ρ := by
    dsimp only [ρ]; rw [convergenceRateFactor_def, convergenceRateDrop_def]; linarith
  exact hcond.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

/-- **Theorem 2.1 in the full-column-rank block regime (without an explicit $\bar{\kappa}$
hypothesis)**: for $C^1$ $F$ satisfying `LocalTangentialCone`, $F(x_*) = 0$, $n \ge 1$,
$\alpha \le m$, $\gamma \in (0, 2(1 - \eta))$, and full column rank of every realized block
Jacobian on $\overline{B}(x_*, \|x_0 - x_*\|_2)$, there exists $\rho \in [0, 1)$ giving
geometric decay and convergence in expectation to $x_*$. -/
theorem theorem_2_1_converges_in_expectation_block_fullRank_exists
    {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {η_vec : Fin m → ℝ} {η : ℝ}
    (hF : LocalTangentialCone F η_vec η) (hC1 : ContDiff ℝ 1 F)
    {x_star x₀ : EuclideanSpace ℝ (Fin n)} (hx_star : F x_star = 0)
    (hn : 1 ≤ n) {α β : ℕ} (hαm : α ≤ m)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * (1 - η)))
    (hfull : ∀ x ∈ Metric.closedBall x_star ‖x₀ - x_star‖,
      ∀ I ∈ greedyRealizations (F x) α β, (blockJacobian F x I).rank = n) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      (∀ k, expectedIterErrorSq F γ α β x_star (k + 1) x₀ ≤
        ρ * expectedIterErrorSq F γ α β x_star k x₀) ∧
      (∀ k, expectedIterErrorSq F γ α β x_star k x₀ ≤ ρ ^ k * ‖x₀ - x_star‖ ^ 2) ∧
      Filter.Tendsto (fun k ↦ expectedIterErrorSq F γ α β x_star k x₀) Filter.atTop (nhds 0) := by
  obtain ⟨κ_bar, hκ1, hκ_bound⟩ := exists_uniform_stochasticGreedyCondNum_bound_closedBall hF hC1
    hn hαm x_star (norm_nonneg (x₀ - x_star)) hfull
  exact ⟨_, theorem_2_1_converges_in_expectation_block_fullRank hF hx_star hn hαm hγ hfull
    hκ1 hκ_bound⟩

end OptimalRelaxationRemark

end Papers.arxiv_2508_09596
