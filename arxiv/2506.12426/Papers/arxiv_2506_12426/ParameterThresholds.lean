module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Ghergu, Nikos I. Kavallaris,
   Yasuhito Miyamoto, "The Gierer-Meinhardt system in the entire space with non-local
   proliferation rates", arXiv:2506.12426, https://arxiv.org/abs/2506.12426, DOI:
   https://doi.org/10.1016/j.jde.2025.113559. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_12426.Defs

/-!
# Parameter Thresholds and Invariant-Box Constants (`arXiv:2506.12426v1`, Section 4)

This module formalizes the algebraic invariant-box relations `\eqref{d1}`–`\eqref{d4}` (together
with the reaction-term upper bound `\eqref{dd}`) from Lemma 4.1 (`\label{lconst1}`) and the
explicit power-law box constants `\eqref{d5}`–`\eqref{d7}` and mortality-threshold existence
result of Lemma 4.2 (`\label{lconst2}`) in Section 4 of `arXiv:2506.12426v1`, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.12426».IsInvariantBoxConstants`: the coupled positivity, strict ordering,
  and algebraic balance relations `\eqref{d1}`–`\eqref{d4}` governing invariant profile boxes for
  the decoupled Gierer-Meinhardt operator.
* `Papers.«arxiv-2506.12426».boxLowerU`, `Papers.«arxiv-2506.12426».boxLowerV`,
  `Papers.«arxiv-2506.12426».boxUpperU`, `Papers.«arxiv-2506.12426».boxUpperV`: the explicit
  box-endpoint functions $(d_1, d_2, D_1, D_2)$ in `\eqref{d1}` and `\eqref{d5}`–`\eqref{d7}`,
  together with both their recursive balance identities and closed-form power expansions
  (`boxLowerV_eq_rpow`, `boxUpperU_eq_rpow`, `boxUpperV_eq_rpow`).
* `Papers.«arxiv-2506.12426».boxUpperU_div_boxLowerU_rpow`: the activator ratio identity
  $(D_1 / d_1)^{m / \sigma} = K (\lambda^t / \mu)$ linking the box ratio directly to the
  mortality curve $\lambda^t \ge c \mu$ in `\eqref{lm}`.
* `Papers.«arxiv-2506.12426».exists_mortality_thresholds_invariantBox` and
  `Papers.«arxiv-2506.12426».exists_mortality_thresholds_invariantBox_and_gt`: existence of
  positive mortality-curve thresholds $c, C > 0$ such that for all $(\lambda, \mu)$ satisfying
  $\lambda > 0$, $\mu \ge C$, and $\lambda^{p(s+1)/q - m} \ge c \mu$, the explicit functions
  $(d_1, D_1, d_2, D_2)(\lambda, \mu)$ satisfy `IsInvariantBoxConstants` (and simultaneously
  exceed any prescribed lower thresholds $(\lambda_0, \mu_0)$).
* `Papers.«arxiv-2506.12426».not_exists_lambda_independent_invariantBox` and
  `Papers.«arxiv-2506.12426».exists_admissible_params_not_exists_lambda_independent_invariantBox`:
  refutation of the literal $(\lambda, \mu)$-independent quantifier order in Lemma 4.2.

## Source correspondence and errata note

* Section 4, Lemma 4.1 (`\label{lconst1}`, `\eqref{d1}`–`\eqref{d4}`, `\eqref{dd}`):
  `IsInvariantBoxConstants`, `IsInvariantBoxConstants.upper_u_reaction_add_le`.
* Section 4, Lemma 4.2 (`\label{lconst2}`, `\eqref{d5}`–`\eqref{d7}`, `\eqref{lm}`):
  In `arXiv:2506.12426v1` lines 850–853, Lemma 4.2 writes *"there exist $D_1 > d_1 > 0$ and
  $D_2 > d_2 > 0$ depending on $\alpha, c_1, c_2, C_1, C_2$ such that for all $\lambda, \mu$
  satisfying `\eqref{lm}`, conditions `\eqref{d1}`–`\eqref{d4}` hold."* Taken literally, fixed
  constants $(d_1, D_1, d_2, D_2)$ independent of $(\lambda, \mu)$ cannot satisfy
  $d_1 = \alpha / (2 \lambda)$ across the unbounded mortality region `\eqref{lm}`
  (`not_exists_lambda_independent_invariantBox`), and `\eqref{d2}_2` ($\frac{\lambda}{4} D_1 \ge
  \beta$) also depends on $\beta$. As the paper's own proof lines 855–868 make explicit,
  $(d_1, d_2, D_1, D_2)$ are defined as functions of $(\lambda, \mu)$ via `\eqref{d1}` and
  `\eqref{d5}`–`\eqref{d7}`, while the mortality-curve constants $c, C > 0$ in `\eqref{lm}` are
  chosen in terms of $(\alpha, \beta, c_1, C_1, c_2, C_2, p, q, m, s)$ so that for each fixed
  admissible pair $(\lambda, \mu)$, those four positive numbers satisfy $0 < d_1 < D_1$,
  $0 < d_2 < D_2$, and `\eqref{d1}`–`\eqref{d4}` (`exists_mortality_thresholds_invariantBox`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12426

/-! ### 1. Algebraic invariant-box predicate -/

/-- Coupled positivity, strict ordering, and algebraic balance conditions for the invariant
profile-box constants $(d_1, D_1, d_2, D_2)$ associated with convolution constants
$0 < c_1 < C_1$, $0 < c_2 < C_2$, source bounds $(\alpha, \beta)$, reaction exponents
$(p, q, m, s)$, and mortality rates $(\lambda, \mu)$. -/
def IsInvariantBoxConstants (α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ < C₁ ∧ 0 < c₂ ∧ c₂ < C₂ ∧
    0 < d₁ ∧ d₁ < D₁ ∧ 0 < d₂ ∧ d₂ < D₂ ∧
    d₁ = α / (2 * lam) ∧
    (lam / 4) * d₂ ^ q = C₁ * D₁ ^ (p - 1) ∧ β ≤ (lam / 4) * D₁ ∧
    (μ / 2) * D₂ ^ (s + 1) = C₂ * D₁ ^ m ∧
    2 * μ * d₂ ^ (s + 1) = c₂ * d₁ ^ m

/-- Function-level unfolding of `IsInvariantBoxConstants`. -/
theorem isInvariantBoxConstants_def :
    IsInvariantBoxConstants =
      fun α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ ↦
        0 < c₁ ∧ c₁ < C₁ ∧ 0 < c₂ ∧ c₂ < C₂ ∧
          0 < d₁ ∧ d₁ < D₁ ∧ 0 < d₂ ∧ d₂ < D₂ ∧
          d₁ = α / (2 * lam) ∧
          (lam / 4) * d₂ ^ q = C₁ * D₁ ^ (p - 1) ∧ β ≤ (lam / 4) * D₁ ∧
          (μ / 2) * D₂ ^ (s + 1) = C₂ * D₁ ^ m ∧
          2 * μ * d₂ ^ (s + 1) = c₂ * d₁ ^ m := by rfl

@[simp, grind =]
theorem isInvariantBoxConstants_iff
    {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ} :
    IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ ↔
      0 < c₁ ∧ c₁ < C₁ ∧ 0 < c₂ ∧ c₂ < C₂ ∧
        0 < d₁ ∧ d₁ < D₁ ∧ 0 < d₂ ∧ d₂ < D₂ ∧
        d₁ = α / (2 * lam) ∧
        (lam / 4) * d₂ ^ q = C₁ * D₁ ^ (p - 1) ∧ β ≤ (lam / 4) * D₁ ∧
        (μ / 2) * D₂ ^ (s + 1) = C₂ * D₁ ^ m ∧
        2 * μ * d₂ ^ (s + 1) = c₂ * d₁ ^ m := by rfl

namespace IsInvariantBoxConstants

/-- Positivity $0 < c_1$ from `IsInvariantBoxConstants`. -/
theorem c₁_pos {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : 0 < c₁ :=
  h.1

/-- Strict ordering $c_1 < C_1$ from `IsInvariantBoxConstants`. -/
theorem c₁_lt_C₁ {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : c₁ < C₁ :=
  h.2.1

/-- Positivity $0 < C_1$ from `IsInvariantBoxConstants`. -/
theorem C₁_pos {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : 0 < C₁ :=
  h.c₁_pos.trans h.c₁_lt_C₁

/-- Positivity $0 < c_2$ from `IsInvariantBoxConstants`. -/
theorem c₂_pos {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : 0 < c₂ :=
  h.2.2.1

/-- Strict ordering $c_2 < C_2$ from `IsInvariantBoxConstants`. -/
theorem c₂_lt_C₂ {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : c₂ < C₂ :=
  h.2.2.2.1

/-- Positivity $0 < C_2$ from `IsInvariantBoxConstants`. -/
theorem C₂_pos {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : 0 < C₂ :=
  h.c₂_pos.trans h.c₂_lt_C₂

/-- Positivity $0 < d_1$ of the lower activator constant. -/
theorem d₁_pos {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : 0 < d₁ :=
  h.2.2.2.2.1

/-- Strict ordering $d_1 < D_1$ between the lower and upper activator constants. -/
theorem d₁_lt_D₁ {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : d₁ < D₁ :=
  h.2.2.2.2.2.1

/-- Positivity $0 < D_1$ of the upper activator constant. -/
theorem D₁_pos {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : 0 < D₁ :=
  h.d₁_pos.trans h.d₁_lt_D₁

/-- Positivity $0 < d_2$ of the lower inhibitor constant. -/
theorem d₂_pos {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : 0 < d₂ :=
  h.2.2.2.2.2.2.1

/-- Strict ordering $d_2 < D_2$ between the lower and upper inhibitor constants. -/
theorem d₂_lt_D₂ {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : d₂ < D₂ :=
  h.2.2.2.2.2.2.2.1

/-- Positivity $0 < D_2$ of the upper inhibitor constant. -/
theorem D₂_pos {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) : 0 < D₂ :=
  h.d₂_pos.trans h.d₂_lt_D₂

/-- Lower activator identity $d_1 = \alpha / (2 \lambda)$. -/
theorem d₁_eq {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) :
    d₁ = α / (2 * lam) :=
  h.2.2.2.2.2.2.2.2.1

/-- Upper activator reaction balance $(\lambda / 4) d_2^q = C_1 D_1^{p - 1}$. -/
theorem lam_quarter_d₂_rpow {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) :
    (lam / 4) * d₂ ^ q = C₁ * D₁ ^ (p - 1) :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Upper activator source domination $\beta \le (\lambda / 4) D_1$. -/
theorem β_le_lam_quarter_D₁ {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) :
    β ≤ (lam / 4) * D₁ :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- Upper inhibitor balance $(\mu / 2) D_2^{s + 1} = C_2 D_1^m$. -/
theorem μ_half_D₂_rpow {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) :
    (μ / 2) * D₂ ^ (s + 1) = C₂ * D₁ ^ m :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Lower inhibitor balance $2 \mu d_2^{s + 1} = c_2 d_1^m$. -/
theorem two_μ_d₂_rpow {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) :
    2 * μ * d₂ ^ (s + 1) = c₂ * d₁ ^ m :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

/-- Algebraic quotient identity $C_1 D_1^p / d_2^q = (\lambda / 4) D_1$ implied by
`IsInvariantBoxConstants`. -/
theorem upper_u_reaction_eq {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) :
    C₁ * D₁ ^ p / d₂ ^ q = (lam / 4) * D₁ := by
  have hD₁ : 0 < D₁ := h.D₁_pos
  have hd₂q : d₂ ^ q ≠ 0 := (Real.rpow_pos_of_pos h.d₂_pos q).ne'
  have hp_split : D₁ ^ p = D₁ ^ (p - 1) * D₁ := by
    have hexp : p = p - 1 + 1 := by ring
    conv_lhs => rw [hexp]
    rw [Real.rpow_add hD₁, Real.rpow_one]
  rw [hp_split, ← mul_assoc, ← h.lam_quarter_d₂_rpow]
  field_simp [hd₂q]

/-- Combined upper activator reaction-plus-source inequality
$C_1 D_1^p / d_2^q + \beta \le (\lambda / 2) D_1$. -/
theorem upper_u_reaction_add_le {α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ : ℝ}
    (h : IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂) :
    C₁ * D₁ ^ p / d₂ ^ q + β ≤ (lam / 2) * D₁ := by
  rw [h.upper_u_reaction_eq]
  linarith [h.β_le_lam_quarter_D₁]

end IsInvariantBoxConstants

/-! ### 2. Explicit invariant-box constants and closed-form power expansions -/

/-- Explicit lower activator constant $d_1(\alpha, \lambda) := \alpha / (2 \lambda)$. -/
def boxLowerU (α lam : ℝ) : ℝ := α / (2 * lam)

/-- Function-level unfolding of `boxLowerU`. -/
theorem boxLowerU_def : boxLowerU = fun α lam ↦ α / (2 * lam) := by rfl

@[simp, grind =]
theorem boxLowerU_apply (α lam : ℝ) : boxLowerU α lam = α / (2 * lam) := by rfl

/-- Positivity of `boxLowerU α lam` for $\alpha > 0$ and $\lambda > 0$. -/
theorem boxLowerU_pos {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) : 0 < boxLowerU α lam := by
  rw [boxLowerU_apply]
  positivity

/-- Product cancellation $(\lambda / 4) d_1(\alpha, \lambda) = \alpha / 8$ for $\lambda \ne 0$. -/
theorem lam_quarter_mul_boxLowerU (α : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam / 4) * boxLowerU α lam = α / 8 := by
  rw [boxLowerU_apply]
  field_simp [hlam]
  ring

/-- Explicit lower inhibitor constant
$d_2 := (c_2 d_1(\alpha, \lambda)^m / (2 \mu))^{1 / (1 + s)}$. -/
def boxLowerV (α c₂ m s lam μ : ℝ) : ℝ :=
  (c₂ * (boxLowerU α lam) ^ m / (2 * μ)) ^ (1 / (1 + s))

/-- Function-level unfolding of `boxLowerV`. -/
theorem boxLowerV_def :
    boxLowerV =
      fun α c₂ m s lam μ ↦ (c₂ * (boxLowerU α lam) ^ m / (2 * μ)) ^ (1 / (1 + s)) := by rfl

@[simp, grind =]
theorem boxLowerV_apply (α c₂ m s lam μ : ℝ) :
    boxLowerV α c₂ m s lam μ =
      (c₂ * (boxLowerU α lam) ^ m / (2 * μ)) ^ (1 / (1 + s)) := by rfl

/-- Positivity of `boxLowerV` for $\alpha, c_2, \lambda, \mu > 0$. -/
theorem boxLowerV_pos {α c₂ m s lam μ : ℝ} (hα : 0 < α) (hc₂ : 0 < c₂)
    (hlam : 0 < lam) (hμ : 0 < μ) : 0 < boxLowerV α c₂ m s lam μ := by
  rw [boxLowerV_apply]
  have hd₁ : 0 < boxLowerU α lam := boxLowerU_pos hα hlam
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Recursive balance identity $2 \mu d_2^{s + 1} = c_2 d_1^m$ for `boxLowerV` when $s > -1$. -/
theorem two_mul_boxLowerV_rpow {α c₂ m s lam μ : ℝ} (hα : 0 < α) (hc₂ : 0 < c₂)
    (hs : -1 < s) (hlam : 0 < lam) (hμ : 0 < μ) :
    2 * μ * (boxLowerV α c₂ m s lam μ) ^ (s + 1) = c₂ * (boxLowerU α lam) ^ m := by
  have hd₁ : 0 < boxLowerU α lam := boxLowerU_pos hα hlam
  have hbase : 0 ≤ c₂ * (boxLowerU α lam) ^ m / (2 * μ) := by positivity
  have hs1 : 1 + s ≠ 0 := by linarith
  have hexp : 1 / (1 + s) * (s + 1) = 1 := by
    rw [add_comm s 1]
    exact one_div_mul_cancel hs1
  rw [boxLowerV_apply, ← Real.rpow_mul hbase, hexp, Real.rpow_one]
  field_simp [hμ.ne']

/-- Closed-form power expansion
$d_2 = (c_2 \alpha^m / 2^{m + 1})^{1 / (1 + s)} \lambda^{-m / (1 + s)} \mu^{-1 / (1 + s)}$. -/
theorem boxLowerV_eq_rpow {α c₂ m s lam μ : ℝ} (hα : 0 < α) (hc₂ : 0 < c₂)
    (hlam : 0 < lam) (hμ : 0 < μ) :
    boxLowerV α c₂ m s lam μ =
      ((c₂ * α ^ m) / (2 : ℝ) ^ (m + 1)) ^ (1 / (1 + s)) *
        lam ^ (-m / (1 + s)) * μ ^ (-1 / (1 + s)) := by
  rw [boxLowerV_apply, boxLowerU_apply]
  have h2m_pos : 0 < (2 : ℝ) ^ m := Real.rpow_pos_of_pos two_pos m
  have hlamm_pos : 0 < lam ^ m := Real.rpow_pos_of_pos hlam m
  have h_inside :
      c₂ * (α / (2 * lam)) ^ m / (2 * μ) =
        ((c₂ * α ^ m) / (2 : ℝ) ^ (m + 1)) * lam ^ (-m) * μ ^ (-1 : ℝ) := by
    rw [Real.div_rpow hα.le (by positivity), Real.mul_rpow zero_le_two hlam.le,
      Real.rpow_add two_pos m 1, Real.rpow_one, Real.rpow_neg hlam.le, Real.rpow_neg_one]
    field_simp [h2m_pos.ne', hlamm_pos.ne', hμ.ne']
  rw [h_inside,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hμ.le _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hlam.le _),
    ← Real.rpow_mul hlam.le, ← Real.rpow_mul hμ.le]
  have hexp_lam : -m * (1 / (1 + s)) = -m / (1 + s) := by ring
  have hexp_μ : (-1 : ℝ) * (1 / (1 + s)) = -1 / (1 + s) := by ring
  rw [hexp_lam, hexp_μ]

/-- Structural prefactor
$C_3 := ((1 / (4 C_1)) (c_2 \alpha^m / 2^{m + 1})^{q / (1 + s)})^{1 / (p - 1)}$ in the power
expansion of `boxUpperU`. -/
def boxUpperUPrefactor (α C₁ c₂ p q m s : ℝ) : ℝ :=
  ((1 / (4 * C₁)) * ((c₂ * α ^ m) / (2 : ℝ) ^ (m + 1)) ^ (q / (1 + s))) ^ (1 / (p - 1))

/-- Function-level unfolding of `boxUpperUPrefactor`. -/
theorem boxUpperUPrefactor_def :
    boxUpperUPrefactor =
      fun α C₁ c₂ p q m s ↦
        ((1 / (4 * C₁)) * ((c₂ * α ^ m) / (2 : ℝ) ^ (m + 1)) ^ (q / (1 + s))) ^
          (1 / (p - 1)) := by rfl

@[simp, grind =]
theorem boxUpperUPrefactor_apply (α C₁ c₂ p q m s : ℝ) :
    boxUpperUPrefactor α C₁ c₂ p q m s =
      ((1 / (4 * C₁)) * ((c₂ * α ^ m) / (2 : ℝ) ^ (m + 1)) ^ (q / (1 + s))) ^
        (1 / (p - 1)) := by rfl

/-- Positivity of `boxUpperUPrefactor` for $\alpha, C_1, c_2 > 0$. -/
theorem boxUpperUPrefactor_pos {α C₁ c₂ p q m s : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁)
    (hc₂ : 0 < c₂) : 0 < boxUpperUPrefactor α C₁ c₂ p q m s := by
  rw [boxUpperUPrefactor_apply]
  have h1 : 0 < (c₂ * α ^ m) / (2 : ℝ) ^ (m + 1) := by positivity
  have h2 : 0 < ((c₂ * α ^ m) / (2 : ℝ) ^ (m + 1)) ^ (q / (1 + s)) :=
    Real.rpow_pos_of_pos h1 _
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Explicit upper activator constant
$D_1 := ((\lambda / (4 C_1)) d_2^q)^{1 / (p - 1)}$. -/
def boxUpperU (α C₁ c₂ p q m s lam μ : ℝ) : ℝ :=
  ((lam / (4 * C₁)) * (boxLowerV α c₂ m s lam μ) ^ q) ^ (1 / (p - 1))

/-- Function-level unfolding of `boxUpperU`. -/
theorem boxUpperU_def :
    boxUpperU =
      fun α C₁ c₂ p q m s lam μ ↦
        ((lam / (4 * C₁)) * (boxLowerV α c₂ m s lam μ) ^ q) ^ (1 / (p - 1)) := by rfl

@[simp, grind =]
theorem boxUpperU_apply (α C₁ c₂ p q m s lam μ : ℝ) :
    boxUpperU α C₁ c₂ p q m s lam μ =
      ((lam / (4 * C₁)) * (boxLowerV α c₂ m s lam μ) ^ q) ^ (1 / (p - 1)) := by rfl

/-- Positivity of `boxUpperU` for $\alpha, C_1, c_2, \lambda, \mu > 0$. -/
theorem boxUpperU_pos {α C₁ c₂ p q m s lam μ : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁)
    (hc₂ : 0 < c₂) (hlam : 0 < lam) (hμ : 0 < μ) :
    0 < boxUpperU α C₁ c₂ p q m s lam μ := by
  rw [boxUpperU_apply]
  have hd₂ : 0 < boxLowerV α c₂ m s lam μ := boxLowerV_pos hα hc₂ hlam hμ
  have hd₂q : 0 < (boxLowerV α c₂ m s lam μ) ^ q := Real.rpow_pos_of_pos hd₂ q
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Recursive balance identity $(\lambda / 4) d_2^q = C_1 D_1^{p - 1}$ for `boxUpperU` when
$p > 1$. -/
theorem lam_quarter_boxLowerV_rpow_eq {α C₁ c₂ p q m s lam μ : ℝ} (hp : 1 < p)
    (hα : 0 < α) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂) (hlam : 0 < lam) (hμ : 0 < μ) :
    (lam / 4) * (boxLowerV α c₂ m s lam μ) ^ q =
      C₁ * (boxUpperU α C₁ c₂ p q m s lam μ) ^ (p - 1) := by
  have hd₂ : 0 < boxLowerV α c₂ m s lam μ := boxLowerV_pos hα hc₂ hlam hμ
  have hd₂q : 0 < (boxLowerV α c₂ m s lam μ) ^ q := Real.rpow_pos_of_pos hd₂ q
  have hbase : 0 ≤ (lam / (4 * C₁)) * (boxLowerV α c₂ m s lam μ) ^ q := by positivity
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  rw [boxUpperU_apply, ← Real.rpow_mul hbase, one_div_mul_cancel hp1, Real.rpow_one]
  field_simp [hC₁.ne']

/-- Closed-form power expansion
$D_1 = C_3 \lambda^{1 / (p - 1) - \sigma} \mu^{-\sigma / m}$ for $p > 1$, $m > 0$, and $s > -1$. -/
theorem boxUpperU_eq_rpow {α C₁ c₂ p q m s lam μ : ℝ} (hp : 1 < p) (hm : 0 < m)
    (hs : -1 < s) (hα : 0 < α) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂)
    (hlam : 0 < lam) (hμ : 0 < μ) :
    boxUpperU α C₁ c₂ p q m s lam μ =
      boxUpperUPrefactor α C₁ c₂ p q m s *
        lam ^ (1 / (p - 1) - turingSigma p q m s) *
        μ ^ (-turingSigma p q m s / m) := by
  set K₀ : ℝ := (c₂ * α ^ m) / (2 : ℝ) ^ (m + 1)
  have hK₀_pos : 0 < K₀ := by dsimp only [K₀]; positivity
  rw [boxUpperU_apply, boxLowerV_eq_rpow hα hc₂ hlam hμ]
  have hd₂q :
      (K₀ ^ (1 / (1 + s)) * lam ^ (-m / (1 + s)) * μ ^ (-1 / (1 + s))) ^ q =
        K₀ ^ (q / (1 + s)) * lam ^ (-m * q / (1 + s)) * μ ^ (-q / (1 + s)) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hμ.le _),
      Real.mul_rpow (Real.rpow_nonneg hK₀_pos.le _) (Real.rpow_nonneg hlam.le _),
      ← Real.rpow_mul hK₀_pos.le, ← Real.rpow_mul hlam.le, ← Real.rpow_mul hμ.le]
    congr 2
    · congr 1
      ring
    · congr 1
      ring
    · ring
  rw [hd₂q]
  have h_prod :
      (lam / (4 * C₁)) * (K₀ ^ (q / (1 + s)) * lam ^ (-m * q / (1 + s)) * μ ^ (-q / (1 + s))) =
        ((1 / (4 * C₁)) * K₀ ^ (q / (1 + s))) *
          lam ^ (1 + -m * q / (1 + s)) * μ ^ (-q / (1 + s)) := by
    have hlam1 : lam / (4 * C₁) = (1 / (4 * C₁)) * lam ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      ring
    rw [hlam1]
    calc
      (1 / (4 * C₁)) * lam ^ (1 : ℝ) *
          (K₀ ^ (q / (1 + s)) * lam ^ (-m * q / (1 + s)) * μ ^ (-q / (1 + s)))
        = ((1 / (4 * C₁)) * K₀ ^ (q / (1 + s))) *
            (lam ^ (1 : ℝ) * lam ^ (-m * q / (1 + s))) * μ ^ (-q / (1 + s)) := by ring
      _ = ((1 / (4 * C₁)) * K₀ ^ (q / (1 + s))) *
            lam ^ (1 + -m * q / (1 + s)) * μ ^ (-q / (1 + s)) := by
          rw [← Real.rpow_add hlam]
  have hK₁_nonneg : 0 ≤ (1 / (4 * C₁)) * K₀ ^ (q / (1 + s)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hK₀_pos.le _)
  rw [h_prod,
    Real.mul_rpow (mul_nonneg hK₁_nonneg (Real.rpow_nonneg hlam.le _)) (Real.rpow_nonneg hμ.le _),
    Real.mul_rpow hK₁_nonneg (Real.rpow_nonneg hlam.le _),
    ← Real.rpow_mul hlam.le, ← Real.rpow_mul hμ.le, ← boxUpperUPrefactor_apply]
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hs1 : 1 + s ≠ 0 := by linarith
  have hs1' : s + 1 ≠ 0 := by linarith
  have hexp_lam :
      (1 + -m * q / (1 + s)) * (1 / (p - 1)) = 1 / (p - 1) - turingSigma p q m s := by
    rw [turingSigma_apply]
    field_simp [hp1, hs1, hs1']
    ring
  have hexp_μ : (-q / (1 + s)) * (1 / (p - 1)) = -turingSigma p q m s / m := by
    rw [turingSigma_apply]
    field_simp [hp1, hs1, hs1', hm.ne']
    ring
  rw [hexp_lam, hexp_μ]

/-- Structural prefactor $C_4 := (2 C_2 C_3^m)^{1 / (1 + s)}$ in the power expansion of
`boxUpperV`. -/
def boxUpperVPrefactor (α C₁ c₂ C₂ p q m s : ℝ) : ℝ :=
  (2 * C₂ * (boxUpperUPrefactor α C₁ c₂ p q m s) ^ m) ^ (1 / (1 + s))

/-- Function-level unfolding of `boxUpperVPrefactor`. -/
theorem boxUpperVPrefactor_def :
    boxUpperVPrefactor =
      fun α C₁ c₂ C₂ p q m s ↦
        (2 * C₂ * (boxUpperUPrefactor α C₁ c₂ p q m s) ^ m) ^ (1 / (1 + s)) := by rfl

@[simp, grind =]
theorem boxUpperVPrefactor_apply (α C₁ c₂ C₂ p q m s : ℝ) :
    boxUpperVPrefactor α C₁ c₂ C₂ p q m s =
      (2 * C₂ * (boxUpperUPrefactor α C₁ c₂ p q m s) ^ m) ^ (1 / (1 + s)) := by rfl

/-- Positivity of `boxUpperVPrefactor` for $\alpha, C_1, c_2, C_2 > 0$. -/
theorem boxUpperVPrefactor_pos {α C₁ c₂ C₂ p q m s : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁)
    (hc₂ : 0 < c₂) (hC₂ : 0 < C₂) :
    0 < boxUpperVPrefactor α C₁ c₂ C₂ p q m s := by
  rw [boxUpperVPrefactor_apply]
  have hC₃ : 0 < boxUpperUPrefactor α C₁ c₂ p q m s := boxUpperUPrefactor_pos hα hC₁ hc₂
  have hC₃m : 0 < (boxUpperUPrefactor α C₁ c₂ p q m s) ^ m := Real.rpow_pos_of_pos hC₃ m
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Explicit upper inhibitor constant
$D_2 := ((2 C_2 / \mu) D_1^m)^{1 / (1 + s)}$. -/
def boxUpperV (α C₁ c₂ C₂ p q m s lam μ : ℝ) : ℝ :=
  ((2 * C₂ / μ) * (boxUpperU α C₁ c₂ p q m s lam μ) ^ m) ^ (1 / (1 + s))

/-- Function-level unfolding of `boxUpperV`. -/
theorem boxUpperV_def :
    boxUpperV =
      fun α C₁ c₂ C₂ p q m s lam μ ↦
        ((2 * C₂ / μ) * (boxUpperU α C₁ c₂ p q m s lam μ) ^ m) ^ (1 / (1 + s)) := by rfl

@[simp, grind =]
theorem boxUpperV_apply (α C₁ c₂ C₂ p q m s lam μ : ℝ) :
    boxUpperV α C₁ c₂ C₂ p q m s lam μ =
      ((2 * C₂ / μ) * (boxUpperU α C₁ c₂ p q m s lam μ) ^ m) ^ (1 / (1 + s)) := by rfl

/-- Positivity of `boxUpperV` for $\alpha, C_1, c_2, C_2, \lambda, \mu > 0$. -/
theorem boxUpperV_pos {α C₁ c₂ C₂ p q m s lam μ : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁)
    (hc₂ : 0 < c₂) (hC₂ : 0 < C₂) (hlam : 0 < lam) (hμ : 0 < μ) :
    0 < boxUpperV α C₁ c₂ C₂ p q m s lam μ := by
  rw [boxUpperV_apply]
  have hD₁ : 0 < boxUpperU α C₁ c₂ p q m s lam μ := boxUpperU_pos hα hC₁ hc₂ hlam hμ
  have hD₁m : 0 < (boxUpperU α C₁ c₂ p q m s lam μ) ^ m := Real.rpow_pos_of_pos hD₁ m
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Recursive balance identity $(\mu / 2) D_2^{s + 1} = C_2 D_1^m$ for `boxUpperV` when
$s > -1$. -/
theorem half_mul_boxUpperV_rpow {α C₁ c₂ C₂ p q m s lam μ : ℝ} (hs : -1 < s)
    (hα : 0 < α) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂)
    (hlam : 0 < lam) (hμ : 0 < μ) :
    (μ / 2) * (boxUpperV α C₁ c₂ C₂ p q m s lam μ) ^ (s + 1) =
      C₂ * (boxUpperU α C₁ c₂ p q m s lam μ) ^ m := by
  have hD₁ : 0 < boxUpperU α C₁ c₂ p q m s lam μ := boxUpperU_pos hα hC₁ hc₂ hlam hμ
  have hD₁m : 0 < (boxUpperU α C₁ c₂ p q m s lam μ) ^ m := Real.rpow_pos_of_pos hD₁ m
  have hbase : 0 ≤ (2 * C₂ / μ) * (boxUpperU α C₁ c₂ p q m s lam μ) ^ m := by positivity
  have hs1 : 1 + s ≠ 0 := by linarith
  have hexp : 1 / (1 + s) * (s + 1) = 1 := by
    rw [add_comm s 1]
    exact one_div_mul_cancel hs1
  rw [boxUpperV_apply, ← Real.rpow_mul hbase, hexp, Real.rpow_one]
  field_simp [hμ.ne']

/-- Closed-form power expansion
$D_2 = C_4 \lambda^{\frac{m}{1 + s} (\frac{1}{p - 1} - \sigma)} \mu^{-(\sigma + 1) / (1 + s)}$ for
$p > 1$, $m > 0$, and $s > -1$. -/
theorem boxUpperV_eq_rpow {α C₁ c₂ C₂ p q m s lam μ : ℝ} (hp : 1 < p) (hm : 0 < m)
    (hs : -1 < s) (hα : 0 < α) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂)
    (hlam : 0 < lam) (hμ : 0 < μ) :
    boxUpperV α C₁ c₂ C₂ p q m s lam μ =
      boxUpperVPrefactor α C₁ c₂ C₂ p q m s *
        lam ^ ((m / (1 + s)) * (1 / (p - 1) - turingSigma p q m s)) *
        μ ^ (-(turingSigma p q m s + 1) / (1 + s)) := by
  set C₃ : ℝ := boxUpperUPrefactor α C₁ c₂ p q m s
  set σ : ℝ := turingSigma p q m s
  have hC₃_pos : 0 < C₃ := boxUpperUPrefactor_pos hα hC₁ hc₂
  rw [boxUpperV_apply, boxUpperU_eq_rpow hp hm hs hα hC₁ hc₂ hlam hμ]
  have hD₁m :
      (C₃ * lam ^ (1 / (p - 1) - σ) * μ ^ (-σ / m)) ^ m =
        C₃ ^ m * lam ^ ((1 / (p - 1) - σ) * m) * μ ^ (-σ) := by
    rw [Real.mul_rpow (mul_nonneg hC₃_pos.le (Real.rpow_nonneg hlam.le _))
        (Real.rpow_nonneg hμ.le _),
      Real.mul_rpow hC₃_pos.le (Real.rpow_nonneg hlam.le _),
      ← Real.rpow_mul hlam.le, ← Real.rpow_mul hμ.le, div_mul_cancel₀ (-σ) hm.ne']
  rw [hD₁m]
  have h_prod :
      (2 * C₂ / μ) * (C₃ ^ m * lam ^ ((1 / (p - 1) - σ) * m) * μ ^ (-σ)) =
        (2 * C₂ * C₃ ^ m) * lam ^ ((1 / (p - 1) - σ) * m) * μ ^ (-1 + -σ) := by
    have hμ_inv : 2 * C₂ / μ = 2 * C₂ * μ ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    rw [hμ_inv]
    calc
      2 * C₂ * μ ^ (-1 : ℝ) * (C₃ ^ m * lam ^ ((1 / (p - 1) - σ) * m) * μ ^ (-σ))
        = (2 * C₂ * C₃ ^ m) * lam ^ ((1 / (p - 1) - σ) * m) *
            (μ ^ (-1 : ℝ) * μ ^ (-σ)) := by ring
      _ = (2 * C₂ * C₃ ^ m) * lam ^ ((1 / (p - 1) - σ) * m) * μ ^ (-1 + -σ) := by
          rw [← Real.rpow_add hμ]
  have hK₂_nonneg : 0 ≤ 2 * C₂ * C₃ ^ m :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hC₃_pos.le m)
  rw [h_prod,
    Real.mul_rpow (mul_nonneg hK₂_nonneg (Real.rpow_nonneg hlam.le _))
      (Real.rpow_nonneg hμ.le _),
    Real.mul_rpow hK₂_nonneg (Real.rpow_nonneg hlam.le _),
    ← Real.rpow_mul hlam.le, ← Real.rpow_mul hμ.le, ← boxUpperVPrefactor_apply]
  have hexp_lam : ((1 / (p - 1) - σ) * m) * (1 / (1 + s)) = (m / (1 + s)) * (1 / (p - 1) - σ) := by
    ring
  have hexp_μ : (-1 + -σ) * (1 / (1 + s)) = -(σ + 1) / (1 + s) := by ring
  rw [hexp_lam, hexp_μ]

/-! ### 3. Activator ratio identity and inhibitor ordering -/

/-- Structural constant $K := (2 C_3 / \alpha)^{m / \sigma}$ governing the activator ratio power
$(D_1 / d_1)^{m / \sigma} = K (\lambda^t / \mu)$. -/
def boxRatioPrefactor (α C₁ c₂ p q m s : ℝ) : ℝ :=
  (2 * boxUpperUPrefactor α C₁ c₂ p q m s / α) ^ (m / turingSigma p q m s)

/-- Function-level unfolding of `boxRatioPrefactor`. -/
theorem boxRatioPrefactor_def :
    boxRatioPrefactor =
      fun α C₁ c₂ p q m s ↦
        (2 * boxUpperUPrefactor α C₁ c₂ p q m s / α) ^ (m / turingSigma p q m s) := by rfl

@[simp, grind =]
theorem boxRatioPrefactor_apply (α C₁ c₂ p q m s : ℝ) :
    boxRatioPrefactor α C₁ c₂ p q m s =
      (2 * boxUpperUPrefactor α C₁ c₂ p q m s / α) ^ (m / turingSigma p q m s) := by rfl

/-- Positivity of `boxRatioPrefactor` for $\alpha, C_1, c_2 > 0$. -/
theorem boxRatioPrefactor_pos {α C₁ c₂ p q m s : ℝ} (hα : 0 < α) (hC₁ : 0 < C₁)
    (hc₂ : 0 < c₂) : 0 < boxRatioPrefactor α C₁ c₂ p q m s := by
  rw [boxRatioPrefactor_apply]
  have hC₃ : 0 < boxUpperUPrefactor α C₁ c₂ p q m s := boxUpperUPrefactor_pos hα hC₁ hc₂
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Key activator-ratio identity:
$(D_1 / d_1)^{m / \sigma} = K (\lambda^{\mathrm{deathRateExponent}(p, q, m, s)} / \mu)$ for an
explicit positive constant $K$ independent of $\lambda$ and $\mu$. -/
theorem boxUpperU_div_boxLowerU_rpow {α C₁ c₂ p q m s lam μ : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 ≤ s)
    (hα : 0 < α) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂) (hlam : 0 < lam) (hμ : 0 < μ) :
    (boxUpperU α C₁ c₂ p q m s lam μ / boxLowerU α lam) ^ (m / turingSigma p q m s) =
      boxRatioPrefactor α C₁ c₂ p q m s * (lam ^ deathRateExponent p q m s / μ) := by
  have hs_gt : -1 < s := by linarith
  have hσ_pos : 0 < turingSigma p q m s := turingSigma_pos hp hq hm hs_gt
  set C₃ : ℝ := boxUpperUPrefactor α C₁ c₂ p q m s
  set σ : ℝ := turingSigma p q m s
  have hC₃_pos : 0 < C₃ := boxUpperUPrefactor_pos hα hC₁ hc₂
  have h_quot :
      boxUpperU α C₁ c₂ p q m s lam μ / boxLowerU α lam =
        (2 * C₃ / α) * lam ^ (1 / (p - 1) - σ + 1) * μ ^ (-σ / m) := by
    rw [boxUpperU_eq_rpow hp hm hs_gt hα hC₁ hc₂ hlam hμ, boxLowerU_apply]
    dsimp only [C₃, σ]
    have hlam_add :
        lam ^ (1 / (p - 1) - turingSigma p q m s + 1) =
          lam ^ (1 / (p - 1) - turingSigma p q m s) * lam := by
      rw [Real.rpow_add hlam, Real.rpow_one]
    rw [hlam_add]
    field_simp [hα.ne', hlam.ne']
  have h2C₃_nonneg : 0 ≤ 2 * C₃ / α := by positivity
  rw [h_quot,
    Real.mul_rpow (mul_nonneg h2C₃_nonneg (Real.rpow_nonneg hlam.le _))
      (Real.rpow_nonneg hμ.le _),
    Real.mul_rpow h2C₃_nonneg (Real.rpow_nonneg hlam.le _),
    ← Real.rpow_mul hlam.le, ← Real.rpow_mul hμ.le, ← boxRatioPrefactor_apply]
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hs1 : s + 1 ≠ 0 := by linarith
  have hexp_lam : (1 / (p - 1) - σ + 1) * (m / σ) = deathRateExponent p q m s := by
    dsimp only [σ]
    rw [turingSigma_apply, deathRateExponent_apply]
    field_simp [hp1, hs1, hm.ne', hq.ne']
    ring
  have hexp_μ : (-σ / m) * (m / σ) = -1 := by
    field_simp [hm.ne', hσ_pos.ne']
  rw [hexp_lam, hexp_μ, Real.rpow_neg_one, mul_assoc, ← div_eq_mul_inv]

/-- Strict ordering $d_2 < D_2$ of the inhibitor constants whenever $d_1 < D_1$, $m > 0$,
$s > -1$, and $0 < c_2 < C_2$. -/
theorem boxLowerV_lt_boxUpperV_of_lt {α C₁ c₂ C₂ p q m s lam μ : ℝ}
    (hm : 0 < m) (hs : -1 < s) (hα : 0 < α) (hC₁ : 0 < C₁)
    (hc₂ : 0 < c₂) (hc₂C₂ : c₂ < C₂) (hlam : 0 < lam) (hμ : 0 < μ)
    (hd₁D₁ : boxLowerU α lam < boxUpperU α C₁ c₂ p q m s lam μ) :
    boxLowerV α c₂ m s lam μ < boxUpperV α C₁ c₂ C₂ p q m s lam μ := by
  have hC₂ : 0 < C₂ := hc₂.trans hc₂C₂
  have hd₁ : 0 < boxLowerU α lam := boxLowerU_pos hα hlam
  have hd₂ : 0 < boxLowerV α c₂ m s lam μ := boxLowerV_pos hα hc₂ hlam hμ
  have hD₂ : 0 < boxUpperV α C₁ c₂ C₂ p q m s lam μ := boxUpperV_pos hα hC₁ hc₂ hC₂ hlam hμ
  have hs1 : 0 < s + 1 := by linarith
  have hd₁m_pos : 0 < (boxLowerU α lam) ^ m := Real.rpow_pos_of_pos hd₁ m
  have hD₂s_pos : 0 < (boxUpperV α C₁ c₂ C₂ p q m s lam μ) ^ (s + 1) :=
    Real.rpow_pos_of_pos hD₂ (s + 1)
  have hm_lt : (boxLowerU α lam) ^ m < (boxUpperU α C₁ c₂ p q m s lam μ) ^ m :=
    Real.rpow_lt_rpow hd₁.le hd₁D₁ hm
  have hrhs_lt :
      c₂ * (boxLowerU α lam) ^ m < C₂ * (boxUpperU α C₁ c₂ p q m s lam μ) ^ m :=
    mul_lt_mul hc₂C₂ hm_lt.le hd₁m_pos hC₂.le
  have hpow_lt :
      2 * μ * (boxLowerV α c₂ m s lam μ) ^ (s + 1) <
        2 * μ * (boxUpperV α C₁ c₂ C₂ p q m s lam μ) ^ (s + 1) := by
    calc
      2 * μ * (boxLowerV α c₂ m s lam μ) ^ (s + 1)
        = c₂ * (boxLowerU α lam) ^ m := two_mul_boxLowerV_rpow hα hc₂ hs hlam hμ
      _ < C₂ * (boxUpperU α C₁ c₂ p q m s lam μ) ^ m := hrhs_lt
      _ = (μ / 2) * (boxUpperV α C₁ c₂ C₂ p q m s lam μ) ^ (s + 1) :=
        (half_mul_boxUpperV_rpow hs hα hC₁ hc₂ hC₂ hlam hμ).symm
      _ < 2 * μ * (boxUpperV α C₁ c₂ C₂ p q m s lam μ) ^ (s + 1) := by
        nlinarith [mul_pos hμ hD₂s_pos]
  have hrpow :
      (boxLowerV α c₂ m s lam μ) ^ (s + 1) < (boxUpperV α C₁ c₂ C₂ p q m s lam μ) ^ (s + 1) :=
    lt_of_mul_lt_mul_left hpow_lt (by positivity)
  exact (Real.rpow_lt_rpow_iff hd₂.le hD₂.le hs1).mp hrpow

/-! ### 4. Mortality-threshold theorems and quantifier-order counterexample -/

/-- Combined mortality-threshold lemma: for any admissible structural parameters in the
anti-Turing regime $\sigma \le 1$ and any prescribed lower bounds $\lambda_0, \mu_0 \in \mathbb{R}$,
there exist $c, C > 0$ such that whenever $\lambda > 0$, $\mu \ge C$, and
$\lambda^{p(s+1)/q - m} \ge c \mu$, one simultaneously has $\lambda > \lambda_0$, $\mu > \mu_0$,
and `IsInvariantBoxConstants` for the explicit functions `(boxLowerU, boxUpperU, boxLowerV,
boxUpperV)`. -/
theorem exists_mortality_thresholds_invariantBox_and_gt
    {α β c₁ C₁ c₂ C₂ p q m s : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 ≤ s)
    (hσ : turingSigma p q m s ≤ 1)
    (hα : 0 < α) (hαβ : α < β)
    (hc₁ : 0 < c₁) (hc₁C₁ : c₁ < C₁)
    (hc₂ : 0 < c₂) (hc₂C₂ : c₂ < C₂)
    (lam₀ μ₀ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ lam μ : ℝ, 0 < lam → C ≤ μ → c * μ ≤ lam ^ deathRateExponent p q m s →
        lam₀ < lam ∧ μ₀ < μ ∧
          IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ
            (boxLowerU α lam) (boxUpperU α C₁ c₂ p q m s lam μ)
            (boxLowerV α c₂ m s lam μ) (boxUpperV α C₁ c₂ C₂ p q m s lam μ) := by
  have hs_gt : -1 < s := by linarith
  have hC₁ : 0 < C₁ := hc₁.trans hc₁C₁
  have hC₂ : 0 < C₂ := hc₂.trans hc₂C₂
  have hσ_pos : 0 < turingSigma p q m s := turingSigma_pos hp hq hm hs_gt
  have ht_pos : 0 < deathRateExponent p q m s := deathRateExponent_pos hp hq hm hs_gt hσ
  have hmσ_pos : 0 < m / turingSigma p q m s := div_pos hm hσ_pos
  set R : ℝ := 8 * β / α
  have hR_gt_eight : 8 < R := by
    dsimp only [R]
    exact (lt_div_iff₀ hα).mpr (by linarith)
  have hR_pos : 0 < R := by linarith
  set K : ℝ := boxRatioPrefactor α C₁ c₂ p q m s
  have hK_pos : 0 < K := boxRatioPrefactor_pos hα hC₁ hc₂
  set c : ℝ := R ^ (m / turingSigma p q m s) / K
  have hc_pos : 0 < c := div_pos (Real.rpow_pos_of_pos hR_pos _) hK_pos
  set L : ℝ := max lam₀ 0 + 1
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  set C : ℝ := max 1 (max (μ₀ + 1) (L ^ deathRateExponent p q m s / c))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c, C, hc_pos, hC_pos, fun lam μ hlam hCμ hcurve ↦ ?_⟩
  have hμ : 0 < μ := hC_pos.trans_le hCμ
  have hμ₀_lt : μ₀ < μ := by
    have h1 : μ₀ + 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hlam₀_lt : lam₀ < lam := by
    have hLC : L ^ deathRateExponent p q m s / c ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hLt_le : L ^ deathRateExponent p q m s ≤ lam ^ deathRateExponent p q m s := by
      calc
        L ^ deathRateExponent p q m s = c * (L ^ deathRateExponent p q m s / c) := by
          field_simp [hc_pos.ne']
        _ ≤ c * C := mul_le_mul_of_nonneg_left hLC hc_pos.le
        _ ≤ c * μ := mul_le_mul_of_nonneg_left hCμ hc_pos.le
        _ ≤ lam ^ deathRateExponent p q m s := hcurve
    have hL_le_lam : L ≤ lam :=
      (Real.rpow_le_rpow_iff hL_pos.le hlam.le ht_pos).mp hLt_le
    have hlam₀_lt_L : lam₀ < L := by
      dsimp only [L]
      linarith [le_max_left lam₀ 0]
    exact hlam₀_lt_L.trans_le hL_le_lam
  set d₁ : ℝ := boxLowerU α lam
  set D₁ : ℝ := boxUpperU α C₁ c₂ p q m s lam μ
  set d₂ : ℝ := boxLowerV α c₂ m s lam μ
  set D₂ : ℝ := boxUpperV α C₁ c₂ C₂ p q m s lam μ
  have hd₁_pos : 0 < d₁ := boxLowerU_pos hα hlam
  have hD₁_pos : 0 < D₁ := boxUpperU_pos hα hC₁ hc₂ hlam hμ
  have hd₂_pos : 0 < d₂ := boxLowerV_pos hα hc₂ hlam hμ
  have hR_le_quot : R ≤ D₁ / d₁ := by
    have hc_le_div : c ≤ lam ^ deathRateExponent p q m s / μ :=
      (le_div_iff₀ hμ).mpr hcurve
    have hrpow_le : R ^ (m / turingSigma p q m s) ≤ (D₁ / d₁) ^ (m / turingSigma p q m s) := by
      calc
        R ^ (m / turingSigma p q m s) = K * c := by
          dsimp only [c]
          field_simp [hK_pos.ne']
        _ ≤ K * (lam ^ deathRateExponent p q m s / μ) :=
          mul_le_mul_of_nonneg_left hc_le_div hK_pos.le
        _ = (D₁ / d₁) ^ (m / turingSigma p q m s) :=
          (boxUpperU_div_boxLowerU_rpow hp hq hm hs hα hC₁ hc₂ hlam hμ).symm
    exact (Real.rpow_le_rpow_iff hR_pos.le (div_nonneg hD₁_pos.le hd₁_pos.le) hmσ_pos).mp hrpow_le
  have hd₁_lt_D₁ : d₁ < D₁ := by
    have h1 : 1 < D₁ / d₁ := by linarith
    exact (one_lt_div hd₁_pos).mp h1
  have hd₂_lt_D₂ : d₂ < D₂ :=
    boxLowerV_lt_boxUpperV_of_lt hm hs_gt hα hC₁ hc₂ hc₂C₂ hlam hμ hd₁_lt_D₁
  have hβ_le : β ≤ (lam / 4) * D₁ := by
    have h_eq : (lam / 4) * D₁ = (α / 8) * (D₁ / d₁) := by
      calc
        (lam / 4) * D₁ = ((lam / 4) * d₁) * (D₁ / d₁) := by
          field_simp [hd₁_pos.ne']
        _ = (α / 8) * (D₁ / d₁) := by
          rw [lam_quarter_mul_boxLowerU α hlam.ne']
    rw [h_eq]
    calc
      β = (α / 8) * R := by
        dsimp only [R]
        field_simp [hα.ne']
      _ ≤ (α / 8) * (D₁ / d₁) := mul_le_mul_of_nonneg_left hR_le_quot (by positivity)
  refine ⟨hlam₀_lt, hμ₀_lt, ?_⟩
  rw [isInvariantBoxConstants_iff]
  exact ⟨hc₁, hc₁C₁, hc₂, hc₂C₂, hd₁_pos, hd₁_lt_D₁, hd₂_pos, hd₂_lt_D₂,
    boxLowerU_apply α lam,
    lam_quarter_boxLowerV_rpow_eq hp hα hC₁ hc₂ hlam hμ,
    hβ_le,
    half_mul_boxUpperV_rpow hs_gt hα hC₁ hc₂ hC₂ hlam hμ,
    two_mul_boxLowerV_rpow hα hc₂ hs_gt hlam hμ⟩

/-- Existence of mortality-curve thresholds $c, C > 0$ under the anti-Turing condition
$\sigma \le 1$ such that for all $\lambda > 0$, $\mu \ge C$, and
$\lambda^{p(s+1)/q - m} \ge c \mu$, the explicit functions `(boxLowerU, boxUpperU, boxLowerV,
boxUpperV)` satisfy `IsInvariantBoxConstants`. -/
theorem exists_mortality_thresholds_invariantBox
    {α β c₁ C₁ c₂ C₂ p q m s : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 ≤ s)
    (hσ : turingSigma p q m s ≤ 1)
    (hα : 0 < α) (hαβ : α < β)
    (hc₁ : 0 < c₁) (hc₁C₁ : c₁ < C₁)
    (hc₂ : 0 < c₂) (hc₂C₂ : c₂ < C₂) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ lam μ : ℝ, 0 < lam → C ≤ μ → c * μ ≤ lam ^ deathRateExponent p q m s →
        IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ
          (boxLowerU α lam) (boxUpperU α C₁ c₂ p q m s lam μ)
          (boxLowerV α c₂ m s lam μ) (boxUpperV α C₁ c₂ C₂ p q m s lam μ) := by
  obtain ⟨c, C, hc, hC, h⟩ :=
    exists_mortality_thresholds_invariantBox_and_gt hp hq hm hs hσ hα hαβ hc₁ hc₁C₁ hc₂ hc₂C₂ 0 0
  exact ⟨c, C, hc, hC, fun lam μ hlam hCμ hcurve ↦ (h lam μ hlam hCμ hcurve).2.2⟩

/-- Non-existence of $(\lambda, \mu)$-independent constants $(d_1, D_1, d_2, D_2)$ satisfying
`IsInvariantBoxConstants` across any mortality region $\{\lambda > 0, \mu \ge C, \lambda^t \ge
c \mu\}$ with $c, C > 0$: testing $\mu = C$ at two distinct admissible activator mortality rates
$\lambda_1 \ne \lambda_2$ forces $d_1 = \alpha / (2 \lambda_1) = \alpha / (2 \lambda_2)$,
contradicting $\alpha > 0$. -/
theorem not_exists_lambda_independent_invariantBox
    {α β c₁ C₁ c₂ C₂ p q m s c C : ℝ}
    (hp : 1 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 ≤ s)
    (hσ : turingSigma p q m s ≤ 1)
    (hα : 0 < α) (hc : 0 < c) (hC : 0 < C) :
    ¬ ∃ d₁ D₁ d₂ D₂ : ℝ,
      ∀ lam μ : ℝ, 0 < lam → C ≤ μ → c * μ ≤ lam ^ deathRateExponent p q m s →
        IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ := by
  rintro ⟨d₁, D₁, d₂, D₂, hbox⟩
  set t : ℝ := deathRateExponent p q m s
  have ht_pos : 0 < t := deathRateExponent_pos hp hq hm (by linarith) hσ
  have hbase_pos : 0 < c * C + 1 := by positivity
  set lam₁ : ℝ := (c * C + 1) ^ (1 / t)
  have hlam₁_pos : 0 < lam₁ := Real.rpow_pos_of_pos hbase_pos _
  have hlam₁_t : lam₁ ^ t = c * C + 1 := by
    dsimp only [lam₁]
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel ht_pos.ne', Real.rpow_one]
  have hcurve₁ : c * C ≤ lam₁ ^ t := by linarith
  set lam₂ : ℝ := 2 * lam₁
  have hlam₂_pos : 0 < lam₂ := by positivity
  have hcurve₂ : c * C ≤ lam₂ ^ t := by
    have hle : lam₁ ≤ lam₂ := by dsimp only [lam₂]; linarith
    exact hcurve₁.trans (Real.rpow_le_rpow hlam₁_pos.le hle ht_pos.le)
  have hd₁_1 : d₁ = α / (2 * lam₁) := (hbox lam₁ C hlam₁_pos le_rfl hcurve₁).d₁_eq
  have hd₁_2 : d₁ = α / (2 * lam₂) := (hbox lam₂ C hlam₂_pos le_rfl hcurve₂).d₁_eq
  have heq : α / (2 * lam₁) = α / (2 * (2 * lam₁)) := hd₁_1.symm.trans hd₁_2
  have hmul : α * (2 * (2 * lam₁)) = α * (2 * lam₁) := by
    field_simp [hlam₁_pos.ne'] at heq
    linarith
  nlinarith [mul_pos hα hlam₁_pos]

/-- Existence of admissible structural parameters $(\alpha, \beta, c_1, C_1, c_2, C_2, p, q, m,
s)$ satisfying all standing and local assumptions simultaneously for which the explicit
$(\lambda, \mu)$-dependent box constants satisfy `IsInvariantBoxConstants` on a nonempty mortality
region, whereas no $(\lambda, \mu)$-independent constants $(d_1, D_1, d_2, D_2)$ exist for any
positive thresholds $c, C > 0$. -/
theorem exists_admissible_params_not_exists_lambda_independent_invariantBox :
    ∃ α β c₁ C₁ c₂ C₂ p q m s : ℝ,
      1 < p ∧ 0 < q ∧ 0 < m ∧ 0 < s ∧
      0 < turingSigma p q m s ∧ turingSigma p q m s ≤ 1 ∧
      0 < α ∧ α < β ∧ 0 < c₁ ∧ c₁ < C₁ ∧ 0 < c₂ ∧ c₂ < C₂ ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        (∃ lam μ : ℝ, 0 < lam ∧ C ≤ μ ∧ c * μ ≤ lam ^ deathRateExponent p q m s) ∧
        ∀ lam μ : ℝ, 0 < lam → C ≤ μ → c * μ ≤ lam ^ deathRateExponent p q m s →
          IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ
            (boxLowerU α lam) (boxUpperU α C₁ c₂ p q m s lam μ)
            (boxLowerV α c₂ m s lam μ) (boxUpperV α C₁ c₂ C₂ p q m s lam μ)) ∧
      ∀ c C : ℝ, 0 < c → 0 < C →
        ¬ ∃ d₁ D₁ d₂ D₂ : ℝ,
          ∀ lam μ : ℝ, 0 < lam → C ≤ μ → c * μ ≤ lam ^ deathRateExponent p q m s →
            IsInvariantBoxConstants α β c₁ C₁ c₂ C₂ p q m s lam μ d₁ D₁ d₂ D₂ := by
  have hσ_pos : 0 < turingSigma 2 1 1 1 := by
    rw [turingSigma_apply]
    norm_num
  have hσ_le : turingSigma 2 1 1 1 ≤ 1 := by
    rw [turingSigma_apply]
    norm_num
  obtain ⟨c, C, hc, hC, hbox⟩ :=
    exists_mortality_thresholds_invariantBox
      (p := 2) (q := 1) (m := 1) (s := 1)
      (α := 1) (β := 2) (c₁ := 1) (C₁ := 2) (c₂ := 1) (C₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ_le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht_eq : deathRateExponent 2 1 1 1 = 3 := by
    rw [deathRateExponent_apply]
    norm_num
  have h_nonempty : ∃ lam μ : ℝ, 0 < lam ∧ C ≤ μ ∧ c * μ ≤ lam ^ deathRateExponent 2 1 1 1 := by
    refine ⟨c * C + 1, C, by positivity, le_rfl, ?_⟩
    rw [ht_eq, Real.rpow_ofNat]
    have hcc : 0 < c * C := mul_pos hc hC
    nlinarith [sq_nonneg (c * C)]
  refine ⟨1, 2, 1, 2, 1, 2, 2, 1, 1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, hσ_pos, hσ_le,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨c, C, hc, hC, h_nonempty, hbox⟩, fun c' C' hc' hC' ↦ ?_⟩
  exact not_exists_lambda_independent_invariantBox
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ_le (by norm_num) hc' hC'

end Papers.arxiv_2506_12426
