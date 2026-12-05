module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Kangming Chen, Ellen H.
   Fukuda, "An inertial iteratively regularized extragradient method for bilevel variational
   inequality problems", arXiv:2507.16640 (v1), https://arxiv.org/abs/2507.16640. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16640.Algorithm

/-!
# Iteration-Complexity of `IneIREG` Under Upper-Level Strong Monotonicity

This module formalizes the general iteration-complexity analysis of the inertial iteratively
regularized extragradient algorithm (`IneIREG`) when the upper-level operator $H$ is
$\mu$-strongly monotone (`GameTheory.IsStronglyMonotoneOperatorOn`):

1. **Refined extragradient descent** (`ineIreg_norm_sub_sq_sub_ge_of_stronglyMonotone`):
   strengthens extragradient descent via monotonicity of $F$ and $\mu$-strong monotonicity of $H$.
2. **Contraction rate $\beta_k$ and schedule** (`ineIregBeta`, `IsStrongMonotoneSchedule`,
   `ineIreg_one_sub_beta_mul_norm_sub_sq_sub_ge`): establishes $\beta_k \in (0, 1)$, quadratic
   minimization lower bounds, and contracted Lyapunov descent for $0 < \lambda_k < 1 / L_k$.
3. **Cumulative weights $p_k, p_{k-1}$ and ergodic mean** (`ineIregP`, `ineIregPPrev`,
   `ineIregStrongLambdaSum`, `ineIregStrongErgodicY`): proves $p_k (1 - \beta_k) = p_{k-1}$,
   monotonicity $p_{k-1} \alpha_k \le 1$, and feasibility $\overline{y}_k \in X$.
4. **General optimality and feasibility bounds** (`ineIregStrong_optimality_bounds`,
   `ineIregStrong_feasibility_bounds`): bounds $\mathrm{Gap}(\overline{y}_k, H, Q)$ and, under
   nonincreasing $\eta_k$, $\mathrm{Gap}(\overline{y}_k, F, X)$.

## Main declarations

- `ineIreg_norm_sub_sq_sub_ge_of_stronglyMonotone`, `ineIregBeta`, `ineIregBeta_mem_Ioo`,
  `IsStrongMonotoneSchedule`, `ineIregMaxAlpha`, `isStrongMonotoneSchedule_ineIregMaxAlpha`,
  `isStrongMonotoneSchedule_of_alpha_eq_zero`, `ineIregBeta_mul_norm_sub_sq_le`,
  `ineIreg_one_sub_beta_mul_norm_sub_sq_sub_ge`.
- `ineIregP`, `ineIregPPrev`, `ineIregP_mul_one_sub_beta`, `antitone_ineIregPPrev_mul_alpha`,
  `ineIregPPrev_mul_alpha_le_one`, `ineIregStrongLambdaSum`, `ineIregStrongErgodicY`,
  `ineIregStrongErgodicY_mem`.
- `ineIregStrong_optimality_bounds`, `ineIregStrong_feasibility_bounds`.

## Source correspondence

Anchored to `Bilevel2025.tex` (`arXiv:2507.16640v1`):

- `\label{sec:strong}`, `\label{assu:hmu}` (`\label{eq:hmu}`), `\label{pro:invstr}`
  (`\label{eq:happynow}`): `ineIreg_norm_sub_sq_sub_ge_of_stronglyMonotone`.
- `\label{assu:lorenz}` (`\label{assu:lorenz.ter}`, `\label{assu:lorenz.qua}`,
  `\label{eq:def.betak}`): `ineIregBeta`, `ineIregBeta_mem_Ioo`, `IsStrongMonotoneSchedule`,
  `ineIregMaxAlpha`, `isStrongMonotoneSchedule_ineIregMaxAlpha`.
- `\label{cor:invstr}` (`\label{eq:happynow02}`, `\label{eq:lee}`):
  `ineIregBeta_mul_norm_sub_sq_le`, `ineIreg_one_sub_beta_mul_norm_sub_sq_sub_ge`.
- `\label{eq:def.pk}`, `\label{eq:pkapk}`, `\label{eq:def.ubs02}`: `ineIregP`, `ineIregPPrev`,
  `ineIregP_mul_one_sub_beta`, `antitone_ineIregPPrev_mul_alpha`, `ineIregPPrev_mul_alpha_le_one`,
  `ineIregStrongLambdaSum`, `ineIregStrongErgodicY`, `ineIregStrongErgodicY_mem`.
- `\label{pro:optstr}` (`\label{eq:doc}`), `\label{pro:feasstr}` (`\label{eq:doc02}`):
  `ineIregStrong_optimality_bounds`, `ineIregStrong_feasibility_bounds`.
-/

public section

namespace Papers.arxiv_2507_16640

open Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Strong-monotonicity one-step extragradient descent -/

section StrongDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Under the standing bilevel VIP hypotheses and $\mu$-strong monotonicity of $H$ on
$\mathrm{domH}$, for $\lambda_k \ge 0$, $\eta_k \ge 0$, and $x \in X$,
$(1 - \lambda_k^2 L_k^2) \|w_k - y_k\|^2 + 2 \lambda_k \langle F(x), y_k - x \rangle +
2 \lambda_k \eta_k \langle H(x), y_k - x \rangle + 2 \lambda_k \eta_k \mu \|y_k - x\|^2 \le
\|w_k - x\|^2 - \|x_{k+1} - x\|^2$. -/
theorem ineIreg_norm_sub_sq_sub_ge_of_stronglyMonotone {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} {x₀ x : E} {k : ℕ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hlam : 0 ≤ lam k) (hη : 0 ≤ η k) (hx : x ∈ X) :
    (1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2) *
        ‖ineIregW X Ω F H α lam η x₀ k - ineIregY X Ω F H α lam η x₀ k‖ ^ 2 +
      2 * lam k * ⟪F x, ineIregY X Ω F H α lam η x₀ k - x⟫_ℝ +
      2 * lam k * η k * ⟪H x, ineIregY X Ω F H α lam η x₀ k - x⟫_ℝ +
      2 * lam k * η k * μ * ‖ineIregY X Ω F H α lam η x₀ k - x‖ ^ 2 ≤
      ‖ineIregW X Ω F H α lam η x₀ k - x‖ ^ 2 -
        ‖ineIregX X Ω F H α lam η x₀ (k + 1) - x‖ ^ 2 := by
  set yk := ineIregY X Ω F H α lam η x₀ k
  have hyk_X : yk ∈ X := ineIregY_mem hp.X_nonempty hp.X_isClosed hp.X_convex k
  have hF_mono := GameTheory.isMonotoneOperatorOn_iff.mp hp.monoF yk (hp.X_subset_domF hyk_X)
    x (hp.X_subset_domF hx)
  have hF_le : ⟪F x, yk - x⟫_ℝ ≤ ⟪F yk, yk - x⟫_ℝ := by rw [inner_sub_left] at hF_mono; linarith
  have hH_strong := GameTheory.isStronglyMonotoneOperatorOn_iff.mp hstrong yk
    (hp.X_subset_domH hyk_X) x (hp.X_subset_domH hx)
  have hH_le : ⟪H x, yk - x⟫_ℝ + μ * ‖yk - x‖ ^ 2 ≤ ⟪H yk, yk - x⟫_ℝ := by
    rw [inner_sub_left] at hH_strong; linarith
  have hF_mul := mul_le_mul_of_nonneg_left hF_le (show 0 ≤ 2 * lam k by positivity)
  have hH_mul := mul_le_mul_of_nonneg_left hH_le (show 0 ≤ 2 * lam k * η k by positivity)
  have hbase := hp.ineIreg_norm_sub_sq_sub_ge (α := α) (x₀ := x₀) hlam hη hx
  linarith

end StrongDescent

/-! ### Contraction rate $\beta_k$, inertial damping schedule, and contracted descent -/

section ContractionSchedule

/-- Stepwise contraction factor
$\beta_k = ((1 - \lambda_k^2 L_k^2)^{-1} + (2 \lambda_k \eta_k \mu)^{-1})^{-1}$. -/
noncomputable def ineIregBeta (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / (1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2) + 1 / (2 * lam k * η k * μ))⁻¹

/-- Explicit formula for `ineIregBeta`. -/
theorem ineIregBeta_def (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (k : ℕ) :
    ineIregBeta L_F L_H μ lam η k =
      (1 / (1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2) + 1 / (2 * lam k * η k * μ))⁻¹ := by
  rfl

/-- Evaluation simp lemma for `ineIregBeta`. -/
@[simp, grind =]
theorem ineIregBeta_apply (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (k : ℕ) :
    ineIregBeta L_F L_H μ lam η k =
      (1 / (1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2) + 1 / (2 * lam k * η k * μ))⁻¹ := by
  rfl

/-- Positivity $0 < 1 - \lambda_k^2 L_k^2$ for $L_F, L_H, \eta_k > 0$ and
$0 \le \lambda_k < 1 / L_k$. -/
theorem one_sub_sq_mul_ineIregLipConst_sq_pos {L_F L_H : ℝ} {lam η : ℕ → ℝ} {k : ℕ}
    (hLF : 0 < L_F) (hLH : 0 < L_H) (hη : 0 < η k) (hlam_nonneg : 0 ≤ lam k)
    (hlam_lt : lam k < 1 / ineIregLipConst L_F L_H η k) :
    0 < 1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2 := by
  have hLk := ineIregLipConst_pos hLF hLH hη
  have hsq : (lam k * ineIregLipConst L_F L_H η k) ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ ((lt_div_iff₀ hLk).mp hlam_lt) (mul_nonneg hlam_nonneg hLk.le) two_ne_zero
  nlinarith

/-- Strict upper bound $1 - \lambda_k^2 L_k^2 < 1$ for $L_F, L_H, \eta_k, \lambda_k > 0$. -/
theorem one_sub_sq_mul_ineIregLipConst_sq_lt_one {L_F L_H : ℝ} {lam η : ℕ → ℝ} {k : ℕ}
    (hLF : 0 < L_F) (hLH : 0 < L_H) (hη : 0 < η k) (hlam_pos : 0 < lam k) :
    1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2 < 1 := by
  have hLk := ineIregLipConst_pos hLF hLH hη
  have hpos : 0 < lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2 := by positivity
  linarith

/-- Harmonic-mean rational formula $\beta_k = \frac{a_k b_k}{a_k + b_k}$ with
$a_k = 1 - \lambda_k^2 L_k^2$ and $b_k = 2 \lambda_k \eta_k \mu$. -/
theorem ineIregBeta_eq_mul_div_add {L_F L_H μ : ℝ} {lam η : ℕ → ℝ} {k : ℕ}
    (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ) (hη : 0 < η k)
    (hlam_pos : 0 < lam k) (hlam_lt : lam k < 1 / ineIregLipConst L_F L_H η k) :
    ineIregBeta L_F L_H μ lam η k =
      (1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2) * (2 * lam k * η k * μ) /
        ((1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2) + 2 * lam k * η k * μ) := by
  set a := 1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2; set b := 2 * lam k * η k * μ
  have ha : 0 < a := one_sub_sq_mul_ineIregLipConst_sq_pos hLF hLH hη hlam_pos.le hlam_lt
  have hb : 0 < b := by positivity
  rw [ineIregBeta_def]; change (1 / a + 1 / b)⁻¹ = a * b / (a + b)
  field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']; ring

/-- Positivity $0 < \beta_k$ for $0 < \lambda_k < 1 / L_k$ and $\eta_k, \mu > 0$. -/
theorem ineIregBeta_pos {L_F L_H μ : ℝ} {lam η : ℕ → ℝ} {k : ℕ} (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hμ : 0 < μ) (hη : 0 < η k) (hlam_pos : 0 < lam k)
    (hlam_lt : lam k < 1 / ineIregLipConst L_F L_H η k) : 0 < ineIregBeta L_F L_H μ lam η k := by
  have ha := one_sub_sq_mul_ineIregLipConst_sq_pos hLF hLH hη hlam_pos.le hlam_lt
  rw [ineIregBeta_eq_mul_div_add hLF hLH hμ hη hlam_pos hlam_lt]; positivity

/-- Strict upper bound $\beta_k < 1$ for $0 < \lambda_k < 1 / L_k$ and $\eta_k, \mu > 0$. -/
theorem ineIregBeta_lt_one {L_F L_H μ : ℝ} {lam η : ℕ → ℝ} {k : ℕ} (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hμ : 0 < μ) (hη : 0 < η k) (hlam_pos : 0 < lam k)
    (hlam_lt : lam k < 1 / ineIregLipConst L_F L_H η k) : ineIregBeta L_F L_H μ lam η k < 1 := by
  set a := 1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2; set b := 2 * lam k * η k * μ
  have ha := one_sub_sq_mul_ineIregLipConst_sq_pos hLF hLH hη hlam_pos.le hlam_lt
  have ha1 := one_sub_sq_mul_ineIregLipConst_sq_lt_one hLF hLH hη hlam_pos
  have hb : 0 < b := by positivity
  rw [ineIregBeta_eq_mul_div_add hLF hLH hμ hη hlam_pos hlam_lt]
  change a * b / (a + b) < 1; rw [div_lt_one (add_pos ha hb)]; nlinarith

/-- Open-interval membership $\beta_k \in (0, 1)$ for $0 < \lambda_k < 1 / L_k$, $\eta_k > 0$, and
$\mu > 0$. -/
theorem ineIregBeta_mem_Ioo {L_F L_H μ : ℝ} {lam η : ℕ → ℝ} {k : ℕ} (hLF : 0 < L_F)
    (hLH : 0 < L_H) (hμ : 0 < μ) (hη : 0 < η k) (hlam_pos : 0 < lam k)
    (hlam_lt : lam k < 1 / ineIregLipConst L_F L_H η k) :
    ineIregBeta L_F L_H μ lam η k ∈ Ioo 0 1 :=
  ⟨ineIregBeta_pos hLF hLH hμ hη hlam_pos hlam_lt,
    ineIregBeta_lt_one hLF hLH hμ hη hlam_pos hlam_lt⟩

/-- Positivity $0 < 1 - \beta_k$ of the stepwise contraction complement. -/
theorem one_sub_ineIregBeta_pos {L_F L_H μ : ℝ} {lam η : ℕ → ℝ} {k : ℕ} (hLF : 0 < L_F)
    (hLH : 0 < L_H) (hμ : 0 < μ) (hη : 0 < η k) (hlam_pos : 0 < lam k)
    (hlam_lt : lam k < 1 / ineIregLipConst L_F L_H η k) :
    0 < 1 - ineIregBeta L_F L_H μ lam η k :=
  sub_pos.mpr (ineIregBeta_lt_one hLF hLH hμ hη hlam_pos hlam_lt)

/-- Parameter schedule hypotheses for `IneIREG` under $\mu$-strong monotonicity of $H$:
$\alpha_k \ge 0$, $\eta_k > 0$, $0 < \lambda_k < 1 / L_k$, $\alpha_0 \in [0, 1]$, and
$\alpha_{k+1} \le (1 - \beta_k) \alpha_k$ for all $k \ge 0$. -/
def IsStrongMonotoneSchedule (L_F L_H μ : ℝ) (α lam η : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ α k) ∧ (∀ k, 0 < η k) ∧
  (∀ k, 0 < lam k ∧ lam k < 1 / ineIregLipConst L_F L_H η k) ∧
  α 0 ∈ Icc 0 1 ∧ ∀ k, α (k + 1) ≤ (1 - ineIregBeta L_F L_H μ lam η k) * α k
/-- Definitional equality for `IsStrongMonotoneSchedule`. -/
theorem isStrongMonotoneSchedule_def (L_F L_H μ : ℝ) (α lam η : ℕ → ℝ) :
    IsStrongMonotoneSchedule L_F L_H μ α lam η =
      ((∀ k, 0 ≤ α k) ∧ (∀ k, 0 < η k) ∧
      (∀ k, 0 < lam k ∧ lam k < 1 / ineIregLipConst L_F L_H η k) ∧
      α 0 ∈ Icc 0 1 ∧ ∀ k, α (k + 1) ≤ (1 - ineIregBeta L_F L_H μ lam η k) * α k) := by rfl
/-- Characterization of `IsStrongMonotoneSchedule`. -/
@[simp, grind =]
theorem isStrongMonotoneSchedule_iff {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} :
    IsStrongMonotoneSchedule L_F L_H μ α lam η ↔
      (∀ k, 0 ≤ α k) ∧ (∀ k, 0 < η k) ∧
      (∀ k, 0 < lam k ∧ lam k < 1 / ineIregLipConst L_F L_H η k) ∧
      α 0 ∈ Icc 0 1 ∧ ∀ k, α (k + 1) ≤ (1 - ineIregBeta L_F L_H μ lam η k) * α k := Iff.rfl

/-- Nonnegativity `0 ≤ α k` of the inertial parameters. -/
theorem IsStrongMonotoneSchedule.alpha_nonneg {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
    (h : IsStrongMonotoneSchedule L_F L_H μ α lam η) (k : ℕ) : 0 ≤ α k := h.1 k
/-- Positivity `0 < η k` of the regularization parameters. -/
theorem IsStrongMonotoneSchedule.eta_pos {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
    (h : IsStrongMonotoneSchedule L_F L_H μ α lam η) (k : ℕ) : 0 < η k := h.2.1 k
/-- Positivity `0 < lam k` of the extragradient stepsizes. -/
theorem IsStrongMonotoneSchedule.lam_pos {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
    (h : IsStrongMonotoneSchedule L_F L_H μ α lam η) (k : ℕ) : 0 < lam k := (h.2.2.1 k).1
/-- Strict stepsize upper bound `lam k < 1 / ineIregLipConst L_F L_H η k`. -/
theorem IsStrongMonotoneSchedule.lam_lt {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
    (h : IsStrongMonotoneSchedule L_F L_H μ α lam η) (k : ℕ) :
    lam k < 1 / ineIregLipConst L_F L_H η k := (h.2.2.1 k).2
/-- Initial interval condition `α 0 ∈ Icc 0 1`. -/
theorem IsStrongMonotoneSchedule.alpha_zero_mem_Icc {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
    (h : IsStrongMonotoneSchedule L_F L_H μ α lam η) : α 0 ∈ Icc 0 1 := h.2.2.2.1
/-- Stepwise inertial contraction bound `α (k + 1) ≤ (1 - β_k) * α k`. -/
theorem IsStrongMonotoneSchedule.alpha_succ_le {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
    (h : IsStrongMonotoneSchedule L_F L_H μ α lam η) (k : ℕ) :
    α (k + 1) ≤ (1 - ineIregBeta L_F L_H μ lam η k) * α k := h.2.2.2.2 k
/-- Under `IsStrongMonotoneSchedule` with $L_F, L_H, \mu > 0$, every $\beta_k \in (0, 1)$. -/
theorem IsStrongMonotoneSchedule.beta_mem_Ioo {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
    (h : IsStrongMonotoneSchedule L_F L_H μ α lam η) (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hμ : 0 < μ) (k : ℕ) : ineIregBeta L_F L_H μ lam η k ∈ Ioo 0 1 :=
  ineIregBeta_mem_Ioo hLF hLH hμ (h.eta_pos k) (h.lam_pos k) (h.lam_lt k)
/-- Under `IsStrongMonotoneSchedule` with $L_F, L_H, \mu > 0$, every $\alpha_k \le 1$. -/
theorem IsStrongMonotoneSchedule.alpha_le_one {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
    (h : IsStrongMonotoneSchedule L_F L_H μ α lam η) (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hμ : 0 < μ) : ∀ k, α k ≤ 1
  | 0 => h.alpha_zero_mem_Icc.2
  | k + 1 => by
    have hβ := h.beta_mem_Ioo hLF hLH hμ k
    nlinarith [h.alpha_succ_le k, h.alpha_le_one hLF hLH hμ k, h.alpha_nonneg k, hβ.1, hβ.2]
/-- Under `IsStrongMonotoneSchedule` with $L_F, L_H, \mu > 0$, every $\alpha_k \in [0, 1]$. -/
theorem IsStrongMonotoneSchedule.alpha_mem_Icc {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
    (h : IsStrongMonotoneSchedule L_F L_H μ α lam η) (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hμ : 0 < μ) (k : ℕ) : α k ∈ Icc 0 1 :=
  ⟨h.alpha_nonneg k, h.alpha_le_one hLF hLH hμ k⟩

/-- Canonical boundary inertial sequence $\alpha_{k+1} = (1 - \beta_k) \alpha_k$. -/
noncomputable def ineIregMaxAlpha (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (α₀ : ℝ) : ℕ → ℝ
  | 0 => α₀
  | k + 1 => (1 - ineIregBeta L_F L_H μ lam η k) * ineIregMaxAlpha L_F L_H μ lam η α₀ k
/-- Initial value of `ineIregMaxAlpha`. -/
@[simp, grind =]
theorem ineIregMaxAlpha_zero (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (α₀ : ℝ) :
    ineIregMaxAlpha L_F L_H μ lam η α₀ 0 = α₀ := by rfl
/-- Successor recurrence of `ineIregMaxAlpha`. -/
@[simp, grind =]
theorem ineIregMaxAlpha_succ (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (α₀ : ℝ) (k : ℕ) :
    ineIregMaxAlpha L_F L_H μ lam η α₀ (k + 1) =
      (1 - ineIregBeta L_F L_H μ lam η k) * ineIregMaxAlpha L_F L_H μ lam η α₀ k := by rfl

/-- For any $\alpha_0 \in [0, 1]$, $\eta_k > 0$, and $0 < \lambda_k < 1 / L_k$, `ineIregMaxAlpha`
satisfies `IsStrongMonotoneSchedule`. -/
theorem isStrongMonotoneSchedule_ineIregMaxAlpha {L_F L_H μ : ℝ} {lam η : ℕ → ℝ} {α₀ : ℝ}
    (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ) (hη : ∀ k, 0 < η k)
    (hlam : ∀ k, 0 < lam k ∧ lam k < 1 / ineIregLipConst L_F L_H η k) (hα₀ : α₀ ∈ Icc 0 1) :
    IsStrongMonotoneSchedule L_F L_H μ (ineIregMaxAlpha L_F L_H μ lam η α₀) lam η := by
  refine ⟨fun k ↦ ?_, hη, hlam, hα₀, fun _ ↦ le_rfl⟩
  induction k with
  | zero => exact hα₀.1
  | succ k ih =>
    exact mul_nonneg (one_sub_ineIregBeta_pos hLF hLH hμ (hη k) (hlam k).1 (hlam k).2).le ih

/-- Any non-inertial sequence $\alpha_k = 0$ with $\eta_k > 0$ and $0 < \lambda_k < 1 / L_k$
satisfies `IsStrongMonotoneSchedule`. -/
theorem isStrongMonotoneSchedule_of_alpha_eq_zero {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ}
    (hα : ∀ k, α k = 0) (hη : ∀ k, 0 < η k)
    (hlam : ∀ k, 0 < lam k ∧ lam k < 1 / ineIregLipConst L_F L_H η k) :
    IsStrongMonotoneSchedule L_F L_H μ α lam η :=
  ⟨fun k ↦ (hα k).ge, hη, hlam, by rw [hα 0]; exact ⟨le_rfl, zero_le_one⟩,
    fun k ↦ by rw [hα (k + 1), hα k, mul_zero]⟩

section ContractedDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constrained quadratic lower bound
$\beta_k \|w_k - x\|^2 \le (1 - \lambda_k^2 L_k^2) \|w_k - y_k\|^2 +
2 \lambda_k \eta_k \mu \|y_k - x\|^2$. -/
theorem ineIregBeta_mul_norm_sub_sq_le {X Ω : Set E} {F H : E → E} {L_F L_H μ : ℝ}
    {α lam η : ℕ → ℝ} {x₀ x : E} {k : ℕ}
    (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ) (hη : 0 < η k)
    (hlam_pos : 0 < lam k) (hlam_lt : lam k < 1 / ineIregLipConst L_F L_H η k) :
    ineIregBeta L_F L_H μ lam η k * ‖ineIregW X Ω F H α lam η x₀ k - x‖ ^ 2 ≤
      (1 - lam k ^ 2 * ineIregLipConst L_F L_H η k ^ 2) *
          ‖ineIregW X Ω F H α lam η x₀ k - ineIregY X Ω F H α lam η x₀ k‖ ^ 2 +
        2 * lam k * η k * μ * ‖ineIregY X Ω F H α lam η x₀ k - x‖ ^ 2 := by
  set wk := ineIregW X Ω F H α lam η x₀ k; set yk := ineIregY X Ω F H α lam η x₀ k
  have ha := one_sub_sq_mul_ineIregLipConst_sq_pos hLF hLH hη hlam_pos.le hlam_lt
  have hb : 0 < 2 * lam k * η k * μ := by positivity
  have htri : ‖wk - x‖ ≤ ‖wk - yk‖ + ‖yk - x‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (wk - yk) (yk - x)
  rw [ineIregBeta_eq_mul_div_add hLF hLH hμ hη hlam_pos hlam_lt]
  exact (isLeast_quad_add_of_sum_ge ha.le hb.le (add_pos ha hb) (norm_nonneg (wk - x))).2
    ⟨‖wk - yk‖, norm_nonneg _, ‖yk - x‖, norm_nonneg _, htri, rfl⟩

/-- Contracted one-step descent inequality for `IneIREG` under $\mu$-strong monotonicity of $H$:
$2 \lambda_k \langle F(x), y_k - x \rangle + 2 \lambda_k \eta_k \langle H(x), y_k - x \rangle \le
(1 - \beta_k) \|w_k - x\|^2 - \|x_{k+1} - x\|^2$. -/
theorem ineIreg_one_sub_beta_mul_norm_sub_sq_sub_ge [CompleteSpace E] {X Ω domF domH : Set E}
    {F H : E → E} {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} {x₀ x : E} {k : ℕ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hη : 0 < η k) (hlam_pos : 0 < lam k)
    (hlam_lt : lam k < 1 / ineIregLipConst L_F L_H η k) (hx : x ∈ X) :
    2 * lam k * ⟪F x, ineIregY X Ω F H α lam η x₀ k - x⟫_ℝ +
      2 * lam k * η k * ⟪H x, ineIregY X Ω F H α lam η x₀ k - x⟫_ℝ ≤
      (1 - ineIregBeta L_F L_H μ lam η k) * ‖ineIregW X Ω F H α lam η x₀ k - x‖ ^ 2 -
        ‖ineIregX X Ω F H α lam η x₀ (k + 1) - x‖ ^ 2 := by
  have hdesc := ineIreg_norm_sub_sq_sub_ge_of_stronglyMonotone (α := α) (x₀ := x₀)
    hp hstrong hlam_pos.le hη.le hx
  have hquad := ineIregBeta_mul_norm_sub_sq_le (X := X) (Ω := Ω) (F := F) (H := H)
    (α := α) (x₀ := x₀) (x := x) hp.LF_pos hp.LH_pos hμ hη hlam_pos hlam_lt
  linarith

end ContractedDescent

end ContractionSchedule

/-! ### Cumulative contraction weights $p_k, p_{k-1}$ and weighted ergodic means -/

section WeightsAndErgodicMean

/-- Cumulative inverse-contraction weight $p_k = (\prod_{i=0}^k (1 - \beta_i))^{-1}$. -/
noncomputable def ineIregP (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range (k + 1), (1 - ineIregBeta L_F L_H μ lam η i))⁻¹
/-- Explicit product formula for `ineIregP`. -/
theorem ineIregP_def (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (k : ℕ) :
    ineIregP L_F L_H μ lam η k =
      (∏ i ∈ Finset.range (k + 1), (1 - ineIregBeta L_F L_H μ lam η i))⁻¹ := by rfl
/-- Shifted cumulative inverse-contraction weight
$p_{k-1} = (\prod_{i=0}^{k-1} (1 - \beta_i))^{-1}$ with $p_{-1} = 1$ at $k = 0$. -/
noncomputable def ineIregPPrev (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (1 - ineIregBeta L_F L_H μ lam η i))⁻¹
/-- Explicit product formula for `ineIregPPrev`. -/
theorem ineIregPPrev_def (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (k : ℕ) :
    ineIregPPrev L_F L_H μ lam η k =
      (∏ i ∈ Finset.range k, (1 - ineIregBeta L_F L_H μ lam η i))⁻¹ := by rfl
/-- Initial boundary value $p_{-1} = 1$. -/
@[simp, grind =]
theorem ineIregPPrev_zero (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) :
    ineIregPPrev L_F L_H μ lam η 0 = 1 := by simp [ineIregPPrev_def]
/-- Shift identity `ineIregPPrev ... (k + 1) = ineIregP ... k`. -/
@[simp, grind =]
theorem ineIregPPrev_succ (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (k : ℕ) :
    ineIregPPrev L_F L_H μ lam η (k + 1) = ineIregP L_F L_H μ lam η k := by rfl

/-- Fundamental recurrence identity $p_k (1 - \beta_k) = p_{k-1}$ under positive stepsizes. -/
theorem ineIregP_mul_one_sub_beta {L_F L_H μ : ℝ} {lam η : ℕ → ℝ} {k : ℕ}
    (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ) (hη : 0 < η k)
    (hlam_pos : 0 < lam k) (hlam_lt : lam k < 1 / ineIregLipConst L_F L_H η k) :
    ineIregP L_F L_H μ lam η k * (1 - ineIregBeta L_F L_H μ lam η k) =
      ineIregPPrev L_F L_H μ lam η k := by
  have hne := (one_sub_ineIregBeta_pos hLF hLH hμ hη hlam_pos hlam_lt).ne'
  rw [ineIregP_def, ineIregPPrev_def, Finset.prod_range_succ, mul_inv, mul_assoc,
    inv_mul_cancel₀ hne, mul_one]

/-- Positivity $0 < p_{k-1}$ under admissible regularization and stepsize sequences. -/
theorem ineIregPPrev_pos_of_forall {L_F L_H μ : ℝ} {lam η : ℕ → ℝ} (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hμ : 0 < μ) (hη : ∀ i, 0 < η i)
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1 / ineIregLipConst L_F L_H η i) (k : ℕ) :
    0 < ineIregPPrev L_F L_H μ lam η k := by
  rw [ineIregPPrev_def, inv_pos]
  exact Finset.prod_pos fun i _ ↦ one_sub_ineIregBeta_pos hLF hLH hμ (hη i) (hlam i).1 (hlam i).2

/-- Positivity $0 < p_k$ under admissible regularization and stepsize sequences. -/
theorem ineIregP_pos_of_forall {L_F L_H μ : ℝ} {lam η : ℕ → ℝ} (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hμ : 0 < μ) (hη : ∀ i, 0 < η i)
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1 / ineIregLipConst L_F L_H η i) (k : ℕ) :
    0 < ineIregP L_F L_H μ lam η k :=
  ineIregPPrev_pos_of_forall hLF hLH hμ hη hlam (k + 1)

/-- Positivity $0 < p_{k-1}$ under `IsStrongMonotoneSchedule`. -/
theorem ineIregPPrev_pos {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hμ : 0 < μ) (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η) (k : ℕ) :
    0 < ineIregPPrev L_F L_H μ lam η k :=
  ineIregPPrev_pos_of_forall hLF hLH hμ hsched.eta_pos
    (fun i ↦ ⟨hsched.lam_pos i, hsched.lam_lt i⟩) k

/-- Positivity $0 < p_k$ under `IsStrongMonotoneSchedule`. -/
theorem ineIregP_pos {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} (hLF : 0 < L_F) (hLH : 0 < L_H)
    (hμ : 0 < μ) (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η) (k : ℕ) :
    0 < ineIregP L_F L_H μ lam η k := ineIregPPrev_pos hLF hLH hμ hsched (k + 1)

/-- Stepwise decrease $p_k \alpha_{k+1} \le p_{k-1} \alpha_k$ under `IsStrongMonotoneSchedule`. -/
theorem ineIregP_mul_alpha_succ_le {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} (hLF : 0 < L_F)
    (hLH : 0 < L_H) (hμ : 0 < μ) (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η) (k : ℕ) :
    ineIregP L_F L_H μ lam η k * α (k + 1) ≤ ineIregPPrev L_F L_H μ lam η k * α k := by
  have h1 := mul_le_mul_of_nonneg_left (hsched.alpha_succ_le k)
    (ineIregP_pos hLF hLH hμ hsched k).le
  have hrec := ineIregP_mul_one_sub_beta hLF hLH hμ (hsched.eta_pos k) (hsched.lam_pos k)
    (hsched.lam_lt k)
  calc ineIregP L_F L_H μ lam η k * α (k + 1)
      ≤ ineIregP L_F L_H μ lam η k * ((1 - ineIregBeta L_F L_H μ lam η k) * α k) := h1
    _ = (ineIregP L_F L_H μ lam η k * (1 - ineIregBeta L_F L_H μ lam η k)) * α k := by ring
    _ = ineIregPPrev L_F L_H μ lam η k * α k := by rw [hrec]

/-- The weighted inertial sequence $k \mapsto p_{k-1} \alpha_k$ is nonincreasing (`Antitone`). -/
theorem antitone_ineIregPPrev_mul_alpha {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} (hLF : 0 < L_F)
    (hLH : 0 < L_H) (hμ : 0 < μ) (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η) :
    Antitone (fun k ↦ ineIregPPrev L_F L_H μ lam η k * α k) :=
  antitone_nat_of_succ_le fun k ↦ by
    simpa only [ineIregPPrev_succ] using ineIregP_mul_alpha_succ_le hLF hLH hμ hsched k

/-- Uniform upper bound $p_{k-1} \alpha_k \le 1$ under `IsStrongMonotoneSchedule`. -/
theorem ineIregPPrev_mul_alpha_le_one {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} (hLF : 0 < L_F)
    (hLH : 0 < L_H) (hμ : 0 < μ) (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η) (k : ℕ) :
    ineIregPPrev L_F L_H μ lam η k * α k ≤ 1 := by
  have h0 : ineIregPPrev L_F L_H μ lam η k * α k ≤ ineIregPPrev L_F L_H μ lam η 0 * α 0 :=
    antitone_ineIregPPrev_mul_alpha hLF hLH hμ hsched (Nat.zero_le k)
  rw [ineIregPPrev_zero, one_mul] at h0; exact h0.trans hsched.alpha_zero_mem_Icc.2

/-- Cumulative ergodic weight sum $\Lambda_k = \sum_{j=0}^{k-1} \lambda_j \eta_j p_j$. -/
noncomputable def ineIregStrongLambdaSum (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, lam j * η j * ineIregP L_F L_H μ lam η j
/-- Explicit summation formula for `ineIregStrongLambdaSum`. -/
theorem ineIregStrongLambdaSum_def (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) (k : ℕ) :
    ineIregStrongLambdaSum L_F L_H μ lam η k =
      ∑ j ∈ Finset.range k, lam j * η j * ineIregP L_F L_H μ lam η j := by rfl
/-- Zero-iteration value $\Lambda_0 = 0$. -/
@[simp, grind =]
theorem ineIregStrongLambdaSum_zero (L_F L_H μ : ℝ) (lam η : ℕ → ℝ) :
    ineIregStrongLambdaSum L_F L_H μ lam η 0 = 0 := by simp [ineIregStrongLambdaSum_def]

/-- Positivity $0 < \Lambda_k$ for $k \ge 1$ under `IsStrongMonotoneSchedule`. -/
theorem ineIregStrongLambdaSum_pos {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} {k : ℕ} (hLF : 0 < L_F)
    (hLH : 0 < L_H) (hμ : 0 < μ) (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η)
    (hk : 1 ≤ k) : 0 < ineIregStrongLambdaSum L_F L_H μ lam η k := by
  rw [ineIregStrongLambdaSum_def]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (mul_pos (hsched.lam_pos j) (hsched.eta_pos j))
    (ineIregP_pos hLF hLH hμ hsched j)) (Finset.nonempty_range_iff.mpr (by omega))

section ErgodicIterate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted ergodic mean $\overline{y}_k = \Lambda_k^{-1} \sum_{j=0}^{k-1}
(\lambda_j \eta_j p_j) y_j$ of the midpoint iterates generated by `IneIREG`. -/
noncomputable def ineIregStrongErgodicY (X Ω : Set E) (F H : E → E) (L_F L_H μ : ℝ)
    (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  (ineIregStrongLambdaSum L_F L_H μ lam η k)⁻¹ •
    ∑ j ∈ Finset.range k,
      (lam j * η j * ineIregP L_F L_H μ lam η j) • ineIregY X Ω F H α lam η x₀ j

/-- Explicit formula for `ineIregStrongErgodicY`. -/
theorem ineIregStrongErgodicY_def (X Ω : Set E) (F H : E → E) (L_F L_H μ : ℝ)
    (α lam η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k =
      (ineIregStrongLambdaSum L_F L_H μ lam η k)⁻¹ •
        ∑ j ∈ Finset.range k,
          (lam j * η j * ineIregP L_F L_H μ lam η j) • ineIregY X Ω F H α lam η x₀ j := by rfl

private theorem inner_ineIregStrongErgodicY_sub {X Ω : Set E} {F H : E → E} {L_F L_H μ : ℝ}
    {α lam η : ℕ → ℝ} {x₀ : E} {k : ℕ}
    (hΛ : ineIregStrongLambdaSum L_F L_H μ lam η k ≠ 0) (v x : E) :
    ⟪v, ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k - x⟫_ℝ =
      (ineIregStrongLambdaSum L_F L_H μ lam η k)⁻¹ * ∑ j ∈ Finset.range k,
        lam j * η j * ineIregP L_F L_H μ lam η j * ⟪v, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ := by
  set Λ := ineIregStrongLambdaSum L_F L_H μ lam η k
  set w : ℕ → ℝ := fun j ↦ lam j * η j * ineIregP L_F L_H μ lam η j
  have hx_eq : x = Λ⁻¹ • ∑ j ∈ Finset.range k, w j • x := by
    rw [← Finset.sum_smul, show ∑ j ∈ Finset.range k, w j = Λ by rfl, smul_smul,
      inv_mul_cancel₀ hΛ, one_smul]
  have hdiff : ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k - x =
      Λ⁻¹ • ∑ j ∈ Finset.range k, w j • (ineIregY X Ω F H α lam η x₀ j - x) := by
    rw [ineIregStrongErgodicY_def]; conv_lhs => rw [hx_eq]
    change Λ⁻¹ • (∑ j ∈ Finset.range k, w j • ineIregY X Ω F H α lam η x₀ j) - _ = _
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (Λ⁻¹ • ·) (Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm)
  rw [hdiff, real_inner_smul_right, inner_sum]
  exact congrArg (Λ⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_right _ _ _)

/-- For $k \ge 1$, the weighted ergodic mean $\overline{y}_k$ belongs to the convex set $X$. -/
theorem ineIregStrongErgodicY_mem [CompleteSpace E] {X Ω : Set E} {F H : E → E}
    {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {k : ℕ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hLF : 0 < L_F) (hLH : 0 < L_H) (hμ : 0 < μ)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η) (hk : 1 ≤ k) :
    ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k ∈ X := by
  have hΛ_pos := ineIregStrongLambdaSum_pos hLF hLH hμ hsched hk
  rw [ineIregStrongErgodicY_def, Finset.smul_sum]; simp_rw [smul_smul]
  refine hX_conv.sum_mem (fun j _ ↦ ?_) ?_ (fun j _ ↦ ineIregY_mem hX_ne hX_closed hX_conv j)
  · have := ineIregP_pos hLF hLH hμ hsched j
    have := hsched.lam_pos j; have := hsched.eta_pos j; positivity
  · rw [← Finset.mul_sum, ← ineIregStrongLambdaSum_def, inv_mul_cancel₀ hΛ_pos.ne']

end ErgodicIterate

end WeightsAndErgodicMean

/-! ### General optimality and feasibility bounds under strong monotonicity -/

section OptimalityAndFeasibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem sum_weighted_lyapunov_telescope {X Ω : Set E} {F H : E → E}
    {α lam η q : ℕ → ℝ} {x₀ x : E} {k : ℕ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hx₀ : x₀ ∈ X) (hxX : x ∈ X) (hα0 : α 0 ∈ Icc 0 1) (hα_nonneg : ∀ j, 0 ≤ α j)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_anti : ∀ j, q (j + 1) * α (j + 1) ≤ q j * α j) :
    ∑ j ∈ Finset.range k,
        (q j * (ineIregPhi X Ω F H α lam η x₀ x j +
          α j * (ineIregPhi X Ω F H α lam η x₀ x j - ineIregPhiPrev X Ω F H α lam η x₀ x j) +
          ineIregDelta X Ω F H α lam η x₀ j) -
        q (j + 1) * ineIregPhi X Ω F H α lam η x₀ x (j + 1)) ≤
      q 0 * Metric.diam X ^ 2 +
        ∑ j ∈ Finset.range k, q j * ineIregDelta X Ω F H α lam η x₀ j := by
  set D2 : ℝ := Metric.diam X ^ 2
  let A : ℕ → ℝ := fun j ↦ q j * ineIregPhi X Ω F H α lam η x₀ x j
  let B : ℕ → ℝ := fun j ↦ q j * α j * ineIregPhiPrev X Ω F H α lam η x₀ x j
  let C : ℕ → ℝ := fun j ↦ q j * α j * D2
  have hstep : ∀ j ∈ Finset.range k,
      q j * (ineIregPhi X Ω F H α lam η x₀ x j +
          α j * (ineIregPhi X Ω F H α lam η x₀ x j - ineIregPhiPrev X Ω F H α lam η x₀ x j) +
          ineIregDelta X Ω F H α lam η x₀ j) -
        q (j + 1) * ineIregPhi X Ω F H α lam η x₀ x (j + 1) ≤
      (A j - A (j + 1)) + (B (j + 1) - B j) + (C j - C (j + 1)) +
        q j * ineIregDelta X Ω F H α lam η x₀ j := fun j _ ↦ by
    have hφj_le := ineIregPhi_le_diam_sq (F := F) (H := H) (α := α) (lam := lam) (η := η) (Ω := Ω)
      hX_closed hX_conv hX_bdd hx₀ hxX j
    have hprod := mul_le_mul_of_nonneg_left hφj_le (sub_nonneg.mpr (hq_anti j))
    dsimp only [A, B, C]; rw [ineIregPhiPrev_succ]; linarith
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_range_sub' A k, Finset.sum_range_sub B k, Finset.sum_range_sub' C k] at hsum
  dsimp only [A, B, C] at hsum; rw [ineIregPhiPrev_zero_eq_ineIregPhi_zero] at hsum
  have hφ0_le := ineIregPhi_le_diam_sq (F := F) (H := H) (α := α) (lam := lam) (η := η) (Ω := Ω)
    hX_closed hX_conv hX_bdd hx₀ hxX 0
  have hφPrev_k_le := ineIregPhiPrev_le_diam_sq (F := F) (H := H) (α := α) (lam := lam) (η := η)
    (Ω := Ω) hX_closed hX_conv hX_bdd hx₀ hxX k
  have h1 := mul_le_mul_of_nonneg_left hφ0_le (mul_nonneg (hq_nonneg 0) (sub_nonneg.mpr hα0.2))
  have h2 := mul_nonneg (hq_nonneg k) (ineIregPhi_nonneg X Ω F H α lam η x₀ x k)
  have h3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq_nonneg k) (hα_nonneg k))
    (sub_nonpos.mpr hφPrev_k_le)
  linarith

/-- General optimality dual-gap bounds for `IneIREG` under $\mu$-strong monotonicity of $H$:
$-B_H \, \mathrm{dist}(\overline{y}_k, Q) \le \mathrm{Gap}(\overline{y}_k, H, Q) \le
\frac{1}{\Lambda_k} \frac{\mathrm{diam}(X)^2 + \sum_{j=0}^{k-1} p_{j-1} \delta_j}{2}$ for
$k \ge 1$. -/
theorem ineIregStrong_optimality_bounds {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {k : ℕ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hμ : 0 < μ) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η) (hk : 1 ≤ k) :
    -opNormSup H (lowerLevelSolSet X F) *
        Metric.infDist (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k)
          (lowerLevelSolSet X F) ≤
      dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap H (lowerLevelSolSet X F) (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤
      1 / ineIregStrongLambdaSum L_F L_H μ lam η k *
        ((Metric.diam X ^ 2 +
          ∑ j ∈ Finset.range k,
            ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j) / 2) := by
  refine ⟨neg_opNormSup_mul_infDist_le_dualGap_of_isBounded_of_lipschitz hp.solSet_nonempty
    (isBounded_lowerLevelSolSet hX_bdd F) hp.solSet_subset_domH hp.LH_pos.le hp.lipH _, ?_⟩
  have hΛ_pos := ineIregStrongLambdaSum_pos hp.LF_pos hp.LH_pos hμ hsched hk
  refine dualGap_le_of_forall_le hp.solSet_nonempty fun x hxQ ↦ ?_
  have hxVI := GameTheory.isVariationalInequalitySol_iff.mp (mem_lowerLevelSolSet_iff.mp hxQ)
  have hxX : x ∈ X := hxVI.1
  set p := ineIregP L_F L_H μ lam η; set pPrev := ineIregPPrev L_F L_H μ lam η
  have hstep : ∀ j ∈ Finset.range k,
      2 * (lam j * η j * p j * ⟪H x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ) ≤
        pPrev j * (ineIregPhi X Ω F H α lam η x₀ x j +
          α j * (ineIregPhi X Ω F H α lam η x₀ x j - ineIregPhiPrev X Ω F H α lam η x₀ x j) +
          ineIregDelta X Ω F H α lam η x₀ j) -
        pPrev (j + 1) * ineIregPhi X Ω F H α lam η x₀ x (j + 1) := fun j _ ↦ by
    have hyj_X := ineIregY_mem hp.X_nonempty hp.X_isClosed hp.X_convex (x₀ := x₀)
      (F := F) (H := H) (α := α) (lam := lam) (η := η) (Ω := Ω) j
    have hlam_pos := hsched.lam_pos j
    have hcor := ineIreg_one_sub_beta_mul_norm_sub_sq_sub_ge (α := α) (x₀ := x₀)
      hp hμ hstrong (hsched.eta_pos j) hlam_pos (hsched.lam_lt j) hxX
    have hF_nonneg : 0 ≤ 2 * lam j * ⟪F x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ :=
      mul_nonneg (by positivity) (hxVI.2 _ hyj_X)
    have hH_step : 2 * lam j * η j * ⟪H x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ ≤
        (1 - ineIregBeta L_F L_H μ lam η j) * ‖ineIregW X Ω F H α lam η x₀ j - x‖ ^ 2 -
          ineIregPhi X Ω F H α lam η x₀ x (j + 1) := by rw [ineIregPhi_def]; linarith
    have hmul := mul_le_mul_of_nonneg_left hH_step
      (ineIregP_pos hp.LF_pos hp.LH_pos hμ hsched j).le
    have hp_rec : p j * (1 - ineIregBeta L_F L_H μ lam η j) = pPrev j :=
      ineIregP_mul_one_sub_beta hp.LF_pos hp.LH_pos hμ (hsched.eta_pos j) hlam_pos
        (hsched.lam_lt j)
    have hw_eq := norm_ineIregW_sub_sq X Ω F H α lam η x₀ x j
    have hp_succ : pPrev (j + 1) = p j := ineIregPPrev_succ L_F L_H μ lam η j
    have halg : p j * ((1 - ineIregBeta L_F L_H μ lam η j) *
          ‖ineIregW X Ω F H α lam η x₀ j - x‖ ^ 2 - ineIregPhi X Ω F H α lam η x₀ x (j + 1)) =
        pPrev j * (ineIregPhi X Ω F H α lam η x₀ x j +
          α j * (ineIregPhi X Ω F H α lam η x₀ x j - ineIregPhiPrev X Ω F H α lam η x₀ x j) +
          ineIregDelta X Ω F H α lam η x₀ j) -
        pPrev (j + 1) * ineIregPhi X Ω F H α lam η x₀ x (j + 1) := by
      rw [hp_succ, ← hw_eq, ← hp_rec]; ring
    linarith
  have hsum := Finset.sum_le_sum hstep; rw [← Finset.mul_sum] at hsum
  have htel := sum_weighted_lyapunov_telescope (X := X) (Ω := Ω) (F := F) (H := H)
    (α := α) (lam := lam) (η := η) (q := pPrev) (x₀ := x₀) (x := x) (k := k)
    hp.X_isClosed hp.X_convex hX_bdd hx₀ hxX hsched.alpha_zero_mem_Icc hsched.alpha_nonneg
    (fun j ↦ (ineIregPPrev_pos hp.LF_pos hp.LH_pos hμ hsched j).le)
    (fun j ↦ by simpa only [pPrev, ineIregPPrev_succ] using
      ineIregP_mul_alpha_succ_le hp.LF_pos hp.LH_pos hμ hsched j)
  rw [show pPrev 0 = 1 from ineIregPPrev_zero L_F L_H μ lam η, one_mul] at htel
  rw [inner_ineIregStrongErgodicY_sub hΛ_pos.ne' (H x) x, one_div]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hΛ_pos.le)

/-- General feasibility dual-gap bounds for `IneIREG` under $\mu$-strong monotonicity of $H$ and a
nonincreasing regularization sequence $\eta_k$ for $k \ge 1$. -/
theorem ineIregStrong_feasibility_bounds {X Ω domF domH : Set E} {F H : E → E}
    {L_F L_H μ : ℝ} {α lam η : ℕ → ℝ} {x₀ : E} {k : ℕ}
    (hp : IsBilevelVIP X Ω domF domH F H L_F L_H) (hX_bdd : Bornology.IsBounded X) (hx₀ : x₀ ∈ X)
    (hμ : 0 < μ) (hstrong : GameTheory.IsStronglyMonotoneOperatorOn domH μ H)
    (hsched : IsStrongMonotoneSchedule L_F L_H μ α lam η) (hη_anti : Antitone η) (hk : 1 ≤ k) :
    0 ≤ dualGap F X (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ∧
    dualGap F X (ineIregStrongErgodicY X Ω F H L_F L_H μ α lam η x₀ k) ≤
      1 / (2 * ineIregStrongLambdaSum L_F L_H μ lam η k) *
        (η 0 * Metric.diam X ^ 2 +
          (∑ j ∈ Finset.range k,
            η j * ineIregPPrev L_F L_H μ lam η j * ineIregDelta X Ω F H α lam η x₀ j) +
          2 * (∑ j ∈ Finset.range k, lam j * η j ^ 2 * ineIregP L_F L_H μ lam η j) *
            opNormSup H X * Metric.diam X) := by
  have hybar_mem := ineIregStrongErgodicY_mem (Ω := Ω) (F := F) (H := H) (x₀ := x₀)
    hp.X_nonempty hp.X_isClosed hp.X_convex hp.LF_pos hp.LH_pos hμ hsched hk
  refine ⟨dualGap_nonneg_of_mem_of_isBounded_of_lipschitz hX_bdd hp.X_subset_domF hp.LF_pos.le
    hp.lipF hybar_mem, ?_⟩
  have hΛ_pos := ineIregStrongLambdaSum_pos hp.LF_pos hp.LH_pos hμ hsched hk
  refine dualGap_le_of_forall_le hp.X_nonempty fun x hxX ↦ ?_
  have hHx_le := norm_le_opNormSup_of_isBounded_of_lipschitz hX_bdd hp.X_subset_domH
    hp.LH_pos.le hp.lipH hxX
  set p := ineIregP L_F L_H μ lam η; set pPrev := ineIregPPrev L_F L_H μ lam η
  let q : ℕ → ℝ := fun j ↦ η j * pPrev j
  set CH := opNormSup H X; set D := Metric.diam X
  have hstep : ∀ j ∈ Finset.range k,
      2 * (lam j * η j * p j * ⟪F x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ) ≤
        (q j * (ineIregPhi X Ω F H α lam η x₀ x j +
          α j * (ineIregPhi X Ω F H α lam η x₀ x j - ineIregPhiPrev X Ω F H α lam η x₀ x j) +
          ineIregDelta X Ω F H α lam η x₀ j) -
        q (j + 1) * ineIregPhi X Ω F H α lam η x₀ x (j + 1)) +
        2 * (lam j * η j ^ 2 * p j) * CH * D := fun j _ ↦ by
    set yj := ineIregY X Ω F H α lam η x₀ j
    have hyj_X : yj ∈ X := ineIregY_mem hp.X_nonempty hp.X_isClosed hp.X_convex j
    have hdist_le : ‖yj - x‖ ≤ D := by
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hX_bdd hyj_X hxX
    have hcs : -⟪H x, yj - x⟫_ℝ ≤ CH * D :=
      (by simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-H x) (yj - x) :
        -⟪H x, yj - x⟫_ℝ ≤ ‖H x‖ * ‖yj - x‖).trans
        (mul_le_mul hHx_le hdist_le (norm_nonneg _) (opNormSup_nonneg H X))
    have hlam_pos := hsched.lam_pos j; have hη_pos := hsched.eta_pos j
    have hcor := ineIreg_one_sub_beta_mul_norm_sub_sq_sub_ge (α := α) (x₀ := x₀)
      hp hμ hstrong hη_pos hlam_pos (hsched.lam_lt j) hxX
    have hH_bound := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * lam j * η j by positivity)
    have hF_step : 2 * lam j * ⟪F x, yj - x⟫_ℝ ≤
        (1 - ineIregBeta L_F L_H μ lam η j) * ‖ineIregW X Ω F H α lam η x₀ j - x‖ ^ 2 -
          ineIregPhi X Ω F H α lam η x₀ x (j + 1) + 2 * lam j * η j * (CH * D) := by
      rw [ineIregPhi_def]; linarith
    have hpj_pos : 0 < p j := ineIregP_pos hp.LF_pos hp.LH_pos hμ hsched j
    have hmul := mul_le_mul_of_nonneg_left hF_step (mul_pos hη_pos hpj_pos).le
    have hp_rec : p j * (1 - ineIregBeta L_F L_H μ lam η j) = pPrev j :=
      ineIregP_mul_one_sub_beta hp.LF_pos hp.LH_pos hμ hη_pos hlam_pos (hsched.lam_lt j)
    have hw_eq := norm_ineIregW_sub_sq X Ω F H α lam η x₀ x j
    have hdrop : q (j + 1) * ineIregPhi X Ω F H α lam η x₀ x (j + 1) ≤
        η j * p j * ineIregPhi X Ω F H α lam η x₀ x (j + 1) := by
      dsimp only [q]; rw [show pPrev (j + 1) = p j from ineIregPPrev_succ L_F L_H μ lam η j]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hη_anti (Nat.le_succ j)) hpj_pos.le)
        (ineIregPhi_nonneg X Ω F H α lam η x₀ x (j + 1))
    have halg : (η j * p j) * ((1 - ineIregBeta L_F L_H μ lam η j) *
          ‖ineIregW X Ω F H α lam η x₀ j - x‖ ^ 2 - ineIregPhi X Ω F H α lam η x₀ x (j + 1) +
          2 * lam j * η j * (CH * D)) =
        q j * (ineIregPhi X Ω F H α lam η x₀ x j +
          α j * (ineIregPhi X Ω F H α lam η x₀ x j - ineIregPhiPrev X Ω F H α lam η x₀ x j) +
          ineIregDelta X Ω F H α lam η x₀ j) -
        η j * p j * ineIregPhi X Ω F H α lam η x₀ x (j + 1) +
        2 * (lam j * η j ^ 2 * p j) * CH * D := by
      dsimp only [q]; rw [← hw_eq, ← hp_rec]; ring
    linarith
  have hsum := Finset.sum_le_sum hstep; rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have htel := sum_weighted_lyapunov_telescope (X := X) (Ω := Ω) (F := F) (H := H)
    (α := α) (lam := lam) (η := η) (q := q) (x₀ := x₀) (x := x) (k := k)
    hp.X_isClosed hp.X_convex hX_bdd hx₀ hxX hsched.alpha_zero_mem_Icc hsched.alpha_nonneg
    (fun j ↦ mul_nonneg (hsched.eta_pos j).le
      (ineIregPPrev_pos hp.LF_pos hp.LH_pos hμ hsched j).le)
    (fun j ↦ by
      dsimp only [q]; rw [show pPrev (j + 1) = p j from ineIregPPrev_succ L_F L_H μ lam η j]
      have h1 := mul_le_mul_of_nonneg_left (ineIregP_mul_alpha_succ_le hp.LF_pos hp.LH_pos hμ
        hsched j) (hsched.eta_pos (j + 1)).le
      have h2 := mul_le_mul_of_nonneg_right (hη_anti (Nat.le_succ j))
        (mul_nonneg (ineIregPPrev_pos hp.LF_pos hp.LH_pos hμ hsched j).le (hsched.alpha_nonneg j))
      linarith)
  rw [show q 0 = η 0 by dsimp only [q, pPrev]; rw [ineIregPPrev_zero, mul_one]] at htel
  have hfac_sum : ∑ j ∈ Finset.range k, 2 * (lam j * η j ^ 2 * p j) * CH * D =
      2 * (∑ j ∈ Finset.range k, lam j * η j ^ 2 * p j) * CH * D := by
    simp_rw [show ∀ j, 2 * (lam j * η j ^ 2 * p j) * CH * D =
      (lam j * η j ^ 2 * p j) * (2 * CH * D) from fun _ ↦ by ring, ← Finset.sum_mul]; ring
  have hsum_bound : 2 * ∑ j ∈ Finset.range k,
      lam j * η j * p j * ⟪F x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ ≤
      η 0 * D ^ 2 + (∑ j ∈ Finset.range k, η j * pPrev j * ineIregDelta X Ω F H α lam η x₀ j) +
        2 * (∑ j ∈ Finset.range k, lam j * η j ^ 2 * p j) * CH * D := by
    dsimp only [q] at htel; linarith
  rw [inner_ineIregStrongErgodicY_sub hΛ_pos.ne' (F x) x, show (ineIregStrongLambdaSum L_F L_H μ
    lam η k)⁻¹ * (∑ j ∈ Finset.range k, lam j * η j * p j *
      ⟪F x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ) =
    1 / (2 * ineIregStrongLambdaSum L_F L_H μ lam η k) *
      (2 * ∑ j ∈ Finset.range k, lam j * η j * p j *
        ⟪F x, ineIregY X Ω F H α lam η x₀ j - x⟫_ℝ) by field_simp [hΛ_pos.ne']]
  exact mul_le_mul_of_nonneg_left hsum_bound (by positivity)

end OptimalityAndFeasibility

end Papers.arxiv_2507_16640
