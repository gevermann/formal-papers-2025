module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurgül Gökgöz, "Generalized Chebyshev
   Acceleration", arXiv:2504.18465, https://arxiv.org/abs/2504.18465v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18465.SemiIterative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 2: Chebyshev Acceleration (`arXiv:2504.18465v1`)

This module formalizes the general Chebyshev acceleration theory of Section 2 (*Chebyshev
Acceleration*) of Nurgül Gökgöz, *Generalized Chebyshev Acceleration* (`arXiv:2504.18465v1`,
`chebyacc.tex:130–152`):

* Classical Chebyshev polynomials $C_m = T_m$ (`Polynomial.Chebyshev.T`), their cosine
  functional equation `chebyshev_T_eval_cos` ($C_m(\cos\theta) = \cos(m\theta)$), low-degree
  expressions `chebyshev_T_initial_values` ($C_0(t) = 1$, $C_1(t) = t$, $C_2(t) = 2t^2 - 1$),
  and three-term recurrences `chebyshev_T_recurrence` and `chebyshev_T_eval_recurrence`
  ($C_m(t) = 2t C_{m-1}(t) - C_{m-2}(t)$ for $m \ge 2$).
* Lower bound `one_le_chebyshev_T_eval_of_one_le` ($C_m(t) \ge 1$ for $t \ge 1$) and positivity
  and non-vanishing `chebyshev_T_eval_inv_pos` and `chebyshev_T_eval_inv_ne_zero` of
  $C_m(1/\rho)$ for $0 < \rho < 1$.
* Equation `(2.1)` (`\label{pm}`, `chebyacc.tex:134–145`): the normalized Chebyshev
  semi-iterative polynomial `chebyshevSemiIterPoly` ($p_m(\lambda) = C_m(\lambda/\rho) /
  C_m(1/\rho)$), its API (`chebyshevSemiIterPoly_def`, `eval_chebyshevSemiIterPoly`,
  `chebyshevSemiIterPoly_zero`, `chebyshevSemiIterPoly_one`, `eval_one_chebyshevSemiIterPoly`,
  `eval_chebyshev_T_inv_mul_chebyshevSemiIterPoly`, `chebyshevSemiIterPoly_mul_eval_recurrence`),
  minimax bound `abs_eval_chebyshevSemiIterPoly_le` on $[-\rho, \rho]$, and divided
  recurrences `chebyshevSemiIterPoly_recurrence` and `chebyshevSemiIterPoly_eval_recurrence`
  using coefficients `chebyshevCoeff1` (`chebyshevCoeff1_def`) and `chebyshevCoeff2`
  (`chebyshevCoeff2_def`) satisfying `chebyshevCoeff_sub_eq_one`.
* Error vector `chebyshevError` (`chebyshevError_def`, `chebyshevError_zero`,
  `chebyshevError_one`, `chebyshevError_recurrence`) and counterexamples
  `printed_chebyshevSemiIter_line144_counterexample` and
  `printed_chebyshevError_line146_counterexample` to the omitted $1/\rho$ factor in the
  unnumbered intermediate displays at `chebyacc.tex:144, 146`.
* Equation `(2.2)` (`\label{itercheby}`, `chebyacc.tex:148–152`): the two-step Chebyshev
  semi-iterative process `chebyshevAccelIter` (`chebyshevAccelIter_zero`,
  `chebyshevAccelIter_one`, `chebyshevAccelIter_add_two`, `chebyshevAccelIter_recurrence`),
  fixed-point preservation `chebyshevAccelIter_fixedPoint`, error identification
  `sub_chebyshevAccelIter_eq_chebyshevError`, and convergence `tendsto_chebyshevAccelIter`.
-/

public section

namespace Papers.arxiv_2504_18465

open Matrix Polynomial Filter Topology

/-! ### Classical Chebyshev polynomials $C_m$ and scaled semi-iterative polynomials $p_m$
(Eq. `(2.1)`, `chebyacc.tex:133–145`) -/

/-- Functional equation $C_m(\cos\theta) = \cos(m\theta)$ for the $m$-th Chebyshev polynomial
$C_m = T_m$ (`chebyacc.tex:138`). -/
theorem chebyshev_T_eval_cos (m : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ m).eval (Real.cos θ) = Real.cos (m * θ) := by
  simp

/-- Explicit evaluations of the first three Chebyshev polynomials:
$C_0(t) = 1$, $C_1(t) = t$, $C_2(t) = 2t^2 - 1$ (`chebyacc.tex:139`). -/
theorem chebyshev_T_initial_values (t : ℝ) :
    (Polynomial.Chebyshev.T ℝ 0).eval t = 1 ∧
    (Polynomial.Chebyshev.T ℝ 1).eval t = t ∧
    (Polynomial.Chebyshev.T ℝ 2).eval t = 2 * t ^ 2 - 1 := by
  refine ⟨by simp, by simp, ?_⟩
  simp only [Polynomial.Chebyshev.T_two, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X,
    eval_one]

/-- Three-term recurrence relation $C_m(t) = 2t C_{m-1}(t) - C_{m-2}(t)$ for $m \ge 2$
(`chebyacc.tex:140`). -/
theorem chebyshev_T_recurrence {m : ℕ} (hm : 2 ≤ m) :
    Polynomial.Chebyshev.T ℝ m =
      2 * Polynomial.X * Polynomial.Chebyshev.T ℝ (m - 1 : ℕ) -
        Polynomial.Chebyshev.T ℝ (m - 2 : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : 2 + k - 1 = k + 1 := by omega
  have h2 : 2 + k - 2 = k := by omega
  rw [h1, h2]
  simp [add_comm 2 k]

/-- Pointwise evaluation form of the Chebyshev recurrence $C_m(t) = 2t C_{m-1}(t) - C_{m-2}(t)$
for $m \ge 2$ (`chebyacc.tex:140`). -/
theorem chebyshev_T_eval_recurrence {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    (Polynomial.Chebyshev.T ℝ m).eval t =
      2 * t * (Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).eval t -
        (Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).eval t := by
  rw [chebyshev_T_recurrence hm]
  simp [mul_assoc]

private lemma chebyshev_T_eval_ge_one_and_mono {t : ℝ} (ht : 1 ≤ t) :
    ∀ m : ℕ, 1 ≤ (Polynomial.Chebyshev.T ℝ m).eval t ∧
      (Polynomial.Chebyshev.T ℝ m).eval t ≤ (Polynomial.Chebyshev.T ℝ (m + 1)).eval t
  | 0 => by simp [ht]
  | m + 1 => by
    obtain ⟨h1, hmono⟩ := chebyshev_T_eval_ge_one_and_mono ht m
    have hge1 : 1 ≤ (Polynomial.Chebyshev.T ℝ (m + 1)).eval t := h1.trans hmono
    refine ⟨hge1, ?_⟩
    have hm2 : 2 ≤ m + 2 := by omega
    have hrec := chebyshev_T_eval_recurrence hm2 t
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 2 - 2 = m := by omega
    rw [hsub1, hsub2] at hrec
    have hcast2 : ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 := Nat.cast_succ (m + 1)
    have hcast1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_succ m
    rw [← hcast2, hrec]
    rw [hcast1]
    nlinarith

/-- For $t \ge 1$ and every $m \in \mathbb{N}$, $C_m(t) \ge 1$. -/
theorem one_le_chebyshev_T_eval_of_one_le {t : ℝ} (ht : 1 ≤ t) (m : ℕ) :
    1 ≤ (Polynomial.Chebyshev.T ℝ m).eval t :=
  (chebyshev_T_eval_ge_one_and_mono ht m).1

/-- For $0 < \rho < 1$ and every $m \in \mathbb{N}$, $C_m(1/\rho) \ge 1 > 0$, so the denominator
$C_m(1/\rho)$ in Equation `(2.1)` is strictly positive and nonzero (`chebyacc.tex:133–136`). -/
theorem chebyshev_T_eval_inv_pos {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (m : ℕ) :
    0 < (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) := by
  have ht : 1 ≤ 1 / ρ := by
    rw [one_div]
    exact le_of_lt ((one_lt_inv₀ hρ_pos).mpr hρ_lt)
  linarith [one_le_chebyshev_T_eval_of_one_le ht m]

/-- Non-vanishing of $C_m(1/\rho)$ for $0 < \rho < 1$. -/
theorem chebyshev_T_eval_inv_ne_zero {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) ≠ 0 :=
  (chebyshev_T_eval_inv_pos hρ_pos hρ_lt m).ne'

/-- Equation `(2.1)` (`\label{pm}`, `chebyacc.tex:134–136`): the Chebyshev semi-iterative
polynomial $p_m(\lambda) = C_m(\lambda/\rho) / C_m(1/\rho)$. -/
noncomputable def chebyshevSemiIterPoly (ρ : ℝ) (m : ℕ) : Polynomial ℝ :=
  Polynomial.C (((Polynomial.Chebyshev.T ℝ m).eval (1 / ρ))⁻¹) *
    (Polynomial.Chebyshev.T ℝ m).comp (Polynomial.C (1 / ρ) * Polynomial.X)

/-- Definitional expansion of `chebyshevSemiIterPoly`. -/
theorem chebyshevSemiIterPoly_def (ρ : ℝ) (m : ℕ) :
    chebyshevSemiIterPoly ρ m =
      Polynomial.C (((Polynomial.Chebyshev.T ℝ m).eval (1 / ρ))⁻¹) *
        (Polynomial.Chebyshev.T ℝ m).comp (Polynomial.C (1 / ρ) * Polynomial.X) := by
  rfl

/-- Pointwise evaluation of `chebyshevSemiIterPoly` reproduces
$p_m(\lambda) = \frac{C_m(\lambda/\rho)}{C_m(1/\rho)}$ (Equation `(2.1)`,
`chebyacc.tex:134–136`). -/
@[simp]
theorem eval_chebyshevSemiIterPoly (ρ : ℝ) (m : ℕ) (μ : ℝ) :
    (chebyshevSemiIterPoly ρ m).eval μ =
      (Polynomial.Chebyshev.T ℝ m).eval (μ / ρ) /
        (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) := by
  rw [chebyshevSemiIterPoly_def, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    one_div_mul_eq_div ρ μ, div_eq_inv_mul (eval (μ / ρ) _)]

/-- At $m = 0$, $p_0(\lambda) = 1$. -/
@[simp]
theorem chebyshevSemiIterPoly_zero (ρ : ℝ) :
    chebyshevSemiIterPoly ρ 0 = 1 := by
  simp [chebyshevSemiIterPoly_def]

/-- At $m = 1$, for $\rho \ne 0$, $p_1(\lambda) = \lambda$. -/
@[simp]
theorem chebyshevSemiIterPoly_one {ρ : ℝ} (hρ : ρ ≠ 0) :
    chebyshevSemiIterPoly ρ 1 = Polynomial.X := by
  rw [chebyshevSemiIterPoly_def, Nat.cast_one, Polynomial.Chebyshev.T_one, eval_X, X_comp,
    ← mul_assoc, ← C_mul, inv_mul_cancel₀ (one_div_ne_zero hρ), C_1, one_mul]

/-- Normalization $p_m(1) = 1$ satisfying the semi-iterative consistency restriction `(1.6)`
whenever $0 < \rho < 1$ (`chebyacc.tex:137`). -/
theorem eval_one_chebyshevSemiIterPoly {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (m : ℕ) :
    (chebyshevSemiIterPoly ρ m).eval 1 = 1 := by
  rw [eval_chebyshevSemiIterPoly]
  exact div_self (chebyshev_T_eval_inv_ne_zero hρ_pos hρ_lt m)

/-- Product identity $C_m(1/\rho) p_m(\lambda) = C_m(\lambda/\rho)$ for $0 < \rho < 1$
(`chebyacc.tex:141`). -/
theorem eval_chebyshev_T_inv_mul_chebyshevSemiIterPoly {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (m : ℕ) (μ : ℝ) :
    (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) * (chebyshevSemiIterPoly ρ m).eval μ =
      (Polynomial.Chebyshev.T ℝ m).eval (μ / ρ) := by
  rw [eval_chebyshevSemiIterPoly]
  exact mul_div_cancel₀ _ (chebyshev_T_eval_inv_ne_zero hρ_pos hρ_lt m)

/-- Unscaled Chebyshev semi-iterative polynomial recurrence (`chebyacc.tex:142`): for $m \ge 2$ and
$0 < \rho < 1$,
$$p_m(\lambda) C_m(1/\rho) = 2\frac{\lambda}{\rho} C_{m-1}(1/\rho) p_{m-1}(\lambda) -
C_{m-2}(1/\rho) p_{m-2}(\lambda).$$ -/
theorem chebyshevSemiIterPoly_mul_eval_recurrence {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    {m : ℕ} (hm : 2 ≤ m) (μ : ℝ) :
    (chebyshevSemiIterPoly ρ m).eval μ * (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) =
      2 * (μ / ρ) * (Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).eval (1 / ρ) *
        (chebyshevSemiIterPoly ρ (m - 1)).eval μ -
      (Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).eval (1 / ρ) *
        (chebyshevSemiIterPoly ρ (m - 2)).eval μ := by
  rw [mul_comm ((chebyshevSemiIterPoly ρ m).eval μ),
    eval_chebyshev_T_inv_mul_chebyshevSemiIterPoly hρ_pos hρ_lt m μ,
    mul_assoc (2 * (μ / ρ)),
    eval_chebyshev_T_inv_mul_chebyshevSemiIterPoly hρ_pos hρ_lt (m - 1) μ,
    eval_chebyshev_T_inv_mul_chebyshevSemiIterPoly hρ_pos hρ_lt (m - 2) μ]
  exact chebyshev_T_eval_recurrence hm (μ / ρ)

/-- Minimax bound on the Chebyshev semi-iterative polynomial over $[-\rho, \rho]$
(`chebyacc.tex:128, 134–138`): for $0 < \rho < 1$, $|\lambda| \le \rho$, and every
$m \in \mathbb{N}$,
$$|p_m(\lambda)| \le \frac{1}{C_m(1/\rho)}.$$ -/
theorem abs_eval_chebyshevSemiIterPoly_le {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    {μ : ℝ} (hμ : |μ| ≤ ρ) (m : ℕ) :
    |(chebyshevSemiIterPoly ρ m).eval μ| ≤
      1 / (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) := by
  have hden_pos : 0 < (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) :=
    chebyshev_T_eval_inv_pos hρ_pos hρ_lt m
  have hdiv_abs : |μ / ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]
    exact hμ
  have hbounds := abs_le.mp hdiv_abs
  have hnum : |(Polynomial.Chebyshev.T ℝ m).eval (μ / ρ)| ≤ 1 := by
    have hcos : μ / ρ = Real.cos (Real.arccos (μ / ρ)) :=
      (Real.cos_arccos hbounds.1 hbounds.2).symm
    rw [hcos, chebyshev_T_eval_cos]
    exact Real.abs_cos_le_one _
  rw [eval_chebyshevSemiIterPoly, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right hnum hden_pos.le

/-- First recursion coefficient $\frac{2 C_{m-1}(1/\rho)}{\rho C_m(1/\rho)}$ of Equation `(2.2)`
(`chebyacc.tex:149`). -/
noncomputable def chebyshevCoeff1 (ρ : ℝ) (m : ℕ) : ℝ :=
  2 * (Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).eval (1 / ρ) /
    (ρ * (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ))

/-- Definitional expansion of `chebyshevCoeff1`. -/
theorem chebyshevCoeff1_def (ρ : ℝ) (m : ℕ) :
    chebyshevCoeff1 ρ m =
      2 * (Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).eval (1 / ρ) /
        (ρ * (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ)) := by
  rfl

/-- Second recursion coefficient $\frac{C_{m-2}(1/\rho)}{C_m(1/\rho)}$ of Equation `(2.2)`
(`chebyacc.tex:149`). -/
noncomputable def chebyshevCoeff2 (ρ : ℝ) (m : ℕ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).eval (1 / ρ) /
    (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ)

/-- Definitional expansion of `chebyshevCoeff2`. -/
theorem chebyshevCoeff2_def (ρ : ℝ) (m : ℕ) :
    chebyshevCoeff2 ρ m =
      (Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).eval (1 / ρ) /
        (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) := by
  rfl

/-- Repaired divided recurrence for $p_m(\lambda)$ (`chebyacc.tex:144`, retaining the factor
$\rho$ in the denominator from line 142 as in Equation `(2.2)` on line 149; see
`printed_chebyshevSemiIter_line144_counterexample`):
$$p_m(\lambda) = \frac{2\lambda C_{m-1}(1/\rho)}{\rho C_m(1/\rho)} p_{m-1}(\lambda) -
\frac{C_{m-2}(1/\rho)}{C_m(1/\rho)} p_{m-2}(\lambda), \quad m \ge 2.$$ -/
theorem chebyshevSemiIterPoly_recurrence {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    {m : ℕ} (hm : 2 ≤ m) :
    chebyshevSemiIterPoly ρ m =
      Polynomial.C (chebyshevCoeff1 ρ m) * Polynomial.X * chebyshevSemiIterPoly ρ (m - 1) -
        Polynomial.C (chebyshevCoeff2 ρ m) * chebyshevSemiIterPoly ρ (m - 2) := by
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hCm1 : (Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).eval (1 / ρ) ≠ 0 :=
    chebyshev_T_eval_inv_ne_zero hρ_pos hρ_lt (m - 1)
  have hCm2 : (Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).eval (1 / ρ) ≠ 0 :=
    chebyshev_T_eval_inv_ne_zero hρ_pos hρ_lt (m - 2)
  have h1 :
      chebyshevCoeff1 ρ m * ((Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).eval (1 / ρ))⁻¹ =
        ((Polynomial.Chebyshev.T ℝ m).eval (1 / ρ))⁻¹ * 2 * (1 / ρ) := by
    rw [chebyshevCoeff1_def]
    field_simp [hρ_ne, hCm1]
  have h2 :
      chebyshevCoeff2 ρ m * ((Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).eval (1 / ρ))⁻¹ =
        ((Polynomial.Chebyshev.T ℝ m).eval (1 / ρ))⁻¹ := by
    rw [chebyshevCoeff2_def]
    field_simp [hCm2]
  have hcomp :=
    congr_arg (fun p : Polynomial ℝ ↦ p.comp (Polynomial.C (1 / ρ) * Polynomial.X))
      (chebyshev_T_recurrence hm)
  rw [chebyshevSemiIterPoly_def ρ m, chebyshevSemiIterPoly_def ρ (m - 1),
    chebyshevSemiIterPoly_def ρ (m - 2), hcomp, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp]
  have htwo : (2 : Polynomial ℝ) = Polynomial.C 2 := rfl
  calc
    Polynomial.C ((Polynomial.Chebyshev.T ℝ m).eval (1 / ρ))⁻¹ *
        ((2 : Polynomial ℝ) * (Polynomial.C (1 / ρ) * Polynomial.X) *
            (Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).comp (Polynomial.C (1 / ρ) * Polynomial.X) -
          (Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).comp (Polynomial.C (1 / ρ) * Polynomial.X))
      = Polynomial.C ((Polynomial.Chebyshev.T ℝ m).eval (1 / ρ))⁻¹ *
          (Polynomial.C 2 * (Polynomial.C (1 / ρ) * Polynomial.X) *
              (Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).comp (Polynomial.C (1 / ρ) * Polynomial.X) -
            (Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).comp (Polynomial.C (1 / ρ) * Polynomial.X)) := by
        rw [htwo]
    _ = (Polynomial.C ((Polynomial.Chebyshev.T ℝ m).eval (1 / ρ))⁻¹ *
            Polynomial.C 2 * Polynomial.C (1 / ρ)) * Polynomial.X *
          (Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).comp (Polynomial.C (1 / ρ) * Polynomial.X) -
        Polynomial.C ((Polynomial.Chebyshev.T ℝ m).eval (1 / ρ))⁻¹ *
          (Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).comp (Polynomial.C (1 / ρ) * Polynomial.X) := by
      ring
    _ = (Polynomial.C (chebyshevCoeff1 ρ m) *
            Polynomial.C ((Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).eval (1 / ρ))⁻¹) * Polynomial.X *
          (Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).comp (Polynomial.C (1 / ρ) * Polynomial.X) -
        (Polynomial.C (chebyshevCoeff2 ρ m) *
            Polynomial.C ((Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).eval (1 / ρ))⁻¹) *
          (Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).comp (Polynomial.C (1 / ρ) * Polynomial.X) := by
      rw [← C_mul, ← C_mul, ← h1, ← C_mul, ← C_mul, h2]
    _ = Polynomial.C (chebyshevCoeff1 ρ m) * Polynomial.X *
          (Polynomial.C ((Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).eval (1 / ρ))⁻¹ *
            (Polynomial.Chebyshev.T ℝ (m - 1 : ℕ)).comp (Polynomial.C (1 / ρ) * Polynomial.X)) -
        Polynomial.C (chebyshevCoeff2 ρ m) *
          (Polynomial.C ((Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).eval (1 / ρ))⁻¹ *
            (Polynomial.Chebyshev.T ℝ (m - 2 : ℕ)).comp (Polynomial.C (1 / ρ) * Polynomial.X)) := by
      ring

/-- Scalar evaluation form of the repaired divided recurrence for $p_m(\lambda)$
(`chebyacc.tex:144`, with $\rho$ in the denominator as in Equation `(2.2)` on line 149):
$$p_m(\lambda) = \frac{2\lambda C_{m-1}(1/\rho)}{\rho C_m(1/\rho)} p_{m-1}(\lambda) -
\frac{C_{m-2}(1/\rho)}{C_m(1/\rho)} p_{m-2}(\lambda), \quad m \ge 2.$$ -/
theorem chebyshevSemiIterPoly_eval_recurrence {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    {m : ℕ} (hm : 2 ≤ m) (μ : ℝ) :
    (chebyshevSemiIterPoly ρ m).eval μ =
      chebyshevCoeff1 ρ m * μ * (chebyshevSemiIterPoly ρ (m - 1)).eval μ -
        chebyshevCoeff2 ρ m * (chebyshevSemiIterPoly ρ (m - 2)).eval μ := by
  have h := congr_arg (Polynomial.eval μ) (chebyshevSemiIterPoly_recurrence hρ_pos hρ_lt hm)
  simpa [mul_assoc] using h

/-- The recursion coefficients satisfy $\mathrm{chebyshevCoeff1}(\rho, m) -
\mathrm{chebyshevCoeff2}(\rho, m) = 1$ for $0 < \rho < 1$ and $m \ge 2$, reflecting consistency
$p_m(1) = 1$ (`chebyacc.tex:137, 149`). -/
theorem chebyshevCoeff_sub_eq_one {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    {m : ℕ} (hm : 2 ≤ m) :
    chebyshevCoeff1 ρ m - chebyshevCoeff2 ρ m = 1 := by
  have h := chebyshevSemiIterPoly_eval_recurrence hρ_pos hρ_lt hm 1
  simp only [eval_one_chebyshevSemiIterPoly hρ_pos hρ_lt, mul_one] at h
  exact h.symm

/-! ### Error vector $\eta^{(m)}$ and two-step Chebyshev semi-iterative process $\mathbf{y}^{(m)}$
(Eq. `(2.2)`, `chebyacc.tex:145–152`) -/

section ChebyshevProcess

variable {I : Type*} [Fintype I]

/-- The Chebyshev semi-iterative error vector $\eta^{(m)} = p_m(M)(\mathbf{x} - \mathbf{x}_0)$
(`chebyacc.tex:122, 145–146`). -/
noncomputable def chebyshevError [DecidableEq I] (x : I → ℝ) (ρ : ℝ) (M : Matrix I I ℝ)
    (x₀ : I → ℝ) (m : ℕ) : I → ℝ :=
  (Polynomial.aeval M (chebyshevSemiIterPoly ρ m)) *ᵥ (x - x₀)

/-- Definitional expansion of `chebyshevError`. -/
theorem chebyshevError_def [DecidableEq I] (x : I → ℝ) (ρ : ℝ) (M : Matrix I I ℝ)
    (x₀ : I → ℝ) (m : ℕ) :
    chebyshevError x ρ M x₀ m =
      (Polynomial.aeval M (chebyshevSemiIterPoly ρ m)) *ᵥ (x - x₀) := by
  rfl

/-- At $m = 0$, $\eta^{(0)} = \mathbf{x} - \mathbf{x}_0$. -/
@[simp]
theorem chebyshevError_zero [DecidableEq I] (x : I → ℝ) (ρ : ℝ) (M : Matrix I I ℝ)
    (x₀ : I → ℝ) :
    chebyshevError x ρ M x₀ 0 = x - x₀ := by
  simp [chebyshevError_def]

/-- At $m = 1$ and $\rho \ne 0$, $\eta^{(1)} = M(\mathbf{x} - \mathbf{x}_0)$. -/
@[simp]
theorem chebyshevError_one [DecidableEq I] (x : I → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (M : Matrix I I ℝ) (x₀ : I → ℝ) :
    chebyshevError x ρ M x₀ 1 = M *ᵥ (x - x₀) := by
  simp [chebyshevError_def, chebyshevSemiIterPoly_one hρ]

/-- Three-term recurrence for the Chebyshev error vector $\eta^{(m)}$ (`chebyacc.tex:146`, with
$\rho$ retained in the denominator of the first coefficient as in Equation `(2.2)` on line 149):
$$\eta^{(m)} = \frac{2 C_{m-1}(1/\rho)}{\rho C_m(1/\rho)} M\eta^{(m-1)} -
\frac{C_{m-2}(1/\rho)}{C_m(1/\rho)} \eta^{(m-2)}, \quad m \ge 2.$$ -/
theorem chebyshevError_recurrence [DecidableEq I] (x : I → ℝ) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (M : Matrix I I ℝ) (x₀ : I → ℝ) {m : ℕ} (hm : 2 ≤ m) :
    chebyshevError x ρ M x₀ m =
      chebyshevCoeff1 ρ m • (M *ᵥ chebyshevError x ρ M x₀ (m - 1)) -
        chebyshevCoeff2 ρ m • chebyshevError x ρ M x₀ (m - 2) := by
  rw [chebyshevError_def x ρ M x₀ m, chebyshevError_def x ρ M x₀ (m - 1),
    chebyshevError_def x ρ M x₀ (m - 2), chebyshevSemiIterPoly_recurrence hρ_pos hρ_lt hm]
  simp only [map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, sub_mulVec, smul_mulVec, mulVec_mulVec]

/-- Counterexample to the un-divided-by-$\rho$ scalar display at `chebyacc.tex:144`: for
$\rho = 1/2 \in (0, 1)$, $m = 2$, and $\lambda = 1$, $p_2(1) = 1$, whereas omitting $\rho$ in
the denominator of the first term yields
$\frac{2(1) C_1(1/\rho)}{C_2(1/\rho)} p_1(1) - \frac{C_0(1/\rho)}{C_2(1/\rho)} p_0(1) =
\frac{3}{7} \ne 1$ (see `printed_chebyshevError_line146_counterexample` for the vector display at
`chebyacc.tex:146`). -/
theorem printed_chebyshevSemiIter_line144_counterexample :
    let ρ : ℝ := 1 / 2
    0 < ρ ∧ ρ < 1 ∧
    (chebyshevSemiIterPoly ρ 2).eval 1 = 1 ∧
    (2 * (1 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval (1 / ρ) /
        (Polynomial.Chebyshev.T ℝ 2).eval (1 / ρ)) *
      (chebyshevSemiIterPoly ρ 1).eval 1 -
      ((Polynomial.Chebyshev.T ℝ 0).eval (1 / ρ) /
        (Polynomial.Chebyshev.T ℝ 2).eval (1 / ρ)) *
      (chebyshevSemiIterPoly ρ 0).eval 1 = 3 / 7 ∧
    (chebyshevSemiIterPoly ρ 2).eval 1 ≠
      (2 * (1 : ℝ) * (Polynomial.Chebyshev.T ℝ 1).eval (1 / ρ) /
          (Polynomial.Chebyshev.T ℝ 2).eval (1 / ρ)) *
        (chebyshevSemiIterPoly ρ 1).eval 1 -
        ((Polynomial.Chebyshev.T ℝ 0).eval (1 / ρ) /
          (Polynomial.Chebyshev.T ℝ 2).eval (1 / ρ)) *
        (chebyshevSemiIterPoly ρ 0).eval 1 := by
  dsimp only
  have hT := chebyshev_T_initial_values (1 / (1 / 2 : ℝ))
  rcases hT with ⟨hT0, hT1, hT2⟩
  have hρ_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hp0 : (chebyshevSemiIterPoly (1 / 2) 0).eval 1 = 1 :=
    eval_one_chebyshevSemiIterPoly hρ_pos hρ_lt 0
  have hp1 : (chebyshevSemiIterPoly (1 / 2) 1).eval 1 = 1 :=
    eval_one_chebyshevSemiIterPoly hρ_pos hρ_lt 1
  have hp2 : (chebyshevSemiIterPoly (1 / 2) 2).eval 1 = 1 :=
    eval_one_chebyshevSemiIterPoly hρ_pos hρ_lt 2
  refine ⟨hρ_pos, hρ_lt, hp2, ?_, ?_⟩
  · rw [hp0, hp1, hT0, hT1, hT2]
    norm_num
  · rw [hp0, hp1, hp2, hT0, hT1, hT2]
    norm_num

/-- Counterexample to the un-divided-by-$\rho$ vector error display at `chebyacc.tex:146`:
for $M = (1 : \mathrm{Matrix}\,(\mathrm{Fin}\,1)\,(\mathrm{Fin}\,1)\,\mathbb{R})$, $\rho = 1/2$,
$m = 2$, $\mathbf{x} = ![1]$, and $\mathbf{x}_0 = 0$, the exact Chebyshev error vector satisfies
$\eta^{(2)} = ![1]$, whereas omitting $1/\rho$ in the first coefficient gives $![3/7] \ne ![1]$.
-/
theorem printed_chebyshevError_line146_counterexample :
    let ρ : ℝ := 1 / 2
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : Fin 1 → ℝ := ![1]
    let x₀ : Fin 1 → ℝ := 0
    0 < ρ ∧ ρ < 1 ∧
    chebyshevError x ρ M x₀ 2 = ![1] ∧
    (2 * (Polynomial.Chebyshev.T ℝ 1).eval (1 / ρ) /
        (Polynomial.Chebyshev.T ℝ 2).eval (1 / ρ)) •
      (M *ᵥ chebyshevError x ρ M x₀ 1) -
      ((Polynomial.Chebyshev.T ℝ 0).eval (1 / ρ) /
        (Polynomial.Chebyshev.T ℝ 2).eval (1 / ρ)) •
      chebyshevError x ρ M x₀ 0 = ![3 / 7] ∧
    chebyshevError x ρ M x₀ 2 ≠
      (2 * (Polynomial.Chebyshev.T ℝ 1).eval (1 / ρ) /
          (Polynomial.Chebyshev.T ℝ 2).eval (1 / ρ)) •
        (M *ᵥ chebyshevError x ρ M x₀ 1) -
        ((Polynomial.Chebyshev.T ℝ 0).eval (1 / ρ) /
          (Polynomial.Chebyshev.T ℝ 2).eval (1 / ρ)) •
        chebyshevError x ρ M x₀ 0 := by
  dsimp only
  have hT := chebyshev_T_initial_values 2
  have htwo : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  rw [htwo]
  rcases hT with ⟨hT0, hT1, hT2⟩
  have hρ_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have he0 : chebyshevError ![1] (1 / 2) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = ![1] := by
    simp
  have he1 : chebyshevError ![1] (1 / 2) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 = ![1] := by
    rw [chebyshevError_one _ hρ_pos.ne', one_mulVec, sub_zero]
  have he2 : chebyshevError ![1] (1 / 2) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 2 = ![1] := by
    rw [chebyshevError_recurrence ![1] hρ_pos hρ_lt 1 0 (le_refl 2)]
    simp only [Nat.reduceSub, one_mulVec, he1, he0, chebyshevCoeff1_def, chebyshevCoeff2_def,
      htwo]
    change (2 * (Polynomial.Chebyshev.T ℝ 1).eval 2 /
        (1 / 2 * (Polynomial.Chebyshev.T ℝ 2).eval 2)) • ![1] -
      ((Polynomial.Chebyshev.T ℝ 0).eval 2 /
        (Polynomial.Chebyshev.T ℝ 2).eval 2) • ![1] = ![1]
    rw [hT0, hT1, hT2]
    ext i
    fin_cases i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
  have hprinted :
      (2 * (Polynomial.Chebyshev.T ℝ 1).eval 2 /
          (Polynomial.Chebyshev.T ℝ 2).eval 2) •
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
          chebyshevError ![1] (1 / 2) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1) -
        ((Polynomial.Chebyshev.T ℝ 0).eval 2 /
          (Polynomial.Chebyshev.T ℝ 2).eval 2) •
        chebyshevError ![1] (1 / 2) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = ![3 / 7] := by
    rw [one_mulVec, he1, he0]
    change (2 * (Polynomial.Chebyshev.T ℝ 1).eval 2 /
        (Polynomial.Chebyshev.T ℝ 2).eval 2) • ![1] -
      ((Polynomial.Chebyshev.T ℝ 0).eval 2 /
        (Polynomial.Chebyshev.T ℝ 2).eval 2) • ![1] = ![3 / 7]
    rw [hT0, hT1, hT2]
    ext i
    fin_cases i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
  refine ⟨hρ_pos, hρ_lt, he2, hprinted, ?_⟩
  rw [he2, hprinted]
  intro hEq
  have h0 := congr_fun hEq 0
  norm_num at h0

/-- Equation `(2.2)` (`\label{itercheby}`, `chebyacc.tex:148–151`): the two-step Chebyshev
semi-iterative process $\mathbf{y}^{(m)}$ initialized by $\mathbf{y}^{(0)} = \mathbf{x}^{(0)} =
\mathbf{x}_0$ and $\mathbf{y}^{(1)} = \mathbf{x}^{(1)} = M\mathbf{x}_0 + \mathbf{g}$, and updated
for $m \ge 2$ by
$$\mathbf{y}^{(m)} = \frac{2 C_{m-1}(1/\rho)}{\rho C_m(1/\rho)}(M\mathbf{y}^{(m-1)} + \mathbf{g})
- \frac{C_{m-2}(1/\rho)}{C_m(1/\rho)}\mathbf{y}^{(m-2)}.$$ -/
noncomputable def chebyshevAccelIter (ρ : ℝ) (M : Matrix I I ℝ) (g x₀ : I → ℝ) : ℕ → I → ℝ
  | 0 => x₀
  | 1 => M *ᵥ x₀ + g
  | m + 2 =>
    chebyshevCoeff1 ρ (m + 2) • (M *ᵥ chebyshevAccelIter ρ M g x₀ (m + 1) + g) -
      chebyshevCoeff2 ρ (m + 2) • chebyshevAccelIter ρ M g x₀ m

/-- At step $0$, $\mathbf{y}^{(0)} = \mathbf{x}_0 = \mathbf{x}^{(0)}$ (`chebyacc.tex:151`). -/
@[simp]
theorem chebyshevAccelIter_zero (ρ : ℝ) (M : Matrix I I ℝ) (g x₀ : I → ℝ) :
    chebyshevAccelIter ρ M g x₀ 0 = x₀ := by
  rfl

/-- At step $1$, $\mathbf{y}^{(1)} = M\mathbf{x}_0 + \mathbf{g} = \mathbf{x}^{(1)}$
(`chebyacc.tex:151`). -/
@[simp]
theorem chebyshevAccelIter_one (ρ : ℝ) (M : Matrix I I ℝ) (g x₀ : I → ℝ) :
    chebyshevAccelIter ρ M g x₀ 1 = M *ᵥ x₀ + g := by
  rfl

/-- At step $m + 2$, `chebyshevAccelIter` follows the two-step recurrence `(2.2)`
(`chebyacc.tex:149`). -/
@[simp]
theorem chebyshevAccelIter_add_two (ρ : ℝ) (M : Matrix I I ℝ) (g x₀ : I → ℝ) (m : ℕ) :
    chebyshevAccelIter ρ M g x₀ (m + 2) =
      chebyshevCoeff1 ρ (m + 2) • (M *ᵥ chebyshevAccelIter ρ M g x₀ (m + 1) + g) -
        chebyshevCoeff2 ρ (m + 2) • chebyshevAccelIter ρ M g x₀ m := by
  rfl

/-- Equation `(2.2)` (`\label{itercheby}`, `chebyacc.tex:149`) for general $m \ge 2$. -/
theorem chebyshevAccelIter_recurrence (ρ : ℝ) (M : Matrix I I ℝ) (g x₀ : I → ℝ)
    {m : ℕ} (hm : 2 ≤ m) :
    chebyshevAccelIter ρ M g x₀ m =
      chebyshevCoeff1 ρ m • (M *ᵥ chebyshevAccelIter ρ M g x₀ (m - 1) + g) -
        chebyshevCoeff2 ρ m • chebyshevAccelIter ρ M g x₀ (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : k + 2 - 2 = k := by omega
  rw [add_comm 2 k, chebyshevAccelIter_add_two, h1, h2]

/-- Fixed-point consistency of Equation `(2.2)` (`chebyacc.tex:137, 148–151`): if
$M\mathbf{x} + \mathbf{g} = \mathbf{x}$ and $0 < \rho < 1$, then starting at
$\mathbf{x}_0 = \mathbf{x}$ leaves every Chebyshev iterate equal to $\mathbf{x}$. -/
theorem chebyshevAccelIter_fixedPoint {M : Matrix I I ℝ} {g x : I → ℝ}
    (hx : M *ᵥ x + g = x) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (m : ℕ) :
    chebyshevAccelIter ρ M g x m = x := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m
    · rfl
    · simpa [chebyshevAccelIter_one] using hx
    · have hm2 : 2 ≤ m + 2 := by omega
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [chebyshevAccelIter_add_two, ih1, ih0, hx, ← sub_smul,
        chebyshevCoeff_sub_eq_one hρ_pos hρ_lt hm2, one_smul]

/-- The error $\mathbf{x} - \mathbf{y}^{(m)}$ of the two-step Chebyshev semi-iterative process
`(2.2)` coincides for every $m \in \mathbb{N}$ with the polynomial error vector
$\eta^{(m)} = p_m(M)(\mathbf{x} - \mathbf{x}_0)$ whenever $M\mathbf{x} + \mathbf{g} = \mathbf{x}$
and $0 < \rho < 1$ (`chebyacc.tex:145–151`). -/
theorem sub_chebyshevAccelIter_eq_chebyshevError [DecidableEq I] {M : Matrix I I ℝ}
    {g x : I → ℝ} (hx : M *ᵥ x + g = x) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (x₀ : I → ℝ) (m : ℕ) :
    x - chebyshevAccelIter ρ M g x₀ m = chebyshevError x ρ M x₀ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · rw [chebyshevAccelIter_one, chebyshevError_one x hρ_pos.ne' M x₀]
      calc
        x - (M *ᵥ x₀ + g) = (M *ᵥ x + g) - (M *ᵥ x₀ + g) := by rw [hx]
        _ = M *ᵥ x - M *ᵥ x₀ := by abel
        _ = M *ᵥ (x - x₀) := (mulVec_sub M x x₀).symm
    · have hm2 : 2 ≤ m + 2 := by omega
      have hcoeff := chebyshevCoeff_sub_eq_one hρ_pos hρ_lt hm2
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [chebyshevAccelIter_add_two, chebyshevError_recurrence x hρ_pos hρ_lt M x₀ hm2]
      have h1 : m + 2 - 1 = m + 1 := by omega
      have h0 : m + 2 - 2 = m := by omega
      rw [h1, h0, ← ih1, ← ih0]
      have hx_split :
          x = chebyshevCoeff1 ρ (m + 2) • (M *ᵥ x + g) -
            chebyshevCoeff2 ρ (m + 2) • x := by
        rw [hx, ← sub_smul, hcoeff, one_smul]
      conv_lhs =>
        enter [1]
        rw [hx_split]
      rw [mulVec_sub]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

private lemma chebyshev_T_eval_half_add_inv_pair {r : ℝ} (hr : r ≠ 0) :
    ∀ m : ℕ,
      (Polynomial.Chebyshev.T ℝ m).eval ((r + r⁻¹) / 2) = (r ^ m + (r⁻¹) ^ m) / 2 ∧
      (Polynomial.Chebyshev.T ℝ (m + 1)).eval ((r + r⁻¹) / 2) =
        (r ^ (m + 1) + (r⁻¹) ^ (m + 1)) / 2
  | 0 => by simp
  | m + 1 => by
    obtain ⟨ih0, ih1⟩ := chebyshev_T_eval_half_add_inv_pair hr m
    refine ⟨ih1, ?_⟩
    have hrec := chebyshev_T_eval_recurrence (show 2 ≤ m + 2 by omega) ((r + r⁻¹) / 2)
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    have hsub2 : m + 2 - 2 = m := by omega
    rw [hsub1, hsub2] at hrec
    have hcast2 : ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 := Nat.cast_succ (m + 1)
    have hcast1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_succ m
    rw [← hcast2, hrec, hcast1, ih1, ih0]
    have hr_cancel : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
    calc
      (2 * ((r + r⁻¹) / 2) * ((r ^ (m + 1) + (r⁻¹) ^ (m + 1)) / 2) -
          (r ^ m + (r⁻¹) ^ m) / 2)
        = (r ^ (m + 2) + (r⁻¹) ^ (m + 2) +
            (r * r⁻¹) * (r ^ m + (r⁻¹) ^ m) - (r ^ m + (r⁻¹) ^ m)) / 2 := by
          ring
      _ = (r ^ (m + 1 + 1) + (r⁻¹) ^ (m + 1 + 1)) / 2 := by
          rw [hr_cancel]
          ring

private lemma tendsto_one_div_chebyshev_T_eval_inv {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) :
    Tendsto (fun m : ℕ ↦ 1 / (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ)) atTop (nhds 0) := by
  let t : ℝ := 1 / ρ
  have ht : 1 < t := by
    change 1 < 1 / ρ
    rw [one_div]
    exact (one_lt_inv₀ hρ_pos).mpr hρ_lt
  have hsq_pos : 0 < t ^ 2 - 1 := by nlinarith
  let r : ℝ := t + Real.sqrt (t ^ 2 - 1)
  have hsqrt_pos : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr hsq_pos
  have hr_gt_one : 1 < r := by
    dsimp [r]
    linarith
  have hr_pos : 0 < r := by linarith
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_inv : r⁻¹ = t - Real.sqrt (t ^ 2 - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [r]
    calc
      (t + Real.sqrt (t ^ 2 - 1)) * (t - Real.sqrt (t ^ 2 - 1)) =
          t ^ 2 - Real.sqrt (t ^ 2 - 1) ^ 2 := by ring
      _ = t ^ 2 - (t ^ 2 - 1) := by rw [Real.sq_sqrt hsq_pos.le]
      _ = 1 := by ring
  have ht_eq : (r + r⁻¹) / 2 = t := by
    dsimp [r]
    rw [hr_inv]
    ring
  have hformula : ∀ m : ℕ, (Polynomial.Chebyshev.T ℝ m).eval t = (r ^ m + (r⁻¹) ^ m) / 2 := by
    intro m
    rw [← ht_eq]
    exact (chebyshev_T_eval_half_add_inv_pair hr_ne m).1
  have hbound : ∀ m : ℕ, 1 / (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) ≤ 2 * (r⁻¹) ^ m := by
    intro m
    have hTm_ge : r ^ m / 2 ≤ (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) := by
      change r ^ m / 2 ≤ (Polynomial.Chebyshev.T ℝ m).eval t
      rw [hformula m]
      have hnonneg : 0 ≤ (r⁻¹) ^ m := pow_nonneg (inv_nonneg.mpr hr_pos.le) m
      linarith
    have hpow_pos : 0 < r ^ m / 2 := by positivity
    calc
      1 / (Polynomial.Chebyshev.T ℝ m).eval (1 / ρ) ≤ 1 / (r ^ m / 2) :=
        one_div_le_one_div_of_le hpow_pos hTm_ge
      _ = 2 * (r⁻¹) ^ m := by rw [one_div_div, inv_pow, div_eq_mul_inv]
  have hinv_nonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  have hinv_lt_one : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt_one
  have hlim : Tendsto (fun m : ℕ ↦ 2 * (r⁻¹) ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt_one).const_mul 2
  exact squeeze_zero
    (fun m ↦ div_nonneg zero_le_one (chebyshev_T_eval_inv_pos hρ_pos hρ_lt m).le) hbound hlim

/-- Convergence of the Chebyshev semi-iterative process `(2.2)` (`\label{itercheby}`,
`chebyacc.tex:133–151`): if $M\mathbf{x} + \mathbf{g} = \mathbf{x}$, $0 < \rho < 1$, and $M$
has a real eigenbasis $\{\mathbf{v}_j\}_{j \in I}$ with $M\mathbf{v}_j = \lambda_j \mathbf{v}_j$
and $|\lambda_j| \le \rho$ for all $j \in I$, then $\mathbf{y}^{(m)} \to \mathbf{x}$ as
$m \to \infty$ for every initial guess $\mathbf{x}_0$. -/
theorem tendsto_chebyshevAccelIter {M : Matrix I I ℝ} {g x : I → ℝ}
    (hx : M *ᵥ x + g = x) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (v : Module.Basis I ℝ (I → ℝ)) (μ : I → ℝ)
    (hv : ∀ j : I, M *ᵥ v j = μ j • v j) (hμ : ∀ j : I, |μ j| ≤ ρ) (x₀ : I → ℝ) :
    Tendsto (fun m : ℕ ↦ chebyshevAccelIter ρ M g x₀ m) atTop (nhds x) := by
  classical
  have hinv_lim := tendsto_one_div_chebyshev_T_eval_inv hρ_pos hρ_lt
  have hcoord :
      Tendsto (fun m : ℕ ↦ fun j : I ↦
        v.equivFun (x - x₀) j * (chebyshevSemiIterPoly ρ m).eval (μ j)) atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro j
    have hpoly : Tendsto (fun m : ℕ ↦ (chebyshevSemiIterPoly ρ m).eval (μ j)) atTop (nhds 0) :=
      squeeze_zero_norm'
        (Filter.Eventually.of_forall fun m ↦
          abs_eval_chebyshevSemiIterPoly_le hρ_pos hρ_lt (hμ j) m)
        hinv_lim
    simpa using hpoly.const_mul (v.equivFun (x - x₀) j)
  have hcont : Continuous v.equivFun.symm.toLinearMap :=
    LinearMap.continuous_of_finiteDimensional v.equivFun.symm.toLinearMap
  have herr :
      Tendsto (fun m : ℕ ↦ chebyshevError x ρ M x₀ m) atTop (nhds 0) := by
    have hsum :
        Tendsto (fun m : ℕ ↦ v.equivFun.symm (fun j : I ↦
          v.equivFun (x - x₀) j * (chebyshevSemiIterPoly ρ m).eval (μ j))) atTop (nhds 0) := by
      have h0 : v.equivFun.symm 0 = 0 := map_zero _
      rw [← h0]
      exact (hcont.tendsto 0).comp hcoord
    refine hsum.congr fun m ↦ ?_
    rw [Module.Basis.equivFun_symm_apply, chebyshevError_def]
    calc
      ∑ j : I, (v.equivFun (x - x₀) j * (chebyshevSemiIterPoly ρ m).eval (μ j)) • v j =
          ∑ j : I, (Polynomial.aeval M (chebyshevSemiIterPoly ρ m)) *ᵥ
            (v.equivFun (x - x₀) j • v j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mulVec_smul, aeval_mulVec_eigenvector (hv j), smul_smul]
      _ = (Polynomial.aeval M (chebyshevSemiIterPoly ρ m)) *ᵥ
            ∑ j : I, v.equivFun (x - x₀) j • v j := (mulVec_sum _ _ _).symm
      _ = (Polynomial.aeval M (chebyshevSemiIterPoly ρ m)) *ᵥ (x - x₀) := by
        rw [v.sum_equivFun (x - x₀)]
  have hsub : Tendsto (fun m : ℕ ↦ x - chebyshevError x ρ M x₀ m) atTop (nhds x) := by
    simpa only [sub_zero] using herr.const_sub x
  refine hsub.congr fun m ↦ ?_
  rw [← sub_chebyshevAccelIter_eq_chebyshevError hx hρ_pos hρ_lt x₀ m, sub_sub_cancel]

end ChebyshevProcess

end Papers.arxiv_2504_18465
