module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Schönenberger and Hans-Georg Beyer,
   "Optimal Restart Strategies for Parameter-dependent Optimization Algorithms",
   arXiv:2501.10173 (v1), https://arxiv.org/abs/2501.10173v1. Original paper copyright (c) 2025
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2501_10173.AdditivePowerLoss

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Relative Loss and Strict Unboundedness of $\mathcal{R}^+$ and $\mathcal{R}^\#$ Strategies

Fixed-threshold parameter calculus for the additive loss bounds and strict unboundedness of the
relative loss for both the additive restart strategy $\mathcal{R}^+$ and the power-law restart
strategy $\mathcal{R}^\#$, following Subsections 4.1 and 4.3 of Lisa Schönenberger and Hans-Georg
Beyer, *Optimal Restart Strategies for Parameter-dependent Optimization Algorithms*
(`arXiv:2501.10173v1`).

For a fixed threshold $\hat{\lambda}$, we extend the additive lower and upper loss bounds
$\mathcal{L}^+_{\mathrm{low}}$ and $\mathcal{L}^+_{\mathrm{up}}$ to real step parameters
$\nu \in (0, \infty)$, compute their derivatives with respect to $\nu$, prove that
$\mathcal{L}^+_{\mathrm{low}}$ is strictly decreasing on $(0, \infty)$ (hence admits no minimizer)
when $\hat{\lambda} > \lambda_0$, and prove that $\mathcal{L}^+_{\mathrm{up}}$ attains its unique
strict minimum on $(0, \infty)$ at
$\hat{\nu}(\hat{\lambda}) = \sqrt{\frac{1}{2}((\hat{\lambda} - 1)^2 - \lambda_0^2)}$, which
diverges as $\hat{\lambda} \to \infty$.

Passing to the relative loss $\ell(\hat{\lambda}) = \mathcal{L}(\hat{\lambda}) / \hat{\lambda}$, we
establish the closed-form relative lower bounds $\ell^+_{\mathrm{low}}$ and
$\ell^\#_{\mathrm{low}}$, prove that both diverge to $+\infty$ as $\hat{\lambda} \to \infty$, and
deduce that $\mathcal{R}^+$ (for every $\nu \in \mathbb{N} \setminus \{0\}$) and $\mathcal{R}^\#$
(for every $\lambda_0 > 0$ and $\alpha \ge 1$) are strictly unbounded, hence unbounded and not
asymptotically optimal strategy families.

## Main declarations

- `Papers.arxiv_2501_10173.lossPlusLowReal`,
  `Papers.arxiv_2501_10173.hasDerivAt_lossPlusLowReal`,
  `Papers.arxiv_2501_10173.deriv_lossPlusLowReal`,
  `Papers.arxiv_2501_10173.deriv_lossPlusLowReal_lt_zero`,
  `Papers.arxiv_2501_10173.deriv_lossPlusLowReal_ne_zero`,
  `Papers.arxiv_2501_10173.strictAntiOn_lossPlusLowReal`,
  `Papers.arxiv_2501_10173.not_exists_isMinOn_lossPlusLowReal`: continuous-parameter extension of
  $\mathcal{L}^+_{\mathrm{low}}$, its $\nu$-derivative, strict antitonicity on $(0, \infty)$, and
  non-existence of a minimizer.
- `Papers.arxiv_2501_10173.lossPlusUpReal`,
  `Papers.arxiv_2501_10173.hasDerivAt_lossPlusUpReal`,
  `Papers.arxiv_2501_10173.deriv_lossPlusUpReal`, `Papers.arxiv_2501_10173.nuOpt`,
  `Papers.arxiv_2501_10173.nuOpt_pos`,
  `Papers.arxiv_2501_10173.deriv_lossPlusUpReal_eq_zero_iff`,
  `Papers.arxiv_2501_10173.lossPlusUpReal_nuOpt_lt`,
  `Papers.arxiv_2501_10173.isMinOn_lossPlusUpReal_nuOpt`,
  `Papers.arxiv_2501_10173.tendsto_nuOpt_atTop`: continuous-parameter extension of
  $\mathcal{L}^+_{\mathrm{up}}$, its $\nu$-derivative, the unique minimizer
  $\hat{\nu}(\hat{\lambda})$ on $(0, \infty)$, and divergence of $\hat{\nu}$ as
  $\hat{\lambda} \to \infty$.
- `Papers.arxiv_2501_10173.relLossPlusLow`,
  `Papers.arxiv_2501_10173.relLossPlusLow_eq_expanded`,
  `Papers.arxiv_2501_10173.relLossPlusLow_le_relLossPlus`,
  `Papers.arxiv_2501_10173.tendsto_relLossPlusLow_atTop`,
  `Papers.arxiv_2501_10173.isStrictlyUnboundedRS_seqPlus`,
  `Papers.arxiv_2501_10173.isUnboundedRS_seqPlus`,
  `Papers.arxiv_2501_10173.tendsto_relLossPlus_atTop`,
  `Papers.arxiv_2501_10173.not_isAsymptoticallyOptimalFamily_seqPlus`: additive relative loss
  lower bound, divergence, strict unboundedness of $\mathcal{R}^+$, and non-optimality of the
  $\mathcal{R}^+$ family.
- `Papers.arxiv_2501_10173.relLossPowLow`,
  `Papers.arxiv_2501_10173.relLossPowLow_eq_factored`,
  `Papers.arxiv_2501_10173.relLossPowLow_le_relLossPow`,
  `Papers.arxiv_2501_10173.tendsto_relLossPowLow_atTop`,
  `Papers.arxiv_2501_10173.isStrictlyUnboundedRS_seqPow`,
  `Papers.arxiv_2501_10173.isUnboundedRS_seqPow`,
  `Papers.arxiv_2501_10173.tendsto_relLossPow_atTop`,
  `Papers.arxiv_2501_10173.not_isAsymptoticallyOptimalFamily_seqPow`: power-law relative loss
  lower bound, factored representation, divergence, strict unboundedness of $\mathcal{R}^\#$, and
  non-optimality of the $\mathcal{R}^\#$ family.

## Source correspondence

- Fixed-$\hat{\lambda}$ parameter calculus for $\mathcal{R}^+$ and optimal upper-bound step
  $\hat{\nu}$ (`\label{eq:nuOpt}`, Subsection 4.1): `Papers.arxiv_2501_10173.lossPlusLowReal`,
  `Papers.arxiv_2501_10173.hasDerivAt_lossPlusLowReal`,
  `Papers.arxiv_2501_10173.deriv_lossPlusLowReal_ne_zero`,
  `Papers.arxiv_2501_10173.not_exists_isMinOn_lossPlusLowReal`,
  `Papers.arxiv_2501_10173.lossPlusUpReal`,
  `Papers.arxiv_2501_10173.hasDerivAt_lossPlusUpReal`, `Papers.arxiv_2501_10173.nuOpt`,
  `Papers.arxiv_2501_10173.deriv_lossPlusUpReal_eq_zero_iff`,
  `Papers.arxiv_2501_10173.isMinOn_lossPlusUpReal_nuOpt`,
  `Papers.arxiv_2501_10173.tendsto_nuOpt_atTop`.
- Relative loss lower bound and strict unboundedness of $\mathcal{R}^+$ (`\label{eq:rlPlus}`,
  Subsection 4.1): `Papers.arxiv_2501_10173.relLossPlusLow`,
  `Papers.arxiv_2501_10173.relLossPlusLow_eq_expanded`,
  `Papers.arxiv_2501_10173.relLossPlusLow_le_relLossPlus`,
  `Papers.arxiv_2501_10173.tendsto_relLossPlusLow_atTop`,
  `Papers.arxiv_2501_10173.isStrictlyUnboundedRS_seqPlus`,
  `Papers.arxiv_2501_10173.isUnboundedRS_seqPlus`,
  `Papers.arxiv_2501_10173.tendsto_relLossPlus_atTop`,
  `Papers.arxiv_2501_10173.not_isAsymptoticallyOptimalFamily_seqPlus`.
- Relative loss lower bound and strict unboundedness of $\mathcal{R}^\#$ (`\label{eq:rlPow}`,
  Subsection 4.3): `Papers.arxiv_2501_10173.relLossPowLow`,
  `Papers.arxiv_2501_10173.relLossPowLow_eq_factored`,
  `Papers.arxiv_2501_10173.relLossPowLow_le_relLossPow`,
  `Papers.arxiv_2501_10173.tendsto_relLossPowLow_atTop`,
  `Papers.arxiv_2501_10173.isStrictlyUnboundedRS_seqPow`,
  `Papers.arxiv_2501_10173.isUnboundedRS_seqPow`,
  `Papers.arxiv_2501_10173.tendsto_relLossPow_atTop`,
  `Papers.arxiv_2501_10173.not_isAsymptoticallyOptimalFamily_seqPow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_10173

/-! ### Fixed-$\hat{\lambda}$ parameter calculus for the additive strategy $\mathcal{R}^+$ -/

/-- Continuous-parameter extension
$\mathcal{L}^+_{\mathrm{low}}(\hat{\lambda}, \nu) = \frac{1}{2}(\hat{\lambda} - \lambda_0)
\left(\frac{\hat{\lambda} + \lambda_0}{\nu} - 1\right)$
of the additive lower loss bound to real step parameters `nu : ℝ`. -/
noncomputable def lossPlusLowReal (lam0 lopt : ℕ) (nu : ℝ) : ℝ :=
  1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)) * (((lopt : ℝ) + (lam0 : ℝ)) / nu - 1)

theorem lossPlusLowReal_def (lam0 lopt : ℕ) (nu : ℝ) :
    lossPlusLowReal lam0 lopt nu =
      1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)) * (((lopt : ℝ) + (lam0 : ℝ)) / nu - 1) := by
  rfl

@[simp, grind =]
theorem lossPlusLowReal_nat (lam0 lopt nu : ℕ) :
    lossPlusLowReal lam0 lopt (nu : ℝ) = lossPlusLow lam0 nu lopt := by
  rw [lossPlusLowReal_def, lossPlusLow_def]

/-- Derivative of `lossPlusLowReal lam0 lopt` with respect to `nu` at any `nu ≠ 0`:
$\frac{\mathrm{d}}{\mathrm{d}\nu}\mathcal{L}^+_{\mathrm{low}}(\nu) =
-\frac{(\hat{\lambda} + \lambda_0)(\hat{\lambda} - \lambda_0)}{2\nu^2}$. -/
theorem hasDerivAt_lossPlusLowReal (lam0 lopt : ℕ) {nu : ℝ} (hnu : nu ≠ 0) :
    HasDerivAt (lossPlusLowReal lam0 lopt)
      (-(((lopt : ℝ) + (lam0 : ℝ)) * ((lopt : ℝ) - (lam0 : ℝ))) / (2 * nu ^ 2)) nu := by
  have hd :
      HasDerivAt (fun x : ℝ ↦
          1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)) * (((lopt : ℝ) + (lam0 : ℝ)) * x⁻¹ - 1))
        (1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)) *
          (((lopt : ℝ) + (lam0 : ℝ)) * -(nu ^ 2)⁻¹)) nu :=
    (((hasDerivAt_inv hnu).const_mul ((lopt : ℝ) + (lam0 : ℝ))).sub_const 1).const_mul
      (1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)))
  have hfun :
      (fun x : ℝ ↦
        1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)) * (((lopt : ℝ) + (lam0 : ℝ)) * x⁻¹ - 1)) =
        lossPlusLowReal lam0 lopt := by
    ext x
    rw [lossPlusLowReal_def]
    ring
  rw [hfun] at hd
  convert hd using 1
  field_simp

/-- Closed-form `deriv` of `lossPlusLowReal lam0 lopt` at any `nu ≠ 0`. -/
theorem deriv_lossPlusLowReal (lam0 lopt : ℕ) {nu : ℝ} (hnu : nu ≠ 0) :
    deriv (lossPlusLowReal lam0 lopt) nu =
      -(((lopt : ℝ) + (lam0 : ℝ)) * ((lopt : ℝ) - (lam0 : ℝ))) / (2 * nu ^ 2) :=
  (hasDerivAt_lossPlusLowReal lam0 lopt hnu).deriv

/-- For `lam0 < lopt` and `0 < nu`, the derivative of `lossPlusLowReal lam0 lopt` at `nu` is
strictly negative. -/
theorem deriv_lossPlusLowReal_lt_zero {lam0 lopt : ℕ} {nu : ℝ} (hlopt : lam0 < lopt)
    (hnu : 0 < nu) :
    deriv (lossPlusLowReal lam0 lopt) nu < 0 := by
  rw [deriv_lossPlusLowReal lam0 lopt hnu.ne']
  have hlopt_cast : (lam0 : ℝ) < (lopt : ℝ) := by exact_mod_cast hlopt
  have hsum_pos : 0 < (lopt : ℝ) + (lam0 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) lam0]
  have hdiff_pos : 0 < (lopt : ℝ) - (lam0 : ℝ) := sub_pos.mpr hlopt_cast
  have hnum_neg : -(((lopt : ℝ) + (lam0 : ℝ)) * ((lopt : ℝ) - (lam0 : ℝ))) < 0 :=
    neg_lt_zero.mpr (mul_pos hsum_pos hdiff_pos)
  exact div_neg_of_neg_of_pos hnum_neg (by positivity)

/-- For `lam0 < lopt` and `0 < nu`, the derivative of `lossPlusLowReal lam0 lopt` at `nu` is
nonzero. -/
theorem deriv_lossPlusLowReal_ne_zero {lam0 lopt : ℕ} {nu : ℝ} (hlopt : lam0 < lopt)
    (hnu : 0 < nu) :
    deriv (lossPlusLowReal lam0 lopt) nu ≠ 0 :=
  (deriv_lossPlusLowReal_lt_zero hlopt hnu).ne

/-- For `lam0 < lopt`, the additive lower loss bound `lossPlusLowReal lam0 lopt` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_lossPlusLowReal {lam0 lopt : ℕ} (hlopt : lam0 < lopt) :
    StrictAntiOn (lossPlusLowReal lam0 lopt) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  rw [lossPlusLowReal_def, lossPlusLowReal_def]
  have hlopt_cast : (lam0 : ℝ) < (lopt : ℝ) := by exact_mod_cast hlopt
  have hsum_pos : 0 < (lopt : ℝ) + (lam0 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) lam0]
  have hcoef_pos : 0 < 1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)) := by linarith
  have hdiv_lt : ((lopt : ℝ) + (lam0 : ℝ)) / y < ((lopt : ℝ) + (lam0 : ℝ)) / x :=
    div_lt_div_of_pos_left hsum_pos hx hxy
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hdiv_lt 1) hcoef_pos

/-- For `lam0 < lopt`, no positive parameter `nu ∈ (0, ∞)` minimizes `lossPlusLowReal lam0 lopt` on
`(0, ∞)`. -/
theorem not_exists_isMinOn_lossPlusLowReal {lam0 lopt : ℕ} (hlopt : lam0 < lopt) :
    ¬ ∃ nu ∈ Set.Ioi (0 : ℝ), IsMinOn (lossPlusLowReal lam0 lopt) (Set.Ioi 0) nu := by
  rintro ⟨nu, hnu, hmin⟩
  have hnu1 : nu + 1 ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi] at hnu ⊢
    linarith
  have hlt := strictAntiOn_lossPlusLowReal hlopt hnu hnu1 (lt_add_one nu)
  exact hlt.not_ge (hmin hnu1)

/-- Continuous-parameter extension
$\mathcal{L}^+_{\mathrm{up}}(\hat{\lambda}, \nu) = \frac{1}{2}(\hat{\lambda} - \lambda_0 - 1)
\left(\frac{\hat{\lambda} + \lambda_0 - 1}{\nu} + 1\right) + \lambda_0 + \nu - 1$
of the additive upper loss bound to real step parameters `nu : ℝ`. -/
noncomputable def lossPlusUpReal (lam0 lopt : ℕ) (nu : ℝ) : ℝ :=
  1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) * (((lopt : ℝ) + (lam0 : ℝ) - 1) / nu + 1) +
    (lam0 : ℝ) + nu - 1

theorem lossPlusUpReal_def (lam0 lopt : ℕ) (nu : ℝ) :
    lossPlusUpReal lam0 lopt nu =
      1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) * (((lopt : ℝ) + (lam0 : ℝ) - 1) / nu + 1) +
        (lam0 : ℝ) + nu - 1 := by
  rfl

@[simp, grind =]
theorem lossPlusUpReal_nat (lam0 lopt nu : ℕ) :
    lossPlusUpReal lam0 lopt (nu : ℝ) = lossPlusUp lam0 nu lopt := by
  rw [lossPlusUpReal_def, lossPlusUp_def]

/-- Derivative of `lossPlusUpReal lam0 lopt` with respect to `nu` at any `nu ≠ 0`:
$\frac{\mathrm{d}}{\mathrm{d}\nu}\mathcal{L}^+_{\mathrm{up}}(\nu) =
-\frac{(\hat{\lambda} - 1)^2 - \lambda_0^2}{2\nu^2} + 1$. -/
theorem hasDerivAt_lossPlusUpReal (lam0 lopt : ℕ) {nu : ℝ} (hnu : nu ≠ 0) :
    HasDerivAt (lossPlusUpReal lam0 lopt)
      (-((((lopt : ℝ) - 1) ^ 2 - (lam0 : ℝ) ^ 2) / (2 * nu ^ 2)) + 1) nu := by
  have hd1 :
      HasDerivAt (fun x : ℝ ↦
          1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) * (((lopt : ℝ) + (lam0 : ℝ) - 1) * x⁻¹ + 1))
        (1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) *
          (((lopt : ℝ) + (lam0 : ℝ) - 1) * -(nu ^ 2)⁻¹)) nu :=
    (((hasDerivAt_inv hnu).const_mul ((lopt : ℝ) + (lam0 : ℝ) - 1)).add_const 1).const_mul
      (1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1))
  have hd :
      HasDerivAt (fun x : ℝ ↦
          (1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) * (((lopt : ℝ) + (lam0 : ℝ) - 1) * x⁻¹ + 1) +
            (lam0 : ℝ)) + x - 1)
        (1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) *
          (((lopt : ℝ) + (lam0 : ℝ) - 1) * -(nu ^ 2)⁻¹) + 1) nu :=
    ((hd1.add_const (lam0 : ℝ)).add (hasDerivAt_id nu)).sub_const 1
  have hfun :
      (fun x : ℝ ↦
        (1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) * (((lopt : ℝ) + (lam0 : ℝ) - 1) * x⁻¹ + 1) +
          (lam0 : ℝ)) + x - 1) =
        lossPlusUpReal lam0 lopt := by
    ext x
    rw [lossPlusUpReal_def]
    ring
  rw [hfun] at hd
  convert hd using 1
  field_simp
  ring

/-- Closed-form `deriv` of `lossPlusUpReal lam0 lopt` at any `nu ≠ 0`. -/
theorem deriv_lossPlusUpReal (lam0 lopt : ℕ) {nu : ℝ} (hnu : nu ≠ 0) :
    deriv (lossPlusUpReal lam0 lopt) nu =
      -((((lopt : ℝ) - 1) ^ 2 - (lam0 : ℝ) ^ 2) / (2 * nu ^ 2)) + 1 :=
  (hasDerivAt_lossPlusUpReal lam0 lopt hnu).deriv

/-- Step parameter
$\hat{\nu}(\hat{\lambda}) = \sqrt{\frac{1}{2}((\hat{\lambda} - 1)^2 - \lambda_0^2)}$
minimizing the continuous upper loss bound `lossPlusUpReal` for a fixed threshold
`lam0 + 1 < lopt`. -/
noncomputable def nuOpt (lam0 lopt : ℕ) : ℝ :=
  Real.sqrt (1 / 2 * (((lopt : ℝ) - 1) ^ 2 - (lam0 : ℝ) ^ 2))

theorem nuOpt_def (lam0 lopt : ℕ) :
    nuOpt lam0 lopt = Real.sqrt (1 / 2 * (((lopt : ℝ) - 1) ^ 2 - (lam0 : ℝ) ^ 2)) := by
  rfl

private lemma nuOpt_radicand_pos {lam0 lopt : ℕ} (hlopt : lam0 + 1 < lopt) :
    0 < 1 / 2 * (((lopt : ℝ) - 1) ^ 2 - (lam0 : ℝ) ^ 2) := by
  have hlopt_ge : (lam0 : ℝ) + 2 ≤ (lopt : ℝ) := by exact_mod_cast hlopt
  have hlam0_nn : (0 : ℝ) ≤ (lam0 : ℝ) := Nat.cast_nonneg lam0
  nlinarith

private lemma sq_nuOpt {lam0 lopt : ℕ} (hlopt : lam0 + 1 < lopt) :
    nuOpt lam0 lopt ^ 2 = 1 / 2 * (((lopt : ℝ) - 1) ^ 2 - (lam0 : ℝ) ^ 2) := by
  rw [nuOpt_def]
  exact Real.sq_sqrt (nuOpt_radicand_pos hlopt).le

/-- For `lam0 + 1 < lopt`, the optimal upper-bound step parameter `nuOpt lam0 lopt` is strictly
positive. -/
theorem nuOpt_pos {lam0 lopt : ℕ} (hlopt : lam0 + 1 < lopt) :
    0 < nuOpt lam0 lopt := by
  rw [nuOpt_def]
  exact Real.sqrt_pos.mpr (nuOpt_radicand_pos hlopt)

/-- For `lam0 + 1 < lopt` and `0 < nu`, the derivative of `lossPlusUpReal lam0 lopt` vanishes at
`nu` if and only if `nu = nuOpt lam0 lopt`. -/
theorem deriv_lossPlusUpReal_eq_zero_iff {lam0 lopt : ℕ} {nu : ℝ}
    (hlopt : lam0 + 1 < lopt) (hnu : 0 < nu) :
    deriv (lossPlusUpReal lam0 lopt) nu = 0 ↔ nu = nuOpt lam0 lopt := by
  rw [deriv_lossPlusUpReal lam0 lopt hnu.ne']
  have hnu0_pos : 0 < nuOpt lam0 lopt := nuOpt_pos hlopt
  have hsq := sq_nuOpt hlopt
  have h2nu : 2 * nu ^ 2 ≠ 0 := by positivity
  constructor
  · intro hderiv
    have hdiv : (((lopt : ℝ) - 1) ^ 2 - (lam0 : ℝ) ^ 2) / (2 * nu ^ 2) = 1 := by linarith
    have heq_sq : nu ^ 2 = nuOpt lam0 lopt ^ 2 := by
      have hmul := (div_eq_iff h2nu).mp hdiv
      linarith
    nlinarith
  · rintro rfl
    have hnum : ((lopt : ℝ) - 1) ^ 2 - (lam0 : ℝ) ^ 2 = 2 * nuOpt lam0 lopt ^ 2 := by linarith
    rw [hnum, div_self (by positivity)]
    ring

private lemma lossPlusUpReal_sub_nuOpt {lam0 lopt : ℕ} {nu : ℝ}
    (hlopt : lam0 + 1 < lopt) (hnu : nu ≠ 0) :
    lossPlusUpReal lam0 lopt nu - lossPlusUpReal lam0 lopt (nuOpt lam0 lopt) =
      (nu - nuOpt lam0 lopt) ^ 2 / nu := by
  have hnu0_ne : nuOpt lam0 lopt ≠ 0 := (nuOpt_pos hlopt).ne'
  have hprod :
      1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) * ((lopt : ℝ) + (lam0 : ℝ) - 1) =
        nuOpt lam0 lopt ^ 2 := by
    linarith [sq_nuOpt hlopt]
  rw [lossPlusUpReal_def, lossPlusUpReal_def]
  have h1 :
      1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) * (((lopt : ℝ) + (lam0 : ℝ) - 1) / nu + 1) =
        nuOpt lam0 lopt ^ 2 / nu + 1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) := by
    rw [mul_add, mul_one, ← mul_div_assoc, hprod]
  have h2 :
      1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) *
          (((lopt : ℝ) + (lam0 : ℝ) - 1) / nuOpt lam0 lopt + 1) =
        nuOpt lam0 lopt ^ 2 / nuOpt lam0 lopt + 1 / 2 * ((lopt : ℝ) - (lam0 : ℝ) - 1) := by
    rw [mul_add, mul_one, ← mul_div_assoc, hprod]
  rw [h1, h2]
  field_simp
  ring

/-- Strict uniqueness of the minimizer `nuOpt lam0 lopt` on `(0, ∞)`: for `lam0 + 1 < lopt` and
every `nu ∈ (0, ∞)` with `nu ≠ nuOpt lam0 lopt`,
`lossPlusUpReal lam0 lopt (nuOpt lam0 lopt) < lossPlusUpReal lam0 lopt nu`. -/
theorem lossPlusUpReal_nuOpt_lt {lam0 lopt : ℕ} {nu : ℝ} (hlopt : lam0 + 1 < lopt)
    (hnu : nu ∈ Set.Ioi (0 : ℝ)) (hne : nu ≠ nuOpt lam0 lopt) :
    lossPlusUpReal lam0 lopt (nuOpt lam0 lopt) < lossPlusUpReal lam0 lopt nu := by
  rw [Set.mem_Ioi] at hnu
  rw [← sub_pos, lossPlusUpReal_sub_nuOpt hlopt hnu.ne']
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hnu

/-- For `lam0 + 1 < lopt`, `nuOpt lam0 lopt` minimizes `lossPlusUpReal lam0 lopt` over `(0, ∞)`. -/
theorem isMinOn_lossPlusUpReal_nuOpt {lam0 lopt : ℕ} (hlopt : lam0 + 1 < lopt) :
    IsMinOn (lossPlusUpReal lam0 lopt) (Set.Ioi 0) (nuOpt lam0 lopt) := by
  intro nu hnu
  by_cases hne : nu = nuOpt lam0 lopt
  · rw [hne]
    exact le_rfl
  · exact (lossPlusUpReal_nuOpt_lt hlopt hnu hne).le

/-- As `lopt → ∞`, the fixed-threshold optimal upper-bound parameter `nuOpt lam0 lopt` diverges to
`+∞`. -/
theorem tendsto_nuOpt_atTop (lam0 : ℕ) :
    Filter.Tendsto (nuOpt lam0) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 0
  have hM_nn : 0 ≤ M := le_max_right B 0
  have hBM : B ≤ M := le_max_left B 0
  obtain ⟨N, hN⟩ := exists_nat_gt ((lam0 : ℝ) + 1 + 2 * M)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun lopt hlopt ↦ ?_⟩
  have hlopt_gt : (lam0 : ℝ) + 1 + 2 * M < (lopt : ℝ) :=
    hN.trans_le (by exact_mod_cast hlopt)
  have hlam0_nn : (0 : ℝ) ≤ (lam0 : ℝ) := Nat.cast_nonneg lam0
  have hsq_le : M ^ 2 ≤ 1 / 2 * (((lopt : ℝ) - 1) ^ 2 - (lam0 : ℝ) ^ 2) := by
    nlinarith
  rw [nuOpt_def]
  calc
    B ≤ M := hBM
    _ = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM_nn).symm
    _ ≤ Real.sqrt (1 / 2 * (((lopt : ℝ) - 1) ^ 2 - (lam0 : ℝ) ^ 2)) :=
        Real.sqrt_le_sqrt hsq_le

/-! ### Relative loss lower bound and strict unboundedness of $\mathcal{R}^+$ -/

/-- Closed-form lower bound
$\ell^+_{\mathrm{low}}(\hat{\lambda}, \nu) =
\frac{\mathcal{L}^+_{\mathrm{low}}(\hat{\lambda}, \nu)}{\hat{\lambda}}$
for the relative loss of the additive restart strategy $\mathcal{R}^+$. -/
noncomputable def relLossPlusLow (lam0 nu lopt : ℕ) : ℝ :=
  lossPlusLow lam0 nu lopt / (lopt : ℝ)

theorem relLossPlusLow_def (lam0 nu lopt : ℕ) :
    relLossPlusLow lam0 nu lopt = lossPlusLow lam0 nu lopt / (lopt : ℝ) := by
  rfl

/-- Partial-fraction expansion of `relLossPlusLow` for `0 < lopt`:
$\ell^+_{\mathrm{low}}(\hat{\lambda}, \nu) = \frac{\hat{\lambda} + \lambda_0}{2\nu} -
\frac{(\hat{\lambda} + \lambda_0)\lambda_0}{2\hat{\lambda}\nu} - \frac{1}{2} +
\frac{\lambda_0}{2\hat{\lambda}}$. -/
theorem relLossPlusLow_eq_expanded {lam0 nu lopt : ℕ} (hlopt : 0 < lopt) :
    relLossPlusLow lam0 nu lopt =
      ((lopt : ℝ) + (lam0 : ℝ)) / (2 * (nu : ℝ)) -
        ((lopt : ℝ) + (lam0 : ℝ)) * (lam0 : ℝ) / (2 * (lopt : ℝ) * (nu : ℝ)) -
        1 / 2 + (lam0 : ℝ) / (2 * (lopt : ℝ)) := by
  have hlopt0 : (lopt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlopt.ne'
  rw [relLossPlusLow_def, lossPlusLow_def]
  by_cases hnu : (nu : ℝ) = 0
  · rw [hnu]
    simp only [mul_zero, div_zero, zero_sub]
    field_simp
    ring
  · field_simp
    ring

/-- For `0 < nu` and `lam0 ≤ lopt`, `relLossPlusLow lam0 nu lopt` bounds the additive relative loss
`relLossPlus lam0 nu lopt` from below. -/
theorem relLossPlusLow_le_relLossPlus {lam0 nu lopt : ℕ} (hnu : 0 < nu) (hlopt : lam0 ≤ lopt) :
    relLossPlusLow lam0 nu lopt ≤ relLossPlus lam0 nu lopt := by
  rw [relLossPlusLow_def, relLossPlus_def, relLoss_def, ← lossPlus_def]
  exact div_le_div_of_nonneg_right (lossPlusLow_le_lossPlus hnu hlopt) (Nat.cast_nonneg lopt)

/-- For `0 < nu`, the additive relative loss lower bound `relLossPlusLow lam0 nu` tends to `+∞` as
`lopt → ∞`. -/
theorem tendsto_relLossPlusLow_atTop (lam0 : ℕ) {nu : ℕ} (hnu : 0 < nu) :
    Filter.Tendsto (relLossPlusLow lam0 nu) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 0
  have hM_nn : 0 ≤ M := le_max_right B 0
  have hBM : B ≤ M := le_max_left B 0
  have hnu_pos : (0 : ℝ) < (nu : ℝ) := Nat.cast_pos.mpr hnu
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * (lam0 : ℝ) + 1) ((nu : ℝ) * (4 * M + 1)))
  rw [Filter.eventually_atTop]
  refine ⟨N, fun lopt hlopt ↦ ?_⟩
  have hlopt_gt : max (2 * (lam0 : ℝ) + 1) ((nu : ℝ) * (4 * M + 1)) < (lopt : ℝ) :=
    hN.trans_le (by exact_mod_cast hlopt)
  have hgt1 : 2 * (lam0 : ℝ) + 1 < (lopt : ℝ) := (le_max_left _ _).trans_lt hlopt_gt
  have hgt2 : (nu : ℝ) * (4 * M + 1) < (lopt : ℝ) := (le_max_right _ _).trans_lt hlopt_gt
  have hlam0_nn : (0 : ℝ) ≤ (lam0 : ℝ) := Nat.cast_nonneg lam0
  have hlopt_pos : (0 : ℝ) < (lopt : ℝ) := by linarith
  have hdiff_ge : 1 / 2 * (lopt : ℝ) ≤ (lopt : ℝ) - (lam0 : ℝ) := by linarith
  have hdiv_ge : 4 * M ≤ ((lopt : ℝ) + (lam0 : ℝ)) / (nu : ℝ) - 1 := by
    have hmul_le : (nu : ℝ) * (4 * M + 1) ≤ (lopt : ℝ) + (lam0 : ℝ) := by linarith
    have h4M1 : 4 * M + 1 ≤ ((lopt : ℝ) + (lam0 : ℝ)) / (nu : ℝ) :=
      (le_div_iff₀' hnu_pos).mpr hmul_le
    linarith
  have hprod_ge : M * (lopt : ℝ) ≤ lossPlusLow lam0 nu lopt := by
    rw [lossPlusLow_def]
    have hf1 : 1 / 4 * (lopt : ℝ) ≤ 1 / 2 * ((lopt : ℝ) - (lam0 : ℝ)) := by linarith
    have hmul := mul_le_mul hf1 hdiv_ge (by positivity) (by linarith)
    linarith
  rw [relLossPlusLow_def]
  exact hBM.trans ((le_div_iff₀ hlopt_pos).mpr hprod_ge)

/-- Every additive restart strategy `seqPlus lam0 nu` with `0 < nu` is strictly unbounded. -/
theorem isStrictlyUnboundedRS_seqPlus (lam0 : ℕ) {nu : ℕ} (hnu : 0 < nu) :
    IsStrictlyUnboundedRS (seqPlus lam0 nu) := by
  rw [isStrictlyUnboundedRS_def]
  refine ⟨relLossPlusLow lam0 nu, fun lopt hlopt ↦ ?_, tendsto_relLossPlusLow_atTop lam0 hnu⟩
  rw [seqPlus_zero] at hlopt
  rw [← relLossPlus_def]
  exact relLossPlusLow_le_relLossPlus hnu hlopt

/-- Every additive restart strategy `seqPlus lam0 nu` with `0 < nu` is unbounded. -/
theorem isUnboundedRS_seqPlus (lam0 : ℕ) {nu : ℕ} (hnu : 0 < nu) :
    IsUnboundedRS (seqPlus lam0 nu) :=
  (isStrictlyUnboundedRS_seqPlus lam0 hnu).isUnboundedRS

/-- For `0 < nu`, the additive relative loss `relLossPlus lam0 nu` tends to `+∞` as `lopt → ∞`. -/
theorem tendsto_relLossPlus_atTop (lam0 : ℕ) {nu : ℕ} (hnu : 0 < nu) :
    Filter.Tendsto (relLossPlus lam0 nu) Filter.atTop Filter.atTop := by
  have h : relLossPlus lam0 nu = relLoss (seqPlus lam0 nu) := funext (relLossPlus_def lam0 nu)
  rw [h, ← isStrictlyUnboundedRS_iff_tendsto_atTop]
  exact isStrictlyUnboundedRS_seqPlus lam0 hnu

/-- The additive restart strategy family $\mathcal{R}^+$ indexed by positive step sizes
`nu : {n : ℕ // 0 < n}` is not asymptotically optimal. -/
theorem not_isAsymptoticallyOptimalFamily_seqPlus (lam0 : ℕ) :
    ¬ IsAsymptoticallyOptimalFamily (fun nu : {n : ℕ // 0 < n} ↦ seqPlus lam0 nu.1) := by
  rw [isAsymptoticallyOptimalFamily_def]
  rintro ⟨pHat, bHat, hOpt⟩
  rw [isOptimalRestartParam_def] at hOpt
  exact isUnboundedRS_iff.mp (isUnboundedRS_seqPlus lam0 Nat.one_pos)
    (hOpt.1 ⟨1, Nat.one_pos⟩)

/-! ### Relative loss lower bound and strict unboundedness of $\mathcal{R}^\#$ -/

/-- Piecewise closed-form lower bound
$\ell^\#_{\mathrm{low}}(\hat{\lambda}, \alpha) =
\frac{\mathcal{L}^\#_{\mathrm{low}}(\hat{\lambda}, \alpha)}{\hat{\lambda}}$
for the relative loss of the power-law restart strategy $\mathcal{R}^\#$. -/
noncomputable def relLossPowLow (lam0 : ℕ) (alpha : ℝ) (lopt : ℕ) : ℝ :=
  lossPowLow lam0 alpha lopt / (lopt : ℝ)

theorem relLossPowLow_def (lam0 : ℕ) (alpha : ℝ) (lopt : ℕ) :
    relLossPowLow lam0 alpha lopt = lossPowLow lam0 alpha lopt / (lopt : ℝ) := by
  rfl

/-- Factored representation of `relLossPowLow` in the active regime `lam0 < lopt` (`0 < lam0`,
`0 < alpha`):
$\ell^\#_{\mathrm{low}}(\hat{\lambda}, \alpha) = \frac{\lambda_0}{\alpha + 1}
\frac{1}{\hat{\lambda}} \left(\sqrt[\alpha]{\frac{\hat{\lambda} - 1}{\lambda_0}}\right)^{\alpha + 1}
\left(1 - \sqrt[\alpha]{\frac{\lambda_0}{\hat{\lambda} - 1}}\right)^{\alpha + 1}$. -/
theorem relLossPowLow_eq_factored {lam0 lopt : ℕ} {alpha : ℝ}
    (hlam0 : 0 < lam0) (halpha : 0 < alpha) (hlopt : lam0 < lopt) :
    relLossPowLow lam0 alpha lopt =
      (lam0 : ℝ) / (alpha + 1) * (1 / (lopt : ℝ)) *
        ((((lopt : ℝ) - 1) / (lam0 : ℝ)) ^ (1 / alpha)) ^ (alpha + 1) *
        (1 - ((lam0 : ℝ) / ((lopt : ℝ) - 1)) ^ (1 / alpha)) ^ (alpha + 1) := by
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have hlopt_ge : (lam0 : ℝ) + 1 ≤ (lopt : ℝ) := by exact_mod_cast hlopt
  have hsub1_pos : 0 < (lopt : ℝ) - 1 := by linarith
  set q : ℝ := ((lopt : ℝ) - 1) / (lam0 : ℝ)
  have hq_ge_one : 1 ≤ q := (one_le_div hlam0_pos).mpr (by linarith)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge_one
  set u : ℝ := q ^ (1 / alpha)
  have hu_ge_one : 1 ≤ u := Real.one_le_rpow hq_ge_one (by positivity)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge_one
  have hinv_eq : ((lam0 : ℝ) / ((lopt : ℝ) - 1)) ^ (1 / alpha) = u⁻¹ := by
    have hq_inv : (lam0 : ℝ) / ((lopt : ℝ) - 1) = q⁻¹ := (inv_div _ _).symm
    rw [hq_inv, Real.inv_rpow hq_pos.le]
  have hone_sub_nn : 0 ≤ 1 - u⁻¹ := by
    have hu_inv_le : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu_ge_one
    linarith
  have hu_mul : u * (1 - u⁻¹) = u - 1 := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hu_pos.ne']
  have hrpow_mul :
      (u - 1) ^ (alpha + 1) = u ^ (alpha + 1) * (1 - u⁻¹) ^ (alpha + 1) := by
    rw [← hu_mul, Real.mul_rpow hu_pos.le hone_sub_nn]
  rw [relLossPowLow_def, lossPowLow_of_lt hlopt, hinv_eq]
  change ((lam0 : ℝ) / (alpha + 1) * (u - 1) ^ (alpha + 1)) / (lopt : ℝ) =
    (lam0 : ℝ) / (alpha + 1) * (1 / (lopt : ℝ)) * u ^ (alpha + 1) * (1 - u⁻¹) ^ (alpha + 1)
  rw [hrpow_mul]
  ring

/-- For `0 < lam0`, `1 ≤ alpha`, and `lam0 ≤ lopt`, `relLossPowLow lam0 alpha lopt` bounds the
power-law relative loss `relLossPow lam0 alpha lopt` from below. -/
theorem relLossPowLow_le_relLossPow {lam0 lopt : ℕ} {alpha : ℝ}
    (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha) (hlopt : lam0 ≤ lopt) :
    relLossPowLow lam0 alpha lopt ≤ relLossPow lam0 alpha lopt := by
  rw [relLossPowLow_def, relLossPow_def, relLoss_def, ← lossPow_def]
  exact div_le_div_of_nonneg_right
    (lossPowLow_le_lossPow hlam0 halpha hlopt) (Nat.cast_nonneg lopt)

/-- For `0 < lam0` and `1 ≤ alpha`, the power-law relative loss lower bound
`relLossPowLow lam0 alpha` tends to `+∞` as `lopt → ∞`. -/
theorem tendsto_relLossPowLow_atTop {lam0 : ℕ} {alpha : ℝ}
    (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha) :
    Filter.Tendsto (relLossPowLow lam0 alpha) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hBM : B ≤ M := le_max_left B 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right B 1)
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr hlam0
  have halpha_pos : 0 < alpha := zero_lt_one.trans_le halpha
  have ha1_pos : 0 < alpha + 1 := by positivity
  let c : ℝ := (1 / 2 : ℝ) ^ (alpha + 1) / (2 * (alpha + 1))
  have hc_pos : 0 < c := by positivity
  let K : ℝ := max 2 (M / c)
  have hK_ge2 : 2 ≤ K := le_max_left 2 (M / c)
  have hK_pos : 0 < K := by positivity
  have hMcK : M ≤ c * K := by
    have hdiv : M / c ≤ K := le_max_right 2 (M / c)
    rwa [div_le_iff₀' hc_pos] at hdiv
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((lam0 : ℝ) + 1) ((lam0 : ℝ) * K ^ alpha + 1))
  rw [Filter.eventually_atTop]
  refine ⟨N, fun lopt hlopt ↦ ?_⟩
  have hlopt_gt : max ((lam0 : ℝ) + 1) ((lam0 : ℝ) * K ^ alpha + 1) < (lopt : ℝ) :=
    hN.trans_le (by exact_mod_cast hlopt)
  have hlopt_gt_lam0 : lam0 < lopt := by
    have hcast : (lam0 : ℝ) + 1 < (lopt : ℝ) := (le_max_left _ _).trans_lt hlopt_gt
    have hcast' : (lam0 : ℝ) < (lopt : ℝ) := by linarith
    exact_mod_cast hcast'
  have hlopt_ge2 : (2 : ℝ) ≤ (lopt : ℝ) := by
    have : 2 ≤ lopt := by omega
    exact_mod_cast this
  have hlopt_pos : (0 : ℝ) < (lopt : ℝ) := by positivity
  set q : ℝ := ((lopt : ℝ) - 1) / (lam0 : ℝ)
  have hKa_le_q : K ^ alpha ≤ q := by
    have hmul : (lam0 : ℝ) * K ^ alpha + 1 < (lopt : ℝ) := (le_max_right _ _).trans_lt hlopt_gt
    exact (le_div_iff₀' hlam0_pos).mpr (by linarith)
  have hq_pos : 0 < q := (Real.rpow_pos_of_pos hK_pos alpha).trans_le hKa_le_q
  set u : ℝ := q ^ (1 / alpha)
  have hK_le_u : K ≤ u := by
    have hr :=
      Real.rpow_le_rpow (Real.rpow_nonneg hK_pos.le alpha) hKa_le_q (by positivity : 0 ≤ 1 / alpha)
    rwa [← Real.rpow_mul hK_pos.le, mul_one_div_cancel halpha_pos.ne', Real.rpow_one] at hr
  have hu_ge2 : 2 ≤ u := hK_ge2.trans hK_le_u
  have hu_pos : 0 < u := by positivity
  have hrpow_ge : (1 / 2 * u) ^ (alpha + 1) ≤ (u - 1) ^ (alpha + 1) :=
    Real.rpow_le_rpow (by positivity) (by linarith) ha1_pos.le
  have hu_pow : u ^ (alpha + 1) = q * u := by
    rw [Real.rpow_add hu_pos alpha 1, Real.rpow_one]
    congr 1
    dsimp [u]
    rw [← Real.rpow_mul hq_pos.le, one_div_mul_cancel halpha_pos.ne', Real.rpow_one]
  have hhalf_pow : (1 / 2 * u) ^ (alpha + 1) = (1 / 2 : ℝ) ^ (alpha + 1) * (q * u) := by
    rw [Real.mul_rpow (by norm_num) hu_pos.le, hu_pow]
  have hloss_ge : M * (lopt : ℝ) ≤ lossPowLow lam0 alpha lopt := by
    rw [lossPowLow_of_lt hlopt_gt_lam0]
    change M * (lopt : ℝ) ≤ (lam0 : ℝ) / (alpha + 1) * (u - 1) ^ (alpha + 1)
    have hstep1 :
        2 * c * ((lopt : ℝ) - 1) * u =
          (lam0 : ℝ) / (alpha + 1) * ((1 / 2 : ℝ) ^ (alpha + 1) * (q * u)) := by
      dsimp [c, q]
      have hlam0_ne : (lam0 : ℝ) ≠ 0 := hlam0_pos.ne'
      have ha1_ne : alpha + 1 ≠ 0 := ha1_pos.ne'
      field_simp
    have hstep2 :
        (lam0 : ℝ) / (alpha + 1) * ((1 / 2 : ℝ) ^ (alpha + 1) * (q * u)) ≤
          (lam0 : ℝ) / (alpha + 1) * (u - 1) ^ (alpha + 1) := by
      rw [← hhalf_pow]
      exact mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
    have hhalf_lopt : 1 / 2 * (lopt : ℝ) ≤ (lopt : ℝ) - 1 := by linarith
    have hcu : c * K ≤ c * u := mul_le_mul_of_nonneg_left hK_le_u hc_pos.le
    calc
      M * (lopt : ℝ)
        ≤ (c * K) * (lopt : ℝ) := mul_le_mul_of_nonneg_right hMcK hlopt_pos.le
      _ ≤ (c * u) * (lopt : ℝ) := mul_le_mul_of_nonneg_right hcu hlopt_pos.le
      _ = 2 * c * (1 / 2 * (lopt : ℝ)) * u := by ring
      _ ≤ 2 * c * ((lopt : ℝ) - 1) * u := by
          have h2cu : 0 ≤ 2 * c * u := by positivity
          nlinarith
      _ ≤ (lam0 : ℝ) / (alpha + 1) * (u - 1) ^ (alpha + 1) := hstep1 ▸ hstep2
  rw [relLossPowLow_def]
  exact hBM.trans ((le_div_iff₀ hlopt_pos).mpr hloss_ge)

/-- Every power-law restart strategy `seqPow lam0 alpha` with `0 < lam0` and `1 ≤ alpha` is
strictly unbounded. -/
theorem isStrictlyUnboundedRS_seqPow {lam0 : ℕ} {alpha : ℝ}
    (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha) :
    IsStrictlyUnboundedRS (seqPow lam0 alpha) := by
  rw [isStrictlyUnboundedRS_def]
  refine ⟨relLossPowLow lam0 alpha, fun lopt hlopt ↦ ?_,
    tendsto_relLossPowLow_atTop hlam0 halpha⟩
  rw [seqPow_zero] at hlopt
  rw [← relLossPow_def]
  exact relLossPowLow_le_relLossPow hlam0 halpha hlopt

/-- Every power-law restart strategy `seqPow lam0 alpha` with `0 < lam0` and `1 ≤ alpha` is
unbounded. -/
theorem isUnboundedRS_seqPow {lam0 : ℕ} {alpha : ℝ}
    (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha) :
    IsUnboundedRS (seqPow lam0 alpha) :=
  (isStrictlyUnboundedRS_seqPow hlam0 halpha).isUnboundedRS

/-- For `0 < lam0` and `1 ≤ alpha`, the power-law relative loss `relLossPow lam0 alpha` tends to
`+∞` as `lopt → ∞`. -/
theorem tendsto_relLossPow_atTop {lam0 : ℕ} {alpha : ℝ}
    (hlam0 : 0 < lam0) (halpha : 1 ≤ alpha) :
    Filter.Tendsto (relLossPow lam0 alpha) Filter.atTop Filter.atTop := by
  have h : relLossPow lam0 alpha = relLoss (seqPow lam0 alpha) := funext (relLossPow_def lam0 alpha)
  rw [h, ← isStrictlyUnboundedRS_iff_tendsto_atTop]
  exact isStrictlyUnboundedRS_seqPow hlam0 halpha

/-- For `0 < lam0`, the power-law restart strategy family $\mathcal{R}^\#$ indexed by exponents
`alpha : {a : ℝ // 1 ≤ a}` is not asymptotically optimal. -/
theorem not_isAsymptoticallyOptimalFamily_seqPow {lam0 : ℕ} (hlam0 : 0 < lam0) :
    ¬ IsAsymptoticallyOptimalFamily (fun alpha : {a : ℝ // 1 ≤ a} ↦ seqPow lam0 alpha.1) := by
  rw [isAsymptoticallyOptimalFamily_def]
  rintro ⟨pHat, bHat, hOpt⟩
  rw [isOptimalRestartParam_def] at hOpt
  exact isUnboundedRS_iff.mp (isUnboundedRS_seqPow hlam0 le_rfl)
    (hOpt.1 ⟨1, le_rfl⟩)

end Papers.arxiv_2501_10173

end
