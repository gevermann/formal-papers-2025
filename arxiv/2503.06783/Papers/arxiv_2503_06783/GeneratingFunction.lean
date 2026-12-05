module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Stefano Favaro, "A new look
   on large deviations and concentration inequalities for the Ewens-Pitman model",
   arXiv:2503.06783, https://arxiv.org/abs/2503.06783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2503_06783.Martingale
public import Papers.arxiv_2503_06783.RateFunction

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Order.Partition.Finpartition

/-!
# Moment-Generating Function Generating Series, Radius, and Prabhakar Representations

Formalizes Section 2.1 and Section 2.2 (`\eqref{DEFGF}`, Lemma `\label{L-GF}`, `\eqref{RF}`,
`\eqref{SOLF}`, `\eqref{INITVAL}`, `\eqref{DEFCF}`, `\eqref{MNCALFT}`, `\eqref{SHARPMNT1}`,
`\eqref{SHARPMNT1THETA}`, and `\eqref{SHARPMNT1THETA_int}`) of
*A new look on large deviations and concentration inequalities for the Ewens-Pitman model*
(`arXiv:2503.06783`):

- The generating function $F(t, z) = \sum_{n=1}^\infty m_n(t) z^{n-1}$, its piecewise exact radius
  of convergence $\mathrm{epMGFRadius}(\alpha, t)$ ($d(t) = 1 - ((e^t - 1)/e^t)^{1/\alpha}$ for
  $t > 0$ and $1$ for $t \le 0$), divergence for $1 \le \|z\|$, and refutation of `\eqref{RF}` for
  $t \ne 0$ (see `SharpExpansion.lean` for the exact summability equivalence
  `epMGFGeneratingFunction_summable_iff` on $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$).
- Boundary evaluations $F(t, 0) = e^t$ and $F(0, z) = (1 - z)^{-1}$ (see
  `GeneratingFunctionPDE.lean` for the closed-form solution `\eqref{SOLF}` and first-order linear
  PDE `\eqref{DIFEQF}` on the full open disk $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$).
- The reduced generating function $\mathcal{F}(t, z) = (1 - z) F(t, z)$ and its power-series
  coefficients $m_n^{\mathcal{F}}(t)$.
- Exact rising-factorial/Gamma series expansions for $m_n(t)$ when $\theta = 0$ and for general
  $\theta > -\alpha$, together with the Prabhakar integral representation of $m_n(t)$.

## Main declarations

- `epMGFGeneratingFunction`, `epMGFGeneratingFunction_def`: generating function $F(t, z)$
  (`\eqref{DEFGF}`).
- `epMGFClosedForm`, `epMGFClosedForm_def`: closed-form expression (`\eqref{SOLF}`).
- `epMGFRadius`, `epMGFRadius_def`, `epMGFRadius_of_pos`, `epMGFRadius_of_nonpos`,
  `epMGFRadius_pos`, `epMGFRadius_le_one`, `exp_neg_lt_epMGFRadius_of_pos`,
  `continuous_epMGFRadius`: exact piecewise radius of convergence of $F(t, \cdot)$.
- `epMGFGeneratingFunction_not_summable_of_one_le_norm`, `erratum_lgf_radius_counterexample`,
  `epMGFClosedForm_singularity_denom_eq_zero`: divergence for $1 \le \|z\|$, refutation of
  `\eqref{RF}` for $t \ne 0$, and denominator zero at $d(t) \in (0, 1)$ for $t > 0$.
- `epMGFGeneratingFunction_zero_arg`, `epMGFGeneratingFunction_zero_param`: boundary conditions
  (`\eqref{INITVAL}`).
- `epReducedGF`, `epReducedGF_def`, `epReducedGFCoeff`, `epReducedGFCoeff_def`: reduced generating
  function $\mathcal{F}(t, z)$ and series coefficients (`\eqref{MNCALFT}`; see
  `GeneratingFunctionPDE.lean` for `epReducedGF_eq_tsum`, `epMGFGeneratingFunction_eq_closedForm`,
  and `epMGFGeneratingFunction_pde`).
- `epMGF_theta_zero_series`, `epMGF_series_theta`, `epMGF_eq_integral_prabhakar`: exact series
  and Prabhakar integral formulas (`\eqref{SHARPMNT1}`, `\eqref{SHARPMNT1THETA}`,
  `\eqref{SHARPMNT1THETA_int}`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2503.06783, lines 375–595):
- Section 2.1 (`\eqref{SHARPMNT1}`, `\eqref{DEFGF}`, Lemma `\label{L-GF}`, `\eqref{RF}`,
  `\eqref{SOLF}`, `\eqref{DIFEQF}`, `\eqref{INITVAL}`, `\eqref{DEFCF}`, `\eqref{MNCALFT}`):
  `epMGFGeneratingFunction`, `epMGFClosedForm`, `epMGFRadius`,
  `epMGFGeneratingFunction_not_summable_of_one_le_norm`, `erratum_lgf_radius_counterexample`,
  `epMGFClosedForm_singularity_denom_eq_zero`, `epMGFGeneratingFunction_zero_arg`,
  `epMGFGeneratingFunction_zero_param`, `epReducedGF`, `epReducedGFCoeff`,
  `epMGF_theta_zero_series`.
- Section 2.2 (`\eqref{SHARPMNT1THETA}`, `\eqref{SHARPMNT1THETA_int}`):
  `epMGF_series_theta`, `epMGF_eq_integral_prabhakar`.

## Formalization Notes

- Display `\eqref{RF}` in Lemma `\label{L-GF}` (`main.tex`, line 391) states the radius of
  convergence of $F(t, \cdot)$ as $R^F(t) = 1 + |(e^t - 1)/e^t|^{1/\alpha}$, which exceeds $1$ for
  every $t \ne 0$. In fact, for every $t \in \mathbb{R}$ and $\alpha \in (0, 1)$,
  $m_{n+1}(t) \ge (1 - \alpha) e^t / n$, so the series diverges whenever $1 \le \|z\|$
  (`epMGFGeneratingFunction_not_summable_of_one_le_norm`, `erratum_lgf_radius_counterexample`). The
  exact radius of convergence is piecewise (`epMGFRadius`, `epMGFGeneratingFunction_summable_iff`
  in `SharpExpansion.lean`): for $t > 0$ it equals
  $d(t) = 1 - ((e^t - 1)/e^t)^{1/\alpha} \in (e^{-t}, 1)$ (where `\eqref{SOLF}` has a pole,
  `epMGFClosedForm_singularity_denom_eq_zero`, and $m_n(t) \sim \alpha^{-1} d(t)^{-n}$), whereas
  for $t \le 0$ it equals $1$ (governed by the branch point of $(1 - z)^\alpha$ at $z = 1$, rather
  than $1 - |(e^t - 1)/e^t|^{1/\alpha} = 1 - (e^{-t} - 1)^{1/\alpha} < 1$ for $t < 0$).
-/

@[expose] public section

namespace Papers.arxiv_2503_06783

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal Nat Real

/-! ### Generating Function Definitions and Elementary MGF Bounds -/

/-- Generating function $F(t, z) = \sum_{n=1}^\infty m_n(t) z^{n-1}$ of the sequence of
moment-generating functions of $K_n$ under $\mathbb{P}_{\alpha,0}$ (`\eqref{DEFGF}`). -/
noncomputable def epMGFGeneratingFunction (α t : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (epMGF α 0 (n + 1) t : ℂ) * z ^ n

/-- Definitional unfolding of `epMGFGeneratingFunction`. -/
theorem epMGFGeneratingFunction_def (α t : ℝ) (z : ℂ) :
    epMGFGeneratingFunction α t z = ∑' n : ℕ, (epMGF α 0 (n + 1) t : ℂ) * z ^ n := rfl

/-- Closed-form expression for the generating function $F(t, z)$ (`\eqref{SOLF}`). -/
noncomputable def epMGFClosedForm (α t : ℝ) (z : ℂ) : ℂ :=
  (1 / (1 - z)) *
    (1 - ((Real.exp t - 1 : ℝ) : ℂ) /
      (((Real.exp t - 1 : ℝ) : ℂ) - (Real.exp t : ℂ) * (1 - z) ^ (α : ℂ)))

/-- Definitional unfolding of `epMGFClosedForm`. -/
theorem epMGFClosedForm_def (α t : ℝ) (z : ℂ) :
    epMGFClosedForm α t z =
      (1 / (1 - z)) *
        (1 - ((Real.exp t - 1 : ℝ) : ℂ) /
          (((Real.exp t - 1 : ℝ) : ℂ) - (Real.exp t : ℂ) * (1 - z) ^ (α : ℂ))) := rfl

/-- Exact piecewise radius of convergence of the generating series
$F(t, z) = \sum_{n=1}^\infty m_n(t) z^{n-1}$ at $\theta = 0$: equal to
$d(t) = 1 - ((e^t - 1) / e^t)^{1/\alpha}$ for $t > 0$ and $1$ for $t \le 0$
(repaired form of `\eqref{RF}` in Lemma `\label{L-GF}`). -/
noncomputable def epMGFRadius (α t : ℝ) : ℝ :=
  if 0 < t then contractionFactor α t else 1

/-- Definitional unfolding of `epMGFRadius`. -/
theorem epMGFRadius_def (α t : ℝ) :
    epMGFRadius α t = if 0 < t then contractionFactor α t else 1 := rfl

/-- Evaluation of `epMGFRadius` for $t > 0$: equal to `contractionFactor α t`. -/
theorem epMGFRadius_of_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    epMGFRadius α t = contractionFactor α t := by
  rw [epMGFRadius_def, ite_eq_left ht]

/-- Evaluation of `epMGFRadius` for $t \le 0$: equal to $1$. -/
@[simp]
theorem epMGFRadius_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    epMGFRadius α t = 1 := by
  rw [epMGFRadius_def, ite_eq_right (not_lt.mpr ht)]

/-- Positivity $0 < \mathrm{epMGFRadius}(\alpha, t)$ for $\alpha > 0$ and all $t \in \mathbb{R}$. -/
theorem epMGFRadius_pos {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    0 < epMGFRadius α t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [epMGFRadius_of_nonpos α ht]; exact zero_lt_one
  · rw [epMGFRadius_of_pos α ht]; exact contractionFactor_pos hα0 ht

/-- Upper bound $\mathrm{epMGFRadius}(\alpha, t) \le 1$ for $\alpha > 0$ and all
$t \in \mathbb{R}$. -/
theorem epMGFRadius_le_one {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    epMGFRadius α t ≤ 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [epMGFRadius_of_nonpos α ht]
  · rw [epMGFRadius_of_pos α ht]; exact (contractionFactor_lt_one hα0 ht).le

/-- Strict separation $e^{-t} < \mathrm{epMGFRadius}(\alpha, t)$ for $\alpha \in (0, 1)$ and
$t > 0$. -/
theorem exp_neg_lt_epMGFRadius_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) < epMGFRadius α t := by
  rw [epMGFRadius_of_pos α ht, contractionFactor_def, sub_div, div_self (Real.exp_pos t).ne',
    one_div, ← Real.exp_neg]
  have hq0 : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hq1 : 1 - Real.exp (-t) < 1 := sub_lt_self 1 (Real.exp_pos (-t))
  have hrpow : (1 - Real.exp (-t)) ^ (1 / α) < (1 - Real.exp (-t)) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt hq0 hq1 (one_lt_one_div hα0 hα1)
  rw [Real.rpow_one] at hrpow
  linarith

/-- Continuity of $t \mapsto \mathrm{epMGFRadius}(\alpha, t)$ on $\mathbb{R}$ for $\alpha > 0$. -/
theorem continuous_epMGFRadius {α : ℝ} (hα0 : 0 < α) :
    Continuous (epMGFRadius α) := by
  let g : ℝ → ℝ := fun s ↦ 1 - (1 - Real.exp (-s)) ^ (1 / α)
  have hg : Continuous g :=
    continuous_const.sub ((Real.continuous_rpow_const (one_div_pos.mpr hα0).le).comp
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)))
  have heq : epMGFRadius α = fun s ↦ if s ≤ 0 then 1 else g s := by
    ext s
    by_cases hs : s ≤ 0
    · rw [ite_eq_left hs, epMGFRadius_of_nonpos α hs]
    · have hs' : 0 < s := lt_of_not_ge hs
      rw [ite_eq_right hs, epMGFRadius_of_pos α hs', contractionFactor_def, sub_div,
        div_self (Real.exp_pos s).ne', one_div, ← Real.exp_neg]
  rw [heq]
  refine continuous_if_le continuous_id continuous_const continuousOn_const hg.continuousOn
    fun s hs ↦ ?_
  have hs0 : s = 0 := hs
  subst hs0
  simp [g, Real.zero_rpow (inv_ne_zero hα0.ne')]

/-- Reduced generating function $\mathcal{F}(t, z) = (1 - z) F(t, z)$ (`\eqref{DEFCF}`). -/
noncomputable def epReducedGF (α t : ℝ) (z : ℂ) : ℂ :=
  (1 - z) * epMGFGeneratingFunction α t z

/-- Definitional unfolding of `epReducedGF`. -/
theorem epReducedGF_def (α t : ℝ) (z : ℂ) :
    epReducedGF α t z = (1 - z) * epMGFGeneratingFunction α t z := rfl

/-- Series coefficient $m_n^{\mathcal{F}}(t) = \frac{1}{n!} \sum_{k=0}^\infty
\left(\frac{e^t - 1}{e^t}\right)^k (\alpha k)^{(n)}$ of $\mathcal{F}(t, z)$ (`\eqref{MNCALFT}`). -/
noncomputable def epReducedGFCoeff (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 / (n.factorial : ℝ)) *
    ∑' k : ℕ, ((Real.exp t - 1) / Real.exp t) ^ k * (ascPochhammer ℝ n).eval (α * (k : ℝ))

/-- Definitional unfolding of `epReducedGFCoeff`. -/
theorem epReducedGFCoeff_def (α : ℝ) (n : ℕ) (t : ℝ) :
    epReducedGFCoeff α n t =
      (1 / (n.factorial : ℝ)) *
        ∑' k : ℕ, ((Real.exp t - 1) / Real.exp t) ^ k * (ascPochhammer ℝ n).eval (α * (k : ℝ)) :=
  rfl

private theorem epMGF_one_eq (α θ t : ℝ) : epMGF α θ 1 t = Real.exp t := by
  have hfn : (fun ω : EPΩ ↦ (numBlocks 1 ω : ℝ)) = fun _ ↦ 1 := by
    ext ω; simp [numBlocks_one ω]
  rw [epMGF_def, hfn, ProbabilityTheory.mgf_const]
  simp

private theorem epMGF_zero_param_eq (α θ : ℝ) (n : ℕ) : epMGF α θ n 0 = 1 := by
  rw [epMGF_def, ProbabilityTheory.mgf_zero]

/-- Nonnegativity of the moment-generating function $m_n(t) \ge 0$. -/
theorem epMGF_nonneg (α θ : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ epMGF α θ n t := by
  rw [epMGF_def, ProbabilityTheory.mgf]
  exact integral_nonneg fun _ ↦ Real.exp_nonneg _

/-- Exponential upper bound $m_n(t) \le \exp(n \max(t, 0))$ for all $t \in \mathbb{R}$. -/
theorem epMGF_le_exp_mul (α θ : ℝ) (n : ℕ) (t : ℝ) :
    epMGF α θ n t ≤ Real.exp ((n : ℝ) * max t 0) := by
  have h1 : epMGF α θ n t ≤ ∫ _ : EPΩ, Real.exp ((n : ℝ) * max t 0) ∂epMeasure α θ := by
    rw [epMGF_def, ProbabilityTheory.mgf]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      (integrable_const _) (ae_of_all _ fun ω ↦ Real.exp_le_exp.mpr ?_)
    have hk_nonneg : (0 : ℝ) ≤ (numBlocks n ω : ℝ) := Nat.cast_nonneg _
    have hk_le : (numBlocks n ω : ℝ) ≤ (n : ℝ) := by exact_mod_cast numBlocks_le n ω
    calc t * (numBlocks n ω : ℝ)
        ≤ max t 0 * (numBlocks n ω : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left t 0) hk_nonneg
      _ ≤ max t 0 * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hk_le (le_max_right t 0)
      _ = (n : ℝ) * max t 0 := mul_comm _ _
  simpa [Measure.real] using h1

private lemma ascPochhammer_one_sub_div_factorial_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ {n : ℕ}, 1 ≤ n → (1 - α) / (n : ℝ) ≤ (ascPochhammer ℝ n).eval (1 - α) / (n.factorial : ℝ)
  | 1, _ => by
    simp [ascPochhammer_one]
  | n + 2, _ => by
    have ih := ascPochhammer_one_sub_div_factorial_ge hα0 hα1 (Nat.le_add_left 1 n)
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_comm]
    have hstep : ((n + 1 : ℝ) / ((n + 2 : ℕ) : ℝ)) ≤
        (1 - α + ((n + 1 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    have hnonneg1 : 0 ≤ (1 - α) / ((n + 1 : ℕ) : ℝ) := by positivity
    have hnonneg2 : 0 ≤ (n + 1 : ℝ) / ((n + 2 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul ih hstep hnonneg2 (le_trans hnonneg1 ih)
    have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := rfl
    calc (1 - α) / ((n + 2 : ℕ) : ℝ)
        = ((1 - α) / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hn1]; push_cast; ring
      _ ≤ (ascPochhammer ℝ (n + 1)).eval (1 - α) / ((n + 1).factorial : ℝ) *
            ((1 - α + ((n + 1 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ)) := hmul
      _ = (ascPochhammer ℝ (n + 1)).eval (1 - α) / ((n + 1 + 1 : ℕ) : ℝ) *
            ((1 - α + ((n + 1 : ℕ) : ℝ)) / ((n + 1).factorial : ℝ)) := by
          rw [hcast]; ring

private lemma epMGF_theta_zero_ge_one_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    ((1 - α) * Real.exp t) * ((1 : ℝ) / (n : ℝ)) ≤ epMGF α 0 (n + 1) t := by
  have hsum : epMGF α 0 (n + 1) t =
      ∑ Q : PartitionN n, (epMeasure α 0).real {ω | ω n = Q} * Real.exp (t * (Q.parts.card : ℝ)) :=
    integral_comp_eval_eq_sum α 0 n (fun Q ↦ Real.exp (t * (Q.parts.card : ℝ)))
  have hsingle : (epMeasure α 0).real {ω | ω n = (⊤ : PartitionN n)} *
      Real.exp (t * ((⊤ : PartitionN n).parts.card : ℝ)) ≤ epMGF α 0 (n + 1) t := by
    rw [hsum]
    exact Finset.single_le_sum
      (f := fun Q : PartitionN n ↦
        (epMeasure α 0).real {ω | ω n = Q} * Real.exp (t * (Q.parts.card : ℝ)))
      (fun Q _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
      (Finset.mem_univ (⊤ : PartitionN n))
  have hne : Finset.Icc 1 (n + 1) ≠ ∅ := (Finset.nonempty_Icc.mpr (by omega)).ne_empty
  have hparts : (⊤ : PartitionN n).parts = {Finset.Icc 1 (n + 1)} := by
    have hsub := Finpartition.parts_top_subset (Finset.Icc 1 (n + 1))
    obtain ⟨C, hC⟩ := (⊤ : PartitionN n).parts_nonempty hne
    have hCeq : C = Finset.Icc 1 (n + 1) := Finset.mem_singleton.1 (hsub hC)
    exact hsub.antisymm (Finset.singleton_subset_iff.2 (hCeq ▸ hC))
  have hcard : (⊤ : PartitionN n).parts.card = 1 := by rw [hparts, Finset.card_singleton]
  have hmeas := measureReal_eval_eq hα0 hα1 (by linarith : -α < 0) n (⊤ : PartitionN n)
  rw [hcard, hparts] at hmeas
  simp only [Nat.sub_self, pow_zero, ascPochhammer_zero, Polynomial.eval_one, mul_one, zero_add,
    Finset.prod_singleton, Nat.card_Icc, Nat.add_sub_cancel] at hmeas
  have hpoch1 : (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq 1
      (fun j _ ↦ by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith), Real.Gamma_one, div_one,
      add_comm 1 (n : ℝ), Real.Gamma_nat_eq_factorial]
  rw [hpoch1] at hmeas
  rw [hmeas, hcard, Nat.cast_one, mul_one, one_div_mul_eq_div] at hsingle
  have hge := ascPochhammer_one_sub_div_factorial_ge hα0 hα1 hn
  calc ((1 - α) * Real.exp t) * ((1 : ℝ) / (n : ℝ))
      = ((1 - α) / (n : ℝ)) * Real.exp t := by ring
    _ ≤ ((ascPochhammer ℝ n).eval (1 - α) / (n.factorial : ℝ)) * Real.exp t :=
        mul_le_mul_of_nonneg_right hge (Real.exp_nonneg t)
    _ ≤ epMGF α 0 (n + 1) t := hsingle

/-- Divergence of the generating series $F(t, z)$ for all $1 \le \|z\|$ and $t \in \mathbb{R}$,
showing the radius of convergence is at most $1$ (refuting `\eqref{RF}`). -/
theorem epMGFGeneratingFunction_not_summable_of_one_le_norm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (t : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ¬ Summable (fun n : ℕ ↦ (epMGF α 0 (n + 1) t : ℂ) * z ^ n) := by
  intro hsum
  have hnorm : Summable (fun n : ℕ ↦ epMGF α 0 (n + 1) t * ‖z‖ ^ n) := by
    refine hsum.norm.congr fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (epMGF_nonneg α 0 (n + 1) t), norm_pow]
  have hc : 0 < (1 - α) * Real.exp t := mul_pos (by linarith) (Real.exp_pos t)
  have hdiv : Summable (fun n : ℕ ↦ ((1 - α) * Real.exp t) * ((1 : ℝ) / (n : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr hnorm)
    have hk : 1 ≤ k + 1 := Nat.le_add_left 1 k
    calc ((1 - α) * Real.exp t) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))
        ≤ epMGF α 0 (k + 1 + 1) t := epMGF_theta_zero_ge_one_div hα0 hα1 t hk
      _ = epMGF α 0 (k + 1 + 1) t * 1 := by ring
      _ ≤ epMGF α 0 (k + 1 + 1) t * ‖z‖ ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hz) (epMGF_nonneg α 0 (k + 1 + 1) t)
  exact Real.not_summable_one_div_natCast
    ((hdiv.mul_left (((1 - α) * Real.exp t)⁻¹)).congr fun n ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])

/-- Counterexample refuting the compiled radius formula `\eqref{RF}` in Lemma `\label{L-GF}`:
for every $\alpha \in (0, 1)$ and $t \ne 0$, it is false that the generating series of $F(t, z)$
converges for all $z \in \mathbb{C}$ with $\|z\| < 1 + |(e^t - 1) / e^t|^{1/\alpha}$. -/
theorem erratum_lgf_radius_counterexample {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ}
    (ht : t ≠ 0) :
    ¬ ∀ z : ℂ, ‖z‖ < 1 + |((Real.exp t - 1) / Real.exp t)| ^ (1 / α) →
      Summable (fun n : ℕ ↦ (epMGF α 0 (n + 1) t : ℂ) * z ^ n) := by
  intro hall
  have hsub_ne : Real.exp t - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ ht (Real.exp_injective (h.trans Real.exp_zero.symm))
  have hq_pos : 0 < |((Real.exp t - 1) / Real.exp t)| :=
    abs_pos.mpr (div_ne_zero hsub_ne (Real.exp_pos t).ne')
  have hrpow_pos : 0 < |((Real.exp t - 1) / Real.exp t)| ^ (1 / α) :=
    Real.rpow_pos_of_pos hq_pos _
  have h1_lt : ‖(1 : ℂ)‖ < 1 + |((Real.exp t - 1) / Real.exp t)| ^ (1 / α) := by
    rw [norm_one]; linarith
  exact epMGFGeneratingFunction_not_summable_of_one_le_norm hα0 hα1 t
    (by simp : 1 ≤ ‖(1 : ℂ)‖) (hall 1 h1_lt)

/-- For $t > 0$ and $\alpha \in (0, 1)$, the point $z_0 = 1 - ((e^t - 1)/e^t)^{1/\alpha}$ lies
in $(0, 1)$ and annihilates the denominator of `epMGFClosedForm α t`. -/
theorem epMGFClosedForm_singularity_denom_eq_zero {α t : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    let z₀ : ℝ := 1 - ((Real.exp t - 1) / Real.exp t) ^ (1 / α)
    z₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((Real.exp t - 1 : ℝ) : ℂ) - (Real.exp t : ℂ) * (1 - (z₀ : ℂ)) ^ (α : ℂ) = 0 := by
  intro z₀
  have het : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have hq0 : 0 < (Real.exp t - 1) / Real.exp t := by positivity
  have hq1 : (Real.exp t - 1) / Real.exp t < 1 := by
    rw [div_lt_one (Real.exp_pos t)]; linarith
  have hrpow0 : 0 < ((Real.exp t - 1) / Real.exp t) ^ (1 / α) := Real.rpow_pos_of_pos hq0 _
  have hrpow1 : ((Real.exp t - 1) / Real.exp t) ^ (1 / α) < 1 :=
    Real.rpow_lt_one hq0.le hq1 (by positivity)
  refine ⟨⟨by dsimp only [z₀]; linarith, by dsimp only [z₀]; linarith⟩, ?_⟩
  have hsub : (1 - (z₀ : ℂ)) = ((((Real.exp t - 1) / Real.exp t) ^ (1 / α) : ℝ) : ℂ) := by
    dsimp only [z₀]; push_cast; ring
  rw [hsub, ← Complex.ofReal_cpow hrpow0.le, ← Real.rpow_mul hq0.le, one_div_mul_cancel hα0.ne',
    Real.rpow_one]
  push_cast
  have hexp_ne : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  field_simp [hexp_ne]
  ring

/-- Boundary evaluation $F(t, 0) = e^t$ (`\eqref{INITVAL}`). -/
theorem epMGFGeneratingFunction_zero_arg (α t : ℝ) :
    epMGFGeneratingFunction α t 0 = (Real.exp t : ℂ) := by
  rw [epMGFGeneratingFunction_def, tsum_eq_single 0]
  · simp [epMGF_one_eq]
  · intro n hn
    simp [zero_pow hn]

/-- Boundary evaluation $F(0, z) = (1 - z)^{-1}$ for $\|z\| < 1$ (`\eqref{INITVAL}`). -/
theorem epMGFGeneratingFunction_zero_param (α : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    epMGFGeneratingFunction α 0 z = 1 / (1 - z) := by
  rw [epMGFGeneratingFunction_def]
  simp only [epMGF_zero_param_eq, Complex.ofReal_one, one_mul, one_div]
  exact (hasSum_geometric_of_norm_lt_one hz).tsum_eq

/-! ### Sharp Series Representations and Prabhakar Integral Formula -/

private lemma summable_of_eventually_step_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) {N : ℕ} (hstep : ∀ n ≥ N, a (n + 1) ≤ q * a n) :
    Summable a := by
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k ↦ ha (k + N)) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (a N))
  induction k with
  | zero => simp
  | succ k ih =>
    calc a (k + 1 + N)
        = a ((k + N) + 1) := by ring_nf
      _ ≤ q * a (k + N) := hstep (k + N) (Nat.le_add_left N k)
      _ ≤ q * (a N * q ^ k) := mul_le_mul_of_nonneg_left ih hq0
      _ = a N * q ^ (k + 1) := by rw [pow_succ']; ring

private lemma summable_nat_mul_of_eventually_step_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) {N : ℕ} (hstep : ∀ n ≥ N, a (n + 1) ≤ q * a n) :
    Summable (fun n : ℕ ↦ (n : ℝ) * a n) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * q / (1 - q))
  let M : ℕ := max (max N 1) M₀
  let q' : ℝ := (1 + q) / 2
  have hq'0 : 0 ≤ q' := by dsimp only [q']; linarith
  have hq'1 : q' < 1 := by dsimp only [q']; linarith
  refine summable_of_eventually_step_le (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (ha n))
    hq'0 hq'1 (N := M) fun n hn ↦ ?_
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right N 1) (le_max_left _ M₀)) hn
  have hnN : N ≤ n := le_trans (le_trans (le_max_left N 1) (le_max_left _ M₀)) hn
  have hnM₀ : (M₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ M₀) hn)
  have hq_lt : 2 * q / (1 - q) < (n : ℝ) := lt_of_lt_of_le hM₀ hnM₀
  have hratio : q * ((n : ℝ) + 1) ≤ q' * (n : ℝ) := by
    have h1 : 2 * q < (n : ℝ) * (1 - q) := (div_lt_iff₀ (by linarith)).mp hq_lt
    dsimp only [q']
    ring_nf at h1 ⊢
    linarith
  calc ((n + 1 : ℕ) : ℝ) * a (n + 1)
      ≤ ((n : ℝ) + 1) * (q * a n) := by
        push_cast; exact mul_le_mul_of_nonneg_left (hstep n hnN) (by positivity)
    _ = (q * ((n : ℝ) + 1)) * a n := by ring
    _ ≤ (q' * (n : ℝ)) * a n := mul_le_mul_of_nonneg_right hratio (ha n)
    _ = q' * ((n : ℝ) * a n) := by ring

private lemma pochhammer_gamma_ratio_eq {α β : ℝ} (hα0 : 0 < α) (hβ : 0 < β + 1) (l : ℕ) :
    ∀ {n : ℕ}, 1 ≤ n →
      Real.Gamma ((n : ℝ) + β + α * (l : ℝ)) / Real.Gamma (β + α * (l : ℝ) + 1) =
        (ascPochhammer ℝ (n - 1)).eval (β + α * (l : ℝ) + 1)
  | 1, _ => by
    have hpos : 0 < β + α * (l : ℝ) + 1 := by
      have : 0 ≤ α * (l : ℝ) := by positivity
      linarith
    simp only [Nat.cast_one, Nat.sub_self, ascPochhammer_zero, Polynomial.eval_one]
    rw [show 1 + β + α * (l : ℝ) = β + α * (l : ℝ) + 1 by ring,
      div_self (Real.Gamma_pos_of_pos hpos).ne']
  | n + 2, _ => by
    have ih := pochhammer_gamma_ratio_eq hα0 hβ l (Nat.le_add_left 1 n)
    have hpos : 0 < (n + 1 : ℝ) + β + α * (l : ℝ) := by
      have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have : 0 ≤ α * (l : ℝ) := by positivity
      linarith
    have hG : Real.Gamma (((n + 2 : ℕ) : ℝ) + β + α * (l : ℝ)) =
        ((n + 1 : ℝ) + β + α * (l : ℝ)) * Real.Gamma ((n + 1 : ℝ) + β + α * (l : ℝ)) := by
      rw [show ((n + 2 : ℕ) : ℝ) + β + α * (l : ℝ) = ((n + 1 : ℝ) + β + α * (l : ℝ)) + 1 by
        push_cast; ring]
      exact Real.Gamma_add_one hpos.ne'
    have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; ring
    rw [show n + 2 - 1 = n + 1 from rfl, hG, mul_div_assoc, hcast.symm, ih, Nat.add_sub_cancel,
      ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, hcast]
    ring

private lemma pochhammer_shift_le_mul {α β : ℝ} (hα0 : 0 < α) (hβ : 0 < β + 1) :
    ∀ (m l : ℕ),
      (ascPochhammer ℝ m).eval (β + α * ((l + 1 : ℕ) : ℝ) + 1) ≤
        (1 + α / (β + α * (l : ℝ) + 1)) ^ m *
          (ascPochhammer ℝ m).eval (β + α * (l : ℝ) + 1)
  | 0, l => by simp
  | m + 1, l => by
    have ih := pochhammer_shift_le_mul hα0 hβ m l
    have hden_pos : 0 < β + α * (l : ℝ) + 1 := by
      have : 0 ≤ α * (l : ℝ) := by positivity
      linarith
    have hbase : 0 < β + α * (l : ℝ) + 1 + (m : ℝ) := by
      have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hstep : β + α * ((l + 1 : ℕ) : ℝ) + 1 + (m : ℝ) ≤
        (1 + α / (β + α * (l : ℝ) + 1)) * (β + α * (l : ℝ) + 1 + (m : ℝ)) := by
      have hdiv : α / (β + α * (l : ℝ) + 1) * (β + α * (l : ℝ) + 1) = α :=
        div_mul_cancel₀ α hden_pos.ne'
      have hmul : 0 ≤ α / (β + α * (l : ℝ) + 1) * (m : ℝ) := by positivity
      push_cast
      nlinarith
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, pow_succ]
    have hden1_pos : 0 < β + α * ((l + 1 : ℕ) : ℝ) + 1 := by
      have : 0 ≤ α * ((l + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hpos1 : 0 ≤ (ascPochhammer ℝ m).eval (β + α * ((l + 1 : ℕ) : ℝ) + 1) :=
      (ascPochhammer_pos m _ hden1_pos).le
    calc (ascPochhammer ℝ m).eval (β + α * ((l + 1 : ℕ) : ℝ) + 1) *
          (β + α * ((l + 1 : ℕ) : ℝ) + 1 + (m : ℝ))
        ≤ ((1 + α / (β + α * (l : ℝ) + 1)) ^ m *
            (ascPochhammer ℝ m).eval (β + α * (l : ℝ) + 1)) *
            ((1 + α / (β + α * (l : ℝ) + 1)) * (β + α * (l : ℝ) + 1 + (m : ℝ))) :=
          mul_le_mul ih hstep (by positivity)
            (mul_nonneg (by positivity) (ascPochhammer_pos m _ hden_pos).le)
      _ = (1 + α / (β + α * (l : ℝ) + 1)) ^ (m + 1) *
            ((ascPochhammer ℝ m).eval (β + α * (l : ℝ) + 1) * (β + α * (l : ℝ) + 1 + (m : ℝ))) := by
          ring

private noncomputable def epSeriesTerm (α β γ : ℝ) (n l : ℕ) : ℝ :=
  (1 / (l.factorial : ℝ)) * (ascPochhammer ℝ l).eval γ *
    (Real.Gamma ((n : ℝ) + β + α * (l : ℝ)) / Real.Gamma (β + α * (l : ℝ) + 1))

private lemma epSeriesTerm_nonneg {α β γ : ℝ} (hα0 : 0 < α) (hβ : 0 < β + 1) (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    0 ≤ epSeriesTerm α β γ n l := by
  dsimp only [epSeriesTerm]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hαl : 0 ≤ α * (l : ℝ) := by positivity
  exact mul_nonneg (mul_nonneg (by positivity) (ascPochhammer_pos l γ hγ).le)
    (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.Gamma_pos_of_pos (by linarith)).le)

private lemma epSeriesTerm_eventually_step_le {α β γ r : ℝ} (hα0 : 0 < α) (hβ : 0 < β + 1)
    (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ (q : ℝ) (N : ℕ), 0 ≤ q ∧ q < 1 ∧
      ∀ l ≥ N, epSeriesTerm α β γ n (l + 1) * r ^ (l + 1) ≤
        q * (epSeriesTerm α β γ n l * r ^ l) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine ⟨0, 0, le_rfl, zero_lt_one, fun l _ ↦ ?_⟩
    simp
  · let q : ℝ := (1 + r) / 2
    have hq0 : 0 ≤ q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    have hlim1 : Tendsto (fun l : ℕ ↦ (γ + (l : ℝ)) / ((l : ℝ) + 1)) atTop (𝓝 1) := by
      have hrew : (fun l : ℕ ↦ (γ + (l : ℝ)) / ((l : ℝ) + 1)) =
          fun l : ℕ ↦ 1 + (γ - 1) / ((l : ℝ) + 1) := by
        ext l
        have hl : (l : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hl]
        ring
      rw [hrew]
      have h0 : Tendsto (fun l : ℕ ↦ (γ - 1) / ((l : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have hlim2 : Tendsto (fun l : ℕ ↦ (1 + α / (β + α * (l : ℝ) + 1)) ^ (n - 1))
        atTop (𝓝 (1 ^ (n - 1))) := by
      refine Tendsto.pow ?_ (n - 1)
      have hden : Tendsto (fun l : ℕ ↦ (β + 1) + α * (l : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_add_const_left atTop (β + 1)
          (tendsto_natCast_atTop_atTop.const_mul_atTop' hα0)
      have hden' : Tendsto (fun l : ℕ ↦ β + α * (l : ℝ) + 1) atTop atTop := by
        simpa [add_assoc, add_left_comm, add_comm] using hden
      have h0 : Tendsto (fun l : ℕ ↦ α / (β + α * (l : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden'
      simpa only [add_zero] using tendsto_const_nhds.add h0
    rw [one_pow] at hlim2
    have hlim : Tendsto (fun l : ℕ ↦
        ((γ + (l : ℝ)) / ((l : ℝ) + 1)) * (1 + α / (β + α * (l : ℝ) + 1)) ^ (n - 1) * r)
        atTop (𝓝 (1 * 1 * r)) := (hlim1.mul hlim2).mul_const r
    rw [one_mul, one_mul] at hlim
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hlim.eventually_le_const (show r < q by dsimp only [q]; linarith))
    refine ⟨q, N, hq0, hq1, fun l hl ↦ ?_⟩
    dsimp only [epSeriesTerm]
    rw [pochhammer_gamma_ratio_eq hα0 hβ (l + 1) hn, pochhammer_gamma_ratio_eq hα0 hβ l hn,
      ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hfac_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    have hl1_ne : ((l : ℝ) + 1) ≠ 0 := by positivity
    have hden_pos : 0 < β + α * (l : ℝ) + 1 := by
      have : 0 ≤ α * (l : ℝ) := by positivity
      linarith
    have hterm_nonneg : 0 ≤ (1 / (l.factorial : ℝ)) * (ascPochhammer ℝ l).eval γ *
        (ascPochhammer ℝ (n - 1)).eval (β + α * (l : ℝ) + 1) * r ^ l :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (ascPochhammer_pos l γ hγ).le)
        (ascPochhammer_pos (n - 1) _ hden_pos).le) (pow_nonneg hr0 l)
    have hrew : (1 / (((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ))) *
          ((ascPochhammer ℝ l).eval γ * (γ + (l : ℝ))) *
          (ascPochhammer ℝ (n - 1)).eval (β + α * ((l + 1 : ℕ) : ℝ) + 1) * (r ^ l * r) ≤
        (((γ + (l : ℝ)) / ((l : ℝ) + 1)) * (1 + α / (β + α * (l : ℝ) + 1)) ^ (n - 1) * r) *
          ((1 / (l.factorial : ℝ)) * (ascPochhammer ℝ l).eval γ *
            (ascPochhammer ℝ (n - 1)).eval (β + α * (l : ℝ) + 1) * r ^ l) := by
      have hp := pochhammer_shift_le_mul hα0 hβ (n - 1) l
      have hc1 : 0 ≤ (1 / (((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ))) *
          ((ascPochhammer ℝ l).eval γ * (γ + (l : ℝ))) * (r ^ l * r) :=
        mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (ascPochhammer_pos l γ hγ).le (by positivity))) (by positivity)
      calc (1 / (((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ))) *
              ((ascPochhammer ℝ l).eval γ * (γ + (l : ℝ))) *
              (ascPochhammer ℝ (n - 1)).eval (β + α * ((l + 1 : ℕ) : ℝ) + 1) * (r ^ l * r)
          = ((1 / (((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ))) *
              ((ascPochhammer ℝ l).eval γ * (γ + (l : ℝ))) * (r ^ l * r)) *
              (ascPochhammer ℝ (n - 1)).eval (β + α * ((l + 1 : ℕ) : ℝ) + 1) := by ring
        _ ≤ ((1 / (((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ))) *
              ((ascPochhammer ℝ l).eval γ * (γ + (l : ℝ))) * (r ^ l * r)) *
              ((1 + α / (β + α * (l : ℝ) + 1)) ^ (n - 1) *
                (ascPochhammer ℝ (n - 1)).eval (β + α * (l : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hp hc1
        _ = (((γ + (l : ℝ)) / ((l : ℝ) + 1)) * (1 + α / (β + α * (l : ℝ) + 1)) ^ (n - 1) * r) *
              ((1 / (l.factorial : ℝ)) * (ascPochhammer ℝ l).eval γ *
                (ascPochhammer ℝ (n - 1)).eval (β + α * (l : ℝ) + 1) * r ^ l) := by
            push_cast; field_simp [hfac_ne, hl1_ne]
    exact hrew.trans (mul_le_mul_of_nonneg_right (hN l hl) hterm_nonneg)

private lemma summable_epSeriesTerm_mul_pow {α β γ r : ℝ} (hα0 : 0 < α) (hβ : 0 < β + 1)
    (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun l : ℕ ↦ epSeriesTerm α β γ n l * r ^ l) := by
  obtain ⟨q, N, hq0, hq1, hstep⟩ := epSeriesTerm_eventually_step_le hα0 hβ hγ hn hr0 hr1
  exact summable_of_eventually_step_le
    (fun l ↦ mul_nonneg (epSeriesTerm_nonneg hα0 hβ hγ hn l) (pow_nonneg hr0 l)) hq0 hq1 hstep

private lemma summable_nat_mul_epSeriesTerm_mul_pow {α β γ r : ℝ} (hα0 : 0 < α) (hβ : 0 < β + 1)
    (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun l : ℕ ↦ (l : ℝ) * (epSeriesTerm α β γ n l * r ^ l)) := by
  obtain ⟨q, N, hq0, hq1, hstep⟩ := epSeriesTerm_eventually_step_le hα0 hβ hγ hn hr0 hr1
  exact summable_nat_mul_of_eventually_step_le
    (fun l ↦ mul_nonneg (epSeriesTerm_nonneg hα0 hβ hγ hn l) (pow_nonneg hr0 l)) hq0 hq1 hstep

private lemma hasDerivAt_tsum_one_sub_exp_neg_pow {c : ℕ → ℝ} (hc_nonneg : ∀ l, 0 ≤ c l)
    (hc_sum : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Summable (fun l : ℕ ↦ c l * r ^ l))
    (hc_dsum : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Summable (fun l : ℕ ↦ (l : ℝ) * (c l * r ^ l)))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ∑' l : ℕ, c l * (1 - Real.exp (-s)) ^ l)
      (∑' l : ℕ, c l * ((l : ℝ) * (1 - Real.exp (-t)) ^ (l - 1) * Real.exp (-t))) t := by
  let U : Set ℝ := Set.Ioo (t / 2) (t + 1)
  let r₀ : ℝ := 1 - Real.exp (-(t + 1))
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]
    linarith [Real.exp_lt_one_iff.mpr (show -(t + 1) < 0 by linarith)]
  have hr₀_lt : r₀ < 1 := by
    dsimp only [r₀]; linarith [Real.exp_pos (-(t + 1))]
  let u : ℕ → ℝ := fun l ↦
    match l with
    | 0 => 0
    | m + 1 => ((m + 1 : ℕ) : ℝ) * (c (m + 1) * r₀ ^ (m + 1)) * r₀⁻¹
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr (hc_dsum hr₀_pos.le hr₀_lt)).mul_right r₀⁻¹
  have hg : ∀ (l : ℕ) (s : ℝ), s ∈ U →
      HasDerivAt (fun x : ℝ ↦ c l * (1 - Real.exp (-x)) ^ l)
        (c l * ((l : ℝ) * (1 - Real.exp (-s)) ^ (l - 1) * Real.exp (-s))) s := by
    intro l s _
    have hq : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-s)) s := by
      simpa using ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_sub 1
    simpa [mul_assoc] using (hq.pow l).const_mul (c l)
  have hg' : ∀ (l : ℕ) (s : ℝ), s ∈ U →
      ‖c l * ((l : ℝ) * (1 - Real.exp (-s)) ^ (l - 1) * Real.exp (-s))‖ ≤ u l := by
    intro l s hs
    cases l with
    | zero => simp [u]
    | succ m =>
      have hs0 : 0 < s := lt_trans (half_pos ht) hs.1
      have hqs0 : 0 ≤ 1 - Real.exp (-s) := by
        linarith [Real.exp_le_one_iff.mpr (show -s ≤ 0 by linarith)]
      have hqs_le : 1 - Real.exp (-s) ≤ r₀ := by
        dsimp only [r₀]
        linarith [Real.exp_le_exp.mpr (show -(t + 1) ≤ -s by linarith [hs.2])]
      have hes_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (hc_nonneg (m + 1))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hqs0 _)) (Real.exp_nonneg _)))]
      dsimp only [u]
      rw [Nat.add_sub_cancel, pow_succ]
      calc c (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-s)) ^ m * Real.exp (-s))
          ≤ c (m + 1) * (((m + 1 : ℕ) : ℝ) * r₀ ^ m * 1) := by
            gcongr; exact hc_nonneg (m + 1)
        _ = ((m + 1 : ℕ) : ℝ) * (c (m + 1) * (r₀ ^ m * r₀)) * r₀⁻¹ := by
            field_simp [hr₀_pos.ne']
  have htU : t ∈ U := ⟨half_lt_self ht, lt_add_one t⟩
  have hqt0 : 0 ≤ 1 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
  have hqt1 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo _ _).isPreconnected
    hg hg' htU (hc_sum hqt0 hqt1) htU

private lemma one_sub_exp_neg_eq (t : ℝ) :
    1 - Real.exp (-t) = (Real.exp t - 1) / Real.exp t := by
  rw [Real.exp_neg]
  have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  field_simp [hexp_ne]

/-- Exact rising-factorial/Gamma series expansion (`\eqref{SHARPMNT1}`) for $m_n(t)$ at
$\theta = 0$, $1 \le n$, and $t > 0$. -/
theorem epMGF_theta_zero_series {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    epMGF α 0 n t =
      (1 / ((n - 1).factorial : ℝ)) *
        ∑' l : ℕ, ((Real.exp t - 1) / Real.exp t) ^ l *
          (Real.Gamma ((n : ℝ) + α * (l : ℝ)) / Real.Gamma (α * (l : ℝ) + 1)) := by
  induction n, hn using Nat.le_induction generalizing t with
  | base =>
    rw [epMGF_one_eq, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    have hsimp : (fun l : ℕ ↦ ((Real.exp t - 1) / Real.exp t) ^ l *
          (Real.Gamma (1 + α * (l : ℝ)) / Real.Gamma (α * (l : ℝ) + 1))) =
        fun l : ℕ ↦ (1 - Real.exp (-t)) ^ l := by
      ext l
      have hpos : 0 < α * (l : ℝ) + 1 := by positivity
      rw [add_comm 1, div_self (Real.Gamma_pos_of_pos hpos).ne', mul_one, one_sub_exp_neg_eq]
    rw [hsimp]
    have hq0 : 0 ≤ 1 - Real.exp (-t) := by
      linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
    have hq1 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    rw [(hasSum_geometric_of_lt_one hq0 hq1).tsum_eq]
    simp [Real.exp_neg]
  | succ n hn ih =>
    have hrec := epMGF_succ_eq_theta_zero hα0 hα1 hn t
    let c : ℕ → ℝ := fun l ↦ epSeriesTerm α 0 1 n l
    have hc_eq : ∀ l : ℕ,
        c l = Real.Gamma ((n : ℝ) + α * (l : ℝ)) / Real.Gamma (α * (l : ℝ) + 1) := by
      intro l
      dsimp only [c, epSeriesTerm]
      rw [ascPochhammer_eval_one, add_zero, zero_add]
      have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
      field_simp [hfac]
    have hfun_eq : ∀ s : ℝ, 0 < s →
        epMGF α 0 n s = (1 / ((n - 1).factorial : ℝ)) *
          ∑' l : ℕ, c l * (1 - Real.exp (-s)) ^ l := by
      intro s hs
      rw [ih hs]
      congr 1; refine tsum_congr fun l ↦ ?_
      rw [hc_eq l, one_sub_exp_neg_eq, mul_comm]
    have hd_series := hasDerivAt_tsum_one_sub_exp_neg_pow
      (fun l ↦ epSeriesTerm_nonneg hα0 (by linarith : 0 < (0 : ℝ) + 1) zero_lt_one hn l)
      (fun hr0 hr1 ↦
        summable_epSeriesTerm_mul_pow hα0 (by linarith : 0 < (0 : ℝ) + 1) zero_lt_one hn hr0 hr1)
      (fun hr0 hr1 ↦
        summable_nat_mul_epSeriesTerm_mul_pow hα0 (by linarith : 0 < (0 : ℝ) + 1) zero_lt_one hn
          hr0 hr1)
      ht
    have hd_mgf : HasDerivAt (epMGF α 0 n)
        ((1 / ((n - 1).factorial : ℝ)) *
          ∑' l : ℕ, c l * ((l : ℝ) * (1 - Real.exp (-t)) ^ (l - 1) * Real.exp (-t))) t := by
      refine (hd_series.const_mul (1 / ((n - 1).factorial : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht] with s hs
      exact hfun_eq s hs
    rw [hrec, hd_mgf.deriv, hfun_eq t ht]
    have hq_pos : 0 < 1 - Real.exp (-t) := by
      linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]
    have hq1 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    have hc_nn : ∀ l : ℕ, 0 ≤ c l :=
      fun l ↦ epSeriesTerm_nonneg hα0 (by linarith : 0 < (0 : ℝ) + 1) zero_lt_one hn l
    have hd_sum : Summable (fun l : ℕ ↦
        c l * ((l : ℝ) * (1 - Real.exp (-t)) ^ (l - 1) * Real.exp (-t))) := by
      refine ((summable_nat_mul_epSeriesTerm_mul_pow hα0 (by linarith : 0 < (0 : ℝ) + 1)
        zero_lt_one hn hq_pos.le hq1).mul_left (1 - Real.exp (-t))⁻¹).of_nonneg_of_le
        (fun l ↦ mul_nonneg (hc_nn l) (by positivity)) fun l ↦ ?_
      cases l with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ]
        have hes : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h1 : c (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ m * Real.exp (-t)) ≤
            c (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ m * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hes (by positivity)) (hc_nn (m + 1))
        calc c (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ m * Real.exp (-t))
            ≤ c (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ m * 1) := h1
          _ = (1 - Real.exp (-t))⁻¹ *
                (((m + 1 : ℕ) : ℝ) *
                  (c (m + 1) * ((1 - Real.exp (-t)) ^ m * (1 - Real.exp (-t))))) := by
              field_simp [hq_pos.ne']
    have hsum1 : Summable (fun l : ℕ ↦
        ((n : ℝ) / (n.factorial : ℝ)) * (c l * (1 - Real.exp (-t)) ^ l)) :=
      (summable_epSeriesTerm_mul_pow hα0 (by linarith : 0 < (0 : ℝ) + 1) zero_lt_one hn hq_pos.le
        hq1).mul_left _
    have hsum2 : Summable (fun l : ℕ ↦
        ((α / (n : ℝ)) * (Real.exp t - 1) * (1 / ((n - 1).factorial : ℝ))) *
          (c l * ((l : ℝ) * (1 - Real.exp (-t)) ^ (l - 1) * Real.exp (-t)))) :=
      hd_sum.mul_left _
    have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      cases n with
      | zero => omega
      | succ m =>
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hfac1_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1_fac : (1 : ℝ) / ((n - 1).factorial : ℝ) = (n : ℝ) / (n.factorial : ℝ) := by
      rw [hfac_n]; field_simp [hn_ne, hfac1_ne]
    rw [h1_fac] at hsum2
    rw [h1_fac, ← tsum_mul_left, ← mul_assoc, ← tsum_mul_left, ← hsum1.tsum_add hsum2,
      Nat.add_sub_cancel, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    rw [one_sub_exp_neg_eq, hc_eq l]
    have hG_succ : Real.Gamma (((n + 1 : ℕ) : ℝ) + α * (l : ℝ)) =
        ((n : ℝ) + α * (l : ℝ)) * Real.Gamma ((n : ℝ) + α * (l : ℝ)) := by
      rw [show ((n + 1 : ℕ) : ℝ) + α * (l : ℝ) = ((n : ℝ) + α * (l : ℝ)) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    rw [hG_succ]
    cases l with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, mul_one]
      rw [hfac_n]
      field_simp [hn_ne, hfac1_ne]
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ]
      have hexp_eq : (Real.exp t - 1) * Real.exp (-t) = (Real.exp t - 1) / Real.exp t := by
        rw [Real.exp_neg, div_eq_mul_inv]
      rw [hfac_n]
      push_cast
      calc ((n : ℝ) / ((n : ℝ) * ((n - 1).factorial : ℝ))) *
              (Real.Gamma ((n : ℝ) + α * ((m : ℝ) + 1)) /
                Real.Gamma (α * ((m : ℝ) + 1) + 1) *
                (((Real.exp t - 1) / Real.exp t) ^ m * ((Real.exp t - 1) / Real.exp t))) +
            (α / (n : ℝ)) * (Real.exp t - 1) *
              ((n : ℝ) / ((n : ℝ) * ((n - 1).factorial : ℝ))) *
              (Real.Gamma ((n : ℝ) + α * ((m : ℝ) + 1)) /
                Real.Gamma (α * ((m : ℝ) + 1) + 1) *
                (((m : ℝ) + 1) * ((Real.exp t - 1) / Real.exp t) ^ m * Real.exp (-t)))
          = (1 / ((n : ℝ) * ((n - 1).factorial : ℝ))) *
              (((Real.exp t - 1) / Real.exp t) ^ m *
                (Real.Gamma ((n : ℝ) + α * ((m : ℝ) + 1)) / Real.Gamma (α * ((m : ℝ) + 1) + 1))) *
              ((n : ℝ) * ((Real.exp t - 1) / Real.exp t) +
                α * ((m : ℝ) + 1) * ((Real.exp t - 1) * Real.exp (-t))) := by
            field_simp [hn_ne, hfac1_ne]
        _ = (1 / ((n : ℝ) * ((n - 1).factorial : ℝ))) *
              ((((Real.exp t - 1) / Real.exp t) ^ m * ((Real.exp t - 1) / Real.exp t)) *
                (((n : ℝ) + α * ((m : ℝ) + 1)) * Real.Gamma ((n : ℝ) + α * ((m : ℝ) + 1)) /
                  Real.Gamma (α * ((m : ℝ) + 1) + 1))) := by
            rw [hexp_eq]; ring

/-- General-$\theta$ rising-factorial/Gamma series expansion (`\eqref{SHARPMNT1THETA}`) for
$m_n(t)$, for $\alpha \in (0, 1)$, $\theta > -\alpha$, $1 \le n$, and $t > 0$. -/
theorem epMGF_series_theta {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) {n : ℕ}
    (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    epMGF α θ n t =
      (Real.Gamma (θ + 1) * Real.exp (-t * (θ / α)) / Real.Gamma ((n : ℝ) + θ)) *
        ∑' l : ℕ, (1 / (l.factorial : ℝ)) * (ascPochhammer ℝ l).eval (θ / α + 1) *
          ((Real.exp t - 1) / Real.exp t) ^ l *
          (Real.Gamma ((n : ℝ) + θ + α * (l : ℝ)) / Real.Gamma (θ + α * (l : ℝ) + 1)) := by
  have hθ1 : 0 < θ + 1 := by linarith
  have hγ : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).2 (by linarith)
    linarith
  induction n, hn using Nat.le_induction generalizing t with
  | base =>
    rw [epMGF_one_eq, Nat.cast_one, add_comm 1 θ,
      mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos hθ1).ne']
    have hsimp : (fun l : ℕ ↦ (1 / (l.factorial : ℝ)) * (ascPochhammer ℝ l).eval (θ / α + 1) *
          ((Real.exp t - 1) / Real.exp t) ^ l *
          (Real.Gamma (θ + 1 + α * (l : ℝ)) / Real.Gamma (θ + α * (l : ℝ) + 1))) =
        fun l : ℕ ↦ Ring.multichoose (θ / α + 1) l * (1 - Real.exp (-t)) ^ l := by
      ext l
      have hpos : 0 < θ + α * (l : ℝ) + 1 := by
        have : 0 ≤ α * (l : ℝ) := by positivity
        linarith
      have hG : Real.Gamma (θ + 1 + α * (l : ℝ)) / Real.Gamma (θ + α * (l : ℝ) + 1) = 1 := by
        rw [show θ + 1 + α * (l : ℝ) = θ + α * (l : ℝ) + 1 by ring,
          div_self (Real.Gamma_pos_of_pos hpos).ne']
      have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (θ / α + 1) l
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
      have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
      rw [hG, mul_one, one_sub_exp_neg_eq, ← hm]
      field_simp [hfac]
    rw [hsimp]
    have hq0 : 0 ≤ 1 - Real.exp (-t) := by
      linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
    have hq1 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    have hq_abs : |1 - Real.exp (-t)| < 1 := by rwa [abs_of_nonneg hq0]
    rw [(TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := θ / α + 1) hq_abs).tsum_eq]
    have hsub : 1 - (1 - Real.exp (-t)) = Real.exp (-t) := by ring
    rw [hsub, ← Real.exp_mul, one_div, ← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  | succ n hn ih =>
    have hrec := epMGF_succ_eq hα0 hα1 hθ n t
    let c : ℕ → ℝ := fun l ↦ epSeriesTerm α θ (θ / α + 1) n l
    let Cₙ : ℝ := Real.Gamma (θ + 1) / Real.Gamma ((n : ℝ) + θ)
    have hfun_eq : ∀ s : ℝ, 0 < s →
        epMGF α θ n s = (Cₙ * Real.exp (-s * (θ / α))) *
          ∑' l : ℕ, c l * (1 - Real.exp (-s)) ^ l := by
      intro s hs
      rw [ih hs]
      dsimp only [Cₙ, c, epSeriesTerm]
      rw [mul_div_right_comm]
      congr 1
      refine tsum_congr fun l ↦ ?_
      rw [one_sub_exp_neg_eq]; ring
    have hd_series := hasDerivAt_tsum_one_sub_exp_neg_pow
      (fun l ↦ epSeriesTerm_nonneg hα0 hθ1 hγ hn l)
      (fun hr0 hr1 ↦ summable_epSeriesTerm_mul_pow hα0 hθ1 hγ hn hr0 hr1)
      (fun hr0 hr1 ↦ summable_nat_mul_epSeriesTerm_mul_pow hα0 hθ1 hγ hn hr0 hr1)
      ht
    have hd_pref : HasDerivAt (fun s : ℝ ↦ Cₙ * Real.exp (-s * (θ / α)))
        (Cₙ * (Real.exp (-t * (θ / α)) * (-(θ / α)))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s * (θ / α)) (-(θ / α)) t := by
        simpa using (hasDerivAt_neg t).mul_const (θ / α)
      exact ((Real.hasDerivAt_exp (-t * (θ / α))).comp t hlin).const_mul Cₙ
    have hd_mgf : HasDerivAt (epMGF α θ n)
        ((Cₙ * (Real.exp (-t * (θ / α)) * (-(θ / α)))) *
            (∑' l : ℕ, c l * (1 - Real.exp (-t)) ^ l) +
          (Cₙ * Real.exp (-t * (θ / α))) *
            (∑' l : ℕ, c l * ((l : ℝ) * (1 - Real.exp (-t)) ^ (l - 1) * Real.exp (-t)))) t := by
      refine (hd_pref.mul hd_series).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht] with s hs
      exact hfun_eq s hs
    rw [hd_mgf.deriv, hfun_eq t ht] at hrec
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnθ_pos : 0 < (n : ℝ) + θ := by linarith
    have hnθ_ne : (n : ℝ) + θ ≠ 0 := hnθ_pos.ne'
    have hq_pos : 0 < 1 - Real.exp (-t) := by
      linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]
    have hq1 : 1 - Real.exp (-t) < 1 := by linarith [Real.exp_pos (-t)]
    have hc_nn : ∀ l : ℕ, 0 ≤ c l := fun l ↦ epSeriesTerm_nonneg hα0 hθ1 hγ hn l
    have hd_sum : Summable (fun l : ℕ ↦
        c l * ((l : ℝ) * (1 - Real.exp (-t)) ^ (l - 1) * Real.exp (-t))) := by
      refine ((summable_nat_mul_epSeriesTerm_mul_pow hα0 hθ1 hγ hn hq_pos.le hq1).mul_left
        (1 - Real.exp (-t))⁻¹).of_nonneg_of_le
        (fun l ↦ mul_nonneg (hc_nn l) (by positivity)) fun l ↦ ?_
      cases l with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ]
        have hes : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h1 : c (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ m * Real.exp (-t)) ≤
            c (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ m * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hes (by positivity)) (hc_nn (m + 1))
        calc c (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ m * Real.exp (-t))
            ≤ c (m + 1) * (((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-t)) ^ m * 1) := h1
          _ = (1 - Real.exp (-t))⁻¹ *
                (((m + 1 : ℕ) : ℝ) *
                  (c (m + 1) * ((1 - Real.exp (-t)) ^ m * (1 - Real.exp (-t))))) := by
              field_simp [hq_pos.ne']
    have hsum1 : Summable (fun l : ℕ ↦ ((n : ℝ) + θ) * (c l * (1 - Real.exp (-t)) ^ l)) :=
      (summable_epSeriesTerm_mul_pow hα0 hθ1 hγ hn hq_pos.le hq1).mul_left _
    have hsum2 : Summable (fun l : ℕ ↦ (α * (Real.exp t - 1)) *
        (c l * ((l : ℝ) * (1 - Real.exp (-t)) ^ (l - 1) * Real.exp (-t)))) :=
      hd_sum.mul_left _
    have hα_ne : α ≠ 0 := hα0.ne'
    have h_alg : ((n : ℝ) + θ * Real.exp t) *
            ((Cₙ * Real.exp (-t * (θ / α))) * ∑' l : ℕ, c l * (1 - Real.exp (-t)) ^ l) +
          α * (Real.exp t - 1) *
            ((Cₙ * (Real.exp (-t * (θ / α)) * (-(θ / α)))) *
                ∑' l : ℕ, c l * (1 - Real.exp (-t)) ^ l +
              (Cₙ * Real.exp (-t * (θ / α))) *
                ∑' l : ℕ, c l * ((l : ℝ) * (1 - Real.exp (-t)) ^ (l - 1) * Real.exp (-t))) =
        (Cₙ * Real.exp (-t * (θ / α))) *
          (((n : ℝ) + θ) * ∑' l : ℕ, c l * (1 - Real.exp (-t)) ^ l +
            (α * (Real.exp t - 1)) *
              ∑' l : ℕ, c l * ((l : ℝ) * (1 - Real.exp (-t)) ^ (l - 1) * Real.exp (-t))) := by
      set S₁ := ∑' l : ℕ, c l * (1 - Real.exp (-t)) ^ l
      set S₂ := ∑' l : ℕ, c l * ((l : ℝ) * (1 - Real.exp (-t)) ^ (l - 1) * Real.exp (-t))
      field_simp [hα_ne]
      ring
    rw [h_alg, ← tsum_mul_left, ← tsum_mul_left, ← hsum1.tsum_add hsum2] at hrec
    have hG_succ : Real.Gamma (((n + 1 : ℕ) : ℝ) + θ) =
        ((n : ℝ) + θ) * Real.Gamma ((n : ℝ) + θ) := by
      rw [show ((n + 1 : ℕ) : ℝ) + θ = ((n : ℝ) + θ) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hnθ_ne
    have hC_succ : Real.Gamma (θ + 1) * Real.exp (-t * (θ / α)) /
          Real.Gamma (((n + 1 : ℕ) : ℝ) + θ) =
        (Cₙ * Real.exp (-t * (θ / α))) / ((n : ℝ) + θ) := by
      dsimp only [Cₙ]
      rw [hG_succ]
      field_simp [hnθ_ne]
    rw [hC_succ, div_mul_eq_mul_div, eq_div_iff_mul_eq hnθ_ne, mul_comm _ ((n : ℝ) + θ), hrec]
    congr 1
    refine tsum_congr fun l ↦ ?_
    dsimp only [c, epSeriesTerm]
    rw [one_sub_exp_neg_eq]
    have hG_num : Real.Gamma (((n + 1 : ℕ) : ℝ) + θ + α * (l : ℝ)) =
        ((n : ℝ) + θ + α * (l : ℝ)) * Real.Gamma ((n : ℝ) + θ + α * (l : ℝ)) := by
      rw [show ((n + 1 : ℕ) : ℝ) + θ + α * (l : ℝ) = ((n : ℝ) + θ + α * (l : ℝ)) + 1 by
        push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    rw [hG_num]
    cases l with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, mul_one]
      ring
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ]
      have hexp_eq : (Real.exp t - 1) * Real.exp (-t) = (Real.exp t - 1) / Real.exp t := by
        rw [Real.exp_neg, div_eq_mul_inv]
      calc ((n : ℝ) + θ) * ((1 / (((m + 1).factorial : ℝ))) *
              (ascPochhammer ℝ (m + 1)).eval (θ / α + 1) *
              (Real.Gamma ((n : ℝ) + θ + α * ((m + 1 : ℕ) : ℝ)) /
                Real.Gamma (θ + α * ((m + 1 : ℕ) : ℝ) + 1)) *
              (((Real.exp t - 1) / Real.exp t) ^ m * ((Real.exp t - 1) / Real.exp t))) +
            α * (Real.exp t - 1) * ((1 / (((m + 1).factorial : ℝ))) *
              (ascPochhammer ℝ (m + 1)).eval (θ / α + 1) *
              (Real.Gamma ((n : ℝ) + θ + α * ((m + 1 : ℕ) : ℝ)) /
                Real.Gamma (θ + α * ((m + 1 : ℕ) : ℝ) + 1)) *
              (((m + 1 : ℕ) : ℝ) * ((Real.exp t - 1) / Real.exp t) ^ m * Real.exp (-t)))
          = ((1 / (((m + 1).factorial : ℝ))) *
              (ascPochhammer ℝ (m + 1)).eval (θ / α + 1) *
              (Real.Gamma ((n : ℝ) + θ + α * ((m + 1 : ℕ) : ℝ)) /
                Real.Gamma (θ + α * ((m + 1 : ℕ) : ℝ) + 1))) *
              (((n : ℝ) + θ) * (((Real.exp t - 1) / Real.exp t) ^ m *
                ((Real.exp t - 1) / Real.exp t)) +
                α * ((m + 1 : ℕ) : ℝ) * (((Real.exp t - 1) / Real.exp t) ^ m *
                  ((Real.exp t - 1) * Real.exp (-t)))) := by ring
        _ = (1 / (((m + 1).factorial : ℝ))) *
              (ascPochhammer ℝ (m + 1)).eval (θ / α + 1) *
              (((Real.exp t - 1) / Real.exp t) ^ m * ((Real.exp t - 1) / Real.exp t)) *
              (((n : ℝ) + θ + α * ((m + 1 : ℕ) : ℝ)) *
                Real.Gamma ((n : ℝ) + θ + α * ((m + 1 : ℕ) : ℝ)) /
                Real.Gamma (θ + α * ((m + 1 : ℕ) : ℝ) + 1)) := by
            rw [hexp_eq]; ring

/-- Prabhakar integral representation (`\eqref{SHARPMNT1THETA_int}`) of $m_n(t)$ for
$\alpha \in (0, 1)$, $\theta > -\alpha$, $1 \le n$, and $t > 0$. -/
theorem epMGF_eq_integral_prabhakar {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) {n : ℕ}
    (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    epMGF α θ n t =
      (Real.Gamma (θ + 1) * Real.exp (-t * (θ / α)) / Real.Gamma ((n : ℝ) + θ)) *
        ∫ y in Set.Ioi (0 : ℝ),
          y ^ ((n : ℝ) + θ - 1) * Real.exp (-y) *
            Real.prabhakar α (θ + 1) (θ / α + 1) ((1 - Real.exp (-t)) * y ^ α) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ1 : 0 < θ + 1 := by linarith
  have hγ : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).2 (by linarith)
    linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℕ → ℝ → ℝ := fun l y ↦
    y ^ ((n : ℝ) + θ - 1) * Real.exp (-y) *
      ((ascPochhammer ℝ l).eval (θ / α + 1) /
        ((l.factorial : ℝ) * Real.Gamma (α * (l : ℝ) + (θ + 1))) *
        ((1 - Real.exp (-t)) * y ^ α) ^ l)
  have hF_eq : ∀ (l : ℕ) {y : ℝ}, y ∈ Set.Ioi (0 : ℝ) →
      F l y = ((1 / (l.factorial : ℝ)) * (ascPochhammer ℝ l).eval (θ / α + 1) *
          ((Real.exp t - 1) / Real.exp t) ^ l / Real.Gamma (θ + α * (l : ℝ) + 1)) *
        (y ^ ((n : ℝ) + θ + α * (l : ℝ) - 1) * Real.exp (-y)) := by
    intro l y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    dsimp only [F]
    rw [mul_pow, ← Real.rpow_natCast (y ^ α), ← Real.rpow_mul hy0.le, one_sub_exp_neg_eq,
      show α * (l : ℝ) + (θ + 1) = θ + α * (l : ℝ) + 1 by ring,
      show y ^ ((n : ℝ) + θ + α * (l : ℝ) - 1) = y ^ ((n : ℝ) + θ - 1) * y ^ (α * (l : ℝ)) by
        rw [← Real.rpow_add hy0]; congr 1; ring]
    ring
  have hF_int : ∀ l : ℕ, Integrable (F l) μ := by
    intro l
    have hpos : 0 < (n : ℝ) + θ + α * (l : ℝ) := by
      have : 0 ≤ α * (l : ℝ) := by positivity
      linarith
    have hbase : Integrable (fun y : ℝ ↦ y ^ ((n : ℝ) + θ + α * (l : ℝ) - 1) * Real.exp (-y)) μ :=
      (Real.GammaIntegral_convergent hpos).congr (ae_of_all _ fun y ↦ by dsimp only; ring)
    let c_l : ℝ := (1 / (l.factorial : ℝ)) * (ascPochhammer ℝ l).eval (θ / α + 1) *
      ((Real.exp t - 1) / Real.exp t) ^ l / Real.Gamma (θ + α * (l : ℝ) + 1)
    refine (hbase.const_mul c_l).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (hF_eq l hy).symm
  have hF_integral : ∀ l : ℕ, ∫ y, F l y ∂μ =
      epSeriesTerm α θ (θ / α + 1) n l * ((Real.exp t - 1) / Real.exp t) ^ l := by
    intro l
    have hpos : 0 < (n : ℝ) + θ + α * (l : ℝ) := by
      have : 0 ≤ α * (l : ℝ) := by positivity
      linarith
    rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hF_eq l hy, integral_const_mul]
    have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi hpos zero_lt_one
    simp only [one_div, inv_one, Real.one_rpow, one_mul] at hG
    rw [hG]
    dsimp only [epSeriesTerm]
    ring
  have hq0 : 0 ≤ (Real.exp t - 1) / Real.exp t := by
    rw [← one_sub_exp_neg_eq]
    linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
  have hq1 : (Real.exp t - 1) / Real.exp t < 1 := by
    rw [← one_sub_exp_neg_eq]; linarith [Real.exp_pos (-t)]
  have hF_nonneg : ∀ (l : ℕ) {y : ℝ}, y ∈ Set.Ioi (0 : ℝ) → 0 ≤ F l y := by
    intro l y hy
    rw [hF_eq l hy]
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hden_pos : 0 < Real.Gamma (θ + α * (l : ℝ) + 1) := by
      apply Real.Gamma_pos_of_pos
      have : 0 ≤ α * (l : ℝ) := by positivity
      linarith
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (ascPochhammer_pos l _ hγ).le) (pow_nonneg hq0 l)) hden_pos.le)
      (mul_nonneg (Real.rpow_nonneg hy0.le _) (Real.exp_nonneg _))
  have hsum_norm : Summable (fun l : ℕ ↦ ∫ y, ‖F l y‖ ∂μ) := by
    refine (summable_epSeriesTerm_mul_pow hα0 hθ1 hγ hn hq0 hq1).congr fun l ↦ ?_
    rw [← hF_integral l]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    exact (Real.norm_of_nonneg (hF_nonneg l hy)).symm
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hint_eq : (∫ y in Set.Ioi (0 : ℝ),
      y ^ ((n : ℝ) + θ - 1) * Real.exp (-y) *
        Real.prabhakar α (θ + 1) (θ / α + 1) ((1 - Real.exp (-t)) * y ^ α)) =
      ∫ y, (∑' l : ℕ, F l y) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp only [F]
    rw [← (Real.hasSum_prabhakar hα0 (θ + 1) (θ / α + 1) ((1 - Real.exp (-t)) * y ^ α)).tsum_eq,
      ← tsum_mul_left]
  rw [epMGF_series_theta hα0 hα1 hθ hn ht, hint_eq, ← htsum.tsum_eq]
  congr 1
  refine tsum_congr fun l ↦ ?_
  rw [hF_integral l]
  dsimp only [epSeriesTerm]
  ring

end Papers.arxiv_2503_06783
