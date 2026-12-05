module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "Exponential convergence of multiagent systems with lack of connection",
   arXiv:2510.11334, https://arxiv.org/abs/2510.11334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_11334.Barrier
public import Papers.arxiv_2510_11334.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2510_11334.WellPosedness

/-!
# Exponential Convergence of First-Order Linear and Nonlinear Multiagent Systems

Quantitative exponential diameter contraction estimates and consensus theorems in Lean with standard
axioms for first-order linear and nonlinear cooperative multiagent systems on $\mathbb{R}^d$ under
recurring $(T, \mu)$-connectivity with a globally reachable node (`arXiv:2510.11334v1`, Sections 1
and 3.3).

## Main declarations

* `linearRateSharp`, `linearRateStated`, `linearDelta`, `linearEnvelope`: contraction factors,
  breakpoint offset $\delta$, and continuous-time envelope $\phi(t)$ for linear systems.
* `scalar_period_contraction_of_bounds`, `scalar_period_contraction`: one-period 1D scalar diameter
  contraction via left-barrier path propagation and affine reflection symmetry.
* `nonlinearRateSharp`, `nonlinearRateStated`, `nonlinearDelta`, `nonlinearEnvelope`,
  `firstOrder_period_contraction_of_bounds`: nonlinear rates, envelope, and reusable local-interval
  contraction under $\underline{m} M_{ij}(s) \le \widetilde{M}_{ij}(s) \le \overline{m}$.
* `corollary2_discrete_sharp`, `corollary2_discrete_repaired`, `corollary2_continuous_sharp`,
  `corollary2_continuous_repaired`, `corollary2_reachesConsensus`: repaired nonlinear exponential
  convergence and consensus with period $\tau = d^* T$.
* `main_linear_discrete_sharp`, `main_linear_discrete`, `main_linear_continuous_sharp`,
  `main_linear_continuous`, `main_linear_reachesConsensus`: discrete and continuous exponential
  diameter decay and consensus for $d$-dimensional linear systems (and unit-weight corollaries).
* `exists_proj_eq_stateDiam`, `firstOrderSol_effective_linear`, `nonlinear_continuous_of_discrete`:
  unit-norm diameter direction selector, nonlinear-to-linear trajectory reduction, and discrete
  to continuous envelope lifting.
* `corollary2_paper_tau_counterexample`: standing-assumption counterexample refuting the printed
  rescaled period $\tau = d^* T / \overline{m}$ in Corollary 2 at $n = 1$ with $\overline{m} = 2$.
* `exists_three_agent_planar_lack_of_connection_witness`: non-degenerate planar witness ($N = 3$,
  $d = 2$, $d^* = 2$) with sparse connectivity and state-dependent nonlinear weights.

## Source correspondence

* `PE1st2ndArxiv.tex` (`arXiv:2510.11334v1`):
  * Theorem 1 (`\label{t-main}`, `\eqref{e-stimadiamThm}`, `\eqref{e-C}`, `\eqref{e-stimaexp}`,
    lines 174–201) and Section 3.3 (`\label{s-proof}`, lines 578–616): `linearRateSharp`,
    `linearRateStated`, `linearDelta`, `linearEnvelope`, `scalar_period_contraction`,
    `main_linear_discrete_sharp`, `main_linear_discrete`, `main_linear_continuous_sharp`,
    `main_linear_continuous`, `main_linear_reachesConsensus`.
  * Corollary 2 (`\label{c-main}`, lines 202–220 and 618–621): `nonlinearRateSharp`,
    `nonlinearRateStated`, `nonlinearDelta`, `nonlinearEnvelope`,
    `firstOrder_period_contraction_of_bounds`, `corollary2_discrete_sharp`,
    `corollary2_discrete_repaired`, `corollary2_continuous_sharp`,
    `corollary2_continuous_repaired`, `corollary2_reachesConsensus`,
    `corollary2_paper_tau_counterexample`.

## Formalization notes

* In Corollary 2 (`PE1st2ndArxiv.tex`, line 213 of `arXiv:2510.11334v1`), a time-rescaling
  statement discrepancy prints the period as $\tau = d^* T / \overline{m}$ rather than
  $\tau = d^* T$ (and omits $\overline{m}$ in the exponential branch of $\phi(t)$ on line 217
  relative to $\delta = -\frac{N}{2(N-1)\overline{m}} \log C$ on line 219). Rescaling
  $t \mapsto \hat{t} = \overline{m} t$ on line 620 transforms $T$ into $\hat{T} = \overline{m} T$,
  so $\hat{\tau} = d^* \hat{T} = d^* T \overline{m}$ translates back to $\tau = d^* T$. With
  $\tau = d^* T / \overline{m}$, Eq. (7) fails at $n = 1$ when $\overline{m} = 2$
  and connection activates on $(1/2, 1)$ (`corollary2_paper_tau_counterexample`); the repaired
  bounds with $\tau = d^* T$ are proved in `corollary2_discrete_repaired` and
  `corollary2_continuous_repaired`.
-/

@[expose] public section

open Filter Function MeasureTheory Relation Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_11334

/-! ### Linear contraction rates, breakpoint offset, and continuous-time envelope -/

section LinearRatesAndEnvelope

/-- Sharp single-period diameter contraction factor
$1 - \frac{1}{2} \eta^{d^*} \exp\bigl(-2 \frac{N - 1}{N} d^* T\bigr)$ for linear systems. -/
noncomputable def linearRateSharp (N dStar : ℕ) (T μ : ℝ) : ℝ :=
  1 - (1 / 2) * (stepEta N T μ) ^ dStar *
    Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T)

/-- Definitional unfolding of `linearRateSharp`. -/
theorem linearRateSharp_def (N dStar : ℕ) (T μ : ℝ) :
    linearRateSharp N dStar T μ = 1 - (1 / 2) * (stepEta N T μ) ^ dStar *
      Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T) := rfl

/-- Stated single-period diameter contraction factor
$1 - \frac{1}{2} \eta^{d^*} \exp(-2 d^* T)$ for linear systems. -/
noncomputable def linearRateStated (N dStar : ℕ) (T μ : ℝ) : ℝ :=
  1 - (1 / 2) * (stepEta N T μ) ^ dStar * Real.exp (-2 * (dStar : ℝ) * T)

/-- Definitional unfolding of `linearRateStated`. -/
theorem linearRateStated_def (N dStar : ℕ) (T μ : ℝ) :
    linearRateStated N dStar T μ =
      1 - (1 / 2) * (stepEta N T μ) ^ dStar * Real.exp (-2 * (dStar : ℝ) * T) := rfl

/-- Strict positivity $0 < C_{\mathrm{sharp}}$ when $1 \le N$, $0 < T$, and $0 < \mu$. -/
theorem linearRateSharp_pos {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) : 0 < linearRateSharp N dStar T μ := by
  rw [linearRateSharp_def]
  have hη_le : (stepEta N T μ) ^ dStar ≤ 1 :=
    pow_le_one₀ (stepEta_pos hT hμ).le (stepEta_lt_one hN hT hμ).le
  have hc_nn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hN)) (Nat.cast_nonneg N)
  have hdT_nn : 0 ≤ (dStar : ℝ) * T := mul_nonneg (Nat.cast_nonneg dStar) hT.le
  have hexp_le : Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * (((N : ℝ) - 1) / (N : ℝ))) hdT_nn]
  have hprod_le := (mul_le_mul hη_le hexp_le (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)
  linarith

/-- Ordering $C_{\mathrm{sharp}} \le C_{\mathrm{stated}}$ when $1 \le N$, $0 < T$, and $0 < \mu$.
-/
theorem linearRateSharp_le_linearRateStated {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) :
    linearRateSharp N dStar T μ ≤ linearRateStated N dStar T μ := by
  rw [linearRateSharp_def, linearRateStated_def]
  have hfrac_le : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (by linarith)
  have hdT_nn : 0 ≤ (dStar : ℝ) * T := mul_nonneg (Nat.cast_nonneg dStar) hT.le
  have hexp_le : Real.exp (-2 * (dStar : ℝ) * T) ≤
      Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (stepEta N T μ) ^ dStar :=
    mul_nonneg (by positivity) (pow_nonneg (stepEta_pos hT hμ).le dStar)
  linarith [mul_le_mul_of_nonneg_left hexp_le hcoef_nn]

/-- Strict contractivity $C_{\mathrm{stated}} < 1$ when $0 < T$ and $0 < \mu$. -/
theorem linearRateStated_lt_one (N dStar : ℕ) {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) :
    linearRateStated N dStar T μ < 1 := by
  rw [linearRateStated_def]
  linarith [mul_pos (mul_pos (by positivity : (0 : ℝ) < 1 / 2)
    (pow_pos (stepEta_pos (N := N) hT hμ) dStar)) (Real.exp_pos (-2 * (dStar : ℝ) * T))]

/-- Strict contractivity $C_{\mathrm{sharp}} < 1$ when $1 \le N$, $0 < T$, and $0 < \mu$. -/
theorem linearRateSharp_lt_one {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) : linearRateSharp N dStar T μ < 1 :=
  (linearRateSharp_le_linearRateStated hN dStar hT hμ).trans_lt
    (linearRateStated_lt_one N dStar hT hμ)

/-- Strict positivity $0 < C_{\mathrm{stated}}$ when $1 \le N$, $0 < T$, and $0 < \mu$. -/
theorem linearRateStated_pos {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) : 0 < linearRateStated N dStar T μ :=
  (linearRateSharp_pos hN dStar hT hμ).trans_le (linearRateSharp_le_linearRateStated hN dStar hT hμ)

/-- Breakpoint offset $\delta := -\frac{N}{2(N - 1)} \log C$ separating the flat and exponential
branches of the continuous-time diameter envelope. -/
noncomputable def linearDelta (N : ℕ) (C : ℝ) : ℝ :=
  -((N : ℝ) / (2 * ((N : ℝ) - 1))) * Real.log C

/-- Definitional unfolding of `linearDelta`. -/
theorem linearDelta_def (N : ℕ) (C : ℝ) :
    linearDelta N C = -((N : ℝ) / (2 * ((N : ℝ) - 1))) * Real.log C := rfl

/-- Continuous-time diameter interpolation envelope $\phi(t)$ on $[0, \tau]$. -/
noncomputable def linearEnvelope (N : ℕ) (τ C t : ℝ) : ℝ :=
  if t ≤ τ - linearDelta N C then 1
  else C * Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * (τ - t))

/-- Definitional unfolding of `linearEnvelope`. -/
theorem linearEnvelope_def (N : ℕ) (τ C t : ℝ) :
    linearEnvelope N τ C t = if t ≤ τ - linearDelta N C then 1
      else C * Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * (τ - t)) := rfl

/-- At the breakpoint offset $\delta = \mathrm{linearDelta}(N, C)$, the exponential branch equals
$1$ whenever $2 \le N$ and $0 < C$. -/
theorem linearEnvelope_breakpoint_eq_one {N : ℕ} (hN : 2 ≤ N) {C : ℝ} (hC : 0 < C) :
    C * Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * linearDelta N C) = 1 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hexp_arg : 2 * (((N : ℝ) - 1) / (N : ℝ)) * linearDelta N C = -Real.log C := by
    rw [linearDelta_def]; field_simp [hN_ne, hNm1_ne]
  rw [hexp_arg, Real.exp_neg, Real.exp_log hC, mul_inv_cancel₀ hC.ne']

/-- Pointwise identity expressing `linearEnvelope` as the minimum of $1$ and the exponential
branch when $2 \le N$ and $0 < C$. -/
theorem linearEnvelope_eq_min {N : ℕ} (hN : 2 ≤ N) (τ : ℝ) {C : ℝ} (hC : 0 < C) (t : ℝ) :
    linearEnvelope N τ C t =
      min 1 (C * Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * (τ - t))) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have ha_pos : 0 < 2 * (((N : ℝ) - 1) / (N : ℝ)) := by positivity
  have hbp := linearEnvelope_breakpoint_eq_one hN hC
  rw [linearEnvelope_def]
  split_ifs with hle
  · refine (min_eq_left ?_).symm
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith : linearDelta N C ≤ τ - t) ha_pos.le)
    linarith [mul_le_mul_of_nonneg_left hexp hC.le]
  · refine (min_eq_right ?_).symm
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith : τ - t ≤ linearDelta N C) ha_pos.le)
    linarith [mul_le_mul_of_nonneg_left hexp hC.le]

/-- Continuity of `t ↦ linearEnvelope N τ C t` when $2 \le N$ and $0 < C$. -/
theorem continuous_linearEnvelope {N : ℕ} (hN : 2 ≤ N) (τ : ℝ) {C : ℝ} (hC : 0 < C) :
    Continuous (linearEnvelope N τ C) := by
  rw [funext (linearEnvelope_eq_min hN τ hC)]
  exact continuous_const.min (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub continuous_id))))

/-- Strict positivity $0 < \delta$ whenever $2 \le N$ and $0 < C < 1$. -/
theorem linearDelta_pos {N : ℕ} (hN : 2 ≤ N) {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    0 < linearDelta N C := by
  rw [linearDelta_def]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hlog : Real.log C < 0 := Real.log_neg hC0 hC1
  have hcoef : 0 < (N : ℝ) / (2 * ((N : ℝ) - 1)) := by positivity
  nlinarith

/-- Whenever $2 \le N$, $T > 0$, $M$ has $[0, 1]$-bounded weights, $I$ is globally reachable in
$G^*$, and $G^* \le G(t_0)$ for some $t_0 \ge 0$, the threshold satisfies $\mu \le 1$. -/
theorem mu_le_one_of_connGraph_ge {N : ℕ} (hN : 2 ≤ N) {T μ t₀ : ℝ} (hT : 0 < T) (ht₀ : 0 ≤ t₀)
    {M : Fin N → Fin N → ℝ → ℝ} (hM : IsBoundedWeights M)
    {GStar : Digraph (Fin N)} {I : Fin N} (hReach : IsGloballyReachable GStar I)
    (hG0 : GStar ≤ connGraph M T μ t₀) : μ ≤ 1 := by
  let j : Fin N := if I.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj_ne : j ≠ I := by
    intro h; have hval := congrArg Fin.val h
    by_cases hI : I.1 = 0 <;> simp [j, hI] at hval; exact hI hval.symm
  obtain ⟨k, seq, _, _, hk, _, hadj⟩ := exists_path_of_isGloballyReachable hReach j
  let r₀ : Fin k := ⟨0, hk ▸ nodeDist_def GStar j I ▸ nodeDist_pos_of_ne hReach hj_ne⟩
  have hedge := (connGraph_adj M T μ t₀ (seq r₀.castSucc) (seq r₀.succ)).mp (hG0 (hadj r₀))
  have hint := (intervalIntegrable_of_isBoundedWeights (a := t₀) (b := t₀ + T) hM
    (seq r₀.castSucc) (seq r₀.succ) ht₀ (by linarith)).1
  have hint_le := intervalIntegral.integral_mono_on (a := t₀) (b := t₀ + T) (by linarith) hint
    intervalIntegrable_const fun s hs ↦
      hM.le_one (seq r₀.castSucc) (seq r₀.succ) (ht₀.trans hs.1)
  rw [show (∫ _s in t₀..(t₀ + T), (1 : ℝ)) = T by simp [intervalIntegral.integral_const]] at hint_le
  exact hedge.trans ((mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
    (one_div_mul_cancel hT.ne'))

private lemma exp_neg_period_lt_linearRateSharp {N dStar : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ dStar)
    {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T) <
      linearRateSharp N dStar T μ := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hd1 : (1 : ℝ) ≤ (dStar : ℝ) := Nat.one_le_cast.mpr hd
  let u : ℝ := 2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have h2Nm1 : 1 ≤ 2 * (((N : ℝ) - 1) / (N : ℝ)) := by
    rw [show 2 * (((N : ℝ) - 1) / (N : ℝ)) = (2 * (N : ℝ) - 2) / (N : ℝ) by ring]
    exact (one_le_div (by positivity)).mpr (by linarith)
  have hT_le_u : T ≤ u := by
    dsimp only [u]
    calc T = 1 * 1 * T := by ring
      _ ≤ (2 * (((N : ℝ) - 1) / (N : ℝ))) * (dStar : ℝ) * T :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2Nm1 hd1 zero_le_one (by positivity)) hT.le
  have hη_pow : (stepEta N T μ) ^ dStar ≤ stepEta N T μ := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (stepEta_pos hT hμ).le (stepEta_lt_one (by omega) hT hμ).le hd
  have hη_le : stepEta N T μ ≤ T / 2 := by
    rw [stepEta_def, div_le_div_iff₀ (by positivity) (by positivity)]
    have hμT_le : μ * T ≤ T := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ1 hT.le
    have hNT : 2 * T ≤ (N : ℝ) * T := mul_le_mul_of_nonneg_right hN2 hT.le
    have hμT_pos : 0 < μ * T := mul_pos hμ hT
    nlinarith
  have h1_lt_exp : 1 + (1 / 2 : ℝ) * (stepEta N T μ) ^ dStar < Real.exp u := by
    linarith [Real.add_one_lt_exp hu_pos.ne']
  have hexp_mul := mul_lt_mul_of_pos_right h1_lt_exp (Real.exp_pos (-u))
  rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero u), add_mul, one_mul,
    ← Real.exp_neg] at hexp_mul
  rw [linearRateSharp_def, show -2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T = -u by
    dsimp only [u]; ring]
  linarith

/-- Strict upper bound $\delta < d^* T$ for `linearRateSharp` when $2 \le N$, $1 \le d^*$,
$0 < T$, and $0 < \mu \le 1$. -/
theorem linearDelta_lt_period_sharp {N dStar : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ dStar)
    {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    linearDelta N (linearRateSharp N dStar T μ) < (dStar : ℝ) * T := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hlog_lt := Real.log_lt_log (Real.exp_pos _)
    (exp_neg_period_lt_linearRateSharp hN hd hT hμ hμ1)
  rw [Real.log_exp] at hlog_lt
  have hcoef : 0 < (N : ℝ) / (2 * ((N : ℝ) - 1)) := by positivity
  have hmul := mul_lt_mul_of_pos_left (neg_lt_neg hlog_lt) hcoef
  have hlhs : ((N : ℝ) / (2 * ((N : ℝ) - 1))) * -Real.log (linearRateSharp N dStar T μ) =
      linearDelta N (linearRateSharp N dStar T μ) := by rw [linearDelta_def]; ring
  have hrhs : ((N : ℝ) / (2 * ((N : ℝ) - 1))) *
      -(-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T) = (dStar : ℝ) * T := by
    field_simp [hN_ne, hNm1_ne]
  linarith

/-- Strict upper bound $\delta < d^* T$ for `linearRateStated` when $2 \le N$, $1 \le d^*$,
$0 < T$, and $0 < \mu \le 1$. -/
theorem linearDelta_lt_period_stated {N dStar : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ dStar)
    {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    linearDelta N (linearRateStated N dStar T μ) < (dStar : ℝ) * T := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hN1 : 1 ≤ N := by omega
  have hle : linearDelta N (linearRateStated N dStar T μ) ≤
      linearDelta N (linearRateSharp N dStar T μ) := by
    rw [linearDelta_def, linearDelta_def]
    have hlog_le := Real.log_le_log (linearRateSharp_pos hN1 dStar hT hμ)
      (linearRateSharp_le_linearRateStated hN1 dStar hT hμ)
    have hcoef : 0 ≤ (N : ℝ) / (2 * ((N : ℝ) - 1)) := by positivity
    nlinarith
  exact hle.trans_lt (linearDelta_lt_period_sharp hN hd hT hμ hμ1)

end LinearRatesAndEnvelope

/-! ### One-dimensional scalar diameter contraction across a graph-length period -/

section ScalarContraction

private lemma scalar_period_contraction_upper_half {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) {M : Fin N → Fin N → ℝ → ℝ} {y : ℝ → Fin N → ℝ} {α β : ℝ}
    (hsol : IsScalarUnitLinearSol M y) (hα : ∀ k : Fin N, α ≤ y 0 k)
    (hβ : ∀ k : Fin N, y 0 k ≤ β) {GStar : Digraph (Fin N)} {I : Fin N}
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ m : ℕ, m < graphLength GStar I → GStar ≤ connGraph M T μ ((m : ℝ) * T))
    (hmid : (α + β) / 2 ≤ y 0 I) (i j : Fin N) :
    |y ((graphLength GStar I : ℝ) * T) i - y ((graphLength GStar I : ℝ) * T) j| ≤
      linearRateSharp N (graphLength GStar I) T μ * (β - α) := by
  let dStar : ℕ := graphLength GStar I
  let τ : ℝ := (dStar : ℝ) * T
  have hτ_nn : 0 ≤ τ := by dsimp only [τ]; positivity
  let γ : ℝ := (1 / 2) * (stepEta N T μ) ^ dStar *
    Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T)
  have hlower_all : ∀ q : Fin N, α + γ * (β - α) ≤ y τ q := fun q ↦ by
    obtain ⟨k, seq, hseq0, hseqlast, hk, _, hadj⟩ := exists_path_of_isGloballyReachable hReach q
    have hkd : k ≤ dStar := hk ▸ nodeDist_def GStar q I ▸ nodeDist_le_graphLength GStar I q
    have hpath : ∀ m : ℕ, m < k → ∀ r : Fin k,
        μ ≤ (1 / T) * ∫ s in ((m : ℝ) * T)..((m : ℝ) * T + T),
          M (seq r.castSucc) (seq r.succ) s := fun m hm r ↦
      (connGraph_adj M T μ ((m : ℝ) * T) (seq r.castSucc) (seq r.succ)).mp
        (hG m (hm.trans_le hkd) (hadj r))
    have hbar := path_sequence_barrier_bound_of_le_length hN hT hμ hsol hα hkd seq hpath
      (le_rfl : τ ≤ τ) 0
    rw [hseq0, hseqlast] at hbar
    have hfac_nn : 0 ≤ (stepEta N T μ) ^ dStar *
        Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * τ) :=
      mul_nonneg (pow_nonneg (stepEta_pos hT hμ).le dStar) (Real.exp_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (by linarith : (β - α) / 2 ≤ y 0 I - α) hfac_nn
    have hγ_eq : (stepEta N T μ) ^ dStar *
        Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * τ) * ((β - α) / 2) = γ * (β - α) := by
      rw [show -2 * (((N : ℝ) - 1) / (N : ℝ)) * τ =
        -2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T by dsimp only [τ]; ring]
      dsimp only [γ]; ring
    linarith
  have hi_l := hlower_all i; have hj_l := hlower_all j
  have hi_u := scalar_upper_bound_preserved hN hsol hβ hτ_nn i
  have hj_u := scalar_upper_bound_preserved hN hsol hβ hτ_nn j
  have hrate : β - (α + γ * (β - α)) = linearRateSharp N dStar T μ * (β - α) := by
    dsimp only [γ]; rw [linearRateSharp_def]; ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One-period scalar diameter contraction on $[0, d^* T]$ for a 1D unit-bounded linear consensus
solution trapped initially in $[\alpha, \beta]$. -/
theorem scalar_period_contraction_of_bounds {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) {M : Fin N → Fin N → ℝ → ℝ} {y : ℝ → Fin N → ℝ} {α β : ℝ}
    (hsol : IsScalarUnitLinearSol M y) (hα : ∀ k : Fin N, α ≤ y 0 k)
    (hβ : ∀ k : Fin N, y 0 k ≤ β) {GStar : Digraph (Fin N)} {I : Fin N}
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ m : ℕ, m < graphLength GStar I → GStar ≤ connGraph M T μ ((m : ℝ) * T))
    (i j : Fin N) :
    |y ((graphLength GStar I : ℝ) * T) i - y ((graphLength GStar I : ℝ) * T) j| ≤
      linearRateSharp N (graphLength GStar I) T μ * (β - α) := by
  by_cases hmid : (α + β) / 2 ≤ y 0 I
  · exact scalar_period_contraction_upper_half hN hT hμ hsol hα hβ hReach hG hmid i j
  · push Not at hmid
    have href := scalar_period_contraction_upper_half hN hT hμ (hsol.const_sub (α + β))
      (α := α) (β := β) (fun k ↦ by linarith [hβ k]) (fun k ↦ by linarith [hα k])
      hReach hG (by linarith) j i
    have hsub : (α + β - y ((graphLength GStar I : ℝ) * T) j) -
        (α + β - y ((graphLength GStar I : ℝ) * T) i) =
        y ((graphLength GStar I : ℝ) * T) i - y ((graphLength GStar I : ℝ) * T) j := by ring
    rwa [hsub] at href

/-- One-period scalar diameter contraction specialized to the exact initial support endpoints
$\alpha = \min_k y_k(0)$ and $\beta = \max_k y_k(0)$. -/
theorem scalar_period_contraction {N : ℕ} (hN : 1 ≤ N) {T μ : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) {M : Fin N → Fin N → ℝ → ℝ} {y : ℝ → Fin N → ℝ}
    (hsol : IsScalarUnitLinearSol M y)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
    {GStar : Digraph (Fin N)} {I : Fin N} (hReach : IsGloballyReachable GStar I)
    (hG : ∀ m : ℕ, m < graphLength GStar I → GStar ≤ connGraph M T μ ((m : ℝ) * T))
    (i j : Fin N) :
    let α := Finset.univ.inf' hne (y 0)
    let β := Finset.univ.sup' hne (y 0)
    |y ((graphLength GStar I : ℝ) * T) i - y ((graphLength GStar I : ℝ) * T) j| ≤
      linearRateSharp N (graphLength GStar I) T μ * (β - α) :=
  scalar_period_contraction_of_bounds hN hT hμ hsol
    (fun k ↦ Finset.inf'_le (y 0) (Finset.mem_univ k))
    (fun k ↦ Finset.le_sup' (y 0) (Finset.mem_univ k)) hReach hG i j

end ScalarContraction

/-! ### Nonlinear rates, envelopes, and local-interval projection to 1D linear dynamics -/

section NonlinearRatesAndLocalProjection

/-- Sharp single-period diameter contraction factor for nonlinear cooperative dynamics. -/
noncomputable def nonlinearRateSharp (N dStar : ℕ) (T μ mUnder mOver : ℝ) : ℝ :=
  1 - (1 / 2) * ((mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)) ^ dStar *
    Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T * mOver)

/-- Definitional unfolding of `nonlinearRateSharp`. -/
theorem nonlinearRateSharp_def (N dStar : ℕ) (T μ mUnder mOver : ℝ) :
    nonlinearRateSharp N dStar T μ mUnder mOver =
      1 - (1 / 2) * ((mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)) ^ dStar *
        Real.exp (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ) * T * mOver) := rfl

/-- Stated single-period diameter contraction factor for nonlinear cooperative dynamics. -/
noncomputable def nonlinearRateStated (N dStar : ℕ) (T μ mUnder mOver : ℝ) : ℝ :=
  1 - (1 / 2) * ((mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)) ^ dStar *
    Real.exp (-2 * (dStar : ℝ) * T * mOver)

/-- Definitional unfolding of `nonlinearRateStated`. -/
theorem nonlinearRateStated_def (N dStar : ℕ) (T μ mUnder mOver : ℝ) :
    nonlinearRateStated N dStar T μ mUnder mOver =
      1 - (1 / 2) * ((mUnder * μ * T) / ((N : ℝ) + mUnder * μ * T)) ^ dStar *
        Real.exp (-2 * (dStar : ℝ) * T * mOver) := rfl

/-- Nonlinear breakpoint offset $\delta := -\frac{N}{2(N - 1)\overline{m}} \log C$. -/
noncomputable def nonlinearDelta (N : ℕ) (mOver C : ℝ) : ℝ :=
  -((N : ℝ) / (2 * ((N : ℝ) - 1) * mOver)) * Real.log C

/-- Definitional unfolding of `nonlinearDelta`. -/
theorem nonlinearDelta_def (N : ℕ) (mOver C : ℝ) :
    nonlinearDelta N mOver C = -((N : ℝ) / (2 * ((N : ℝ) - 1) * mOver)) * Real.log C := rfl

/-- Repaired continuous-time diameter envelope for nonlinear cooperative systems. -/
noncomputable def nonlinearEnvelope (N : ℕ) (mOver τ C t : ℝ) : ℝ :=
  if t ≤ τ - nonlinearDelta N mOver C then 1
  else C * Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * mOver * (τ - t))

/-- Definitional unfolding of `nonlinearEnvelope`. -/
theorem nonlinearEnvelope_def (N : ℕ) (mOver τ C t : ℝ) :
    nonlinearEnvelope N mOver τ C t = if t ≤ τ - nonlinearDelta N mOver C then 1
      else C * Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * mOver * (τ - t)) := rfl

/-- Time-rescaling identity expressing `nonlinearRateSharp` via `linearRateSharp`
($0 < \overline{m}$). -/
theorem nonlinearRateSharp_eq_linearRateSharp (N dStar : ℕ) (T μ mUnder : ℝ)
    {mOver : ℝ} (hmOver : 0 < mOver) :
    nonlinearRateSharp N dStar T μ mUnder mOver =
      linearRateSharp N dStar (T * mOver) (mUnder * μ / mOver) := by
  rw [nonlinearRateSharp_def, linearRateSharp_def, stepEta_def,
    show (mUnder * μ / mOver) * (T * mOver) = mUnder * μ * T by field_simp [hmOver.ne'],
    mul_assoc (-2 * (((N : ℝ) - 1) / (N : ℝ)) * (dStar : ℝ)) T mOver]

/-- Time-rescaling identity expressing `nonlinearRateStated` via `linearRateStated`
($0 < \overline{m}$). -/
theorem nonlinearRateStated_eq_linearRateStated (N dStar : ℕ) (T μ mUnder : ℝ)
    {mOver : ℝ} (hmOver : 0 < mOver) :
    nonlinearRateStated N dStar T μ mUnder mOver =
      linearRateStated N dStar (T * mOver) (mUnder * μ / mOver) := by
  rw [nonlinearRateStated_def, linearRateStated_def, stepEta_def,
    show (mUnder * μ / mOver) * (T * mOver) = mUnder * μ * T by field_simp [hmOver.ne'],
    mul_assoc (-2 * (dStar : ℝ)) T mOver]

/-- Time-rescaling identity `nonlinearDelta N mOver C = linearDelta N C / mOver`. -/
theorem nonlinearDelta_eq_linearDelta_div (N : ℕ) (mOver C : ℝ) :
    nonlinearDelta N mOver C = linearDelta N C / mOver := by
  simp only [nonlinearDelta_def, linearDelta_def, div_eq_mul_inv, mul_inv]; ring

/-- Time-rescaling identity expressing `nonlinearEnvelope` via `linearEnvelope`
($0 < \overline{m}$). -/
theorem nonlinearEnvelope_eq_linearEnvelope (N : ℕ) {mOver : ℝ} (hmOver : 0 < mOver)
    (τ C t : ℝ) :
    nonlinearEnvelope N mOver τ C t = linearEnvelope N (τ * mOver) C (t * mOver) := by
  rw [nonlinearEnvelope_def, linearEnvelope_def, nonlinearDelta_eq_linearDelta_div]
  have hcond : (t ≤ τ - linearDelta N C / mOver) ↔
      (t * mOver ≤ τ * mOver - linearDelta N C) := by
    constructor <;> intro h
    · linarith [mul_le_mul_of_nonneg_right h hmOver.le, show (τ - linearDelta N C / mOver) * mOver =
        τ * mOver - linearDelta N C by field_simp [hmOver.ne']]
    · linarith [(le_div_iff₀ hmOver).mpr h, show (τ * mOver - linearDelta N C) / mOver =
        τ - linearDelta N C / mOver by field_simp [hmOver.ne']]
  rw [show 2 * (((N : ℝ) - 1) / (N : ℝ)) * mOver * (τ - t) =
      2 * (((N : ℝ) - 1) / (N : ℝ)) * (τ * mOver - t * mOver) by ring]
  by_cases h : t ≤ τ - linearDelta N C / mOver
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc (hcond.mp h)).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h (hcond.mpr hc)).elim]

/-- Specialization of `nonlinearRateSharp` at unit bounds $\underline{m} = \overline{m} = 1$. -/
@[simp]
theorem nonlinearRateSharp_one_one (N dStar : ℕ) (T μ : ℝ) :
    nonlinearRateSharp N dStar T μ 1 1 = linearRateSharp N dStar T μ := by
  simpa only [mul_one, one_mul, div_one] using
    nonlinearRateSharp_eq_linearRateSharp N dStar T μ 1 zero_lt_one

/-- Specialization of `nonlinearRateStated` at unit bounds $\underline{m} = \overline{m} = 1$. -/
@[simp]
theorem nonlinearRateStated_one_one (N dStar : ℕ) (T μ : ℝ) :
    nonlinearRateStated N dStar T μ 1 1 = linearRateStated N dStar T μ := by
  simpa only [mul_one, one_mul, div_one] using
    nonlinearRateStated_eq_linearRateStated N dStar T μ 1 zero_lt_one

/-- Specialization of `nonlinearEnvelope` at unit upper bound $\overline{m} = 1$. -/
@[simp]
theorem nonlinearEnvelope_one (N : ℕ) (τ C t : ℝ) :
    nonlinearEnvelope N 1 τ C t = linearEnvelope N τ C t := by
  simpa only [mul_one] using nonlinearEnvelope_eq_linearEnvelope N zero_lt_one τ C t

/-- Strict positivity of `nonlinearRateSharp`. -/
theorem nonlinearRateSharp_pos {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ) {T μ mUnder mOver : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hmUnder : 0 < mUnder) (hmOver : 0 < mOver) :
    0 < nonlinearRateSharp N dStar T μ mUnder mOver := by
  rw [nonlinearRateSharp_eq_linearRateSharp N dStar T μ mUnder hmOver]
  exact linearRateSharp_pos hN dStar (mul_pos hT hmOver) (div_pos (mul_pos hmUnder hμ) hmOver)

/-- Ordering `nonlinearRateSharp ≤ nonlinearRateStated`. -/
theorem nonlinearRateSharp_le_nonlinearRateStated {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ)
    {T μ mUnder mOver : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hmUnder : 0 < mUnder) (hmOver : 0 < mOver) :
    nonlinearRateSharp N dStar T μ mUnder mOver ≤
      nonlinearRateStated N dStar T μ mUnder mOver := by
  rw [nonlinearRateSharp_eq_linearRateSharp N dStar T μ mUnder hmOver,
    nonlinearRateStated_eq_linearRateStated N dStar T μ mUnder hmOver]
  exact linearRateSharp_le_linearRateStated hN dStar (mul_pos hT hmOver)
    (div_pos (mul_pos hmUnder hμ) hmOver)

/-- Strict contractivity `nonlinearRateStated < 1`. -/
theorem nonlinearRateStated_lt_one (N dStar : ℕ) {T μ mUnder mOver : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hmUnder : 0 < mUnder) (hmOver : 0 < mOver) :
    nonlinearRateStated N dStar T μ mUnder mOver < 1 := by
  rw [nonlinearRateStated_eq_linearRateStated N dStar T μ mUnder hmOver]
  exact linearRateStated_lt_one N dStar (mul_pos hT hmOver) (div_pos (mul_pos hmUnder hμ) hmOver)

/-- Strict contractivity `nonlinearRateSharp < 1`. -/
theorem nonlinearRateSharp_lt_one {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ)
    {T μ mUnder mOver : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hmUnder : 0 < mUnder) (hmOver : 0 < mOver) :
    nonlinearRateSharp N dStar T μ mUnder mOver < 1 :=
  (nonlinearRateSharp_le_nonlinearRateStated hN dStar hT hμ hmUnder hmOver).trans_lt
    (nonlinearRateStated_lt_one N dStar hT hμ hmUnder hmOver)

/-- Strict positivity of `nonlinearRateStated`. -/
theorem nonlinearRateStated_pos {N : ℕ} (hN : 1 ≤ N) (dStar : ℕ)
    {T μ mUnder mOver : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hmUnder : 0 < mUnder) (hmOver : 0 < mOver) :
    0 < nonlinearRateStated N dStar T μ mUnder mOver :=
  (nonlinearRateSharp_pos hN dStar hT hμ hmUnder hmOver).trans_le
    (nonlinearRateSharp_le_nonlinearRateStated hN dStar hT hμ hmUnder hmOver)

/-- Breakpoint agreement for `nonlinearEnvelope` when $2 \le N$, $0 < \overline{m}$, and $0 < C$.
-/
theorem nonlinearEnvelope_breakpoint_eq_one {N : ℕ} (hN : 2 ≤ N) {mOver C : ℝ}
    (hmOver : 0 < mOver) (hC : 0 < C) :
    C * Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * mOver * nonlinearDelta N mOver C) = 1 := by
  rw [nonlinearDelta_eq_linearDelta_div, show 2 * (((N : ℝ) - 1) / (N : ℝ)) * mOver *
    (linearDelta N C / mOver) = 2 * (((N : ℝ) - 1) / (N : ℝ)) * linearDelta N C by
      field_simp [hmOver.ne']]
  exact linearEnvelope_breakpoint_eq_one hN hC

/-- Continuity of `t ↦ nonlinearEnvelope N mOver τ C t` when $2 \le N$, $0 < \overline{m}$, and
$0 < C$. -/
theorem continuous_nonlinearEnvelope {N : ℕ} (hN : 2 ≤ N) {mOver : ℝ} (hmOver : 0 < mOver)
    (τ : ℝ) {C : ℝ} (hC : 0 < C) : Continuous (nonlinearEnvelope N mOver τ C) := by
  rw [funext (nonlinearEnvelope_eq_linearEnvelope N hmOver τ C)]
  exact (continuous_linearEnvelope hN (τ * mOver) hC).comp (continuous_id.mul continuous_const)

/-- Existential direction selector realizing `stateDiam z` as a unit-norm inner product
difference `inner ℝ (z i₀) v - inner ℝ (z j₀) v = stateDiam z` for `1 ≤ N`. -/
theorem exists_proj_eq_stateDiam {N d : ℕ} (hN : 1 ≤ N) (z : Fin N → Euc d) :
    ∃ (i₀ j₀ : Fin N) (v : Euc d),
      ‖v‖ ≤ 1 ∧ inner ℝ (z i₀) v - inner ℝ (z j₀) v = stateDiam z := by
  rcases (stateDiam_nonneg z).eq_or_lt with hd0 | hd_pos
  · exact ⟨⟨0, hN⟩, ⟨0, hN⟩, 0, by simp, by simp [← hd0]⟩
  · obtain ⟨i₀, j₀, hij₀⟩ := exists_norm_sub_eq_stateDiam hN z
    let w : Euc d := z i₀ - z j₀
    have hw_ne : ‖w‖ ≠ 0 := hij₀.symm ▸ hd_pos.ne'
    refine ⟨i₀, j₀, ‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hw_ne]
    · rw [← inner_sub_left]; change inner ℝ w (‖w‖⁻¹ • w) = stateDiam z
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hij₀]; field_simp [hd_pos.ne']

private noncomputable def rescaledWeight {N : ℕ} (Mtilde : Fin N → Fin N → ℝ → ℝ)
    (t₀ Δ mOver : ℝ) (i j : Fin N) (u : ℝ) : ℝ :=
  if u ≤ Δ * mOver then (1 / mOver) * Mtilde i j (t₀ + u / mOver) else 0

private noncomputable def rescaledProj {N d : ℕ} (x : ℝ → Fin N → Euc d)
    (t₀ Δ mOver : ℝ) (v : Euc d) (u : ℝ) (i : Fin N) : ℝ :=
  inner ℝ (x (t₀ + min u (Δ * mOver) / mOver) i) v

private lemma mr_rescaled_weight_meas_and_bnd {N : ℕ}
    {Mtilde : Fin N → Fin N → ℝ → ℝ} {t₀ Δ mOver : ℝ}
    (ht₀ : 0 ≤ t₀) (_hΔ : 0 ≤ Δ) (hmOver : 0 < mOver)
    (hMtilde_meas : ∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0)))
    (hbnd_loc : ∀ i j, ∀ s ∈ Icc t₀ (t₀ + Δ), 0 ≤ Mtilde i j s ∧ Mtilde i j s ≤ mOver) :
    (∀ i j, AEStronglyMeasurable (rescaledWeight Mtilde t₀ Δ mOver i j) (volume.restrict (Ici 0))) ∧
      (∀ i j, ∀ u ≥ 0, rescaledWeight Mtilde t₀ Δ mOver i j u ∈ Icc (0 : ℝ) 1) := by
  let L : ℝ := Δ * mOver
  refine ⟨fun i j ↦ ?_, fun i j u hu ↦ ?_⟩
  · have hind := (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr (hMtilde_meas i j)
    have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ t₀ + mOver⁻¹ • u) volume volume :=
      (measurePreserving_add_left volume t₀).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hmOver.ne'))
    have hcomp : AEStronglyMeasurable
        (fun u : ℝ ↦ (1 / mOver) * Mtilde i j (t₀ + u / mOver)) (volume.restrict (Ici 0)) := by
      refine (((hind.comp_quasiMeasurePreserving hqmp).restrict).const_mul (1 / mOver)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
      have hu0 : 0 ≤ u := hu
      have harg : 0 ≤ t₀ + mOver⁻¹ • u := by rw [smul_eq_mul]; positivity
      change (1 / mOver) * ((Ici (0 : ℝ)).indicator (Mtilde i j) (t₀ + mOver⁻¹ • u)) = _
      rw [indicator_of_mem harg, show t₀ + mOver⁻¹ • u = t₀ + u / mOver by
        rw [smul_eq_mul, div_eq_inv_mul]]
    have hMhat_ind : rescaledWeight Mtilde t₀ Δ mOver i j =
        (Iic L).indicator (fun u ↦ (1 / mOver) * Mtilde i j (t₀ + u / mOver)) := by
      ext u; dsimp only [rescaledWeight, L]; by_cases hu : u ≤ Δ * mOver <;> simp [hu]
    rw [hMhat_ind]; exact hcomp.indicator measurableSet_Iic
  · dsimp only [rescaledWeight]
    split_ifs with huL
    · have hb := hbnd_loc i j (t₀ + u / mOver)
        ⟨by linarith [div_nonneg hu hmOver.le], by linarith [(div_le_iff₀ hmOver).mpr huL]⟩
      exact ⟨mul_nonneg (by positivity) hb.1,
        (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans_eq (one_div_mul_cancel hmOver.ne')⟩
    · exact ⟨le_rfl, zero_le_one⟩

private theorem rescaled_proj_isScalarUnitLinearSol {N d : ℕ}
    {Mtilde : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {t₀ Δ mOver : ℝ} (ht₀ : 0 ≤ t₀) (hΔ : 0 ≤ Δ) (hmOver : 0 < mOver)
    (hMtilde_meas : ∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0)))
    (hx : IsLinearSol Mtilde x)
    (hbnd_loc : ∀ i j, ∀ s ∈ Icc t₀ (t₀ + Δ), 0 ≤ Mtilde i j s ∧ Mtilde i j s ≤ mOver)
    (v : Euc d) :
    IsScalarUnitLinearSol (rescaledWeight Mtilde t₀ Δ mOver)
      (rescaledProj x t₀ Δ mOver v) := by
  let L : ℝ := Δ * mOver
  have hL_nn : 0 ≤ L := mul_nonneg hΔ hmOver.le
  obtain ⟨hx_ac, hx_deriv⟩ := (isLinearSol_def Mtilde x).mp hx
  have hx_cont : ∀ k : Fin N, ContinuousOn (fun s ↦ x s k) (Icc t₀ (t₀ + Δ)) := fun k ↦ by
    have h := (hx_ac t₀ (t₀ + Δ) ht₀ (by linarith) k).continuousOn
    rwa [uIcc_of_le (by linarith)] at h
  have hMtilde_int : ∀ i j : Fin N, IntegrableOn (Mtilde i j) (Icc t₀ (t₀ + Δ)) := fun i j ↦ by
    refine IntegrableOn.of_bound measure_Icc_lt_top
      ((hMtilde_meas i j).mono_set fun _ hs ↦ ht₀.trans hs.1) mOver ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (hbnd_loc i j s hs).1]; exact (hbnd_loc i j s hs).2
  have hrhs_int : ∀ i : Fin N,
      IntegrableOn (fun s ↦ linearRHS Mtilde s (x s) i) (Icc t₀ (t₀ + Δ)) := fun i ↦ by
    rw [show (fun s ↦ linearRHS Mtilde s (x s) i) =
      fun s ↦ (1 / (N : ℝ)) • ∑ j : Fin N, Mtilde i j s • (x s j - x s i) from
        funext fun s ↦ linearRHS_def Mtilde s (x s) i]
    exact Integrable.smul (1 / (N : ℝ)) (integrableOn_sum Finset.univ fun j _ ↦
      integrableOn_smul_continuousOn (hMtilde_int i j) ((hx_cont j).sub (hx_cont i)))
  have hx_eq_int : ∀ i : Fin N, ∀ s ∈ Icc t₀ (t₀ + Δ),
      x s i = x t₀ i + ∫ ξ in t₀..s, linearRHS Mtilde ξ (x ξ) i := fun i ↦ by
    have hd_i : ∀ᵐ ξ ∂volume.restrict (Icc t₀ (t₀ + Δ)),
        HasDerivAt (fun r ↦ x r i) (linearRHS Mtilde ξ (x ξ) i) ξ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ ht₀.trans hs.1)
        hx_deriv] with ξ hξ; exact hξ i
    exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (by linarith) (hrhs_int i)).mp ⟨hx_ac t₀ (t₀ + Δ) ht₀ (by linarith) i, hd_i⟩
  let Lv : Euc d →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Euc d)) v
  have hLv_eq : ∀ z : Euc d, Lv z = inner ℝ z v := fun z ↦
    (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Euc d)).trans (real_inner_comm z v)
  let g : Fin N → ℝ → ℝ := fun i ξ ↦
    (1 / (N : ℝ)) * ∑ j : Fin N, Mtilde i j ξ * (inner ℝ (x ξ j) v - inner ℝ (x ξ i) v)
  have hx_proj_int : ∀ i : Fin N, ∀ s ∈ Icc t₀ (t₀ + Δ),
      inner ℝ (x s i) v = inner ℝ (x t₀ i) v + ∫ ξ in t₀..s, g i ξ := fun i s hs ↦ by
    have hi_sub : IntervalIntegrable (fun ξ ↦ linearRHS Mtilde ξ (x ξ) i) volume t₀ s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((hrhs_int i).mono_set (Icc_subset_Icc_right hs.2))
    have h1 := congrArg Lv (hx_eq_int i s hs)
    rw [map_add, ← Lv.intervalIntegral_comp_comm hi_sub, hLv_eq, hLv_eq] at h1
    rw [h1]; congr 1
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    change Lv (linearRHS Mtilde ξ (x ξ) i) = g i ξ
    rw [linearRHS_def, map_smul, map_sum, smul_eq_mul]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_sub, smul_eq_mul, hLv_eq, hLv_eq]
  obtain ⟨hmeas_hat, hbnd_hat⟩ :=
    mr_rescaled_weight_meas_and_bnd ht₀ hΔ hmOver hMtilde_meas hbnd_loc
  let y := rescaledProj x t₀ Δ mOver v
  let Mhat := rescaledWeight Mtilde t₀ Δ mOver
  have hy_cont : ∀ a b, 0 ≤ a → a ≤ b → ∀ i, ContinuousOn (fun u ↦ y u i) (Icc a b) := by
    intro a b ha _ i
    have hg_cont : ContinuousOn (fun u : ℝ ↦ t₀ + min u L / mOver) (Icc a b) :=
      continuousOn_const.add (((continuous_id.min continuous_const).div_const mOver).continuousOn)
    have hg_maps : MapsTo (fun u : ℝ ↦ t₀ + min u L / mOver) (Icc a b) (Icc t₀ (t₀ + Δ)) :=
      fun u hu ↦ ⟨by linarith [div_nonneg (le_min (ha.trans hu.1) hL_nn) hmOver.le],
        by linarith [(div_le_iff₀ hmOver).mpr (min_le_right u L)]⟩
    exact (Lv.continuous.comp_continuousOn ((hx_cont i).comp hg_cont hg_maps)).congr
      fun u _ ↦ (hLv_eq _).symm
  let rhs1D : Fin N → ℝ → ℝ := fun i r ↦
    (1 / (N : ℝ)) * ∑ j : Fin N, Mhat i j r * (y r j - y r i)
  have hrhs1D_int : ∀ b, 0 ≤ b → ∀ i, IntegrableOn (rhs1D i) (Icc 0 b) := fun b hb i ↦ by
    refine Integrable.smul (1 / (N : ℝ)) (integrableOn_sum Finset.univ fun j _ ↦ ?_)
    have hMj : IntegrableOn (Mhat i j) (Icc 0 b) := by
      refine IntegrableOn.of_bound measure_Icc_lt_top
        ((hmeas_hat i j).mono_set Icc_subset_Ici_self) 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      rw [Real.norm_of_nonneg (hbnd_hat i j r hr.1).1]; exact (hbnd_hat i j r hr.1).2
    have hdiff_c : ContinuousOn (fun r ↦ y r j - y r i) (Icc 0 b) :=
      (hy_cont 0 b le_rfl hb j).sub (hy_cont 0 b le_rfl hb i)
    simpa only [smul_eq_mul] using integrableOn_smul_continuousOn hMj hdiff_c
  have hy_from_zero : ∀ u ≥ 0, ∀ i, y u i = y 0 i + ∫ r in (0 : ℝ)..u, rhs1D i r := by
    intro u hu i
    have hy0 : y 0 i = inner ℝ (x t₀ i) v := by
      dsimp only [y, rescaledProj]; rw [min_eq_left hL_nn, zero_div, add_zero]
    have h_on_L : ∀ w, 0 ≤ w → w ≤ L → y w i = y 0 i + ∫ r in (0 : ℝ)..w, rhs1D i r := by
      intro w hw hwL
      have hw_min : y w i = inner ℝ (x (t₀ + w / mOver) i) v := by
        dsimp only [y, rescaledProj]; rw [min_eq_left hwL]
      have hs_mem : t₀ + w / mOver ∈ Icc t₀ (t₀ + Δ) :=
        ⟨by linarith [div_nonneg hw hmOver.le], by linarith [(div_le_iff₀ hmOver).mpr hwL]⟩
      have hcov : ∫ r in (0 : ℝ)..w, rhs1D i r = ∫ ξ in t₀..(t₀ + w / mOver), g i ξ := by
        have hcongr : ∫ r in (0 : ℝ)..w, rhs1D i r =
            ∫ r in (0 : ℝ)..w, (1 / mOver) * g i (t₀ + r / mOver) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le hw] at hr
          have hrL : r ≤ Δ * mOver := hr.2.trans hwL
          dsimp only [rhs1D, Mhat, rescaledWeight, y, rescaledProj, g]
          simp only [ite_eq_left_iff.mpr fun h ↦ (h hrL).elim, min_eq_left hrL]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hcongr, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_div (f := fun z ↦ g i (t₀ + z)) hmOver.ne',
          intervalIntegral.integral_comp_add_left, smul_eq_mul, zero_div, add_zero]
        field_simp [hmOver.ne']
      rw [hw_min, hy0, hx_proj_int i (t₀ + w / mOver) hs_mem, hcov]
    rcases le_or_gt u L with huL | huL
    · exact h_on_L u hu huL
    · have hyu_eq : y u i = y L i := by
        dsimp only [y, rescaledProj, L]; rw [min_eq_right huL.le, min_self]
      have htail : ∫ r in L..u, rhs1D i r = 0 := by
        rw [intervalIntegral.integral_of_le huL.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        have hnot : ¬ r ≤ Δ * mOver := not_le_of_gt hr.1
        dsimp only [rhs1D, Mhat, rescaledWeight]; simp [hnot]
      have hi1 : IntervalIntegrable (rhs1D i) volume 0 L :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hL_nn).mpr
          ((hrhs1D_int u hu i).mono_set (Icc_subset_Icc_right huL.le))
      have hi2 : IntervalIntegrable (rhs1D i) volume L u :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le huL.le).mpr
          ((hrhs1D_int u hu i).mono_set (Icc_subset_Icc_left hL_nn))
      rw [hyu_eq, h_on_L L hL_nn le_rfl,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, htail, add_zero]
  rw [isScalarUnitLinearSol_iff_eq_add_intervalIntegral hmeas_hat hbnd_hat]
  refine ⟨hy_cont, fun a b ha hab i t ht ↦ ?_⟩
  have hi_0a : IntervalIntegrable (rhs1D i) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      ((hrhs1D_int b (ha.trans hab) i).mono_set (Icc_subset_Icc_right hab))
  have hi_at : IntervalIntegrable (rhs1D i) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hrhs1D_int b (ha.trans hab) i).mono_set (Icc_subset_Icc ha ht.2))
  linarith [intervalIntegral.integral_add_adjacent_intervals hi_0a hi_at,
    hy_from_zero a ha i, hy_from_zero t (ha.trans ht.1) i]

/-- Backward state-diameter growth estimate on $[t_1, t_2]$ for a $d$-dimensional linear solution
with local nonnegative bounded weights $\widetilde{M}_{ij}(s) \in [0, \overline{m}]$. -/
theorem linearSol_stateDiam_backward_exp {N d : ℕ} (hN : 1 ≤ N)
    {Mtilde : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {t₁ t₂ mOver : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (hmOver : 0 < mOver)
    (hMtilde_meas : ∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0)))
    (hx : IsLinearSol Mtilde x)
    (hbnd : ∀ i j, ∀ s ∈ Icc t₁ t₂, 0 ≤ Mtilde i j s ∧ Mtilde i j s ≤ mOver) :
    stateDiam (x t₁) ≤
      Real.exp (2 * (((N : ℝ) - 1) / (N : ℝ)) * mOver * (t₂ - t₁)) * stateDiam (x t₂) := by
  obtain ⟨i₀, j₀, v, hv_le, hv_eq⟩ := exists_proj_eq_stateDiam hN (x t₁)
  let Δ : ℝ := t₂ - t₁
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr ht
  have ht₂_eq : t₁ + Δ = t₂ := add_sub_cancel t₁ t₂
  have hsol := rescaled_proj_isScalarUnitLinearSol ht₁ hΔ hmOver hMtilde_meas hx
    (ht₂_eq.symm ▸ hbnd) v
  let L : ℝ := Δ * mOver
  have hL : 0 ≤ L := mul_nonneg hΔ hmOver.le
  have ht_L : t₁ + min L (Δ * mOver) / mOver = t₂ := by
    dsimp only [L]; rw [min_self, mul_div_cancel_right₀ Δ hmOver.ne', ht₂_eq]
  have hB : ∀ p q : Fin N,
      |rescaledProj x t₁ Δ mOver v L p - rescaledProj x t₁ Δ mOver v L q| ≤ stateDiam (x t₂) := by
    intro p q; dsimp only [rescaledProj]; rw [ht_L, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)).trans
        (by rw [mul_one]; exact norm_sub_le_stateDiam (x t₂) p q))
  have hback := scalar_abs_sub_le_mul_exp_of_le hN hsol le_rfl hL hB i₀ j₀
  have hy0_eq : rescaledProj x t₁ Δ mOver v 0 i₀ - rescaledProj x t₁ Δ mOver v 0 j₀ =
      stateDiam (x t₁) := by
    dsimp only [rescaledProj]; rw [min_eq_left hL, zero_div, add_zero, hv_eq]
  rw [show 2 * (((N : ℝ) - 1) / (N : ℝ)) * (L - 0) =
      2 * (((N : ℝ) - 1) / (N : ℝ)) * mOver * (t₂ - t₁) by dsimp only [L, Δ]; ring] at hback
  exact (le_of_eq hy0_eq.symm).trans ((le_abs_self _).trans hback)

/-- Single-period local-bound diameter contraction for $d$-dimensional linear systems: if on
$[t_0, t_0 + d^* T]$ the weights satisfy $\underline{m} M_{ij}(s) \le \widetilde{M}_{ij}(s) \le
\overline{m}$ and $G^* \le G(t_0 + m T)$ for all $m < d^*$, then the state diameter contracts over
$[t_0, t_0 + d^* T]$ by at most `nonlinearRateSharp N dStar T μ mUnder mOver`. -/
theorem firstOrder_period_contraction_of_bounds {N d : ℕ} (hN : 1 ≤ N)
    {T μ mUnder mOver t₀ : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (hmUnder : 0 < mUnder) (hmle : mUnder ≤ mOver) (ht₀ : 0 ≤ t₀)
    {M Mtilde : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M)
    (hMtilde_meas : ∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0)))
    (hx : IsLinearSol Mtilde x)
    {GStar : Digraph (Fin N)} {I : Fin N} (hReach : IsGloballyReachable GStar I)
    (hG : ∀ m : ℕ, m < graphLength GStar I → GStar ≤ connGraph M T μ (t₀ + (m : ℝ) * T))
    (hbnd : ∀ i j, ∀ s ∈ Icc t₀ (t₀ + (graphLength GStar I : ℝ) * T),
      mUnder * M i j s ≤ Mtilde i j s ∧ Mtilde i j s ≤ mOver) :
    stateDiam (x (t₀ + (graphLength GStar I : ℝ) * T)) ≤
      nonlinearRateSharp N (graphLength GStar I) T μ mUnder mOver * stateDiam (x t₀) := by
  have hmOver : 0 < mOver := hmUnder.trans_le hmle
  let dStar : ℕ := graphLength GStar I
  let τ : ℝ := (dStar : ℝ) * T
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  obtain ⟨i₀, j₀, v, hv_le, hv_eq⟩ := exists_proj_eq_stateDiam hN (x (t₀ + τ))
  have hbnd0 : ∀ i j, ∀ s ∈ Icc t₀ (t₀ + τ), 0 ≤ Mtilde i j s ∧ Mtilde i j s ≤ mOver :=
    fun i j s hs ↦ ⟨(mul_nonneg hmUnder.le (hM.nonneg i j (ht₀.trans hs.1))).trans
      (hbnd i j s hs).1, (hbnd i j s hs).2⟩
  have hsol := rescaled_proj_isScalarUnitLinearSol ht₀ hτ hmOver hMtilde_meas hx hbnd0 v
  let T' : ℝ := T * mOver
  let μ' : ℝ := mUnder * μ / mOver
  have hT' : 0 < T' := mul_pos hT hmOver
  have hμ' : 0 < μ' := div_pos (mul_pos hmUnder hμ) hmOver
  have hG_hat : ∀ m : ℕ, m < dStar →
      GStar ≤ connGraph (rescaledWeight Mtilde t₀ τ mOver) T' μ' ((m : ℝ) * T') := by
    intro m hm p q hpq; rw [connGraph_adj]
    have hm1 : (m : ℝ) + 1 ≤ (dStar : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
    have hend_le : (m : ℝ) * T' + T' ≤ τ * mOver := by
      dsimp only [T', τ]
      calc (m : ℝ) * (T * mOver) + T * mOver = ((m : ℝ) + 1) * (T * mOver) := by ring
        _ ≤ (dStar : ℝ) * (T * mOver) := mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ = (dStar : ℝ) * T * mOver := by ring
    have hcongr : ∫ r in ((m : ℝ) * T')..((m : ℝ) * T' + T'),
          rescaledWeight Mtilde t₀ τ mOver p q r =
        ∫ r in ((m : ℝ) * T')..((m : ℝ) * T' + T'),
          (1 / mOver) * Mtilde p q (t₀ + r / mOver) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (by linarith)] at hr; dsimp only [rescaledWeight]
      exact ite_eq_left_iff.mpr fun h ↦ (h (hr.2.trans hend_le)).elim
    have hcov : ∫ r in ((m : ℝ) * T')..((m : ℝ) * T' + T'),
          (1 / mOver) * Mtilde p q (t₀ + r / mOver) =
        ∫ ξ in (t₀ + (m : ℝ) * T)..(t₀ + (m : ℝ) * T + T), Mtilde p q ξ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (f := fun z ↦ Mtilde p q (t₀ + z)) hmOver.ne',
        intervalIntegral.integral_comp_add_left, smul_eq_mul,
        show (m : ℝ) * T' / mOver = (m : ℝ) * T by dsimp only [T']; field_simp [hmOver.ne'],
        show t₀ + ((m : ℝ) * T' + T') / mOver = t₀ + (m : ℝ) * T + T by
          dsimp only [T']; field_simp [hmOver.ne']; ring]
      field_simp [hmOver.ne']
    have hsub_m : Icc (t₀ + (m : ℝ) * T) (t₀ + (m : ℝ) * T + T) ⊆ Icc t₀ (t₀ + τ) := fun ξ hξ ↦ by
      refine ⟨by linarith [hξ.1, mul_nonneg (Nat.cast_nonneg m) hT.le], ?_⟩
      have hmT : (m : ℝ) * T + T ≤ τ := by
        dsimp only [τ]
        calc (m : ℝ) * T + T = ((m : ℝ) + 1) * T := by ring
          _ ≤ (dStar : ℝ) * T := mul_le_mul_of_nonneg_right hm1 hT.le
      linarith [hξ.2]
    have hi_M := (intervalIntegrable_of_isBoundedWeights
      (a := t₀ + (m : ℝ) * T) (b := t₀ + (m : ℝ) * T + T) hM p q
      (by linarith [mul_nonneg (Nat.cast_nonneg m) hT.le]) (by linarith)).1
    have hi_Mt : IntervalIntegrable (Mtilde p q) volume
        (t₀ + (m : ℝ) * T) (t₀ + (m : ℝ) * T + T) := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr ?_
      refine IntegrableOn.of_bound measure_Icc_lt_top
        ((hMtilde_meas p q).mono_set fun _ hs ↦ ht₀.trans (hsub_m hs).1) mOver ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (hbnd0 p q s (hsub_m hs)).1]; exact (hbnd0 p q s (hsub_m hs)).2
    have hmono := intervalIntegral.integral_mono_on
      (a := t₀ + (m : ℝ) * T) (b := t₀ + (m : ℝ) * T + T) (by linarith)
      (hi_M.const_mul mUnder) hi_Mt fun ξ hξ ↦ (hbnd p q ξ (hsub_m hξ)).1
    rw [intervalIntegral.integral_const_mul] at hmono
    have hadj_M := (connGraph_adj M T μ (t₀ + (m : ℝ) * T) p q).mp (hG m hm hpq)
    rw [hcongr, hcov]
    calc μ' = (mUnder / mOver) * μ := by dsimp only [μ']; ring
      _ ≤ (mUnder / mOver) *
            ((1 / T) * ∫ ξ in (t₀ + (m : ℝ) * T)..(t₀ + (m : ℝ) * T + T), M p q ξ) :=
          mul_le_mul_of_nonneg_left hadj_M (by positivity)
      _ = (1 / T') * (mUnder * ∫ ξ in (t₀ + (m : ℝ) * T)..(t₀ + (m : ℝ) * T + T), M p q ξ) := by
          dsimp only [T']; field_simp [hT.ne', hmOver.ne']
      _ ≤ (1 / T') * ∫ ξ in (t₀ + (m : ℝ) * T)..(t₀ + (m : ℝ) * T + T), Mtilde p q ξ :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let α : ℝ := Finset.univ.inf' hne (rescaledProj x t₀ τ mOver v 0)
  let β : ℝ := Finset.univ.sup' hne (rescaledProj x t₀ τ mOver v 0)
  have h1D := scalar_period_contraction_of_bounds hN hT' hμ' hsol (α := α) (β := β)
    (fun k ↦ Finset.inf'_le (rescaledProj x t₀ τ mOver v 0) (Finset.mem_univ k))
    (fun k ↦ Finset.le_sup' (rescaledProj x t₀ τ mOver v 0) (Finset.mem_univ k))
    hReach hG_hat i₀ j₀
  have hdT'_eq : (dStar : ℝ) * T' = τ * mOver := by dsimp only [T', τ]; ring
  have hyL_eq : rescaledProj x t₀ τ mOver v ((dStar : ℝ) * T') i₀ -
      rescaledProj x t₀ τ mOver v ((dStar : ℝ) * T') j₀ = stateDiam (x (t₀ + τ)) := by
    rw [hdT'_eq]; dsimp only [rescaledProj]
    rw [min_self, mul_div_cancel_right₀ τ hmOver.ne', hv_eq]
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' hne (rescaledProj x t₀ τ mOver v 0)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf' hne (rescaledProj x t₀ τ mOver v 0)
  have hy0_diff : β - α ≤ stateDiam (x t₀) := by
    have hL : 0 ≤ τ * mOver := mul_nonneg hτ hmOver.le
    have h1 : β - α = inner ℝ (x t₀ p - x t₀ q) v := by
      dsimp only [β, α]; rw [hp, hq]; dsimp only [rescaledProj]
      rw [min_eq_left hL, zero_div, add_zero, inner_sub_left]
    rw [h1]
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)).trans
      (by rw [mul_one]; exact norm_sub_le_stateDiam (x t₀) p q))
  rw [nonlinearRateSharp_eq_linearRateSharp N dStar T μ mUnder hmOver]
  exact ((le_of_eq hyL_eq.symm).trans (le_abs_self _)).trans
    (h1D.trans (mul_le_mul_of_nonneg_left hy0_diff (linearRateSharp_pos hN dStar hT' hμ').le))

end NonlinearRatesAndLocalProjection

/-! ### Repaired nonlinear and linear exponential convergence and consensus -/

section NonlinearAndLinearMainResults

/-- Linearized trajectory weights and local lower/upper bounds for any `IsFirstOrderSol`. -/
theorem firstOrderSol_effective_linear {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) :
    let Mtilde : Fin N → Fin N → ℝ → ℝ :=
      fun i j t ↦ lam (x t) i * M i j t * phi i j (x t i) (x t j)
    (∀ i j, AEStronglyMeasurable (Mtilde i j) (volume.restrict (Ici 0))) ∧
      IsLinearSol Mtilde x ∧
      ∀ i j, ∀ s ≥ 0,
        lowerInteractionBound lam phi (x 0) * M i j s ≤ Mtilde i j s ∧
          Mtilde i j s ≤ upperInteractionBound lam phi (x 0) := by
  intro Mtilde
  obtain ⟨hx_cont, _⟩ :=
    (isFirstOrderSol_iff_integral hM hW.continuous_lam hW.continuous_phi x).mp hx
  have hx_pi : ContinuousOn x (Ici 0) := continuousOn_pi.mpr hx_cont
  refine ⟨fun i j ↦ ?_, ?_, fun i j s hs ↦ ?_⟩
  · have hcp : ContinuousOn (fun t ↦ lam (x t) i * phi i j (x t i) (x t j)) (Ici 0) :=
      ((hW.continuous_lam i).comp_continuousOn hx_pi).mul
        ((hW.continuous_phi i j).comp_continuousOn ((hx_cont i).prodMk (hx_cont j)))
    refine ((hM.aestronglyMeasurable i j).mul
      (hcp.aestronglyMeasurable measurableSet_Ici)).congr ?_
    filter_upwards with t; simp only [Pi.mul_apply, Mtilde]; ring
  · obtain ⟨hx_ac, hx_deriv⟩ := (isFirstOrderSol_def lam phi M x).mp hx
    rw [isLinearSol_def]; refine ⟨hx_ac, ?_⟩
    filter_upwards [hx_deriv] with t ht i
    refine (ht i).congr_deriv ?_
    rw [firstOrderRHS_def, linearRHS_def, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul]; exact congrArg (· • _) (by dsimp only [Mtilde]; ring)
  · have hbox := hx.mem_initBallBox hM hW hs
    have hlow := lowerInteractionBound_le hW hbox i j
    have hhigh := le_upperInteractionBound hW hbox i j
    have hW_iff := (isNonlinearWeights_iff lam phi).mp hW
    have hprod_nn : 0 ≤ lam (x s) i * phi i j (x s i) (x s j) :=
      mul_nonneg (hW_iff.2.1 i (x s)).le (hW_iff.2.2.2 i j (x s i) (x s j)).le
    have hMt_eq : Mtilde i j s = (lam (x s) i * phi i j (x s i) (x s j)) * M i j s := by
      dsimp only [Mtilde]; ring
    exact ⟨(mul_le_mul_of_nonneg_right hlow (hM.nonneg i j hs)).trans_eq hMt_eq.symm,
      hMt_eq.symm ▸ (mul_le_mul_of_nonneg_left (hM.le_one i j hs) hprod_nn).trans
        (by rw [mul_one]; exact hhigh)⟩

/-- Sharp repaired discrete-time exponential diameter decay at period multiples $n \tau = n d^* T$
for nonlinear first-order cooperative multiagent systems. -/
theorem corollary2_discrete_sharp {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) (n : ℕ) :
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    stateDiam (x ((n : ℝ) * τ)) ≤
      (nonlinearRateSharp N dStar T μ mUnder mOver) ^ n * stateDiam (x 0) := by
  have hN : 1 ≤ N := I.pos
  let mUnder := lowerInteractionBound lam phi (x 0)
  let mOver := upperInteractionBound lam phi (x 0)
  let dStar := graphLength GStar I
  let τ := (dStar : ℝ) * T
  let C := nonlinearRateSharp N dStar T μ mUnder mOver
  have hmUnder : 0 < mUnder := lowerInteractionBound_pos hN hW (x 0)
  have hmle : mUnder ≤ mOver := lowerInteractionBound_le_upperInteractionBound hN hW (x 0)
  obtain ⟨hMt_meas, hMt_sol, hMt_bnd⟩ := firstOrderSol_effective_linear hM hW hx
  change stateDiam (x ((n : ℝ) * τ)) ≤ C ^ n * stateDiam (x 0)
  induction n with
  | zero => simp
  | succ n ih =>
    let t₀ : ℝ := (n : ℝ) * τ
    have ht₀ : 0 ≤ t₀ := by dsimp only [t₀, τ]; positivity
    have hG_step : ∀ m : ℕ, m < dStar → GStar ≤ connGraph M T μ (t₀ + (m : ℝ) * T) := fun m _ ↦ by
      rw [show t₀ + (m : ℝ) * T = ((n * dStar + m : ℕ) : ℝ) * T by
        dsimp only [t₀, τ]; push_cast; ring]
      exact hG (n * dStar + m)
    have hstep := firstOrder_period_contraction_of_bounds hN hT hμ hmUnder hmle ht₀ hM
      hMt_meas hMt_sol hReach hG_step (fun i j s hs ↦ hMt_bnd i j s (ht₀.trans hs.1))
    rw [show t₀ + τ = ((n + 1 : ℕ) : ℝ) * τ by dsimp only [t₀]; push_cast; ring] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih
      (nonlinearRateSharp_pos hN dStar hT hμ hmUnder (hmUnder.trans_le hmle)).le).trans_eq
      (by rw [pow_succ']; ring))

/-- Repaired discrete-time exponential diameter decay at period multiples $n \tau = n d^* T$ for
nonlinear first-order cooperative systems using `nonlinearRateStated`. -/
theorem corollary2_discrete_repaired {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) (n : ℕ) :
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    stateDiam (x ((n : ℝ) * τ)) ≤
      (nonlinearRateStated N dStar T μ mUnder mOver) ^ n * stateDiam (x 0) := by
  have hN : 1 ≤ N := I.pos
  have hmUnder := lowerInteractionBound_pos hN hW (x 0)
  have hmOver := upperInteractionBound_pos hN hW (x 0)
  have hpow := pow_le_pow_left₀
    (nonlinearRateSharp_pos hN (graphLength GStar I) hT hμ hmUnder hmOver).le
    (nonlinearRateSharp_le_nonlinearRateStated hN (graphLength GStar I) hT hμ hmUnder hmOver) n
  exact (corollary2_discrete_sharp hT hμ hM hW hx hReach hG n).trans
    (mul_le_mul_of_nonneg_right hpow (stateDiam_nonneg (x 0)))

/-- Continuous-time `nonlinearEnvelope` bound derived from any discrete-time period contraction for
a nonlinear first-order solution. -/
theorem nonlinear_continuous_of_discrete {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {τ C : ℝ} (hN : 1 ≤ N) (hτ : 0 ≤ τ)
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x)
    (hdisc : ∀ k : ℕ, stateDiam (x ((k : ℝ) * τ)) ≤ C ^ k * stateDiam (x 0))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    let mOver := upperInteractionBound lam phi (x 0)
    stateDiam (x ((n : ℝ) * τ + t)) ≤
      nonlinearEnvelope N mOver τ C t * C ^ n * stateDiam (x 0) := by
  let mOver := upperInteractionBound lam phi (x 0)
  have hmOver : 0 < mOver := upperInteractionBound_pos hN hW (x 0)
  have hnt_nn : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ
  change stateDiam (x ((n : ℝ) * τ + t)) ≤
    nonlinearEnvelope N mOver τ C t * C ^ n * stateDiam (x 0)
  rw [nonlinearEnvelope_def]
  split_ifs with hle
  · rw [one_mul]
    exact (stateDiam_le_of_supportHull_subset
      (hx.supportHull_subset (t := (n : ℝ) * τ) (s := (n : ℝ) * τ + t)
        hM hW hnt_nn (le_add_of_nonneg_right ht.1))).trans (hdisc n)
  · obtain ⟨hMt_meas, hMt_sol, hMt_bnd⟩ := firstOrderSol_effective_linear hM hW hx
    have ht_nn : 0 ≤ (n : ℝ) * τ + t := add_nonneg hnt_nn ht.1
    have ht_le : (n : ℝ) * τ + t ≤ ((n + 1 : ℕ) : ℝ) * τ := by push_cast; linarith [ht.2]
    have hmUnder_nn := (lowerInteractionBound_pos hN hW (x 0)).le
    have hback := linearSol_stateDiam_backward_exp hN ht_nn ht_le hmOver hMt_meas hMt_sol
      (fun i j s hs ↦ ⟨(mul_nonneg hmUnder_nn (hM.nonneg i j (ht_nn.trans hs.1))).trans
        (hMt_bnd i j s (ht_nn.trans hs.1)).1, (hMt_bnd i j s (ht_nn.trans hs.1)).2⟩)
    rw [show ((n + 1 : ℕ) : ℝ) * τ - ((n : ℝ) * τ + t) = τ - t by push_cast; ring] at hback
    exact hback.trans ((mul_le_mul_of_nonneg_left (hdisc (n + 1)) (Real.exp_nonneg _)).trans_eq
      (by rw [pow_succ']; ring))

/-- Sharp repaired continuous-time exponential diameter decay across $[n \tau, (n + 1)\tau]$
($\tau = d^* T$) for nonlinear first-order cooperative systems ($2 \le N$). -/
theorem corollary2_continuous_sharp {N d : ℕ} (hN : 2 ≤ N)
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 ((graphLength GStar I : ℝ) * T)) :
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    let C := nonlinearRateSharp N dStar T μ mUnder mOver
    stateDiam (x ((n : ℝ) * τ + t)) ≤
      nonlinearEnvelope N mOver τ C t * C ^ n * stateDiam (x 0) :=
  nonlinear_continuous_of_discrete (by omega) (by positivity) hM hW hx
    (corollary2_discrete_sharp hT hμ hM hW hx hReach hG) n ht

/-- Repaired continuous-time exponential diameter decay across $[n \tau, (n + 1)\tau]$
($\tau = d^* T$) for nonlinear first-order cooperative systems using `nonlinearRateStated`
($2 \le N$). -/
theorem corollary2_continuous_repaired {N d : ℕ} (hN : 2 ≤ N)
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 ((graphLength GStar I : ℝ) * T)) :
    let mUnder := lowerInteractionBound lam phi (x 0)
    let mOver := upperInteractionBound lam phi (x 0)
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    let C := nonlinearRateStated N dStar T μ mUnder mOver
    stateDiam (x ((n : ℝ) * τ + t)) ≤
      nonlinearEnvelope N mOver τ C t * C ^ n * stateDiam (x 0) :=
  nonlinear_continuous_of_discrete (by omega) (by positivity) hM hW hx
    (corollary2_discrete_repaired hT hμ hM hW hx hReach hG) n ht

/-- Global consensus convergence for nonlinear first-order cooperative systems under recurring
$(T, \mu)$-connectivity with a globally reachable node. -/
theorem corollary2_reachesConsensus {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) :
    ReachesConsensus x := by
  have hN1 : 1 ≤ N := I.pos
  have hsub : ∀ t s, 0 ≤ t → t ≤ s → supportHull (x s) ⊆ supportHull (x t) :=
    fun _ _ ht hts ↦ hx.supportHull_subset hM hW ht hts
  by_cases hN2 : 2 ≤ N
  · exact reachesConsensus_of_stateDiam_geom_decay
      (mul_pos (Nat.cast_pos.mpr (graphLength_pos_of_two_le hN2 hReach)) hT)
      (nonlinearRateStated_lt_one N (graphLength GStar I) hT hμ
        (lowerInteractionBound_pos hN1 hW (x 0)) (upperInteractionBound_pos hN1 hW (x 0)))
      hsub (corollary2_discrete_repaired hT hμ hM hW hx hReach hG)
  · refine reachesConsensus_of_supportHull_antitone hsub ?_
    rw [show (fun t ↦ stateDiam (x t)) = fun _ ↦ 0 from
      funext fun t ↦ stateDiam_eq_zero_of_le_one (by omega) (x t)]
    exact tendsto_const_nhds

/-- Sharp discrete-time exponential diameter decay at period multiples $n \tau = n d^* T$ for
$d$-dimensional linear cooperative systems under recurring $(T, \mu)$-connectivity. -/
theorem main_linear_discrete_sharp {N d : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    {x : ℝ → Fin N → Euc d} {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hx : IsLinearSol M x)
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) (n : ℕ) :
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    stateDiam (x ((n : ℝ) * τ)) ≤ (linearRateSharp N dStar T μ) ^ n * stateDiam (x 0) := by
  have h := corollary2_discrete_sharp hT hμ hM isNonlinearWeights_const_one
    ((isLinearSol_iff_isFirstOrderSol_const_one M x).mp hx) hReach hG n
  simpa only [lowerInteractionBound_const_one I.pos, upperInteractionBound_const_one I.pos,
    nonlinearRateSharp_one_one] using h

/-- Discrete-time exponential diameter decay at period multiples $n \tau = n d^* T$ with the
stated contraction rate `linearRateStated`. -/
theorem main_linear_discrete {N d : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    {x : ℝ → Fin N → Euc d} {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hx : IsLinearSol M x)
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) (n : ℕ) :
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    stateDiam (x ((n : ℝ) * τ)) ≤ (linearRateStated N dStar T μ) ^ n * stateDiam (x 0) := by
  have h := corollary2_discrete_repaired hT hμ hM isNonlinearWeights_const_one
    ((isLinearSol_iff_isFirstOrderSol_const_one M x).mp hx) hReach hG n
  simpa only [lowerInteractionBound_const_one I.pos, upperInteractionBound_const_one I.pos,
    nonlinearRateStated_one_one] using h

/-- Sharp continuous-time exponential diameter decay across $[n \tau, (n + 1)\tau]$ for
$d$-dimensional linear cooperative systems ($2 \le N$). -/
theorem main_linear_continuous_sharp {N d : ℕ} (hN : 2 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hx : IsLinearSol M x)
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 ((graphLength GStar I : ℝ) * T)) :
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    let C := linearRateSharp N dStar T μ
    stateDiam (x ((n : ℝ) * τ + t)) ≤ linearEnvelope N τ C t * C ^ n * stateDiam (x 0) := by
  have h := corollary2_continuous_sharp hN hT hμ hM isNonlinearWeights_const_one
    ((isLinearSol_iff_isFirstOrderSol_const_one M x).mp hx) hReach hG n ht
  simpa only [lowerInteractionBound_const_one I.pos, upperInteractionBound_const_one I.pos,
    nonlinearRateSharp_one_one, nonlinearEnvelope_one] using h

/-- Continuous-time exponential diameter decay across $[n \tau, (n + 1)\tau]$ with the stated
contraction rate `linearRateStated` ($2 \le N$). -/
theorem main_linear_continuous {N d : ℕ} (hN : 2 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hx : IsLinearSol M x)
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 ((graphLength GStar I : ℝ) * T)) :
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    let C := linearRateStated N dStar T μ
    stateDiam (x ((n : ℝ) * τ + t)) ≤ linearEnvelope N τ C t * C ^ n * stateDiam (x 0) := by
  have h := corollary2_continuous_repaired hN hT hμ hM isNonlinearWeights_const_one
    ((isLinearSol_iff_isFirstOrderSol_const_one M x).mp hx) hReach hG n ht
  simpa only [lowerInteractionBound_const_one I.pos, upperInteractionBound_const_one I.pos,
    nonlinearRateStated_one_one, nonlinearEnvelope_one] using h

/-- Global consensus convergence for $d$-dimensional linear cooperative systems under recurring
$(T, \mu)$-connectivity with a globally reachable node. -/
theorem main_linear_reachesConsensus {N d : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    {x : ℝ → Fin N → Euc d} {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M) (hx : IsLinearSol M x)
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) :
    ReachesConsensus x :=
  corollary2_reachesConsensus hT hμ hM isNonlinearWeights_const_one
    ((isLinearSol_iff_isFirstOrderSol_const_one M x).mp hx) hReach hG

/-- Discrete-time exponential diameter decay for `IsFirstOrderSol` with unit weights
$\lambda_i \equiv 1$ and $\phi_{ij} \equiv 1$. -/
theorem main_firstOrder_const_one_discrete {N d : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    {x : ℝ → Fin N → Euc d} {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M)
    (hx : IsFirstOrderSol (fun _ _ ↦ 1) (fun _ _ _ _ ↦ 1) M x)
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) (n : ℕ) :
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    stateDiam (x ((n : ℝ) * τ)) ≤ (linearRateStated N dStar T μ) ^ n * stateDiam (x 0) :=
  main_linear_discrete hT hμ hM ((isLinearSol_iff_isFirstOrderSol_const_one M x).mpr hx) hReach hG n

/-- Continuous-time exponential diameter decay for `IsFirstOrderSol` with unit weights
$\lambda_i \equiv 1$ and $\phi_{ij} \equiv 1$ ($2 \le N$). -/
theorem main_firstOrder_const_one_continuous {N d : ℕ} (hN : 2 ≤ N)
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M)
    (hx : IsFirstOrderSol (fun _ _ ↦ 1) (fun _ _ _ _ ↦ 1) M x)
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 ((graphLength GStar I : ℝ) * T)) :
    let dStar := graphLength GStar I
    let τ := (dStar : ℝ) * T
    let C := linearRateStated N dStar T μ
    stateDiam (x ((n : ℝ) * τ + t)) ≤ linearEnvelope N τ C t * C ^ n * stateDiam (x 0) :=
  main_linear_continuous hN hT hμ hM ((isLinearSol_iff_isFirstOrderSol_const_one M x).mpr hx)
    hReach hG n ht

/-- Global consensus for `IsFirstOrderSol` with unit weights $\lambda_i \equiv 1$ and
$\phi_{ij} \equiv 1$. -/
theorem main_firstOrder_const_one_reachesConsensus {N d : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    {x : ℝ → Fin N → Euc d} {T μ : ℝ} {GStar : Digraph (Fin N)} {I : Fin N}
    (hT : 0 < T) (hμ : 0 < μ) (hM : IsBoundedWeights M)
    (hx : IsFirstOrderSol (fun _ _ ↦ 1) (fun _ _ _ _ ↦ 1) M x)
    (hReach : IsGloballyReachable GStar I)
    (hG : ∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) :
    ReachesConsensus x :=
  main_linear_reachesConsensus hT hμ hM ((isLinearSol_iff_isFirstOrderSol_const_one M x).mpr hx)
    hReach hG

end NonlinearAndLinearMainResults

/-! ### Standing-assumption counterexample and three-agent planar witness -/

section CounterexampleAndWitness

/-- Standing-assumption counterexample to the printed rescaled period $\tau = d^* T / \overline{m}$:
on $N = 2$, $d = 1$ with constant weights $\lambda \equiv 2$, $\phi \equiv 1$
($\underline{m} = \overline{m} = 2$), $T = 1$, $\mu = 1 / 2$, and $1$-periodic connection active on
$(k + 1/2, k + 1)$, every standing hypothesis holds with $d^* = 1$, yet at $n = 1$ and
$\tau_{\mathrm{paper}} = d^* T / \overline{m} = 1 / 2$ the solution remains stationary on
$[0, 1 / 2]$ so its state diameter equals $1$, strictly exceeding
$C^1 \cdot \mathrm{stateDiam}(x(0))$. -/
theorem corollary2_paper_tau_counterexample :
    ∃ (lam : (Fin 2 → Euc 1) → Fin 2 → ℝ)
      (phi : Fin 2 → Fin 2 → Euc 1 → Euc 1 → ℝ)
      (M : Fin 2 → Fin 2 → ℝ → ℝ) (GStar : Digraph (Fin 2)) (I : Fin 2)
      (x : ℝ → Fin 2 → Euc 1),
      let T : ℝ := 1
      let μ : ℝ := 1 / 2
      let dStar : ℕ := graphLength GStar I
      let mUnder : ℝ := lowerInteractionBound lam phi (x 0)
      let mOver : ℝ := upperInteractionBound lam phi (x 0)
      let τ_paper : ℝ := (dStar : ℝ) * T / mOver
      IsBoundedWeights M ∧ IsNonlinearWeights lam phi ∧ IsFirstOrderSol lam phi M x ∧
        IsGloballyReachable GStar I ∧ (∀ k : ℕ, GStar ≤ connGraph M T μ ((k : ℝ) * T)) ∧
        dStar = 1 ∧ mUnder = 2 ∧ mOver = 2 ∧ τ_paper = 1 / 2 ∧
        stateDiam (x 0) = 1 ∧ stateDiam (x ((1 : ℝ) * τ_paper)) = 1 ∧
        (nonlinearRateStated 2 dStar T μ mUnder mOver) ^ 1 * stateDiam (x 0) <
          stateDiam (x ((1 : ℝ) * τ_paper)) := by
  let lam : (Fin 2 → Euc 1) → Fin 2 → ℝ := fun _ _ ↦ 2
  let phi : Fin 2 → Fin 2 → Euc 1 → Euc 1 → ℝ := fun _ _ _ _ ↦ 1
  let M : Fin 2 → Fin 2 → ℝ → ℝ := fun i j s ↦
    if (i = 0 ∧ j = 1) ∧ (1 / 2 : ℝ) < Int.fract s then 1 else 0
  let GStar : Digraph (Fin 2) := { Adj := fun i j ↦ i = 0 ∧ j = 1 }
  let I : Fin 2 := 1
  let x₀ : Fin 2 → Euc 1 := fun i ↦ if i = 0 then 0 else EuclideanSpace.single 0 1
  have hM : IsBoundedWeights M := by
    rw [isBoundedWeights_iff]; intro i j; refine ⟨?_, fun _ _ ↦ ?_⟩
    · have hm : Measurable (M i j) := Measurable.ite
        ((MeasurableSet.const (i = 0 ∧ j = 1)).inter (measurable_fract measurableSet_Ioi))
        measurable_const measurable_const
      exact hm.aestronglyMeasurable
    · dsimp only [M]; split_ifs <;> simp
  have hW : IsNonlinearWeights lam phi := by
    rw [isNonlinearWeights_iff]
    exact ⟨fun _ ↦ ⟨0, LipschitzWith.const 2⟩, fun _ _ ↦ by norm_num,
      fun _ _ ↦ ⟨0, LipschitzWith.const 1⟩, fun _ _ _ _ ↦ zero_lt_one⟩
  obtain ⟨x, hx_sol, hx0, _⟩ := existsUnique_firstOrderSol hM hW x₀
  have hReach : IsGloballyReachable GStar I := by
    rw [isGloballyReachable_iff]; intro i; fin_cases i
    · exact ReflTransGen.single ⟨rfl, rfl⟩
    · exact ReflTransGen.refl
  have hdStar : graphLength GStar I = 1 := by
    have hpos := graphLength_pos_of_two_le (by decide : 2 ≤ 2) hReach
    have hle := graphLength_le_sub_one hReach
    omega
  have hG : ∀ k : ℕ, GStar ≤ connGraph M 1 (1 / 2) ((k : ℝ) * 1) := by
    intro k i j hij; rcases hij with ⟨rfl, rfl⟩
    rw [connGraph_adj, mul_one, one_div_one, one_mul]
    have hshift : (∫ s in (k : ℝ)..((k : ℝ) + 1), M 0 1 s) = ∫ u in (0 : ℝ)..1, M 0 1 u := by
      have h1 := intervalIntegral.integral_comp_add_left (M 0 1) (k : ℝ) (a := 0) (b := 1)
      rw [add_zero] at h1; rw [← h1]
      exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [M]; rw [Int.fract_natCast_add]
    rw [hshift, intervalIntegral.integral_of_le zero_le_one]
    have hint_Ioc : IntegrableOn (M 0 1) (Ioc 0 1) :=
      (integrableOn_of_isBoundedWeights hM 0 1 le_rfl (b := 1)).mono_set Ioc_subset_Icc_self
    have hsub_set : Ioo (1 / 2 : ℝ) 1 ⊆ Ioc 0 1 := fun u hu ↦ ⟨by linarith [hu.1], hu.2.le⟩
    have hmono := setIntegral_mono_set hint_Ioc
      (ae_of_all _ fun u ↦ by dsimp only [M]; split_ifs <;> norm_num) hsub_set.eventuallySubset
    have h_on_Ioo : ∫ u in Ioo (1 / 2 : ℝ) 1, M 0 1 u = 1 / 2 := by
      have heq : EqOn (M 0 1) (fun _ ↦ (1 : ℝ)) (Ioo (1 / 2 : ℝ) 1) := fun u hu ↦ by
        have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith [hu.1], hu.2⟩
        dsimp only [M]; rw [hfr]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨⟨rfl, rfl⟩, hu.1⟩).elim
      rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    linarith
  have hmUnder : lowerInteractionBound lam phi (x 0) = 2 := by
    have hne : ((univ : Set (Fin 2)) ×ˢ (univ : Set (Fin 2)) ×ˢ initBallBox (x 0)).Nonempty :=
      ⟨(0, 0, x 0), trivial, trivial, self_mem_initBallBox (x 0)⟩
    rw [lowerInteractionBound_def]; dsimp only [lam, phi]; simp [hne.image_const]
  have hmOver : upperInteractionBound lam phi (x 0) = 2 := by
    have hne : ((univ : Set (Fin 2)) ×ˢ (univ : Set (Fin 2)) ×ˢ initBallBox (x 0)).Nonempty :=
      ⟨(0, 0, x 0), trivial, trivial, self_mem_initBallBox (x 0)⟩
    rw [upperInteractionBound_def]; dsimp only [lam, phi]; simp [hne.image_const]
  have hsingle_norm : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : Euc 1)‖ = 1 := by simp
  have hdiam0 : stateDiam x₀ = 1 := by
    refine le_antisymm ((stateDiam_le_iff (by decide) x₀ 1).mpr fun i j ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> simp [x₀, norm_neg, hsingle_norm]
    · simpa [x₀, hsingle_norm] using norm_sub_le_stateDiam x₀ 1 0
  have hx_half : x (1 / 2) = x₀ := by
    obtain ⟨_, hx_int⟩ :=
      (isFirstOrderSol_iff_integral hM hW.continuous_lam hW.continuous_phi x).mp hx_sol
    funext i; rw [hx_int (1 / 2) (by norm_num) i, hx0]
    have heq : ∀ s ∈ uIcc (0 : ℝ) (1 / 2), firstOrderRHS lam phi M s (x s) i = 0 := fun s hs ↦ by
      rw [uIcc_of_le (by norm_num)] at hs
      have hfr : Int.fract s = s := Int.fract_eq_self.mpr ⟨hs.1, by linarith [hs.2]⟩
      rw [firstOrderRHS_def]
      have hM0 : ∀ j : Fin 2, M i j s = 0 := fun j ↦ by
        dsimp only [M]; rw [hfr]
        exact ite_eq_right_iff.mpr fun ⟨_, hgt⟩ ↦ (not_lt_of_ge hs.2 hgt).elim
      simp [hM0]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero, add_zero]
  have htau : (1 : ℝ) * ((graphLength GStar I : ℝ) * 1 / upperInteractionBound lam phi (x 0)) =
      1 / 2 := by rw [hdStar, hmOver]; norm_num
  refine ⟨lam, phi, M, GStar, I, x, hM, hW, hx_sol, hReach, hG, hdStar, hmUnder, hmOver,
    by rw [hdStar, hmOver]; norm_num, by rw [hx0, hdiam0], by rw [htau, hx_half, hdiam0], ?_⟩
  rw [htau, hx_half, hdStar, hmUnder, hmOver, hx0, hdiam0, pow_one, mul_one]
  exact nonlinearRateStated_lt_one 2 1 zero_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- Non-degenerate three-agent planar multiagent witness ($N = 3$, $d = 2$) with sparse directed
path connectivity $0 \to 1 \to 2$ ($M_{02} \equiv 0$, $d^* = 2$), non-collinear initial data in
$\mathbb{R}^2$, and non-constant state-dependent Lipschitz weights simultaneously inhabiting all
hypotheses and conclusions of the linear and repaired nonlinear convergence theorems. -/
theorem exists_three_agent_planar_lack_of_connection_witness :
    ∃ (lam : (Fin 3 → Euc 2) → Fin 3 → ℝ)
      (phi : Fin 3 → Fin 3 → Euc 2 → Euc 2 → ℝ)
      (M : Fin 3 → Fin 3 → ℝ → ℝ) (GStar : Digraph (Fin 3)) (I : Fin 3)
      (x_lin x_nl : ℝ → Fin 3 → Euc 2),
      IsBoundedWeights M ∧ M 0 2 = (fun _ ↦ 0) ∧ IsNonlinearWeights lam phi ∧
        IsLinearSol M x_lin ∧ IsFirstOrderSol lam phi M x_nl ∧
        IsGloballyReachable GStar I ∧ (∀ k : ℕ, GStar ≤ connGraph M 1 1 ((k : ℝ) * 1)) ∧
        graphLength GStar I = 2 ∧ 0 < stateDiam (x_lin 0) ∧ 0 < stateDiam (x_nl 0) ∧
        lowerInteractionBound lam phi (x_nl 0) < upperInteractionBound lam phi (x_nl 0) ∧
        ReachesConsensus x_lin ∧ ReachesConsensus x_nl := by
  let lam : (Fin 3 → Euc 2) → Fin 3 → ℝ := fun z i ↦ 1 + ‖z i‖
  let phi : Fin 3 → Fin 3 → Euc 2 → Euc 2 → ℝ := fun _ _ u v ↦ 1 + ‖u - v‖
  let M : Fin 3 → Fin 3 → ℝ → ℝ := fun i j _ ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
  let GStar : Digraph (Fin 3) := { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) }
  let I : Fin 3 := 2
  let x₀ : Fin 3 → Euc 2 := fun i ↦
    if i = 0 then 0 else if i = 1 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  have hM : IsBoundedWeights M := by
    rw [isBoundedWeights_iff]; intro i j; refine ⟨aestronglyMeasurable_const, fun _ _ ↦ ?_⟩
    dsimp only [M]; split_ifs <;> simp
  have hM02 : M 0 2 = fun _ ↦ 0 := by ext t; simp [M]
  have hW : IsNonlinearWeights lam phi := by
    rw [isNonlinearWeights_iff]
    refine ⟨fun i ↦ ⟨1, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩,
      fun i z ↦ by dsimp only [lam]; positivity,
      fun _ _ ↦ ⟨2, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩,
      fun _ _ u v ↦ by dsimp only [phi]; positivity⟩
    · rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; dsimp only [lam]
      rw [show |1 + ‖z₁ i‖ - (1 + ‖z₂ i‖)| = |‖z₁ i‖ - ‖z₂ i‖| by ring_nf]
      exact (abs_norm_sub_norm_le (z₁ i) (z₂ i)).trans (norm_le_pi_norm (z₁ - z₂) i)
    · rw [Real.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
      dsimp only [phi]
      rw [show |1 + ‖p₁.1 - p₁.2‖ - (1 + ‖p₂.1 - p₂.2‖)| =
        |‖p₁.1 - p₁.2‖ - ‖p₂.1 - p₂.2‖| by ring_nf]
      have h2 : (p₁.1 - p₁.2) - (p₂.1 - p₂.2) = (p₁.1 - p₂.1) - (p₁.2 - p₂.2) := by abel
      exact (abs_norm_sub_norm_le _ _).trans ((h2 ▸ norm_sub_le (p₁.1 - p₂.1) (p₁.2 - p₂.2)).trans
        (by linarith [le_max_left ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖,
          le_max_right ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖]))
  obtain ⟨x_lin_fo, hx_lin_fo, hx_lin0, _⟩ :=
    existsUnique_firstOrderSol hM isNonlinearWeights_const_one x₀
  have hx_lin : IsLinearSol M x_lin_fo :=
    (isLinearSol_iff_isFirstOrderSol_const_one M x_lin_fo).mpr hx_lin_fo
  obtain ⟨x_nl, hx_nl, hx_nl0, _⟩ := existsUnique_firstOrderSol hM hW x₀
  have hReach : IsGloballyReachable GStar I := by
    rw [isGloballyReachable_iff]; intro i; fin_cases i
    · exact ReflTransGen.head (b := (1 : Fin 3)) (Or.inl ⟨rfl, rfl⟩)
        (ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
    · exact ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
    · exact ReflTransGen.refl
  have hG : ∀ k : ℕ, GStar ≤ connGraph M 1 1 ((k : ℝ) * 1) := by
    intro k i j hij; rw [connGraph_adj]
    have hM1 : M i j = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by
      dsimp only [M]; exact ite_eq_left_iff.mpr fun h ↦ (h hij).elim
    rw [hM1]; simp [intervalIntegral.integral_const]
  have hdStar : graphLength GStar I = 2 := by
    have hle : graphLength GStar I ≤ 2 := graphLength_le_sub_one hReach
    obtain ⟨k, seq, hseq0, hseqlast, hk, _, hadj⟩ :=
      exists_path_of_isGloballyReachable hReach (0 : Fin 3)
    have hk2 : 2 ≤ k := by
      by_contra hlt; interval_cases k
      · exact absurd (congrArg Fin.val (hseq0.symm.trans hseqlast)) (by decide)
      · have hadj0 : GStar.Adj (seq 0) (seq 1) := hadj 0
        rw [hseq0, show seq 1 = I from hseqlast] at hadj0
        rcases hadj0 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd (congrArg Fin.val h) (by decide)
    have hge : 2 ≤ graphLength GStar I :=
      hk2.trans (hk ▸ nodeDist_def GStar 0 I ▸ nodeDist_le_graphLength GStar I 0)
    omega
  have hdiam_pos : 0 < stateDiam x₀ := by
    have h10 : ‖x₀ 1 - x₀ 0‖ = 1 := by
      have hs : x₀ 1 - x₀ 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by dsimp only [x₀]; simp
      rw [hs]; simp
    exact zero_lt_one.trans_le (h10 ▸ norm_sub_le_stateDiam x₀ 1 0)
  have hm_strict : lowerInteractionBound lam phi (x_nl 0) <
      upperInteractionBound lam phi (x_nl 0) := by
    rw [hx_nl0]
    have h0_mem : (0 : Fin 3 → Euc 2) ∈ initBallBox x₀ := fun _ ↦ by simp [maxInitNorm_nonneg]
    have hlow_le : lowerInteractionBound lam phi x₀ ≤ 1 := by
      simpa [lam, phi] using lowerInteractionBound_le hW h0_mem 0 0
    have h2_le : 2 ≤ upperInteractionBound lam phi x₀ := by
      have h := le_upperInteractionBound hW (self_mem_initBallBox x₀) 1 1
      have hx1_norm : ‖x₀ 1‖ = 1 := by
        have hs : x₀ 1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by dsimp only [x₀]; simp
        rw [hs]; simp
      dsimp only [lam, phi] at h
      rw [hx1_norm, sub_self, norm_zero, add_zero, mul_one] at h; linarith
    linarith
  exact ⟨lam, phi, M, GStar, I, x_lin_fo, x_nl, hM, hM02, hW, hx_lin, hx_nl, hReach, hG, hdStar,
    hx_lin0.symm ▸ hdiam_pos, hx_nl0.symm ▸ hdiam_pos, hm_strict,
    main_linear_reachesConsensus zero_lt_one zero_lt_one hM hx_lin hReach hG,
    corollary2_reachesConsensus zero_lt_one zero_lt_one hM hW hx_nl hReach hG⟩

end CounterexampleAndWitness

end Papers.arxiv_2510_11334
