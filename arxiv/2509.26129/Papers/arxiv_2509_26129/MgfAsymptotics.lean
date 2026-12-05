module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "A note on the
   distribution of the sum of lengths of the initial longest increasing sequences in cycles of
   random permutations", arXiv:2509.26129, https://arxiv.org/abs/2509.26129. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26129.PermMeasure
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Moment Generating Function Substitution and Asymptotic Expansions

This module defines the moment generating function `mgfStandardizedSumCycleIlis` of the
standardized sum of cycle ILIS lengths under the uniform permutation measure, introduces the
exponential substitution `expSubst`, proves its eventual inclusion into arbitrary neighborhoods
`(1 - δ, 1 + δ)` uniformly on compact `t`-intervals, and establishes the asymptotic expansions of
`y - 1`, `e ^ y`, `(y - 1) e ^ y`, `Γ(1 + (y - 1) e ^ y)`, and `n ^ ((y - 1) e ^ y)` as `n → ∞`.

## Main declarations

- `Papers.arxiv_2509_26129.mgfStandardizedSumCycleIlis`,
  `Papers.arxiv_2509_26129.mgfStandardizedSumCycleIlis_eq`,
  `Papers.arxiv_2509_26129.mgfStandardizedSumCycleIlis_eq_mul_expectation_expSubst`
- `Papers.arxiv_2509_26129.expSubst`,
  `Papers.arxiv_2509_26129.integral_exp_div_eq_expectation_expSubst_pow`,
  `Papers.arxiv_2509_26129.eventually_expSubst_mem_Ioo`
- `Papers.arxiv_2509_26129.isBigO_expSubst_sub_one`,
  `Papers.arxiv_2509_26129.isBigO_exp_expSubst`,
  `Papers.arxiv_2509_26129.isBigO_expSubst_sub_one_mul_exp`,
  `Papers.arxiv_2509_26129.isBigO_expSubst_sub_one_mul_exp_rough`,
  `Papers.arxiv_2509_26129.tendsto_expSubst_sub_one_mul_exp`
- `Papers.arxiv_2509_26129.isBigO_gamma_one_add_expSubst_sub_one_mul_exp`,
  `Papers.arxiv_2509_26129.tendsto_gamma_one_add_expSubst_sub_one_mul_exp`
- `Papers.arxiv_2509_26129.rpow_natCast_expSubst_eq_exp`,
  `Papers.arxiv_2509_26129.isBigO_exponent_natCast_rpow`,
  `Papers.arxiv_2509_26129.tendsto_exp_neg_mul_rpow_natCast_expSubst`

## Source correspondence

Section 2 of `IIS_rand_perm.tex` (`arXiv:2509.26129v1`):
- Moment generating function `\label{mgf}` and exponential substitution `\label{subst}`.
- Eventual neighborhood inclusion into `(1 - δ, 1 + δ)` for `|t| ≤ t₀`.
- Asymptotic expansions `\label{yone}`, and
  `\label{n}` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped MeasureTheory Asymptotics Topology

namespace Papers.arxiv_2509_26129

/-! ### Moment generating function and exponential substitution -/

section MgfAndSubstitution

private theorem log_natCast_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast hn)

/-- Positivity of the standardization denominator $\sqrt{3 e \log n}$ for $n \ge 2$. -/
theorem pos_sqrt_three_mul_exp_one_mul_log {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) := by
  have hlog : 0 < Real.log (n : ℝ) := log_natCast_pos hn
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  exact Real.sqrt_pos.mpr (by positivity)

private theorem exp_one_mul_log_div_sqrt {n : ℕ} (hn : 2 ≤ n) :
    Real.exp 1 * Real.log (n : ℝ) / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) =
      Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3) := by
  have hlog : 0 < Real.log (n : ℝ) := log_natCast_pos hn
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hden := pos_sqrt_three_mul_exp_one_mul_log hn
  rw [div_eq_iff hden.ne', ← Real.sqrt_mul (by positivity)]
  have hprod : Real.exp 1 * Real.log (n : ℝ) / 3 * (3 * Real.exp 1 * Real.log (n : ℝ)) =
      (Real.exp 1 * Real.log (n : ℝ)) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (by positivity)]

/-- Moment generating function $M_n(t) := \mathbb{E}[e^{t s_n'}]$ of the standardized sum of cycle
ILIS lengths under the uniform measure on `Equiv.Perm (Fin n)`. -/
noncomputable def mgfStandardizedSumCycleIlis (n : ℕ) (t : ℝ) : ℝ :=
  ∫ σ, Real.exp (t * standardizedSumCycleIlis n σ) ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤)

/-- Definitional unfolding of `mgfStandardizedSumCycleIlis`. -/
theorem mgfStandardizedSumCycleIlis_def (n : ℕ) (t : ℝ) :
    mgfStandardizedSumCycleIlis n t =
      ∫ σ, Real.exp (t * standardizedSumCycleIlis n σ)
        ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) := by rfl

/-- Factorization of $M_n(t)$ into the deterministic shift factor
$e^{-t \sqrt{(e \log n) / 3}}$ times $\mathbb{E}[e^{t s_n / \sqrt{3 e \log n}}]$ for $n \ge 2$. -/
theorem mgfStandardizedSumCycleIlis_eq {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    mgfStandardizedSumCycleIlis n t =
      Real.exp (-t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3)) *
        ∫ σ, Real.exp (t * (sumCycleIlis σ : ℝ) /
          Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)))
            ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) := by
  rw [mgfStandardizedSumCycleIlis_def, ← MeasureTheory.integral_const_mul]
  congr 1; ext σ
  rw [standardizedSumCycleIlis_def, ← Real.exp_add]
  congr 1
  have hdiv : t * (((sumCycleIlis σ : ℝ) - Real.exp 1 * Real.log (n : ℝ)) /
      Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ))) =
    -t * (Real.exp 1 * Real.log (n : ℝ) / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ))) +
      t * (sumCycleIlis σ : ℝ) / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) := by ring
  rw [hdiv, exp_one_mul_log_div_sqrt hn]

/-- Exponential substitution $y = e^{t / \sqrt{3 e \log n}}$ relating the moment generating
function of $s_n'$ to the probability generating function $\mathbb{E}[y^{s_n}]$. -/
noncomputable def expSubst (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (t / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)))

/-- Definitional unfolding of `expSubst`. -/
theorem expSubst_def (n : ℕ) (t : ℝ) :
    expSubst n t = Real.exp (t / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ))) := by rfl

/-- Strict positivity of `expSubst n t`. -/
theorem expSubst_pos (n : ℕ) (t : ℝ) : 0 < expSubst n t := Real.exp_pos _

/-- Rewriting $\mathbb{E}[e^{t s_n / \sqrt{3 e \log n}}]$ as the generating-function expectation
$\mathbb{E}[y^{s_n}]$ with $y = \mathrm{expSubst}(n, t)$. -/
theorem integral_exp_div_eq_expectation_expSubst_pow (n : ℕ) (t : ℝ) :
    ∫ σ, Real.exp (t * (sumCycleIlis σ : ℝ) /
      Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)))
        ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) =
      ∫ σ, (expSubst n t) ^ sumCycleIlis σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) := by
  congr 1; ext σ; rw [expSubst_def, ← Real.exp_nat_mul]; congr 1; ring

/-- Expression of $M_n(t)$ for $n \ge 2$ in terms of $\mathbb{E}[y^{s_n}]$ under the substitution
$y = \mathrm{expSubst}(n, t)$. -/
theorem mgfStandardizedSumCycleIlis_eq_mul_expectation_expSubst {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    mgfStandardizedSumCycleIlis n t =
      Real.exp (-t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3)) *
        ∫ σ, (expSubst n t) ^ sumCycleIlis σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) := by
  rw [mgfStandardizedSumCycleIlis_eq hn t, integral_exp_div_eq_expectation_expSubst_pow]

private theorem tendsto_log_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Uniformly on $|t| \le t_0$, the substituted variable $y = \mathrm{expSubst}(n, t)$ eventually
lies in $(1 - \delta, 1 + \delta)$ as $n \to \infty$. -/
theorem eventually_expSubst_mem_Ioo {t₀ δ : ℝ} (ht₀ : 0 < t₀) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℝ, |t| ≤ t₀ →
      expSubst n t ∈ Set.Ioo (1 - δ) (1 + δ) := by
  let c : ℝ := min (δ / 2) (1 / 2)
  have hc_pos : 0 < c := lt_min (half_pos hδ) (by norm_num)
  have hc_lt : c < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have h1c_pos : 0 < 1 + c := by linarith
  let η : ℝ := Real.log (1 + c)
  have hη_pos : 0 < η := Real.log_pos (by linarith)
  have hexp_hi : Real.exp η < 1 + δ := by rw [Real.exp_log h1c_pos]; linarith
  have hexp_lo : 1 - δ < Real.exp (-η) := by
    rw [Real.exp_neg, Real.exp_log h1c_pos]
    have hmul : (1 - c) * (1 + c) < 1 := by nlinarith
    have hlt_inv : 1 - c < (1 + c)⁻¹ := by
      rw [← one_div]
      exact (lt_div_iff₀ h1c_pos).mpr hmul
    linarith
  have hmul_top : Filter.Tendsto (fun n : ℕ ↦ 3 * Real.exp 1 * Real.log (n : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_log_natCast_atTop
  filter_upwards [Filter.eventually_ge_atTop 2,
    hmul_top.eventually_ge_atTop ((t₀ / η) ^ 2)] with n hn hsq t ht
  have hden : 0 < Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) :=
    pos_sqrt_three_mul_exp_one_mul_log hn
  have hle_sqrt : t₀ / η ≤ Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) :=
    (Real.le_sqrt (div_nonneg ht₀.le hη_pos.le) (by positivity)).mpr hsq
  have hu_le : t₀ / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) ≤ η := by
    rw [div_le_iff₀ hden]
    linarith [(div_le_iff₀ hη_pos).mp hle_sqrt]
  rcases abs_le.mp ht with ⟨ht_lo, ht_hi⟩
  have hdiv_lo : -η ≤ t / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) := by
    have h1 : -(t₀ / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ))) ≤
        t / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right ht_lo hden.le
    linarith
  have hdiv_hi : t / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) ≤ η :=
    (div_le_div_of_nonneg_right ht_hi hden.le).trans hu_le
  rw [expSubst_def]
  exact ⟨lt_of_lt_of_le hexp_lo (Real.exp_le_exp.mpr hdiv_lo),
    lt_of_le_of_lt (Real.exp_le_exp.mpr hdiv_hi) hexp_hi⟩

end MgfAndSubstitution

/-! ### Asymptotic expansions under the exponential substitution -/

section AsymptoticExpansions

private noncomputable def argSubst (n : ℕ) (t : ℝ) : ℝ :=
  t / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ))

private theorem tendsto_log_rpow_neg_half :
    Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) Filter.atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp tendsto_log_natCast_atTop

private theorem isBigO_log_rpow_of_le {p q : ℝ} (hpq : p ≤ q) :
    (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ p) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ q) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop 1] with n hn
  have hpos : 0 ≤ Real.log (n : ℝ) := by linarith
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos p),
    Real.norm_of_nonneg (Real.rpow_nonneg hpos q)]
  exact Real.rpow_le_rpow_of_exponent_le hn hpq

private theorem isBigO_mul_log_rpow {f g : ℕ → ℝ} {p q r : ℝ}
    (hf : f =O[Filter.atTop] fun n ↦ (Real.log (n : ℝ)) ^ p)
    (hg : g =O[Filter.atTop] fun n ↦ (Real.log (n : ℝ)) ^ q) (hpqr : p + q ≤ r) :
    (fun n ↦ f n * g n) =O[Filter.atTop] fun n ↦ (Real.log (n : ℝ)) ^ r := by
  have heq : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ p * (Real.log (n : ℝ)) ^ q) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (p + q) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact (Real.rpow_add (log_natCast_pos hn) p q).symm
  exact ((hf.mul hg).trans_eventuallyEq heq).trans (isBigO_log_rpow_of_le hpqr)

private theorem isBigO_const_div_log (a b : ℝ) {r : ℝ} (hr : (-1 : ℝ) ≤ r) :
    (fun n : ℕ ↦ a / (b * Real.log (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ r) := by
  have heq : (fun n : ℕ ↦ a / (b * Real.log (n : ℝ))) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ (a / b) * (Real.log (n : ℝ)) ^ (-1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n _
    rw [Real.rpow_neg_one, div_mul_eq_div_div, div_eq_mul_inv]
  exact heq.isBigO.trans ((isBigO_log_rpow_of_le hr).const_mul_left (a / b))

private theorem isBigO_argSubst (t : ℝ) :
    (fun n : ℕ ↦ argSubst n t) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have heq : (fun n : ℕ ↦ argSubst n t) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ (t / Real.sqrt (3 * Real.exp 1)) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (n : ℝ) := log_natCast_pos hn
    rw [argSubst, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (Real.log (n : ℝ)),
      Real.rpow_neg hlog.le, div_mul_eq_div_div, div_eq_mul_inv]
  exact heq.isBigO.trans ((Asymptotics.isBigO_refl _ Filter.atTop).const_mul_left _)

private theorem argSubst_sq_eq {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    (argSubst n t) ^ 2 = t ^ 2 / (3 * Real.exp 1 * Real.log (n : ℝ)) := by
  have hlog : 0 < Real.log (n : ℝ) := log_natCast_pos hn
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  rw [argSubst, div_pow, Real.sq_sqrt (by positivity)]

private theorem isBigO_exp_comp_sub_quadratic {g : ℕ → ℝ}
    (hg : g =O[Filter.atTop] fun n ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) :
    (fun n ↦ Real.exp (g n) - (1 + g n + (g n) ^ 2 / 2)) =O[Filter.atTop]
      fun n ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) := by
  have hexp_real : (fun x : ℝ ↦ Real.exp x - (1 + x + x ^ 2 / 2)) =O[𝓝 (0 : ℝ)]
      (fun x : ℝ ↦ ‖x‖ ^ 3) := by
    refine (NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℝ) (A := ℝ)).congr' ?_
      Filter.EventuallyEq.rfl
    filter_upwards with x; rw [Real.exp_eq_exp_ℝ, smul_eq_mul]; ring
  have hcomp := hexp_real.comp_tendsto (hg.trans_tendsto tendsto_log_rpow_neg_half)
  have hrpow3 : (fun n : ℕ ↦ ((Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) ^ 3) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul (log_natCast_pos hn).le]; norm_num
  exact hcomp.trans ((hg.norm_left.pow 3).trans_eventuallyEq hrpow3)

/-- Second-order asymptotic expansion of $y - 1 = \mathrm{expSubst}(n, t) - 1$ with
$O((\log n)^{-3/2})$ remainder. -/
theorem isBigO_expSubst_sub_one (t : ℝ) :
    (fun n : ℕ ↦ expSubst n t - 1 -
      (t / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) +
        t ^ 2 / (6 * Real.exp 1 * Real.log (n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
  refine (isBigO_exp_comp_sub_quadratic (isBigO_argSubst t)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [expSubst_def]
  change Real.exp (argSubst n t) - (1 + argSubst n t + (argSubst n t) ^ 2 / 2) =
    Real.exp (argSubst n t) - 1 - (argSubst n t + t ^ 2 / (6 * Real.exp 1 * Real.log (n : ℝ)))
  rw [argSubst_sq_eq hn t]; ring

private theorem isBigO_expSubst_sub_one_rough (t : ℝ) :
    (fun n : ℕ ↦ expSubst n t - 1) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have hrem := (isBigO_expSubst_sub_one t).trans
    (isBigO_log_rpow_of_le (q := -(1 / 2 : ℝ)) (by norm_num))
  have hsq := isBigO_const_div_log (t ^ 2) (6 * Real.exp 1) (r := -(1 / 2 : ℝ)) (by norm_num)
  refine (hrem.add ((isBigO_argSubst t).add hsq)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with n; dsimp [argSubst]; ring

private theorem isBigO_expSubst_sub_one_sub_argSubst (t : ℝ) :
    (fun n : ℕ ↦ expSubst n t - 1 - argSubst n t) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-1 : ℝ)) := by
  have hrem := (isBigO_expSubst_sub_one t).trans
    (isBigO_log_rpow_of_le (q := (-1 : ℝ)) (by norm_num))
  have hsq := isBigO_const_div_log (t ^ 2) (6 * Real.exp 1) (r := (-1 : ℝ)) (by norm_num)
  refine (hrem.add hsq).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with n; dsimp [argSubst]; ring

/-- Second-order asymptotic expansion of $e^y = \exp(\mathrm{expSubst}(n, t))$ with
$O((\log n)^{-3/2})$ remainder. -/
theorem isBigO_exp_expSubst (t : ℝ) :
    (fun n : ℕ ↦ Real.exp (expSubst n t) -
      Real.exp 1 * (1 + t / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) +
        t ^ 2 / (3 * Real.exp 1 * Real.log (n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
  let w : ℕ → ℝ := fun n ↦ expSubst n t - 1
  have hw_quad := isBigO_exp_comp_sub_quadratic (isBigO_expSubst_sub_one_rough t)
  have hyone : (fun n : ℕ ↦ w n - (argSubst n t + (argSubst n t) ^ 2 / 2)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
    refine (isBigO_expSubst_sub_one t).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hsq := argSubst_sq_eq hn t
    dsimp [w, argSubst] at hsq ⊢; rw [hsq]; ring
  have hdiff_prod : (fun n : ℕ ↦ ((w n - argSubst n t) * (w n + argSubst n t)) / 2)
      =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
    have hmul := isBigO_mul_log_rpow (isBigO_expSubst_sub_one_sub_argSubst t)
      ((isBigO_expSubst_sub_one_rough t).add (isBigO_argSubst t))
      (r := -(3 / 2 : ℝ)) (by norm_num)
    refine (hmul.const_mul_left (1 / 2 : ℝ)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with n; dsimp [w]; ring
  refine ((hw_quad.add (hyone.add hdiff_prod)).const_mul_left (Real.exp 1)).congr' ?_
    Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hsq := argSubst_sq_eq hn t
  have hexp : Real.exp (expSubst n t) = Real.exp 1 * Real.exp (w n) := by
    rw [← Real.exp_add]; congr 1; dsimp [w]; ring
  dsimp [w] at hexp ⊢; rw [hexp]
  change Real.exp 1 *
      (Real.exp (expSubst n t - 1) - (1 + (expSubst n t - 1) + (expSubst n t - 1) ^ 2 / 2) +
        (expSubst n t - 1 - (argSubst n t + (argSubst n t) ^ 2 / 2) +
          (expSubst n t - 1 - argSubst n t) * (expSubst n t - 1 + argSubst n t) / 2)) =
    Real.exp 1 * Real.exp (expSubst n t - 1) -
      Real.exp 1 * (1 + argSubst n t + t ^ 2 / (3 * Real.exp 1 * Real.log (n : ℝ)))
  rw [← hsq]; ring

/-- Second-order asymptotic expansion of $(y - 1) e^y$ with $O((\log n)^{-3/2})$ remainder. -/
theorem isBigO_expSubst_sub_one_mul_exp (t : ℝ) :
    (fun n : ℕ ↦ (expSubst n t - 1) * Real.exp (expSubst n t) -
      Real.exp 1 * (t / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) +
        t ^ 2 / (2 * Real.exp 1 * Real.log (n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
  let u : ℕ → ℝ := fun n ↦ argSubst n t
  let A : ℕ → ℝ := fun n ↦ u n + t ^ 2 / (6 * Real.exp 1 * Real.log (n : ℝ))
  let B : ℕ → ℝ := fun n ↦ 1 + u n + t ^ 2 / (3 * Real.exp 1 * Real.log (n : ℝ))
  have hw_one : (fun n : ℕ ↦ expSubst n t - 1) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (isBigO_expSubst_sub_one_rough t).trans
      ((isBigO_log_rpow_of_le (q := 0) (by norm_num)).trans_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_zero _))
  have hB_one : B =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hu0 := (isBigO_argSubst t).trans_tendsto tendsto_log_rpow_neg_half
    have hsq0 : Filter.Tendsto (fun n : ℕ ↦ t ^ 2 / (3 * Real.exp 1 * Real.log (n : ℝ)))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_log_natCast_atTop)
    have hBt : Filter.Tendsto B Filter.atTop (𝓝 1) := by
      simpa [B] using (tendsto_const_nhds.add hu0).add hsq0
    exact hBt.isBigO_one (F := ℝ)
  have hterm1 : (fun n : ℕ ↦ (expSubst n t - 1) * (Real.exp (expSubst n t) - Real.exp 1 * B n))
      =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
    simpa [one_mul, B, u, argSubst] using hw_one.mul (isBigO_exp_expSubst t)
  have hterm2 : (fun n : ℕ ↦ Real.exp 1 * (B n * (expSubst n t - 1 - A n)))
      =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
    have hprod : (fun n : ℕ ↦ B n * (expSubst n t - 1 - A n)) =O[Filter.atTop]
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
      simpa [one_mul, A, u, argSubst] using hB_one.mul (isBigO_expSubst_sub_one t)
    exact hprod.const_mul_left (Real.exp 1)
  have hu2 := isBigO_mul_log_rpow (isBigO_argSubst t) (isBigO_argSubst t)
    (r := (-1 : ℝ)) (by norm_num)
  have hu3 : (fun n : ℕ ↦ (u n) ^ 3) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
    refine (isBigO_mul_log_rpow (isBigO_argSubst t) hu2 (by norm_num)).congr' ?_
      Filter.EventuallyEq.rfl
    filter_upwards with n; dsimp [u]; ring
  have hu4 : (fun n : ℕ ↦ (u n) ^ 4) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) := by
    refine (isBigO_mul_log_rpow hu2 hu2 (by norm_num)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with n; dsimp [u]; ring
  have hterm3 := ((hu3.const_mul_left (3 / 2 : ℝ)).add
    (hu4.const_mul_left (1 / 2 : ℝ))).const_mul_left (Real.exp 1)
  refine (hterm1.add (hterm2.add hterm3)).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hsq := argSubst_sq_eq hn t
  have hA : A n = u n + (u n) ^ 2 / 2 := by dsimp [A, u]; rw [hsq]; ring
  have hB : B n = 1 + u n + (u n) ^ 2 := by dsimp [B, u]; rw [hsq]
  have hmain : u n + t ^ 2 / (2 * Real.exp 1 * Real.log (n : ℝ)) =
      u n + (3 / 2 : ℝ) * (u n) ^ 2 := by dsimp [u]; rw [hsq]; ring
  change (expSubst n t - 1) * (Real.exp (expSubst n t) - Real.exp 1 * B n) +
      (Real.exp 1 * (B n * (expSubst n t - 1 - A n)) +
        Real.exp 1 * ((3 / 2 : ℝ) * (u n) ^ 3 + (1 / 2 : ℝ) * (u n) ^ 4)) =
    (expSubst n t - 1) * Real.exp (expSubst n t) -
      Real.exp 1 * (u n + t ^ 2 / (2 * Real.exp 1 * Real.log (n : ℝ)))
  rw [hA, hB, hmain]; ring

/-- Coarse $O((\log n)^{-1/2})$ asymptotic bound for $(y - 1) e^y$ with
$y = \mathrm{expSubst}(n, t)$. -/
theorem isBigO_expSubst_sub_one_mul_exp_rough (t : ℝ) :
    (fun n : ℕ ↦ (expSubst n t - 1) * Real.exp (expSubst n t)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have hrem := (isBigO_expSubst_sub_one_mul_exp t).trans
    (isBigO_log_rpow_of_le (q := -(1 / 2 : ℝ)) (by norm_num))
  have hsq := isBigO_const_div_log (t ^ 2) (2 * Real.exp 1) (r := -(1 / 2 : ℝ)) (by norm_num)
  have hlead := ((isBigO_argSubst t).add hsq).const_mul_left (Real.exp 1)
  refine (hrem.add hlead).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with n; dsimp [argSubst]; ring

/-- Convergence of $(y - 1) e^y$ to $0$ as $n \to \infty$ for fixed $t \in \mathbb{R}$. -/
theorem tendsto_expSubst_sub_one_mul_exp (t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (expSubst n t - 1) * Real.exp (expSubst n t))
      Filter.atTop (𝓝 0) :=
  (isBigO_expSubst_sub_one_mul_exp_rough t).trans_tendsto tendsto_log_rpow_neg_half

/-- Asymptotic estimate $\Gamma(1 + (y - 1) e^y) - 1 = O((\log n)^{-1/2})$ as $n \to \infty$. -/
theorem isBigO_gamma_one_add_expSubst_sub_one_mul_exp (t : ℝ) :
    (fun n : ℕ ↦ Real.Gamma (1 + (expSubst n t - 1) * Real.exp (expSubst n t)) - 1)
      =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have hdiff : DifferentiableAt ℝ Real.Gamma 1 :=
    Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgam : (fun x : ℝ ↦ Real.Gamma x - 1) =O[𝓝 (1 : ℝ)] (fun x : ℝ ↦ x - 1) := by
    simpa [Real.Gamma_one] using hdiff.isBigO_sub
  have hz : Filter.Tendsto (fun n : ℕ ↦ 1 + (expSubst n t - 1) * Real.exp (expSubst n t))
      Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_expSubst_sub_one_mul_exp t)
  have hcomp : (fun n : ℕ ↦ Real.Gamma (1 + (expSubst n t - 1) * Real.exp (expSubst n t)) - 1)
      =O[Filter.atTop] (fun n : ℕ ↦ (expSubst n t - 1) * Real.exp (expSubst n t)) := by
    simpa [Function.comp_def] using hgam.comp_tendsto hz
  exact hcomp.trans (isBigO_expSubst_sub_one_mul_exp_rough t)

/-- Convergence of $\Gamma(1 + (y - 1) e^y)$ to $1$ as $n \to \infty$. -/
theorem tendsto_gamma_one_add_expSubst_sub_one_mul_exp (t : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.Gamma (1 + (expSubst n t - 1) * Real.exp (expSubst n t)))
      Filter.atTop (𝓝 1) := by
  have h0 := (isBigO_gamma_one_add_expSubst_sub_one_mul_exp t).trans_tendsto
    tendsto_log_rpow_neg_half
  simpa using h0.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Exponential representation $n^{(y - 1) e^y} = \exp(((y - 1) e^y) \log n)$ for $n \ge 1$. -/
theorem rpow_natCast_expSubst_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℝ) ^ ((expSubst n t - 1) * Real.exp (expSubst n t)) =
      Real.exp (((expSubst n t - 1) * Real.exp (expSubst n t)) * Real.log (n : ℝ)) := by
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), mul_comm]

/-- Asymptotic expansion of the exponent $((y - 1) e^y) \log n$ around
$t \sqrt{(e \log n) / 3} + t^2 / 2$ with $O((\log n)^{-1/2})$ remainder. -/
theorem isBigO_exponent_natCast_rpow (t : ℝ) :
    (fun n : ℕ ↦ ((expSubst n t - 1) * Real.exp (expSubst n t)) * Real.log (n : ℝ) -
      (t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3) + t ^ 2 / 2)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  have hlog1 : (fun n : ℕ ↦ Real.log (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 : ℝ)) :=
    Filter.EventuallyEq.isBigO
      (Filter.Eventually.of_forall fun n : ℕ ↦ (Real.rpow_one (Real.log (n : ℝ))).symm)
  have hmul := isBigO_mul_log_rpow (isBigO_expSubst_sub_one_mul_exp t) hlog1
    (r := -(1 / 2 : ℝ)) (by norm_num)
  refine hmul.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hlog_pos : 0 < Real.log (n : ℝ) := log_natCast_pos hn
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.exp 1 * (t / Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ))) * Real.log (n : ℝ) =
      t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3) := by
    rw [← exp_one_mul_log_div_sqrt hn]; ring
  have h2 : Real.exp 1 * (t ^ 2 / (2 * Real.exp 1 * Real.log (n : ℝ))) * Real.log (n : ℝ) =
      t ^ 2 / 2 := by field_simp
  linarith

/-- Convergence of the combined prefactor $e^{-t \sqrt{(e \log n) / 3}} n^{(y - 1) e^y}$ to the
standard normal moment generating function $e^{t^2 / 2}$ as $n \to \infty$. -/
theorem tendsto_exp_neg_mul_rpow_natCast_expSubst (t : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (-t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3)) *
        (n : ℝ) ^ ((expSubst n t - 1) * Real.exp (expSubst n t)))
      Filter.atTop (𝓝 (Real.exp (t ^ 2 / 2))) := by
  have hrem := (isBigO_exponent_natCast_rpow t).trans_tendsto tendsto_log_rpow_neg_half
  have hexponent : Filter.Tendsto
      (fun n : ℕ ↦ -t * Real.sqrt (Real.exp 1 * Real.log (n : ℝ) / 3) +
        ((expSubst n t - 1) * Real.exp (expSubst n t)) * Real.log (n : ℝ))
      Filter.atTop (𝓝 (t ^ 2 / 2)) := by
    have hadd := (tendsto_const_nhds (x := t ^ 2 / 2)).add hrem
    rw [add_zero] at hadd
    exact hadd.congr fun _ ↦ by ring
  refine ((Real.continuous_exp.tendsto (t ^ 2 / 2)).comp hexponent).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Function.comp_apply, rpow_natCast_expSubst_eq_exp hn t, ← Real.exp_add]

end AsymptoticExpansions

end Papers.arxiv_2509_26129
