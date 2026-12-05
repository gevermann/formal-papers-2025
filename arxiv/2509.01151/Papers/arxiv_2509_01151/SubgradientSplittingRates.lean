module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mootta Prangprakhon, Nimit Nimana,
   "Subgradient Splitting Methods for Nonsmooth Fractional Programming with Fixed-Point
   Constraints", arXiv:2509.01151, https://arxiv.org/abs/2509.01151, DOI:
   https://doi.org/10.1007/s10915-026-03367-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01151.SubgradientSplittingStep

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonsmooth Fractional Subgradient Splitting: Telescoped Descent and Objective Rates

Single-step and telescoped FSSM descent bounds together with objective-value convergence and
nonasymptotic polynomial rates for Section 3.1 of *Subgradient Splitting Methods for Nonsmooth
Fractional Programming with Fixed-Point Constraints* (`arXiv:2509.01151`,
`PN_FSSM_submitted.tex`, lines 436–538) on finite-dimensional real
inner product spaces under a uniform positive denominator lower bound $g \ge m_g > 0$ on
$\mathrm{im}(T)$:

1. **Single-step and telescoped descent**: `norm_sub_sq_le_succ_of_isFSSMSeq` establishing the
   single-step squared-norm inequality with `fssmGradSqSup` unconditionally at every successor step
   $n + 1$, together with `norm_sub_sq_le_of_isFSSMSeq` and
   `two_mul_sum_eta_mul_sub_le_of_isFSSMSeq` for all $n \in \mathbb{N}$ under $x_0 \in
   \mathrm{im}(T)$.
2. **Objective-value convergence and nonasymptotic rates (without $x_0 \in \mathrm{im}(T)$)**:
   - Constant step sizes: `inf_fractionalRatio_sub_le_of_const_stepsize`.
   - Diminishing step sizes ($\sum_n \eta_n = \infty$, $\sum_n \eta_n^2 < \infty$):
     `liminf_fractionalRatio_le_of_isFSSMSeq` with explicit `Filter.IsCoboundedUnder` and
     `Filter.IsBoundedUnder` guards.
   - Polynomial step sizes $\eta_n = 1 / (n + 2)^p$ ($p > 1/2$):
     `inf_fractionalRatio_sub_le_rpow_of_lt_one` (for $1/2 < p < 1$),
     `exists_inf_fractionalRatio_sub_le_div_rpow` (for all $p > 1/2$), and
     `isBigO_inf_fractionalRatio_sub_of_rpow_stepsize` ($O(1 / K^{1 - p})$).

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2509.01151»`:

- **Single-step and telescoped descent**: `norm_sub_sq_le_succ_of_isFSSMSeq`,
  `norm_sub_sq_le_of_isFSSMSeq`, `two_mul_sum_eta_mul_sub_le_of_isFSSMSeq`.
- **Objective convergence and rates**: `inf_fractionalRatio_sub_le_of_const_stepsize`,
  `liminf_fractionalRatio_le_of_isFSSMSeq`, `inf_fractionalRatio_sub_le_rpow_of_lt_one`,
  `exists_inf_fractionalRatio_sub_le_div_rpow`, `isBigO_inf_fractionalRatio_sub_of_rpow_stepsize`.

## Source correspondence

Anchored to `PN_FSSM_submitted.tex` (`arXiv:2509.01151`):

- Section 3.1, single-step descent (`\label{lm-1-bdd}`, lines 436–464) and telescoped sum
  (`\label{eqn-i}`, lines 488–492): `norm_sub_sq_le_succ_of_isFSSMSeq`,
  `norm_sub_sq_le_of_isFSSMSeq`, `two_mul_sum_eta_mul_sub_le_of_isFSSMSeq`.
- Section 3.1, objective convergence (`\label{thm-1-obj}`, lines 467–538):
  `inf_fractionalRatio_sub_le_of_const_stepsize`, `liminf_fractionalRatio_le_of_isFSSMSeq`,
  `inf_fractionalRatio_sub_le_rpow_of_lt_one`, `exists_inf_fractionalRatio_sub_le_div_rpow`,
  `isBigO_inf_fractionalRatio_sub_of_rpow_stepsize`.

## Formalization notes

1. **Uniform positive denominator lower bound and initial range membership at $n = 0$**: As shown by
   the sharpness counterexamples in `Papers.«arxiv-2509.01151».SubgradientSplittingStep` and
   `Papers.«arxiv-2509.01151».SubgradientSplittingErrata`, Section 3.1 uses a uniform positive lower
   bound $g \ge m_g > 0$ on $\mathrm{im}(T)$ (requiring no upper bound $M$ on $g$). Only Lemma 5 at
   $n = 0$ (`norm_sub_sq_le_of_isFSSMSeq`) and its direct telescoped sum
   (`two_mul_sum_eta_mul_sub_le_of_isFSSMSeq`) require $x_0 \in \mathrm{im}(T)$, whereas Lemma 5 at
   successor steps $n + 1$ (`norm_sub_sq_le_succ_of_isFSSMSeq`) and all parts (i)–(iii) of Theorem 6
   hold without $x_0 \in \mathrm{im}(T)$ (via a sign split on $f(x_0)$ for finite-horizon minimums
   and one-step trajectory shifting `IsFSSMSeq.shift_one` for $\liminf$).
2. **Formalization note on polynomial rates at $p \ge 1$ (`\label{thm-1-obj}`(iii), lines
   525–536)**: Dividing by $1 - p$ and $(3/4)^{1-p} - (1/2)^{1-p}$ in lines 525–536 requires
   $p < 1$ (`inf_fractionalRatio_sub_le_rpow_of_lt_one`), whereas the $O(1 / K^{1 - p})$ rate itself
   holds for all $p > 1/2$ (`exists_inf_fractionalRatio_sub_le_div_rpow`,
   `isBigO_inf_fractionalRatio_sub_of_rpow_stepsize`) since $\sum_{n=0}^{K-1} \eta_n \ge \eta_0 =
   2^{-p}$ and $1 \le K^{p - 1} = 1 / K^{1 - p}$ for $p \ge 1$ and $K \ge 1$.
-/

public section

namespace Papers.arxiv_2509_01151

open Filter Optimization Set Topology
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Single-Step and Telescoped FSSM Inequalities -/

section RepairedDescent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma norm_sub_sq_le_at_of_nonneg {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
    {ρ mg : ℝ} {z : H} {n : ℕ}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x)) (hfn : 0 ≤ f (x n)) :
    ‖x (n + 1) - z‖ ^ 2 ≤
      ‖x n - z‖ ^ 2 + 2 * g z * η n * (fractionalRatio f g z - fractionalRatio f g (x n)) +
        fssmGradSqSup f g x df dh * (η n) ^ 2 -
        ρ * ‖T (fssmAux f g (η n) (x n) (df n) (dh n)) -
          fssmAux f g (η n) (x n) (df n) (dh n)‖ ^ 2 := by
  have hg_pos : ∀ w ∈ Set.range T, 0 < g w := fun w hw ↦ hmg.trans_le (hg_lb w hw)
  have hgx_pos : 0 < g (x n) := hseq.g_pos hg_pos n
  have hz_mem : z ∈ Set.range T := ⟨z, Function.mem_fixedPoints_iff.mp hz⟩
  have hgz_pos : 0 < g z := hg_pos z hz_mem
  have hθ_nn : 0 ≤ fractionalRatio f g (x n) := fractionalRatio_nonneg hfn hgx_pos.le
  have hbdd := hseq.bddAbove_range_fssmGradSq hf hg hx_bdd hmg hg_lb
  have hstep := norm_fssm_succ_sub_sq_le hT hz hseq hθ_nn hgx_pos.ne' hgz_pos.ne'
  have hgrad := mul_le_mul_of_nonneg_right
    (norm_add_fractionalRatio_smul_sq_le_fssmGradSqSup hbdd n) (sq_nonneg (η n))
  linarith

/-- Single-step FSSM squared-norm descent inequality at every successor step $n + 1$ (valid
unconditionally without $x_0 \in \mathrm{im}(T)$): on a finite-dimensional real inner product space,
if $T$ is $\rho$-strongly quasi-nonexpansive, $z \in \mathrm{Fix}(T)$, $f$ is globally convex with
$f \ge 0$ on $\mathrm{im}(T)$, $g$ is globally concave with $g \ge m_g > 0$ on $\mathrm{im}(T)$,
`IsFSSMSeq T f g η x df dh`, and `Set.range x` is bounded, then for every $n \in \mathbb{N}$,
$\|x_{n+2} - z\|^2 \le \|x_{n+1} - z\|^2 + 2 g(z) \eta_{n+1} (f(z)/g(z) - f(x_{n+1})/g(x_{n+1})) +
\mathrm{fssmGradSqSup}(f, g, x, df, dh)\, \eta_{n+1}^2 - \rho \|T(y_{n+1}) - y_{n+1}\|^2$. -/
theorem norm_sub_sq_le_succ_of_isFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
    {ρ mg : ℝ} {z : H}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x)) (n : ℕ) :
    ‖x (n + 2) - z‖ ^ 2 ≤
      ‖x (n + 1) - z‖ ^ 2 +
        2 * g z * η (n + 1) * (fractionalRatio f g z - fractionalRatio f g (x (n + 1))) +
        fssmGradSqSup f g x df dh * (η (n + 1)) ^ 2 -
        ρ * ‖T (fssmAux f g (η (n + 1)) (x (n + 1)) (df (n + 1)) (dh (n + 1))) -
          fssmAux f g (η (n + 1)) (x (n + 1)) (df (n + 1)) (dh (n + 1))‖ ^ 2 :=
  norm_sub_sq_le_at_of_nonneg hT hz hf hg hmg hg_lb hseq hx_bdd
    (hf_nonneg (x (n + 1)) (hseq.mem_range_succ n))

/-- Repaired single-step FSSM squared-norm descent inequality for all $n \in \mathbb{N}$ under
$x_0 \in \mathrm{im}(T)$: on a finite-dimensional real inner product space, if $T$ is
$\rho$-strongly quasi-nonexpansive, $z \in \mathrm{Fix}(T)$, $f$ is globally convex with $f \ge 0$
on $\mathrm{im}(T)$, $g$ is globally concave with $g \ge m_g > 0$ on $\mathrm{im}(T)$,
`IsFSSMSeq T f g η x df dh`, $x_0 \in \mathrm{im}(T)$, and `Set.range x` is bounded, then for every
$n \in \mathbb{N}$,
$\|x_{n+1} - z\|^2 \le \|x_n - z\|^2 + 2 g(z) \eta_n (f(z)/g(z) - f(x_n)/g(x_n)) +
\mathrm{fssmGradSqSup}(f, g, x, df, dh)\, \eta_n^2 - \rho \|T(y_n) - y_n\|^2$. -/
theorem norm_sub_sq_le_of_isFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ} {x df dh : ℕ → H}
    {ρ mg : ℝ} {z : H}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh) (hx₀ : x 0 ∈ Set.range T)
    (hx_bdd : Bornology.IsBounded (Set.range x)) (n : ℕ) :
    ‖x (n + 1) - z‖ ^ 2 ≤
      ‖x n - z‖ ^ 2 + 2 * g z * η n * (fractionalRatio f g z - fractionalRatio f g (x n)) +
        fssmGradSqSup f g x df dh * (η n) ^ 2 -
        ρ * ‖T (fssmAux f g (η n) (x n) (df n) (dh n)) -
          fssmAux f g (η n) (x n) (df n) (dh n)‖ ^ 2 :=
  norm_sub_sq_le_at_of_nonneg hT hz hf hg hmg hg_lb hseq hx_bdd
    (hf_nonneg (x n) (hseq.mem_range hx₀ n))

private lemma two_mul_sum_eta_mul_sub_le_of_f_init_nonneg {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ mg : ℝ} {z : H}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh) (hf₀ : 0 ≤ f (x 0))
    (hx_bdd : Bornology.IsBounded (Set.range x)) (K : ℕ) :
    2 * g z * ∑ n ∈ Finset.range K, η n * (fractionalRatio f g (x n) - fractionalRatio f g z) ≤
      ‖x 0 - z‖ ^ 2 + fssmGradSqSup f g x df dh * ∑ n ∈ Finset.range K, (η n) ^ 2 := by
  have hfn : ∀ k : ℕ, 0 ≤ f (x k) := fun k ↦ by
    cases k with
    | zero => exact hf₀
    | succ j => exact hf_nonneg (x (j + 1)) (hseq.mem_range_succ j)
  suffices hstrong :
      ‖x K - z‖ ^ 2 +
        2 * g z * ∑ n ∈ Finset.range K,
          η n * (fractionalRatio f g (x n) - fractionalRatio f g z) ≤
        ‖x 0 - z‖ ^ 2 + fssmGradSqSup f g x df dh * ∑ n ∈ Finset.range K, (η n) ^ 2 by
    linarith [sq_nonneg ‖x K - z‖]
  induction K with
  | zero =>
    simp
  | succ k ih =>
    have hstep := norm_sub_sq_le_at_of_nonneg hT hz hf hg hmg hg_lb hseq hx_bdd (hfn k)
    have hpen_nn : 0 ≤ ρ * ‖T (fssmAux f g (η k) (x k) (df k) (dh k)) -
        fssmAux f g (η k) (x k) (df k) (dh k)‖ ^ 2 :=
      mul_nonneg hρ (sq_nonneg _)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
    linarith

/-- Telescoped finite-horizon FSSM objective-residual bound over `Finset.range K`: under $\rho \ge
0$ and the hypotheses of `norm_sub_sq_le_of_isFSSMSeq`,
$2 g(z) \sum_{n=0}^{K-1} \eta_n (f(x_n)/g(x_n) - f(z)/g(z)) \le \|x_0 - z\|^2 +
\mathrm{fssmGradSqSup}(f, g, x, df, dh) \sum_{n=0}^{K-1} \eta_n^2$. -/
theorem two_mul_sum_eta_mul_sub_le_of_isFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ mg : ℝ} {z : H}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh) (hx₀ : x 0 ∈ Set.range T)
    (hx_bdd : Bornology.IsBounded (Set.range x)) (K : ℕ) :
    2 * g z * ∑ n ∈ Finset.range K, η n * (fractionalRatio f g (x n) - fractionalRatio f g z) ≤
      ‖x 0 - z‖ ^ 2 + fssmGradSqSup f g x df dh * ∑ n ∈ Finset.range K, (η n) ^ 2 :=
  two_mul_sum_eta_mul_sub_le_of_f_init_nonneg hT hρ hz hf hf_nonneg hg hmg hg_lb hseq
    (hf_nonneg (x 0) hx₀) hx_bdd K

end RepairedDescent

/-! ### 2. Objective-Value Convergence and Polynomial Step-Size Rates -/

section RpowSumHelpers

private lemma exists_inv_rpow_eq_sub_div {a q : ℝ} (hq : q ≠ 1) (ha : 0 < a) (n : ℕ) :
    ∃ c ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
      1 / (c + a) ^ q =
        (((n + 1 : ℕ) : ℝ) + a) ^ (1 - q) / (1 - q) - ((n : ℝ) + a) ^ (1 - q) / (1 - q) := by
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let Φ : ℝ → ℝ := fun t ↦ (t + a) ^ (1 - q) / (1 - q)
  have hcont : ContinuousOn Φ (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    ((continuousOn_id.add continuousOn_const).rpow_const fun t ht ↦
      Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [ht.1])).div_const _
  have hderiv : ∀ t ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt Φ ((t + a) ^ (-q)) t := by
    intro t ht
    have ht_pos : 0 < t + a := by linarith [ht.1]
    have hd := ((Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl ht_pos.ne')).comp t
      ((hasDerivAt_id t).add_const a)).div_const (1 - q)
    exact hd.congr_deriv (by rw [show 1 - q - 1 = -q by ring]; field_simp [h1q_ne])
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope Φ (fun t ↦ (t + a) ^ (-q))
    (by linarith : (n : ℝ) < (n : ℝ) + 1) hcont hderiv
  refine ⟨c, hc, ?_⟩
  rw [one_div, ← Real.rpow_neg (by linarith [hc.1] : 0 ≤ c + a), hc_eq,
    add_sub_cancel_left, div_one, Nat.cast_add, Nat.cast_one]

private lemma sum_range_rpow_two_mul_le {p : ℝ} (hp : 1 / 2 < p) (K : ℕ) :
    ∑ n ∈ Finset.range K, (1 / ((n : ℝ) + 2) ^ p) ^ 2 ≤ 1 / (2 * p - 1) := by
  have h2p1 : 0 < 2 * p - 1 := by linarith
  have h2p_ne : 2 * p ≠ 1 := by linarith
  let Φ : ℝ → ℝ := fun t ↦ (t + 1) ^ (1 - 2 * p) / (1 - 2 * p)
  have hstep : ∀ n : ℕ, (1 / ((n : ℝ) + 2) ^ p) ^ 2 ≤ Φ ((n + 1 : ℕ) : ℝ) - Φ (n : ℝ) := by
    intro n
    obtain ⟨c, hc, hc_eq⟩ := exists_inv_rpow_eq_sub_div h2p_ne zero_lt_one n
    have hc_pos : 0 < c + 1 := by linarith [hc.1, Nat.cast_nonneg (α := ℝ) n]
    have hrpow_le : (c + 1) ^ (2 * p) ≤ ((n : ℝ) + 2) ^ (2 * p) :=
      Real.rpow_le_rpow hc_pos.le (by linarith [hc.2]) (by positivity)
    rw [div_pow, one_pow, ← Real.rpow_natCast (((n : ℝ) + 2) ^ p) 2,
      ← Real.rpow_mul (by positivity), show p * (2 : ℕ) = 2 * p by push_cast; ring]
    exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hc_pos _) hrpow_le).trans_eq hc_eq
  have htel : ∑ n ∈ Finset.range K, (Φ ((n + 1 : ℕ) : ℝ) - Φ (n : ℝ)) = Φ (K : ℝ) - Φ 0 := by
    simpa only [Nat.cast_zero] using Finset.sum_range_sub (fun k : ℕ ↦ Φ (k : ℝ)) K
  have hsum_le : ∑ n ∈ Finset.range K, (1 / ((n : ℝ) + 2) ^ p) ^ 2 ≤ Φ (K : ℝ) - Φ 0 :=
    (Finset.sum_le_sum fun n _ ↦ hstep n).trans_eq htel
  have hK1_nn : 0 ≤ ((K : ℝ) + 1) ^ (1 - 2 * p) := Real.rpow_nonneg (by positivity) _
  have hΦ_diff : Φ (K : ℝ) - Φ 0 = (1 - ((K : ℝ) + 1) ^ (1 - 2 * p)) / (2 * p - 1) := by
    dsimp only [Φ]
    rw [zero_add, Real.one_rpow]
    field_simp [sub_ne_zero.mpr h2p_ne.symm, h2p1.ne']
    ring
  have hfinal : (1 - ((K : ℝ) + 1) ^ (1 - 2 * p)) / (2 * p - 1) ≤ 1 / (2 * p - 1) :=
    div_le_div_of_nonneg_right (by linarith) h2p1.le
  linarith

private lemma rpow_three_quarters_sub_half_pos {p : ℝ} (hp : p < 1) :
    0 < (3 / 4 : ℝ) ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p) :=
  sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith))

private lemma rpow_lower_bound_sum_range {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ}
    (hK : 0 < K) :
    (((3 / 4 : ℝ) ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p)) / (1 - p)) * ((K : ℝ) + 3) ^ (1 - p) ≤
      ∑ n ∈ Finset.range K, 1 / ((n : ℝ) + 2) ^ p := by
  have h1p_pos : 0 < 1 - p := by linarith
  let Ψ : ℝ → ℝ := fun t ↦ (t + 2) ^ (1 - p) / (1 - p)
  have hstep : ∀ n : ℕ, Ψ ((n + 1 : ℕ) : ℝ) - Ψ (n : ℝ) ≤ 1 / ((n : ℝ) + 2) ^ p := by
    intro n
    obtain ⟨c, hc, hc_eq⟩ := exists_inv_rpow_eq_sub_div hp1.ne zero_lt_two n
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hrpow_le : ((n : ℝ) + 2) ^ p ≤ (c + 2) ^ p :=
      Real.rpow_le_rpow hn2_pos.le (by linarith [hc.1]) hp0.le
    exact hc_eq.symm.trans_le
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn2_pos _) hrpow_le)
  have hsum_ge : (((K : ℝ) + 2) ^ (1 - p) - (2 : ℝ) ^ (1 - p)) / (1 - p) ≤
      ∑ n ∈ Finset.range K, 1 / ((n : ℝ) + 2) ^ p := by
    have htel : ∑ n ∈ Finset.range K, (Ψ ((n + 1 : ℕ) : ℝ) - Ψ (n : ℝ)) = Ψ (K : ℝ) - Ψ 0 := by
      simpa only [Nat.cast_zero] using Finset.sum_range_sub (fun k : ℕ ↦ Ψ (k : ℝ)) K
    have hΨ : Ψ (K : ℝ) - Ψ 0 = (((K : ℝ) + 2) ^ (1 - p) - (2 : ℝ) ^ (1 - p)) / (1 - p) := by
      dsimp only [Ψ]; rw [zero_add, sub_div]
    rw [← hΨ, ← htel]
    exact Finset.sum_le_sum fun n _ ↦ hstep n
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK3_pos : (0 : ℝ) < (K : ℝ) + 3 := by linarith
  have hr34 : (3 / 4 : ℝ) ^ (1 - p) ≤ ((K : ℝ) + 2) ^ (1 - p) / ((K : ℝ) + 3) ^ (1 - p) := by
    rw [← Real.div_rpow (by positivity) hK3_pos.le]
    exact Real.rpow_le_rpow (by norm_num) ((le_div_iff₀ hK3_pos).mpr (by linarith)) h1p_pos.le
  have hr12 : (2 : ℝ) ^ (1 - p) / ((K : ℝ) + 3) ^ (1 - p) ≤ (1 / 2 : ℝ) ^ (1 - p) := by
    rw [← Real.div_rpow zero_le_two hK3_pos.le]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hK3_pos).mpr (by linarith)) h1p_pos.le
  have hdiff_quot : (3 / 4 : ℝ) ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p) ≤
      (((K : ℝ) + 2) ^ (1 - p) - (2 : ℝ) ^ (1 - p)) / ((K : ℝ) + 3) ^ (1 - p) := by
    rw [sub_div]; linarith
  have hK3_rpow_pos : 0 < ((K : ℝ) + 3) ^ (1 - p) := Real.rpow_pos_of_pos hK3_pos _
  have hmul := mul_le_mul_of_nonneg_right hdiff_quot (div_nonneg hK3_rpow_pos.le h1p_pos.le)
  have hlhs : ((3 / 4 : ℝ) ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p)) *
      (((K : ℝ) + 3) ^ (1 - p) / (1 - p)) =
      (((3 / 4 : ℝ) ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p)) / (1 - p)) * ((K : ℝ) + 3) ^ (1 - p) := by
    ring
  have hrhs : ((((K : ℝ) + 2) ^ (1 - p) - (2 : ℝ) ^ (1 - p)) / ((K : ℝ) + 3) ^ (1 - p)) *
      (((K : ℝ) + 3) ^ (1 - p) / (1 - p)) =
      (((K : ℝ) + 2) ^ (1 - p) - (2 : ℝ) ^ (1 - p)) / (1 - p) := by
    field_simp [hK3_rpow_pos.ne', h1p_pos.ne']
  rw [hlhs, hrhs] at hmul
  exact hmul.trans hsum_ge

end RpowSumHelpers

section ObjectiveConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inf_fractionalRatio_sub_nonpos_of_neg_init {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {mg : ℝ} {z : H} {K : ℕ}
    (hz : z ∈ Function.fixedPoints T) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh) (hf₀ : f (x 0) < 0) (hK : 0 < K) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
        (fun n ↦ fractionalRatio f g (x n)) - fractionalRatio f g z ≤ 0 := by
  have hz_mem : z ∈ Set.range T := ⟨z, Function.mem_fixedPoints_iff.mp hz⟩
  have hgz_pos : 0 < g z := hmg.trans_le (hg_lb z hz_mem)
  have hθz_nn : 0 ≤ fractionalRatio f g z :=
    fractionalRatio_nonneg (hf_nonneg z hz_mem) hgz_pos.le
  have hθ0_neg : fractionalRatio f g (x 0) < 0 := by
    rw [fractionalRatio_apply]
    exact div_neg_of_neg_of_pos hf₀ hseq.g_init_pos
  have hinf_le : (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
      (fun n ↦ fractionalRatio f g (x n)) ≤ fractionalRatio f g (x 0) :=
    Finset.inf'_le _ (Finset.mem_range.mpr hK)
  linarith

variable [FiniteDimensional ℝ H]

private lemma exists_upper_bound_fractionalRatio {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {mg : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh) (hx₀ : x 0 ∈ Set.range T)
    (hx_bdd : Bornology.IsBounded (Set.range x)) :
    ∃ U ≥ 0, ∀ n : ℕ, 0 ≤ fractionalRatio f g (x n) ∧ fractionalRatio f g (x n) ≤ U := by
  obtain ⟨Mf, hMf⟩ := ConvexOn.exists_abs_le_of_isBounded hf hx_bdd
  set Mf' : ℝ := max Mf 0
  refine ⟨Mf' / mg, div_nonneg (le_max_right Mf 0) hmg.le, fun n ↦ ?_⟩
  have hxn_mem : x n ∈ Set.range T := hseq.mem_range hx₀ n
  have hfn_nn : 0 ≤ f (x n) := hf_nonneg (x n) hxn_mem
  have hgn_lb : mg ≤ g (x n) := hg_lb (x n) hxn_mem
  have hgn_pos : 0 < g (x n) := hmg.trans_le hgn_lb
  have hfn_le : f (x n) ≤ Mf' :=
    (le_abs_self _).trans ((hMf (x n) ⟨n, rfl⟩).trans (le_max_left _ _))
  refine ⟨fractionalRatio_nonneg hfn_nn hgn_pos.le, ?_⟩
  rw [fractionalRatio_apply]
  calc f (x n) / g (x n)
      ≤ Mf' / g (x n) := div_le_div_of_nonneg_right hfn_le hgn_pos.le
    _ ≤ Mf' / mg := div_le_div_of_nonneg_left (le_max_right Mf 0) hmg hgn_lb

/-- Constant-stepsize finite-horizon FSSM objective bound (without $x_0 \in \mathrm{im}(T)$): when
$\eta_n = \eta_0 > 0$ for all $n$ and $K > 0$,
$\min_{0 \le n < K} f(x_n)/g(x_n) - f(z)/g(z) \le \|x_0 - z\|^2 / (2 g(z) \eta_0 K) +
\eta_0\, \mathrm{fssmGradSqSup}(f, g, x, df, dh) / (2 g(z))$. -/
theorem inf_fractionalRatio_sub_le_of_const_stepsize {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ mg η₀ : ℝ} {z : H} {K : ℕ}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη : ∀ n, η n = η₀) (hη₀ : 0 < η₀) (hK : 0 < K) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
        (fun n ↦ fractionalRatio f g (x n)) - fractionalRatio f g z ≤
      ‖x 0 - z‖ ^ 2 / (2 * g z * η₀ * (K : ℝ)) +
        η₀ * fssmGradSqSup f g x df dh / (2 * g z) := by
  have hgz_pos : 0 < g z := hmg.trans_le (hg_lb z ⟨z, Function.mem_fixedPoints_iff.mp hz⟩)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hB_nn : 0 ≤ fssmGradSqSup f g x df dh := fssmGradSqSup_nonneg f g x df dh
  by_cases hf₀ : 0 ≤ f (x 0)
  · set m : ℝ := (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
      (fun n ↦ fractionalRatio f g (x n))
    have htel := two_mul_sum_eta_mul_sub_le_of_f_init_nonneg hT hρ hz hf hf_nonneg hg hmg hg_lb
      hseq hf₀ hx_bdd K
    have hsum_lb : (K : ℝ) * (η₀ * (m - fractionalRatio f g z)) ≤
        ∑ n ∈ Finset.range K, η n * (fractionalRatio f g (x n) - fractionalRatio f g z) := by
      calc (K : ℝ) * (η₀ * (m - fractionalRatio f g z))
          = ∑ _n ∈ Finset.range K, η₀ * (m - fractionalRatio f g z) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.range K, η n * (fractionalRatio f g (x n) - fractionalRatio f g z) :=
            Finset.sum_le_sum fun n hn ↦ by
              rw [hη n]
              exact mul_le_mul_of_nonneg_left
                (sub_le_sub_right (Finset.inf'_le _ hn) _) hη₀.le
    have hsum_sq : ∑ n ∈ Finset.range K, (η n) ^ 2 = (K : ℝ) * η₀ ^ 2 := by
      simp_rw [hη]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_sq] at htel
    have hmul : (m - fractionalRatio f g z) * (2 * g z * η₀ * (K : ℝ)) ≤
        ‖x 0 - z‖ ^ 2 + fssmGradSqSup f g x df dh * ((K : ℝ) * η₀ ^ 2) := by
      have h2gz_nn : 0 ≤ 2 * g z := by positivity
      linarith [mul_le_mul_of_nonneg_left hsum_lb h2gz_nn]
    have hdenom_pos : 0 < 2 * g z * η₀ * (K : ℝ) := by positivity
    rw [← le_div_iff₀ hdenom_pos] at hmul
    refine hmul.trans_eq ?_
    field_simp [hgz_pos.ne', hη₀.ne', hK_pos.ne']
  · exact (inf_fractionalRatio_sub_nonpos_of_neg_init hz hf_nonneg hmg hg_lb hseq
      (lt_of_not_ge hf₀) hK).trans (by positivity)

private lemma liminf_fractionalRatio_le_of_isFSSMSeq_of_mem_range {T : H → H} {f g : H → ℝ}
    {η : ℕ → ℝ} {x df dh : ℕ → H} {ρ mg : ℝ} {z : H}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh) (hx₀ : x 0 ∈ Set.range T)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ fractionalRatio f g (x n)) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ fractionalRatio f g (x n)) ∧
      Filter.liminf (fun n ↦ fractionalRatio f g (x n)) atTop ≤ fractionalRatio f g z := by
  obtain ⟨U, -, hθ_bounds⟩ :=
    exists_upper_bound_fractionalRatio hf hf_nonneg hmg hg_lb hseq hx₀ hx_bdd
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ fractionalRatio f g (x n)) :=
    isBoundedUnder_of ⟨U, fun n ↦ (hθ_bounds n).2⟩
  have hcb_ge : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ fractionalRatio f g (x n)) :=
    hbdd_le.isCobounded_ge
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ fractionalRatio f g (x n)) :=
    isBoundedUnder_of ⟨0, fun n ↦ (hθ_bounds n).1⟩
  refine ⟨hcb_ge, hbdd_ge, ?_⟩
  by_contra! hgt
  set L : ℝ := Filter.liminf (fun n ↦ fractionalRatio f g (x n)) atTop
  set ε : ℝ := (L - fractionalRatio f g z) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hev : ∀ᶠ n in atTop, fractionalRatio f g z + ε < fractionalRatio f g (x n) :=
    eventually_lt_of_lt_liminf (by dsimp only [ε]; linarith) hbdd_ge
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hgz_pos : 0 < g z := hmg.trans_le (hg_lb z ⟨z, Function.mem_fixedPoints_iff.mp hz⟩)
  set S₀ : ℝ := ∑ n ∈ Finset.range N, η n * (fractionalRatio f g (x n) - fractionalRatio f g z)
  set B : ℝ := fssmGradSqSup f g x df dh
  have hB_nn : 0 ≤ B := fssmGradSqSup_nonneg f g x df dh
  set C : ℝ := ((‖x 0 - z‖ ^ 2 + B * ∑' n, (η n) ^ 2) / (2 * g z) - S₀) / ε
  have htail_bdd : ∀ m : ℕ, ∑ j ∈ Finset.range m, η (N + j) ≤ C := by
    intro m
    have htel := two_mul_sum_eta_mul_sub_le_of_isFSSMSeq hT hρ hz hf hf_nonneg hg hmg hg_lb hseq
      hx₀ hx_bdd (N + m)
    have hsq_le : ∑ n ∈ Finset.range (N + m), (η n) ^ 2 ≤ ∑' n, (η n) ^ 2 :=
      hη_sq.sum_le_tsum (Finset.range (N + m)) fun _ _ ↦ sq_nonneg _
    have hsplit : ∑ n ∈ Finset.range (N + m),
        η n * (fractionalRatio f g (x n) - fractionalRatio f g z) =
        S₀ + ∑ j ∈ Finset.range m,
          η (N + j) * (fractionalRatio f g (x (N + j)) - fractionalRatio f g z) :=
      Finset.sum_range_add _ N m
    have htail_lb : ε * ∑ j ∈ Finset.range m, η (N + j) ≤
        ∑ j ∈ Finset.range m,
          η (N + j) * (fractionalRatio f g (x (N + j)) - fractionalRatio f g z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : ε ≤ fractionalRatio f g (x (N + j)) - fractionalRatio f g z := by
        linarith [hN (N + j) (Nat.le_add_right N j)]
      have hη_nn : 0 ≤ η (N + j) := (hseq.eta_pos (N + j)).le
      nlinarith [mul_le_mul_of_nonneg_left hj hη_nn]
    have hsum_upper : S₀ + ε * ∑ j ∈ Finset.range m, η (N + j) ≤
        (‖x 0 - z‖ ^ 2 + B * ∑' n, (η n) ^ 2) / (2 * g z) := by
      rw [le_div_iff₀ (by positivity)]
      have hB_mul : B * ∑ n ∈ Finset.range (N + m), (η n) ^ 2 ≤ B * ∑' n, (η n) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le hB_nn
      rw [hsplit] at htel
      have h2gz_nn : 0 ≤ 2 * g z := by positivity
      nlinarith
    dsimp only [C]
    rw [le_div_iff₀ hε_pos]
    linarith
  have htail_sum : Summable (fun j : ℕ ↦ η (N + j)) :=
    summable_of_sum_range_le (fun j ↦ (hseq.eta_pos (N + j)).le) htail_bdd
  have hη_sum : Summable η := by
    rw [← summable_nat_add_iff N]
    exact htail_sum.congr fun j ↦ congrArg η (Nat.add_comm N j)
  exact hη_div hη_sum

/-- Diminishing-stepsize FSSM $\liminf$ objective optimality (without $x_0 \in \mathrm{im}(T)$):
under $\sum_n \eta_n = \infty$ and $\sum_n \eta_n^2 < \infty$, the sequence $f(x_n)/g(x_n)$
satisfies both real `liminf` boundedness guards (`Filter.IsCoboundedUnder (· ≥ ·)` and
`Filter.IsBoundedUnder (· ≥ ·)`) and $\liminf_{n \to \infty} f(x_n)/g(x_n) \le f(z)/g(z)$ for every
$z \in \mathrm{Fix}(T)$. -/
theorem liminf_fractionalRatio_le_of_isFSSMSeq {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ mg : ℝ} {z : H}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη_div : ¬ Summable η) (hη_sq : Summable (fun n ↦ (η n) ^ 2)) :
    Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ fractionalRatio f g (x n)) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ fractionalRatio f g (x n)) ∧
      Filter.liminf (fun n ↦ fractionalRatio f g (x n)) atTop ≤ fractionalRatio f g z := by
  obtain ⟨hseq', hx₀'⟩ := hseq.shift_one fun w hw ↦ hmg.trans_le (hg_lb w hw)
  have hx_bdd' : Bornology.IsBounded (Set.range fun n ↦ x (n + 1)) :=
    hx_bdd.subset (by rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩)
  have hη_div' : ¬ Summable (fun n ↦ η (n + 1)) :=
    fun h ↦ hη_div ((summable_nat_add_iff 1).mp h)
  have hη_sq' : Summable (fun n ↦ (η (n + 1)) ^ 2) := (summable_nat_add_iff 1).mpr hη_sq
  obtain ⟨U, -, hθ_bounds⟩ :=
    exists_upper_bound_fractionalRatio hf hf_nonneg hmg hg_lb hseq' hx₀' hx_bdd'
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ fractionalRatio f g (x n)) :=
    isBoundedUnder_of ⟨max U (fractionalRatio f g (x 0)), fun n ↦ by
      cases n with
      | zero => exact le_max_right _ _
      | succ k => exact (hθ_bounds k).2.trans (le_max_left _ _)⟩
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ fractionalRatio f g (x n)) :=
    isBoundedUnder_of ⟨min 0 (fractionalRatio f g (x 0)), fun n ↦ by
      cases n with
      | zero => exact min_le_right _ _
      | succ k => exact (min_le_left _ _).trans (hθ_bounds k).1⟩
  obtain ⟨-, -, hliminf'⟩ := liminf_fractionalRatio_le_of_isFSSMSeq_of_mem_range hT hρ hz hf
    hf_nonneg hg hmg hg_lb hseq' hx₀' hx_bdd' hη_div' hη_sq'
  rw [Filter.liminf_nat_add (fun n ↦ fractionalRatio f g (x n)) 1] at hliminf'
  exact ⟨hbdd_le.isCobounded_ge, hbdd_ge, hliminf'⟩

private lemma inf_fractionalRatio_sub_le_div_sum {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ mg p : ℝ} {z : H} {K : ℕ}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη : ∀ n, η n = 1 / ((n : ℝ) + 2) ^ p) (hp : 1 / 2 < p) (hK : 0 < K) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
        (fun n ↦ fractionalRatio f g (x n)) - fractionalRatio f g z ≤
      (‖x 0 - z‖ ^ 2 / (2 * g z) +
        fssmGradSqSup f g x df dh / (2 * g z * (2 * p - 1))) /
        (∑ n ∈ Finset.range K, 1 / ((n : ℝ) + 2) ^ p) := by
  have hgz_pos : 0 < g z := hmg.trans_le (hg_lb z ⟨z, Function.mem_fixedPoints_iff.mp hz⟩)
  have h2p1_pos : 0 < 2 * p - 1 := by linarith
  set B : ℝ := fssmGradSqSup f g x df dh
  have hB_nn : 0 ≤ B := fssmGradSqSup_nonneg f g x df dh
  have hsum_η_eq : ∑ n ∈ Finset.range K, η n = ∑ n ∈ Finset.range K, 1 / ((n : ℝ) + 2) ^ p :=
    Finset.sum_congr rfl fun n _ ↦ hη n
  have hsum_pos : 0 < ∑ n ∈ Finset.range K, 1 / ((n : ℝ) + 2) ^ p := by
    rw [← hsum_η_eq]
    exact Finset.sum_pos (fun n _ ↦ hseq.eta_pos n) (Finset.nonempty_range_iff.mpr hK.ne')
  by_cases hf₀ : 0 ≤ f (x 0)
  · set m : ℝ := (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
      (fun n ↦ fractionalRatio f g (x n))
    have htel := two_mul_sum_eta_mul_sub_le_of_f_init_nonneg hT hρ hz hf hf_nonneg hg hmg hg_lb
      hseq hf₀ hx_bdd K
    have hsum_sq_le : ∑ n ∈ Finset.range K, (η n) ^ 2 ≤ 1 / (2 * p - 1) := by
      rw [Finset.sum_congr rfl fun n _ ↦ by rw [hη n]]
      exact sum_range_rpow_two_mul_le hp K
    have hsum_lb : (m - fractionalRatio f g z) * ∑ n ∈ Finset.range K, η n ≤
        ∑ n ∈ Finset.range K, η n * (fractionalRatio f g (x n) - fractionalRatio f g z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Finset.inf'_le _ hn) _) (hseq.eta_pos n).le
    have hmul : (m - fractionalRatio f g z) *
        (2 * g z * ∑ n ∈ Finset.range K, 1 / ((n : ℝ) + 2) ^ p) ≤
        ‖x 0 - z‖ ^ 2 + B * (1 / (2 * p - 1)) := by
      rw [← hsum_η_eq]
      have h2gz_nn : 0 ≤ 2 * g z := by positivity
      have hB_mul : B * ∑ n ∈ Finset.range K, (η n) ^ 2 ≤ B * (1 / (2 * p - 1)) :=
        mul_le_mul_of_nonneg_left hsum_sq_le hB_nn
      linarith [mul_le_mul_of_nonneg_left hsum_lb h2gz_nn]
    rw [← le_div_iff₀ (mul_pos (by positivity) hsum_pos)] at hmul
    refine hmul.trans_eq ?_
    field_simp [hgz_pos.ne', h2p1_pos.ne', hsum_pos.ne']
  · exact (inf_fractionalRatio_sub_nonpos_of_neg_init hz hf_nonneg hmg hg_lb hseq
      (lt_of_not_ge hf₀) hK).trans (by positivity)

/-- Explicit finite-horizon FSSM objective rate (without $x_0 \in \mathrm{im}(T)$) for polynomial
step sizes $\eta_n = 1 / (n + 2)^p$ with $1/2 < p < 1$ and $K > 0$:
$\min_{0 \le n < K} f(x_n)/g(x_n) - f(z)/g(z) \le
\frac{((1 - p)/(2 g(z))) \|x_0 - z\|^2 + B (1 - p)/(2 g(z) (2 p - 1))}{(3/4)^{1-p} - (1/2)^{1-p}}
(K + 3)^{p - 1}$. -/
theorem inf_fractionalRatio_sub_le_rpow_of_lt_one {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ mg p : ℝ} {z : H} {K : ℕ}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη : ∀ n, η n = 1 / ((n : ℝ) + 2) ^ p)
    (hp_low : 1 / 2 < p) (hp_high : p < 1) (hK : 0 < K) :
    (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
        (fun n ↦ fractionalRatio f g (x n)) - fractionalRatio f g z ≤
      (((1 - p) / (2 * g z)) * ‖x 0 - z‖ ^ 2 +
          fssmGradSqSup f g x df dh * (1 - p) / (2 * g z * (2 * p - 1))) /
        ((3 / 4 : ℝ) ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p)) *
        ((K : ℝ) + 3) ^ (p - 1) := by
  have hgz_pos : 0 < g z := hmg.trans_le (hg_lb z ⟨z, Function.mem_fixedPoints_iff.mp hz⟩)
  have h1p_pos : 0 < 1 - p := by linarith
  have h2p1_pos : 0 < 2 * p - 1 := by linarith
  have hd_pos : 0 < (3 / 4 : ℝ) ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p) :=
    rpow_three_quarters_sub_half_pos hp_high
  have hK3_pos : (0 : ℝ) < (K : ℝ) + 3 := by positivity
  have hK3_rpow_pos : 0 < ((K : ℝ) + 3) ^ (1 - p) := Real.rpow_pos_of_pos hK3_pos _
  have hquot := inf_fractionalRatio_sub_le_div_sum hT hρ hz hf hf_nonneg hg hmg hg_lb hseq
    hx_bdd hη hp_low hK
  have hlow := rpow_lower_bound_sum_range (by linarith : 0 < p) hp_high hK
  have hB_nn : 0 ≤ fssmGradSqSup f g x df dh := fssmGradSqSup_nonneg f g x df dh
  have hnum_nn : 0 ≤ ‖x 0 - z‖ ^ 2 / (2 * g z) +
      fssmGradSqSup f g x df dh / (2 * g z * (2 * p - 1)) := by positivity
  have hlow_pos :
      0 < (((3 / 4 : ℝ) ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p)) / (1 - p)) *
        ((K : ℝ) + 3) ^ (1 - p) := by positivity
  have hdiv := hquot.trans (div_le_div_of_nonneg_left hnum_nn hlow_pos hlow)
  refine hdiv.trans_eq ?_
  have hrpow_inv : (((K : ℝ) + 3) ^ (1 - p))⁻¹ = ((K : ℝ) + 3) ^ (p - 1) := by
    rw [← Real.rpow_neg hK3_pos.le, show -(1 - p) = p - 1 by ring]
  rw [div_mul_eq_div_div_swap, div_eq_mul_inv _ (((K : ℝ) + 3) ^ (1 - p)), hrpow_inv]
  field_simp [hgz_pos.ne', h1p_pos.ne', h2p1_pos.ne', hd_pos.ne']

/-- Nonasymptotic $C / K^{1 - p}$ FSSM objective rate (without $x_0 \in \mathrm{im}(T)$) for all
$p > 1/2$ under polynomial step sizes $\eta_n = 1 / (n + 2)^p$: there exists $C \ge 0$ such that
for every $K > 0$, $\min_{0 \le n < K} f(x_n)/g(x_n) - f(z)/g(z) \le C / K^{1 - p}$. -/
theorem exists_inf_fractionalRatio_sub_le_div_rpow {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ mg p : ℝ} {z : H}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη : ∀ n, η n = 1 / ((n : ℝ) + 2) ^ p) (hp : 1 / 2 < p) :
    ∃ C ≥ 0, ∀ K : ℕ, (hk : 0 < K) →
      (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hk.ne')
          (fun n ↦ fractionalRatio f g (x n)) - fractionalRatio f g z ≤
        C / (K : ℝ) ^ (1 - p) := by
  have hgz_pos : 0 < g z := hmg.trans_le (hg_lb z ⟨z, Function.mem_fixedPoints_iff.mp hz⟩)
  have h2p1_pos : 0 < 2 * p - 1 := by linarith
  have hB_nn : 0 ≤ fssmGradSqSup f g x df dh := fssmGradSqSup_nonneg f g x df dh
  rcases lt_or_ge p 1 with hp_lt | hp_ge
  · have h1p_pos : 0 < 1 - p := by linarith
    have hd_pos : 0 < (3 / 4 : ℝ) ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p) :=
      rpow_three_quarters_sub_half_pos hp_lt
    set C : ℝ :=
      (((1 - p) / (2 * g z)) * ‖x 0 - z‖ ^ 2 +
          fssmGradSqSup f g x df dh * (1 - p) / (2 * g z * (2 * p - 1))) /
        ((3 / 4 : ℝ) ^ (1 - p) - (1 / 2 : ℝ) ^ (1 - p))
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    refine ⟨C, hC_nn, fun K hK ↦ ?_⟩
    have hlt1 := inf_fractionalRatio_sub_le_rpow_of_lt_one hT hρ hz hf hf_nonneg hg hmg hg_lb hseq
      hx_bdd hη hp hp_lt hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hK3_pos : (0 : ℝ) < (K : ℝ) + 3 := by linarith
    have hrpow_le : ((K : ℝ) + 3) ^ (p - 1) ≤ 1 / (K : ℝ) ^ (1 - p) := by
      rw [show p - 1 = -(1 - p) by ring, Real.rpow_neg hK3_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hK_pos _)
        (Real.rpow_le_rpow hK_pos.le (by linarith) h1p_pos.le)
    calc (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
            (fun n ↦ fractionalRatio f g (x n)) - fractionalRatio f g z
        ≤ C * ((K : ℝ) + 3) ^ (p - 1) := hlt1
      _ ≤ C * (1 / (K : ℝ) ^ (1 - p)) := mul_le_mul_of_nonneg_left hrpow_le hC_nn
      _ = C / (K : ℝ) ^ (1 - p) := mul_one_div _ _
  · set A : ℝ := ‖x 0 - z‖ ^ 2 / (2 * g z) +
      fssmGradSqSup f g x df dh / (2 * g z * (2 * p - 1))
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    set C : ℝ := A * (2 : ℝ) ^ p
    have hC_nn : 0 ≤ C := mul_nonneg hA_nn (Real.rpow_nonneg zero_le_two _)
    refine ⟨C, hC_nn, fun K hK ↦ ?_⟩
    have hquot := inf_fractionalRatio_sub_le_div_sum hT hρ hz hf hf_nonneg hg hmg hg_lb hseq
      hx_bdd hη hp hK
    have h0_le : 1 / (2 : ℝ) ^ p ≤ ∑ n ∈ Finset.range K, 1 / ((n : ℝ) + 2) ^ p := by
      have h0_mem : 0 ∈ Finset.range K := Finset.mem_range.mpr hK
      have hterm := Finset.single_le_sum
        (fun n _ ↦ by positivity : ∀ n ∈ Finset.range K, (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) ^ p) h0_mem
      simpa only [Nat.cast_zero, zero_add] using hterm
    have h0_pos : 0 < 1 / (2 : ℝ) ^ p := by positivity
    have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two p
    have hle_C : A / (∑ n ∈ Finset.range K, 1 / ((n : ℝ) + 2) ^ p) ≤ C := by
      calc A / (∑ n ∈ Finset.range K, 1 / ((n : ℝ) + 2) ^ p)
          ≤ A / (1 / (2 : ℝ) ^ p) := div_le_div_of_nonneg_left hA_nn h0_pos h0_le
        _ = C := by dsimp only [C]; field_simp [h2p_pos.ne']
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hC_le_div : C ≤ C / (K : ℝ) ^ (1 - p) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), show -(1 - p) = p - 1 by ring]
      exact le_mul_of_one_le_right hC_nn (Real.one_le_rpow hK1 (by linarith))
    exact (hquot.trans hle_C).trans hC_le_div

/-- Asymptotic `IsBigO` formulation of the polynomial-stepsize FSSM objective rate (without
$x_0 \in \mathrm{im}(T)$) for all $p > 1/2$: the positive part of
$\min_{0 \le n < K} f(x_n)/g(x_n) - f(z)/g(z)$ is $O(1 / K^{1 - p})$ as $K \to \infty$. -/
theorem isBigO_inf_fractionalRatio_sub_of_rpow_stepsize {T : H → H} {f g : H → ℝ} {η : ℕ → ℝ}
    {x df dh : ℕ → H} {ρ mg p : ℝ} {z : H}
    (hT : MonotoneOperator.IsStronglyQuasiNonexpansive ρ T) (hρ : 0 ≤ ρ)
    (hz : z ∈ Function.fixedPoints T)
    (hf : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ w ∈ Set.range T, 0 ≤ f w)
    (hg : ConcaveOn ℝ Set.univ g) (hmg : 0 < mg) (hg_lb : ∀ w ∈ Set.range T, mg ≤ g w)
    (hseq : IsFSSMSeq T f g η x df dh)
    (hx_bdd : Bornology.IsBounded (Set.range x))
    (hη : ∀ n, η n = 1 / ((n : ℝ) + 2) ^ p) (hp : 1 / 2 < p) :
    Asymptotics.IsBigO atTop
      (fun K : ℕ ↦ max 0
        (if hK : 0 < K then
          (Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
            (fun n ↦ fractionalRatio f g (x n)) - fractionalRatio f g z
        else 0))
      (fun K : ℕ ↦ 1 / (K : ℝ) ^ (1 - p)) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_inf_fractionalRatio_sub_le_div_rpow hT hρ hz hf hf_nonneg hg hmg
    hg_lb hseq hx_bdd hη hp
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [dite_eq_left hK]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hrpow_pos : 0 < 1 / (K : ℝ) ^ (1 - p) := one_div_pos.mpr (Real.rpow_pos_of_pos hK_pos _)
  have hmax_nn : 0 ≤ max 0 ((Finset.range K).inf' (Finset.nonempty_range_iff.mpr hK.ne')
      (fun n ↦ fractionalRatio f g (x n)) - fractionalRatio f g z) := le_max_left _ _
  rw [Real.norm_of_nonneg hmax_nn, Real.norm_of_nonneg hrpow_pos.le, mul_one_div]
  exact max_le (div_nonneg hC_nn (Real.rpow_pos_of_pos hK_pos _).le) (hC K hK)

end ObjectiveConvergence

end Papers.arxiv_2509_01151
