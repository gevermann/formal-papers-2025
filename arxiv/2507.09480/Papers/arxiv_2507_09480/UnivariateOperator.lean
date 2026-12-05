module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoyou Wang, Yihua Tan, Shiqi Liu,
   "Discrete Differential Principle for Continuous Smooth Function Representation",
   arXiv:2507.09480 (v1), https://arxiv.org/abs/2507.09480. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.09480/README.md.
-/

public import Papers.arxiv_2507_09480.VandermondeInverse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import TauCeti.Analysis.Calculus.Taylor.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Error Bounds for Univariate Discrete Differential Operators and Function Representation

This module formalizes the univariate Lagrange Taylor remainder bridge, nodal interpolation and
polynomial exactness properties, the error bounds for the discrete differential operators at the
origin and at an arbitrary expansion center $x_0$, the local function representation error bound,
the $N \in \{0, 1\}, K = 1/2$ boundary analysis and counterexamples, and concrete non-vacuity
witnesses on the exponential and double-sideband suppressed-carrier modulated benchmark signals from
Wang, Tan, and Liu, *Discrete Differential Principle for Continuous Smooth Function Representation*
(`arXiv:2507.09480v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2507.09480».exists_taylorRemainder_lagrange`: Lagrange mean-value form of the
  degree-$N$ Taylor remainder $R_N(x) = \frac{f^{(N+1)}(\zeta)}{(N+1)!} (x - x_0)^{N+1}$.
* `Papers.«arxiv-2507.09480».abs_taylorRemainder_le` and
  `Papers.«arxiv-2507.09480».abs_taylorRemainder_le_of_ball`: uniform upper bounds on $|R_N(x)|$.
* `Papers.«arxiv-2507.09480».estimatedFuncRepr_eval_sample` and
  `Papers.«arxiv-2507.09480».estimatedTaylorCoeff_eq_taylorCoeff_of_taylorRemainder_eq_zero`:
  exact nodal interpolation and polynomial reproduction when $R_N(x_j) = 0$.
* `Papers.«arxiv-2507.09480».abs_estimatedTaylorCoeff_zero_sub_le` and
  `Papers.«arxiv-2507.09480».abs_estimatedDeriv_zero_sub_le`: error bounds for the estimated
  Taylor coefficients and derivatives at $x_0 = 0$.
* `Papers.«arxiv-2507.09480».abs_estimatedTaylorCoeff_sub_le` and
  `Papers.«arxiv-2507.09480».abs_estimatedDeriv_sub_le`: error bounds for the estimated Taylor
  coefficients and derivatives at an arbitrary expansion point $x_0$.
* `Papers.«arxiv-2507.09480».abs_estimatedDeriv_equidistantNodes_sub_le`: specialization of the
  derivative error bound to the symmetric equidistant grid with $K = N / 2$.
* `Papers.«arxiv-2507.09480».sum_choose_mul_pow_two_mul_add_one_sub`: the binomial identity
  $\sum_{i=0}^N \binom{N}{i} K^{2N+1-i} / N! = K^{N+1}(K+1)^N / N!$.
* `Papers.«arxiv-2507.09480».abs_sub_estimatedFuncRepr_le_of_max`,
  `Papers.«arxiv-2507.09480».abs_sub_estimatedFuncRepr_le_of_one_le`, and
  `Papers.«arxiv-2507.09480».abs_sub_estimatedFuncRepr_le_of_two_le`: error bounds for the local
  function representation $f_N^e$ on $|y - x_0| \le h$.
* `Papers.«arxiv-2507.09480».theorem3_counterexample_N_eq_one_K_eq_half` and
  `Papers.«arxiv-2507.09480».theorem3_counterexample_N_eq_zero_K_eq_half`: concrete
  counterexamples for $N \in \{0, 1\}, K = 1/2, h = 1$ showing that when $N \in \{0, 1\}$ and
  $K < 1$, bounding $|f^{(N+1)}(\zeta)| < M$ only on $|\zeta - x_0| \le K h$ does not control the
  evaluation point $|y - x_0| \le h$.
* `Papers.«arxiv-2507.09480».expTwoX_satisfies_theorem2_and_theorem3` and
  `Papers.«arxiv-2507.09480».dsbModulatedSignal_satisfies_theorems`: joint intended-domain
  non-vacuity witnesses on $f(x) = e^{2x}$ and $f(x) = \sin(x)\sin(10x)$.

## Source correspondence

* Section 2, Equations (2)–(7) (`sn-article.tex`, lines 270–341): truncated Taylor expansion,
  Lagrange remainder, Vandermonde coefficient recovery, and local function representation.
* Section 2.1, Theorem 1 & Appendix C (`sn-article.tex`, lines 840–882, 1474–1549): error bounds
  for Taylor coefficient and derivative estimators at $x_0 = 0$.
* Section 2.1, Theorem 2 & Appendix C (`sn-article.tex`, lines 897–928, 1552–1649): error bounds
  for Taylor coefficient and derivative estimators at an arbitrary point $x_0$.
* Section 2.1, Theorem 3 & Appendix C (`sn-article.tex`, lines 937–978, 1652–1705): error bound
  for the local function representation $f_N^e$.
* Appendix B, Sections B.1 & B.2 (`sn-article.tex`, lines 1105–1335): experimental benchmark
  functions $e^{2x}$ ($N = 10, K = 5, h = 0.5$) and $\sin(x)\sin(10x)$ ($N = 6, K = 3, h = 0.25$).
-/

@[expose] public section

namespace Papers.arxiv_2507_09480

open scoped BigOperators Matrix ContDiff

/-! ### Lagrange Taylor Remainder Bridge, Nodal Interpolation, and Polynomial Exactness -/

/-- Lagrange mean-value form of the degree-$N$ Taylor remainder under pointwise `ContDiffAt`
regularity on the unordered interval between $x_0$ and $x$: for $x_0 \ne x$, there exists $\zeta$
strictly between $x_0$ and $x$ such that
$R_N(x) = \frac{f^{(N+1)}(\zeta)}{(N+1)!} (x - x_0)^{N+1}$. -/
theorem exists_taylorRemainder_lagrange_of_contDiffAt {f : ℝ → ℝ} {x₀ x : ℝ} {N : ℕ}
    (hx : x₀ ≠ x) (hf : ∀ t ∈ Set.uIcc x₀ x, ContDiffAt ℝ (N + 1) f t) :
    ∃ ζ ∈ Set.uIoo x₀ x,
      taylorRemainder f x₀ N x =
        iteratedDeriv (N + 1) f ζ / ((N + 1).factorial : ℝ) * (x - x₀) ^ (N + 1) := by
  obtain ⟨ζ, hζ, hfy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx
    (fun t ht ↦ (hf t ht).contDiffWithinAt)
  rw [TauCeti.taylorWithinEval_uIcc_eq_univ hx
    ((hf x₀ Set.left_mem_uIcc).of_le (mod_cast N.le_succ))] at hfy
  refine ⟨ζ, hζ, ?_⟩
  rw [taylorRemainder_def, truncatedTaylor_eq_taylorWithinEval, hfy, div_mul_eq_mul_div]

/-- Lagrange mean-value form of the degree-$N$ Taylor remainder for a $C^{N+1}$ function on
$\mathbb{R}$: for $x_0 \ne x$, there exists $\zeta$ strictly between $x_0$ and $x$ such that
$R_N(x) = \frac{f^{(N+1)}(\zeta)}{(N+1)!} (x - x_0)^{N+1}$. -/
theorem exists_taylorRemainder_lagrange {f : ℝ → ℝ} {x₀ x : ℝ} {N : ℕ}
    (hx : x₀ ≠ x) (hf : ContDiff ℝ (N + 1) f) :
    ∃ ζ ∈ Set.uIoo x₀ x,
      taylorRemainder f x₀ N x =
        iteratedDeriv (N + 1) f ζ / ((N + 1).factorial : ℝ) * (x - x₀) ^ (N + 1) :=
  exists_taylorRemainder_lagrange_of_contDiffAt hx (fun _ _ ↦ hf.contDiffAt)

/-- Uniform upper bound on the degree-$N$ Taylor remainder when $|f^{(N+1)}(\zeta)| \le M$ between
$x_0$ and $x$: $|R_N(x)| \le M |x - x_0|^{N+1} / (N+1)!$. -/
theorem abs_taylorRemainder_le {f : ℝ → ℝ} {x₀ x M : ℝ} {N : ℕ}
    (hf : ∀ t ∈ Set.uIcc x₀ x, ContDiffAt ℝ (N + 1) f t)
    (hM : ∀ ζ ∈ Set.uIoo x₀ x, |iteratedDeriv (N + 1) f ζ| ≤ M) :
    |taylorRemainder f x₀ N x| ≤
      M * |x - x₀| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  rw [taylorRemainder_def, truncatedTaylor_eq_taylorWithinEval]
  exact TauCeti.abs_sub_taylorWithinEval_le hf hM

private theorem abs_sub_le_of_mem_uIcc {x₀ x ζ : ℝ} (hζ : ζ ∈ Set.uIcc x₀ x) :
    |ζ - x₀| ≤ |x - x₀| := by
  rcases Set.mem_uIcc.mp hζ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
    linarith

/-- Pointwise Taylor remainder bound on a closed ball $|\zeta - x_0| \le R$: if $|x - x_0| \le R$
and $|f^{(N+1)}(\zeta)| \le M$ for all $|\zeta - x_0| \le R$, then
$|R_N(x)| \le M |x - x_0|^{N+1} / (N+1)!$. -/
theorem abs_taylorRemainder_le_mul_pow_of_ball {f : ℝ → ℝ} {x₀ x R M : ℝ} {N : ℕ}
    (hf : ContDiff ℝ (N + 1) f) (hx : |x - x₀| ≤ R)
    (hM : ∀ ζ, |ζ - x₀| ≤ R → |iteratedDeriv (N + 1) f ζ| ≤ M) :
    |taylorRemainder f x₀ N x| ≤
      M * |x - x₀| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  refine abs_taylorRemainder_le (fun _ _ ↦ hf.contDiffAt) (fun ζ hζ ↦ ?_)
  exact hM ζ ((abs_sub_le_of_mem_uIcc (Set.uIoo_subset_uIcc_self hζ)).trans hx)

/-- Ball Taylor remainder bound: if $|x - x_0| \le R$ and $|f^{(N+1)}(\zeta)| \le M$ for all
$|\zeta - x_0| \le R$, then $|R_N(x)| \le M R^{N+1} / (N+1)!$. -/
theorem abs_taylorRemainder_le_of_ball {f : ℝ → ℝ} {x₀ x R M : ℝ} {N : ℕ}
    (hf : ContDiff ℝ (N + 1) f) (hx : |x - x₀| ≤ R)
    (hM : ∀ ζ, |ζ - x₀| ≤ R → |iteratedDeriv (N + 1) f ζ| ≤ M) :
    |taylorRemainder f x₀ N x| ≤
      M * R ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  have hR0 : 0 ≤ R := (abs_nonneg (x - x₀)).trans hx
  have hM0 : 0 ≤ M := by
    have h0 : |x₀ - x₀| ≤ R := by simpa using hR0
    exact (abs_nonneg _).trans (hM x₀ h0)
  refine (abs_taylorRemainder_le_mul_pow_of_ball hf hx hM).trans ?_
  gcongr

/-- When the sample nodes $x_0, \dots, x_N$ are distinct, the shifted Vandermonde system
$W_N a^e = (f(x_j))_{j=0}^N$ holds exactly. -/
theorem vandermondeMatrix_mulVec_estimatedTaylorCoeff (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hx : Function.Injective x) :
    vandermondeMatrix x₀ x *ᵥ estimatedTaylorCoeff f x₀ x = f ∘ x := by
  have hdet : IsUnit (vandermondeMatrix x₀ x).det :=
    isUnit_iff_ne_zero.mpr (det_vandermondeMatrix_ne_zero x₀ hx)
  rw [estimatedTaylorCoeff_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- The local function representation $f_N^e$ interpolates $f$ exactly at every distinct sample
node $x_j$. -/
theorem estimatedFuncRepr_eval_sample (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hx : Function.Injective x) (j : Fin (N + 1)) :
    estimatedFuncRepr f x₀ x (x j) = f (x j) := by
  have h := congr_fun (vandermondeMatrix_mulVec_estimatedTaylorCoeff f x₀ hx) j
  simpa only [estimatedFuncRepr_def, Matrix.mulVec, dotProduct, monomialVec_apply,
    vandermondeMatrix_apply, Function.comp_apply] using h

/-- Polynomial exactness of the Taylor coefficient estimator: if the degree-$N$ Taylor remainder
vanishes at all distinct sample nodes $x_j$, then $a^e_i = a_i$ for every $i = 0, \dots, N$. -/
theorem estimatedTaylorCoeff_eq_taylorCoeff_of_taylorRemainder_eq_zero (f : ℝ → ℝ) (x₀ : ℝ)
    {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : Function.Injective x)
    (hrem : ∀ j : Fin (N + 1), taylorRemainder f x₀ N (x j) = 0) (i : Fin (N + 1)) :
    estimatedTaylorCoeff f x₀ x i = taylorCoeff f x₀ i.1 := by
  have h := estimatedTaylorCoeff_sub_taylorCoeff f x₀ hx i
  have hzero : (fun j : Fin (N + 1) ↦ taylorRemainder f x₀ N (x j)) = 0 := by
    ext j
    exact hrem j
  rw [hzero, Matrix.mulVec_zero, Pi.zero_apply] at h
  linarith

/-- Polynomial exactness of the derivative estimator: if the degree-$N$ Taylor remainder vanishes
at all distinct sample nodes $x_j$, then ${f^{(i)}(x_0)}^e = f^{(i)}(x_0)$ for all
$i = 0, \dots, N$. -/
theorem estimatedDeriv_eq_iteratedDeriv_of_taylorRemainder_eq_zero (f : ℝ → ℝ) (x₀ : ℝ)
    {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : Function.Injective x)
    (hrem : ∀ j : Fin (N + 1), taylorRemainder f x₀ N (x j) = 0) (i : Fin (N + 1)) :
    estimatedDeriv f x₀ x i = iteratedDeriv i.1 f x₀ := by
  have h := estimatedDeriv_sub_iteratedDeriv f x₀ (x := x) i
  rw [estimatedTaylorCoeff_eq_taylorCoeff_of_taylorRemainder_eq_zero f x₀ hx hrem i,
    sub_self, mul_zero] at h
  linarith

/-- Polynomial exactness of the local function representation: if the degree-$N$ Taylor remainder
vanishes at all distinct sample nodes $x_j$, then $f_N^e(y) = f_N(y)$ for all $y \in \mathbb{R}$. -/
theorem estimatedFuncRepr_eq_truncatedTaylor_of_taylorRemainder_eq_zero (f : ℝ → ℝ) (x₀ : ℝ)
    {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : Function.Injective x)
    (hrem : ∀ j : Fin (N + 1), taylorRemainder f x₀ N (x j) = 0) (y : ℝ) :
    estimatedFuncRepr f x₀ x y = truncatedTaylor f x₀ N y := by
  rw [estimatedFuncRepr_eq_sum, truncatedTaylor_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [estimatedTaylorCoeff_eq_taylorCoeff_of_taylorRemainder_eq_zero f x₀ hx hrem i]

/-! ### Error Bounds for the Discrete Differential Operators at $x_0$ and at $0$ -/

private theorem taylorCoeff_error_bound_simplification {N : ℕ} (M K h : ℝ)
    (hh : h ≠ 0) (i : Fin (N + 1)) :
    ((N + 1 : ℕ) : ℝ) *
        (((Nat.choose N i.1 : ℝ) * K ^ (N - i.1) * (h ^ i.1)⁻¹) *
          (M * (K * h) ^ (N + 1) / ((N + 1).factorial : ℝ))) =
      M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
        (N.factorial : ℝ) := by
  have hi : i.1 ≤ N := Fin.is_le i
  have hK_exp : (N - i.1) + (N + 1) = 2 * N + 1 - i.1 := by omega
  have hh_exp : (N + 1 - i.1) + i.1 = N + 1 := by omega
  have hK_pow : K ^ (N - i.1) * K ^ (N + 1) = K ^ (2 * N + 1 - i.1) := by
    rw [← pow_add, hK_exp]
  have hh_pow : h ^ (N + 1) = h ^ (N + 1 - i.1) * h ^ i.1 := by
    rw [← pow_add, hh_exp]
  have hh_ne : h ^ i.1 ≠ 0 := pow_ne_zero _ hh
  have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have hdiv :
      ((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ)) =
        1 / (N.factorial : ℝ) := by
    rw [div_mul_eq_div_div, div_self hN1_ne]
  rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, hh_pow]
  calc ((N + 1 : ℕ) : ℝ) *
        (((Nat.choose N i.1 : ℝ) * K ^ (N - i.1) * (h ^ i.1)⁻¹) *
          (M * (K ^ (N + 1) * (h ^ (N + 1 - i.1) * h ^ i.1)) /
            (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ))))
      = (M * (Nat.choose N i.1 : ℝ) * (K ^ (N - i.1) * K ^ (N + 1)) *
          h ^ (N + 1 - i.1) * (h ^ i.1 * (h ^ i.1)⁻¹)) *
          (((N + 1 : ℕ) : ℝ) / (((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ))) := by ring
    _ = M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
          (N.factorial : ℝ) := by
        rw [hK_pow, mul_inv_cancel₀ hh_ne, mul_one, hdiv, mul_one_div]

private theorem deriv_error_bound_simplification {N : ℕ} (M K h : ℝ) (i : Fin (N + 1)) :
    (i.1.factorial : ℝ) *
        (M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
          (N.factorial : ℝ)) =
      M * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) / ((N - i.1).factorial : ℝ) := by
  have hchoose :
      (Nat.choose N i.1 : ℝ) * (i.1.factorial : ℝ) * ((N - i.1).factorial : ℝ) =
        (N.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Fin.is_le i)
  have hfac_ne : (i.1.factorial : ℝ) * (Nat.choose N i.1 : ℝ) ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) ?_
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Fin.is_le i)).ne'
  rw [← hchoose]
  calc (i.1.factorial : ℝ) *
        (M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
          ((Nat.choose N i.1 : ℝ) * (i.1.factorial : ℝ) * ((N - i.1).factorial : ℝ)))
      = ((i.1.factorial : ℝ) * (Nat.choose N i.1 : ℝ)) *
          (M * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1)) /
          (((i.1.factorial : ℝ) * (Nat.choose N i.1 : ℝ)) *
            ((N - i.1).factorial : ℝ)) := by ring
    _ = M * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) / ((N - i.1).factorial : ℝ) :=
        mul_div_mul_left _ _ hfac_ne

/-- Error bound for the estimated Taylor coefficients at an arbitrary center $x_0$:
if $f$ is $C^{N+1}$, $|f^{(N+1)}(\zeta)| \le M$ on $|\zeta - x_0| \le K h$ with $K, h > 0$,
and the $N + 1$ sample nodes satisfy $|x_r - x_s| \ge h$ ($r \ne s$) and $|x_r - x_0| \le K h$,
then $|a^e_i - a_i| \le \frac{M \binom{N}{i} K^{2N+1-i} h^{N+1-i}}{N!}$. -/
theorem abs_estimatedTaylorCoeff_sub_le {f : ℝ → ℝ} {x₀ K h M : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hf : ContDiff ℝ (N + 1) f) (hK : 0 < K) (hh : 0 < h)
    (hM : ∀ ζ, |ζ - x₀| ≤ K * h → |iteratedDeriv (N + 1) f ζ| ≤ M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h) (i : Fin (N + 1)) :
    |estimatedTaylorCoeff f x₀ x i - taylorCoeff f x₀ i.1| ≤
      M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
        (N.factorial : ℝ) := by
  have hx : Function.Injective x := injective_of_pairwise_dist_ge hh hdist
  have hM0 : 0 ≤ M := by
    have h0 : |x₀ - x₀| ≤ K * h := by
      rw [sub_self, abs_zero]
      exact mul_nonneg hK.le hh.le
    exact (abs_nonneg _).trans (hM x₀ h0)
  rw [estimatedTaylorCoeff_sub_taylorCoeff f x₀ hx i, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin (N + 1), (vandermondeMatrix x₀ x)⁻¹ i j * taylorRemainder f x₀ N (x j)|
      ≤ ∑ j : Fin (N + 1),
          |(vandermondeMatrix x₀ x)⁻¹ i j * taylorRemainder f x₀ N (x j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (N + 1),
          |(vandermondeMatrix x₀ x)⁻¹ i j| * |taylorRemainder f x₀ N (x j)| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ _j : Fin (N + 1),
          ((Nat.choose N i.1 : ℝ) * K ^ (N - i.1) * (h ^ i.1)⁻¹) *
            (M * (K * h) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hW := abs_vandermondeMatrix_inv_apply_le_choose x₀ hh hK.le hdist hbnd i j
        have hR := abs_taylorRemainder_le_of_ball hf (hbnd j) hM
        exact mul_le_mul hW hR (abs_nonneg _) (by positivity)
    _ = ((N + 1 : ℕ) : ℝ) *
          (((Nat.choose N i.1 : ℝ) * K ^ (N - i.1) * (h ^ i.1)⁻¹) *
            (M * (K * h) ^ (N + 1) / ((N + 1).factorial : ℝ))) := by
        simp
    _ = M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
          (N.factorial : ℝ) :=
        taylorCoeff_error_bound_simplification M K h hh.ne' i

/-- Error bound for the estimated derivatives at an arbitrary center $x_0$:
under the hypotheses of `abs_estimatedTaylorCoeff_sub_le`,
$|{f^{(i)}(x_0)}^e - f^{(i)}(x_0)| \le \frac{M K^{2N+1-i} h^{N+1-i}}{(N-i)!}$. -/
theorem abs_estimatedDeriv_sub_le {f : ℝ → ℝ} {x₀ K h M : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hf : ContDiff ℝ (N + 1) f) (hK : 0 < K) (hh : 0 < h)
    (hM : ∀ ζ, |ζ - x₀| ≤ K * h → |iteratedDeriv (N + 1) f ζ| ≤ M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h) (i : Fin (N + 1)) :
    |estimatedDeriv f x₀ x i - iteratedDeriv i.1 f x₀| ≤
      M * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) / ((N - i.1).factorial : ℝ) := by
  rw [estimatedDeriv_sub_iteratedDeriv, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg i.1.factorial),
    ← deriv_error_bound_simplification M K h i]
  exact mul_le_mul_of_nonneg_left
    (abs_estimatedTaylorCoeff_sub_le hf hK hh hM hdist hbnd i)
    (Nat.cast_nonneg _)

/-- Strict-bound variant of `abs_estimatedTaylorCoeff_sub_le` assuming
$|f^{(N+1)}(\zeta)| < M$ for $|\zeta - x_0| \le K h$. -/
theorem abs_estimatedTaylorCoeff_sub_le_of_lt {f : ℝ → ℝ} {x₀ K h M : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hf : ContDiff ℝ (N + 1) f) (hK : 0 < K) (hh : 0 < h)
    (hM : ∀ ζ, |ζ - x₀| ≤ K * h → |iteratedDeriv (N + 1) f ζ| < M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h) (i : Fin (N + 1)) :
    |estimatedTaylorCoeff f x₀ x i - taylorCoeff f x₀ i.1| ≤
      M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
        (N.factorial : ℝ) :=
  abs_estimatedTaylorCoeff_sub_le hf hK hh (fun ζ hζ ↦ (hM ζ hζ).le) hdist hbnd i

/-- Strict-bound variant of `abs_estimatedDeriv_sub_le` assuming
$|f^{(N+1)}(\zeta)| < M$ for $|\zeta - x_0| \le K h$. -/
theorem abs_estimatedDeriv_sub_le_of_lt {f : ℝ → ℝ} {x₀ K h M : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hf : ContDiff ℝ (N + 1) f) (hK : 0 < K) (hh : 0 < h)
    (hM : ∀ ζ, |ζ - x₀| ≤ K * h → |iteratedDeriv (N + 1) f ζ| < M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h) (i : Fin (N + 1)) :
    |estimatedDeriv f x₀ x i - iteratedDeriv i.1 f x₀| ≤
      M * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) / ((N - i.1).factorial : ℝ) :=
  abs_estimatedDeriv_sub_le hf hK hh (fun ζ hζ ↦ (hM ζ hζ).le) hdist hbnd i

/-- Error bound for the estimated Taylor coefficients at the origin $x_0 = 0$:
$|a^e_i - a_i| \le \frac{M \binom{N}{i} K^{2N+1-i} h^{N+1-i}}{N!}$. -/
theorem abs_estimatedTaylorCoeff_zero_sub_le {f : ℝ → ℝ} {K h M : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hf : ContDiff ℝ (N + 1) f) (hK : 0 < K) (hh : 0 < h)
    (hM : ∀ ζ, |ζ| ≤ K * h → |iteratedDeriv (N + 1) f ζ| ≤ M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r| ≤ K * h) (i : Fin (N + 1)) :
    |estimatedTaylorCoeff f 0 x i - taylorCoeff f 0 i.1| ≤
      M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
        (N.factorial : ℝ) := by
  refine abs_estimatedTaylorCoeff_sub_le hf hK hh ?_ hdist ?_ i
  · intro ζ hζ
    simpa only [sub_zero] using hM ζ (by simpa only [sub_zero] using hζ)
  · intro r
    simpa only [sub_zero] using hbnd r

/-- Error bound for the estimated derivatives at the origin $x_0 = 0$:
$|{f^{(i)}(0)}^e - f^{(i)}(0)| \le \frac{M K^{2N+1-i} h^{N+1-i}}{(N-i)!}$. -/
theorem abs_estimatedDeriv_zero_sub_le {f : ℝ → ℝ} {K h M : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hf : ContDiff ℝ (N + 1) f) (hK : 0 < K) (hh : 0 < h)
    (hM : ∀ ζ, |ζ| ≤ K * h → |iteratedDeriv (N + 1) f ζ| ≤ M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r| ≤ K * h) (i : Fin (N + 1)) :
    |estimatedDeriv f 0 x i - iteratedDeriv i.1 f 0| ≤
      M * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) / ((N - i.1).factorial : ℝ) := by
  refine abs_estimatedDeriv_sub_le hf hK hh ?_ hdist ?_ i
  · intro ζ hζ
    simpa only [sub_zero] using hM ζ (by simpa only [sub_zero] using hζ)
  · intro r
    simpa only [sub_zero] using hbnd r

/-- Strict-bound variant of `abs_estimatedTaylorCoeff_zero_sub_le` assuming
$|f^{(N+1)}(\zeta)| < M$ for $|\zeta| \le K h$. -/
theorem abs_estimatedTaylorCoeff_zero_sub_le_of_lt {f : ℝ → ℝ} {K h M : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hf : ContDiff ℝ (N + 1) f) (hK : 0 < K) (hh : 0 < h)
    (hM : ∀ ζ, |ζ| ≤ K * h → |iteratedDeriv (N + 1) f ζ| < M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r| ≤ K * h) (i : Fin (N + 1)) :
    |estimatedTaylorCoeff f 0 x i - taylorCoeff f 0 i.1| ≤
      M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
        (N.factorial : ℝ) :=
  abs_estimatedTaylorCoeff_zero_sub_le hf hK hh (fun ζ hζ ↦ (hM ζ hζ).le) hdist hbnd i

/-- Strict-bound variant of `abs_estimatedDeriv_zero_sub_le` assuming
$|f^{(N+1)}(\zeta)| < M$ for $|\zeta| \le K h$. -/
theorem abs_estimatedDeriv_zero_sub_le_of_lt {f : ℝ → ℝ} {K h M : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hf : ContDiff ℝ (N + 1) f) (hK : 0 < K) (hh : 0 < h)
    (hM : ∀ ζ, |ζ| ≤ K * h → |iteratedDeriv (N + 1) f ζ| < M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r| ≤ K * h) (i : Fin (N + 1)) :
    |estimatedDeriv f 0 x i - iteratedDeriv i.1 f 0| ≤
      M * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) / ((N - i.1).factorial : ℝ) :=
  abs_estimatedDeriv_zero_sub_le hf hK hh (fun ζ hζ ↦ (hM ζ hζ).le) hdist hbnd i

/-- Equidistant sampling specialization ($2 K = N$, $K = N / 2$) of the derivative error bound:
for $N \ge 1$ and $h > 0$, sampling on `equidistantNodes x₀ h N` yields
$|{f^{(i)}(x_0)}^e - f^{(i)}(x_0)| \le \frac{M (N / 2)^{2N+1-i} h^{N+1-i}}{(N-i)!}$. -/
theorem abs_estimatedDeriv_equidistantNodes_sub_le {f : ℝ → ℝ} {x₀ h M : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hf : ContDiff ℝ (N + 1) f) (hh : 0 < h)
    (hM : ∀ ζ, |ζ - x₀| ≤ ((N : ℝ) / 2) * h → |iteratedDeriv (N + 1) f ζ| ≤ M)
    (i : Fin (N + 1)) :
    |estimatedDeriv f x₀ (equidistantNodes x₀ h N) i - iteratedDeriv i.1 f x₀| ≤
      M * ((N : ℝ) / 2) ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
        ((N - i.1).factorial : ℝ) := by
  have hK : 0 < (N : ℝ) / 2 := by
    have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    linarith
  exact abs_estimatedDeriv_sub_le hf hK hh hM
    (pairwise_dist_ge_equidistantNodes x₀ hh.le N)
    (abs_equidistantNodes_sub_le x₀ hh.le N) i

/-! ### Local Function Representation Error Bounds and $N = 1, K = 1/2$ Counterexample -/

/-- Decomposition of the function representation error at $y \in \mathbb{R}$ into the polynomial
coefficient estimation error and the degree-$N$ Taylor remainder:
$f(y) - f_N^e(y) = \sum_{i=0}^N (a_i - a^e_i)(y - x_0)^i + R_N(y)$. -/
theorem sub_estimatedFuncRepr_eq (f : ℝ → ℝ) (x₀ : ℝ) {N : ℕ}
    (x : Fin (N + 1) → ℝ) (y : ℝ) :
    f y - estimatedFuncRepr f x₀ x y =
      (∑ i : Fin (N + 1),
        (taylorCoeff f x₀ i.1 - estimatedTaylorCoeff f x₀ x i) * (y - x₀) ^ i.1) +
        taylorRemainder f x₀ N y := by
  have hsum :
      truncatedTaylor f x₀ N y - estimatedFuncRepr f x₀ x y =
        ∑ i : Fin (N + 1),
          (taylorCoeff f x₀ i.1 - estimatedTaylorCoeff f x₀ x i) * (y - x₀) ^ i.1 := by
    rw [truncatedTaylor_def, estimatedFuncRepr_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← hsum, taylorRemainder_def]
  ring

/-- Binomial summation identity used in the function representation error bound:
$\sum_{i=0}^N \frac{\binom{N}{i} K^{2N+1-i}}{N!} = \frac{K^{N+1}(K+1)^N}{N!}$. -/
theorem sum_choose_mul_pow_two_mul_add_one_sub (N : ℕ) (K : ℝ) :
    (∑ i : Fin (N + 1),
      (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) / (N.factorial : ℝ)) =
        K ^ (N + 1) * (K + 1) ^ N / (N.factorial : ℝ) := by
  have hbinom :
      (∑ i : Fin (N + 1), (Nat.choose N i.1 : ℝ) * K ^ (N - i.1)) = (K + 1) ^ N := by
    have hrange :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (Nat.choose N i : ℝ) * K ^ (N - i)) (N + 1)
    rw [hrange, add_comm K 1, add_pow 1 K N]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, one_mul, mul_comm]
  rw [← Finset.sum_div, ← hbinom, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 ≤ N := Fin.is_le i
  have hexp : 2 * N + 1 - i.1 = (N + 1) + (N - i.1) := by omega
  rw [hexp, pow_add]
  ring

/-- Function representation error bound valid for all $N \in \mathbb{N}$ when
$|f^{(N+1)}(\zeta)| \le M$ holds on $|\zeta - x_0| \le \max(K, 1) h$:
for $|y - x_0| \le h$,
$|f(y) - f_N^e(y)| \le M h^{N+1} \left(\frac{K^{N+1}(K+1)^N}{N!} + \frac{1}{(N+1)!}\right)$. -/
theorem abs_sub_estimatedFuncRepr_le_of_max {f : ℝ → ℝ} {x₀ K h M y : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hf : ContDiff ℝ (N + 1) f) (hK : 0 < K) (hh : 0 < h)
    (hM : ∀ ζ, |ζ - x₀| ≤ max K 1 * h → |iteratedDeriv (N + 1) f ζ| ≤ M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h)
    (hy : |y - x₀| ≤ h) :
    |f y - estimatedFuncRepr f x₀ x y| ≤
      M * h ^ (N + 1) *
        (K ^ (N + 1) * (K + 1) ^ N / (N.factorial : ℝ) +
          1 / ((N + 1).factorial : ℝ)) := by
  have hMK : ∀ ζ, |ζ - x₀| ≤ K * h → |iteratedDeriv (N + 1) f ζ| ≤ M := by
    intro ζ hζ
    refine hM ζ (hζ.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left K 1) hh.le
  have hMh : ∀ ζ, |ζ - x₀| ≤ h → |iteratedDeriv (N + 1) f ζ| ≤ M := by
    intro ζ hζ
    refine hM ζ (hζ.trans ?_)
    have h1 : 1 * h ≤ max K 1 * h := mul_le_mul_of_nonneg_right (le_max_right K 1) hh.le
    simpa only [one_mul] using h1
  have hM0 : 0 ≤ M := by
    have h0 : |x₀ - x₀| ≤ h := by
      rw [sub_self, abs_zero]
      exact hh.le
    exact (abs_nonneg _).trans (hMh x₀ h0)
  rw [sub_estimatedFuncRepr_eq f x₀ x y]
  have hterm1 :
      |∑ i : Fin (N + 1),
          (taylorCoeff f x₀ i.1 - estimatedTaylorCoeff f x₀ x i) * (y - x₀) ^ i.1| ≤
        M * h ^ (N + 1) * (K ^ (N + 1) * (K + 1) ^ N / (N.factorial : ℝ)) := by
    calc |∑ i : Fin (N + 1),
            (taylorCoeff f x₀ i.1 - estimatedTaylorCoeff f x₀ x i) * (y - x₀) ^ i.1|
        ≤ ∑ i : Fin (N + 1),
            |(taylorCoeff f x₀ i.1 - estimatedTaylorCoeff f x₀ x i) * (y - x₀) ^ i.1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (N + 1),
            |estimatedTaylorCoeff f x₀ x i - taylorCoeff f x₀ i.1| * |y - x₀| ^ i.1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_sub_comm, abs_pow]
      _ ≤ ∑ i : Fin (N + 1),
            (M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
              (N.factorial : ℝ)) * h ^ i.1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have ha := abs_estimatedTaylorCoeff_sub_le hf hK hh hMK hdist hbnd i
          have hyi : |y - x₀| ^ i.1 ≤ h ^ i.1 :=
            pow_le_pow_left₀ (abs_nonneg _) hy i.1
          exact mul_le_mul ha hyi (pow_nonneg (abs_nonneg _) _) (by positivity)
      _ = M * h ^ (N + 1) *
            (∑ i : Fin (N + 1),
              (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) / (N.factorial : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : i.1 ≤ N := Fin.is_le i
          have hexp : (N + 1 - i.1) + i.1 = N + 1 := by omega
          have hpow : h ^ (N + 1 - i.1) * h ^ i.1 = h ^ (N + 1) := by
            rw [← pow_add, hexp]
          calc (M * (Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) * h ^ (N + 1 - i.1) /
                (N.factorial : ℝ)) * h ^ i.1
              = M * (h ^ (N + 1 - i.1) * h ^ i.1) *
                  ((Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) /
                    (N.factorial : ℝ)) := by ring
            _ = M * h ^ (N + 1) *
                  ((Nat.choose N i.1 : ℝ) * K ^ (2 * N + 1 - i.1) /
                    (N.factorial : ℝ)) := by rw [hpow]
      _ = M * h ^ (N + 1) * (K ^ (N + 1) * (K + 1) ^ N / (N.factorial : ℝ)) := by
          rw [sum_choose_mul_pow_two_mul_add_one_sub]
  have hterm2 :
      |taylorRemainder f x₀ N y| ≤
        M * h ^ (N + 1) * (1 / ((N + 1).factorial : ℝ)) := by
    have hR := abs_taylorRemainder_le_of_ball hf hy hMh
    simpa only [mul_one_div] using hR
  calc |(∑ i : Fin (N + 1),
          (taylorCoeff f x₀ i.1 - estimatedTaylorCoeff f x₀ x i) * (y - x₀) ^ i.1) +
          taylorRemainder f x₀ N y|
      ≤ |∑ i : Fin (N + 1),
          (taylorCoeff f x₀ i.1 - estimatedTaylorCoeff f x₀ x i) * (y - x₀) ^ i.1| +
          |taylorRemainder f x₀ N y| := abs_add_le _ _
    _ ≤ M * h ^ (N + 1) * (K ^ (N + 1) * (K + 1) ^ N / (N.factorial : ℝ)) +
          M * h ^ (N + 1) * (1 / ((N + 1).factorial : ℝ)) :=
        add_le_add hterm1 hterm2
    _ = M * h ^ (N + 1) *
          (K ^ (N + 1) * (K + 1) ^ N / (N.factorial : ℝ) +
            1 / ((N + 1).factorial : ℝ)) := by ring

/-- Function representation error bound when $K \ge 1$ and $|f^{(N+1)}(\zeta)| \le M$ on
$|\zeta - x_0| \le K h$. -/
theorem abs_sub_estimatedFuncRepr_le_of_one_le {f : ℝ → ℝ} {x₀ K h M y : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hf : ContDiff ℝ (N + 1) f) (hK : 1 ≤ K) (hh : 0 < h)
    (hM : ∀ ζ, |ζ - x₀| ≤ K * h → |iteratedDeriv (N + 1) f ζ| ≤ M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h)
    (hy : |y - x₀| ≤ h) :
    |f y - estimatedFuncRepr f x₀ x y| ≤
      M * h ^ (N + 1) *
        (K ^ (N + 1) * (K + 1) ^ N / (N.factorial : ℝ) +
          1 / ((N + 1).factorial : ℝ)) := by
  refine abs_sub_estimatedFuncRepr_le_of_max hf (by linarith) hh ?_ hdist hbnd hy
  rwa [max_eq_left hK]

/-- Function representation error bound for all $N \ge 2$ under the paper's exact hypotheses
($K > 0$, $h > 0$, $|f^{(N+1)}(\zeta)| \le M$ on $|\zeta - x_0| \le K h$): the condition $K \ge 1$
follows automatically from the node-packing inequality $(N : \mathbb{R}) \le 2 K$. -/
theorem abs_sub_estimatedFuncRepr_le_of_two_le {f : ℝ → ℝ} {x₀ K h M y : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hN : 2 ≤ N) (hf : ContDiff ℝ (N + 1) f) (hh : 0 < h)
    (hM : ∀ ζ, |ζ - x₀| ≤ K * h → |iteratedDeriv (N + 1) f ζ| ≤ M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h)
    (hy : |y - x₀| ≤ h) :
    |f y - estimatedFuncRepr f x₀ x y| ≤
      M * h ^ (N + 1) *
        (K ^ (N + 1) * (K + 1) ^ N / (N.factorial : ℝ) +
          1 / ((N + 1).factorial : ℝ)) := by
  have hK1 : 1 ≤ K := one_le_of_two_le_of_pairwise_dist_ge hN hh hdist hbnd
  exact abs_sub_estimatedFuncRepr_le_of_one_le hf hK1 hh hM hdist hbnd hy

/-- Strict-bound variant of `abs_sub_estimatedFuncRepr_le_of_two_le` assuming
$|f^{(N+1)}(\zeta)| < M$ for $|\zeta - x_0| \le K h$. -/
theorem abs_sub_estimatedFuncRepr_le_of_two_le_of_lt {f : ℝ → ℝ} {x₀ K h M y : ℝ} {N : ℕ}
    {x : Fin (N + 1) → ℝ} (hN : 2 ≤ N) (hf : ContDiff ℝ (N + 1) f) (hh : 0 < h)
    (hM : ∀ ζ, |ζ - x₀| ≤ K * h → |iteratedDeriv (N + 1) f ζ| < M)
    (hdist : ∀ r s, r ≠ s → h ≤ |x r - x s|)
    (hbnd : ∀ r, |x r - x₀| ≤ K * h)
    (hy : |y - x₀| ≤ h) :
    |f y - estimatedFuncRepr f x₀ x y| ≤
      M * h ^ (N + 1) *
        (K ^ (N + 1) * (K + 1) ^ N / (N.factorial : ℝ) +
          1 / ((N + 1).factorial : ℝ)) :=
  abs_sub_estimatedFuncRepr_le_of_two_le hN hf hh (fun ζ hζ ↦ (hM ζ hζ).le) hdist hbnd hy

/-- Equidistant sampling specialization ($2 K = N$, $K = N / 2$) of the function representation
error bound for $N \ge 2$. -/
theorem abs_sub_estimatedFuncRepr_equidistantNodes_le {f : ℝ → ℝ} {x₀ h M y : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hf : ContDiff ℝ (N + 1) f) (hh : 0 < h)
    (hM : ∀ ζ, |ζ - x₀| ≤ ((N : ℝ) / 2) * h → |iteratedDeriv (N + 1) f ζ| ≤ M)
    (hy : |y - x₀| ≤ h) :
    |f y - estimatedFuncRepr f x₀ (equidistantNodes x₀ h N) y| ≤
      M * h ^ (N + 1) *
        (((N : ℝ) / 2) ^ (N + 1) * ((N : ℝ) / 2 + 1) ^ N / (N.factorial : ℝ) +
          1 / ((N + 1).factorial : ℝ)) :=
  abs_sub_estimatedFuncRepr_le_of_two_le hN hf hh hM
    (pairwise_dist_ge_equidistantNodes x₀ hh.le N)
    (abs_equidistantNodes_sub_le x₀ hh.le N) hy

private theorem iteratedDeriv_two_pow_eight (ζ : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ 8) ζ = 56 * ζ ^ 6 := by
  have h1 : deriv (fun t : ℝ ↦ t ^ 8) = fun t : ℝ ↦ 8 * t ^ 7 := by
    ext t
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 8) ((8 : ℕ) * t ^ (8 - 1) * 1) t :=
      HasDerivAt.pow (hasDerivAt_id t) 8
    rw [hd.deriv]
    ring
  have h2 : deriv (fun t : ℝ ↦ 8 * t ^ 7) ζ = 56 * ζ ^ 6 := by
    have hd : HasDerivAt (fun t : ℝ ↦ 8 * t ^ 7) ((8 : ℝ) * ((7 : ℕ) * ζ ^ (7 - 1) * 1)) ζ :=
      (HasDerivAt.pow (hasDerivAt_id ζ) 7).const_mul (8 : ℝ)
    rw [hd.deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]

private theorem estimatedFuncRepr_pow_eight_equidistantNodes_one (y : ℝ) :
    estimatedFuncRepr (fun t : ℝ ↦ t ^ 8) 0 (equidistantNodes 0 1 1) y = 1 / 256 := by
  let W := vandermondeMatrix 0 (equidistantNodes 0 1 1)
  have hx : Function.Injective (equidistantNodes 0 1 1) :=
    injective_equidistantNodes 0 one_ne_zero 1
  have hdet : IsUnit W.det := isUnit_iff_ne_zero.mpr (det_vandermondeMatrix_ne_zero 0 hx)
  have hmul : W *ᵥ ![(1 / 256 : ℝ), 0] = (fun t : ℝ ↦ t ^ 8) ∘ equidistantNodes 0 1 1 := by
    ext j
    fin_cases j <;>
      simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hae : estimatedTaylorCoeff (fun t : ℝ ↦ t ^ 8) 0 (equidistantNodes 0 1 1) =
      ![(1 / 256 : ℝ), 0] := by
    rw [estimatedTaylorCoeff_def, ← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [estimatedFuncRepr_eq_sum, hae, Fin.sum_univ_two]
  norm_num

/-- Counterexample for $N = 1, K = 1/2$ showing that when $N = 1$ and $K \in [1/2, 1)$, bounding
$|f''(\zeta)| < M$ only on $|\zeta - x_0| \le K h$ does not suffice for the function representation
bound at $|y - x_0| \le h$: for $x_0 = 0, h = 1, K = 1/2, M = 1$, equidistant sample nodes
$x = (-1/2, 1/2)$, $f(t) = t^8$, and $y = 1$, all verbatim hypotheses hold (with
$|f''(\zeta)| = 56 \zeta^6 \le 7/8 < 1$ on $|\zeta| \le 1/2$), yet
$|f(1) - f_1^e(1)| = 255 / 256 > 7 / 8$. -/
theorem theorem3_counterexample_N_eq_one_K_eq_half :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ t ^ 8) ∧
    ((0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1) ∧
    (∀ ζ : ℝ, |ζ - 0| ≤ (1 / 2 : ℝ) * 1 →
      |iteratedDeriv (1 + 1) (fun t : ℝ ↦ t ^ 8) ζ| < 1) ∧
    (∀ r s : Fin (1 + 1), r ≠ s →
      (1 : ℝ) ≤ |equidistantNodes 0 1 1 r - equidistantNodes 0 1 1 s|) ∧
    (∀ r : Fin (1 + 1), |equidistantNodes 0 1 1 r - 0| ≤ (1 / 2 : ℝ) * 1) ∧
    |(1 : ℝ) - 0| ≤ 1 ∧
    (1 : ℝ) * (1 : ℝ) ^ (1 + 1) *
      ((1 / 2 : ℝ) ^ (1 + 1) * ((1 / 2 : ℝ) + 1) ^ 1 / (Nat.factorial 1 : ℝ) +
        1 / (Nat.factorial (1 + 1) : ℝ)) <
      |(1 : ℝ) ^ 8 - estimatedFuncRepr (fun t : ℝ ↦ t ^ 8) 0 (equidistantNodes 0 1 1) 1| := by
  refine ⟨contDiff_id.pow 8, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, by norm_num, ?_⟩
  · intro ζ hζ
    rw [sub_zero, mul_one] at hζ
    rw [iteratedDeriv_two_pow_eight, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 56),
      abs_pow]
    have hpow : |ζ| ^ 6 ≤ (1 / 2 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (abs_nonneg ζ) hζ 6
    linarith
  · exact pairwise_dist_ge_equidistantNodes 0 (by norm_num) 1
  · intro r
    simpa using abs_equidistantNodes_sub_le 0 (by norm_num : (0 : ℝ) ≤ 1) 1 r
  · rw [estimatedFuncRepr_pow_eight_equidistantNodes_one]
    norm_num [Nat.factorial]

private theorem iteratedDeriv_one_pow_four (ζ : ℝ) :
    iteratedDeriv 1 (fun t : ℝ ↦ (7 / 4 : ℝ) * t ^ 4) ζ = 7 * ζ ^ 3 := by
  rw [iteratedDeriv_one]
  have hd : HasDerivAt (fun t : ℝ ↦ (7 / 4 : ℝ) * t ^ 4)
      ((7 / 4 : ℝ) * ((4 : ℕ) * ζ ^ (4 - 1) * 1)) ζ :=
    (HasDerivAt.pow (hasDerivAt_id ζ) 4).const_mul (7 / 4 : ℝ)
  rw [hd.deriv]
  ring

private theorem estimatedFuncRepr_pow_four_equidistantNodes_zero (y : ℝ) :
    estimatedFuncRepr (fun t : ℝ ↦ (7 / 4 : ℝ) * t ^ 4) 0 (equidistantNodes 0 1 0) y = 0 := by
  let W := vandermondeMatrix 0 (equidistantNodes 0 1 0)
  have hx : Function.Injective (equidistantNodes 0 1 0) :=
    injective_equidistantNodes 0 one_ne_zero 0
  have hdet : IsUnit W.det := isUnit_iff_ne_zero.mpr (det_vandermondeMatrix_ne_zero 0 hx)
  have hmul : W *ᵥ ![0] = (fun t : ℝ ↦ (7 / 4 : ℝ) * t ^ 4) ∘ equidistantNodes 0 1 0 := by
    ext j
    fin_cases j
    simp [W, Matrix.mulVec, dotProduct]
  have hae : estimatedTaylorCoeff (fun t : ℝ ↦ (7 / 4 : ℝ) * t ^ 4) 0
      (equidistantNodes 0 1 0) = ![0] := by
    rw [estimatedTaylorCoeff_def, ← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [estimatedFuncRepr_eq_sum, hae, Fin.sum_univ_one]
  simp

/-- Counterexample for $N = 0, K = 1/2$ showing that when $N = 0$ and $K \in [1/2, 1)$, bounding
$|f'(\zeta)| < M$ only on $|\zeta - x_0| \le K h$ does not suffice for the function representation
bound at $|y - x_0| \le h$: for $x_0 = 0, h = 1, K = 1/2, M = 1$, single sample node $x_0 = 0$,
$f(t) = \frac{7}{4} t^4$, and $y = 1$, all verbatim hypotheses hold (with
$|f'(\zeta)| = 7 |\zeta|^3 \le 7/8 < 1$ on $|\zeta| \le 1/2$), yet
$|f(1) - f_0^e(1)| = 7 / 4 > 3 / 2$. -/
theorem theorem3_counterexample_N_eq_zero_K_eq_half :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ (7 / 4 : ℝ) * t ^ 4) ∧
    ((0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1) ∧
    (∀ ζ : ℝ, |ζ - 0| ≤ (1 / 2 : ℝ) * 1 →
      |iteratedDeriv (0 + 1) (fun t : ℝ ↦ (7 / 4 : ℝ) * t ^ 4) ζ| < 1) ∧
    (∀ r s : Fin (0 + 1), r ≠ s →
      (1 : ℝ) ≤ |equidistantNodes 0 1 0 r - equidistantNodes 0 1 0 s|) ∧
    (∀ r : Fin (0 + 1), |equidistantNodes 0 1 0 r - 0| ≤ (1 / 2 : ℝ) * 1) ∧
    |(1 : ℝ) - 0| ≤ 1 ∧
    (1 : ℝ) * (1 : ℝ) ^ (0 + 1) *
      ((1 / 2 : ℝ) ^ (0 + 1) * ((1 / 2 : ℝ) + 1) ^ 0 / (Nat.factorial 0 : ℝ) +
        1 / (Nat.factorial (0 + 1) : ℝ)) <
      |(7 / 4 : ℝ) * (1 : ℝ) ^ 4 -
        estimatedFuncRepr (fun t : ℝ ↦ (7 / 4 : ℝ) * t ^ 4) 0
          (equidistantNodes 0 1 0) 1| := by
  refine ⟨contDiff_const.mul (contDiff_id.pow 4), ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_,
    by norm_num, ?_⟩
  · intro ζ hζ
    rw [sub_zero, mul_one] at hζ
    rw [zero_add, iteratedDeriv_one_pow_four, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7),
      abs_pow]
    have hpow : |ζ| ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg ζ) hζ 3
    linarith
  · intro r s hrs
    fin_cases r; fin_cases s; exact absurd rfl hrs
  · intro r
    fin_cases r
    simp [equidistantNodes_apply]
  · rw [estimatedFuncRepr_pow_four_equidistantNodes_zero]
    norm_num [Nat.factorial]

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses (Appendix B.1 & B.2) -/

/-- The exponential benchmark signal $f(x) = e^{2x}$. -/
noncomputable def expTwoX (x : ℝ) : ℝ :=
  Real.exp (2 * x)

theorem expTwoX_def (x : ℝ) :
    expTwoX x = Real.exp (2 * x) := rfl

@[simp, grind =]
theorem expTwoX_zero :
    expTwoX 0 = 1 := by
  simp [expTwoX]

/-- The exponential benchmark signal $f(x) = e^{2x}$ is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_expTwoX {n : WithTop ℕ∞} :
    ContDiff ℝ n expTwoX :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

theorem deriv_expTwoX :
    deriv expTwoX = fun x ↦ (2 : ℝ) * expTwoX x := by
  ext x
  have hd : HasDerivAt expTwoX (Real.exp (2 * x) * (2 * 1)) x := by
    unfold expTwoX
    exact ((hasDerivAt_id x).const_mul (2 : ℝ)).exp
  rw [hd.deriv]
  simp [expTwoX, mul_comm]

/-- Closed-form $n$-th derivative of $f(x) = e^{2x}$:
$f^{(n)}(x) = 2^n e^{2x}$. -/
theorem iteratedDeriv_expTwoX (n : ℕ) (x : ℝ) :
    iteratedDeriv n expTwoX x = (2 : ℝ) ^ n * Real.exp (2 * x) := by
  induction n with
  | zero => simp [expTwoX]
  | succ n ih =>
    rw [iteratedDeriv_succ', deriv_expTwoX,
      iteratedDeriv_const_mul _ (contDiff_expTwoX (n := n)).contDiffAt,
      ih, pow_succ']
    ring

/-- Upper bound on the $n$-th derivative of $e^{2x}$ on any closed interval $|x| \le R$:
$|f^{(n)}(x)| \le 2^n e^{2 R}$. -/
theorem abs_iteratedDeriv_expTwoX_le (n : ℕ) {x R : ℝ} (hx : |x| ≤ R) :
    |iteratedDeriv n expTwoX x| ≤ (2 : ℝ) ^ n * Real.exp (2 * R) := by
  rw [iteratedDeriv_expTwoX, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
    abs_of_pos (Real.exp_pos _)]
  have hle : x ≤ R := (le_abs_self x).trans hx
  gcongr

/-- Concrete joint non-vacuity witness on the exponential benchmark configuration
($f(x) = e^{2x}$, $N = 10$ giving $11$ equidistant sample points on $[-2.5, 2.5]$ with
$K = 5, h = 1/2$, and $M = 2^{11} e^5$): all hypotheses and conclusions of the differential
operator error bounds and the local function representation error bound hold simultaneously. -/
theorem expTwoX_satisfies_theorem2_and_theorem3 :
    ContDiff ℝ (10 + 1) expTwoX ∧
    (∀ ζ : ℝ, |ζ - 0| ≤ (5 : ℝ) * (1 / 2) →
      |iteratedDeriv (10 + 1) expTwoX ζ| ≤ (2 : ℝ) ^ 11 * Real.exp 5) ∧
    (∀ r s : Fin (10 + 1), r ≠ s →
      (1 / 2 : ℝ) ≤
        |equidistantNodes 0 (1 / 2) 10 r - equidistantNodes 0 (1 / 2) 10 s|) ∧
    (∀ r : Fin (10 + 1),
      |equidistantNodes 0 (1 / 2) 10 r - 0| ≤ (5 : ℝ) * (1 / 2)) ∧
    (∀ i : Fin (10 + 1),
      |estimatedDeriv expTwoX 0 (equidistantNodes 0 (1 / 2) 10) i -
          iteratedDeriv i.1 expTwoX 0| ≤
        ((2 : ℝ) ^ 11 * Real.exp 5) * (5 : ℝ) ^ (2 * 10 + 1 - i.1) *
          (1 / 2 : ℝ) ^ (10 + 1 - i.1) / ((10 - i.1).factorial : ℝ)) ∧
    (∀ y : ℝ, |y - 0| ≤ (1 / 2 : ℝ) →
      |expTwoX y - estimatedFuncRepr expTwoX 0 (equidistantNodes 0 (1 / 2) 10) y| ≤
        ((2 : ℝ) ^ 11 * Real.exp 5) * (1 / 2 : ℝ) ^ (10 + 1) *
          ((5 : ℝ) ^ (10 + 1) * ((5 : ℝ) + 1) ^ 10 / (Nat.factorial 10 : ℝ) +
            1 / (Nat.factorial (10 + 1) : ℝ))) := by
  have hM : ∀ ζ : ℝ, |ζ - 0| ≤ (5 : ℝ) * (1 / 2) →
      |iteratedDeriv (10 + 1) expTwoX ζ| ≤ (2 : ℝ) ^ 11 * Real.exp 5 := by
    intro ζ hζ
    rw [sub_zero] at hζ
    have h := abs_iteratedDeriv_expTwoX_le 11 hζ
    have h5 : (2 : ℝ) * ((5 : ℝ) * (1 / 2)) = 5 := by norm_num
    rwa [h5] at h
  have hdist := pairwise_dist_ge_equidistantNodes 0 (by norm_num : (0 : ℝ) ≤ 1 / 2) 10
  have hbnd : ∀ r : Fin (10 + 1),
      |equidistantNodes 0 (1 / 2) 10 r - 0| ≤ (5 : ℝ) * (1 / 2) := by
    intro r
    exact (abs_equidistantNodes_sub_le 0 (by norm_num : (0 : ℝ) ≤ 1 / 2) 10 r).trans
      (by norm_num)
  refine ⟨contDiff_expTwoX, hM, hdist, hbnd, ?_, ?_⟩
  · intro i
    exact abs_estimatedDeriv_sub_le contDiff_expTwoX (by norm_num) (by norm_num)
      hM hdist hbnd i
  · intro y hy
    exact abs_sub_estimatedFuncRepr_le_of_two_le (by omega) contDiff_expTwoX
      (by norm_num) hM hdist hbnd hy

/-- The double-sideband suppressed-carrier (DSB-SC) modulated signal
$f(x) = \sin(x)\sin(10x)$. -/
noncomputable def dsbModulatedSignal (x : ℝ) : ℝ :=
  Real.sin x * Real.sin (10 * x)

theorem dsbModulatedSignal_def (x : ℝ) :
    dsbModulatedSignal x = Real.sin x * Real.sin (10 * x) := rfl

@[simp, grind =]
theorem dsbModulatedSignal_zero :
    dsbModulatedSignal 0 = 0 := by
  simp [dsbModulatedSignal]

/-- The DSB-SC modulated signal $f(x) = \sin(x)\sin(10x)$ is smooth ($C^\infty$) on
$\mathbb{R}$. -/
theorem contDiff_dsbModulatedSignal {n : WithTop ℕ∞} :
    ContDiff ℝ n dsbModulatedSignal :=
  Real.contDiff_sin.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Trigonometric product-to-sum decomposition of the DSB-SC modulated signal:
$\sin(x)\sin(10x) = \frac{1}{2}\cos(9x) - \frac{1}{2}\cos(11x)$. -/
theorem dsbModulatedSignal_eq_sub_cos (x : ℝ) :
    dsbModulatedSignal x = (1 / 2 : ℝ) * Real.cos (9 * x) - (1 / 2 : ℝ) * Real.cos (11 * x) := by
  have h1 : (9 : ℝ) * x = 10 * x - x := by ring
  have h2 : (11 : ℝ) * x = 10 * x + x := by ring
  rw [dsbModulatedSignal, h1, h2, Real.cos_sub, Real.cos_add]
  ring

private theorem deriv_cos_const_mul (c : ℝ) :
    deriv (fun x : ℝ ↦ Real.cos (c * x)) = fun x : ℝ ↦ -c * Real.sin (c * x) := by
  ext x
  have hd : HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-Real.sin (c * x) * (c * 1)) x :=
    ((hasDerivAt_id x).const_mul c).cos
  rw [hd.deriv]
  ring

private theorem deriv_sin_const_mul (c : ℝ) :
    deriv (fun x : ℝ ↦ Real.sin (c * x)) = fun x : ℝ ↦ c * Real.cos (c * x) := by
  ext x
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (Real.cos (c * x) * (c * 1)) x :=
    ((hasDerivAt_id x).const_mul c).sin
  rw [hd.deriv]
  ring

private theorem abs_iteratedDeriv_cos_and_sin_const_mul_le (c : ℝ) :
    ∀ (n : ℕ) (x : ℝ),
      |iteratedDeriv n (fun t : ℝ ↦ Real.cos (c * t)) x| ≤ |c| ^ n ∧
      |iteratedDeriv n (fun t : ℝ ↦ Real.sin (c * t)) x| ≤ |c| ^ n
  | 0, x => by
      simp [Real.abs_cos_le_one, Real.abs_sin_le_one]
  | n + 1, x => by
      obtain ⟨hcos, hsin⟩ := abs_iteratedDeriv_cos_and_sin_const_mul_le c n x
      have hsin_cd : ContDiffAt ℝ n (fun t : ℝ ↦ Real.sin (c * t)) x :=
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt
      have hcos_cd : ContDiffAt ℝ n (fun t : ℝ ↦ Real.cos (c * t)) x :=
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt
      have h1 : iteratedDeriv (n + 1) (fun t : ℝ ↦ Real.cos (c * t)) x =
          -c * iteratedDeriv n (fun t : ℝ ↦ Real.sin (c * t)) x := by
        rw [iteratedDeriv_succ', deriv_cos_const_mul, iteratedDeriv_const_mul _ hsin_cd]
      have h2 : iteratedDeriv (n + 1) (fun t : ℝ ↦ Real.sin (c * t)) x =
          c * iteratedDeriv n (fun t : ℝ ↦ Real.cos (c * t)) x := by
        rw [iteratedDeriv_succ', deriv_sin_const_mul, iteratedDeriv_const_mul _ hcos_cd]
      constructor
      · rw [h1, abs_mul, abs_neg, pow_succ']
        exact mul_le_mul_of_nonneg_left hsin (abs_nonneg c)
      · rw [h2, abs_mul, pow_succ']
        exact mul_le_mul_of_nonneg_left hcos (abs_nonneg c)

/-- Uniform global upper bound on the $n$-th derivative of $f(x) = \sin(x)\sin(10x)$:
$|f^{(n)}(x)| \le \frac{9^n + 11^n}{2}$ for all $x \in \mathbb{R}$. -/
theorem abs_iteratedDeriv_dsbModulatedSignal_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv n dsbModulatedSignal x| ≤ ((9 : ℝ) ^ n + (11 : ℝ) ^ n) / 2 := by
  have hfun : dsbModulatedSignal =
      (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (9 * t)) -
        (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (11 * t)) := by
    ext t
    exact dsbModulatedSignal_eq_sub_cos t
  have hcos9 : ContDiff ℝ n (fun t : ℝ ↦ Real.cos (9 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hcos11 : ContDiff ℝ n (fun t : ℝ ↦ Real.cos (11 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hc9 : ContDiff ℝ n (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (9 * t)) :=
    contDiff_const.mul hcos9
  have hc11 : ContDiff ℝ n (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (11 * t)) :=
    contDiff_const.mul hcos11
  have hsub : iteratedDeriv n dsbModulatedSignal x =
      (1 / 2 : ℝ) * iteratedDeriv n (fun t : ℝ ↦ Real.cos (9 * t)) x -
        (1 / 2 : ℝ) * iteratedDeriv n (fun t : ℝ ↦ Real.cos (11 * t)) x := by
    rw [hfun, ← iteratedDerivWithin_univ,
      iteratedDerivWithin_sub (Set.mem_univ x) uniqueDiffOn_univ
        hc9.contDiffWithinAt hc11.contDiffWithinAt,
      iteratedDerivWithin_univ, iteratedDerivWithin_univ,
      iteratedDeriv_const_mul _ hcos9.contDiffAt,
      iteratedDeriv_const_mul _ hcos11.contDiffAt]
  have hb9 : |iteratedDeriv n (fun t : ℝ ↦ Real.cos (9 * t)) x| ≤ (9 : ℝ) ^ n := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 9)] using
      (abs_iteratedDeriv_cos_and_sin_const_mul_le 9 n x).1
  have hb11 : |iteratedDeriv n (fun t : ℝ ↦ Real.cos (11 * t)) x| ≤ (11 : ℝ) ^ n := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 11)] using
      (abs_iteratedDeriv_cos_and_sin_const_mul_le 11 n x).1
  rw [hsub]
  calc |(1 / 2 : ℝ) * iteratedDeriv n (fun t : ℝ ↦ Real.cos (9 * t)) x -
          (1 / 2 : ℝ) * iteratedDeriv n (fun t : ℝ ↦ Real.cos (11 * t)) x|
      ≤ |(1 / 2 : ℝ) * iteratedDeriv n (fun t : ℝ ↦ Real.cos (9 * t)) x| +
          |(1 / 2 : ℝ) * iteratedDeriv n (fun t : ℝ ↦ Real.cos (11 * t)) x| :=
        abs_sub _ _
    _ = (1 / 2 : ℝ) * |iteratedDeriv n (fun t : ℝ ↦ Real.cos (9 * t)) x| +
          (1 / 2 : ℝ) * |iteratedDeriv n (fun t : ℝ ↦ Real.cos (11 * t)) x| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * (9 : ℝ) ^ n + (1 / 2 : ℝ) * (11 : ℝ) ^ n := by
        linarith
    _ = ((9 : ℝ) ^ n + (11 : ℝ) ^ n) / 2 := by ring

/-- Concrete joint non-vacuity witness on the DSB-SC modulated signal benchmark configuration
($f(x) = \sin(x)\sin(10x)$, $N = 6$ giving $7$ equidistant sample points with $K = 3, h = 1/4$,
and $M = (9^7 + 11^7) / 2$): all hypotheses and conclusions of the differential operator error
bounds and the local function representation error bound hold simultaneously. -/
theorem dsbModulatedSignal_satisfies_theorems :
    ContDiff ℝ (6 + 1) dsbModulatedSignal ∧
    (∀ ζ : ℝ, |ζ - 0| ≤ (3 : ℝ) * (1 / 4) →
      |iteratedDeriv (6 + 1) dsbModulatedSignal ζ| ≤ ((9 : ℝ) ^ 7 + (11 : ℝ) ^ 7) / 2) ∧
    (∀ r s : Fin (6 + 1), r ≠ s →
      (1 / 4 : ℝ) ≤
        |equidistantNodes 0 (1 / 4) 6 r - equidistantNodes 0 (1 / 4) 6 s|) ∧
    (∀ r : Fin (6 + 1),
      |equidistantNodes 0 (1 / 4) 6 r - 0| ≤ (3 : ℝ) * (1 / 4)) ∧
    (∀ i : Fin (6 + 1),
      |estimatedDeriv dsbModulatedSignal 0 (equidistantNodes 0 (1 / 4) 6) i -
          iteratedDeriv i.1 dsbModulatedSignal 0| ≤
        (((9 : ℝ) ^ 7 + (11 : ℝ) ^ 7) / 2) * (3 : ℝ) ^ (2 * 6 + 1 - i.1) *
          (1 / 4 : ℝ) ^ (6 + 1 - i.1) / ((6 - i.1).factorial : ℝ)) ∧
    (∀ y : ℝ, |y - 0| ≤ (1 / 4 : ℝ) →
      |dsbModulatedSignal y -
          estimatedFuncRepr dsbModulatedSignal 0 (equidistantNodes 0 (1 / 4) 6) y| ≤
        (((9 : ℝ) ^ 7 + (11 : ℝ) ^ 7) / 2) * (1 / 4 : ℝ) ^ (6 + 1) *
          ((3 : ℝ) ^ (6 + 1) * ((3 : ℝ) + 1) ^ 6 / (Nat.factorial 6 : ℝ) +
            1 / (Nat.factorial (6 + 1) : ℝ))) := by
  have hM : ∀ ζ : ℝ, |ζ - 0| ≤ (3 : ℝ) * (1 / 4) →
      |iteratedDeriv (6 + 1) dsbModulatedSignal ζ| ≤ ((9 : ℝ) ^ 7 + (11 : ℝ) ^ 7) / 2 :=
    fun ζ _ ↦ abs_iteratedDeriv_dsbModulatedSignal_le 7 ζ
  have hdist := pairwise_dist_ge_equidistantNodes 0 (by norm_num : (0 : ℝ) ≤ 1 / 4) 6
  have hbnd : ∀ r : Fin (6 + 1),
      |equidistantNodes 0 (1 / 4) 6 r - 0| ≤ (3 : ℝ) * (1 / 4) := by
    intro r
    exact (abs_equidistantNodes_sub_le 0 (by norm_num : (0 : ℝ) ≤ 1 / 4) 6 r).trans
      (by norm_num)
  refine ⟨contDiff_dsbModulatedSignal, hM, hdist, hbnd, ?_, ?_⟩
  · intro i
    exact abs_estimatedDeriv_sub_le contDiff_dsbModulatedSignal (by norm_num) (by norm_num)
      hM hdist hbnd i
  · intro y hy
    exact abs_sub_estimatedFuncRepr_le_of_two_le (by omega) contDiff_dsbModulatedSignal
      (by norm_num) hM hdist hbnd hy

end Papers.arxiv_2507_09480
