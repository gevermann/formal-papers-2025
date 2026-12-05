module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Definitions and Explicit Constants for Commuting Permutation Asymptotics

This module formalizes the core analytic objects, multiple Dirichlet-exponential series, and
explicit zeta-value constant hierarchies introduced in Sections 1.1--1.3 and Section 2 of
Abdelmalek Abdesselam, *Proof of a conjecture by Starr and log-concavity for random commuting
permutations* (`arXiv:2506.06894v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_06894.realZeta`, `Papers.arxiv_2506_06894.zetaProdConst`: real restriction
  of the Riemann zeta function and the constant $\mathcal{K}_\ell = (\ell - 1)!\,\zeta(2)\cdots
  \zeta(\ell)$.
- `Papers.arxiv_2506_06894.starrMainTerm`: Starr's leading asymptotic exponent
  $\mathscr{S}_\ell(n, k)$.
- `Papers.arxiv_2506_06894.constA`, `Papers.arxiv_2506_06894.constB`,
  `Papers.arxiv_2506_06894.constC`, `Papers.arxiv_2506_06894.constD`,
  `Papers.arxiv_2506_06894.constE`, `Papers.arxiv_2506_06894.constF`,
  `Papers.arxiv_2506_06894.constG`, `Papers.arxiv_2506_06894.constH`: explicit constants for
  $\ell \ge 4$.
- `Papers.arxiv_2506_06894.constI1Log`, `Papers.arxiv_2506_06894.constI1`,
  `Papers.arxiv_2506_06894.constJ1`, `Papers.arxiv_2506_06894.constJ2Log`,
  `Papers.arxiv_2506_06894.constJ2`, `Papers.arxiv_2506_06894.constJ2Printed`: explicit
  constants for $\ell = 2$ and $\ell = 3$.
- `Papers.arxiv_2506_06894.starrCorrHigh`, `Papers.arxiv_2506_06894.starrCorrTwo`,
  `Papers.arxiv_2506_06894.starrCorrThree`: correction functions $\mathscr{E}_\ell(u)$ for
  $\ell \ge 4$, $\ell = 2$, and $\ell = 3$.
- `Papers.arxiv_2506_06894.multiZ`, `Papers.arxiv_2506_06894.staircaseZ`,
  `Papers.arxiv_2506_06894.shiftedMulGamma`, `Papers.arxiv_2506_06894.shiftedMulZeta`,
  `Papers.arxiv_2506_06894.taylorCoeffZero`, `Papers.arxiv_2506_06894.multiZCoeff`:
  multiple series $Z_{\alpha_1,\dots,\alpha_\ell}^{[\ell]}(t)$, staircase specializations
  $Z_m^{[\ell]}(t)$, and complete asymptotic expansion coefficients
  $\mathscr{C}_{a,b}^{[\ell]}(\alpha_1,\dots,\alpha_\ell)$.
- `Papers.arxiv_2506_06894.logGenFun`, `Papers.arxiv_2506_06894.bivariateGenFun`,
  `Papers.arxiv_2506_06894.contourMaxModulus`, `Papers.arxiv_2506_06894.saddleRatio`,
  `Papers.arxiv_2506_06894.scaledZSelf`, `Papers.arxiv_2506_06894.scaledZPred`:
  generating functions $\mathscr{L}_\ell(z)$, $\mathscr{G}_\ell(x, z)$, contour maximum
  $\mathscr{M}_\ell(t, \rho)$, ratio $h_\ell(t)$, and scaled series $U_\ell(t), V_\ell(t)$.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 46--57: `Papers.arxiv_2506_06894.zetaProdConst`,
  `Papers.arxiv_2506_06894.starrMainTerm`.
- Lines 71--74, 93--95, 113--116: `Papers.arxiv_2506_06894.starrCorrHigh`,
  `Papers.arxiv_2506_06894.starrCorrTwo`, `Papers.arxiv_2506_06894.starrCorrThree`.
- Lines 134--172:
  `Papers.arxiv_2506_06894.multiZ`, `Papers.arxiv_2506_06894.multiZCoeff`,
  `Papers.arxiv_2506_06894.staircaseZ`.
- Lines 176--271: `Papers.arxiv_2506_06894.constA`,
  `Papers.arxiv_2506_06894.constB`, `Papers.arxiv_2506_06894.constC`,
  `Papers.arxiv_2506_06894.constD`, `Papers.arxiv_2506_06894.constE`,
  `Papers.arxiv_2506_06894.constF`, `Papers.arxiv_2506_06894.constG`,
  `Papers.arxiv_2506_06894.constH`, `Papers.arxiv_2506_06894.constI1Log`,
  `Papers.arxiv_2506_06894.constI1`, `Papers.arxiv_2506_06894.constJ1`,
  `Papers.arxiv_2506_06894.constJ2Log`, `Papers.arxiv_2506_06894.constJ2`.
- Lines 293--360, 756--765: `Papers.arxiv_2506_06894.logGenFun`,
  `Papers.arxiv_2506_06894.bivariateGenFun`, `Papers.arxiv_2506_06894.contourMaxModulus`,
  `Papers.arxiv_2506_06894.saddleRatio`, `Papers.arxiv_2506_06894.scaledZSelf`,
  `Papers.arxiv_2506_06894.scaledZPred`.

## Formalization Notes

In `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
1. On line 115, $\mathscr{E}_3(u)$ is printed with final term $+ J_2 u$ rather than $+ J_2 u^2$.
2. On lines 266--269, the explicit formula for $J_2$ prints $-2(\ln 2)\zeta(-1)\zeta(0)\zeta(3)$
   inside the bracket rather than $-4(\ln 2)\zeta(-1)\zeta(0)\zeta(3)$ (arising from substituting
   $v_n^2 \ln v_n = (2 u_n)^2 (\ln 2 + \ln u_n)$ in Section 5). Both the repaired constant
   `constJ2` and the printed constant `constJ2Printed` are recorded here; see
   `README.md#formalization-notes` and
   `LogConcavity.lean` for compiling counterexamples to the printed forms.
3. On line 215, the sign exponent in $D_p$ is printed as $\sum_{j \ge 1} m_j$ while the summation
   variable is $\mathbf{m} = (m_j)_{j \ge 2}$; `constD` sums over $j \ge 2$.
-/

public section

namespace Papers.arxiv_2506_06894

open Complex Filter Finset Topology
open scoped ComplexConjugate

/-! ### Real restriction of the Riemann zeta function and $\mathcal{K}_\ell$ -/

/-- Real part of the Riemann zeta function restricted to the real line, $x \mapsto
\mathrm{Re}\,\zeta(x)$. For $x \in \mathbb{R} \setminus \{1\}$, $\zeta(x)$ is real, so
`(realZeta x : ℂ) = riemannZeta (x : ℂ)`. -/
noncomputable def realZeta (x : ℝ) : ℝ :=
  (riemannZeta (x : ℂ)).re

theorem realZeta_def : realZeta = fun x : ℝ ↦ (riemannZeta (x : ℂ)).re := by rfl

theorem realZeta_apply (x : ℝ) : realZeta x = (riemannZeta (x : ℂ)).re := by rfl

/-- For every real $x$, `realZeta x` casts to `riemannZeta (x : ℂ)` via Schwarz reflection. -/
theorem ofReal_realZeta (x : ℝ) :
    (realZeta x : ℂ) = riemannZeta (x : ℂ) := by
  have hconj := riemannZeta_conj (x : ℂ)
  simp only [Complex.conj_ofReal] at hconj
  have him : (riemannZeta (x : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hconj.symm
  apply Complex.ext <;> simp [realZeta, him]

/-- Differentiability of `realZeta` at every $x \ne 1$, with derivative
`(deriv riemannZeta x).re`. -/
theorem hasDerivAt_realZeta {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt realZeta (deriv riemannZeta (x : ℂ)).re x := by
  have hxc : (x : ℂ) ≠ 1 := by exact_mod_cast hx
  have hd : HasDerivAt (fun y : ℝ ↦ riemannZeta (y : ℂ)) (deriv riemannZeta (x : ℂ)) x := by
    simpa using (differentiableAt_riemannZeta hxc).hasDerivAt.comp_ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd

/-- On $\mathbb{R} \setminus \{1\}$, `((deriv realZeta x : ℝ) : ℂ) = deriv riemannZeta (x : ℂ)`. -/
theorem ofReal_deriv_realZeta {x : ℝ} (hx : x ≠ 1) :
    ((deriv realZeta x : ℝ) : ℂ) = deriv riemannZeta (x : ℂ) := by
  have hxc : (x : ℂ) ≠ 1 := by exact_mod_cast hx
  have hd_re : deriv realZeta x = (deriv riemannZeta (x : ℂ)).re :=
    (hasDerivAt_realZeta hx).deriv
  have hd_c : HasDerivAt (fun y : ℝ ↦ riemannZeta (y : ℂ)) (deriv riemannZeta (x : ℂ)) x := by
    simpa using (differentiableAt_riemannZeta hxc).hasDerivAt.comp_ofReal
  have hd_im0 : HasDerivAt (fun y : ℝ ↦ (riemannZeta (y : ℂ)).im) 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simpa using (congrArg Complex.im (ofReal_realZeta y)).symm
  have him_eq : (deriv riemannZeta (x : ℂ)).im = 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd_c).unique hd_im0
  apply Complex.ext <;> simp [hd_re, him_eq]

/-- Value $\zeta(0) = -1/2$ for `realZeta`. -/
@[simp]
theorem realZeta_zero : realZeta 0 = -1 / 2 := by
  simp [realZeta, riemannZeta_zero]

/-- Value $\zeta(-1) = -1/12$ for `realZeta`. -/
theorem realZeta_neg_one : realZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  norm_num [bernoulli_two] at h
  have hcast : ((-1 : ℝ) : ℂ) = -(1 : ℂ) := by norm_num
  rw [realZeta_apply, hcast, show -(1 : ℂ) = -1 by ring, h]
  norm_num

/-- Trivial zeros $\zeta(-2(n+1)) = 0$ for `realZeta`. -/
theorem realZeta_neg_two_mul_succ (n : ℕ) : realZeta (-2 * ((n : ℝ) + 1)) = 0 := by
  have h := riemannZeta_neg_two_mul_nat_add_one n
  have hcast : ((-2 * ((n : ℝ) + 1) : ℝ) : ℂ) = -2 * ((n : ℂ) + 1) := by push_cast; ring
  rw [realZeta_apply, hcast, h, Complex.zero_re]

/-- Value $\zeta(2) = \pi^2 / 6$ for `realZeta`. -/
theorem realZeta_two : realZeta 2 = Real.pi ^ 2 / 6 := by
  have h := congrArg Complex.re riemannZeta_two
  have hpi : (((Real.pi : ℂ) ^ 2 / 6).re) = Real.pi ^ 2 / 6 := by
    have : ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  simpa [realZeta, hpi] using h

/-- Value $\zeta'(0) = -\frac{1}{2}\ln(2\pi)$ for `realZeta`. -/
theorem deriv_realZeta_zero : deriv realZeta 0 = -Real.log (2 * Real.pi) / 2 := by
  have hc := ofReal_deriv_realZeta (by norm_num : (0 : ℝ) ≠ 1)
  rw [Complex.ofReal_zero, deriv_riemannZeta_zero] at hc
  have hlog : -Complex.log (2 * (Real.pi : ℂ)) / 2 =
      (((-Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    have h2pi : (2 * (Real.pi : ℂ)) = (((2 * Real.pi : ℝ) : ℂ)) := by push_cast; ring
    rw [h2pi, ← Complex.ofReal_log hpos.le]
    push_cast; ring
  rw [hlog] at hc
  exact Complex.ofReal_injective hc

/-- For every integer $j \ge 2$, `realZeta j ≥ 1 > 0`. -/
theorem one_le_realZeta_nat {j : ℕ} (hj : 2 ≤ j) : 1 ≤ realZeta (j : ℝ) := by
  have hj1 : 1 < ((j : ℝ) : ℂ).re := by simp; omega
  have htsum := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (j : ℂ)) (by simpa using hj1)
  have hreal : ∀ n : ℕ, (1 / ((n : ℂ) + 1) ^ (j : ℂ)).re = 1 / ((n : ℝ) + 1) ^ j := fun n ↦ by
    have heq : ((n : ℂ) + 1) ^ (j : ℂ) = ((((n : ℝ) + 1) ^ j : ℝ) : ℂ) := by
      rw [Complex.cpow_natCast]; push_cast; ring
    rw [heq, show (1 : ℂ) / ((((n : ℝ) + 1) ^ j : ℝ) : ℂ) =
      (((1 / ((n : ℝ) + 1) ^ j : ℝ) : ℂ)) by push_cast; ring, Complex.ofReal_re]
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ (j : ℂ)) := by
    refine Summable.of_norm ?_
    have hp : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ j) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    refine ((summable_nat_add_iff 1).mpr hp).congr fun n ↦ ?_
    have heq : ((n : ℂ) + 1) ^ (j : ℂ) = ((((n : ℝ) + 1) ^ j : ℝ) : ℂ) := by
      rw [Complex.cpow_natCast]; push_cast; ring
    rw [heq, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    push_cast; rfl
  have hsum_re : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ j) :=
    (Complex.reCLM.summable hsum).congr hreal
  have hre : realZeta (j : ℝ) = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ j := by
    rw [realZeta_apply, show ((j : ℝ) : ℂ) = (j : ℂ) by norm_cast,
      congrArg Complex.re htsum, ← Complex.reCLM_apply,
      ContinuousLinearMap.map_tsum Complex.reCLM hsum]
    exact tsum_congr hreal
  rw [hre]
  simpa using Summable.le_tsum hsum_re 0 (fun k _ ↦ by positivity)

theorem realZeta_nat_pos {j : ℕ} (hj : 2 ≤ j) : 0 < realZeta (j : ℝ) :=
  lt_of_lt_of_le zero_lt_one (one_le_realZeta_nat hj)

/-- Zeta-product constant $\mathcal{K}_\ell := (\ell - 1)!\,\zeta(2)\zeta(3)\cdots\zeta(\ell)$ for
$\ell \ge 1$. -/
noncomputable def zetaProdConst (ℓ : ℕ) : ℝ :=
  ((ℓ - 1).factorial : ℝ) * ∏ j ∈ Finset.Icc 2 ℓ, realZeta (j : ℝ)

theorem zetaProdConst_def (ℓ : ℕ) :
    zetaProdConst ℓ =
      ((ℓ - 1).factorial : ℝ) * ∏ j ∈ Finset.Icc 2 ℓ, realZeta (j : ℝ) := by rfl

@[simp]
theorem zetaProdConst_one : zetaProdConst 1 = 1 := by
  simp [zetaProdConst]

theorem zetaProdConst_two : zetaProdConst 2 = realZeta 2 := by
  simp [zetaProdConst]

theorem zetaProdConst_three : zetaProdConst 3 = 2 * realZeta 2 * realZeta 3 := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  rw [zetaProdConst, hIcc, Finset.prod_pair (by decide)]
  norm_num; ring

theorem zetaProdConst_pos (ℓ : ℕ) : 0 < zetaProdConst ℓ := by
  rw [zetaProdConst]
  refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_
  exact Finset.prod_pos fun j hj ↦ realZeta_nat_pos (Finset.mem_Icc.mp hj).1

theorem zetaProdConst_ne_zero (ℓ : ℕ) : zetaProdConst ℓ ≠ 0 :=
  (zetaProdConst_pos ℓ).ne'

theorem ofReal_zetaProdConst (ℓ : ℕ) :
    (zetaProdConst ℓ : ℂ) =
      ((ℓ - 1).factorial : ℂ) * ∏ j ∈ Finset.Icc 2 ℓ, riemannZeta (j : ℂ) := by
  rw [zetaProdConst, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by simpa using ofReal_realZeta (j : ℝ)

/-! ### Starr's leading quantity $\mathscr{S}_\ell(n, k)$ and explicit constants -/

/-- Starr's leading asymptotic exponent
$$\mathscr{S}_\ell(n, k) := -\ell k \ln k + k\bigl((\ell - 1)\ln n - \ell\ln(\ell - 1) + \ell
  + \ln\mathcal{K}_\ell\bigr).$$ -/
noncomputable def starrMainTerm (ℓ n k : ℕ) : ℝ :=
  -(ℓ : ℝ) * (k : ℝ) * Real.log (k : ℝ) +
    (k : ℝ) * (((ℓ : ℝ) - 1) * Real.log (n : ℝ) -
      (ℓ : ℝ) * Real.log ((ℓ : ℝ) - 1) + (ℓ : ℝ) + Real.log (zetaProdConst ℓ))

theorem starrMainTerm_def :
    starrMainTerm = fun ℓ n k : ℕ ↦
      -(ℓ : ℝ) * (k : ℝ) * Real.log (k : ℝ) +
        (k : ℝ) * (((ℓ : ℝ) - 1) * Real.log (n : ℝ) -
          (ℓ : ℝ) * Real.log ((ℓ : ℝ) - 1) + (ℓ : ℝ) + Real.log (zetaProdConst ℓ)) := by rfl

@[simp]
theorem starrMainTerm_apply (ℓ n k : ℕ) :
    starrMainTerm ℓ n k =
      -(ℓ : ℝ) * (k : ℝ) * Real.log (k : ℝ) +
        (k : ℝ) * (((ℓ : ℝ) - 1) * Real.log (n : ℝ) -
          (ℓ : ℝ) * Real.log ((ℓ : ℝ) - 1) + (ℓ : ℝ) + Real.log (zetaProdConst ℓ)) := by rfl

/-- Sequence $(A_j)_{j \ge 0}$ of explicit zeta-value constants for $\ell \ge 4$, matching the
coefficients of $U_\ell(t) \sim \sum_{j \ge 0} A_j t^j$. -/
noncomputable def constA (ℓ j : ℕ) : ℝ :=
  match j with
  | 0 => 1
  | 1 => realZeta 0 / (((ℓ : ℝ) - 1) * realZeta (ℓ : ℝ))
  | 2 => (realZeta (-1) * realZeta 0) /
      (((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) * realZeta ((ℓ : ℝ) - 1) * realZeta (ℓ : ℝ))
  | _ + 3 => 0

theorem constA_def : constA = fun ℓ j : ℕ ↦
    match j with
    | 0 => 1
    | 1 => realZeta 0 / (((ℓ : ℝ) - 1) * realZeta (ℓ : ℝ))
    | 2 => (realZeta (-1) * realZeta 0) /
        (((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) * realZeta ((ℓ : ℝ) - 1) * realZeta (ℓ : ℝ))
    | _ + 3 => 0 := by rfl

@[simp] theorem constA_zero (ℓ : ℕ) : constA ℓ 0 = 1 := by rfl

@[simp] theorem constA_one (ℓ : ℕ) :
    constA ℓ 1 = realZeta 0 / (((ℓ : ℝ) - 1) * realZeta (ℓ : ℝ)) := by rfl

@[simp] theorem constA_two (ℓ : ℕ) :
    constA ℓ 2 = (realZeta (-1) * realZeta 0) /
      (((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) * realZeta ((ℓ : ℝ) - 1) * realZeta (ℓ : ℝ)) := by rfl

@[simp] theorem constA_of_three_le (ℓ : ℕ) {j : ℕ} (hj : 3 ≤ j) : constA ℓ j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

/-- Sequence $(B_j)_{j \ge 0}$ of explicit zeta-value constants for $\ell \ge 4$, matching the
coefficients of $V_\ell(t) \sim \sum_{j \ge 0} B_j t^j$. -/
noncomputable def constB (ℓ j : ℕ) : ℝ :=
  if j = 0 then 1
  else if j = 1 then realZeta 0 / (((ℓ : ℝ) - 2) * realZeta (ℓ : ℝ))
  else if j = 2 then
    (realZeta (-1) * realZeta 0) /
      (((ℓ : ℝ) - 2) * ((ℓ : ℝ) - 3) * realZeta ((ℓ : ℝ) - 1) * realZeta (ℓ : ℝ))
  else if ℓ = 4 ∧ j = 3 then
    (deriv realZeta (-2) * realZeta (-1) * realZeta 0) /
      (2 * realZeta 2 * realZeta 3 * realZeta 4)
  else if ℓ = 5 ∧ j = 4 then
    (realZeta (-3) * deriv realZeta (-2) * realZeta (-1) * realZeta 0) /
      (6 * realZeta 2 * realZeta 3 * realZeta 4 * realZeta 5)
  else 0

theorem constB_def (ℓ j : ℕ) :
    constB ℓ j =
      if j = 0 then 1
      else if j = 1 then realZeta 0 / (((ℓ : ℝ) - 2) * realZeta (ℓ : ℝ))
      else if j = 2 then
        (realZeta (-1) * realZeta 0) /
          (((ℓ : ℝ) - 2) * ((ℓ : ℝ) - 3) * realZeta ((ℓ : ℝ) - 1) * realZeta (ℓ : ℝ))
      else if ℓ = 4 ∧ j = 3 then
        (deriv realZeta (-2) * realZeta (-1) * realZeta 0) /
          (2 * realZeta 2 * realZeta 3 * realZeta 4)
      else if ℓ = 5 ∧ j = 4 then
        (realZeta (-3) * deriv realZeta (-2) * realZeta (-1) * realZeta 0) /
          (6 * realZeta 2 * realZeta 3 * realZeta 4 * realZeta 5)
      else 0 := by rfl

@[simp] theorem constB_zero (ℓ : ℕ) : constB ℓ 0 = 1 := by simp [constB]

@[simp] theorem constB_one (ℓ : ℕ) :
    constB ℓ 1 = realZeta 0 / (((ℓ : ℝ) - 2) * realZeta (ℓ : ℝ)) := by simp [constB]

@[simp] theorem constB_two (ℓ : ℕ) :
    constB ℓ 2 = (realZeta (-1) * realZeta 0) /
      (((ℓ : ℝ) - 2) * ((ℓ : ℝ) - 3) * realZeta ((ℓ : ℝ) - 1) * realZeta (ℓ : ℝ)) := by
  simp [constB]

/-- Sequence $(C_j)_{j \ge 1}$ of explicit constants for $\ell \ge 4$ (with $C_0 := 0$), matching
$h_\ell(t) \sim \sum_{j \ge 1} C_j t^j$. -/
noncomputable def constC (ℓ j : ℕ) : ℝ :=
  if j = 0 then 0
  else
    ∑ m ∈ Finset.range j, constB ℓ m *
      ∑ k ∈ Finset.range j, (-1 : ℝ) ^ k *
        ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 (j - 1)),
          if m + (∑ i : Fin k, idx i) = j - 1 then ∏ i : Fin k, constA ℓ (idx i) else 0

theorem constC_def (ℓ j : ℕ) :
    constC ℓ j =
      if j = 0 then 0
      else
        ∑ m ∈ Finset.range j, constB ℓ m *
          ∑ k ∈ Finset.range j, (-1 : ℝ) ^ k *
            ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 (j - 1)),
              if m + (∑ i : Fin k, idx i) = j - 1 then
                ∏ i : Fin k, constA ℓ (idx i)
              else 0 := by rfl

@[simp] theorem constC_zero (ℓ : ℕ) : constC ℓ 0 = 0 := by simp [constC]

@[simp] theorem constC_one (ℓ : ℕ) : constC ℓ 1 = 1 := by
  simp [constC]

/-- Sequence $(D_p)_{p \ge 1}$ of compositional-reversion constants for $\ell \ge 4$ (with
$D_0 := 0$), summed over finitely supported sequences $\mathbf{m} = (m_j)_{j \ge 2}$ satisfying
$\sum_{j \ge 2} (j - 1) m_j = p - 1$. -/
noncomputable def constD (ℓ p : ℕ) : ℝ :=
  if p = 0 then 0
  else
    (1 / (p.factorial : ℝ)) *
      ∑ᶠ m : {j : ℕ // 2 ≤ j} →₀ ℕ,
        if (m.sum fun j mj ↦ (j.1 - 1) * mj) = p - 1 then
          (((m.sum fun j mj ↦ j.1 * mj).factorial : ℝ) /
            (m.prod fun _ mj ↦ (mj.factorial : ℝ))) *
            (-1 : ℝ) ^ (m.sum fun _ mj ↦ mj) *
            (m.prod fun j mj ↦ constC ℓ j.1 ^ mj)
        else 0

theorem constD_def (ℓ p : ℕ) :
    constD ℓ p =
      if p = 0 then 0
      else
        (1 / (p.factorial : ℝ)) *
          ∑ᶠ m : {j : ℕ // 2 ≤ j} →₀ ℕ,
            if (m.sum fun j mj ↦ (j.1 - 1) * mj) = p - 1 then
              (((m.sum fun j mj ↦ j.1 * mj).factorial : ℝ) /
                (m.prod fun _ mj ↦ (mj.factorial : ℝ))) *
                (-1 : ℝ) ^ (m.sum fun _ mj ↦ mj) *
                (m.prod fun j mj ↦ constC ℓ j.1 ^ mj)
            else 0 := by rfl

@[simp] theorem constD_zero (ℓ : ℕ) : constD ℓ 0 = 0 := by simp [constD]

/-- Sequence $(E_j)_{j \ge 1}$ of explicit product constants for $\ell \ge 4$ (with $E_0 := 1$). -/
noncomputable def constE (ℓ j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1),
    ∑ idx ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (j + 1)),
      if k + (∑ i : Fin ℓ, idx i) = j then
        constA ℓ k * ∏ i : Fin ℓ, constC ℓ (idx i + 1)
      else 0

theorem constE_def (ℓ j : ℕ) :
    constE ℓ j =
      ∑ k ∈ Finset.range (j + 1),
        ∑ idx ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (j + 1)),
          if k + (∑ i : Fin ℓ, idx i) = j then
            constA ℓ k * ∏ i : Fin ℓ, constC ℓ (idx i + 1)
          else 0 := by rfl

/-- Sequence $(F_j)_{j \ge 1}$ of substituted constants for $\ell \ge 4$ (with $F_0 := 0$). -/
noncomputable def constF (ℓ j : ℕ) : ℝ :=
  if j = 0 then 0
  else
    ((ℓ : ℝ) - 1) ^ j *
      ∑ k ∈ Finset.Icc 1 j, constE ℓ k *
        ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 j),
          if (∑ i : Fin k, idx i) = j then ∏ i : Fin k, constD ℓ (idx i) else 0

theorem constF_def (ℓ j : ℕ) :
    constF ℓ j =
      if j = 0 then 0
      else
        ((ℓ : ℝ) - 1) ^ j *
          ∑ k ∈ Finset.Icc 1 j, constE ℓ k *
            ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 j),
              if (∑ i : Fin k, idx i) = j then ∏ i : Fin k, constD ℓ (idx i) else 0 := by rfl

@[simp] theorem constF_zero (ℓ : ℕ) : constF ℓ 0 = 0 := by simp [constF]

/-- Sequence $(G_j)_{j \ge 1}$ of logarithmic constants for $\ell \ge 4$ (with $G_0 := 0$). -/
noncomputable def constG (ℓ j : ℕ) : ℝ :=
  if j = 0 then 0
  else
    ∑ k ∈ Finset.Icc 1 j, ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) *
      ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 j),
        if (∑ i : Fin k, idx i) = j then ∏ i : Fin k, constF ℓ (idx i) else 0

theorem constG_def (ℓ j : ℕ) :
    constG ℓ j =
      if j = 0 then 0
      else
        ∑ k ∈ Finset.Icc 1 j, ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) *
          ∑ idx ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 1 j),
            if (∑ i : Fin k, idx i) = j then ∏ i : Fin k, constF ℓ (idx i) else 0 := by rfl

@[simp] theorem constG_zero (ℓ : ℕ) : constG ℓ 0 = 0 := by simp [constG]

/-- Sequence $(H_j)_{j \ge 1}$ of correction constants $H_j := (\ell - 1)^{j+1} D_{j+1} + G_j$ for
$\ell \ge 4$ (with $H_0 := 0$). -/
noncomputable def constH (ℓ j : ℕ) : ℝ :=
  if j = 0 then 0
  else ((ℓ : ℝ) - 1) ^ (j + 1) * constD ℓ (j + 1) + constG ℓ j

theorem constH_def (ℓ j : ℕ) :
    constH ℓ j =
      if j = 0 then 0
      else ((ℓ : ℝ) - 1) ^ (j + 1) * constD ℓ (j + 1) + constG ℓ j := by rfl

@[simp] theorem constH_zero (ℓ : ℕ) : constH ℓ 0 = 0 := by simp [constH]

theorem constH_of_pos (ℓ : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    constH ℓ j = ((ℓ : ℝ) - 1) ^ (j + 1) * constD ℓ (j + 1) + constG ℓ j := by
  rw [constH, ite_eq_right_iff.mpr (by omega)]

/-- Explicit constant $I_{1,\mathrm{log}} := -\zeta(0) / \zeta(2)$ for $\ell = 2$. -/
noncomputable def constI1Log : ℝ :=
  -realZeta 0 / realZeta 2

theorem constI1Log_def : constI1Log = -realZeta 0 / realZeta 2 := by rfl

/-- Closed form $I_{1,\mathrm{log}} = 3 / \pi^2$. -/
theorem constI1Log_eq : constI1Log = 3 / Real.pi ^ 2 := by
  rw [constI1Log, realZeta_zero, realZeta_two]
  field_simp
  ring

/-- Explicit constant $I_1 := \zeta'(0) / \zeta(2)$ for $\ell = 2$. -/
noncomputable def constI1 : ℝ :=
  deriv realZeta 0 / realZeta 2

theorem constI1_def : constI1 = deriv realZeta 0 / realZeta 2 := by rfl

/-- Closed form $I_1 = -3 \ln(2\pi) / \pi^2$. -/
theorem constI1_eq : constI1 = -3 * Real.log (2 * Real.pi) / Real.pi ^ 2 := by
  rw [constI1, deriv_realZeta_zero, realZeta_two]; field_simp; ring

/-- Explicit constant $J_1 := 2 \zeta(0) / \zeta(3)$ for $\ell = 3$. -/
noncomputable def constJ1 : ℝ := 2 * realZeta 0 / realZeta 3

theorem constJ1_def : constJ1 = 2 * realZeta 0 / realZeta 3 := by rfl

/-- Closed form $J_1 = -1 / \zeta(3)$. -/
theorem constJ1_eq : constJ1 = -1 / realZeta 3 := by rw [constJ1, realZeta_zero]; ring

/-- Explicit constant $J_{2,\mathrm{log}} := -4 \zeta(-1) \zeta(0) / (\zeta(2) \zeta(3))$ for
$\ell = 3$. -/
noncomputable def constJ2Log : ℝ := -4 * realZeta (-1) * realZeta 0 / (realZeta 2 * realZeta 3)

theorem constJ2Log_def :
    constJ2Log = -4 * realZeta (-1) * realZeta 0 / (realZeta 2 * realZeta 3) := by rfl

/-- Closed form $J_{2,\mathrm{log}} = -1 / (\pi^2 \zeta(3))$. -/
theorem constJ2Log_eq : constJ2Log = -1 / (Real.pi ^ 2 * realZeta 3) := by
  rw [constJ2Log, realZeta_neg_one, realZeta_zero, realZeta_two]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Explicit constant $J_2$ for $\ell = 3$ (repaired coefficient $-4(\ln 2)\zeta(-1)\zeta(0)
\zeta(3)$ from substituting $v_n = 2 u_n$ into $-\frac{\zeta(-1)\zeta(0)}{\zeta(2)\zeta(3)}
v_n^2 \ln v_n$). -/
noncomputable def constJ2 : ℝ :=
  (1 / (realZeta 2 * realZeta 3 ^ 2)) *
    (-3 * realZeta 0 ^ 2 * realZeta 2 -
      4 * Real.log 2 * realZeta (-1) * realZeta 0 * realZeta 3 +
      4 * deriv realZeta (-1) * realZeta 0 * realZeta 3 +
      4 * realZeta (-1) * deriv realZeta 0 * realZeta 3)

theorem constJ2_def : constJ2 =
    (1 / (realZeta 2 * realZeta 3 ^ 2)) *
      (-3 * realZeta 0 ^ 2 * realZeta 2 -
        4 * Real.log 2 * realZeta (-1) * realZeta 0 * realZeta 3 +
        4 * deriv realZeta (-1) * realZeta 0 * realZeta 3 +
        4 * realZeta (-1) * deriv realZeta 0 * realZeta 3) := by rfl

/-- Literally printed constant $J_2$ in Section 1.2 of `arXiv:2506.06894v1` (with $-2(\ln 2)$ in
place of $-4(\ln 2)$), retained solely to state the disproof in `README.md#formalization-notes`. -/
noncomputable def constJ2Printed : ℝ :=
  (1 / (realZeta 2 * realZeta 3 ^ 2)) *
    (-3 * realZeta 0 ^ 2 * realZeta 2 -
      2 * Real.log 2 * realZeta (-1) * realZeta 0 * realZeta 3 +
      4 * deriv realZeta (-1) * realZeta 0 * realZeta 3 +
      4 * realZeta (-1) * deriv realZeta 0 * realZeta 3)

theorem constJ2Printed_def : constJ2Printed =
    (1 / (realZeta 2 * realZeta 3 ^ 2)) *
      (-3 * realZeta 0 ^ 2 * realZeta 2 -
        2 * Real.log 2 * realZeta (-1) * realZeta 0 * realZeta 3 +
        4 * deriv realZeta (-1) * realZeta 0 * realZeta 3 +
        4 * realZeta (-1) * deriv realZeta 0 * realZeta 3) := by rfl

/-- Polynomial correction $\mathscr{E}_\ell(u) := \sum_{j=1}^{\ell-1} H_j u^j$ for $\ell \ge 4$. -/
noncomputable def starrCorrHigh (ℓ : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (ℓ - 1), constH ℓ j * u ^ j

theorem starrCorrHigh_def :
    starrCorrHigh = fun (ℓ : ℕ) (u : ℝ) ↦ ∑ j ∈ Finset.Icc 1 (ℓ - 1), constH ℓ j * u ^ j := by rfl

@[simp] theorem starrCorrHigh_apply (ℓ : ℕ) (u : ℝ) :
    starrCorrHigh ℓ u = ∑ j ∈ Finset.Icc 1 (ℓ - 1), constH ℓ j * u ^ j := by rfl

/-- Logarithmic correction $\mathscr{E}_2(u) := I_{1,\mathrm{log}}\, u \ln u + I_1 u$ for
$\ell = 2$. -/
noncomputable def starrCorrTwo (u : ℝ) : ℝ := constI1Log * u * Real.log u + constI1 * u

theorem starrCorrTwo_def :
    starrCorrTwo = fun u : ℝ ↦ constI1Log * u * Real.log u + constI1 * u := by rfl

@[simp] theorem starrCorrTwo_apply (u : ℝ) :
    starrCorrTwo u = constI1Log * u * Real.log u + constI1 * u := by rfl

/-- Logarithmic correction $\mathscr{E}_3(u) := J_1 u + J_{2,\mathrm{log}}\, u^2 \ln u + J_2 u^2$
for $\ell = 3$ (repaired exponent on $J_2 u^2$ and repaired constant $J_2$). -/
noncomputable def starrCorrThree (u : ℝ) : ℝ :=
  constJ1 * u + constJ2Log * u ^ 2 * Real.log u + constJ2 * u ^ 2

theorem starrCorrThree_def : starrCorrThree =
    fun u : ℝ ↦ constJ1 * u + constJ2Log * u ^ 2 * Real.log u + constJ2 * u ^ 2 := by rfl

@[simp] theorem starrCorrThree_apply (u : ℝ) :
    starrCorrThree u = constJ1 * u + constJ2Log * u ^ 2 * Real.log u + constJ2 * u ^ 2 := by rfl

/-! ### Multiple series $Z_{\alpha_1,\dots,\alpha_\ell}^{[\ell]}(t)$ and asymptotic coefficients -/

/-- Multiple Dirichlet-exponential series
$$Z_{\alpha_1,\dots,\alpha_\ell}^{[\ell]}(t) := \sum_{\delta_1,\dots,\delta_\ell = 1}^\infty
  \delta_1^{\alpha_1 - 1}\cdots\delta_\ell^{\alpha_\ell - 1} e^{-\delta_1\cdots\delta_\ell t}$$
for $\ell \in \mathbb{N}$, $\alpha \in \mathbb{C}^\ell$, and $t > 0$. -/
noncomputable def multiZ (ℓ : ℕ) (α : Fin ℓ → ℂ) (t : ℝ) : ℂ :=
  ∑' δ : Fin ℓ → ℕ+, (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (α j - 1)) *
    Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ))

theorem multiZ_def (ℓ : ℕ) (α : Fin ℓ → ℂ) (t : ℝ) :
    multiZ ℓ α t =
      ∑' δ : Fin ℓ → ℕ+, (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ (α j - 1)) *
        Complex.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℂ) * (t : ℂ)) := by rfl

@[simp]
theorem multiZ_zero (α : Fin 0 → ℂ) (t : ℝ) :
    multiZ 0 α t = Complex.exp (-(t : ℂ)) := by
  simp [multiZ]

/-- Real descending-staircase specialization
$$Z_m^{[\ell]}(t) := Z_{m, m-1, \dots, m-\ell+1}^{[\ell]}(t)$$
for $\ell \ge 1$, $m \in \mathbb{Z}$, and $t > 0$. -/
noncomputable def staircaseZ (ℓ : ℕ) (m : ℤ) (t : ℝ) : ℝ :=
  ∑' δ : Fin ℓ → ℕ+, (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
    Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t)

theorem staircaseZ_def (ℓ : ℕ) (m : ℤ) (t : ℝ) :
    staircaseZ ℓ m t =
      ∑' δ : Fin ℓ → ℕ+, (∏ j : Fin ℓ, ((δ j : ℕ) : ℝ) ^ (m - (j : ℤ) - 1)) *
        Real.exp (-(((∏ j : Fin ℓ, (δ j : ℕ)) : ℕ) : ℝ) * t) := by rfl

/-- Staircase index set $S_{\ell, m} := \{-m, -m + 1, \dots, -m + \ell - 1\} \subset \mathbb{Z}$. -/
def staircasePoleSet (ℓ : ℕ) (m : ℤ) : Finset ℤ :=
  Finset.Ico (-m) (-m + (ℓ : ℤ))

theorem staircasePoleSet_def (ℓ : ℕ) (m : ℤ) :
    staircasePoleSet ℓ m = Finset.Ico (-m) (-m + (ℓ : ℤ)) := by rfl

@[simp]
theorem mem_staircasePoleSet {ℓ : ℕ} {m a : ℤ} :
    a ∈ staircasePoleSet ℓ m ↔ -m ≤ a ∧ a < -m + (ℓ : ℤ) := by
  rw [staircasePoleSet, Finset.mem_Ico]

/-- Analytic extension across $z = 0$ of $z \mapsto z\,\Gamma(u + z)$. -/
noncomputable def shiftedMulGamma (u z : ℂ) : ℂ :=
  if z = 0 then limUnder (𝓝[≠] (0 : ℂ)) (fun w ↦ w * Complex.Gamma (u + w))
  else z * Complex.Gamma (u + z)

theorem shiftedMulGamma_def (u z : ℂ) :
    shiftedMulGamma u z =
      if z = 0 then limUnder (𝓝[≠] (0 : ℂ)) (fun w ↦ w * Complex.Gamma (u + w))
      else z * Complex.Gamma (u + z) := by rfl

theorem shiftedMulGamma_of_ne_zero (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    shiftedMulGamma u z = z * Complex.Gamma (u + z) := by
  rw [shiftedMulGamma, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- Analytic extension across $z = 0$ of $z \mapsto z\,\zeta(u + z)$. -/
noncomputable def shiftedMulZeta (u z : ℂ) : ℂ :=
  if z = 0 then limUnder (𝓝[≠] (0 : ℂ)) (fun w ↦ w * riemannZeta (u + w))
  else z * riemannZeta (u + z)

theorem shiftedMulZeta_def (u z : ℂ) :
    shiftedMulZeta u z =
      if z = 0 then limUnder (𝓝[≠] (0 : ℂ)) (fun w ↦ w * riemannZeta (u + w))
      else z * riemannZeta (u + z) := by rfl

theorem shiftedMulZeta_of_ne_zero (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    shiftedMulZeta u z = z * riemannZeta (u + z) := by
  rw [shiftedMulZeta, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- Power-series coefficient $[z^k] f(z) := f^{(k)}(0) / k!$ at $z = 0$. -/
noncomputable def taylorCoeffZero (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial : ℂ)

theorem taylorCoeffZero_def (f : ℂ → ℂ) (k : ℕ) :
    taylorCoeffZero f k = iteratedDeriv k f 0 / (k.factorial : ℂ) := by rfl

@[simp]
theorem taylorCoeffZero_zero (f : ℂ → ℂ) : taylorCoeffZero f 0 = f 0 := by
  simp [taylorCoeffZero]

/-- Coefficient $\mathscr{C}_{a,b}^{[\ell]}(\alpha_1,\dots,\alpha_\ell)$ in the complete
asymptotic expansion of $Z_{\alpha_1,\dots,\alpha_\ell}^{[\ell]}(t)$ as $t \to 0^+$. -/
noncomputable def multiZCoeff (ℓ : ℕ) (α : Fin ℓ → ℂ) (a : ℂ) (b : ℕ) : ℂ :=
  (1 / (b.factorial : ℂ)) *
    ∑ p ∈ Finset.range (ℓ + 1),
      ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (ℓ + 1)),
        if b + p + (∑ j : Fin ℓ, k j) = ℓ then
          taylorCoeffZero (shiftedMulGamma (-a)) p *
            ∏ j : Fin ℓ, taylorCoeffZero (shiftedMulZeta (-a + 1 - α j)) (k j)
        else 0

theorem multiZCoeff_def (ℓ : ℕ) (α : Fin ℓ → ℂ) (a : ℂ) (b : ℕ) :
    multiZCoeff ℓ α a b =
      (1 / (b.factorial : ℂ)) *
        ∑ p ∈ Finset.range (ℓ + 1),
          ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range (ℓ + 1)),
            if b + p + (∑ j : Fin ℓ, k j) = ℓ then
              taylorCoeffZero (shiftedMulGamma (-a)) p *
                ∏ j : Fin ℓ, taylorCoeffZero (shiftedMulZeta (-a + 1 - α j)) (k j)
            else 0 := by rfl

/-- Finite candidate pole set $\{a \in \mathbb{N} \cup \{-\alpha_1,\dots,-\alpha_\ell\} \mid
\mathrm{Re}\,a \le N\}$ up to truncation order $N \in \mathbb{N}$. -/
noncomputable def multiZExpSet (ℓ : ℕ) (α : Fin ℓ → ℂ) (N : ℕ) : Finset ℂ :=
  ((Finset.range (N + 1)).image (fun n : ℕ ↦ (n : ℂ))) ∪
    ((Finset.univ.image (fun j : Fin ℓ ↦ -α j)).filter (fun a : ℂ ↦ a.re ≤ (N : ℝ)))

theorem mem_multiZExpSet {ℓ : ℕ} {α : Fin ℓ → ℂ} {N : ℕ} {a : ℂ} :
    a ∈ multiZExpSet ℓ α N ↔
      ((∃ n : ℕ, a = (n : ℂ)) ∨ (∃ j : Fin ℓ, a = -α j)) ∧ a.re ≤ (N : ℝ) := by
  simp only [multiZExpSet, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨n, hn, rfl⟩ | ⟨⟨j, rfl⟩, hre⟩)
    · refine ⟨Or.inl ⟨n, rfl⟩, ?_⟩
      simp; omega
    · exact ⟨Or.inr ⟨j, rfl⟩, hre⟩
  · rintro ⟨(⟨n, rfl⟩ | ⟨j, rfl⟩), hre⟩
    · left
      refine ⟨n, ?_, rfl⟩
      have hn : (n : ℝ) ≤ (N : ℝ) := by simpa using hre
      have : n ≤ N := Nat.cast_le.mp hn
      omega
    · exact Or.inr ⟨⟨j, rfl⟩, hre⟩

/-! ### Generating functions and saddle-point auxiliary functions -/

/-- Logarithmic generating series
$$\mathscr{L}_\ell(z) := \sum_{\delta_1,\dots,\delta_\ell = 1}^\infty
  \delta_1^{\ell - 2}\delta_2^{\ell - 3}\cdots\delta_{\ell - 1}^0 \delta_\ell^{-1}\,
  z^{\delta_1\cdots\delta_\ell}$$
for $|z| < 1$ and $\ell \ge 1$. -/
noncomputable def logGenFun (ℓ : ℕ) (z : ℂ) : ℂ :=
  ∑' δ : Fin ℓ → ℕ+,
    (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
      z ^ (∏ j : Fin ℓ, (δ j : ℕ))

theorem logGenFun_def (ℓ : ℕ) (z : ℂ) :
    logGenFun ℓ z =
      ∑' δ : Fin ℓ → ℕ+,
        (∏ j : Fin ℓ, ((δ j : ℕ) : ℂ) ^ ((ℓ : ℤ) - 2 - (j : ℤ))) *
          z ^ (∏ j : Fin ℓ, (δ j : ℕ)) := by rfl

/-- Analytic bivariate generating function $\mathscr{G}_\ell(x, z) := \exp(x\,\mathscr{L}_\ell(z))$
on $\mathbb{C} \times \{|z| < 1\}$. -/
noncomputable def bivariateGenFun (ℓ : ℕ) (x z : ℂ) : ℂ :=
  Complex.exp (x * logGenFun ℓ z)

theorem bivariateGenFun_def (ℓ : ℕ) (x z : ℂ) :
    bivariateGenFun ℓ x z = Complex.exp (x * logGenFun ℓ z) := by rfl

@[simp] theorem bivariateGenFun_apply (ℓ : ℕ) (x z : ℂ) :
    bivariateGenFun ℓ x z = Complex.exp (x * logGenFun ℓ z) := by rfl

/-- Contour maximum $\mathscr{M}_\ell(t, \rho) := \sup_{\theta, \omega \in (-\pi, \pi)}
|z^{-n} x^{-k} \mathscr{G}_\ell(x, z)|$ on $|z| = e^{-t}, |x| = \rho$. -/
noncomputable def contourMaxModulus (ℓ n k : ℕ) (t ρ : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦
    let z : ℂ := Complex.exp (-(t : ℂ) + Complex.I * (p.1 : ℂ))
    let x : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
    ‖z ^ (-(n : ℤ)) * x ^ (-(k : ℤ)) * bivariateGenFun ℓ x z‖) ''
    (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi))

theorem contourMaxModulus_def (ℓ n k : ℕ) (t ρ : ℝ) :
    contourMaxModulus ℓ n k t ρ =
      sSup ((fun p : ℝ × ℝ ↦
        let z : ℂ := Complex.exp (-(t : ℂ) + Complex.I * (p.1 : ℂ))
        let x : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
        ‖z ^ (-(n : ℤ)) * x ^ (-(k : ℤ)) * bivariateGenFun ℓ x z‖) ''
        (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by rfl

/-- Saddle-point ratio function $h_\ell(t) := (\ell - 1)\, Z_{\ell - 1}^{[\ell]}(t) /
Z_\ell^{[\ell]}(t)$ for $t > 0$. -/
noncomputable def saddleRatio (ℓ : ℕ) (t : ℝ) : ℝ :=
  ((ℓ : ℝ) - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) t / staircaseZ ℓ (ℓ : ℤ) t

theorem saddleRatio_def (ℓ : ℕ) : saddleRatio ℓ = fun t : ℝ ↦
    ((ℓ : ℝ) - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) t / staircaseZ ℓ (ℓ : ℤ) t := by rfl

@[simp] theorem saddleRatio_apply (ℓ : ℕ) (t : ℝ) : saddleRatio ℓ t =
    ((ℓ : ℝ) - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) t / staircaseZ ℓ (ℓ : ℤ) t := by rfl

/-- Scaled $Z$-series $U_\ell(t) := \mathcal{K}_\ell^{-1} t^\ell Z_\ell^{[\ell]}(t)$. -/
noncomputable def scaledZSelf (ℓ : ℕ) (t : ℝ) : ℝ :=
  (zetaProdConst ℓ)⁻¹ * t ^ ℓ * staircaseZ ℓ (ℓ : ℤ) t

theorem scaledZSelf_def (ℓ : ℕ) :
    scaledZSelf ℓ = fun t : ℝ ↦ (zetaProdConst ℓ)⁻¹ * t ^ ℓ * staircaseZ ℓ (ℓ : ℤ) t := by rfl

@[simp] theorem scaledZSelf_apply (ℓ : ℕ) (t : ℝ) :
    scaledZSelf ℓ t = (zetaProdConst ℓ)⁻¹ * t ^ ℓ * staircaseZ ℓ (ℓ : ℤ) t := by rfl

/-- Scaled $Z$-series $V_\ell(t) := (\ell - 1)\mathcal{K}_\ell^{-1} t^{\ell - 1}
Z_{\ell - 1}^{[\ell]}(t)$. -/
noncomputable def scaledZPred (ℓ : ℕ) (t : ℝ) : ℝ :=
  ((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ * t ^ (ℓ - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) t

theorem scaledZPred_def (ℓ : ℕ) : scaledZPred ℓ = fun t : ℝ ↦
    ((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ * t ^ (ℓ - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) t := by rfl

@[simp] theorem scaledZPred_apply (ℓ : ℕ) (t : ℝ) : scaledZPred ℓ t =
    ((ℓ : ℝ) - 1) * (zetaProdConst ℓ)⁻¹ * t ^ (ℓ - 1) * staircaseZ ℓ ((ℓ : ℤ) - 1) t := by rfl

end Papers.arxiv_2506_06894
