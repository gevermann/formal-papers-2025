module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Poggioni, Didier Clamond, Yves
   D'Angelo, "A new class of finite difference methods: The zigzag schemes", arXiv:2505.17969
   (v1), https://arxiv.org/abs/2505.17969v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zigzag Collocated Finite Difference Schemes

Formalization of the collocated zigzag finite difference operators, alternating stencil geometry,
exact Lagrange-derived weights $Z_N^j$, $N$-th order polynomial exactness proofs for both the
weights and the first- and second-derivative operators, explicit closed-form formulas, and
low-order coefficient tables from Section 4.1 of Poggioni, Clamond, and D'Angelo
(`arXiv:2505.17969v1`).

## Main declarations

* `Papers.arxiv_2505_17969.zigzagNode`: alternating integer stencil offset `s_j = -(-1)^j j`
  matching Figures 1 and 2 (`\ref{stencilF}` and `\ref{stencilB}`).
* `Papers.arxiv_2505_17969.zigzagCoeff`, `Papers.arxiv_2505_17969.zigzagCoeff_polynomial_exact`,
  `Papers.arxiv_2505_17969.zigzagDiff1`, `Papers.arxiv_2505_17969.zigzagDiff1_monomial_exact`,
  `Papers.arxiv_2505_17969.zigzagDiff2`, `Papers.arxiv_2505_17969.zigzagDiff2_monomial_exact`:
  exact $N$-th order collocated zigzag weights $Z_N^j$, rigorous proof of $N$-th order polynomial
  exactness for all $N \ge 1$ (resolving the open proof noted in Footnote 1 of the paper),
  forward-first / backward-first collocated zigzag first- and second-derivative operators
  (Equations (18)–(19)), and operator-level polynomial exactness on monomials `(y - x)^m`.
* `Papers.arxiv_2505_17969.zigzagCoeffPaper`,
  `Papers.arxiv_2505_17969.zigzagCoeffClosedForm`,
  `Papers.arxiv_2505_17969.zigzagCoeff_eq_closedForm`,
  `Papers.arxiv_2505_17969.zigzagCoeffPaper_seven_six_ne_zigzagCoeff`,
  `Papers.arxiv_2505_17969.zigzagCoeff_table_verified`: verbatim closed-form formula from
  Equations (20)–(25) (`\eqref{defZN1}`–`\eqref{defZNj}`), its repaired form for even $j \ge 4$ and
  odd $N$, proof of exact equality for all $N, j$, counterexample at `(N, j) = (7, 6)` where
  Figure 3 (`\label{TabCoeffsZigzag}`, referred to as Table 3 in prose) has the exact value `5/429`
  while Equation (25) (`\eqref{defZNj}`) gives `35/2574`, and verification of all 36 entries of
  Figure 3.

## Source correspondence

`zigzag.tex` (`arXiv:2505.17969v1`):
* Section 4.1 (`\label{ZZ}`, Figures 1–2 `\ref{stencilF}` and `\ref{stencilB}`, Figure 3
  `\label{TabCoeffsZigzag}`, Equations (18)–(25) including `\eqref{defZN1}`–`\eqref{defZNj}`):
  `zigzagNode`, `zigzagCoeff`, `zigzagCoeff_polynomial_exact`, `zigzagDiff1`,
  `zigzagDiff1_monomial_exact`, `zigzagDiff2`, `zigzagDiff2_monomial_exact`, `zigzagCoeffPaper`,
  `zigzagCoeffClosedForm`, `zigzagCoeff_eq_closedForm`, `zigzagCoeff_table_verified`.

## Formalization Notes

* In Section 4.1, Equation (25) (`\eqref{defZNj}`, even `j ≥ 4`) writes `\lceil (N-3)/2 \rceil` and
  `\lceil (N + 2l + 4)/2 \rceil` instead of `\lfloor (N-2)/2 \rfloor` and
  `\lceil (N + 2l + 3)/2 \rceil`. For odd `N ≥ 7` and even `4 ≤ j ≤ N - 1`, Equation (25)
  (`\eqref{defZNj}`) differs from the exact $N$-th order zigzag weights tabulated in Figure 3,
  e.g. at `(N, j) = (7, 6)` where Figure 3 gives `5/429` while
  Equation (25) evaluates to `35/2574` (`zigzagCoeffPaper_seven_six_ne_zigzagCoeff`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2505_17969

/-! ### Section 4.1: Zigzag Stencil Geometry and Exact Lagrange Weights -/

/-- The $j$-th alternating integer offset `s_j = -(-1)^j j` of the forward-first zigzag stencil
(`s_1 = 1, s_2 = -2, s_3 = 3, s_4 = -4, ...`). -/
def zigzagNode (j : ℕ) : ℤ :=
  -((-1 : ℤ) ^ j) * (j : ℤ)

/-- Definitional unfolding of `zigzagNode`. -/
lemma zigzagNode_def (j : ℕ) : zigzagNode j = -((-1 : ℤ) ^ j) * (j : ℤ) := rfl

/-- At `j = 0`, `zigzagNode 0 = 0`. -/
@[simp] lemma zigzagNode_zero : zigzagNode 0 = 0 := by simp [zigzagNode]

/-- For odd `j = 2k + 1`, `zigzagNode (2k + 1) = 2k + 1`. -/
lemma zigzagNode_odd (k : ℕ) : zigzagNode (2 * k + 1) = (2 * k + 1 : ℤ) := by
  simp [zigzagNode, pow_add]

/-- For even `j = 2k`, `zigzagNode (2k) = -2k`. -/
lemma zigzagNode_even (k : ℕ) : zigzagNode (2 * k) = -(2 * k : ℤ) := by
  simp [zigzagNode, pow_mul]

/-- The map `j ↦ zigzagNode j` is injective on `ℕ`. -/
theorem zigzagNode_injective : Function.Injective zigzagNode := by
  intro a b h
  have habs : |zigzagNode a| = |zigzagNode b| := congrArg abs h
  simp only [zigzagNode_def, abs_mul, abs_neg, abs_pow, abs_one, one_pow, one_mul,
    Nat.abs_cast] at habs
  exact Nat.cast_injective habs

/-- For `1 ≤ j`, `zigzagNode j ≠ 0`. -/
lemma zigzagNode_ne_zero {j : ℕ} (hj : 1 ≤ j) : zigzagNode j ≠ 0 := by
  intro h
  have : zigzagNode j = zigzagNode 0 := by simp [h]
  have := zigzagNode_injective this
  omega

/-- Exact rational $N$-th order collocated zigzag weight `Z_N^j` obtained from Lagrange
differentiation at `0` on the stencil `{0, s_1, ..., s_N}`:
`Z_N^j = ∏_{k ∈ Icc 1 N \ {j}} (-s_k) / (s_j - s_k)` for `1 ≤ j ≤ N`, and `0` otherwise. -/
def zigzagCoeff (N j : ℕ) : ℚ :=
  if 1 ≤ j ∧ j ≤ N then
    ∏ k ∈ (Icc 1 N).erase j, (-(zigzagNode k : ℚ) / ((zigzagNode j : ℚ) - (zigzagNode k : ℚ)))
  else 0

/-- Definitional unfolding of `zigzagCoeff`. -/
lemma zigzagCoeff_def (N j : ℕ) :
    zigzagCoeff N j =
      if 1 ≤ j ∧ j ≤ N then
        ∏ k ∈ (Icc 1 N).erase j,
          (-(zigzagNode k : ℚ) / ((zigzagNode j : ℚ) - (zigzagNode k : ℚ)))
      else 0 := rfl

/-- Evaluation at `0` of the Lagrange derivative weights on an arbitrary injective finite stencil
`s` for monomials `x^m` of degree `m < s.card`. -/
lemma lagrange_zero_eval_monomial {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → ℚ) (hx_inj : Set.InjOn x s) (m : ℕ) (hm : m < s.card) :
    ∑ j ∈ s, (∏ k ∈ s.erase j, (-x k / (x j - x k))) * (x j) ^ m = if m = 0 then 1 else 0 := by
  have hpoly :
      (∑ j ∈ s, Polynomial.C ((x j) ^ m) * Lagrange.basis s x j) = Polynomial.X ^ m := by
    have hdeg : (Polynomial.X ^ m : Polynomial ℚ).degree < (s.card : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr hm
    have heq := (Lagrange.eq_interpolate hx_inj hdeg).symm
    simpa [Lagrange.interpolate_apply, Polynomial.eval_X_pow] using heq
  have hcoeff0 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hpoly
  have hsum_coeff : ∀ t : Finset ι,
      (∑ j ∈ t, Polynomial.C ((x j) ^ m) * Lagrange.basis s x j).coeff 0 =
        ∑ j ∈ t, (Polynomial.C ((x j) ^ m) * Lagrange.basis s x j).coeff 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [sum_insert ha, sum_insert ha, Polynomial.coeff_add, ih]
  rw [hsum_coeff s, Polynomial.coeff_X_pow] at hcoeff0
  have hcoeff0' : ∑ j ∈ s, (Polynomial.C (x j ^ m) * Lagrange.basis s x j).coeff 0 =
      if m = 0 then 1 else 0 := by
    simpa only [eq_comm (a := (0 : ℕ)) (b := m)] using hcoeff0
  refine Eq.trans ?_ hcoeff0'
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul, mul_comm]
  congr 1
  simp only [Lagrange.basis, Lagrange.basisDivisor]
  induction (s.erase j) using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha, Polynomial.mul_coeff_zero, ih, Polynomial.mul_coeff_zero,
      Polynomial.coeff_C_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub, div_eq_inv_mul]

/-- Exact $N$-th order polynomial exactness of the collocated zigzag weights `Z_N^j`:
for every `N ≥ 1` and every `1 ≤ m ≤ N`,
`∑_{j=1}^N Z_N^j s_j^{m - 1} = δ_{m, 1}` (equal to `1` for `m = 1` and `0` for `2 ≤ m ≤ N`). -/
theorem zigzagCoeff_polynomial_exact {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∑ j ∈ Icc 1 N, zigzagCoeff N j * ((zigzagNode j : ℚ) ^ (m - 1)) =
      if m = 1 then 1 else 0 := by
  have hm0 : m - 1 < (Icc 1 N).card := by
    rw [Nat.card_Icc]
    omega
  have h1 :
      ∑ j ∈ Icc 1 N, zigzagCoeff N j * ((zigzagNode j : ℚ) ^ (m - 1)) =
        ∑ j ∈ Icc 1 N,
          (∏ k ∈ (Icc 1 N).erase j,
            (-(zigzagNode k : ℚ) / ((zigzagNode j : ℚ) - (zigzagNode k : ℚ)))) *
            ((zigzagNode j : ℚ) ^ (m - 1)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjN⟩ := mem_Icc.mp hj
    simp [zigzagCoeff_def, hj1, hjN]
  rw [h1]
  have hlag := lagrange_zero_eval_monomial (Icc 1 N) (fun j ↦ (zigzagNode j : ℚ))
    (fun a _ b _ hEq ↦ zigzagNode_injective (Int.cast_injective hEq))
    (m - 1) hm0
  rw [hlag]
  have hiff : m - 1 = 0 ↔ m = 1 := by omega
  simp [hiff]

/-- The $N$-th order collocated zigzag finite difference approximation of `f'` at `x` with
orientation sign `s : ℝ` (`s = 1` for forward-first, `s = -1` for backward-first):
`∑_{j=1}^N Z_N^j (f(x + s s_j dx) - f(x)) / (s s_j dx)`. -/
noncomputable def zigzagDiff1 (s : ℝ) (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    ((zigzagCoeff N j : ℝ) : ℂ) *
      (f (x + s * (zigzagNode j : ℝ) * dx) - f x) /
      ((s : ℂ) * ((zigzagNode j : ℝ) : ℂ) * (dx : ℂ))

/-- Definitional unfolding of `zigzagDiff1`. -/
lemma zigzagDiff1_def (s : ℝ) (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    zigzagDiff1 s N dx f x =
      ∑ j ∈ Icc 1 N,
        ((zigzagCoeff N j : ℝ) : ℂ) *
          (f (x + s * (zigzagNode j : ℝ) * dx) - f x) /
          ((s : ℂ) * ((zigzagNode j : ℝ) : ℂ) * (dx : ℂ)) := rfl

/-- Operator-level $N$-th order polynomial exactness of `zigzagDiff1`: for `s ≠ 0`, `dx ≠ 0`,
`1 ≤ N`, and every monomial degree `m ≤ N`, `zigzagDiff1 s N dx` differentiates `y ↦ (y - x)^m`
at `x` with exact value `1` for `m = 1` and `0` otherwise. -/
theorem zigzagDiff1_monomial_exact {s dx : ℝ} (hs : s ≠ 0) (hdx : dx ≠ 0)
    {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (x : ℝ) :
    zigzagDiff1 s N dx (fun y ↦ ((y - x : ℝ) : ℂ) ^ m) x =
      if m = 1 then 1 else 0 := by
  rw [zigzagDiff1_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp
  · have hsum :
        ∑ j ∈ Icc 1 N,
          ((zigzagCoeff N j : ℝ) : ℂ) *
            (((x + s * (zigzagNode j : ℝ) * dx - x : ℝ) : ℂ) ^ m - ((x - x : ℝ) : ℂ) ^ m) /
            ((s : ℂ) * ((zigzagNode j : ℝ) : ℂ) * (dx : ℂ)) =
          ((s : ℂ) * (dx : ℂ)) ^ (m - 1) *
            ∑ j ∈ Icc 1 N, (zigzagCoeff N j : ℂ) * ((zigzagNode j : ℂ) ^ (m - 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hnode_ne : ((zigzagNode j : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast zigzagNode_ne_zero (mem_Icc.mp hj).1
      have hden_ne : (s : ℂ) * ((zigzagNode j : ℝ) : ℂ) * (dx : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) hnode_ne)
          (Complex.ofReal_ne_zero.mpr hdx)
      have hsub1 : (x + s * (zigzagNode j : ℝ) * dx - x : ℝ) = s * (zigzagNode j : ℝ) * dx := by
        ring
      rw [hsub1, sub_self, Complex.ofReal_zero, zero_pow (by omega : m ≠ 0), sub_zero]
      have hcast_h : ((s * (zigzagNode j : ℝ) * dx : ℝ) : ℂ) =
          (s : ℂ) * ((zigzagNode j : ℝ) : ℂ) * (dx : ℂ) := by push_cast; ring
      conv_lhs => rw [hcast_h, show m = (m - 1) + 1 by omega, pow_succ]
      rw [← mul_assoc, mul_div_cancel_right₀ _ hden_ne]
      push_cast; ring
    rw [hsum]
    have hexact := congrArg (algebraMap ℚ ℂ) (zigzagCoeff_polynomial_exact hN hm1 hm)
    simp only [eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] at hexact
    rw [hexact]
    by_cases hm_one : m = 1
    · subst hm_one; simp
    · simp [hm_one]

/-- The $N$-th order collocated zigzag finite difference approximation of `f''` at `x` with
orientation sign `s : ℝ` (`s = 1` for forward-first, `s = -1` for backward-first):
`∑_{j=1}^N Z_N^j (f(x + 2 s s_j dx) - 2 f(x + s s_j dx) + f(x)) / (j dx)^2`. -/
noncomputable def zigzagDiff2 (s : ℝ) (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    ((zigzagCoeff N j : ℝ) : ℂ) *
      (f (x + 2 * s * (zigzagNode j : ℝ) * dx) - 2 * f (x + s * (zigzagNode j : ℝ) * dx) + f x) /
      (((j : ℂ) * (dx : ℂ)) ^ 2)

/-- Definitional unfolding of `zigzagDiff2`. -/
lemma zigzagDiff2_def (s : ℝ) (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    zigzagDiff2 s N dx f x =
      ∑ j ∈ Icc 1 N,
        ((zigzagCoeff N j : ℝ) : ℂ) *
          (f (x + 2 * s * (zigzagNode j : ℝ) * dx) -
            2 * f (x + s * (zigzagNode j : ℝ) * dx) + f x) /
          (((j : ℂ) * (dx : ℂ)) ^ 2) := rfl

private lemma zigzagNode_sq (j : ℕ) : (zigzagNode j) ^ 2 = (j : ℤ) ^ 2 := by
  rw [zigzagNode_def, mul_pow, neg_sq, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow,
    one_mul]

/-- Operator-level $N$-th order polynomial exactness of `zigzagDiff2`: for `s^2 = 1`, `dx ≠ 0`,
`1 ≤ N`, and every monomial degree `m ≤ N + 1`, `zigzagDiff2 s N dx` differentiates `y ↦ (y - x)^m`
twice at `x` with exact value `2` for `m = 2` and `0` otherwise. -/
theorem zigzagDiff2_monomial_exact {s dx : ℝ} (hs : s ^ 2 = 1) (hdx : dx ≠ 0)
    {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N + 1) (x : ℝ) :
    zigzagDiff2 s N dx (fun y ↦ ((y - x : ℝ) : ℂ) ^ m) x =
      if m = 2 then 2 else 0 := by
  rw [zigzagDiff2_def]
  rcases m with _ | _ | m'
  · simp [show (1 : ℂ) - 2 + 1 = 0 by ring]
  · rw [zero_add]
    simp only [pow_one, sub_self, Complex.ofReal_zero, add_zero, Nat.reduceEqDiff, ↓reduceIte]
    refine sum_eq_zero fun j _ ↦ ?_
    have hnum : ((x + 2 * s * (zigzagNode j : ℝ) * dx - x : ℝ) : ℂ) -
        2 * ((x + s * (zigzagNode j : ℝ) * dx - x : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [hnum, mul_zero, zero_div]
  · have hsum :
        ∑ j ∈ Icc 1 N,
          ((zigzagCoeff N j : ℝ) : ℂ) *
            (((x + 2 * s * (zigzagNode j : ℝ) * dx - x : ℝ) : ℂ) ^ (m' + 2) -
              2 * ((x + s * (zigzagNode j : ℝ) * dx - x : ℝ) : ℂ) ^ (m' + 2) +
              ((x - x : ℝ) : ℂ) ^ (m' + 2)) /
            (((j : ℂ) * (dx : ℂ)) ^ 2) =
          (((2 : ℂ) ^ (m' + 2) - 2) * ((s : ℂ) * (dx : ℂ)) ^ m') *
            ∑ j ∈ Icc 1 N, (zigzagCoeff N j : ℂ) * ((zigzagNode j : ℂ) ^ m') := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hj).1; omega)
      have hden_ne : (((j : ℂ) * (dx : ℂ)) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero hj_ne (Complex.ofReal_ne_zero.mpr hdx))
      have hsub2 : ((x + 2 * s * (zigzagNode j : ℝ) * dx - x : ℝ) : ℂ) =
          2 * ((s : ℂ) * (zigzagNode j : ℂ) * (dx : ℂ)) := by push_cast; ring
      have hsub1 : ((x + s * (zigzagNode j : ℝ) * dx - x : ℝ) : ℂ) =
          (s : ℂ) * (zigzagNode j : ℂ) * (dx : ℂ) := by push_cast; ring
      rw [hsub2, hsub1, sub_self, Complex.ofReal_zero, zero_pow (by omega : m' + 2 ≠ 0), add_zero]
      set hj_step : ℂ := (s : ℂ) * (zigzagNode j : ℂ) * (dx : ℂ)
      have hnum_pow : (2 * hj_step) ^ (m' + 2) - 2 * hj_step ^ (m' + 2) =
          (((2 : ℂ) ^ (m' + 2) - 2) * hj_step ^ m') * hj_step ^ 2 := by
        rw [mul_pow, pow_add hj_step m' 2]; ring
      have hs_c : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
      have hnode_sq : (zigzagNode j : ℂ) ^ 2 = (j : ℂ) ^ 2 := by
        simpa [Int.cast_pow, Int.cast_natCast] using congrArg (Int.cast (R := ℂ)) (zigzagNode_sq j)
      have hstep_sq : hj_step ^ 2 = ((j : ℂ) * (dx : ℂ)) ^ 2 := by
        dsimp [hj_step]
        calc
          ((s : ℂ) * (zigzagNode j : ℂ) * (dx : ℂ)) ^ 2 =
              (s : ℂ) ^ 2 * (zigzagNode j : ℂ) ^ 2 * (dx : ℂ) ^ 2 := by ring
          _ = 1 * (j : ℂ) ^ 2 * (dx : ℂ) ^ 2 := by rw [hs_c, hnode_sq]
          _ = ((j : ℂ) * (dx : ℂ)) ^ 2 := by ring
      rw [hnum_pow, hstep_sq, ← mul_assoc, mul_div_cancel_right₀ _ hden_ne]
      dsimp [hj_step]; ring
    rw [hsum]
    have hexact := congrArg (algebraMap ℚ ℂ)
      (zigzagCoeff_polynomial_exact hN (by omega : 1 ≤ m' + 1) (by omega : m' + 1 ≤ N))
    simp only [Nat.add_sub_cancel, eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_intCast] at hexact
    rw [hexact]
    rcases m' with _ | m''
    · norm_num
    · simp [show ¬ (m'' + 1 + 1 + 1 = 2) by omega]

/-! ### Closed-Form Formula for $Z_N^j$, Coefficient Table Verification, and Counterexample -/

/-- Integer floor division `⌊z / 2⌋` used in the closed-form weight formulas. -/
def floorDiv2 (z : ℤ) : ℤ := z / 2

/-- Definitional unfolding of `floorDiv2`. -/
lemma floorDiv2_def (z : ℤ) : floorDiv2 z = z / 2 := rfl

/-- Integer ceiling division `⌈z / 2⌉` used in the closed-form weight formulas. -/
def ceilDiv2 (z : ℤ) : ℤ := (z + 1) / 2

/-- Definitional unfolding of `ceilDiv2`. -/
lemma ceilDiv2_def (z : ℤ) : ceilDiv2 z = (z + 1) / 2 := rfl

/-- Candidate closed-form formula for `Z_N^j` using `⌈(N - 3) / 2⌉` and `⌈(N + 2l + 4) / 2⌉` in
the even `j ≥ 4` branch; this agrees with `zigzagCoeff` for even `N`, for odd `j`, and for `j ≤ 2`,
but differs at odd `N ≥ 7` and even `4 ≤ j ≤ N - 1` (compare `zigzagCoeffClosedForm` and
`zigzagCoeffPaper_seven_six_ne_zigzagCoeff`). -/
def zigzagCoeffPaper (N j : ℕ) : ℚ :=
  if j = 0 ∨ N < j then 0
  else if j = 1 then
    (2 * (Nat.factorial N : ℚ) / (Nat.factorial (N + 1) : ℚ)) * (floorDiv2 ((N : ℤ) + 1) : ℚ)
  else if j = 2 then
    (2 * (Nat.factorial N : ℚ) / (Nat.factorial (N + 2) : ℚ)) *
      (floorDiv2 N : ℚ) * (ceilDiv2 ((N : ℤ) + 1) : ℚ)
  else if Odd j then
    let m := (j - 1) / 2
    ((-1 : ℚ) ^ (j / 2)) *
      ((2 * (N : ℚ) + (j : ℚ) - 2 - ((j : ℚ) + 2) * (-1 : ℚ) ^ N) /
        ((Nat.factorial m : ℚ) * (Nat.factorial (N + j) : ℚ))) *
      ((Nat.factorial (j - 2) : ℚ) * (Nat.factorial N : ℚ) / (Nat.factorial (m - 1) : ℚ)) *
      (floorDiv2 N : ℚ) * (ceilDiv2 ((N : ℤ) + 1) : ℚ) *
      ∏ l ∈ Icc 1 (m - 1), (floorDiv2 ((N : ℤ) - 2 * (l : ℤ) - 1) : ℚ) *
        (ceilDiv2 ((N : ℤ) + 2 * (l : ℤ) + 1) : ℚ)
  else
    let m := j / 2
    ((-1 : ℚ) ^ (1 + m)) * ((Nat.factorial j : ℚ) * (Nat.factorial N : ℚ) /
        (((Nat.factorial m : ℚ) ^ 2) * (Nat.factorial (N + j) : ℚ))) *
      (floorDiv2 N : ℚ) * (ceilDiv2 ((N : ℤ) + 1) : ℚ) *
      (ceilDiv2 ((N : ℤ) - 3) : ℚ) * (ceilDiv2 ((N : ℤ) + 3) : ℚ) *
      ∏ l ∈ Icc 1 (m - 2), (floorDiv2 ((N : ℤ) - 2 * (l : ℤ) - 2) : ℚ) *
        (ceilDiv2 ((N : ℤ) + 2 * (l : ℤ) + 4) : ℚ)

/-- Definitional unfolding of `zigzagCoeffPaper`. -/
lemma zigzagCoeffPaper_def (N j : ℕ) :
    zigzagCoeffPaper N j =
      if j = 0 ∨ N < j then 0
      else if j = 1 then
        (2 * (Nat.factorial N : ℚ) / (Nat.factorial (N + 1) : ℚ)) * (floorDiv2 ((N : ℤ) + 1) : ℚ)
      else if j = 2 then
        (2 * (Nat.factorial N : ℚ) / (Nat.factorial (N + 2) : ℚ)) *
          (floorDiv2 N : ℚ) * (ceilDiv2 ((N : ℤ) + 1) : ℚ)
      else if Odd j then
        let m := (j - 1) / 2
        ((-1 : ℚ) ^ (j / 2)) *
          ((2 * (N : ℚ) + (j : ℚ) - 2 - ((j : ℚ) + 2) * (-1 : ℚ) ^ N) /
            ((Nat.factorial m : ℚ) * (Nat.factorial (N + j) : ℚ))) *
          ((Nat.factorial (j - 2) : ℚ) * (Nat.factorial N : ℚ) / (Nat.factorial (m - 1) : ℚ)) *
          (floorDiv2 N : ℚ) * (ceilDiv2 ((N : ℤ) + 1) : ℚ) *
          ∏ l ∈ Icc 1 (m - 1), (floorDiv2 ((N : ℤ) - 2 * (l : ℤ) - 1) : ℚ) *
            (ceilDiv2 ((N : ℤ) + 2 * (l : ℤ) + 1) : ℚ)
      else
        let m := j / 2
        ((-1 : ℚ) ^ (1 + m)) * ((Nat.factorial j : ℚ) * (Nat.factorial N : ℚ) /
            (((Nat.factorial m : ℚ) ^ 2) * (Nat.factorial (N + j) : ℚ))) *
          (floorDiv2 N : ℚ) * (ceilDiv2 ((N : ℤ) + 1) : ℚ) *
          (ceilDiv2 ((N : ℤ) - 3) : ℚ) * (ceilDiv2 ((N : ℤ) + 3) : ℚ) *
          ∏ l ∈ Icc 1 (m - 2), (floorDiv2 ((N : ℤ) - 2 * (l : ℤ) - 2) : ℚ) *
            (ceilDiv2 ((N : ℤ) + 2 * (l : ℤ) + 4) : ℚ) := rfl

/-- Repaired closed-form formula for `Z_N^j` valid for all `N` and `j`, replacing
`⌈(N - 3) / 2⌉` and `⌈(N + 2l + 4) / 2⌉` in the even `j ≥ 4` branch by `⌊(N - 2) / 2⌋` and
`⌈(N + 2l + 3) / 2⌉`. -/
def zigzagCoeffClosedForm (N j : ℕ) : ℚ :=
  if j = 0 ∨ N < j then 0
  else if j = 1 then
    (2 * (Nat.factorial N : ℚ) / (Nat.factorial (N + 1) : ℚ)) * (floorDiv2 ((N : ℤ) + 1) : ℚ)
  else if j = 2 then
    (2 * (Nat.factorial N : ℚ) / (Nat.factorial (N + 2) : ℚ)) *
      (floorDiv2 N : ℚ) * (ceilDiv2 ((N : ℤ) + 1) : ℚ)
  else if Odd j then
    let m := (j - 1) / 2
    ((-1 : ℚ) ^ (j / 2)) *
      ((2 * (N : ℚ) + (j : ℚ) - 2 - ((j : ℚ) + 2) * (-1 : ℚ) ^ N) /
        ((Nat.factorial m : ℚ) * (Nat.factorial (N + j) : ℚ))) *
      ((Nat.factorial (j - 2) : ℚ) * (Nat.factorial N : ℚ) / (Nat.factorial (m - 1) : ℚ)) *
      (floorDiv2 N : ℚ) * (ceilDiv2 ((N : ℤ) + 1) : ℚ) *
      ∏ l ∈ Icc 1 (m - 1), (floorDiv2 ((N : ℤ) - 2 * (l : ℤ) - 1) : ℚ) *
        (ceilDiv2 ((N : ℤ) + 2 * (l : ℤ) + 1) : ℚ)
  else
    let m := j / 2
    ((-1 : ℚ) ^ (1 + m)) * ((Nat.factorial j : ℚ) * (Nat.factorial N : ℚ) /
        (((Nat.factorial m : ℚ) ^ 2) * (Nat.factorial (N + j) : ℚ))) *
      ∏ r ∈ range m, (floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℚ) *
        (ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℚ)

/-- Definitional unfolding of `zigzagCoeffClosedForm`. -/
lemma zigzagCoeffClosedForm_def (N j : ℕ) :
    zigzagCoeffClosedForm N j =
      if j = 0 ∨ N < j then 0
      else if j = 1 then
        (2 * (Nat.factorial N : ℚ) / (Nat.factorial (N + 1) : ℚ)) * (floorDiv2 ((N : ℤ) + 1) : ℚ)
      else if j = 2 then
        (2 * (Nat.factorial N : ℚ) / (Nat.factorial (N + 2) : ℚ)) *
          (floorDiv2 N : ℚ) * (ceilDiv2 ((N : ℤ) + 1) : ℚ)
      else if Odd j then
        let m := (j - 1) / 2
        ((-1 : ℚ) ^ (j / 2)) *
          ((2 * (N : ℚ) + (j : ℚ) - 2 - ((j : ℚ) + 2) * (-1 : ℚ) ^ N) /
            ((Nat.factorial m : ℚ) * (Nat.factorial (N + j) : ℚ))) *
          ((Nat.factorial (j - 2) : ℚ) * (Nat.factorial N : ℚ) / (Nat.factorial (m - 1) : ℚ)) *
          (floorDiv2 N : ℚ) * (ceilDiv2 ((N : ℤ) + 1) : ℚ) *
          ∏ l ∈ Icc 1 (m - 1), (floorDiv2 ((N : ℤ) - 2 * (l : ℤ) - 1) : ℚ) *
            (ceilDiv2 ((N : ℤ) + 2 * (l : ℤ) + 1) : ℚ)
      else
        let m := j / 2
        ((-1 : ℚ) ^ (1 + m)) * ((Nat.factorial j : ℚ) * (Nat.factorial N : ℚ) /
            (((Nat.factorial m : ℚ) ^ 2) * (Nat.factorial (N + j) : ℚ))) *
          ∏ r ∈ range m, (floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℚ) *
            (ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℚ) := rfl

/-- Compact unified factorial representation of the collocated zigzag weights `Z_N^j`. -/
def zigzagCoeffCompact (N j : ℕ) : ℚ :=
  if j = 0 ∨ N < j then 0
  else if j = 1 then
    if Even N then (N : ℚ) / ((N : ℚ) + 1) else 1
  else if Odd j then
    let m := (j - 1) / 2; let K := N / 2
    if Even N then
      ((-1 : ℚ) ^ m) * 4 * (Nat.factorial (2 * m - 1) : ℚ) * (Nat.factorial N : ℚ) *
        (Nat.factorial (K + m) : ℚ) / ((Nat.factorial m : ℚ) * (Nat.factorial (m - 1) : ℚ) *
          (Nat.factorial (N + j) : ℚ) * (Nat.factorial (K - m - 1) : ℚ))
    else
      ((-1 : ℚ) ^ m) * 4 * (Nat.factorial (2 * m - 1) : ℚ) * (Nat.factorial N : ℚ) *
        (Nat.factorial (K + m + 1) : ℚ) / ((Nat.factorial m : ℚ) * (Nat.factorial (m - 1) : ℚ) *
          (Nat.factorial (N + j) : ℚ) * (Nat.factorial (K - m) : ℚ))
  else
    let m := j / 2; let K := N / 2
    ((-1 : ℚ) ^ (1 + m)) * (Nat.factorial j : ℚ) * (Nat.factorial N : ℚ) *
      (Nat.factorial (K + m) : ℚ) / (((Nat.factorial m : ℚ) ^ 2) *
        (Nat.factorial (N + j) : ℚ) * (Nat.factorial (K - m) : ℚ))

/-- Definitional unfolding of `zigzagCoeffCompact`. -/
lemma zigzagCoeffCompact_def (N j : ℕ) :
    zigzagCoeffCompact N j =
      if j = 0 ∨ N < j then 0
      else if j = 1 then
        if Even N then (N : ℚ) / ((N : ℚ) + 1) else 1
      else if Odd j then
        let m := (j - 1) / 2; let K := N / 2
        if Even N then
          ((-1 : ℚ) ^ m) * 4 * (Nat.factorial (2 * m - 1) : ℚ) * (Nat.factorial N : ℚ) *
            (Nat.factorial (K + m) : ℚ) /
            ((Nat.factorial m : ℚ) * (Nat.factorial (m - 1) : ℚ) *
              (Nat.factorial (N + j) : ℚ) * (Nat.factorial (K - m - 1) : ℚ))
        else
          ((-1 : ℚ) ^ m) * 4 * (Nat.factorial (2 * m - 1) : ℚ) * (Nat.factorial N : ℚ) *
            (Nat.factorial (K + m + 1) : ℚ) /
            ((Nat.factorial m : ℚ) * (Nat.factorial (m - 1) : ℚ) *
              (Nat.factorial (N + j) : ℚ) * (Nat.factorial (K - m) : ℚ))
      else
        let m := j / 2; let K := N / 2
        ((-1 : ℚ) ^ (1 + m)) * (Nat.factorial j : ℚ) * (Nat.factorial N : ℚ) *
          (Nat.factorial (K + m) : ℚ) / (((Nat.factorial m : ℚ) ^ 2) *
            (Nat.factorial (N + j) : ℚ) * (Nat.factorial (K - m) : ℚ)) := rfl

private lemma prod_sub_eq_factorial_div (K m : ℕ) (hm : m ≤ K) :
    (∏ r ∈ range m, ((K - r : ℕ) : ℚ)) =
      (Nat.factorial K : ℚ) / (Nat.factorial (K - m) : ℚ) := by
  induction m with
  | zero => simp [div_self (Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero K))]
  | succ m ih =>
    rw [prod_range_succ, ih (by omega)]
    have hfac : (Nat.factorial (K - m) : ℚ) =
        ((K - m : ℕ) : ℚ) * (Nat.factorial (K - (m + 1)) : ℚ) := by
      conv_lhs => rw [show K - m = (K - (m + 1)) + 1 by omega, Nat.factorial_succ]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : m + 1 ≤ K),
        Nat.cast_sub (by omega : m ≤ K)]
      push_cast; ring
    rw [hfac]
    have hp1 : (Nat.factorial (K - (m + 1)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp2 : ((K - m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hp1, hp2]

/-- Rising-factorial product identity `∏_{r < m} (K + 1 + r) = (K + m)! / K!`. -/
lemma prod_add_one_eq_factorial_div (K m : ℕ) :
    (∏ r ∈ range m, ((K + 1 + r : ℕ) : ℚ)) =
      (Nat.factorial (K + m) : ℚ) / (Nat.factorial K : ℚ) := by
  induction m with
  | zero => simp [div_self (Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero K))]
  | succ m ih =>
    rw [prod_range_succ, ih]
    have hfac : (Nat.factorial (K + (m + 1)) : ℚ) =
        ((K + 1 + m : ℕ) : ℚ) * (Nat.factorial (K + m) : ℚ) := by
      conv_lhs => rw [show K + (m + 1) = (K + m) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    rw [hfac]
    have hp : (Nat.factorial K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hp]

private lemma zigzagCoeffClosedForm_eq_compact (N j : ℕ) :
    zigzagCoeffClosedForm N j = zigzagCoeffCompact N j := by
  by_cases h0 : j = 0 ∨ N < j
  · simp [zigzagCoeffClosedForm, zigzagCoeffCompact, h0]
  push Not at h0
  obtain ⟨hj0, hjN⟩ := h0
  by_cases hj1 : j = 1
  · subst hj1
    simp only [zigzagCoeffClosedForm, zigzagCoeffCompact, one_ne_zero, false_or, not_lt_of_ge hjN,
      ↓reduceIte]
    rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
    · have hfl : floorDiv2 ((K + K : ℕ) + 1) = (K : ℤ) := by unfold floorDiv2; omega
      have hev : Even (K + K) := ⟨K, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev)), hfl, Nat.factorial_succ (K + K)]
      push_cast
      have hp : (Nat.factorial (K + K) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd : (2 * (K : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hp, hd]; ring
    · have hfl : floorDiv2 ((2 * K + 1 : ℕ) + 1) = (K + 1 : ℤ) := by unfold floorDiv2; omega
      have hodd : ¬ Even (2 * K + 1) := by simp
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h)), hfl, Nat.factorial_succ (2 * K + 1)]
      push_cast
      have hp : (Nat.factorial (2 * K + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd : (2 * (K : ℚ) + 2) ≠ 0 := by positivity
      field_simp [hp, hd]; ring
  by_cases hj2 : j = 2
  · subst hj2
    simp only [zigzagCoeffClosedForm, zigzagCoeffCompact, OfNat.ofNat_ne_zero, false_or,
      not_lt_of_ge hjN, OfNat.ofNat_ne_one, Nat.not_odd_iff_even.mpr ⟨1, rfl⟩, ↓reduceIte]
    rw [Nat.div_self (by omega : 0 < 2)]
    have hp1 : (Nat.factorial 1 : ℚ) ≠ 0 := by norm_num [Nat.factorial]
    have hp2 : (Nat.factorial (N + 2) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp3 : (Nat.factorial (N / 2 - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_n : (Nat.factorial (N / 2 + 1) : ℚ) =
        ((N / 2 + 1 : ℕ) : ℚ) * (Nat.factorial (N / 2) : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_k : (Nat.factorial (N / 2) : ℚ) =
        ((N / 2 : ℕ) : ℚ) * (Nat.factorial (N / 2 - 1) : ℚ) := by
      conv_lhs => rw [show N / 2 = (N / 2 - 1) + 1 by omega, Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ N / 2)]; push_cast; ring
    rw [hfac_n, hfac_k]
    have hfN : floorDiv2 (N : ℤ) = ((N / 2 : ℕ) : ℤ) := by unfold floorDiv2; omega
    have hcN : ceilDiv2 ((N : ℤ) + 1) = ((N / 2 + 1 : ℕ) : ℤ) := by unfold ceilDiv2; omega
    rw [hfN, hcN]; push_cast; field_simp [hp1, hp2, hp3]; norm_num [Nat.factorial]
    rw [show ((N : ℤ) / 2) = ((N / 2 : ℕ) : ℤ) by omega, Int.cast_natCast]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- j = 2 * m with m ≥ 2
    rw [← two_mul] at hj0 hjN hj1 hj2 ⊢
    have hm2 : 2 ≤ m := by omega
    have hev_m : Even (2 * m) := ⟨m, by ring⟩
    simp only [zigzagCoeffClosedForm, zigzagCoeffCompact, hj0, false_or, not_lt_of_ge hjN, hj1, hj2,
      Nat.not_odd_iff_even.mpr hev_m, ↓reduceIte]
    rw [show 2 * m / 2 = m by omega]
    have hprod_eq :
        (∏ r ∈ range m, (floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℚ) *
            (ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℚ)) =
          (Nat.factorial (N / 2 + m) : ℚ) / (Nat.factorial (N / 2 - m) : ℚ) := by
      rw [prod_mul_distrib]
      have h1 : (∏ r ∈ range m, (floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℚ)) =
          (Nat.factorial (N / 2) : ℚ) / (Nat.factorial (N / 2 - m) : ℚ) := by
        rw [← prod_sub_eq_factorial_div (N / 2) m (by omega)]
        refine prod_congr rfl fun r hr ↦ ?_
        have hr_lt : r < m := mem_range.mp hr
        rw [show floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) = ((N / 2 - r : ℕ) : ℤ) by
          unfold floorDiv2; omega, Int.cast_natCast]
      have h2 : (∏ r ∈ range m, (ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℚ)) =
          (Nat.factorial (N / 2 + m) : ℚ) / (Nat.factorial (N / 2) : ℚ) := by
        rw [← prod_add_one_eq_factorial_div (N / 2) m]
        refine prod_congr rfl fun r _ ↦ ?_
        rw [show ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) = ((N / 2 + 1 + r : ℕ) : ℤ) by
          unfold ceilDiv2; omega, Int.cast_natCast]
      rw [h1, h2]
      have hp : (Nat.factorial (N / 2) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hp]
    rw [hprod_eq]
    have hp1 : ((Nat.factorial m : ℚ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hp2 : (Nat.factorial (N + 2 * m) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp3 : (Nat.factorial (N / 2 - m) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hp1, hp2, hp3]
  · -- j = 2 * m + 1 with m ≥ 1
    have hm1 : 1 ≤ m := by omega
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp only [zigzagCoeffClosedForm, zigzagCoeffCompact, hj0, false_or, not_lt_of_ge hjN, hj1, hj2,
      hodd, ↓reduceIte]
    have hdiv1 : (2 * m + 1 - 1) / 2 = m := by omega
    have hdiv2 : (2 * m + 1) / 2 = m := by omega
    have hsub2 : 2 * m + 1 - 2 = 2 * m - 1 := by omega
    rw [hdiv1, hdiv2, hsub2]
    rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
    · rw [← two_mul] at hjN ⊢
      have hev : Even (2 * K) := ⟨K, by ring⟩
      have hK : 2 * K / 2 = K := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev)), hK]
      have hprod_eq :
          (floorDiv2 ((2 * K : ℕ) : ℤ) : ℚ) * (ceilDiv2 (((2 * K : ℕ) : ℤ) + 1) : ℚ) *
            (∏ l ∈ Icc 1 (m - 1),
              (floorDiv2 (((2 * K : ℕ) : ℤ) - 2 * (l : ℤ) - 1) : ℚ) *
                (ceilDiv2 (((2 * K : ℕ) : ℤ) + 2 * (l : ℤ) + 1) : ℚ)) =
            (Nat.factorial (K + m) : ℚ) /
              (((K - 1 : ℕ) : ℚ) * (Nat.factorial (K - m - 1) : ℚ)) := by
        have h1 : (∏ l ∈ Icc 1 (m - 1),
            (floorDiv2 (((2 * K : ℕ) : ℤ) - 2 * (l : ℤ) - 1) : ℚ)) =
            (Nat.factorial (K - 2) : ℚ) / (Nat.factorial (K - m - 1) : ℚ) := by
          have hbij :
              (∏ l ∈ Icc 1 (m - 1),
                (floorDiv2 (((2 * K : ℕ) : ℤ) - 2 * (l : ℤ) - 1) : ℚ)) =
                ∏ r ∈ range (m - 1), (((K - 2) - r : ℕ) : ℚ) := by
            refine prod_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
            · intro l hl; simp only [mem_Icc] at hl; exact mem_range.mpr (by omega)
            · intro a ha b hb hEq; simp only [mem_Icc] at ha hb; omega
            · intro r hr; simp only [mem_range] at hr
              exact ⟨r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro l hl
              have hl_mem := mem_Icc.mp hl
              have hf : floorDiv2 (((2 * K : ℕ) : ℤ) - 2 * (l : ℤ) - 1) =
                  (((K - 2) - (l - 1) : ℕ) : ℤ) := by
                unfold floorDiv2
                have h1' : 1 ≤ l := hl_mem.1
                have h2' : l ≤ m - 1 := hl_mem.2
                have h3' : 1 ≤ m := hm1
                have h4' : m + 1 ≤ K := by omega
                have h5' : 2 ≤ K := by omega
                zify at h1' h2' h3' h4' h5' ⊢
                omega
              rw [hf, Int.cast_natCast]
          rw [hbij, prod_sub_eq_factorial_div (K - 2) (m - 1) (by omega)]
          have hsub_eq : K - 2 - (m - 1) = K - m - 1 := by omega
          rw [hsub_eq]
        have h2 : (∏ l ∈ Icc 1 (m - 1),
            (ceilDiv2 (((2 * K : ℕ) : ℤ) + 2 * (l : ℤ) + 1) : ℚ)) =
            (Nat.factorial (K + m) : ℚ) / (Nat.factorial (K + 1) : ℚ) := by
          have hbij :
              (∏ l ∈ Icc 1 (m - 1),
                (ceilDiv2 (((2 * K : ℕ) : ℤ) + 2 * (l : ℤ) + 1) : ℚ)) =
                ∏ r ∈ range (m - 1), (((K + 1) + 1 + r : ℕ) : ℚ) := by
            refine prod_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
            · intro l hl; simp only [mem_Icc] at hl; exact mem_range.mpr (by omega)
            · intro a ha b hb hEq; simp only [mem_Icc] at ha hb; omega
            · intro r hr; simp only [mem_range] at hr
              exact ⟨r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro l hl
              have hl_mem := mem_Icc.mp hl
              have hc : ceilDiv2 (((2 * K : ℕ) : ℤ) + 2 * (l : ℤ) + 1) =
                  (((K + 1) + 1 + (l - 1) : ℕ) : ℤ) := by
                unfold ceilDiv2
                have h1' : 1 ≤ l := hl_mem.1
                zify at h1' ⊢
                omega
              rw [hc, Int.cast_natCast]
          rw [hbij, prod_add_one_eq_factorial_div (K + 1) (m - 1)]
          have hadd_eq : K + 1 + (m - 1) = K + m := by omega
          rw [hadd_eq]
        rw [prod_mul_distrib, h1, h2]
        have hf0 : floorDiv2 ((2 * K : ℕ) : ℤ) = (K : ℤ) := by unfold floorDiv2; omega
        have hc0 : ceilDiv2 (((2 * K : ℕ) : ℤ) + 1) = (K + 1 : ℤ) := by unfold ceilDiv2; omega
        rw [hf0, hc0]
        have hfacK1_sub : (Nat.factorial (K - 1) : ℚ) =
            ((K - 1 : ℕ) : ℚ) * (Nat.factorial (K - 2) : ℚ) := by
          have : K - 1 = (K - 2) + 1 := by omega
          conv_lhs => rw [this, Nat.factorial_succ]
          push_cast
          rw [Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_sub (by omega : 1 ≤ K)]
          push_cast; ring
        have hfacK : (Nat.factorial K : ℚ) = (K : ℚ) * (Nat.factorial (K - 1) : ℚ) := by
          have : K = (K - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.factorial_succ]
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ K)]
          push_cast; ring
        have hfacK1 : (Nat.factorial (K + 1) : ℚ) = ((K : ℚ) + 1) * (Nat.factorial K : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfacK1, hfacK, hfacK1_sub]
        have hp1 : (Nat.factorial (K - 2) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hp2 : (Nat.factorial (K - m - 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hd1 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd2 : ((K : ℚ) + 1) ≠ 0 := by positivity
        have hd3 : ((K - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hp1, hp2, hd1, hd2, hd3]
      rw [show ∀ a b c d : ℚ, a * b * c * d = a * (b * c * d) from fun _ _ _ _ ↦ by ring,
        hprod_eq]
      have hpow_ev : (-1 : ℚ) ^ (2 * K) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      rw [hpow_ev]
      have hp1 : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2 : (Nat.factorial (m - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp3 : (Nat.factorial (2 * K + (2 * m + 1)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp4 : (Nat.factorial (K - m - 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd : ((K - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ K)] at hd ⊢
      push_cast at hd ⊢
      field_simp [hp1, hp2, hp3, hp4, hd]
      ring
    · have hoddN : ¬ Even (2 * K + 1) := by simp
      have hK : (2 * K + 1) / 2 = K := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hoddN h)), hK]
      have hprod_eq :
          (floorDiv2 ((2 * K + 1 : ℕ) : ℤ) : ℚ) * (ceilDiv2 (((2 * K + 1 : ℕ) : ℤ) + 1) : ℚ) *
            (∏ l ∈ Icc 1 (m - 1),
              (floorDiv2 (((2 * K + 1 : ℕ) : ℤ) - 2 * (l : ℤ) - 1) : ℚ) *
                (ceilDiv2 (((2 * K + 1 : ℕ) : ℤ) + 2 * (l : ℤ) + 1) : ℚ)) =
            (Nat.factorial (K + m) : ℚ) / (Nat.factorial (K - m) : ℚ) := by
        have h1 : (∏ l ∈ Icc 1 (m - 1),
            (floorDiv2 (((2 * K + 1 : ℕ) : ℤ) - 2 * (l : ℤ) - 1) : ℚ)) =
            (Nat.factorial (K - 1) : ℚ) / (Nat.factorial (K - m) : ℚ) := by
          have hbij :
              (∏ l ∈ Icc 1 (m - 1),
                (floorDiv2 (((2 * K + 1 : ℕ) : ℤ) - 2 * (l : ℤ) - 1) : ℚ)) =
                ∏ r ∈ range (m - 1), (((K - 1) - r : ℕ) : ℚ) := by
            refine prod_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
            · intro l hl; simp only [mem_Icc] at hl; exact mem_range.mpr (by omega)
            · intro a ha b hb hEq; simp only [mem_Icc] at ha hb; omega
            · intro r hr; simp only [mem_range] at hr
              exact ⟨r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro l hl
              have hl_mem := mem_Icc.mp hl
              have hf : floorDiv2 (((2 * K + 1 : ℕ) : ℤ) - 2 * (l : ℤ) - 1) =
                  (((K - 1) - (l - 1) : ℕ) : ℤ) := by
                unfold floorDiv2
                have h1' : 1 ≤ l := hl_mem.1
                have h2' : l ≤ K - 1 := by omega
                zify at h1' h2' ⊢
                omega
              rw [hf, Int.cast_natCast]
          rw [hbij, prod_sub_eq_factorial_div (K - 1) (m - 1) (by omega)]
          have hsub_eq : K - 1 - (m - 1) = K - m := by omega
          rw [hsub_eq]
        have h2 : (∏ l ∈ Icc 1 (m - 1),
            (ceilDiv2 (((2 * K + 1 : ℕ) : ℤ) + 2 * (l : ℤ) + 1) : ℚ)) =
            (Nat.factorial (K + m) : ℚ) / (Nat.factorial (K + 1) : ℚ) := by
          have hbij :
              (∏ l ∈ Icc 1 (m - 1),
                (ceilDiv2 (((2 * K + 1 : ℕ) : ℤ) + 2 * (l : ℤ) + 1) : ℚ)) =
                ∏ r ∈ range (m - 1), (((K + 1) + 1 + r : ℕ) : ℚ) := by
            refine prod_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
            · intro l hl; simp only [mem_Icc] at hl; exact mem_range.mpr (by omega)
            · intro a ha b hb hEq; simp only [mem_Icc] at ha hb; omega
            · intro r hr; simp only [mem_range] at hr
              exact ⟨r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro l hl
              have hl_mem := mem_Icc.mp hl
              have hc : ceilDiv2 (((2 * K + 1 : ℕ) : ℤ) + 2 * (l : ℤ) + 1) =
                  (((K + 1) + 1 + (l - 1) : ℕ) : ℤ) := by
                unfold ceilDiv2
                have h1' : 1 ≤ l := hl_mem.1
                zify at h1' ⊢
                omega
              rw [hc, Int.cast_natCast]
          rw [hbij, prod_add_one_eq_factorial_div (K + 1) (m - 1)]
          have hadd_eq : K + 1 + (m - 1) = K + m := by omega
          rw [hadd_eq]
        rw [prod_mul_distrib, h1, h2]
        have hf0 : floorDiv2 ((2 * K + 1 : ℕ) : ℤ) = (K : ℤ) := by unfold floorDiv2; omega
        have hc0 : ceilDiv2 (((2 * K + 1 : ℕ) : ℤ) + 1) = (K + 1 : ℤ) := by unfold ceilDiv2; omega
        rw [hf0, hc0]
        have hfacK : (Nat.factorial K : ℚ) = (K : ℚ) * (Nat.factorial (K - 1) : ℚ) := by
          have : K = (K - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.factorial_succ]
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ K)]
          push_cast; ring
        have hfacK1 : (Nat.factorial (K + 1) : ℚ) = ((K : ℚ) + 1) * (Nat.factorial K : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfacK1, hfacK]
        have hp1 : (Nat.factorial (K - 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hp2 : (Nat.factorial (K - m) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hd1 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd2 : ((K : ℚ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hp1, hp2, hd1, hd2]
      rw [show ∀ a b c d : ℚ, a * b * c * d = a * (b * c * d) from fun _ _ _ _ ↦ by ring,
        hprod_eq]
      have hpow_odd : (-1 : ℚ) ^ (2 * K + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      have hfac_km1 : (Nat.factorial (K + m + 1) : ℚ) =
          (((K + m : ℕ) : ℚ) + 1) * (Nat.factorial (K + m) : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hpow_odd, hfac_km1]
      have hp1 : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2 : (Nat.factorial (m - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp3 : (Nat.factorial (2 * K + 1 + (2 * m + 1)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp4 : (Nat.factorial (K - m) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hp1, hp2, hp3, hp4]
      ring

private lemma zigzagCoeff_step {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    zigzagCoeff (N + 1) j =
      zigzagCoeff N j *
        (-(zigzagNode (N + 1) : ℚ) / ((zigzagNode j : ℚ) - (zigzagNode (N + 1) : ℚ))) := by
  have hjN1 : j ≤ N + 1 := Nat.le_succ_of_le hjN
  simp only [zigzagCoeff_def, hj1, hjN, hjN1, and_self, ↓reduceIte]
  have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hne : N + 1 ≠ j := by omega
  have herase : (insert (N + 1) (Icc 1 N)).erase j = insert (N + 1) ((Icc 1 N).erase j) :=
    erase_insert_of_ne hne
  have hnotmem : N + 1 ∉ (Icc 1 N).erase j := by simp
  rw [hIcc, herase, prod_insert hnotmem, mul_comm]

private lemma zigzagCoeffCompact_step {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    zigzagCoeffCompact (N + 1) j =
      zigzagCoeffCompact N j *
        (-(zigzagNode (N + 1) : ℚ) / ((zigzagNode j : ℚ) - (zigzagNode (N + 1) : ℚ))) := by
  have hj0 : j ≠ 0 := by omega
  have hjN1 : j ≤ N + 1 := Nat.le_succ_of_le hjN
  by_cases hj_one : j = 1
  · subst hj_one
    simp only [zigzagCoeffCompact, one_ne_zero, false_or, not_lt_of_ge hjN, not_lt_of_ge hjN1,
      ↓reduceIte]
    rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
    · rw [← two_mul] at hjN hjN1 ⊢
      have hev : Even (2 * K) := ⟨K, by ring⟩
      have hodd : ¬ Even (2 * K + 1) := by simp
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h)), zigzagNode_odd 0,
        zigzagNode_odd K]
      push_cast
      have hd1 : (2 * (K : ℚ) + 1) ≠ 0 := by positivity
      have hd2 : ((1 : ℚ) - (2 * (K : ℚ) + 1)) ≠ 0 := by
        have : (1 : ℚ) ≤ (K : ℚ) := Nat.one_le_cast.mpr (by omega)
        linarith
      field_simp [hd1, hd2]
      ring
    · have hodd : ¬ Even (2 * K + 1) := by simp
      have hev : Even (2 * K + 1 + 1) := ⟨K + 1, by omega⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hodd h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev)), zigzagNode_odd 0,
        show 2 * K + 1 + 1 = 2 * (K + 1) by omega, zigzagNode_even (K + 1)]
      push_cast
      have hd1 : (2 * ((K : ℚ) + 1) + 1) ≠ 0 := by positivity
      have hd2 : ((1 : ℚ) - -(2 * ((K : ℚ) + 1))) ≠ 0 := by linarith
      field_simp [hd1, hd2]
      ring
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- j = 2 * m, m ≥ 1
    rw [← two_mul] at hj0 hjN hjN1 hj_one ⊢
    have hm1 : 1 ≤ m := by omega
    have hev_m : Even (2 * m) := ⟨m, by ring⟩
    simp only [zigzagCoeffCompact, hj0, false_or, not_lt_of_ge hjN, not_lt_of_ge hjN1, hj_one,
      Nat.not_odd_iff_even.mpr hev_m, ↓reduceIte]
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
    · rw [← two_mul] at hjN hjN1 ⊢
      have hK1 : 2 * K / 2 = K := by omega
      have hK2 : (2 * K + 1) / 2 = K := by omega
      rw [hK1, hK2, zigzagNode_even m, zigzagNode_odd K, Nat.factorial_succ (2 * K)]
      have hfac2 : (Nat.factorial (2 * K + 1 + 2 * m) : ℚ) =
          ((2 * K + 1 + 2 * m : ℕ) : ℚ) * (Nat.factorial (2 * K + 2 * m) : ℚ) := by
        rw [show 2 * K + 1 + 2 * m = (2 * K + 2 * m) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      rw [hfac2]
      have hp1 : ((Nat.factorial m : ℚ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hp2 : (Nat.factorial (2 * K + 2 * m) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp3 : (Nat.factorial (K - m) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      have hd1 : (2 * (K : ℚ) + 1 + 2 * (m : ℚ)) ≠ 0 := by positivity
      have hd2 : (-(2 * (m : ℚ)) - (2 * (K : ℚ) + 1)) ≠ 0 := by linarith
      field_simp [hp1, hp2, hp3, hd1, hd2]
      ring
    · have hK1 : (2 * K + 1) / 2 = K := by omega
      have hK2 : (2 * K + 1 + 1) / 2 = K + 1 := by omega
      rw [hK1, hK2, zigzagNode_even m,
        show 2 * K + 1 + 1 = 2 * (K + 1) by omega, zigzagNode_even (K + 1)]
      have hfacN : (Nat.factorial (2 * (K + 1)) : ℚ) =
          ((2 * K + 2 : ℕ) : ℚ) * (Nat.factorial (2 * K + 1) : ℚ) := by
        rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      have hfacNj : (Nat.factorial (2 * (K + 1) + 2 * m) : ℚ) =
          ((2 * K + 2 + 2 * m : ℕ) : ℚ) * (Nat.factorial (2 * K + 1 + 2 * m) : ℚ) := by
        rw [show 2 * (K + 1) + 2 * m = (2 * K + 1 + 2 * m) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      have hfacKm : (Nat.factorial (K + 1 + m) : ℚ) =
          ((K + 1 + m : ℕ) : ℚ) * (Nat.factorial (K + m) : ℚ) := by
        rw [show K + 1 + m = (K + m) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      have hfacKsub : (Nat.factorial (K + 1 - m) : ℚ) =
          ((K + 1 - m : ℕ) : ℚ) * (Nat.factorial (K - m) : ℚ) := by
        have hsub1 : K + 1 - m = (K - m) + 1 := by omega
        rw [hsub1, Nat.factorial_succ]
        push_cast; ring
      rw [hfacN, hfacNj, hfacKm, hfacKsub]
      have hp1 : ((Nat.factorial m : ℚ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hp2 : (Nat.factorial (2 * K + 1 + 2 * m) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp3 : (Nat.factorial (K - m) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd1 : ((2 * K + 2 + 2 * m : ℕ) : ℚ) ≠ 0 := by positivity
      have hd2 : ((K + 1 - m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega : m ≤ K + 1)] at hd2 ⊢
      push_cast at hd1 hd2 ⊢
      have hd3 : (-(2 * (m : ℚ)) - -(2 * ((K : ℚ) + 1))) ≠ 0 := by
        have : (m : ℚ) < (K : ℚ) + 1 := by exact_mod_cast (by omega : m < K + 1)
        linarith
      field_simp [hp1, hp2, hp3, hd1, hd3]
      rw [eq_div_iff (by intro h; apply hd2; linear_combination h)]
      ring
  · -- j = 2 * m + 1, m ≥ 1
    have hm1 : 1 ≤ m := by omega
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp only [zigzagCoeffCompact, hj0, false_or, not_lt_of_ge hjN, not_lt_of_ge hjN1, hj_one,
      hodd, ↓reduceIte]
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hdiv]
    rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
    · rw [← two_mul] at hjN hjN1 ⊢
      have hev : Even (2 * K) := ⟨K, by ring⟩
      have hoddN1 : ¬ Even (2 * K + 1) := by simp
      have hK1 : 2 * K / 2 = K := by omega
      have hK2 : (2 * K + 1) / 2 = K := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hoddN1 h)), hK1, hK2, zigzagNode_odd m,
        zigzagNode_odd K]
      have hfacN : (Nat.factorial (2 * K + 1) : ℚ) =
          ((2 * K + 1 : ℕ) : ℚ) * (Nat.factorial (2 * K) : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfacNj : (Nat.factorial (2 * K + 1 + (2 * m + 1)) : ℚ) =
          ((2 * K + 2 * m + 2 : ℕ) : ℚ) * (Nat.factorial (2 * K + (2 * m + 1)) : ℚ) := by
        rw [show 2 * K + 1 + (2 * m + 1) = (2 * K + (2 * m + 1)) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      have hfacKm : (Nat.factorial (K + m + 1) : ℚ) =
          ((K + m + 1 : ℕ) : ℚ) * (Nat.factorial (K + m) : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfacKsub : (Nat.factorial (K - m) : ℚ) =
          ((K - m : ℕ) : ℚ) * (Nat.factorial (K - m - 1) : ℚ) := by
        have : K - m = (K - m - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.factorial_succ]
        push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ K - m), Nat.cast_sub (by omega : m ≤ K)]
        push_cast; ring
      rw [hfacN, hfacNj, hfacKm, hfacKsub]
      have hp1 : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2 : (Nat.factorial (m - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp3 : (Nat.factorial (2 * K + (2 * m + 1)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp4 : (Nat.factorial (K - m - 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd1 : ((2 * K + 2 * m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hd2 : ((K - m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega : m ≤ K)] at hd2 ⊢
      push_cast at hd1 hd2 ⊢
      have hd3 : (2 * (m : ℚ) + 1 - (2 * (K : ℚ) + 1)) ≠ 0 := by
        have : (m : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : m < K)
        linarith
      field_simp [hp1, hp2, hp3, hp4, hd1, hd2, hd3]
      ring
    · have hoddN : ¬ Even (2 * K + 1) := by simp
      have hevN1 : Even (2 * K + 1 + 1) := ⟨K + 1, by omega⟩
      have hK1 : (2 * K + 1) / 2 = K := by omega
      have hK2 : (2 * K + 1 + 1) / 2 = K + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hoddN h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hevN1)), hK1, hK2, zigzagNode_odd m,
        show 2 * K + 1 + 1 = 2 * (K + 1) by omega, zigzagNode_even (K + 1)]
      have hfacN : (Nat.factorial (2 * (K + 1)) : ℚ) =
          ((2 * K + 2 : ℕ) : ℚ) * (Nat.factorial (2 * K + 1) : ℚ) := by
        rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      have hfacNj : (Nat.factorial (2 * (K + 1) + (2 * m + 1)) : ℚ) =
          ((2 * K + 2 * m + 3 : ℕ) : ℚ) * (Nat.factorial (2 * K + 1 + (2 * m + 1)) : ℚ) := by
        rw [show 2 * (K + 1) + (2 * m + 1) = (2 * K + 1 + (2 * m + 1)) + 1 by omega,
          Nat.factorial_succ]
        push_cast; ring
      have hsub_eq : K + 1 - m - 1 = K - m := by omega
      rw [hfacN, hfacNj, hsub_eq, show K + 1 + m = K + m + 1 by omega]
      have hp1 : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2 : (Nat.factorial (m - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp3 : (Nat.factorial (2 * K + 1 + (2 * m + 1)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp4 : (Nat.factorial (K - m) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd1 : ((2 * K + 2 * m + 3 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast at hd1 ⊢
      have hd2 : (2 * (m : ℚ) + 1 - -(2 * ((K : ℚ) + 1))) ≠ 0 := by linarith
      field_simp [hp1, hp2, hp3, hp4, hd1, hd2]
      ring

private lemma zigzagCoeff_diag_step (j : ℕ) (hj : 1 ≤ j) :
    zigzagCoeff (j + 1) (j + 1) =
      zigzagCoeff j j *
        ((-(zigzagNode j : ℚ) / ((zigzagNode (j + 1) : ℚ) - (zigzagNode j : ℚ))) *
          ∏ k ∈ Icc 1 (j - 1),
            (((zigzagNode j : ℚ) - (zigzagNode k : ℚ)) /
              ((zigzagNode (j + 1) : ℚ) - (zigzagNode k : ℚ)))) := by
  simp only [zigzagCoeff_def, hj, le_rfl, and_self, show 1 ≤ j + 1 by omega, ↓reduceIte]
  have herase1 : (Icc 1 (j + 1)).erase (j + 1) = insert j (Icc 1 (j - 1)) := by
    ext x; simp only [mem_erase, mem_Icc, mem_insert]; omega
  have herase2 : (Icc 1 j).erase j = Icc 1 (j - 1) := by
    ext x; simp only [mem_erase, mem_Icc]; omega
  have hnotmem : j ∉ Icc 1 (j - 1) := by simp only [mem_Icc]; omega
  rw [herase1, herase2, prod_insert hnotmem, mul_left_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k hk ↦ ?_
  have hk_ne : (zigzagNode k : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (zigzagNode_ne_zero (mem_Icc.mp hk).1)
  have hd1 : ((zigzagNode (j + 1) : ℚ) - (zigzagNode k : ℚ)) ≠ 0 :=
    sub_ne_zero.mpr fun hEq ↦ by
      have := zigzagNode_injective (Int.cast_injective hEq)
      simp only [mem_Icc] at hk; omega
  have hd2 : ((zigzagNode j : ℚ) - (zigzagNode k : ℚ)) ≠ 0 :=
    sub_ne_zero.mpr fun hEq ↦ by
      have := zigzagNode_injective (Int.cast_injective hEq)
      simp only [mem_Icc] at hk; omega
  field_simp [hk_ne, hd1, hd2]

private lemma zigzagCoeffCompact_diag_eq (j : ℕ) (hj : 1 ≤ j) :
    zigzagCoeff j j = zigzagCoeffCompact j j := by
  -- Prove simultaneously for j = 2*m + 1 and j = 2*(m+1) by induction on m
  suffices hpair : ∀ m : ℕ,
      zigzagCoeff (2 * m + 1) (2 * m + 1) = zigzagCoeffCompact (2 * m + 1) (2 * m + 1) ∧
      zigzagCoeff (2 * (m + 1)) (2 * (m + 1)) =
        zigzagCoeffCompact (2 * (m + 1)) (2 * (m + 1)) by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul] at hj ⊢
      obtain ⟨_, he⟩ := hpair (k - 1)
      have hk : k - 1 + 1 = k := by omega
      rwa [hk] at he
    · exact (hpair k).1
  intro m
  induction m with
  | zero =>
    constructor
    · simp [zigzagCoeff, zigzagCoeffCompact]
    · have hIcc2 : Icc 1 2 = insert 2 (singleton 1) := by
        ext x; simp only [mem_Icc, mem_insert, mem_singleton]; omega
      simp only [zigzagCoeff_def, zigzagCoeffCompact, show 1 ≤ 2 by omega, le_rfl,
        and_self, ↓reduceIte, hIcc2, erase_insert (by simp : (2 : ℕ) ∉ singleton 1), prod_singleton]
      norm_num [zigzagNode, Nat.factorial]
  | succ m ih =>
    -- Step 1: from j = 2*(m+1) (given by ih.2) to j + 1 = 2*(m+1) + 1
    have hpeven :
        (∏ r ∈ Icc 1 (2 * (m + 1) - 1),
          (((zigzagNode (2 * (m + 1)) : ℚ) - (zigzagNode r : ℚ)) /
            ((zigzagNode (2 * (m + 1) + 1) : ℚ) - (zigzagNode r : ℚ)))) =
          -(2 * ((m : ℚ) + 1) + 1) / (2 * ((m : ℚ) + 1)) := by
      have hpeven_gen : ∀ t ≤ m,
          (∏ r ∈ Icc 1 (2 * t + 1),
            (((zigzagNode (2 * (m + 1)) : ℚ) - (zigzagNode r : ℚ)) /
              ((zigzagNode (2 * (m + 1) + 1) : ℚ) - (zigzagNode r : ℚ)))) =
            -(2 * ((m : ℚ) + 1) + 1) / (2 * ((m : ℚ) + 1)) := by
        intro t ht
        induction t with
        | zero =>
          have hz1 : zigzagNode 1 = 1 := rfl
          simp only [mul_zero, zero_add, Icc_self, prod_singleton, hz1, zigzagNode_even,
            zigzagNode_odd]
          push_cast
          ring
        | succ s ihs =>
          have hIcc_s : Icc 1 (2 * (s + 1) + 1) =
              insert (2 * s + 3) (insert (2 * s + 2) (Icc 1 (2 * s + 1))) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hs_n1 : 2 * s + 3 ∉ insert (2 * s + 2) (Icc 1 (2 * s + 1)) := by
            simp only [mem_insert, mem_Icc]; omega
          have hs_n2 : 2 * s + 2 ∉ Icc 1 (2 * s + 1) := by
            simp only [mem_Icc]; omega
          rw [hIcc_s, prod_insert hs_n1, prod_insert hs_n2, ihs (by omega),
            show 2 * s + 3 = 2 * (s + 1) + 1 by omega,
            show 2 * s + 2 = 2 * (s + 1) by omega]
          simp only [zigzagNode_even, zigzagNode_odd]
          push_cast
          have hs_lt : (s : ℚ) < (m : ℚ) := Nat.cast_lt.mpr (by omega)
          have hA : (2 * (m : ℚ) - 2 * (s : ℚ)) ≠ 0 := by linarith
          have hB : (2 * (m : ℚ) + 2 * (s : ℚ) + 5) ≠ 0 := by positivity
          have hnum1 : ((-(2 * ((m : ℚ) + 1)) - (2 * ((s : ℚ) + 1) + 1)) /
              ((2 * ((m : ℚ) + 1) + 1) - (2 * ((s : ℚ) + 1) + 1))) =
              (-(2 * (m : ℚ) + 2 * (s : ℚ) + 5)) / (2 * (m : ℚ) - 2 * (s : ℚ)) := by
            congr 1 <;> ring
          have hnum2 : ((-(2 * ((m : ℚ) + 1)) - -(2 * ((s : ℚ) + 1))) /
              ((2 * ((m : ℚ) + 1) + 1) - -(2 * ((s : ℚ) + 1)))) =
              (-(2 * (m : ℚ) - 2 * (s : ℚ))) / (2 * (m : ℚ) + 2 * (s : ℚ) + 5) := by
            congr 1 <;> ring
          rw [hnum1, hnum2]
          field_simp [hA, hB]
      have hsub_m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub_m]
      exact hpeven_gen m le_rfl
    have hodd_next :
        zigzagCoeff (2 * (m + 1) + 1) (2 * (m + 1) + 1) =
          zigzagCoeffCompact (2 * (m + 1) + 1) (2 * (m + 1) + 1) := by
      have hd := zigzagCoeff_diag_step (2 * (m + 1)) (by omega)
      rw [ih.2, hpeven] at hd
      rw [hd]
      have hnot_odd_2m : ¬ Odd (2 * (m + 1)) := Nat.not_odd_iff_even.mpr ⟨m + 1, by ring⟩
      have his_odd_2m : Odd (2 * (m + 1) + 1) := ⟨m + 1, rfl⟩
      simp only [zigzagCoeffCompact, show 2 * (m + 1) ≠ 0 by omega,
        show 2 * (m + 1) + 1 ≠ 0 by omega, false_or, lt_irrefl, show 2 * (m + 1) ≠ 1 by omega,
        show 2 * (m + 1) + 1 ≠ 1 by omega, hnot_odd_2m, his_odd_2m, ↓reduceIte, zigzagNode_even,
        zigzagNode_odd]
      have hdiv1 : 2 * (m + 1) / 2 = m + 1 := by omega
      have hdiv2 : (2 * (m + 1) + 1 - 1) / 2 = m + 1 := by omega
      have hdiv3 : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
      have hoddN : ¬ Even (2 * (m + 1) + 1) := by simp
      rw [hdiv1, hdiv2, hdiv3, ite_eq_right_iff.mpr (fun h ↦ False.elim (hoddN h))]
      have hfac_m1 : (Nat.factorial (m + 1) : ℚ) = ((m : ℚ) + 1) * (Nat.factorial m : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_2m2 : (Nat.factorial (2 * (m + 1)) : ℚ) =
          (2 * (m : ℚ) + 2) * (Nat.factorial (2 * (m + 1) - 1) : ℚ) := by
        have hidx : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
        conv_lhs => rw [hidx, Nat.factorial_succ]
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1))]
        push_cast; ring
      have hfac_2m3 : (Nat.factorial (2 * (m + 1) + 1) : ℚ) =
          (2 * (m : ℚ) + 3) * (Nat.factorial (2 * (m + 1)) : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_m23 : (Nat.factorial (m + 1 + (m + 1) + 1) : ℚ) =
          (2 * (m : ℚ) + 3) * (Nat.factorial (m + 1 + (m + 1)) : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_4m5 : (Nat.factorial (2 * (m + 1) + 1 + (2 * (m + 1) + 1)) : ℚ) =
          (4 * (m : ℚ) + 6) * (4 * (m : ℚ) + 5) *
            (Nat.factorial (2 * (m + 1) + 2 * (m + 1)) : ℚ) := by
        have hidx : 2 * (m + 1) + 1 + (2 * (m + 1) + 1) =
            ((2 * (m + 1) + 2 * (m + 1)) + 1) + 1 := by omega
        rw [hidx, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hsub_m1 : m + 1 - 1 = m := by omega
      rw [hsub_m1, hfac_m1, hfac_2m3, hfac_2m2, hfac_m23, hfac_4m5, pow_add (-1 : ℚ) 1 (m + 1)]
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
      have hp1 : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2 : (Nat.factorial (2 * (m + 1) - 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp3 : (Nat.factorial (m + 1 + (m + 1)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp4 : (Nat.factorial (2 * (m + 1) + 2 * (m + 1)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd5 : (5 + (m : ℚ) * 4) ≠ 0 := by positivity
      have hinv5 : (5 + (m : ℚ) * 4)⁻¹ * (5 + (m : ℚ) * 4) = 1 := inv_mul_cancel₀ hd5
      push_cast
      field_simp [hp1, hp2, hp3, hp4]
      linear_combination (16 * (m : ℚ) ^ 2 + 48 * (m : ℚ) + 36) * hinv5
    -- Step 2: from j = 2*(m+1) + 1 to j + 1 = 2*(m + 1 + 1)
    have hpodd :
        (∏ r ∈ Icc 1 (2 * (m + 1)),
          (((zigzagNode (2 * (m + 1) + 1) : ℚ) - (zigzagNode r : ℚ)) /
            ((zigzagNode (2 * (m + 1 + 1)) : ℚ) - (zigzagNode r : ℚ)))) = 1 := by
      have hpodd_gen : ∀ t ≤ m + 1,
          (∏ r ∈ Icc 1 (2 * t),
            (((zigzagNode (2 * (m + 1) + 1) : ℚ) - (zigzagNode r : ℚ)) /
              ((zigzagNode (2 * (m + 1 + 1)) : ℚ) - (zigzagNode r : ℚ)))) = 1 := by
        intro t ht
        induction t with
        | zero => simp
        | succ s ihs =>
          have hIcc_s : Icc 1 (2 * (s + 1)) =
              insert (2 * s + 2) (insert (2 * s + 1) (Icc 1 (2 * s))) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hs_n1 : 2 * s + 2 ∉ insert (2 * s + 1) (Icc 1 (2 * s)) := by
            simp only [mem_insert, mem_Icc]; omega
          have hs_n2 : 2 * s + 1 ∉ Icc 1 (2 * s) := by
            simp only [mem_Icc]; omega
          rw [hIcc_s, prod_insert hs_n1, prod_insert hs_n2, ihs (by omega), mul_one,
            show 2 * s + 2 = 2 * (s + 1) by omega,
            show 2 * (m + 1 + 1) = 2 * (m + 2) by omega]
          simp only [zigzagNode_odd, zigzagNode_even]
          push_cast
          have hs_le : (s : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr (by omega)
          have hA : (2 * (m : ℚ) - 2 * (s : ℚ) + 2) ≠ 0 := by linarith
          have hB : (2 * (m : ℚ) + 2 * (s : ℚ) + 5) ≠ 0 := by positivity
          have hnum1 : ((2 * ((m : ℚ) + 1) + 1 - -(2 * ((s : ℚ) + 1))) /
              (-(2 * ((m : ℚ) + 2)) - -(2 * ((s : ℚ) + 1)))) =
              (2 * (m : ℚ) + 2 * (s : ℚ) + 5) / (-(2 * (m : ℚ) - 2 * (s : ℚ) + 2)) := by
            congr 1 <;> ring
          have hnum2 : ((2 * ((m : ℚ) + 1) + 1 - (2 * (s : ℚ) + 1)) /
              (-(2 * ((m : ℚ) + 2)) - (2 * (s : ℚ) + 1))) =
              (2 * (m : ℚ) - 2 * (s : ℚ) + 2) / (-(2 * (m : ℚ) + 2 * (s : ℚ) + 5)) := by
            congr 1 <;> ring
          rw [hnum1, hnum2]
          field_simp [hA, hB]
      exact hpodd_gen (m + 1) le_rfl
    refine ⟨hodd_next, ?_⟩
    have hd := zigzagCoeff_diag_step (2 * (m + 1) + 1) (by omega)
    have hsub : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
    have hsucc : 2 * (m + 1) + 1 + 1 = 2 * (m + 1 + 1) := by omega
    rw [hsub, hsucc, hodd_next, hpodd] at hd
    rw [hd]
    have hnot_odd : ¬ Odd (2 * (m + 1 + 1)) := Nat.not_odd_iff_even.mpr ⟨m + 1 + 1, by ring⟩
    have his_odd : Odd (2 * (m + 1) + 1) := ⟨m + 1, rfl⟩
    simp only [zigzagCoeffCompact, show 2 * (m + 1) + 1 ≠ 0 by omega,
      show 2 * (m + 1 + 1) ≠ 0 by omega, false_or, lt_irrefl, show 2 * (m + 1) + 1 ≠ 1 by omega,
      show 2 * (m + 1 + 1) ≠ 1 by omega, hnot_odd, his_odd, ↓reduceIte, zigzagNode_odd,
      zigzagNode_even]
    have hdiv1 : (2 * (m + 1) + 1 - 1) / 2 = m + 1 := by omega
    have hdiv2 : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
    have hdiv3 : 2 * (m + 1 + 1) / 2 = m + 1 + 1 := by omega
    have hoddN : ¬ Even (2 * (m + 1) + 1) := by simp
    rw [hdiv1, hdiv2, hdiv3, ite_eq_right_iff.mpr (fun h ↦ False.elim (hoddN h))]
    have hidx1 : 2 * (m + 1) + 1 + (2 * (m + 1) + 1) = 4 * m + 6 := by omega
    have hidx2 : 2 * (m + 1 + 1) + 2 * (m + 1 + 1) = 4 * m + 8 := by omega
    have hidx3 : 2 * (m + 1) = 2 * m + 2 := by omega
    have hidx4 : 2 * m + 2 + 1 = 2 * m + 3 := by omega
    have hidx5 : 2 * (m + 1 + 1) = 2 * m + 4 := by omega
    have hidx6 : m + 1 + (m + 1) + 1 = 2 * m + 3 := by omega
    have hidx7 : m + 1 + 1 + (m + 1 + 1) = 2 * m + 4 := by omega
    rw [hidx1, hidx2, hidx3, hidx4, hidx5, hidx6, hidx7]
    have hfac_m2 : (Nat.factorial (m + 1 + 1) : ℚ) =
        (((m : ℚ) + 1) + 1) * (Nat.factorial (m + 1) : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_m1 : (Nat.factorial (m + 1) : ℚ) = ((m : ℚ) + 1) * (Nat.factorial m : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_2m2 : (Nat.factorial (2 * m + 2) : ℚ) =
        (2 * (m : ℚ) + 2) * (Nat.factorial (2 * m + 2 - 1) : ℚ) := by
      have hidx : 2 * m + 2 = (2 * m + 2 - 1) + 1 := by omega
      conv_lhs => rw [hidx, Nat.factorial_succ]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * m + 2)]
      push_cast; ring
    have hfac_2m3 : (Nat.factorial (2 * m + 3) : ℚ) =
        (2 * (m : ℚ) + 3) * (Nat.factorial (2 * m + 2) : ℚ) := by
      have hidx : 2 * m + 3 = (2 * m + 2) + 1 := by omega
      conv_lhs => rw [hidx, Nat.factorial_succ]
      push_cast; ring
    have hfac_2m4 : (Nat.factorial (2 * m + 4) : ℚ) =
        (2 * (m : ℚ) + 4) * (Nat.factorial (2 * m + 3) : ℚ) := by
      have hidx : 2 * m + 4 = (2 * m + 3) + 1 := by omega
      conv_lhs => rw [hidx, Nat.factorial_succ]
      push_cast; ring
    have hfac_4m8 : (Nat.factorial (4 * m + 8) : ℚ) =
        (4 * (m : ℚ) + 8) * (4 * (m : ℚ) + 7) * (Nat.factorial (4 * m + 6) : ℚ) := by
      have hidx : 4 * m + 8 = ((4 * m + 6) + 1) + 1 := by omega
      conv_lhs => rw [hidx, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hsub_m1 : m + 1 - 1 = m := by omega
    rw [hsub_m1, hfac_m2, hfac_m1, hfac_2m4, hfac_2m3, hfac_2m2, hfac_4m8,
      pow_add (-1 : ℚ) 1 (m + 1 + 1), pow_succ (-1 : ℚ) (m + 1)]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
    have hp1 : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp2 : (Nat.factorial (2 * m + 2 - 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp3 : (Nat.factorial (4 * m + 6) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd_neg : (-7 - (m : ℚ) * 4) ≠ 0 := by linarith
    have hinv : (-7 - (m : ℚ) * 4)⁻¹ * (-7 - (m : ℚ) * 4) = 1 := inv_mul_cancel₀ hd_neg
    push_cast
    field_simp [hp1, hp2, hp3]
    apply mul_right_cancel₀ hd_neg
    ring_nf
    linear_combination
      (-128 * (m : ℚ) ^ 5 - 1184 * (m : ℚ) ^ 4 - 4368 * (m : ℚ) ^ 3 -
        8032 * (m : ℚ) ^ 2 - 7360 * (m : ℚ) - 2688) * hinv

private lemma zigzagCoeff_eq_compact (N j : ℕ) :
    zigzagCoeff N j = zigzagCoeffCompact N j := by
  by_cases hj0 : j = 0
  · subst hj0; simp [zigzagCoeff, zigzagCoeffCompact]
  by_cases hjN : N < j
  · simp [zigzagCoeff, zigzagCoeffCompact, hjN]
  push Not at hjN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjN
  induction d with
  | zero =>
    rw [add_zero]
    exact zigzagCoeffCompact_diag_eq j (Nat.one_le_iff_ne_zero.mpr hj0)
  | succ d ih =>
    rw [← add_assoc, zigzagCoeff_step (Nat.one_le_iff_ne_zero.mpr hj0) (by omega),
      zigzagCoeffCompact_step (Nat.one_le_iff_ne_zero.mpr hj0) (by omega), ih (by omega)]

/-- Exact equivalence between the Lagrange-derived collocated zigzag weights `zigzagCoeff N j`
and the repaired closed-form formula `zigzagCoeffClosedForm N j` for all `N, j : ℕ`. -/
theorem zigzagCoeff_eq_closedForm (N j : ℕ) :
    zigzagCoeff N j = zigzagCoeffClosedForm N j := by
  rw [zigzagCoeff_eq_compact, zigzagCoeffClosedForm_eq_compact]

/-- Explicit evaluation at `(N, j) = (7, 6)` showing `zigzagCoeffPaper 7 6 = 35 / 2574` while the
exact collocated zigzag weight is `zigzagCoeff 7 6 = 5 / 429`, so
`zigzagCoeffPaper 7 6 ≠ zigzagCoeff 7 6`. -/
theorem zigzagCoeffPaper_seven_six_ne_zigzagCoeff :
    zigzagCoeffPaper 7 6 = 35 / 2574 ∧
      zigzagCoeff 7 6 = 5 / 429 ∧
      zigzagCoeffPaper 7 6 ≠ zigzagCoeff 7 6 := by
  rw [zigzagCoeff_eq_closedForm]
  have h1 : zigzagCoeffPaper 7 6 = 35 / 2574 := by
    simp only [zigzagCoeffPaper, OfNat.ofNat_ne_zero, false_or, show ¬ 7 < 6 by omega,
      OfNat.ofNat_ne_one, Nat.not_odd_iff_even.mpr ⟨3, rfl⟩, ↓reduceIte, Icc_self, prod_singleton]
    norm_num [floorDiv2, ceilDiv2, Nat.factorial]
  have h2 : zigzagCoeffClosedForm 7 6 = 5 / 429 := by
    simp only [zigzagCoeffClosedForm, OfNat.ofNat_ne_zero, false_or, show ¬ 7 < 6 by omega,
      OfNat.ofNat_ne_one, Nat.not_odd_iff_even.mpr ⟨3, rfl⟩, ↓reduceIte]
    norm_num [prod_range_succ, floorDiv2, ceilDiv2, Nat.factorial]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Explicit rational values of all 36 collocated zigzag weights `zigzagCoeff N j` for
`1 ≤ N ≤ 8` and `1 ≤ j ≤ N`. -/
theorem zigzagCoeff_table_verified :
    zigzagCoeff 1 1 = 1 ∧
    zigzagCoeff 2 1 = 2 / 3 ∧ zigzagCoeff 2 2 = 1 / 3 ∧
    zigzagCoeff 3 1 = 1 ∧ zigzagCoeff 3 2 = 1 / 5 ∧ zigzagCoeff 3 3 = -1 / 5 ∧
    zigzagCoeff 4 1 = 4 / 5 ∧ zigzagCoeff 4 2 = 2 / 5 ∧
      zigzagCoeff 4 3 = -4 / 35 ∧ zigzagCoeff 4 4 = -3 / 35 ∧
    zigzagCoeff 5 1 = 1 ∧ zigzagCoeff 5 2 = 2 / 7 ∧ zigzagCoeff 5 3 = -2 / 7 ∧
      zigzagCoeff 5 4 = -1 / 21 ∧ zigzagCoeff 5 5 = 1 / 21 ∧
    zigzagCoeff 6 1 = 6 / 7 ∧ zigzagCoeff 6 2 = 3 / 7 ∧ zigzagCoeff 6 3 = -4 / 21 ∧
      zigzagCoeff 6 4 = -1 / 7 ∧ zigzagCoeff 6 5 = 2 / 77 ∧ zigzagCoeff 6 6 = 5 / 231 ∧
    zigzagCoeff 7 1 = 1 ∧ zigzagCoeff 7 2 = 1 / 3 ∧ zigzagCoeff 7 3 = -1 / 3 ∧
      zigzagCoeff 7 4 = -1 / 11 ∧ zigzagCoeff 7 5 = 1 / 11 ∧
      zigzagCoeff 7 6 = 5 / 429 ∧ zigzagCoeff 7 7 = -5 / 429 ∧
    zigzagCoeff 8 1 = 8 / 9 ∧ zigzagCoeff 8 2 = 4 / 9 ∧ zigzagCoeff 8 3 = -8 / 33 ∧
      zigzagCoeff 8 4 = -2 / 11 ∧ zigzagCoeff 8 5 = 8 / 143 ∧ zigzagCoeff 8 6 = 20 / 429 ∧
      zigzagCoeff 8 7 = -8 / 1287 ∧ zigzagCoeff 8 8 = -7 / 1287 := by
  simp only [zigzagCoeff_eq_compact]
  repeat' constructor
  all_goals norm_num [zigzagCoeffCompact, Nat.factorial, Nat.odd_iff, Nat.even_iff]

end Papers.arxiv_2505_17969
