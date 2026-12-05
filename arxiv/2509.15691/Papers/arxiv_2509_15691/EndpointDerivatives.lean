module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, Filip Chudy, "Fast subdivision
   of Bézier curves", arXiv:2509.15691 (v3), https://arxiv.org/abs/2509.15691. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import PaperLib.NumericalAnalysis.Approximation.BezierCurve
public import PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit
public import PaperLib.NumericalAnalysis.FastFourier.Radix2FFT
public import Papers.arxiv_2509_15691.Basic
public import Papers.arxiv_2509_15691.BatchChannelCircuit
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Endpoint Derivatives of Polynomial Bézier Curves

Formalization under standard Lean axioms of Section 5.1 of
`BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`), extending the
scaled FFT subdivision method to `O(d n log n)` endpoint derivative evaluation of degree-`n`
polynomial Bézier curves in $\mathbb{E}^d$.

## Main declarations

- `Papers.arxiv_2509_15691.hasDerivAt_bezierCurve_succ`,
  `Papers.arxiv_2509_15691.deriv_bezierCurve_succ`,
  `Papers.arxiv_2509_15691.contDiff_bezierCurve`,
  `Papers.arxiv_2509_15691.iteratedDeriv_bezierCurve_zero`,
  `Papers.arxiv_2509_15691.iteratedDeriv_bezierCurve_one`,
  `Papers.arxiv_2509_15691.iteratedDeriv_bezierCurve_one_eq_sum_fin`,
  `Papers.arxiv_2509_15691.iteratedDeriv_bezierCurve_one_eq_sum_rev`,
  `Papers.arxiv_2509_15691.bernsteinBasis_half`,
  `Papers.arxiv_2509_15691.binomialSum_eq_two_pow_mul_leftSubdivision`,
  `Papers.arxiv_2509_15691.iteratedDeriv_bezierCurve_zero_eq_leftSubdivision`,
  `Papers.arxiv_2509_15691.iteratedDeriv_bezierCurve_one_eq_leftSubdivision`,
  `Papers.arxiv_2509_15691.endpointDerivativesScaledCircuit`,
  `Papers.arxiv_2509_15691.endpointDerivativesScaledCircuit_eval`,
  `Papers.arxiv_2509_15691.endpointDerivativesScaledCircuit_size_bound_all`,
  `Papers.arxiv_2509_15691.endpointDerivativesScaledCircuit_size_bound`,
  `Papers.arxiv_2509_15691.endpointDerivativesScaledCircuit_isBigO`,
  `Papers.arxiv_2509_15691.endpointDerivativesCircuit`,
  `Papers.arxiv_2509_15691.endpointDerivativesCircuit_eval`,
  `Papers.arxiv_2509_15691.endpointDerivativesCircuit_size_bound_all`,
  `Papers.arxiv_2509_15691.endpointDerivativesCircuit_size_bound`, and
  `Papers.arxiv_2509_15691.endpointDerivativesCircuit_isBigO`.

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 5.1, Eqs. (5.2)–(5.3):
  `iteratedDeriv_bezierCurve_zero`, `iteratedDeriv_bezierCurve_one`, `bernsteinBasis_half`,
  `binomialSum_eq_two_pow_mul_leftSubdivision`, `endpointDerivativesScaledCircuit`, and
  `endpointDerivativesCircuit`.
-/

public section

namespace Papers.arxiv_2509_15691

/-! ### Endpoint Derivatives of Polynomial Bézier Curves -/

/-- First derivative of a degree-`m + 1` polynomial Bézier curve via forward differences of its
control polygon. -/
theorem hasDerivAt_bezierCurve_succ {d : ℕ} (m : ℕ)
    (W : Fin (m + 2) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (bezierCurve (m + 1) W)
      (((m : ℝ) + 1) • bezierCurve m (fun i : Fin (m + 1) ↦ W i.succ - W i.castSucc) t) t := by
  rw [bezierCurve_def]
  have hsum :
      HasDerivAt (fun x ↦ ∑ i : Fin (m + 2), bernsteinBasis (m + 1) i.val x • W i)
        (∑ i : Fin (m + 2),
          (bernsteinPolynomial ℝ (m + 1) i.val).derivative.eval t • W i) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hp : HasDerivAt (fun x ↦ bernsteinBasis (m + 1) i.val x)
        ((bernsteinPolynomial ℝ (m + 1) i.val).derivative.eval t) t := by
      simpa only [bernsteinBasis_def] using (bernsteinPolynomial ℝ (m + 1) i.val).hasDerivAt t
    exact hp.smul_const (W i)
  convert hsum using 1
  have hterm : ∀ i : Fin (m + 2),
      (bernsteinPolynomial ℝ (m + 1) i.val).derivative.eval t • W i =
        ((m : ℝ) + 1) •
          ((Polynomial.bernsteinInt ℝ m ((i.val : ℤ) - 1)).eval t • W i -
            (Polynomial.bernsteinInt ℝ m (i.val : ℤ)).eval t • W i) := by
    intro i
    have hd := congrArg (Polynomial.eval t)
      (Polynomial.derivative_bernsteinInt ℝ (m + 1) (i.val : ℤ))
    simp only [Polynomial.bernsteinInt_natCast, Polynomial.eval_mul, Polynomial.eval_sub,
      Nat.add_one_sub_one] at hd
    rw [Polynomial.eval_natCast, Nat.cast_add, Nat.cast_one] at hd
    rw [Polynomial.bernsteinInt_natCast, hd, mul_smul, sub_smul]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib]
  congr 1
  have h1 :
      (∑ i : Fin (m + 2), (Polynomial.bernsteinInt ℝ m ((i.val : ℤ) - 1)).eval t • W i) =
        ∑ j : Fin (m + 1), bernsteinBasis m j.val t • W j.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_sub,
      Polynomial.bernsteinInt_of_neg ℝ m (by omega : (-1 : ℤ) < 0), Polynomial.eval_zero,
      zero_smul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bernsteinBasis_def]
    simp [Polynomial.bernsteinInt_natCast]
  have h2 :
      (∑ i : Fin (m + 2), (Polynomial.bernsteinInt ℝ m (i.val : ℤ)).eval t • W i) =
        ∑ j : Fin (m + 1), bernsteinBasis m j.val t • W j.castSucc := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last,
      Polynomial.bernsteinInt_of_gt ℝ (by omega : (m : ℤ) < ((m + 1 : ℕ) : ℤ)),
      Polynomial.eval_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bernsteinBasis_def]
    simp [Polynomial.bernsteinInt_natCast]
  rw [h1, h2, ← Finset.sum_sub_distrib, bezierCurve_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_sub]

/-- Derivative function of a degree-`m + 1` polynomial Bézier curve. -/
theorem deriv_bezierCurve_succ {d : ℕ} (m : ℕ)
    (W : Fin (m + 2) → EuclideanSpace ℝ (Fin d)) :
    deriv (bezierCurve (m + 1) W) =
      fun t ↦ ((m : ℝ) + 1) •
        bezierCurve m (fun i : Fin (m + 1) ↦ W i.succ - W i.castSucc) t :=
  funext fun t ↦ (hasDerivAt_bezierCurve_succ m W t).deriv

/-- Smoothness (`ContDiff ℝ ⊤`) of a polynomial Bézier curve everywhere on `ℝ`. -/
theorem contDiff_bezierCurve {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (bezierCurve n W) := by
  rw [bezierCurve_def]
  refine ContDiff.sum fun i _ ↦ ?_
  have hp : ContDiff ℝ ⊤ (fun t : ℝ ↦ bernsteinBasis n i.val t) := by
    simp_rw [bernsteinBasis_apply]
    exact (contDiff_const.mul (contDiff_id.pow i.val)).mul
      ((contDiff_const.sub contDiff_id).pow (n - i.val))
  exact hp.smul contDiff_const

private theorem contDiff_infty_bezierCurve {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (bezierCurve n W) :=
  (contDiff_bezierCurve n W).of_le le_top

private theorem iteratedDeriv_const_smul_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x ↦ c • f x) t = c • iteratedDeriv k f t := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun x ↦ c • f x) = fun x ↦ c • deriv f x := by
      ext x
      exact ((hf.differentiable (by decide) x).hasDerivAt.const_smul c).deriv
    have hdf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
      simpa only [Function.iterate_one] using hf.iterate_deriv 1
    rw [iteratedDeriv_succ', hderiv, ih hdf, iteratedDeriv_succ']

private theorem iteratedDeriv_comp_one_sub_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x ↦ f (1 - x)) t = (-1 : ℝ) ^ k • iteratedDeriv k f (1 - t) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun x ↦ f (1 - x)) = fun x ↦ (-1 : ℝ) • deriv f (1 - x) := by
      ext x
      have h1 : HasDerivAt f (deriv f (1 - x)) (1 - x) :=
        (hf.differentiable (by decide) (1 - x)).hasDerivAt
      have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hcomp := (h1.scomp x h2).deriv
      simpa [Function.comp_def, smul_eq_mul] using hcomp
    have hdf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
      simpa only [Function.iterate_one] using hf.iterate_deriv 1
    have hcomp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ deriv f (1 - x)) :=
      hdf.comp (contDiff_const.sub contDiff_id)
    rw [iteratedDeriv_succ', hderiv,
      iteratedDeriv_const_smul_of_contDiff (-1 : ℝ) hcomp_cd k t,
      ih hdf, smul_smul, ← pow_succ', iteratedDeriv_succ']

private theorem binomial_forward_diff_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (W' : Fin (k + 2) → E) :
    (∑ i : Fin (k + 1),
      ((k.choose i.val : ℝ) * (-1 : ℝ) ^ (k - i.val)) • (W' i.succ - W' i.castSucc)) =
      ∑ j : Fin (k + 2),
        (((k + 1).choose j.val : ℝ) * (-1 : ℝ) ^ (k + 1 - j.val)) • W' j := by
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have h1 :
      (∑ i : Fin (k + 1), ((k.choose i.val : ℝ) * (-1 : ℝ) ^ (k - i.val)) • W' i.succ) =
        ∑ j : Fin (k + 2),
          (if j.val = 0 then (0 : ℝ) else
            (k.choose (j.val - 1) : ℝ) * (-1 : ℝ) ^ (k + 1 - j.val)) • W' j := by
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, zero_smul, zero_add, Fin.val_succ,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  have h2 :
      -(∑ i : Fin (k + 1), ((k.choose i.val : ℝ) * (-1 : ℝ) ^ (k - i.val)) • W' i.castSucc) =
        ∑ j : Fin (k + 2),
          (if j.val = k + 1 then (0 : ℝ) else
            (k.choose j.val : ℝ) * (-1 : ℝ) ^ (k + 1 - j.val)) • W' j := by
    rw [← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, ↓reduceIte, zero_smul, add_zero, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_right j.isLt.ne, ← neg_smul]
    congr 1
    have hj : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    rw [show k + 1 - j.val = (k - j.val) + 1 from by omega, pow_succ]
    ring
  rw [sub_eq_add_neg, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul]
  congr 1
  rcases eq_or_ne j.val 0 with hj0 | hj0
  · rw [ite_eq_left hj0, ite_eq_right (by omega : j.val ≠ k + 1), zero_add, hj0]
    simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rw [hm, ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
    rcases eq_or_ne (m + 1) (k + 1) with hmk | hmk
    · obtain rfl : m = k := by omega
      simp [Nat.choose_self]
    · have hlt : m < k := by
        have := j.isLt
        omega
      rw [ite_eq_right hmk]
      have hch : ((k + 1).choose (m + 1) : ℝ) = (k.choose m : ℝ) + (k.choose (m + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ' k m
      rw [hch]
      ring

/-- Endpoint `k`-th derivative of a degree-`n` polynomial Bézier curve at `t = 0` for `k ≤ n`. -/
theorem iteratedDeriv_bezierCurve_zero {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (bezierCurve n W) 0 =
      (((n.factorial : ℝ) / ((n - k).factorial : ℝ))) •
        ∑ i : Fin (k + 1),
          (((k.choose i.val : ℝ) * (-1 : ℝ) ^ (k - i.val))) •
            W ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hk)⟩ := by
  induction k generalizing n with
  | zero =>
    rw [iteratedDeriv_zero, bezierCurve_zero, Fin.sum_univ_one]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [div_self hfac]
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hkm : k ≤ m := Nat.succ_le_succ_iff.mp hk
    let ΔW : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ W i.succ - W i.castSucc
    rw [iteratedDeriv_succ', deriv_bezierCurve_succ m W,
      iteratedDeriv_const_smul_of_contDiff ((m : ℝ) + 1) (contDiff_infty_bezierCurve m ΔW) k 0,
      ih m ΔW hkm, smul_smul]
    have hfac :
        ((m : ℝ) + 1) * ((m.factorial : ℝ) / ((m - k).factorial : ℝ)) =
          ((m + 1).factorial : ℝ) / (((m + 1) - (k + 1)).factorial : ℝ) := by
      have hsub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ_eq_sub m k
      have hmul : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      rw [hsub, hmul]
      ring
    rw [hfac]
    congr 1
    let W' : Fin (k + 2) → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ W ⟨j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp j.isLt) hk)⟩
    exact binomial_forward_diff_sum k W'

private theorem neg_one_pow_sub {k i : ℕ} (hik : i ≤ k) :
    (-1 : ℝ) ^ (k - i) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ i := by
  have h1 : (-1 : ℝ) ^ (k - i) * (-1 : ℝ) ^ i = (-1 : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hik]
  have h2 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ (k - i)
      = (-1 : ℝ) ^ (k - i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by rw [h2, mul_one]
    _ = ((-1 : ℝ) ^ (k - i) * (-1 : ℝ) ^ i) * (-1 : ℝ) ^ i := by ring
    _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ i := by rw [h1]

/-- Endpoint `k`-th derivative of a degree-`n` polynomial Bézier curve at `t = 1` in reversed index
order `W_{n - i}` (`0 ≤ i ≤ k`). -/
theorem iteratedDeriv_bezierCurve_one_eq_sum_rev {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (bezierCurve n W) 1 =
      (((n.factorial : ℝ) / ((n - k).factorial : ℝ))) •
        ∑ i : Fin (k + 1),
          (((k.choose i.val : ℝ) * (-1 : ℝ) ^ i.val)) •
            W ⟨n - i.val, by omega⟩ := by
  let Wrev : Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ W ⟨n - j.val, by omega⟩
  have hrev : bezierCurve n W = fun t : ℝ ↦ bezierCurve n Wrev (1 - t) := by
    funext t
    rw [bezierCurve_apply, bezierCurve_apply]
    symm
    refine Finset.sum_bij
      (f := fun j : Fin (n + 1) ↦ bernsteinBasis n j.val (1 - t) • Wrev j)
      (g := fun j : Fin (n + 1) ↦ bernsteinBasis n j.val t • W j)
      (fun j _ ↦ ⟨n - j.val, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by have := Fin.ext_iff.mp h; dsimp at this; omega))
      (fun b _ ↦ ⟨⟨n - b.val, by omega⟩, Finset.mem_univ _,
        Fin.ext (Nat.sub_sub_self (Nat.lt_succ_iff.mp b.isLt))⟩)
      (fun j _ ↦ ?_)
    have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
    dsimp only
    rw [← bernsteinBasis_one_sub (Nat.sub_le n j.val) t, Nat.sub_sub_self hj]
  have hderiv :
      iteratedDeriv k (bezierCurve n W) 1 =
        (-1 : ℝ) ^ k • iteratedDeriv k (bezierCurve n Wrev) 0 := by
    rw [hrev, iteratedDeriv_comp_one_sub_of_contDiff (contDiff_infty_bezierCurve n Wrev) k 1,
      sub_self]
  rw [hderiv, iteratedDeriv_bezierCurve_zero n Wrev hk, smul_comm, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  have hik : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [neg_one_pow_sub hik]
  calc
    (-1 : ℝ) ^ k * ((k.choose i.val : ℝ) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ i.val))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((k.choose i.val : ℝ) * (-1 : ℝ) ^ i.val) := by ring
    _ = (k.choose i.val : ℝ) * (-1 : ℝ) ^ i.val := by rw [hsq, one_mul]

/-- Endpoint `k`-th derivative of a degree-`n` polynomial Bézier curve at `t = 1` in forward
`Fin (k + 1)` index order `W_{n - k + i}` (`0 ≤ i ≤ k`). -/
theorem iteratedDeriv_bezierCurve_one_eq_sum_fin {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (bezierCurve n W) 1 =
      (((n.factorial : ℝ) / ((n - k).factorial : ℝ))) •
        ∑ i : Fin (k + 1),
          (((k.choose i.val : ℝ) * (-1 : ℝ) ^ (k - i.val))) •
            W ⟨n - k + i.val, by omega⟩ := by
  rw [iteratedDeriv_bezierCurve_one_eq_sum_rev n W hk]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ ⟨k - i.val, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Fin.ext (by have := Fin.ext_iff.mp h; dsimp at this; omega))
    (fun b _ ↦ ⟨⟨k - b.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun i _ ↦ ?_)
  have hik : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
  rw [Nat.choose_symm hik]
  congr 2
  · simp [Nat.sub_sub_self hik]
  · exact Fin.ext (by dsimp; omega)

/-- Endpoint `k`-th derivative of a degree-`n` polynomial Bézier curve at `t = 1` over
`Finset.Icc (n - k) n`. -/
theorem iteratedDeriv_bezierCurve_one {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (bezierCurve n W) 1 =
      (((n.factorial : ℝ) / ((n - k).factorial : ℝ))) •
        ∑ i ∈ Finset.Icc (n - k) n,
          if hi : i ≤ n then
            (((k.choose (n - i) : ℝ) * (-1 : ℝ) ^ (n - i))) •
              W ⟨i, Nat.lt_succ_of_le hi⟩
          else 0 := by
  rw [iteratedDeriv_bezierCurve_one_eq_sum_rev n W hk]
  congr 1
  symm
  refine Finset.sum_bij (fun (i : ℕ) hi ↦ ⟨n - i, by
      have hicc := Finset.mem_Icc.mp hi
      omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ by
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      have hv := Fin.ext_iff.mp h
      dsimp at hv
      omega)
    (fun b _ ↦ ⟨n - b.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Fin.ext (by dsimp; omega)⟩)
    (fun i hi ↦ ?_)
  have hicc := Finset.mem_Icc.mp hi
  rw [dite_eq_left hicc.2]
  congr 2
  exact Fin.ext (by dsimp; omega)

/-- Midpoint evaluation $B_i^k(1/2) = 2^{-k} \binom{k}{i}$ for `i ≤ k`. -/
theorem bernsteinBasis_half (k i : ℕ) (hik : i ≤ k) :
    bernsteinBasis k i (1 / 2) = (2 : ℝ)⁻¹ ^ k * (k.choose i : ℝ) := by
  rw [bernsteinBasis_apply, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, one_div]
  calc
    (k.choose i : ℝ) * (2 : ℝ)⁻¹ ^ i * (2 : ℝ)⁻¹ ^ (k - i)
      = ((2 : ℝ)⁻¹ ^ i * (2 : ℝ)⁻¹ ^ (k - i)) * (k.choose i : ℝ) := by ring
    _ = (2 : ℝ)⁻¹ ^ (i + (k - i)) * (k.choose i : ℝ) := by rw [← pow_add]
    _ = (2 : ℝ)⁻¹ ^ k * (k.choose i : ℝ) := by rw [Nat.add_sub_of_le hik]

/-- Reduction of the binomial sum $\sum_{i=0}^k \binom{k}{i} Z_i$ to $2^k$ times the `k`-th left
subdivision control point at parameter `c = 1 / 2`. -/
theorem binomialSum_eq_two_pow_mul_leftSubdivision {d : ℕ} (n : ℕ)
    (Z : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    (∑ i : Fin (k.val + 1),
      (k.val.choose i.val : ℝ) •
        Z ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp k.isLt))⟩) =
      ((2 : ℝ) ^ k.val) • leftSubdivisionControlPoints n (1 / 2) Z k := by
  rw [leftSubdivisionControlPoints_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, bernsteinBasis_half k.val i.val (Nat.lt_succ_iff.mp i.isLt)]
  congr 1
  calc
    (k.val.choose i.val : ℝ)
      = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ k.val * (k.val.choose i.val : ℝ) := by norm_num
    _ = (2 : ℝ) ^ k.val * ((2 : ℝ)⁻¹ ^ k.val * (k.val.choose i.val : ℝ)) := by
        rw [mul_pow]; ring

/-- Representation of the `t = 0` endpoint derivatives via left subdivision at `c = 1 / 2`. -/
theorem iteratedDeriv_bezierCurve_zero_eq_leftSubdivision {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    iteratedDeriv k.val (bezierCurve n W) 0 =
      (((-2 : ℝ) ^ k.val * (n.factorial : ℝ) / ((n - k.val).factorial : ℝ))) •
        leftSubdivisionControlPoints n (1 / 2)
          (fun i ↦ ((-1 : ℝ) ^ i.val) • W i) k := by
  have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  rw [iteratedDeriv_bezierCurve_zero n W hk]
  have hsum :
      (∑ i : Fin (k.val + 1),
        ((k.val.choose i.val : ℝ) * (-1 : ℝ) ^ (k.val - i.val)) •
          W ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hk)⟩) =
        (-1 : ℝ) ^ k.val •
          ∑ i : Fin (k.val + 1),
            (k.val.choose i.val : ℝ) •
              (((-1 : ℝ) ^ i.val) •
                W ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) hk)⟩) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, neg_one_pow_sub (Nat.lt_succ_iff.mp i.isLt)]
    congr 1
    ring
  rw [hsum, binomialSum_eq_two_pow_mul_leftSubdivision n
    (fun i ↦ ((-1 : ℝ) ^ i.val) • W i) k, smul_smul, smul_smul]
  congr 1
  rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by norm_num, mul_pow]
  ring

/-- Representation of the `t = 1` endpoint derivatives via left subdivision at `c = 1 / 2`. -/
theorem iteratedDeriv_bezierCurve_one_eq_leftSubdivision {d : ℕ} (n : ℕ)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    iteratedDeriv k.val (bezierCurve n W) 1 =
      (((2 : ℝ) ^ k.val * (n.factorial : ℝ) / ((n - k.val).factorial : ℝ))) •
        leftSubdivisionControlPoints n (1 / 2)
          (fun i ↦ ((-1 : ℝ) ^ i.val) • W ⟨n - i.val, by omega⟩) k := by
  have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  rw [iteratedDeriv_bezierCurve_one_eq_sum_rev n W hk]
  have hsum :
      (∑ i : Fin (k.val + 1),
        ((k.val.choose i.val : ℝ) * (-1 : ℝ) ^ i.val) • W ⟨n - i.val, by omega⟩) =
        ∑ i : Fin (k.val + 1),
          (k.val.choose i.val : ℝ) •
            (((-1 : ℝ) ^ i.val) • W ⟨n - i.val, by omega⟩) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  rw [hsum, binomialSum_eq_two_pow_mul_leftSubdivision n
    (fun i ↦ ((-1 : ℝ) ^ i.val) • W ⟨n - i.val, by omega⟩) k, smul_smul]
  congr 1
  ring

/-! ### Fast Endpoint Derivatives Circuit -/

private noncomputable def derivScaledPreCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Unit ⊕ (Fin (n + 1) × Fin d)) ((Unit ⊕ Unit) ⊕ (Fin (2 * d) × Fin (n + 1))) :=
  let params := NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
    (Unit ⊕ (Fin (n + 1) × Fin d)) (Unit ⊕ Unit)
    (fun u ↦ match u with | .inl () => .inl (1 / 2) | .inr () => .inr (.inl ()))
  let chans := gateLayer fun (p : Fin (2 * d) × Fin (n + 1)) ↦
    if hℓ : p.1.val < d then
      ⟨.mul, .const ((-1 : ℝ) ^ p.2.val), .input (.inr (p.2, ⟨p.1.val, hℓ⟩))⟩
    else
      ⟨.mul, .const ((-1 : ℝ) ^ p.2.val),
        .input (.inr (⟨n - p.2.val, by omega⟩, ⟨p.1.val - d, by omega⟩))⟩
  params.prod chans

private theorem derivScaledPreCircuit_size (d n : ℕ) :
    (derivScaledPreCircuit d n).size = 2 * d * (n + 1) := by
  rw [derivScaledPreCircuit, NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size, zero_add, gateLayer_size,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private noncomputable def derivPostCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Fin (2 * d) × Fin (n + 1)) (Bool × Fin (n + 1) × Fin d) :=
  let raw := gateLayer fun (x : Fin 2 × Fin (n + 1) × Fin d) ↦
    if x.1.val = 0 then
      ⟨.mul,
        .const ((-2 : ℝ) ^ x.2.1.val * (n.factorial : ℝ) / ((n - x.2.1.val).factorial : ℝ)),
        .input (⟨x.2.2.val, by omega⟩, x.2.1)⟩
    else
      ⟨.mul,
        .const ((2 : ℝ) ^ x.2.1.val * (n.factorial : ℝ) / ((n - x.2.1.val).factorial : ℝ)),
        .input (⟨d + x.2.2.val, by omega⟩, x.2.1)⟩
  raw.reindexOutput fun (x : Bool × Fin (n + 1) × Fin d) ↦
    (if x.1 then ⟨1, by decide⟩ else ⟨0, by decide⟩, x.2)

private theorem derivPostCircuit_size (d n : ℕ) :
    (derivPostCircuit d n).size = 2 * d * (n + 1) := by
  rw [derivPostCircuit, NumericalAnalysis.ArithmeticCircuit.reindexOutput_size, gateLayer_size,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Scaled real straight-line arithmetic circuit computing all endpoint derivatives
`iteratedDeriv k.val (bezierCurve n W) 0` (`false`) and `iteratedDeriv k.val (bezierCurve n W) 1`
(`true`) in `O(d n log n)` gates using a single shared radix-2 FFT at midpoint `c = 1 / 2` and
arbitrary nonzero scaling factor `s` carried on input `.inl ()`. -/
noncomputable def endpointDerivativesScaledCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Unit ⊕ (Fin (n + 1) × Fin d)) (Bool × Fin (n + 1) × Fin d) :=
  (derivPostCircuit d n).comp
    ((batchScaledChannelCircuit (2 * d) n).comp (derivScaledPreCircuit d n))

/-- Exact evaluation of `endpointDerivativesScaledCircuit d n` for any nonzero scaling factor
`s ≠ 0` and control points `W`. -/
theorem endpointDerivativesScaledCircuit_eval {d n : ℕ} {s : ℝ} (hs : s ≠ 0)
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (b : Bool) (k : Fin (n + 1)) (j : Fin d) :
    (endpointDerivativesScaledCircuit d n).eval
        (Sum.elim (fun _ ↦ s) (fun p ↦ W p.1 p.2)) (b, k, j) =
      (iteratedDeriv k.val (bezierCurve n W) (if b then 1 else 0)) j := by
  let env : Unit ⊕ (Fin (n + 1) × Fin d) → ℝ := Sum.elim (fun _ ↦ s) (fun p ↦ W p.1 p.2)
  let w : Fin (2 * d) → Fin (n + 1) → ℝ := fun ℓ i ↦
    if hℓ : ℓ.val < d then (-1 : ℝ) ^ i.val * W i ⟨ℓ.val, hℓ⟩
    else (-1 : ℝ) ^ i.val * W ⟨n - i.val, by omega⟩ ⟨ℓ.val - d, by omega⟩
  have hpre :
      (derivScaledPreCircuit d n).eval env =
        Sum.elim (Sum.elim (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ s))
          (fun p : Fin (2 * d) × Fin (n + 1) ↦ w p.1 p.2) := by
    ext x
    rcases x with (u | v) | ⟨ℓ, i⟩
    · rfl
    · rfl
    · rw [derivScaledPreCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inr, gateLayer_eval]
      by_cases hℓ : ℓ.val < d
      · rw [dite_eq_left hℓ]
        simp only [NumericalAnalysis.ArithmeticOp.eval_mul,
          NumericalAnalysis.ArithmeticWire.evalVal_const,
          NumericalAnalysis.ArithmeticWire.evalVal_input]
        dsimp only [Sum.elim, env, w]
        rw [dite_eq_left hℓ]
      · rw [dite_eq_right hℓ]
        simp only [NumericalAnalysis.ArithmeticOp.eval_mul,
          NumericalAnalysis.ArithmeticWire.evalVal_const,
          NumericalAnalysis.ArithmeticWire.evalVal_input]
        dsimp only [Sum.elim, env, w]
        rw [dite_eq_right hℓ]
  rw [endpointDerivativesScaledCircuit, NumericalAnalysis.ArithmeticCircuit.eval_comp,
    derivPostCircuit, NumericalAnalysis.ArithmeticCircuit.eval_reindexOutput, gateLayer_eval]
  have hbatch :
      ∀ (ℓ : Fin (2 * d)) (k' : Fin (n + 1)),
        ((batchScaledChannelCircuit (2 * d) n).comp (derivScaledPreCircuit d n)).eval env
            (ℓ, k') =
          ∑ i : Fin (k'.val + 1),
            bernsteinBasis k'.val i.val (1 / 2) *
              w ℓ ⟨i.val, Nat.lt_succ_of_le
                (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp k'.isLt))⟩ := by
    intro ℓ k'
    rw [NumericalAnalysis.ArithmeticCircuit.eval_comp, hpre]
    exact batchScaledChannelCircuit_eval (2 * d) n (1 / 2) hs w ℓ k'
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte,
      NumericalAnalysis.ArithmeticOp.eval_mul,
      NumericalAnalysis.ArithmeticWire.evalVal_const,
      NumericalAnalysis.ArithmeticWire.evalVal_input]
    rw [iteratedDeriv_bezierCurve_zero_eq_leftSubdivision, PiLp.smul_apply, smul_eq_mul,
      leftSubdivisionControlPoints_apply, hbatch ⟨j.val, by omega⟩ k]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, j.isLt, ↓reduceDIte]
  · simp only [↓reduceIte, one_ne_zero,
      NumericalAnalysis.ArithmeticOp.eval_mul,
      NumericalAnalysis.ArithmeticWire.evalVal_const,
      NumericalAnalysis.ArithmeticWire.evalVal_input]
    rw [iteratedDeriv_bezierCurve_one_eq_leftSubdivision, PiLp.smul_apply, smul_eq_mul,
      leftSubdivisionControlPoints_apply, hbatch ⟨d + j.val, by omega⟩ k]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnot : ¬ (d + j.val < d) := by omega
    simp only [w, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Explicit `O(d (n + 2) log (n + 2))` gate-count bound for `endpointDerivativesScaledCircuit d n`
valid for all `d, n : ℕ`. -/
theorem endpointDerivativesScaledCircuit_size_bound_all :
    ∃ C > 0, ∀ d n : ℕ,
      ((endpointDerivativesScaledCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  obtain ⟨C, hC, hbatch⟩ := batchScaledChannelCircuit_size_bound_all
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 / Real.log 2 + 2 * C, by positivity, fun d n ↦ ?_⟩
  rw [endpointDerivativesScaledCircuit, NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.comp_size, derivScaledPreCircuit_size,
    derivPostCircuit_size]
  have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlin : ((2 * d * (n + 1) + 2 * d * (n + 1) : ℕ) : ℝ) ≤
      (4 / Real.log 2) * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    have hnat : ((2 * d * (n + 1) + 2 * d * (n + 1) : ℕ) : ℝ) ≤
        4 * (d : ℝ) * ((n : ℝ) + 2) := by
      exact_mod_cast (by
        calc
          2 * d * (n + 1) + 2 * d * (n + 1) = 4 * d * (n + 1) := by ring
          _ ≤ 4 * d * (n + 2) := by gcongr; omega)
    calc
      ((2 * d * (n + 1) + 2 * d * (n + 1) : ℕ) : ℝ)
        ≤ 4 * (d : ℝ) * ((n : ℝ) + 2) := hnat
      _ ≤ 4 * (d : ℝ) * ((1 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) := by
          gcongr
          exact linear_le_mul_log n
      _ = (4 / Real.log 2) * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by ring
  have hb :
      ((batchScaledChannelCircuit (2 * d) n).size : ℝ) ≤
        (2 * C) * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    calc
      ((batchScaledChannelCircuit (2 * d) n).size : ℝ)
        ≤ C * ((2 * d : ℕ) : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := hbatch (2 * d) n
      _ = (2 * C) * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
          push_cast
          ring
  have hcast :
      ((2 * d * (n + 1) + (batchScaledChannelCircuit (2 * d) n).size + 2 * d * (n + 1) : ℕ) : ℝ) =
        ((2 * d * (n + 1) + 2 * d * (n + 1) : ℕ) : ℝ) +
          ((batchScaledChannelCircuit (2 * d) n).size : ℝ) := by
    push_cast
    ring
  rw [hcast]
  calc
    ((2 * d * (n + 1) + 2 * d * (n + 1) : ℕ) : ℝ) +
        ((batchScaledChannelCircuit (2 * d) n).size : ℝ)
      ≤ (4 / Real.log 2) * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) +
          (2 * C) * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := add_le_add hlin hb
    _ = (4 / Real.log 2 + 2 * C) * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by ring

/-- Explicit `O(d n log n)` gate-count bound for `endpointDerivativesScaledCircuit d n` valid for
all `d : ℕ` and `n ≥ 2`. -/
theorem endpointDerivativesScaledCircuit_size_bound :
    ∃ C > 0, ∀ d n : ℕ, 2 ≤ n →
      ((endpointDerivativesScaledCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨C, hC, hall⟩ := endpointDerivativesScaledCircuit_size_bound_all
  refine ⟨4 * C, by positivity, fun d n hn ↦ ?_⟩
  have h := log_bound_two_le
    (fun m ↦ ((endpointDerivativesScaledCircuit d m).size : ℝ)) (C * (d : ℝ)) (by positivity)
    (fun m ↦ by simpa [mul_assoc] using hall d m) n hn
  simpa [mul_assoc] using h

/-- Asymptotic `O(d n log n)` gate complexity of `endpointDerivativesScaledCircuit d n` for every
dimension `d : ℕ`. -/
theorem endpointDerivativesScaledCircuit_isBigO (d : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((endpointDerivativesScaledCircuit d n).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
  isBigO_dnlogn_of_bound d (fun n ↦ (endpointDerivativesScaledCircuit d n).size)
    ⟨endpointDerivativesScaledCircuit_size_bound.choose,
      endpointDerivativesScaledCircuit_size_bound.choose_spec.1,
      fun n hn ↦ endpointDerivativesScaledCircuit_size_bound.choose_spec.2 d n hn⟩

/-- Real straight-line arithmetic circuit computing all endpoint derivatives
`iteratedDeriv k.val (bezierCurve n W) 0` (`false`) and `iteratedDeriv k.val (bezierCurve n W) 1`
(`true`) in `O(d n log n)` gates using a single shared radix-2 FFT at midpoint `c = 1 / 2`
(obtained by specializing `endpointDerivativesScaledCircuit d n` to `s = 1`). -/
noncomputable def endpointDerivativesCircuit (d n : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ (Fin (n + 1) × Fin d) (Bool × Fin (n + 1) × Fin d) :=
  (endpointDerivativesScaledCircuit d n).comp
    (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
      (Fin (n + 1) × Fin d) (Unit ⊕ (Fin (n + 1) × Fin d))
      (fun u ↦ match u with | .inl () => .inl 1 | .inr p => .inr p))

/-- Exact evaluation of `endpointDerivativesCircuit d n` on control points `W`. -/
theorem endpointDerivativesCircuit_eval {d n : ℕ}
    (W : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (b : Bool) (k : Fin (n + 1)) (j : Fin d) :
    (endpointDerivativesCircuit d n).eval (fun p ↦ W p.1 p.2) (b, k, j) =
      (iteratedDeriv k.val (bezierCurve n W) (if b then 1 else 0)) j := by
  rw [endpointDerivativesCircuit, NumericalAnalysis.ArithmeticCircuit.eval_comp]
  have henv :
      (NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
        (Fin (n + 1) × Fin d) (Unit ⊕ (Fin (n + 1) × Fin d))
        (fun u ↦ match u with | .inl () => .inl 1 | .inr p => .inr p)).eval
        (fun p ↦ W p.1 p.2) =
        Sum.elim (fun _ ↦ (1 : ℝ)) (fun p ↦ W p.1 p.2) := by
    ext (u | p) <;> rfl
  rw [henv]
  exact endpointDerivativesScaledCircuit_eval one_ne_zero W b k j

/-- Explicit `O(d (n + 2) log (n + 2))` gate-count bound for `endpointDerivativesCircuit d n`
valid for all `d, n : ℕ`. -/
theorem endpointDerivativesCircuit_size_bound_all :
    ∃ C > 0, ∀ d n : ℕ,
      ((endpointDerivativesCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  obtain ⟨C, hC, hall⟩ := endpointDerivativesScaledCircuit_size_bound_all
  refine ⟨C, hC, fun d n ↦ ?_⟩
  simpa [endpointDerivativesCircuit] using hall d n

/-- Explicit `O(d n log n)` gate-count bound for `endpointDerivativesCircuit d n` valid for all
`d : ℕ` and `n ≥ 2`. -/
theorem endpointDerivativesCircuit_size_bound :
    ∃ C > 0, ∀ d n : ℕ, 2 ≤ n →
      ((endpointDerivativesCircuit d n).size : ℝ) ≤
        C * (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := endpointDerivativesScaledCircuit_size_bound
  refine ⟨C, hC, fun d n hn ↦ ?_⟩
  simpa [endpointDerivativesCircuit] using hbound d n hn

/-- Asymptotic `O(d n log n)` gate complexity of `endpointDerivativesCircuit d n` for every
dimension `d : ℕ`. -/
theorem endpointDerivativesCircuit_isBigO (d : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((endpointDerivativesCircuit d n).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by
  simpa [endpointDerivativesCircuit] using endpointDerivativesScaledCircuit_isBigO d

end Papers.arxiv_2509_15691
