module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Hua Wang, Michael X. X. Zhong,
   "Congruences for sums of Delannoy numbers and polynomials", arXiv:2505.05728,
   https://arxiv.org/abs/2505.05728. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_05728/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Power-Partible Reduction for Polynomial Shift Operators

Formalization of the power-partible reduction framework for polynomial shift operators over a
field of characteristic zero, following Section 2.1 of Rong-Hua Wang and Michael X. X. Zhong,
*"Congruences for sums of Delannoy numbers and polynomials"* (`arXiv:2505.05728`).

## Main declarations

- `ShiftOperator`: finitely supported polynomial shift operators
  $L = \sum_{i} a_i(k) \sigma^i \in K[k][\sigma]$.
- `ShiftOperator.applySeq`, `ShiftOperator.IsAnnihilator`: action of a shift operator on sequences
  and the annihilator predicate.
- `ShiftOperator.adjoint`, `ShiftOperator.differenceSpace`: formal adjoint
  $L^{\ast}(x(k)) = \sum_i a_i(k - i) x(k - i)$ and difference space $S_L = \mathrm{im}(L^{\ast})$.
- `ShiftOperator.abelZeilbergerCoeff`, `ShiftOperator.adjoint_mul_seq_eq_sub`,
  `ShiftOperator.sum_adjoint_mul_seq_eq`: the Abel–Zeilberger creative telescoping identity and
  its finite summation form.
- `ShiftOperator.bPoly`, `ShiftOperator.opDeg`, `ShiftOperator.indicialPoly`,
  `ShiftOperator.IsNondegenerated`, `ShiftOperator.IsPowerPartible`: operator degree, indicial
  polynomial, nondegeneracy, and power-partibility.
- `ShiftOperator.adjoint_ne_zero`, `ShiftOperator.natDegree_adjoint_eq`,
  `ShiftOperator.powerPartible_reduction`: nonvanishing and degree formula for the adjoint of a
  nondegenerated operator and the power-partible reduction theorem in $K[k] / S_L$.

## Source correspondence

- `Dn-20250509.tex` (Section 2.1):
  equations (2.2) and (2.3), operator degree, nondegeneracy, power-partibility (2.5),
  and Theorem 2.4 (`thm:power-partible`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_05728

open scoped Polynomial

/-- A polynomial shift operator $L = \sum_{i \ge 0} a_i(k) \sigma^i \in K[k][\sigma]$,
represented by its finitely supported coefficient sequence `coeffs : ℕ →₀ K[X]`. -/
@[ext]
structure ShiftOperator (K : Type*) [Semiring K] where
  /-- Polynomial coefficient of $\sigma^i$ for each $i \in \mathbb{N}$. -/
  coeffs : ℕ →₀ K[X]

noncomputable instance {K : Type*} [Semiring K] : Inhabited (ShiftOperator K) :=
  ⟨⟨0⟩⟩

/-- Action of a polynomial shift operator $L = \sum_i a_i(k) \sigma^i$ on a sequence
$F : \mathbb{N} \to K$, given by $(L F)(k) = \sum_{i \in \mathrm{supp}(L)} a_i(k) F(k + i)$. -/
def ShiftOperator.applySeq {K : Type*} [CommRing K] (L : ShiftOperator K) (F : ℕ → K)
    (k : ℕ) : K :=
  ∑ i ∈ L.coeffs.support, (L.coeffs i).eval (k : K) * F (k + i)

/-- Definitional equality for `ShiftOperator.applySeq`. -/
theorem ShiftOperator.applySeq_def {K : Type*} [CommRing K] (L : ShiftOperator K) (F : ℕ → K) :
    L.applySeq F = fun (k : ℕ) ↦ ∑ i ∈ L.coeffs.support, (L.coeffs i).eval (k : K) * F (k + i) :=
  rfl

/-- Evaluation formula for `ShiftOperator.applySeq`. -/
@[simp, grind =]
theorem ShiftOperator.applySeq_apply {K : Type*} [CommRing K] (L : ShiftOperator K) (F : ℕ → K)
    (k : ℕ) :
    L.applySeq F k = ∑ i ∈ L.coeffs.support, (L.coeffs i).eval (k : K) * F (k + i) :=
  rfl

/-- Applying a shift operator to the zero sequence yields zero. -/
theorem ShiftOperator.applySeq_zero {K : Type*} [CommRing K] (L : ShiftOperator K) (k : ℕ) :
    L.applySeq 0 k = 0 := by simp [ShiftOperator.applySeq_apply]

private lemma eval_finsetSum {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (a : K) : (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a :=
  map_sum (Polynomial.evalRingHom a) f s

private lemma applySeq_eq_sum_range {K : Type*} [CommRing K] (L : ShiftOperator K) (J : ℕ)
    (hSupp : ∀ i ∈ L.coeffs.support, i ≤ J) (F : ℕ → K) (k : ℕ) :
    L.applySeq F k = ∑ i ∈ Finset.range (J + 1), (L.coeffs i).eval (k : K) * F (k + i) := by
  rw [L.applySeq_apply]
  refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hSupp i hi)))
    fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, Polynomial.eval_zero, zero_mul]

/-- Predicate asserting that $L$ annihilates the sequence $F$, i.e., $(L F)(k) = 0$ for all
$k \in \mathbb{N}$. -/
def ShiftOperator.IsAnnihilator {K : Type*} [CommRing K] (L : ShiftOperator K) (F : ℕ → K) :
    Prop :=
  ∀ k : ℕ, L.applySeq F k = 0

/-- Definitional equality for `ShiftOperator.IsAnnihilator`. -/
theorem ShiftOperator.isAnnihilator_def {K : Type*} [CommRing K] (L : ShiftOperator K)
    (F : ℕ → K) : L.IsAnnihilator F = ∀ k : ℕ, L.applySeq F k = 0 := rfl

/-- Characterization of `ShiftOperator.IsAnnihilator` by pointwise vanishing. -/
@[simp, grind =]
theorem ShiftOperator.isAnnihilator_iff {K : Type*} [CommRing K] (L : ShiftOperator K)
    (F : ℕ → K) : L.IsAnnihilator F ↔ ∀ k : ℕ, L.applySeq F k = 0 := Iff.rfl

/-- Formal adjoint $L^{\ast} : K[X] \to_K K[X]$ of a shift operator $L = \sum_i a_i(k) \sigma^i$,
defined by $L^{\ast}(x)(k) = \sum_{i \in \mathrm{supp}(L)} (a_i \cdot x)(k - i)$. -/
noncomputable def ShiftOperator.adjoint {K : Type*} [CommRing K] (L : ShiftOperator K) :
    K[X] →ₗ[K] K[X] where
  toFun x :=
    ∑ i ∈ L.coeffs.support, ((L.coeffs i) * x).comp (Polynomial.X - Polynomial.C (i : K))
  map_add' x y := by simp only [mul_add, Polynomial.add_comp, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [mul_smul_comm, Polynomial.smul_comp, Finset.smul_sum, RingHom.id_apply]

/-- Definitional equality for `ShiftOperator.adjoint`. -/
theorem ShiftOperator.adjoint_def {K : Type*} [CommRing K] (L : ShiftOperator K) :
    (L.adjoint : K[X] → K[X]) = fun x ↦
      ∑ i ∈ L.coeffs.support, ((L.coeffs i) * x).comp (Polynomial.X - Polynomial.C (i : K)) :=
  rfl

/-- Formula for the action of `ShiftOperator.adjoint` on a polynomial. -/
@[simp, grind =]
theorem ShiftOperator.adjoint_apply {K : Type*} [CommRing K] (L : ShiftOperator K) (x : K[X]) :
    L.adjoint x =
      ∑ i ∈ L.coeffs.support, ((L.coeffs i) * x).comp (Polynomial.X - Polynomial.C (i : K)) :=
  rfl

private lemma adjoint_eq_sum_range {K : Type*} [CommRing K] (L : ShiftOperator K) (J : ℕ)
    (hSupp : ∀ i ∈ L.coeffs.support, i ≤ J) (x : K[X]) :
    L.adjoint x =
      ∑ i ∈ Finset.range (J + 1),
        ((L.coeffs i) * x).comp (Polynomial.X - Polynomial.C (i : K)) := by
  rw [L.adjoint_apply]
  refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hSupp i hi)))
    fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, zero_mul, Polynomial.zero_comp]

/-- Difference space $S_L = \{L^{\ast}(x) \mid x \in K[X]\}$ associated with $L$, defined as
the $K$-linear image of `L.adjoint`. -/
noncomputable def ShiftOperator.differenceSpace {K : Type*} [CommRing K] (L : ShiftOperator K) :
    Submodule K K[X] :=
  LinearMap.range L.adjoint

/-- Definitional equality for `ShiftOperator.differenceSpace`. -/
theorem ShiftOperator.differenceSpace_def {K : Type*} [CommRing K] (L : ShiftOperator K) :
    L.differenceSpace = LinearMap.range L.adjoint := rfl

/-- Membership characterization for `ShiftOperator.differenceSpace`. -/
@[simp, grind =]
theorem ShiftOperator.mem_differenceSpace_iff {K : Type*} [CommRing K] (L : ShiftOperator K)
    (p : K[X]) : p ∈ L.differenceSpace ↔ ∃ x : K[X], L.adjoint x = p := LinearMap.mem_range

/-- Auxiliary coefficient $u_i(k) = \sum_{j=1}^{J-i} a_{i+j}(k-j) x(k-j)$ in the
Abel–Zeilberger creative telescoping identity. -/
noncomputable def ShiftOperator.abelZeilbergerCoeff {K : Type*} [CommRing K]
    (L : ShiftOperator K) (J : ℕ) (x : K[X]) (i : ℕ) (k : ℤ) : K :=
  ∑ j ∈ Finset.Icc 1 (J - i), ((L.coeffs (i + j)) * x).eval ((k - j : ℤ) : K)

/-- Definitional equality for `ShiftOperator.abelZeilbergerCoeff`. -/
theorem ShiftOperator.abelZeilbergerCoeff_def {K : Type*} [CommRing K] (L : ShiftOperator K)
    (J : ℕ) (x : K[X]) (i : ℕ) (k : ℤ) :
    L.abelZeilbergerCoeff J x i k =
      ∑ j ∈ Finset.Icc 1 (J - i), ((L.coeffs (i + j)) * x).eval ((k - j : ℤ) : K) := rfl

private lemma azSum_succ {K : Type*} [CommRing K] (L : ShiftOperator K) (x : K[X])
    (F : ℕ → K) (N n : ℕ) :
    (∑ i ∈ Finset.range (N + 1), L.abelZeilbergerCoeff (N + 1) x i n * F (n + i)) =
      (∑ i ∈ Finset.range N, L.abelZeilbergerCoeff N x i n * F (n + i)) +
        ∑ i ∈ Finset.range (N + 1),
          ((L.coeffs (N + 1)) * x).eval ((n : K) - ((N + 1 - i : ℕ) : K)) * F (n + i) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hLast : L.abelZeilbergerCoeff (N + 1) x N n * F (n + N) =
      ((L.coeffs (N + 1)) * x).eval ((n : K) - ((N + 1 - N : ℕ) : K)) * F (n + N) := by
    simp [ShiftOperator.abelZeilbergerCoeff_def]
  have hInit : (∑ i ∈ Finset.range N, L.abelZeilbergerCoeff (N + 1) x i n * F (n + i)) =
      (∑ i ∈ Finset.range N, L.abelZeilbergerCoeff N x i n * F (n + i)) +
        ∑ i ∈ Finset.range N,
          ((L.coeffs (N + 1)) * x).eval ((n : K) - ((N + 1 - i : ℕ) : K)) * F (n + i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have hsub : N + 1 - i = (N - i) + 1 := by omega
    have hIcc : Finset.Icc 1 ((N - i) + 1) = insert ((N - i) + 1) (Finset.Icc 1 (N - i)) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [ShiftOperator.abelZeilbergerCoeff_def, hsub, hIcc,
      Finset.sum_insert (by rw [Finset.mem_Icc]; omega), ← hsub,
      show i + (N + 1 - i) = N + 1 by omega, ← ShiftOperator.abelZeilbergerCoeff_def, add_mul,
      add_comm]
    simp
  rw [hInit, hLast]; ring

private lemma azSum_diff_eq {K : Type*} [CommRing K] (L : ShiftOperator K) (x : K[X])
    (F : ℕ → K) (k M : ℕ) :
    (∑ r ∈ Finset.range (M + 1), ((L.coeffs r) * x).eval ((k : K) - (r : K)) * F k) -
        (∑ r ∈ Finset.range (M + 1), ((L.coeffs r) * x).eval (k : K) * F (k + r)) =
      (∑ i ∈ Finset.range M, L.abelZeilbergerCoeff M x i k * F (k + i)) -
        ∑ i ∈ Finset.range M, L.abelZeilbergerCoeff M x i (k + 1) * F (k + 1 + i) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
    rw [← hk1] at ih
    rw [azSum_succ L x F M k, ← hk1, azSum_succ L x F M (k + 1)]
    have hMid :
        (∑ i ∈ Finset.range M,
          ((L.coeffs (M + 1)) * x).eval ((k : K) - ((M + 1 - (i + 1) : ℕ) : K)) *
            F (k + (i + 1))) =
        ∑ i ∈ Finset.range M,
          ((L.coeffs (M + 1)) * x).eval (((k + 1 : ℕ) : K) - ((M + 1 - i : ℕ) : K)) *
            F ((k + 1) + i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiM : i < M := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp only [Nat.cast_add, Nat.cast_one]; congr 2 <;> [ring; omega]
    have hTail :
        (∑ i ∈ Finset.range (M + 1),
          ((L.coeffs (M + 1)) * x).eval ((k : K) - ((M + 1 - i : ℕ) : K)) * F (k + i)) -
        (∑ i ∈ Finset.range (M + 1),
          ((L.coeffs (M + 1)) * x).eval (((k + 1 : ℕ) : K) - ((M + 1 - i : ℕ) : K)) *
            F ((k + 1) + i)) =
        ((L.coeffs (M + 1)) * x).eval ((k : K) - ((M + 1 : ℕ) : K)) * F k -
          ((L.coeffs (M + 1)) * x).eval (k : K) * F (k + (M + 1)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ, hMid,
        show (((k + 1 : ℕ) : K) - ((M + 1 - M : ℕ) : K)) = (k : K) by
          rw [show M + 1 - M = 1 by omega]; push_cast; ring]
      simp only [Nat.sub_zero, add_zero, show (k + 1) + M = k + (M + 1) by omega]; ring
    rw [Finset.sum_range_succ (fun r ↦ ((L.coeffs r) * x).eval ((k : K) - (r : K)) * F k) (M + 1),
      Finset.sum_range_succ (fun r ↦ ((L.coeffs r) * x).eval (k : K) * F (k + r)) (M + 1)]
    linear_combination ih - hTail

/-- Pointwise Abel–Zeilberger creative telescoping identity: for any operator $L$ supported on
$\{0, \dots, J\}$, polynomial $x \in K[X]$, sequence $F$, and $k \in \mathbb{N}$,
$(L^{\ast} x)(k) F(k) - x(k) (L F)(k) = \Delta_k \bigl(-\sum_{i=0}^{J-1} u_i(k) F(k + i)\bigr)$. -/
theorem ShiftOperator.adjoint_mul_seq_eq_sub {K : Type*} [CommRing K] (L : ShiftOperator K)
    (J : ℕ) (hSupp : ∀ i ∈ L.coeffs.support, i ≤ J) (x : K[X]) (F : ℕ → K) (k : ℕ) :
    (L.adjoint x).eval (k : K) * F k - x.eval (k : K) * L.applySeq F k =
      (∑ i ∈ Finset.range J, L.abelZeilbergerCoeff J x i k * F (k + i)) -
        ∑ i ∈ Finset.range J, L.abelZeilbergerCoeff J x i (k + 1) * F (k + 1 + i) := by
  have hAdj : (L.adjoint x).eval (k : K) * F k =
      ∑ r ∈ Finset.range (J + 1), ((L.coeffs r) * x).eval ((k : K) - (r : K)) * F k := by
    rw [adjoint_eq_sum_range L J hSupp x, eval_finsetSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Polynomial.eval_comp]
  have hApp : x.eval (k : K) * L.applySeq F k =
      ∑ r ∈ Finset.range (J + 1), ((L.coeffs r) * x).eval (k : K) * F (k + r) := by
    rw [applySeq_eq_sum_range L J hSupp F k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Polynomial.eval_mul]; ring
  rw [hAdj, hApp]
  exact azSum_diff_eq L x F k J

/-- Telescoping summation identity: if $L$ annihilates $F$ and is supported on $\{0, \dots, J\}$,
then $\sum_{k=0}^{n-1} (L^{\ast} x)(k) F(k) = \sum_{i=0}^{J-1} u_i(0) F(i) -
\sum_{i=0}^{J-1} u_i(n) F(n + i)$. -/
theorem ShiftOperator.sum_adjoint_mul_seq_eq {K : Type*} [CommRing K] (L : ShiftOperator K)
    (J : ℕ) (hSupp : ∀ i ∈ L.coeffs.support, i ≤ J) {F : ℕ → K} (hAnn : L.IsAnnihilator F)
    (x : K[X]) (n : ℕ) :
    ∑ k ∈ Finset.range n, (L.adjoint x).eval (k : K) * F k =
      (∑ i ∈ Finset.range J, L.abelZeilbergerCoeff J x i 0 * F i) -
        ∑ i ∈ Finset.range J, L.abelZeilbergerCoeff J x i n * F (n + i) := by
  let S : ℕ → K := fun k ↦ ∑ i ∈ Finset.range J, L.abelZeilbergerCoeff J x i k * F (k + i)
  have hStep : ∀ k : ℕ, (L.adjoint x).eval (k : K) * F k = S k - S (k + 1) := fun k ↦ by
    have h := L.adjoint_mul_seq_eq_sub J hSupp x F k
    rw [hAnn k, mul_zero, sub_zero] at h
    simpa [S] using h
  rw [Finset.sum_congr rfl fun k _ ↦ hStep k, Finset.sum_range_sub']
  simp [S]

/-- Auxiliary polynomial $b_\ell(k) = \sum_{j=\ell}^J \binom{j}{\ell} a_{J-j}(k + j - J)$
used to define the operator degree and indicial polynomial. -/
noncomputable def ShiftOperator.bPoly {K : Type*} [CommRing K] (L : ShiftOperator K)
    (J l : ℕ) : K[X] :=
  ∑ j ∈ Finset.Icc l J,
    (j.choose l : K) • (L.coeffs (J - j)).comp (Polynomial.X + Polynomial.C ((j : ℤ) - (J : ℤ) : K))

/-- Definitional equality for `ShiftOperator.bPoly`. -/
theorem ShiftOperator.bPoly_def {K : Type*} [CommRing K] (L : ShiftOperator K) (J l : ℕ) :
    L.bPoly J l = ∑ j ∈ Finset.Icc l J, (j.choose l : K) •
      (L.coeffs (J - j)).comp (Polynomial.X + Polynomial.C ((j : ℤ) - (J : ℤ) : K)) := rfl

/-- Degree $\deg L = \max_{0 \le \ell \le J} \{\deg b_\ell(k) - \ell\}$ of a shift operator $L$
of order bound $J$, ignoring identically zero $b_\ell$ polynomials. -/
noncomputable def ShiftOperator.opDeg {K : Type*} [CommRing K] (L : ShiftOperator K) (J : ℕ) :
    ℤ :=
  ((Finset.range (J + 1)).sup fun l ↦
    (L.bPoly J l).degree.map fun n : ℕ ↦ (n : ℤ) - (l : ℤ)).unbotD 0

/-- Definitional equality for `ShiftOperator.opDeg`. -/
theorem ShiftOperator.opDeg_def {K : Type*} [CommRing K] (L : ShiftOperator K) (J : ℕ) :
    L.opDeg J = ((Finset.range (J + 1)).sup fun l ↦
      (L.bPoly J l).degree.map fun n : ℕ ↦ (n : ℤ) - (l : ℤ)).unbotD 0 := rfl

/-- Indicial polynomial $P(s) = \sum_{\ell=0}^J [k^{d+\ell}](b_\ell(k)) s^{\underline{\ell}}$
of a shift operator $L$ at degree $d$. -/
noncomputable def ShiftOperator.indicialPoly {K : Type*} [CommRing K] (L : ShiftOperator K)
    (J : ℕ) (d : ℤ) : K[X] :=
  ∑ l ∈ Finset.range (J + 1),
    (if 0 ≤ d + (l : ℤ) then (L.bPoly J l).coeff (d + (l : ℤ)).toNat else 0) •
      descPochhammer K l

/-- Definitional equality for `ShiftOperator.indicialPoly`. -/
theorem ShiftOperator.indicialPoly_def {K : Type*} [CommRing K] (L : ShiftOperator K)
    (J : ℕ) (d : ℤ) :
    L.indicialPoly J d = ∑ l ∈ Finset.range (J + 1),
      (if 0 ≤ d + (l : ℤ) then (L.bPoly J l).coeff (d + (l : ℤ)).toNat else 0) •
        descPochhammer K l := rfl

/-- Nondegeneracy of a shift operator $L$ of order $J$: $L$ is supported on $\{0, \dots, J\}$,
$a_J \neq 0$, and the indicial polynomial at $d = \deg L$ has no roots in $\mathbb{N}$. -/
def ShiftOperator.IsNondegenerated {K : Type*} [CommRing K] (L : ShiftOperator K) (J : ℕ) :
    Prop :=
  (∀ i ∈ L.coeffs.support, i ≤ J) ∧ L.coeffs J ≠ 0 ∧
    ∀ s : ℕ, (L.indicialPoly J (L.opDeg J)).eval (s : K) ≠ 0

/-- Definitional equality for `ShiftOperator.IsNondegenerated`. -/
theorem ShiftOperator.isNondegenerated_def {K : Type*} [CommRing K] (L : ShiftOperator K)
    (J : ℕ) :
    L.IsNondegenerated J = ((∀ i ∈ L.coeffs.support, i ≤ J) ∧ L.coeffs J ≠ 0 ∧
      ∀ s : ℕ, (L.indicialPoly J (L.opDeg J)).eval (s : K) ≠ 0) := rfl

/-- Characterization of `ShiftOperator.IsNondegenerated`. -/
theorem ShiftOperator.isNondegenerated_iff {K : Type*} [CommRing K] (L : ShiftOperator K)
    (J : ℕ) :
    L.IsNondegenerated J ↔ (∀ i ∈ L.coeffs.support, i ≤ J) ∧ L.coeffs J ≠ 0 ∧
      ∀ s : ℕ, (L.indicialPoly J (L.opDeg J)).eval (s : K) ≠ 0 := Iff.rfl

/-- A nondegenerated shift operator has nonnegative operator degree. -/
theorem ShiftOperator.IsNondegenerated.opDeg_nonneg {K : Type*} [CommRing K]
    {L : ShiftOperator K} {J : ℕ} (hND : L.IsNondegenerated J) : 0 ≤ L.opDeg J := by
  by_contra hlt; push Not at hlt
  have hzero : (L.indicialPoly J (L.opDeg J)).eval ((0 : ℕ) : K) = 0 := by
    rw [ShiftOperator.indicialPoly_def, eval_finsetSum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul]
    rcases eq_or_ne l 0 with rfl | hl
    · have hneg : ¬ (0 ≤ L.opDeg J + ((0 : ℕ) : ℤ)) := by simpa using hlt
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), zero_mul]
    · rw [Nat.cast_zero, descPochhammer_ne_zero_eval_zero K hl, mul_zero]
  exact hND.2.2 0 hzero

/-- Power-partibility of a shift operator $L$ of order $J$ with respect to $\gamma \in K$:
$L$ is nondegenerated, $\deg L \ge 0$, and $a_i(\gamma + k) = (-1)^{\deg L} a_{J-i}(\gamma - k - J)$
for all $0 \le i \le \lfloor J / 2 \rfloor$. -/
def ShiftOperator.IsPowerPartible {K : Type*} [CommRing K] (L : ShiftOperator K) (J : ℕ)
    (γ : K) : Prop :=
  L.IsNondegenerated J ∧ 0 ≤ L.opDeg J ∧ ∀ i ≤ J / 2,
    (L.coeffs i).comp (Polynomial.X + Polynomial.C γ) = ((-1 : K) ^ (L.opDeg J).toNat) •
      (L.coeffs (J - i)).comp (Polynomial.C (γ - (J : K)) - Polynomial.X)

/-- Definitional equality for `ShiftOperator.IsPowerPartible`. -/
theorem ShiftOperator.isPowerPartible_def {K : Type*} [CommRing K] (L : ShiftOperator K)
    (J : ℕ) (γ : K) :
    L.IsPowerPartible J γ = (L.IsNondegenerated J ∧ 0 ≤ L.opDeg J ∧ ∀ i ≤ J / 2,
      (L.coeffs i).comp (Polynomial.X + Polynomial.C γ) = ((-1 : K) ^ (L.opDeg J).toNat) •
        (L.coeffs (J - i)).comp (Polynomial.C (γ - (J : K)) - Polynomial.X)) := rfl

/-- Characterization of `ShiftOperator.IsPowerPartible`. -/
theorem ShiftOperator.isPowerPartible_iff {K : Type*} [CommRing K] (L : ShiftOperator K)
    (J : ℕ) (γ : K) :
    L.IsPowerPartible J γ ↔ (L.IsNondegenerated J ∧ 0 ≤ L.opDeg J ∧ ∀ i ≤ J / 2,
      (L.coeffs i).comp (Polynomial.X + Polynomial.C γ) = ((-1 : K) ^ (L.opDeg J).toNat) •
        (L.coeffs (J - i)).comp (Polynomial.C (γ - (J : K)) - Polynomial.X)) := Iff.rfl

private noncomputable def fwdDiff {K : Type*} [CommRing K] : K[X] →ₗ[K] K[X] where
  toFun p := p.comp (Polynomial.X + 1) - p
  map_add' p q := by rw [Polynomial.add_comp]; ring
  map_smul' c p := by rw [Polynomial.smul_comp, smul_sub, RingHom.id_apply]

private lemma fwdDiff_C_mul {K : Type*} [CommRing K] (c : K) (p : K[X]) :
    fwdDiff (Polynomial.C c * p) = Polynomial.C c * fwdDiff p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul]

private lemma comp_X_add_natCast {K : Type*} [CommRing K] (p : K[X]) (j : ℕ) :
    p.comp (Polynomial.X + (j : K[X])) =
      ∑ l ∈ Finset.range (j + 1), (j.choose l : K) • (fwdDiff^[l] p) := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hcomp : Polynomial.X + ((j + 1 : ℕ) : K[X]) =
        (Polynomial.X + 1).comp (Polynomial.X + (j : K[X])) := by simp [add_assoc]
    have hp : p.comp (Polynomial.X + 1) = p + fwdDiff p :=
      (add_sub_cancel p (p.comp (Polynomial.X + 1))).symm
    rw [hcomp, ← Polynomial.comp_assoc, hp, Polynomial.add_comp, ih p, ih (fwdDiff p),
      Finset.sum_range_succ', Finset.sum_range_succ]
    have hMid :
        (∑ l ∈ Finset.range j, (j.choose (l + 1) : K) • fwdDiff^[l + 1] p) +
          ∑ l ∈ Finset.range j, (j.choose l : K) • fwdDiff^[l] (fwdDiff p) =
        ∑ l ∈ Finset.range j, ((j + 1).choose (l + 1) : K) • fwdDiff^[l + 1] p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [← Function.iterate_succ_apply fwdDiff l p, ← add_smul, ← Nat.cast_add,
          add_comm (j.choose (l + 1)), Nat.choose_succ_succ]
    rw [Finset.sum_range_succ _ (j + 1), Finset.sum_range_succ' _ j]
    simp only [Function.iterate_zero, id_eq, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
      one_smul]
    simp_rw [Function.iterate_succ_apply] at hMid ⊢
    rw [← hMid]; abel

private lemma adjoint_eq_sum_bPoly {K : Type*} [CommRing K] (L : ShiftOperator K) (J : ℕ)
    (hSupp : ∀ i ∈ L.coeffs.support, i ≤ J) (x : K[X]) :
    L.adjoint x =
      ∑ l ∈ Finset.range (J + 1),
        L.bPoly J l * (fwdDiff^[l] x).comp (Polynomial.X - Polynomial.C (J : K)) := by
  rw [adjoint_eq_sum_range L J hSupp x, ← Finset.sum_range_reflect _ (J + 1)]
  have hTerm : ∀ j ∈ Finset.range (J + 1),
      ((L.coeffs (J + 1 - 1 - j)) * x).comp
          (Polynomial.X - Polynomial.C ((J + 1 - 1 - j : ℕ) : K)) =
        ∑ l ∈ Finset.range (J + 1),
          if l ≤ j then
            (j.choose l : K) •
              ((L.coeffs (J - j)).comp (Polynomial.X + Polynomial.C ((j : ℤ) - (J : ℤ) : K)) *
                (fwdDiff^[l] x).comp (Polynomial.X - Polynomial.C (J : K)))
          else 0 := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hSub : Polynomial.X - Polynomial.C ((J - j : ℕ) : K) =
        Polynomial.X + Polynomial.C ((j : ℤ) - (J : ℤ) : K) := by
      rw [Nat.cast_sub hjJ]; simp [sub_eq_add_neg, add_comm]
    have hShift : Polynomial.X + Polynomial.C ((j : ℤ) - (J : ℤ) : K) =
        (Polynomial.X + (j : K[X])).comp (Polynomial.X - Polynomial.C (J : K)) := by
      simp [sub_eq_add_neg, add_assoc, add_comm]
    rw [show J + 1 - 1 - j = J - j by omega, Polynomial.mul_comp, hSub]
    conv_lhs =>
      rhs; rw [hShift, ← Polynomial.comp_assoc, comp_X_add_natCast x j, Polynomial.sum_comp]
    rw [Finset.mul_sum,
      show Finset.range (j + 1) = (Finset.range (J + 1)).filter fun l ↦ l ≤ j from by
        ext l; simp only [Finset.mem_range, Finset.mem_filter]; omega,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp [Polynomial.smul_comp, mul_smul_comm]
  rw [Finset.sum_congr rfl hTerm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlJ : l ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [ShiftOperator.bPoly_def,
    show Finset.Icc l J = (Finset.range (J + 1)).filter fun j ↦ l ≤ j from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_filter]; omega,
    Finset.sum_filter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [smul_mul_assoc]

private lemma coeff_sum_smul_X_pow {K : Type*} [CommRing K] (N r : ℕ) (c : ℕ → K) :
    (∑ k ∈ Finset.range N, c k • Polynomial.X ^ k).coeff r = if r < N then c r else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < N
  · rw [Finset.sum_eq_single r (fun k _ hne ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), smul_zero])
      (fun h ↦ absurd (Finset.mem_range.mpr hr) h), AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by have := Finset.mem_range.mp hk; omega)),
        smul_zero]

private lemma coeff_fwdDiff_X_pow {K : Type*} [CommRing K] (n m : ℕ) :
    (fwdDiff (Polynomial.X ^ n : K[X])).coeff m = if m < n then (n.choose m : K) else 0 := by
  have hpow : fwdDiff (Polynomial.X ^ n : K[X]) =
      ∑ k ∈ Finset.range n, (n.choose k : K) • Polynomial.X ^ k := by
    change (Polynomial.X ^ n : K[X]).comp (Polynomial.X + 1) - Polynomial.X ^ n = _
    rw [Polynomial.X_pow_comp, add_pow]
    simp only [one_pow, mul_one, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
      add_sub_cancel_right]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm]
  rw [hpow, coeff_sum_smul_X_pow]

private lemma coeff_fwdDiff_of_natDegree_le {K : Type*} [CommRing K] {p : K[X]} {m : ℕ}
    (hp : p.natDegree ≤ m + 1) :
    (fwdDiff p).coeff m = (m + 1 : K) * p.coeff (m + 1) := by
  have hpSum : p = ∑ n ∈ Finset.range (m + 2), Polynomial.C (p.coeff n) * Polynomial.X ^ n := by
    conv_lhs => rw [Polynomial.as_sum_range' p (m + 2) (Nat.lt_succ_of_le hp)]
    exact Finset.sum_congr rfl fun n _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
  conv_lhs => rw [hpSum]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_range_succ]
  have hInit :
      (∑ n ∈ Finset.range (m + 1),
        (fwdDiff (Polynomial.C (p.coeff n) * Polynomial.X ^ n)).coeff m) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [fwdDiff_C_mul, Polynomial.coeff_C_mul, coeff_fwdDiff_X_pow n m,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by have := Finset.mem_range.mp hn; omega)),
        mul_zero]
  rw [hInit, zero_add, fwdDiff_C_mul, Polynomial.coeff_C_mul, coeff_fwdDiff_X_pow (m + 1) m,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self m) h), Nat.choose_succ_self_right,
    Nat.cast_add, Nat.cast_one, mul_comm]

private lemma natDegree_fwdDiff_le {K : Type*} [CommRing K] {p : K[X]} {m : ℕ}
    (hp : p.natDegree ≤ m + 1) : (fwdDiff p).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro r hr
  obtain ⟨k, rfl⟩ : ∃ k, r = m + 1 + k := ⟨r - (m + 1), by omega⟩
  rw [show m + 1 + k = (m + k) + 1 by omega, coeff_fwdDiff_of_natDegree_le (by omega),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma iterate_fwdDiff_eq_zero_of_lt {K : Type*} [CommRing K] :
    ∀ (l : ℕ) {x : K[X]}, x.natDegree < l → fwdDiff^[l] x = 0
  | 0, _, hx => by omega
  | l + 1, x, hx => by
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos x.natDegree with hx0 | hxpos
    · have hfx : fwdDiff x = 0 := by
        ext r; rw [coeff_fwdDiff_of_natDegree_le (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, Polynomial.coeff_zero]
      rw [hfx]; clear hx hx0 hfx
      induction l with
      | zero => rfl
      | succ l ih => rw [Function.iterate_succ_apply', ih, map_zero]
    · obtain ⟨m, hm⟩ : ∃ m, x.natDegree = m + 1 := ⟨x.natDegree - 1, by omega⟩
      exact iterate_fwdDiff_eq_zero_of_lt l
        ((natDegree_fwdDiff_le (le_of_eq hm)).trans_lt (by omega))

private lemma natDegree_iterate_fwdDiff_le {K : Type*} [CommRing K] (x : K[X]) :
    ∀ l : ℕ, l ≤ x.natDegree → (fwdDiff^[l] x).natDegree ≤ x.natDegree - l
  | 0, _ => by simp
  | l + 1, hl => by
    rw [Function.iterate_succ_apply']
    have ih := natDegree_iterate_fwdDiff_le x l (Nat.le_of_succ_le hl)
    rw [show x.natDegree - l = (x.natDegree - (l + 1)) + 1 by omega] at ih
    exact natDegree_fwdDiff_le ih

private lemma coeff_iterate_fwdDiff {K : Type*} [CommRing K] (x : K[X]) :
    ∀ l : ℕ, l ≤ x.natDegree →
      (fwdDiff^[l] x).coeff (x.natDegree - l) =
        (descPochhammer K l).eval (x.natDegree : K) * x.coeff x.natDegree
  | 0, _ => by simp
  | l + 1, hl => by
    rw [Function.iterate_succ_apply']
    have hl' : l ≤ x.natDegree := Nat.le_of_succ_le hl
    have hdeg := natDegree_iterate_fwdDiff_le x l hl'
    have hsub : x.natDegree - l = (x.natDegree - (l + 1)) + 1 := by omega
    have hcast : ((x.natDegree - (l + 1) : ℕ) : K) + 1 = (x.natDegree : K) - (l : K) := by
      rw [← Nat.cast_succ, show (x.natDegree - (l + 1)).succ = x.natDegree - l by omega,
        Nat.cast_sub hl']
    rw [hsub] at hdeg
    rw [coeff_fwdDiff_of_natDegree_le hdeg, ← hsub, coeff_iterate_fwdDiff x l hl',
      descPochhammer_succ_eval, hcast]
    ring

private lemma natDegree_comp_X_sub_natCast {K : Type*} [CommRing K] [IsDomain K]
    (p : K[X]) (J : ℕ) :
    (p.comp (Polynomial.X - Polynomial.C (J : K))).natDegree = p.natDegree := by
  rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C,
    mul_one]

private lemma coeff_comp_X_sub_natCast_of_le {K : Type*} [CommRing K] [IsDomain K]
    {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) (J : ℕ) :
    (p.comp (Polynomial.X - Polynomial.C (J : K))).coeff n = p.coeff n := by
  rcases lt_or_eq_of_le hp with hlt | rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_comp_X_sub_natCast p J).trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  · rw [sub_eq_add_neg, ← Polynomial.C_neg]
    have hq : (Polynomial.X + Polynomial.C (-(J : K))).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero
    conv_lhs => rw [← show p.natDegree * (Polynomial.X + Polynomial.C (-(J : K))).natDegree =
      p.natDegree by rw [Polynomial.natDegree_X_add_C, mul_one]]
    rw [Polynomial.coeff_comp_degree_mul_degree hq, Polynomial.leadingCoeff_X_add_C, one_pow,
      mul_one, Polynomial.coeff_natDegree]

private lemma coeff_mul_add_of_natDegree_le {K : Type*} [CommRing K] {p q : K[X]} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (m, n) ?_ (by simp)
  rintro ⟨a, b⟩ hab hne
  rw [Finset.mem_antidiagonal] at hab
  rcases lt_or_gt_of_ne (fun h ↦ hne (Prod.ext h (by omega))) with ham | hma
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega)), mul_zero]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hma), zero_mul]

private lemma natDegree_bPoly_le {K : Type*} [CommRing K] (L : ShiftOperator K) (J : ℕ)
    (hd : 0 ≤ L.opDeg J) {l : ℕ} (hl : l ≤ J) (hb : L.bPoly J l ≠ 0) :
    (L.bPoly J l).natDegree ≤ (L.opDeg J).toNat + l := by
  let f : ℕ → WithBot ℤ := fun r ↦ (L.bPoly J r).degree.map fun n : ℕ ↦ (n : ℤ) - (r : ℤ)
  have hle : f l ≤ (Finset.range (J + 1)).sup f :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  have hfl : f l = (((L.bPoly J l).natDegree : ℤ) - (l : ℤ) : ℤ) := by
    simp [f, Polynomial.degree_eq_natDegree hb]
  rw [hfl] at hle
  have hne : (Finset.range (J + 1)).sup f ≠ ⊥ := fun hbot ↦ by simp [hbot] at hle
  have hsup : (Finset.range (J + 1)).sup f = (L.opDeg J : ℤ) := by
    rw [ShiftOperator.opDeg_def]
    cases hM : (Finset.range (J + 1)).sup f with
    | bot => exact absurd hM hne
    | coe a => rfl
  rw [hsup, WithBot.coe_le_coe] at hle; omega

private lemma coeff_adjoint_natDegree_add {K : Type*} [CommRing K] [IsDomain K]
    (L : ShiftOperator K) (J : ℕ) (hND : L.IsNondegenerated J) (x : K[X]) :
    (L.adjoint x).coeff ((L.opDeg J).toNat + x.natDegree) =
      (L.indicialPoly J (L.opDeg J)).eval (x.natDegree : K) * x.coeff x.natDegree := by
  have hd : 0 ≤ L.opDeg J := hND.opDeg_nonneg
  set d₀ : ℕ := (L.opDeg J).toNat
  rw [adjoint_eq_sum_bPoly L J hND.1 x, Polynomial.finsetSum_coeff,
    ShiftOperator.indicialPoly_def, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hnonneg : 0 ≤ L.opDeg J + (l : ℤ) := by omega
  have htoNat : (L.opDeg J + (l : ℤ)).toNat = d₀ + l := by omega
  simp only [hnonneg, ↓reduceIte, htoNat, Polynomial.eval_smul, smul_eq_mul]
  rcases lt_or_ge x.natDegree l with hlt | hle
  · rw [iterate_fwdDiff_eq_zero_of_lt l hlt, Polynomial.zero_comp, mul_zero,
      Polynomial.coeff_zero, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul]
  · rcases eq_or_ne (L.bPoly J l) 0 with hb0 | hbne
    · simp [hb0]
    · have h1 := natDegree_bPoly_le L J hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hbne
      have h2 := (natDegree_comp_X_sub_natCast (fwdDiff^[l] x) J).le.trans
        (natDegree_iterate_fwdDiff_le x l hle)
      rw [← show (d₀ + l) + (x.natDegree - l) = d₀ + x.natDegree by omega,
        coeff_mul_add_of_natDegree_le h1 h2,
        coeff_comp_X_sub_natCast_of_le (natDegree_iterate_fwdDiff_le x l hle) J,
        coeff_iterate_fwdDiff x l hle, mul_assoc]

/-- Nonvanishing of the formal adjoint of a nondegenerated shift operator on nonzero
polynomials. -/
theorem ShiftOperator.adjoint_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    (L : ShiftOperator K) (J : ℕ) (hND : L.IsNondegenerated J) {x : K[X]} (hx : x ≠ 0) :
    L.adjoint x ≠ 0 := by
  intro h0
  have hNe := mul_ne_zero (hND.2.2 x.natDegree) (Polynomial.leadingCoeff_ne_zero.mpr hx)
  rw [← Polynomial.coeff_natDegree, ← coeff_adjoint_natDegree_add L J hND x, h0,
    Polynomial.coeff_zero] at hNe
  exact hNe rfl

/-- Degree formula for the formal adjoint of a nondegenerated shift operator: for any nonzero
polynomial $x \in K[X]$, $\deg(L^{\ast} x) = \deg L + \deg x$. -/
theorem ShiftOperator.natDegree_adjoint_eq {K : Type*} [CommRing K] [IsDomain K]
    (L : ShiftOperator K) (J : ℕ) (hND : L.IsNondegenerated J) {x : K[X]} (hx : x ≠ 0) :
    (L.adjoint x).natDegree = (L.opDeg J).toNat + x.natDegree := by
  have hd : 0 ≤ L.opDeg J := hND.opDeg_nonneg
  set d₀ : ℕ := (L.opDeg J).toNat
  have hUpper : (L.adjoint x).natDegree ≤ d₀ + x.natDegree := by
    rw [adjoint_eq_sum_bPoly L J hND.1 x, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro r hr; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun l hl ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rcases lt_or_ge x.natDegree l with hlt | hle
    · rw [iterate_fwdDiff_eq_zero_of_lt l hlt, Polynomial.zero_comp, mul_zero,
        Polynomial.natDegree_zero]; omega
    · rcases eq_or_ne (L.bPoly J l) 0 with hb0 | hbne
      · rw [hb0, zero_mul, Polynomial.natDegree_zero]; omega
      · have h1 := natDegree_bPoly_le L J hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hbne
        have h2 := (natDegree_comp_X_sub_natCast (fwdDiff^[l] x) J).le.trans
          (natDegree_iterate_fwdDiff_le x l hle)
        exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
  have hNeZero : (L.adjoint x).coeff (d₀ + x.natDegree) ≠ 0 := by
    rw [coeff_adjoint_natDegree_add L J hND x]
    exact mul_ne_zero (hND.2.2 x.natDegree) (Polynomial.leadingCoeff_ne_zero.mpr hx)
  exact le_antisymm hUpper (Polynomial.le_natDegree_of_ne_zero hNeZero)

private lemma coeff_comp_neg_X {K : Type*} [CommRing K] (q : K[X]) (r : ℕ) :
    (q.comp (-Polynomial.X)).coeff r = (-1 : K) ^ r * q.coeff r := by
  have hq : q = ∑ k ∈ Finset.range (q.natDegree + 1),
      Polynomial.C (q.coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' q (q.natDegree + 1) (Nat.lt_succ_self _)]
    exact Finset.sum_congr rfl fun k _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
  have hsum : (∑ x ∈ Finset.range (q.natDegree + 1),
      (Polynomial.C (q.coeff x) * Polynomial.X ^ x).comp (-Polynomial.X)) =
      ∑ k ∈ Finset.range (q.natDegree + 1), ((-1 : K) ^ k * q.coeff k) • Polynomial.X ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
        show -Polynomial.X = Polynomial.C (-1 : K) * Polynomial.X by simp, mul_pow,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.smul_eq_C_mul,
        mul_comm (q.coeff k)]
  conv_lhs => rw [hq, Polynomial.sum_comp, hsum, coeff_sum_smul_X_pow]
  by_cases hr : r < q.natDegree + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma coeff_eq_zero_of_comp_neg_X {K : Type*} [Field K] [CharZero K] {q : K[X]}
    {m r : ℕ} (hq : q.comp (-Polynomial.X) = (-1 : K) ^ m • q) (hpar : ¬ r ≡ m [MOD 2]) :
    q.coeff r = 0 := by
  have h := congr_arg (fun p : K[X] ↦ p.coeff r) hq
  rw [coeff_comp_neg_X, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h
  have hpow : ∀ n : ℕ, (-1 : K) ^ n = (-1 : K) ^ (n % 2) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow r, hpow m] at h
  have h2 : (2 : K) * q.coeff r = 0 := by
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1 <;>
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · exact absurd (hr0.trans hm0.symm) hpar
    · rw [hr0, hm1] at h; linear_combination h
    · rw [hr1, hm0] at h; linear_combination -h
    · exact absurd (hr1.trans hm1.symm) hpar
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma comp_X_add_C_sub_X_add_C {K : Type*} [CommRing K] (a b : K) :
    (Polynomial.X + Polynomial.C a).comp (Polynomial.X - Polynomial.C b) =
      Polynomial.X + Polynomial.C (a - b) := by
  simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]; abel

private lemma comp_X_sub_C_X_add_C {K : Type*} [CommRing K] (a b : K) :
    (Polynomial.X - Polynomial.C a).comp (Polynomial.X + Polynomial.C b) =
      Polynomial.X + Polynomial.C (b - a) := by
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]; abel

private lemma comp_C_sub_X_sub_X_add_C {K : Type*} [CommRing K] (a b : K) :
    (Polynomial.C a - Polynomial.X).comp (Polynomial.X - Polynomial.C b) =
      Polynomial.C (a + b) - Polynomial.X := by
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_add]; abel

private lemma powerPartible_symm_all {K : Type*} [CommRing K] {L : ShiftOperator K} {J : ℕ}
    {γ : K} (hPP : L.IsPowerPartible J γ) {i : ℕ} (hi : i ≤ J) :
    (L.coeffs i).comp (Polynomial.X + Polynomial.C γ) =
      ((-1 : K) ^ (L.opDeg J).toNat) •
        (L.coeffs (J - i)).comp (Polynomial.C (γ - (J : K)) - Polynomial.X) := by
  rcases le_or_gt i (J / 2) with hle | hgt
  · exact hPP.2.2 i hle
  · have h := hPP.2.2 (J - i) (by omega); rw [Nat.sub_sub_self hi] at h
    have hcomp := congr_arg (fun p : K[X] ↦ p.comp (-Polynomial.X - Polynomial.C (J : K))) h
    have h1 : (Polynomial.X + Polynomial.C γ).comp (-Polynomial.X - Polynomial.C (J : K)) =
        Polynomial.C (γ - (J : K)) - Polynomial.X := by
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]; abel
    have h2 : (Polynomial.C (γ - (J : K)) - Polynomial.X).comp
        (-Polynomial.X - Polynomial.C (J : K)) = Polynomial.X + Polynomial.C γ := by
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]; abel
    rw [Polynomial.comp_assoc, h1, Polynomial.smul_comp, Polynomial.comp_assoc, h2] at hcomp
    have h3 := congr_arg (fun p : K[X] ↦ (-1 : K) ^ (L.opDeg J).toNat • p) hcomp
    rw [← mul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h3
    exact h3.symm

private lemma adjoint_shifted_pow_comp_neg_X {K : Type*} [Field K] [CharZero K]
    {L : ShiftOperator K} {J : ℕ} {γ : K} (hPP : L.IsPowerPartible J γ) (s : ℕ) :
    let β : K := γ - (J : K) / 2
    let x : K[X] := (Polynomial.X - Polynomial.C β) ^ s
    ((L.adjoint x).comp (Polynomial.X + Polynomial.C γ)).comp (-Polynomial.X) =
      (-1 : K) ^ ((L.opDeg J).toNat + s) •
        ((L.adjoint x).comp (Polynomial.X + Polynomial.C γ)) := by
  intro β x
  rw [adjoint_eq_sum_range L J hPP.1.1 x, Polynomial.sum_comp, Polynomial.sum_comp,
    Finset.smul_sum, ← Finset.sum_range_reflect _ (J + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiJ : i ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show J + 1 - 1 - i = J - i by omega]
  have hArgL : (Polynomial.X - Polynomial.C ((J - i : ℕ) : K)).comp
      ((Polynomial.X + Polynomial.C γ).comp (-Polynomial.X)) =
      Polynomial.C (γ - (J : K) + (i : K)) - Polynomial.X := by
    rw [Nat.cast_sub hiJ]; simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, Polynomial.C_sub, Polynomial.C_add]; abel
  rw [Polynomial.comp_assoc, Polynomial.comp_assoc, hArgL, Polynomial.comp_assoc,
    comp_X_sub_C_X_add_C, Polynomial.mul_comp, Polynomial.mul_comp]
  have hCoeff : (L.coeffs (J - i)).comp (Polynomial.C (γ - (J : K) + (i : K)) - Polynomial.X) =
      (-1 : K) ^ (L.opDeg J).toNat •
        (L.coeffs i).comp (Polynomial.X + Polynomial.C (γ - (i : K))) := by
    have hSym := congr_arg (fun p : K[X] ↦ p.comp (Polynomial.X - Polynomial.C (i : K)))
      (powerPartible_symm_all hPP hiJ)
    rw [Polynomial.comp_assoc, comp_X_add_C_sub_X_add_C, Polynomial.smul_comp,
      Polynomial.comp_assoc, comp_C_sub_X_sub_X_add_C] at hSym
    have hMul := congr_arg (fun p : K[X] ↦ (-1 : K) ^ (L.opDeg J).toNat • p) hSym
    rw [← mul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at hMul
    exact hMul.symm
  have hPoly : x.comp (Polynomial.C (γ - (J : K) + (i : K)) - Polynomial.X) =
      (-1 : K) ^ s • x.comp (Polynomial.X + Polynomial.C (γ - (i : K))) := by
    simp only [x, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hC : Polynomial.C (γ - (J : K) + (i : K)) - Polynomial.C (γ - (J : K) / 2) =
        -(Polynomial.C (γ - (i : K)) - Polynomial.C (γ - (J : K) / 2)) := by
      rw [← Polynomial.C_sub, ← Polynomial.C_sub, show γ - (J : K) + (i : K) - (γ - (J : K) / 2) =
        -((γ - (i : K)) - (γ - (J : K) / 2)) by field_simp; ring, Polynomial.C_neg]
    have hNeg : Polynomial.C (γ - (J : K) + (i : K)) - Polynomial.X - Polynomial.C β =
        -(Polynomial.X + Polynomial.C (γ - (i : K)) - Polynomial.C β) := by
      dsimp only [β]; linear_combination hC
    rw [hNeg, neg_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow,
      ← Polynomial.smul_eq_C_mul]
  rw [hCoeff, hPoly, smul_mul_assoc, mul_smul_comm, ← mul_smul, ← pow_add]

private lemma powerPartible_reduction_aux {K : Type*} [Field K] [CharZero K]
    (L : ShiftOperator K) (J : ℕ) (γ : K) (hPP : L.IsPowerPartible J γ) :
    ∀ m : ℕ,
      Submodule.Quotient.mk (p := L.differenceSpace) ((Polynomial.X - Polynomial.C γ) ^ m) ∈
        Submodule.span K
          { q : K[X] ⧸ L.differenceSpace |
            ∃ i : ℕ, i ≡ m [MOD 2] ∧ (i : ℤ) < L.opDeg J ∧
              q = Submodule.Quotient.mk ((Polynomial.X - Polynomial.C γ) ^ i) } := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    set d : ℕ := (L.opDeg J).toNat
    have hd : (d : ℤ) = L.opDeg J := Int.toNat_of_nonneg hPP.2.1
    rcases lt_or_ge m d with hlt | hge
    · exact Submodule.subset_span ⟨m, Nat.ModEq.refl m, by omega, rfl⟩
    · set s : ℕ := m - d; have hds : d + s = m := by omega
      set β : K := γ - (J : K) / 2; set x : K[X] := (Polynomial.X - Polynomial.C β) ^ s
      have hx_ne : x ≠ 0 := pow_ne_zero s (Polynomial.X_sub_C_ne_zero β)
      have hx_deg : x.natDegree = s := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      set q : K[X] := (L.adjoint x).comp (Polynomial.X + Polynomial.C γ)
      have hq_deg : q.natDegree = m := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one,
          L.natDegree_adjoint_eq J hPP.1 hx_ne, hx_deg, hds]
      have hq_cancel : q.comp (Polynomial.X - Polynomial.C γ) = L.adjoint x := by
        dsimp only [q]; rw [Polynomial.comp_assoc, comp_X_add_C_sub_X_add_C, sub_self,
          Polynomial.C_0, add_zero, Polynomial.comp_X]
      have hc_ne : q.coeff m ≠ 0 := by
        rw [← hq_deg]; refine Polynomial.leadingCoeff_ne_zero.mpr fun hq0 ↦
          L.adjoint_ne_zero J hPP.1 hx_ne (by
            have h0 := congr_arg (fun p : K[X] ↦ p.comp (Polynomial.X - Polynomial.C γ)) hq0
            rwa [hq_cancel, Polynomial.zero_comp] at h0)
      have hq_sym : q.comp (-Polynomial.X) = (-1 : K) ^ m • q := by
        have h := adjoint_shifted_pow_comp_neg_X hPP s
        rwa [show (L.opDeg J).toNat + s = m from hds] at h
      have hadj_decomp : L.adjoint x = q.coeff m • (Polynomial.X - Polynomial.C γ) ^ m +
          ∑ r ∈ (Finset.range m).filter (fun r ↦ r ≡ m [MOD 2]),
            q.coeff r • (Polynomial.X - Polynomial.C γ) ^ r := by
        have hsum : q = ∑ r ∈ Finset.range (m + 1), q.coeff r • Polynomial.X ^ r := by
          conv_lhs => rw [Polynomial.as_sum_range' q (m + 1) (hq_deg ▸ Nat.lt_succ_self m)]
          exact Finset.sum_congr rfl fun r _ ↦
            (Polynomial.C_mul_X_pow_eq_monomial (a := q.coeff r) (n := r)).symm.trans
              (Polynomial.smul_eq_C_mul (q.coeff r) (p := Polynomial.X ^ r)).symm
        have hdecomp : q = q.coeff m • Polynomial.X ^ m +
            ∑ r ∈ (Finset.range m).filter (fun r ↦ r ≡ m [MOD 2]),
              q.coeff r • Polynomial.X ^ r := by
          conv_lhs => rw [hsum]
          rw [Finset.sum_range_succ, add_comm]; congr 1
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun r ↦ r ≡ m [MOD 2])
            (fun r : ℕ ↦ (q.coeff r • Polynomial.X ^ r : K[X]))]
          have hZero : (∑ r ∈ (Finset.range m).filter (fun r ↦ ¬ r ≡ m [MOD 2]),
              q.coeff r • Polynomial.X ^ r) = 0 := Finset.sum_eq_zero fun r hr ↦ by
            rw [coeff_eq_zero_of_comp_neg_X hq_sym (Finset.mem_filter.mp hr).2,
              zero_smul K (Polynomial.X ^ r : K[X])]
          rw [hZero, add_zero]
        have hcomp := congr_arg (fun p : K[X] ↦ p.comp (Polynomial.X - Polynomial.C γ)) hdecomp
        rw [hq_cancel, Polynomial.add_comp, Polynomial.sum_comp] at hcomp
        simpa [Polynomial.smul_comp, Polynomial.X_pow_comp] using hcomp
      have hmk_zero : L.differenceSpace.mkQ (L.adjoint x) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact LinearMap.mem_range_self _ _
      rw [hadj_decomp, map_add, map_smul, map_sum] at hmk_zero; simp_rw [map_smul] at hmk_zero
      have hmk_eq : L.differenceSpace.mkQ ((Polynomial.X - Polynomial.C γ) ^ m) =
          ∑ r ∈ (Finset.range m).filter (fun r ↦ r ≡ m [MOD 2]),
            (-(q.coeff m)⁻¹ * q.coeff r) •
              L.differenceSpace.mkQ ((Polynomial.X - Polynomial.C γ) ^ r) := by
        have h2 := congr_arg (fun v : K[X] ⧸ L.differenceSpace ↦ (q.coeff m)⁻¹ • v)
          (eq_neg_of_add_eq_zero_left hmk_zero)
        rw [← mul_smul, inv_mul_cancel₀ hc_ne, one_smul, smul_neg, Finset.smul_sum,
          ← Finset.sum_neg_distrib] at h2
        rw [h2]; exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_smul, ← neg_smul, neg_mul]
      simp only [Submodule.mkQ_apply] at hmk_eq; rw [hmk_eq]
      refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨hrm, hpar⟩ := Finset.mem_filter.mp hr
      have ihr := ih r (Finset.mem_range.mp hrm)
      have hSpanEq :
          { q : K[X] ⧸ L.differenceSpace | ∃ i : ℕ, i ≡ r [MOD 2] ∧ (i : ℤ) < L.opDeg J ∧
              q = Submodule.Quotient.mk ((Polynomial.X - Polynomial.C γ) ^ i) } =
          { q : K[X] ⧸ L.differenceSpace | ∃ i : ℕ, i ≡ m [MOD 2] ∧ (i : ℤ) < L.opDeg J ∧
              q = Submodule.Quotient.mk ((Polynomial.X - Polynomial.C γ) ^ i) } := by
        ext v; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨i, hir, hid, h⟩ ↦ ⟨i, hir.trans hpar, hid, h⟩,
          fun ⟨i, him, hid, h⟩ ↦ ⟨i, him.trans hpar.symm, hid, h⟩⟩
      rwa [hSpanEq] at ihr

/-- Power-partible reduction theorem: if $L$ is power-partible with respect to $\gamma$ over a
field $K$ of characteristic $0$, then for every positive integer $m$, the coset of $(X - \gamma)^m$
modulo $S_L$ lies in the $K$-linear span of the cosets of $(X - \gamma)^i$ with $i \equiv m \pmod 2$
and $0 \le i < \deg L$. -/
theorem ShiftOperator.powerPartible_reduction {K : Type*} [Field K] [CharZero K]
    (L : ShiftOperator K) (J : ℕ) (γ : K) (hPP : L.IsPowerPartible J γ)
    (m : ℕ) (hm : 1 ≤ m) :
    Submodule.Quotient.mk (p := L.differenceSpace) ((Polynomial.X - Polynomial.C γ) ^ m) ∈
      Submodule.span K
        { q : K[X] ⧸ L.differenceSpace |
          ∃ i : ℕ, i ≡ m [MOD 2] ∧ (i : ℤ) < L.opDeg J ∧
            q = Submodule.Quotient.mk ((Polynomial.X - Polynomial.C γ) ^ i) } := by
  cases m with
  | zero => exact absurd hm (by omega)
  | succ n => exact powerPartible_reduction_aux L J γ hPP (n + 1)

end Papers.arxiv_2505_05728
