module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin R. Putland, "Generalized Gregorian
   quadrature, including end-corrected weights for the midpoint rule", arXiv:2512.15806 (v1),
   https://arxiv.org/abs/2512.15806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.EulerMaclaurin
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.PowerSeries.Log
public import Papers.arxiv_2512_15806.Defs

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Bernoulli

/-!
# Existence via Euler–Maclaurin and Generating-Function Derivations (§2–§3)

Formalization of Sections 2 and 3 of Putland (`arXiv:2512.15806v1`,
`midpoint.tex`):

1. **§2 Existence via Euler–Maclaurin (`midpoint.tex:161–246`)**: interval splitting (`e-split`),
   Taylor expansions of left/right tail integrals (`e-alpha`, `e-beta`, with the missing minus sign
   repaired in `e-alpha` and an explicit counterexample), polynomial Euler–Maclaurin (`e-eulermac`),
   and existence of `n`- and `h`-independent endpoint weights via Lagrange basis derivatives.
2. **§3 Exponential test function & series (`midpoint.tex:269–489`)**: iterated forward
   differences of `t ↦ exp (-s * t / h)`, geometric sums for `Re(s) > 0`, improper tail integral
   limits, formal `PowerSeries ℝ` characterization (`e-xser`, `e-bk`), and analytic `O(x^{m+2})` /
   `O(s^{m+1})` asymptotics (`e-s`, `e-x`).
3. **Gregory bridge**: agreement of `gregorianWeight 0 0` and `gregorianQuad 0 0` with
   `Quadrature.gregoryEndWeight` and `Quadrature.gregoryUnitRule`.

## Formalization Notes

* `midpoint.tex`, eq. (4) (`\label{e-alpha}`, lines 176–180): the
  printed RHS `h * ∑_{k=0}^m ((-α)^{k+1}/(k+1)!) h^k f^{(k)}(0)` omits an overall `-` sign from
  the lower limit `t = -α h` (`α = 1, h = 1, m = 0, f = 1` gives `1 ≠ -1`, proved in
  `integral_left_tail_poly_source_eq_four_counterexample`). `integral_left_tail_poly` uses `-h`.
-/

public section

namespace Papers.arxiv_2512_15806

open scoped Polynomial Topology

/-! ### Section 2: Existence via Euler–Maclaurin -/

private theorem poly_continuous (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private theorem poly_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simpa using hp.add hq
  | monomial d _ => simpa using contDiff_const.mul (contDiff_id.pow d)

private theorem iteratedDeriv_poly_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ p.eval t) x = (Polynomial.derivative^[k] p).eval x := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hd : deriv (fun t : ℝ ↦ p.eval t) = fun t ↦ p.derivative.eval t := funext fun t ↦ p.deriv
    rw [iteratedDeriv_succ', hd, ih p.derivative, Function.iterate_succ_apply]

private theorem iteratedDeriv_poly_comp_affine (p : ℝ[X]) (c a : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ p.eval (c + a * u)) x =
      a ^ k * iteratedDeriv k (fun t : ℝ ↦ p.eval t) (c + a * x) := by
  let q : ℝ[X] := p.comp (Polynomial.X + Polynomial.C c)
  rw [show (fun u : ℝ ↦ p.eval (c + a * u)) = (fun t ↦ q.eval (a * t)) from
      funext fun u ↦ by simp [q, Polynomial.eval_comp, add_comm],
    congrFun (iteratedDeriv_comp_const_mul (poly_contDiff q k) a) x,
    show (fun t : ℝ ↦ q.eval t) = (fun t : ℝ ↦ p.eval (t + c)) from
      funext fun t ↦ by simp [q, Polynomial.eval_comp],
    congrFun (iteratedDeriv_comp_add_const k (fun t ↦ p.eval t) c) (a * x), add_comm (a * x) c]

/-- **Interval splitting (eq. (3) `e-split`)**: for any continuous `f`, the integral over
`[-α * h, (n + β) * h]` splits at `0` and `n * h`. -/
theorem integral_split_endpoints (α β : ℝ) (n : ℕ) (h : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t in (-α * h)..(((n : ℝ) + β) * h), f t =
      (∫ t in (-α * h)..0, f t) + (∫ t in 0..((n : ℝ) * h), f t) +
        ∫ t in ((n : ℝ) * h)..(((n : ℝ) + β) * h), f t := by
  linarith [intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-α * h) 0)
      (hf.intervalIntegrable 0 ((n : ℝ) * h)),
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (-α * h) ((n : ℝ) * h))
      (hf.intervalIntegrable ((n : ℝ) * h) (((n : ℝ) + β) * h))]

private theorem integral_tail_poly_shift (c δ h : ℝ) {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    ∫ t in c..(c + δ * h), p.eval t =
      h * ∑ k ∈ Finset.range (m + 1), (δ ^ (k + 1) / ((k + 1).factorial : ℝ)) * h ^ k *
        iteratedDeriv k (fun t ↦ p.eval t) c := by
  let q : ℝ[X] := Polynomial.taylor c p
  have hq_deg : q.natDegree ≤ m := by simpa [q, Polynomial.natDegree_taylor] using hp
  have hshift : ∫ t in c..(c + δ * h), p.eval t = ∫ u in (0 : ℝ)..(δ * h), q.eval u := by
    have hs := intervalIntegral.integral_comp_add_right (fun t ↦ p.eval t) c (a := 0) (b := δ * h)
    simpa [q, Polynomial.taylor_eval, zero_add, add_comm c (δ * h)] using hs.symm
  have hq_coeff : ∀ k : ℕ,
      q.coeff k = iteratedDeriv k (fun t ↦ p.eval t) c / (k.factorial : ℝ) := fun k ↦ by
    have hfac := congrArg (fun f ↦ (f p).eval c) (Polynomial.factorial_smul_hasseDeriv (R := ℝ) k)
    change (k.factorial • Polynomial.hasseDeriv k p).eval c =
      (Polynomial.derivative^[k] p).eval c at hfac
    rw [Polynomial.eval_smul, nsmul_eq_mul] at hfac
    rw [Polynomial.taylor_coeff c p k, iteratedDeriv_poly_eval]
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (by simpa [mul_comm] using hfac)
  rw [hshift]; simp_rw [fun u : ℝ ↦ q.eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg) u]
  rw [intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) fun k _ ↦
    ((by fun_prop : Continuous fun u : ℝ ↦ q.coeff k * u ^ k).intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, hq_coeff k, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hk1]; rw [mul_pow, pow_succ]; ring

/-- **Repaired left-tail polynomial expansion (eq. (4) `e-alpha`)**: for `p` of degree `≤ m`,
`∫ t in (-α * h)..0, p.eval t = -h * ∑ k ≤ m, ((-α)^(k+1) / (k+1)!) * h^k * p^(k)(0)`. -/
theorem integral_left_tail_poly (α h : ℝ) {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    ∫ t in (-α * h)..0, p.eval t = -h * ∑ k ∈ Finset.range (m + 1),
      ((-α) ^ (k + 1) / ((k + 1).factorial : ℝ)) * h ^ k *
        iteratedDeriv k (fun t ↦ p.eval t) 0 := by
  have h0 := integral_tail_poly_shift 0 (-α) h hp
  rw [zero_add] at h0; rw [intervalIntegral.integral_symm 0 (-α * h), h0]; ring

/-- **Counterexample to printed eq. (4) (`midpoint.tex:179`)**: with `α = 1`, `h = 1`,
`m = 0`, `p = 1`, the integral is `+1` whereas the printed right-hand side without `-` is `-1`. -/
theorem integral_left_tail_poly_source_eq_four_counterexample :
    ∫ t in (-(1 : ℝ) * 1)..0, (1 : ℝ[X]).eval t ≠
      1 * ∑ k ∈ Finset.range (0 + 1),
        ((-(1 : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ k *
          iteratedDeriv k (fun t ↦ (1 : ℝ[X]).eval t) 0 := by
  norm_num [Finset.sum_range_one, iteratedDeriv_zero]

/-- **Right-tail polynomial expansion (eq. (5) `e-beta`)**: for `p` of degree `≤ m`,
`∫ t in (n*h)..((n+β)*h), p.eval t = h * ∑ k ≤ m, (β^(k+1) / (k+1)!) * h^k * p^(k)(n*h)`. -/
theorem integral_right_tail_poly (β : ℝ) (n : ℕ) (h : ℝ) {m : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ m) :
    ∫ t in ((n : ℝ) * h)..(((n : ℝ) + β) * h), p.eval t = h * ∑ k ∈ Finset.range (m + 1),
      (β ^ (k + 1) / ((k + 1).factorial : ℝ)) * h ^ k *
        iteratedDeriv k (fun t ↦ p.eval t) ((n : ℝ) * h) := by
  simpa [add_mul] using integral_tail_poly_shift ((n : ℝ) * h) β h hp

/-- Euler–Maclaurin coefficient `a_k = (-1)^(k+1) * B_{k+1} / (k+1)!` for eq. (6) (`e-eulermac`). -/
@[expose] noncomputable def eulerMaclaurinCoeff (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * _root_.bernoulli (k + 1) / ((k + 1).factorial : ℝ)

/-- Definitional unfolding of `eulerMaclaurinCoeff`. -/
theorem eulerMaclaurinCoeff_def (k : ℕ) : eulerMaclaurinCoeff k =
    (-1 : ℝ) ^ (k + 1) * _root_.bernoulli (k + 1) / ((k + 1).factorial : ℝ) := rfl

/-- Positive even-indexed Euler–Maclaurin coefficients `a_k` (`k ≥ 1`, `Even k`) vanish. -/
theorem eulerMaclaurinCoeff_even_eq_zero {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    eulerMaclaurinCoeff k = 0 := by
  simp [eulerMaclaurinCoeff_def, bernoulli_eq_zero_of_odd heven.add_one (by omega : 1 < k + 1)]

private theorem natDegree_comp_affine_le (p : ℝ[X]) (c a : ℝ) :
    (p.comp (Polynomial.C c + Polynomial.C a * Polynomial.X)).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _
    ((Polynomial.natDegree_add_le _ _).trans (max_le
      (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)))).trans
    (by rw [mul_one]))

/-- **Polynomial Euler–Maclaurin identity on `[0, nh]` (eq. (6) `e-eulermac`)**: exact terminating
expansion for any polynomial `p` of degree `≤ m`. -/
theorem integral_grid_eulerMaclaurin_poly (n m : ℕ) (h : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    ∫ t in 0..((n : ℝ) * h), p.eval t =
      h * (∑ i ∈ Finset.range (n + 1), p.eval ((i : ℝ) * h)) -
        h * (p.eval 0 / 2 + p.eval ((n : ℝ) * h) / 2) +
        h * ∑ k ∈ Finset.Icc 1 m, eulerMaclaurinCoeff k * h ^ k *
          (iteratedDeriv k (fun t ↦ p.eval t) 0 -
            iteratedDeriv k (fun t ↦ p.eval t) ((n : ℝ) * h)) := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  rcases eq_or_ne h 0 with rfl | hh0; · simp
  let q : ℝ[X] := p.comp (Polynomial.C 0 + Polynomial.C h * Polynomial.X)
  have hq_eval : ∀ x : ℝ, q.eval x = p.eval (x * h) := fun x ↦ by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, zero_add, mul_comm h x]
  have hq_deg : q.natDegree ≤ m := (natDegree_comp_affine_le p 0 h).trans hp
  have hem := Asymptotics.trapezoidal_euler_maclaurin_iteratedDeriv (m := m + 1)
    (Nat.succ_pos m) (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn0)) (poly_contDiff q ↑(m + 1))
  have hrem : (∫ x in ((0 : ℤ) : ℝ)..((n : ℤ) : ℝ), Asymptotics.periodicBernoulli (m + 1) x *
      iteratedDeriv (m + 1) (fun u ↦ q.eval u) x) = 0 := by
    simp_rw [fun x : ℝ ↦ show iteratedDeriv (m + 1) (fun u ↦ q.eval u) x = 0 from by
      rw [iteratedDeriv_poly_eval, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hq_deg),
        Polynomial.eval_zero], mul_zero]
    exact intervalIntegral.integral_zero
  have htrap : (q.eval ((0 : ℤ) : ℝ) + q.eval ((n : ℤ) : ℝ)) / 2 +
      ∑ i ∈ Finset.Ioo (0 : ℤ) (n : ℤ), q.eval (i : ℝ) =
      (∑ i ∈ Finset.range (n + 1), p.eval ((i : ℝ) * h)) -
        (p.eval 0 / 2 + p.eval ((n : ℝ) * h) / 2) := by
    rw [show Finset.Ioo (0 : ℤ) (n : ℤ) =
        (Finset.Ioo 0 n).map ⟨Nat.cast, Nat.cast_injective⟩ from by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨k, hk, hkx⟩ ↦ by omega⟩, Finset.sum_map, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n),
      Finset.sum_Ico_succ_top (Nat.pos_of_ne_zero hn0),
      show Finset.Ico 1 n = Finset.Ioo 0 n from by
        ext i; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega]
    simp only [Function.Embedding.coeFn_mk, Int.cast_zero, Int.cast_natCast, Nat.cast_zero,
      zero_mul, hq_eval]; ring
  have hint_scale : ∫ x in ((0 : ℤ) : ℝ)..((n : ℤ) : ℝ), q.eval x =
      h⁻¹ * ∫ t in 0..((n : ℝ) * h), p.eval t := by
    have hs := intervalIntegral.integral_comp_mul_right (fun t ↦ p.eval t) hh0
      (a := (0 : ℝ)) (b := (n : ℝ))
    simp only [zero_mul, smul_eq_mul, Int.cast_zero, Int.cast_natCast] at hs ⊢
    rw [show (fun x ↦ q.eval x) = (fun x ↦ p.eval (x * h)) from funext hq_eval, hs]
  have hsum_em : ∑ r ∈ Finset.Icc 2 (m + 1),
      ((-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)) *
        (iteratedDeriv (r - 1) (fun u ↦ q.eval u) ((n : ℤ) : ℝ) -
          iteratedDeriv (r - 1) (fun u ↦ q.eval u) ((0 : ℤ) : ℝ)) =
      -∑ k ∈ Finset.Icc 1 m, eulerMaclaurinCoeff k * h ^ k *
        (iteratedDeriv k (fun t ↦ p.eval t) 0 -
          iteratedDeriv k (fun t ↦ p.eval t) ((n : ℝ) * h)) := by
    rw [show Finset.Icc 2 (m + 1) = (Finset.Icc 1 m).map ⟨Nat.succ, Nat.succ_injective⟩ from by
      ext r; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - 1, ⟨by omega, by omega⟩, by omega⟩,
        fun ⟨k, hk, hkr⟩ ↦ by omega⟩, Finset.sum_map, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel,
      Int.cast_natCast, Int.cast_zero, eulerMaclaurinCoeff_def]
    rw [show (fun u : ℝ ↦ q.eval u) = (fun u : ℝ ↦ p.eval (0 + h * u)) from
        funext fun u ↦ by rw [hq_eval, zero_add, mul_comm],
      iteratedDeriv_poly_comp_affine, iteratedDeriv_poly_comp_affine, mul_zero, zero_add,
      mul_comm h (n : ℝ)]; ring
  rw [htrap, hint_scale, hrem, mul_zero, add_zero, hsum_em] at hem
  have hmul := congrArg (h * ·) hem
  rw [mul_add, mul_neg, ← mul_assoc, mul_inv_cancel₀ hh0, one_mul] at hmul; linarith

private noncomputable def lagrangeDerivWeight (m k j : ℕ) : ℝ :=
  (Polynomial.derivative^[k]
    (Lagrange.basis (Finset.range (m + 1)) (Nat.cast : ℕ → ℝ) j)).eval 0

private noncomputable def eulerTheta (α : ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then (-1 / 2 : ℝ) else eulerMaclaurinCoeff k) +
    (-1 : ℝ) ^ k * α ^ (k + 1) / ((k + 1).factorial : ℝ)

private noncomputable def existenceTailWeight (α : ℝ) (m j : ℕ) : ℝ :=
  if j ≤ m then ∑ k ∈ Finset.range (m + 1), eulerTheta α k * lagrangeDerivWeight m k j else 0

private theorem sum_lagrangeDerivWeight_eval {m k : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ m) :
    ∑ j ∈ Finset.range (m + 1), lagrangeDerivWeight m k j * q.eval (j : ℝ) =
      iteratedDeriv k (fun t ↦ q.eval t) 0 := by
  have hinterp := Lagrange.eq_interpolate Nat.cast_injective.injOn (by
    rw [Finset.card_range]; exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq)))
  simp only [Lagrange.interpolate_apply] at hinterp
  calc ∑ j ∈ Finset.range (m + 1), lagrangeDerivWeight m k j * q.eval (j : ℝ)
      = ∑ j ∈ Finset.range (m + 1), (Polynomial.derivative^[k] (Polynomial.C (q.eval (j : ℝ)) *
          Lagrange.basis (Finset.range (m + 1)) (Nat.cast : ℕ → ℝ) j)).eval 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
            lagrangeDerivWeight, mul_comm]
    _ = iteratedDeriv k (fun t ↦ q.eval t) 0 := by
        conv_lhs => rw [← Polynomial.eval_finsetSum, ← Polynomial.iterate_derivative_sum, ← hinterp]
        exact (iteratedDeriv_poly_eval q k 0).symm

private theorem sum_existenceTailWeight_eval (α : ℝ) (m : ℕ) {q : ℝ[X]} (hq : q.natDegree ≤ m) :
    ∑ j ∈ Finset.range (m + 1), existenceTailWeight α m j * q.eval (j : ℝ) =
      ∑ k ∈ Finset.range (m + 1), eulerTheta α k * iteratedDeriv k (fun t ↦ q.eval t) 0 := by
  rw [Finset.sum_congr rfl fun j hj ↦ show existenceTailWeight α m j * q.eval (j : ℝ) =
      ∑ k ∈ Finset.range (m + 1), eulerTheta α k * (lagrangeDerivWeight m k j * q.eval (j : ℝ))
      from by simp only [existenceTailWeight, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj),
        ↓reduceIte, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, sum_lagrangeDerivWeight_eval hq]

private theorem sum_range_succ_ite_zero (m : ℕ) (c₀ : ℝ) (f g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 1), (if k = 0 then c₀ else f k) * g k =
      c₀ * g 0 + ∑ k ∈ Finset.Icc 1 m, f k * g k := by
  rw [show Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) from by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  simp only [↓reduceIte]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by have := (Finset.mem_Icc.mp hk).1; omega)]

private theorem sum_eulerTheta_left (α : ℝ) (m : ℕ) (h : ℝ) (p : ℝ[X]) :
    ∑ k ∈ Finset.range (m + 1),
        eulerTheta α k * (h ^ k * iteratedDeriv k (fun t ↦ p.eval t) 0) =
      -p.eval 0 / 2 + (-∑ k ∈ Finset.range (m + 1), ((-α) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          h ^ k * iteratedDeriv k (fun t ↦ p.eval t) 0) +
        ∑ k ∈ Finset.Icc 1 m, eulerMaclaurinCoeff k * h ^ k *
          iteratedDeriv k (fun t ↦ p.eval t) 0 := by
  simp_rw [eulerTheta, add_mul, Finset.sum_add_distrib]
  rw [sum_range_succ_ite_zero m (-1 / 2) eulerMaclaurinCoeff
      (fun k ↦ h ^ k * iteratedDeriv k (fun t ↦ p.eval t) 0),
    show ∑ k ∈ Finset.range (m + 1), ((-1 : ℝ) ^ k * α ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (h ^ k * iteratedDeriv k (fun t ↦ p.eval t) 0) = -∑ k ∈ Finset.range (m + 1),
        ((-α) ^ (k + 1) / ((k + 1).factorial : ℝ)) * h ^ k *
          iteratedDeriv k (fun t ↦ p.eval t) 0 from by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_pow α (k + 1), pow_succ]; ring]
  simp only [pow_zero, one_mul, iteratedDeriv_zero, ← mul_assoc]; ring

private theorem sum_eulerTheta_right (β : ℝ) (m : ℕ) (h nh : ℝ) (p : ℝ[X]) :
    ∑ k ∈ Finset.range (m + 1),
        eulerTheta β k * ((-1 : ℝ) ^ k * h ^ k * iteratedDeriv k (fun t ↦ p.eval t) nh) =
      -p.eval nh / 2 + (∑ k ∈ Finset.range (m + 1), (β ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          h ^ k * iteratedDeriv k (fun t ↦ p.eval t) nh) -
        ∑ k ∈ Finset.Icc 1 m, eulerMaclaurinCoeff k * h ^ k *
          iteratedDeriv k (fun t ↦ p.eval t) nh := by
  have hterm : ∀ k : ℕ, eulerTheta β k * ((-1 : ℝ) ^ k * h ^ k *
        iteratedDeriv k (fun t ↦ p.eval t) nh) =
      (if k = 0 then (-1 / 2 : ℝ) else -eulerMaclaurinCoeff k) *
          (h ^ k * iteratedDeriv k (fun t ↦ p.eval t) nh) +
        (β ^ (k + 1) / ((k + 1).factorial : ℝ)) * h ^ k *
          iteratedDeriv k (fun t ↦ p.eval t) nh := fun k ↦ by
    have hpow2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    by_cases hk0 : k = 0
    · subst hk0; simp [eulerTheta]; ring
    · have hc : -(-1 : ℝ) ^ k * eulerMaclaurinCoeff k = eulerMaclaurinCoeff k := by
        rcases Nat.even_or_odd k with he | ho
        · rw [eulerMaclaurinCoeff_even_eq_zero (Nat.pos_of_ne_zero hk0) he, mul_zero]
        · rw [ho.neg_one_pow]; ring
      rw [eulerTheta, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hk0),
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hk0)]
      linear_combination -(h ^ k * iteratedDeriv k (fun t ↦ p.eval t) nh) * hc +
        (β ^ (k + 1) / ((k + 1).factorial : ℝ) * h ^ k *
          iteratedDeriv k (fun t ↦ p.eval t) nh) * hpow2
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_range_succ_ite_zero m (-1 / 2) (fun k ↦ -eulerMaclaurinCoeff k)
    (fun k ↦ h ^ k * iteratedDeriv k (fun t ↦ p.eval t) nh)]
  simp only [pow_zero, one_mul, iteratedDeriv_zero, neg_mul, Finset.sum_neg_distrib, ← mul_assoc]
  ring

/-- **Existence of `n`- and `h`-independent endpoint weights (§2, lines 200–246)**: combining
eqs. (3)–(6) with Lagrange interpolation on `{0, ..., m}` produces weights `tailWeight α m i`
independent of `n` and `h` making `genQuad` exact on all polynomials of degree `≤ m`. -/
theorem exists_genQuad_exact_poly :
    ∃ tailWeight : ℝ → ℕ → ℕ → ℝ,
      ∀ (α β : ℝ) (n m : ℕ) (h : ℝ) (p : ℝ[X]), p.natDegree ≤ m →
        genQuad (tailWeight α m) (tailWeight β m) n m h (fun t ↦ p.eval t) =
          ∫ t in (-α * h)..(((n : ℝ) + β) * h), p.eval t := by
  refine ⟨existenceTailWeight, fun α β n m h p hp ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hh0; · simp
  let qL : ℝ[X] := p.comp (Polynomial.C 0 + Polynomial.C h * Polynomial.X)
  let qR : ℝ[X] := p.comp (Polynomial.C ((n : ℝ) * h) + Polynomial.C (-h) * Polynomial.X)
  have hqL_eval : ∀ u : ℝ, qL.eval u = p.eval (u * h) := fun u ↦ by
    simp only [qL, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, zero_add, mul_comm h u]
  have hqR_eval : ∀ u : ℝ, qR.eval u = p.eval (((n : ℝ) - u) * h) := fun u ↦ by
    simp only [qR, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; ring_nf
  have hdL : ∀ k : ℕ, iteratedDeriv k (fun t ↦ qL.eval t) 0 =
      h ^ k * iteratedDeriv k (fun t ↦ p.eval t) 0 := fun k ↦ by
    rw [show (fun t : ℝ ↦ qL.eval t) = (fun t : ℝ ↦ p.eval (0 + h * t)) from
        funext fun t ↦ by rw [hqL_eval, zero_add, mul_comm],
      iteratedDeriv_poly_comp_affine]; simp
  have hdR : ∀ k : ℕ, iteratedDeriv k (fun t ↦ qR.eval t) 0 =
      (-1 : ℝ) ^ k * h ^ k * iteratedDeriv k (fun t ↦ p.eval t) ((n : ℝ) * h) := fun k ↦ by
    rw [show (fun t : ℝ ↦ qR.eval t) = (fun t : ℝ ↦ p.eval ((n : ℝ) * h + (-h) * t)) from
        funext fun t ↦ by rw [hqR_eval]; ring_nf,
      iteratedDeriv_poly_comp_affine]; simp only [mul_zero, add_zero, neg_pow h k]
  have hL_sum : ∑ i ∈ Finset.range (m + 1),
        existenceTailWeight α m i * p.eval ((i : ℝ) * h) =
      ∑ k ∈ Finset.range (m + 1),
        eulerTheta α k * (h ^ k * iteratedDeriv k (fun t ↦ p.eval t) 0) := by
    have qL_deg : qL.natDegree ≤ m := (natDegree_comp_affine_le p 0 h).trans hp
    simp_rw [← hqL_eval, sum_existenceTailWeight_eval α m qL_deg, hdL]
  have hR_sum : ∑ i ∈ Finset.range (m + 1),
        existenceTailWeight β m i * p.eval (((n : ℝ) - (i : ℝ)) * h) =
      ∑ k ∈ Finset.range (m + 1), eulerTheta β k *
        ((-1 : ℝ) ^ k * h ^ k * iteratedDeriv k (fun t ↦ p.eval t) ((n : ℝ) * h)) := by
    have qR_deg : qR.natDegree ≤ m := (natDegree_comp_affine_le p ((n : ℝ) * h) (-h)).trans hp
    simp_rw [← hqR_eval, sum_existenceTailWeight_eval β m qR_deg, hdR]
  rw [genQuad_def, hL_sum, hR_sum, sum_eulerTheta_left, sum_eulerTheta_right,
    integral_split_endpoints α β n h (poly_continuous p),
    integral_left_tail_poly α h hp, integral_right_tail_poly β n h hp,
    integral_grid_eulerMaclaurin_poly n m h hp]
  simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

/-! ### Section 3: Exponential Test Function, Forward Differences, and Power Series -/

/-- **Action of iterated forward differences on `exp (-s * t / h)` (`midpoint.tex:384–388`)**. -/
theorem fwdDiff_iter_exp (k : ℕ) (s : ℝ) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    (fwdDiff h)^[k] (fun u ↦ Real.exp (-s * u / h)) t =
      (Real.exp (-s) - 1) ^ k * Real.exp (-s * t / h) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (t + h), ih t,
      show Real.exp (-s * (t + h) / h) = Real.exp (-s) * Real.exp (-s * t / h) from by
        rw [show -s * (t + h) / h = -s + -s * t / h by field_simp [hh]; ring, Real.exp_add],
      pow_succ]; ring

/-- Evaluation of `fwdDiff_iter_exp` at `t = 0`. -/
theorem fwdDiff_iter_exp_zero (k : ℕ) (s : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (fwdDiff h)^[k] (fun u ↦ Real.exp (-s * u / h)) 0 = (Real.exp (-s) - 1) ^ k := by
  simpa using fwdDiff_iter_exp k s hh 0

/-- Complex version of `fwdDiff_iter_exp`. -/
theorem fwdDiff_iter_cexp (k : ℕ) (s : ℂ) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    (fwdDiff h)^[k] (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ) / (h : ℂ))) t =
      (Complex.exp (-s) - 1) ^ k * Complex.exp (-s * (t : ℂ) / (h : ℂ)) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (t + h), ih t,
      show Complex.exp (-s * ((t + h : ℝ) : ℂ) / (h : ℂ)) =
          Complex.exp (-s) * Complex.exp (-s * (t : ℂ) / (h : ℂ)) from by
        rw [Complex.ofReal_add, show -s * ((t : ℂ) + (h : ℂ)) / (h : ℂ) =
          -s + -s * (t : ℂ) / (h : ℂ) by field_simp [hhC]; ring, Complex.exp_add],
      pow_succ]; ring

/-- **Geometric series of equispaced exponential samples (`Re(s) > 0`, `midpoint.tex:369–373`)**. -/
theorem hasSum_cexp_neg_sample {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun i : ℕ ↦ Complex.exp (-s * (i : ℂ))) (1 - Complex.exp (-s))⁻¹ := by
  have hnorm : ‖Complex.exp (-s)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith
  exact (hasSum_geometric_of_norm_lt_one hnorm).congr_fun fun i ↦ by
    rw [← Complex.exp_nat_mul, mul_comm]

/-- Real version of `hasSum_cexp_neg_sample` for `0 < s`. -/
theorem hasSum_exp_neg_sample {s : ℝ} (hs : 0 < s) :
    HasSum (fun i : ℕ ↦ Real.exp (-s * (i : ℝ))) (1 - Real.exp (-s))⁻¹ := by
  have hlt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact (hasSum_geometric_of_lt_one (Real.exp_nonneg (-s)) hlt).congr_fun fun i ↦ by
    rw [← Real.exp_nat_mul, mul_comm]

/-- **Improper tail integral of `exp (-s * t / h)` (`midpoint.tex:375–379`)**:
for `s > 0`, `h > 0`, `∫ t in (-α * h)..R, Real.exp (-s * t / h) → h * Real.exp (α * s) / s`. -/
theorem integral_exp_tail_tendsto (α : ℝ) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ t in (-α * h)..R, Real.exp (-s * t / h))
      Filter.atTop (𝓝 (h * Real.exp (α * s) / s)) := by
  have hs0 : s ≠ 0 := hs.ne'; have hh0 : h ≠ 0 := hh.ne'
  simp_rw [show ∀ R : ℝ, ∫ t in (-α * h)..R, Real.exp (-s * t / h) =
      h * Real.exp (α * s) / s - (h / s) * Real.exp ((-s / h) * R) from fun R ↦ by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ -(h / s) * Real.exp (-s * u / h))
        (Real.exp (-s * t / h)) t := fun t ↦ by
      have hid : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
      have hd := ((hid.const_mul (-s / h)).exp).const_mul (-(h / s))
      rw [show (fun u : ℝ ↦ -(h / s) * Real.exp (-s / h * u)) =
          (fun u ↦ -(h / s) * Real.exp (-s * u / h)) from funext fun u ↦ by congr 2; ring] at hd
      convert hd using 1; field_simp [hs0, hh0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-s * t / h)).intervalIntegrable _ _),
      show -s * (-α * h) / h = α * s by field_simp [hh0],
      show -s * R / h = (-s / h) * R by ring]; ring]
  simpa [sub_zero, mul_zero] using (_root_.tendsto_const_nhds (x := h * Real.exp (α * s) / s)).sub
    ((_root_.tendsto_const_nhds (x := h / s)).mul (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hh)
        Filter.tendsto_id)))

/-- Complex-frequency version of `integral_exp_tail_tendsto` for `0 < s.re` and `0 < h`. -/
theorem integral_cexp_tail_tendsto (α : ℝ) {s : ℂ} (hs : 0 < s.re) {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ t in (-α * h)..R, Complex.exp (-s * (t : ℂ) / (h : ℂ)))
      Filter.atTop (𝓝 ((h : ℂ) * Complex.exp ((α : ℂ) * s) / s)) := by
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  simp_rw [show ∀ R : ℝ, ∫ t in (-α * h)..R, Complex.exp (-s * (t : ℂ) / (h : ℂ)) =
      (h : ℂ) * Complex.exp ((α : ℂ) * s) / s -
        ((h : ℂ) / s) * Complex.exp ((-s / (h : ℂ)) * (R : ℂ)) from fun R ↦ by
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun u : ℝ ↦ -((h : ℂ) / s) * Complex.exp (-s * (u : ℂ) / (h : ℂ)))
        (Complex.exp (-s * (t : ℂ) / (h : ℂ))) t := fun t ↦ by
      have hd := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (-s / (h : ℂ))).cexp).const_mul (-((h : ℂ) / s))
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at hd
      rw [show (fun u : ℝ ↦ -((h : ℂ) / s) * Complex.exp (-s / (h : ℂ) * (u : ℂ))) =
          (fun u : ℝ ↦ -((h : ℂ) / s) * Complex.exp (-s * (u : ℂ) / (h : ℂ))) from
        funext fun u ↦ by congr 2; ring] at hd
      convert hd using 1; field_simp [hs0, hhC]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ) / (h : ℂ))).intervalIntegrable _ _),
      show -s * ((-α * h : ℝ) : ℂ) / (h : ℂ) = (α : ℂ) * s by
        rw [Complex.ofReal_mul, Complex.ofReal_neg]; field_simp [hhC],
      show -s * (R : ℂ) / (h : ℂ) = (-s / (h : ℂ)) * (R : ℂ) by ring]; ring]
  have hnorm_tend : Filter.Tendsto (fun R : ℝ ↦
      ‖((h : ℂ) / s) * Complex.exp ((-s / (h : ℂ)) * (R : ℂ))‖) Filter.atTop (𝓝 0) := by
    simp_rw [norm_mul, Complex.norm_exp, show ∀ R : ℝ, ((-s / (h : ℂ)) * (R : ℂ)).re =
        (-s.re / h) * R from fun R ↦ by
      rw [show (-s / (h : ℂ)) * (R : ℂ) = ((-s * (R : ℂ)) / (h : ℂ)) by ring,
        Complex.div_ofReal_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring]
    simpa [mul_zero] using (_root_.tendsto_const_nhds (x := ‖(h : ℂ) / s‖)).mul
      (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
        (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hh) Filter.tendsto_id))
  simpa [sub_zero] using (_root_.tendsto_const_nhds
    (x := (h : ℂ) * Complex.exp ((α : ℂ) * s) / s)).sub
    (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend)

/-! ### Formal `PowerSeries ℝ` derivation (eqs. (21)–(25)) -/

/-- Formal power-series left-hand side of eq. (24) (`e-xser`). -/
@[expose] noncomputable def genFunLHS (m : ℕ) (b : ℕ → ℝ) : PowerSeries ℝ :=
  (∑ k ∈ Finset.range (m + 1), PowerSeries.C (b k) * PowerSeries.X ^ k) * PowerSeries.log ℝ

/-- Definitional unfolding of `genFunLHS`. -/
theorem genFunLHS_def (m : ℕ) (b : ℕ → ℝ) : genFunLHS m b =
    (∑ k ∈ Finset.range (m + 1), PowerSeries.C (b k) * PowerSeries.X ^ k) * PowerSeries.log ℝ :=
  rfl

/-- Formal power-series right-hand side of eq. (24) (`e-xser`). -/
@[expose] noncomputable def genFunRHS (α : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun j ↦ (-1 : ℝ) ^ j / ((j : ℝ) + 1)) -
    PowerSeries.mk (fun j ↦ Ring.choose (-α) j)

/-- Definitional unfolding of `genFunRHS`. -/
theorem genFunRHS_def (α : ℝ) : genFunRHS α =
    PowerSeries.mk (fun j ↦ (-1 : ℝ) ^ j / ((j : ℝ) + 1)) -
      PowerSeries.mk (fun j ↦ Ring.choose (-α) j) := rfl

/-- The constant term (`X^0`) of `genFunLHS m b` is `0` (`midpoint.tex:440–441`). -/
@[simp] theorem coeff_genFunLHS_zero (m : ℕ) (b : ℕ → ℝ) :
    PowerSeries.coeff 0 (genFunLHS m b) = 0 := by
  rw [genFunLHS_def, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    PowerSeries.constantCoeff_log, mul_zero]

/-- The constant term (`X^0`) of `genFunRHS α` is `1 - 1 = 0` (`midpoint.tex:442–446`). -/
@[simp] theorem coeff_genFunRHS_zero (α : ℝ) : PowerSeries.coeff 0 (genFunRHS α) = 0 := by
  simp [genFunRHS_def]

/-- Coefficient of `X^(i+1)` in `genFunRHS α` (`midpoint.tex:435–437`). -/
@[simp] theorem coeff_genFunRHS_succ (α : ℝ) (i : ℕ) :
    PowerSeries.coeff (i + 1) (genFunRHS α) =
      (-1 : ℝ) ^ (i + 1) / ((i : ℝ) + 2) - Ring.choose (-α) (i + 1) := by
  simp [genFunRHS_def]; ring

private theorem coeff_powerSeries_log_real (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.log ℝ) =
      if n = 0 then 0 else (-1 : ℝ) ^ (n + 1) / (n : ℝ) := by
  rw [PowerSeries.coeff_log]; split_ifs <;> simp [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]

/-- Coefficient of `X^(i+1)` in `genFunLHS m b` for `i ≤ m` (`midpoint.tex:450–468`). -/
theorem coeff_genFunLHS_succ_of_le {m i : ℕ} (hi : i ≤ m) (b : ℕ → ℝ) :
    PowerSeries.coeff (i + 1) (genFunLHS m b) =
      ∑ k ∈ Finset.range (i + 1), ((-1 : ℝ) ^ (i - k) / ((i - k : ℕ) + 1 : ℝ)) * b k := by
  rw [genFunLHS_def, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_log,
    mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hP : PowerSeries.coeff k
      (∑ r ∈ Finset.range (m + 1), PowerSeries.C (b r) * PowerSeries.X ^ r) = b k := by
    rw [map_sum]; simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    exact (Finset.sum_eq_single k (fun _ _ hr ↦ by simp [Ne.symm hr])
      (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hki.trans hi))) hm)).trans
      (by simp)
  rw [hP, coeff_powerSeries_log_real, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    show i + 1 - k = (i - k) + 1 by omega,
    show (-1 : ℝ) ^ ((i - k) + 1 + 1) = (-1 : ℝ) ^ (i - k) by rw [add_assoc, pow_add]; norm_num]
  push_cast; ring

/-- **Formal power-series uniqueness characterization (eqs. (24)–(25), `midpoint.tex:440–470`)**:
the coefficients of `genFunLHS m b` and `genFunRHS α` agree through degree `m + 1` if and only
if `b k = diffCoeff α k` for all `k ≤ m`. -/
theorem coeff_genFunLHS_eq_coeff_genFunRHS_iff (α : ℝ) (m : ℕ) (b : ℕ → ℝ) :
    (∀ j ≤ m + 1, PowerSeries.coeff j (genFunLHS m b) = PowerSeries.coeff j (genFunRHS α)) ↔
      ∀ k ≤ m, b k = diffCoeff α k := by
  refine ⟨fun h ↦ diffCoeff_unique α m b fun i hi ↦ ?_, fun hb j hj ↦ ?_⟩
  · have hEq := h (i + 1) (Nat.succ_le_succ hi)
    rwa [coeff_genFunLHS_succ_of_le hi b, coeff_genFunRHS_succ] at hEq
  · cases j with
    | zero => simp
    | succ i =>
      have hi : i ≤ m := Nat.succ_le_succ_iff.mp hj
      rw [coeff_genFunLHS_succ_of_le hi b, coeff_genFunRHS_succ, Finset.sum_congr rfl fun k hk ↦
        by rw [hb k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hi)],
        diffCoeff_recurrence]

/-- Degree-shifted form of `coeff_genFunLHS_eq_coeff_genFunRHS_iff` indexed by `i ≤ m`. -/
theorem coeff_genFunLHS_succ_eq_coeff_genFunRHS_succ_iff (α : ℝ) (m : ℕ) (b : ℕ → ℝ) :
    (∀ i ≤ m, PowerSeries.coeff (i + 1) (genFunLHS m b) =
        PowerSeries.coeff (i + 1) (genFunRHS α)) ↔ ∀ k ≤ m, b k = diffCoeff α k := by
  rw [← coeff_genFunLHS_eq_coeff_genFunRHS_iff α m b]
  exact ⟨fun h j hj ↦ match j with | 0 => by simp | i + 1 => h i (Nat.succ_le_succ_iff.mp hj),
    fun h i hi ↦ h (i + 1) (Nat.succ_le_succ hi)⟩

/-! ### Analytic neighborhood asymptotics (eqs. (17)–(20)) -/

private noncomputable def truncPoly (N : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range N, Polynomial.C (c j) * Polynomial.X ^ j

private theorem truncPoly_coeff {N j : ℕ} (hj : j < N) (c : ℕ → ℝ) :
    (truncPoly N c).coeff j = c j := by
  simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  exact (Finset.sum_eq_single j (fun _ _ h ↦ by simp [Ne.symm h])
    (fun hm ↦ absurd (Finset.mem_range.mpr hj) hm)).trans (by simp)

private theorem truncPoly_eval (N : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (truncPoly N c).eval x = ∑ j ∈ Finset.range N, c j * x ^ j := by
  simp [truncPoly, Polynomial.eval_finsetSum]

private theorem log_one_add_isBigO_partialSum (N : ℕ) :
    (fun x : ℝ ↦ Real.log (1 + x) -
        ∑ n ∈ Finset.range N, (-(-1 : ℝ) ^ n / (n : ℝ)) * x ^ n) =O[𝓝 0] (fun x ↦ x ^ N) := by
  have hb := hasFPowerSeriesAt_log_one_add.isBigO_sub_partialSum_pow N
  simp only [← norm_pow, Asymptotics.isBigO_norm_right] at hb
  simpa [FormalMultilinearSeries.partialSum, mul_comm] using hb

/-- **Analytic `x`-variable matching (eqs. (19)–(20), `midpoint.tex:403–411`)**:
near `x = 0` (`x ≠ 0`),
`(∑ k ≤ m, b_k x^k) log(1 + x) - (log(1 + x) / x - (1 + x)^{-α}) = O(x^{m+2})`. -/
theorem analytic_x_eq_isBigO (α : ℝ) (m : ℕ) :
    (fun x : ℝ ↦ (∑ k ∈ Finset.range (m + 1), diffCoeff α k * x ^ k) * Real.log (1 + x) -
        (Real.log (1 + x) / x - (1 + x) ^ (-α))) =O[𝓝[≠] 0] (fun x ↦ x ^ (m + 2)) := by
  let P := truncPoly (m + 1) (diffCoeff α)
  let Lpoly := truncPoly (m + 2) (fun n ↦ -(-1 : ℝ) ^ n / (n : ℝ))
  let truncLHS := truncPoly (m + 2) (fun j ↦ PowerSeries.coeff j (genFunLHS m (diffCoeff α)))
  let truncRHS := truncPoly (m + 2) (fun j ↦ PowerSeries.coeff j (genFunRHS α))
  have htrunc_eq : truncLHS = truncRHS := Finset.sum_congr rfl fun j hj ↦ by
    dsimp only; rw [(coeff_genFunLHS_eq_coeff_genFunRHS_iff α m (diffCoeff α)).mpr
      (fun _ _ ↦ rfl) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  obtain ⟨R, hR⟩ : Polynomial.X ^ (m + 2) ∣ (P * Lpoly - truncLHS) := by
    rw [Polynomial.X_pow_dvd_iff]; intro j hj; rw [Polynomial.coeff_sub, truncPoly_coeff hj]
    have hL_coeff : ∀ b ≤ m + 1, Lpoly.coeff b = PowerSeries.coeff b (PowerSeries.log ℝ) :=
      fun b hb ↦ by
        rw [truncPoly_coeff (Nat.lt_succ_of_le hb), coeff_powerSeries_log_real]
        by_cases hb0 : b = 0
        · simp [hb0]
        · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hb0), pow_succ]; ring
    rw [genFunLHS_def, Polynomial.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show ∑ k ∈ Finset.range (j + 1), P.coeff k * Lpoly.coeff (j - k) =
        ∑ k ∈ Finset.range (j + 1), PowerSeries.coeff k (∑ r ∈ Finset.range (m + 1),
            PowerSeries.C (diffCoeff α r) * PowerSeries.X ^ r) *
          PowerSeries.coeff (j - k) (PowerSeries.log ℝ) from
      Finset.sum_congr rfl fun k hk ↦ by
        rw [hL_coeff (j - k) (by have := Finset.mem_range.mp hk; omega)]
        simp only [P, truncPoly, Polynomial.finsetSum_coeff, map_sum, Polynomial.coeff_C_mul,
          PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow, PowerSeries.coeff_X_pow], sub_self]
  have hLHS_bigO : (fun x : ℝ ↦ P.eval x * Real.log (1 + x) - truncLHS.eval x) =O[𝓝 0]
      (fun x ↦ x ^ (m + 2)) := by
    have h1 : (fun x : ℝ ↦ P.eval x * (Real.log (1 + x) - Lpoly.eval x)) =O[𝓝 0]
        (fun x ↦ x ^ (m + 2)) := by
      simpa [Lpoly, truncPoly_eval] using
        ((poly_continuous P).continuousAt.isBigO_one ℝ).mul (log_one_add_isBigO_partialSum (m + 2))
    have h2 : (fun x : ℝ ↦ P.eval x * Lpoly.eval x - truncLHS.eval x) =O[𝓝 0]
        (fun x ↦ x ^ (m + 2)) := by
      rw [show (fun x : ℝ ↦ P.eval x * Lpoly.eval x - truncLHS.eval x) =
          (fun x : ℝ ↦ x ^ (m + 2) * R.eval x) from funext fun x ↦ by
        simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X] using congrArg (Polynomial.eval x) hR]
      simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ (m + 2)) (𝓝 0)).mul
        ((poly_continuous R).continuousAt.isBigO_one ℝ)
    simpa [mul_sub] using h1.add h2
  have hRHS_bigO : (fun x : ℝ ↦ (Real.log (1 + x) / x - (1 + x) ^ (-α)) - truncRHS.eval x)
      =O[𝓝[≠] 0] (fun x ↦ x ^ (m + 2)) := by
    have hlog_div : (fun x : ℝ ↦ Real.log (1 + x) / x -
        ∑ j ∈ Finset.range (m + 2), ((-1 : ℝ) ^ j / ((j : ℝ) + 1)) * x ^ j) =O[𝓝[≠] 0]
        (fun x ↦ x ^ (m + 2)) := by
      refine (((log_one_add_isBigO_partialSum (m + 3)).mono (nhdsWithin_le_nhds (s := {0}ᶜ))).mul
        (Asymptotics.isBigO_refl (fun x : ℝ ↦ x⁻¹) (𝓝[≠] 0))).congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rw [Finset.sum_range_succ', sub_mul]
        simp only [Nat.cast_zero, div_zero, zero_mul, add_zero, ← div_eq_mul_inv, Finset.sum_div]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_div_assoc,
            show x ^ (j + 1) / x = x ^ j by rw [pow_succ, mul_div_cancel_right₀ _ hx],
            show -(-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ j by rw [pow_succ]; ring, Nat.cast_add,
            Nat.cast_one]
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    have hbin : (fun x : ℝ ↦ (1 + x) ^ (-α) -
        ∑ j ∈ Finset.range (m + 2), Ring.choose (-α) j * x ^ j) =O[𝓝[≠] 0]
        (fun x ↦ x ^ (m + 2)) := by
      have hb :=
        (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := -α)).isBigO_sub_partialSum_pow (m + 2)
      simp only [← norm_pow, Asymptotics.isBigO_norm_right] at hb
      simpa [FormalMultilinearSeries.partialSum, binomialSeries, mul_comm] using
        hb.mono (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [truncRHS, truncPoly_eval, genFunRHS_def, sub_mul, Finset.sum_sub_distrib,
      sub_sub_sub_comm] using hlog_div.sub hbin
  rw [← htrunc_eq] at hRHS_bigO
  simpa [P, truncPoly_eval] using (hLHS_bigO.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).sub hRHS_bigO

/-- **Analytic `s`-variable matching (eq. (17) `e-s`, `midpoint.tex:391–402`)**:
substituting `x = Real.exp (-s) - 1` yields `O(s^{m+1})` error as `s → 0⁺`. -/
theorem analytic_s_eq_isBigO (α : ℝ) (m : ℕ) :
    (fun s : ℝ ↦ Real.exp (α * s) / s - (1 - Real.exp (-s))⁻¹ -
        ∑ k ∈ Finset.range (m + 1), diffCoeff α k * (Real.exp (-s) - 1) ^ k) =O[𝓝[>] 0]
      (fun s ↦ s ^ (m + 1)) := by
  have htend : Filter.Tendsto (fun s : ℝ ↦ Real.exp (-s) - 1) (𝓝[>] 0) (𝓝[≠] 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ Real.exp (-s) - 1) 0 := by fun_prop
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [ContinuousAt, neg_zero, Real.exp_zero, sub_self] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)).ne
  have hexp_bigO : (fun s : ℝ ↦ Real.exp (-s) - 1) =O[𝓝 0] (fun s ↦ s) := by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - 1) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).sub_const 1
    simpa using hd.isBigO_sub
  refine ((((analytic_x_eq_isBigO α m).comp_tendsto htend).trans
    ((hexp_bigO.pow (m + 2)).mono nhdsWithin_le_nhds)).mul
    (Asymptotics.isBigO_refl (fun s : ℝ ↦ s⁻¹) (𝓝[>] 0))).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hrpow : (1 + (Real.exp (-s) - 1)) ^ (-α) = Real.exp (α * s) := by
      rw [add_sub_cancel, Real.rpow_def_of_pos (Real.exp_pos (-s)), Real.log_exp]; ring_nf
    have hne : Real.exp (-s) - 1 ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)).ne
    dsimp only [Function.comp_apply]
    rw [show Real.log (1 + (Real.exp (-s) - 1)) = -s by rw [add_sub_cancel, Real.log_exp], hrpow,
      show 1 - Real.exp (-s) = -(Real.exp (-s) - 1) by ring]
    field_simp [hs.ne', hne]; ring
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]

/-! ### Bridge to `PaperLib.NumericalAnalysis.Quadrature.Gregory` -/

private theorem endCorrection_zero_term (m i : ℕ) :
    (if i ≤ m then endCorrection 0 m i else 0) =
      (if i = 0 then (-1 / 2 : ℝ) else 0) + ∑ k ∈ Finset.Icc 1 m,
        if i ≤ k then (-Quadrature.gregoryCoeff (k + 1) : ℝ) *
          (-1 : ℝ) ^ (k - i) * (Nat.choose k i : ℝ) else 0 := by
  by_cases him : i ≤ m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd him h), endCorrection_of_le 0 him,
      show ∑ k ∈ Finset.Icc i m, (Nat.choose k i : ℝ) * (-1 : ℝ) ^ (k - i) * diffCoeff 0 k =
          ∑ k ∈ Finset.Icc i m, (-Quadrature.gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - i) *
            (Nat.choose k i : ℝ) from
        Finset.sum_congr rfl fun k _ ↦ by rw [diffCoeff_zero_eq_neg_gregoryCoeff]; ring]
    by_cases hi0 : i = 0
    · subst hi0
      rw [show Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) from by ext k; simp; omega,
        Finset.sum_insert (by simp)]
      simp only [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, ↓reduceIte]
      rw [show (-Quadrature.gregoryCoeff (0 + 1) : ℝ) = -1 / 2 by
        rw [zero_add, Quadrature.gregoryCoeff_one]; norm_num]; congr 1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), zero_add, ← Finset.sum_filter,
        show Finset.filter (i ≤ ·) (Finset.Icc 1 m) = Finset.Icc i m from by ext k; simp; omega]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him),
      ite_eq_right_iff.mpr (fun (h0 : i = 0) ↦ absurd h0 (fun h ↦ him (h ▸ Nat.zero_le m))),
      Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr
        fun hik ↦ absurd (hik.trans (Finset.mem_Icc.mp hk).2) him, zero_add]

/-- **Nodewise correspondence with `Quadrature.gregoryEndWeight`**: for `1 ≤ N` and `j ≤ N`,
`gregorianWeight 0 0 N m j` equals `Quadrature.gregoryEndWeight m N j`. -/
theorem gregorianWeight_zero_eq_gregoryEndWeight {N m j : ℕ} (hN : 1 ≤ N) (hj : j ≤ N) :
    gregorianWeight 0 0 N m (j : ℤ) = Quadrature.gregoryEndWeight m N j := by
  have hN0 : N ≠ 0 := Nat.one_le_iff_ne_zero.mp hN
  rw [gregorianWeight_def, genQuadWeight_def, Quadrature.gregoryEndWeight_def, ← Int.ofNat_sub hj]
  simp only [hN0, not_lt.mpr hj, or_self, ↓reduceIte, Int.natCast_nonneg, Int.ofNat_le, hj,
    and_self, true_and, Int.toNat_natCast]
  rw [endCorrection_zero_term m j, endCorrection_zero_term m (N - j),
    if_congr (by omega : (N - j = 0) ↔ (j = N)) rfl rfl]
  by_cases hj0 : j = 0 <;> by_cases hjN' : j = N <;>
    simp [hj0, hjN', hN0, hN0.symm] <;> ring

/-- **Quadrature sum correspondence with `Quadrature.gregoryEndWeight`**: for `1 ≤ N` and `m ≤ N`,
`gregorianQuad 0 0 N m h f` matches the `(N + 1)`-point Gregory rule. -/
theorem gregorianQuad_zero_eq_sum_gregoryEndWeight {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N)
    (h : ℝ) (f : ℝ → ℝ) :
    gregorianQuad 0 0 N m h f =
      h * ∑ j : Fin (N + 1), Quadrature.gregoryEndWeight m N j.1 * f ((j.1 : ℝ) * h) := by
  rw [gregorianQuad_eq_sum_gregorianWeight, min_eq_left (by omega : 0 ≤ (N : ℤ) - (m : ℤ)),
    max_eq_left (by omega : (m : ℤ) ≤ (N : ℤ))]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Quadrature.gregoryEndWeight m N j * f ((j : ℝ) * h)),
    show Finset.Icc (0 : ℤ) N = (Finset.range (N + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      exact ⟨fun h ↦ ⟨j.toNat, by omega, by omega⟩, fun ⟨k, hk, hkj⟩ ↦ by omega⟩,
    Finset.sum_map]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp only [Function.Embedding.coeFn_mk, Int.cast_natCast]
    rw [gregorianWeight_zero_eq_gregoryEndWeight hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- **Minimal-node Gregory unit rule bridge**: for `p ≥ 2`, `gregorianQuad 0 0` with `n = 2p - 3`,
`m = p - 2`, and `h = 1 / (2p - 3)` coincides with `(Quadrature.gregoryUnitRule p hp).eval f`. -/
theorem gregorianQuad_zero_eq_gregoryUnitRule (p : ℕ) (hp : 2 ≤ p) (f : ℝ → ℝ) :
    gregorianQuad 0 0 (2 * p - 3) (p - 2) (1 / ((2 * p - 3 : ℕ) : ℝ)) f =
      (Quadrature.gregoryUnitRule p hp).eval f := by
  rw [gregorianQuad_zero_eq_sum_gregoryEndWeight (by omega : 1 ≤ 2 * p - 3)
      (by omega : p - 2 ≤ 2 * p - 3), Quadrature.UnitRule.eval_apply]
  simp_rw [Quadrature.gregoryUnitRule_weights, Quadrature.gregoryUnitRule_nodes,
    Quadrature.gregoryWeight_def, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Quadrature.gregoryEndWeight (p - 2) (2 * p - 3) j *
      f ((j : ℝ) * (1 / ((2 * p - 3 : ℕ) : ℝ)))),
    Fin.sum_univ_eq_sum_range (fun j ↦ Quadrature.gregoryEndWeight (p - 2) (2 * p - 3) j /
      ((2 * p - 3 : ℕ) : ℝ) * f ((j : ℝ) / ((2 * p - 3 : ℕ) : ℝ))),
    show (2 * p - 3) + 1 = 2 * p - 2 by omega, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring_nf

end Papers.arxiv_2512_15806
