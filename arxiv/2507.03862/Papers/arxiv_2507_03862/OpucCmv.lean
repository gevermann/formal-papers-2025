module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Eigenvalue
   equations for sieved polynomials or proving Askey right again", arXiv:2507.03862,
   https://arxiv.org/abs/2507.03862. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Bannai–Ito Dunkl Operators, OPUC, and CMV Laurent Polynomials

Formalizes Sections 2, 3.1, and 3.2.1 of Vinet and Zhedanov, *Eigenvalue equations for sieved
polynomials or proving Askey right again* (`arXiv:2507.03862`):

* **Section 2 (Background on Bannai–Ito Dunkl operators)**: the reflection operator $R_-$, shift
  operator $T^+$, first-order Dunkl differential operator (`dunklDiffOp`), and the Bannai–Ito
  Dunkl shift operator $L = F(x)(I - R) + G(x)(T^+ R - I)$ (`bannaiItoOp`) together with its
  eigenvalues $\sigma_n$ (`bannaiItoEigenvalue`).
* **Section 3.1 (Orthogonal polynomials on the unit circle)**: degree-$n$ reversed polynomials
  $\Phi_n^*(z) = z^n \Phi_n(z^{-1})$ (`polyRev`, `opucRecPhiStar`), the monic
  Szegő recurrence $\Phi_{n+1}(z) = z \Phi_n(z) - a_n \Phi_n^*(z)$ (`opucRecPhi`),
  Verblunsky contraction $|a_n| < 1$, symmetric weight
  $\rho(-\theta) = \rho(\theta)$, unit-circle orthogonality pairing
  (`unitCircleInner`), and positivity of the normalization constants
  $h_n = \prod_{k=0}^{n-1}(1 - a_k^2)$ (`opucNormH`, `opucNormH_pos`).
* **Section 3.2.1 (CMV Laurent polynomials)**: CMV Laurent polynomials
  $\psi_{2n}(z) = z^n \Phi_{2n}(1/z)$ and $\psi_{2n+1}(z) = z^{-n} \Phi_{2n+1}(z)$ (`cmvPsi`,
  `cmvPsiFun`), their step recurrences (`cmvPsi_even_step`, `cmvPsi_odd_step`),
  and the norm equality between OPUC and CMV Laurent polynomials on the unit circle
  (`cmvPsiFun_mul_inv`, `unitCircleInner_cmvPsi_self`).

## Main declarations

* `Papers.arxiv_2507_03862.bannaiItoOp`, `Papers.arxiv_2507_03862.bannaiItoEigenvalue`
* `Papers.arxiv_2507_03862.polyRev`, `Papers.arxiv_2507_03862.opucRecPhi`,
  `Papers.arxiv_2507_03862.opucRecPhiStar`, `Papers.arxiv_2507_03862.opucNormH`,
  `Papers.arxiv_2507_03862.opucNormH_pos`
* `Papers.arxiv_2507_03862.laurentEval`, `Papers.arxiv_2507_03862.cmvPsi`,
  `Papers.arxiv_2507_03862.cmvPsiFun`, `Papers.arxiv_2507_03862.cmvPsi_even_step`,
  `Papers.arxiv_2507_03862.cmvPsi_odd_step`, `Papers.arxiv_2507_03862.unitCircleInner`,
  `Papers.arxiv_2507_03862.unitCircleInner_cmvPsi_self`
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_03862

open Finset MeasureTheory Polynomial
open scoped LaurentPolynomial

/-! ### Section 2: Background on Dunkl Reflection and Bannai–Ito Shift Operators -/

/-- The reflection operator $R_- f(x) = f(-x)$ on complex functions (Section 2.2). -/
def reflNeg (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  f (-x)

@[simp, grind =]
theorem reflNeg_apply (f : ℂ → ℂ) (x : ℂ) : reflNeg f x = f (-x) :=
  rfl

@[simp, grind =]
theorem reflNeg_reflNeg (f : ℂ → ℂ) : reflNeg (reflNeg f) = f := by
  ext x; simp [reflNeg]

/-- The forward unit shift operator $T^+ f(x) = f(x + 1)$ on complex functions (Section 2.2). -/
def shiftPlus (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  f (x + 1)

@[simp, grind =]
theorem shiftPlus_apply (f : ℂ → ℂ) (x : ℂ) : shiftPlus f x = f (x + 1) :=
  rfl

/-- General first-order Dunkl differential operator
$L = F_0(x) + F_1(x) R_- + G_0(x)\partial_x + G_1(x)\partial_x R_-$ (Eq. (2.1)). -/
def dunklDiffOp (F₀ F₁ G₀ G₁ : ℂ → ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  F₀ x * f x + F₁ x * reflNeg f x + G₀ x * deriv f x + G₁ x * deriv (reflNeg f) x

theorem dunklDiffOp_def (F₀ F₁ G₀ G₁ : ℂ → ℂ) (f : ℂ → ℂ) (x : ℂ) :
    dunklDiffOp F₀ F₁ G₀ G₁ f x =
      F₀ x * f x + F₁ x * f (-x) + G₀ x * deriv f x + G₁ x * deriv (reflNeg f) x :=
  rfl

/-- Rational coefficient $F(x) = \frac{(x - \rho_1)(x - \rho_2)}{2x}$ of the Bannai–Ito Dunkl
shift operator (Eq. (2.3)). -/
def bannaiItoF (ρ₁ ρ₂ x : ℂ) : ℂ :=
  (x - ρ₁) * (x - ρ₂) / (2 * x)

/-- Rational coefficient $G(x) = \frac{(x - r_1 + 1/2)(x - r_2 + 1/2)}{2x + 1}$ of the
Bannai–Ito Dunkl shift operator (Eq. (2.3)). -/
def bannaiItoG (r₁ r₂ x : ℂ) : ℂ :=
  (x - r₁ + 1 / 2) * (x - r₂ + 1 / 2) / (2 * x + 1)

/-- The Bannai–Ito Dunkl shift operator $L = F(x)(I - R) + G(x)(T^+ R - I)$ (Eq. (2.2)). -/
def bannaiItoOp (ρ₁ ρ₂ r₁ r₂ : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  bannaiItoF ρ₁ ρ₂ x * (f x - reflNeg f x) +
    bannaiItoG r₁ r₂ x * (shiftPlus (reflNeg f) x - f x)

theorem bannaiItoOp_def (ρ₁ ρ₂ r₁ r₂ : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    bannaiItoOp ρ₁ ρ₂ r₁ r₂ f x =
      bannaiItoF ρ₁ ρ₂ x * (f x - f (-x)) + bannaiItoG r₁ r₂ x * (f (-(x + 1)) - f x) :=
  rfl

/-- The Bannai–Ito eigenvalue sequence $\sigma_n = n / 2$ for even $n$ and
$\rho_1 + \rho_2 + r_1 + r_2 - (n + 1) / 2$ for odd $n$ (`\label{eigenvaluebi}`, Eq. (2.4)). -/
def bannaiItoEigenvalue (ρ₁ ρ₂ r₁ r₂ : ℂ) (n : ℕ) : ℂ :=
  if Even n then (n : ℂ) / 2 else ρ₁ + ρ₂ + r₁ + r₂ - ((n : ℂ) + 1) / 2

@[simp, grind =]
theorem bannaiItoEigenvalue_zero (ρ₁ ρ₂ r₁ r₂ : ℂ) :
    bannaiItoEigenvalue ρ₁ ρ₂ r₁ r₂ 0 = 0 := by
  simp [bannaiItoEigenvalue]

@[simp, grind =]
theorem bannaiItoEigenvalue_two_mul (ρ₁ ρ₂ r₁ r₂ : ℂ) (m : ℕ) :
    bannaiItoEigenvalue ρ₁ ρ₂ r₁ r₂ (2 * m) = (m : ℂ) := by
  rw [bannaiItoEigenvalue, ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul m)).elim]
  push_cast
  ring

@[simp, grind =]
theorem bannaiItoEigenvalue_two_mul_add_one (ρ₁ ρ₂ r₁ r₂ : ℂ) (m : ℕ) :
    bannaiItoEigenvalue ρ₁ ρ₂ r₁ r₂ (2 * m + 1) = ρ₁ + ρ₂ + r₁ + r₂ - ((m : ℂ) + 1) := by
  have hnot : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
  rw [bannaiItoEigenvalue, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  push_cast
  ring

/-- The Bannai–Ito Dunkl shift operator annihilates constant functions, matching the degree-zero
eigenvalue $\sigma_0 = 0$. -/
theorem bannaiItoOp_const (ρ₁ ρ₂ r₁ r₂ c : ℂ) (x : ℂ) :
    bannaiItoOp ρ₁ ρ₂ r₁ r₂ (fun _ ↦ c) x =
      bannaiItoEigenvalue ρ₁ ρ₂ r₁ r₂ 0 * c := by
  simp [bannaiItoOp_def]

/-! ### Section 3.1: Orthogonal Polynomials on the Unit Circle (OPUC) -/

/-- Degree-$n$ polynomial reversal $p^*(z) = \sum_{k=0}^n p_k z^{n-k}$, corresponding to
$z^n p(z^{-1})$ for polynomials of degree at most $n$ (`\label{Phi*}`, Eq. (3.2)). -/
def polyRev (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ range (n + 1), C (p.coeff k) * X ^ (n - k)

theorem polyRev_def (n : ℕ) (p : ℂ[X]) :
    polyRev n p = ∑ k ∈ range (n + 1), C (p.coeff k) * X ^ (n - k) :=
  rfl

@[simp, grind =]
theorem polyRev_zero (p : ℂ[X]) : polyRev 0 p = C (p.coeff 0) := by
  simp [polyRev_def]

@[simp, grind =]
theorem polyRev_zero_poly (n : ℕ) : polyRev n 0 = 0 := by
  simp [polyRev_def]

theorem polyRev_add (n : ℕ) (p q : ℂ[X]) :
    polyRev n (p + q) = polyRev n p + polyRev n q := by
  simp only [polyRev_def, coeff_add, map_add, add_mul, sum_add_distrib]

theorem polyRev_sub (n : ℕ) (p q : ℂ[X]) :
    polyRev n (p - q) = polyRev n p - polyRev n q := by
  simp only [polyRev_def, coeff_sub, map_sub, sub_mul, sum_sub_distrib]

theorem polyRev_C_mul (n : ℕ) (c : ℂ) (p : ℂ[X]) :
    polyRev n (C c * p) = C c * polyRev n p := by
  simp only [polyRev_def, coeff_C_mul, map_mul, mul_assoc, ← mul_sum]

@[simp, grind =]
theorem coeff_polyRev (n : ℕ) (p : ℂ[X]) (k : ℕ) :
    (polyRev n p).coeff k = if k ≤ n then p.coeff (n - k) else 0 := by
  rw [polyRev_def, finsetSum_coeff]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hkn).elim, sum_eq_single (n - k)]
    · simp [show n - (n - k) = k by omega]
    · intro j hj hne
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ (hne (by omega)).elim, mul_zero]
    · intro hmem
      exact False.elim (hmem (mem_range.mpr (by omega)))
  · rw [ite_eq_right_iff.mpr fun h ↦ (hkn h).elim]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ (by omega), mul_zero]

theorem natDegree_polyRev_le (n : ℕ) (p : ℂ[X]) : (polyRev n p).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hkn
  rw [coeff_polyRev, ite_eq_right_iff.mpr fun h ↦ (by omega)]

theorem polyRev_polyRev {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    polyRev n (polyRev n p) = p := by
  ext k
  rw [coeff_polyRev]
  by_cases hkn : k ≤ n
  · have hsub : n - k ≤ n := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hkn).elim, coeff_polyRev,
      ite_eq_left_iff.mpr fun h ↦ (h hsub).elim, show n - (n - k) = k by omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hkn h).elim, eq_comm,
      coeff_eq_zero_of_natDegree_lt (by omega)]

theorem polyRev_succ_X_mul (n : ℕ) (p : ℂ[X]) :
    polyRev (n + 1) (X * p) = polyRev n p := by
  ext k
  rw [coeff_polyRev, coeff_polyRev]
  by_cases hkn : k ≤ n
  · have hkn1 : k ≤ n + 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hkn1).elim, ite_eq_left_iff.mpr fun h ↦ (h hkn).elim,
      show n + 1 - k = (n - k) + 1 by omega, coeff_X_mul]
  · by_cases hkeq : k = n + 1
    · subst hkeq
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (by omega), ite_eq_right_iff.mpr fun h ↦ (hkn h).elim]

theorem polyRev_succ_of_natDegree_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    polyRev (n + 1) p = X * polyRev n p := by
  ext k
  rw [coeff_polyRev]
  cases k with
  | zero =>
    simp [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hp)]
  | succ m =>
    rw [coeff_X_mul, coeff_polyRev]
    by_cases hmn : m ≤ n
    · have hmn1 : m + 1 ≤ n + 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hmn1).elim, ite_eq_left_iff.mpr fun h ↦ (h hmn).elim,
        show n + 1 - (m + 1) = n - m by omega]
    · rw [ite_eq_right_iff.mpr fun h ↦ (by omega), ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]

/-- Pointwise evaluation of the reversed polynomial $p^*(z) = z^n p(z^{-1})$ for $z \ne 0$
(`\label{Phi*}`, Eq. (3.2)). -/
theorem eval_polyRev {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {z : ℂ} (hz : z ≠ 0) :
    (polyRev n p).eval z = z ^ n * p.eval z⁻¹ := by
  rw [polyRev_def, eval_finsetSum]
  conv_rhs => rw [p.as_sum_range' (n + 1) (Nat.lt_succ_of_le hp)]
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_monomial]
  have hpow : z ^ n * (z⁻¹) ^ k = z ^ (n - k) := by
    have hsplit : z ^ n = z ^ (n - k) * z ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  linear_combination p.coeff k * hpow.symm

/-- Monic orthogonal polynomials on the unit circle $\Phi_n(z)$ generated by the Szegő recurrence
$\Phi_{n+1}(z) = z \Phi_n(z) - a_n \Phi_n^*(z)$, $\Phi_0(z) = 1$ (`\label{Sz_rec}`, Eq. (3.1)). -/
def opucRecPhi (a : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => X * opucRecPhi a n - C (a n) * polyRev n (opucRecPhi a n)

/-- Reversed OPUC $\Phi_n^*(z) = z^n \Phi_n(z^{-1})$ (`\label{Phi*}`, Eq. (3.2)). -/
def opucRecPhiStar (a : ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  polyRev n (opucRecPhi a n)

@[simp, grind =]
theorem opucRecPhi_zero (a : ℕ → ℂ) : opucRecPhi a 0 = 1 :=
  rfl

@[simp, grind =]
theorem opucRecPhiStar_zero (a : ℕ → ℂ) : opucRecPhiStar a 0 = 1 := by
  simp [opucRecPhiStar]

/-- The Szegő forward recurrence $\Phi_{n+1}(z) = z \Phi_n(z) - a_n \Phi_n^*(z)$
(`\label{Sz_rec}`, Eq. (3.1)). -/
theorem opucRecPhi_succ (a : ℕ → ℂ) (n : ℕ) :
    opucRecPhi a (n + 1) = X * opucRecPhi a n - C (a n) * opucRecPhiStar a n :=
  rfl

theorem opucRecPhi_one (a : ℕ → ℂ) : opucRecPhi a 1 = X - C (a 0) := by
  simp [opucRecPhi_succ]

theorem opucRecPhiStar_one (a : ℕ → ℂ) : opucRecPhiStar a 1 = 1 - C (a 0) * X := by
  ext k
  rcases k with _ | _ | k <;> simp [opucRecPhiStar, opucRecPhi_one, coeff_one]

theorem natDegree_opucRecPhi_le (a : ℕ → ℂ) (n : ℕ) : (opucRecPhi a n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [opucRecPhi_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_polyRev_le m _).trans (Nat.le_succ m))

@[simp, grind =]
theorem coeff_opucRecPhi_self (a : ℕ → ℂ) (n : ℕ) : (opucRecPhi a n).coeff n = 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [opucRecPhi_succ, coeff_sub, coeff_X_mul, ih, coeff_C_mul, opucRecPhiStar,
      coeff_polyRev, ite_eq_right_iff.mpr fun h ↦ (by omega), mul_zero, sub_zero]

/-- Every $\Phi_n(z)$ is monic of degree $n$ (Section 3.1). -/
theorem natDegree_opucRecPhi (a : ℕ → ℂ) (n : ℕ) : (opucRecPhi a n).natDegree = n := by
  refine le_antisymm (natDegree_opucRecPhi_le a n) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_opucRecPhi_self]
  exact one_ne_zero

theorem opucRecPhi_monic (a : ℕ → ℂ) (n : ℕ) : (opucRecPhi a n).Monic := by
  rw [Monic.def, leadingCoeff, natDegree_opucRecPhi, coeff_opucRecPhi_self]

/-- Pointwise evaluation identity $\Phi_n^*(z) = z^n \Phi_n(z^{-1})$ for $z \ne 0$
(`\label{Phi*}`, Eq. (3.2)). -/
theorem eval_opucRecPhiStar (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (opucRecPhiStar a n).eval z = z ^ n * (opucRecPhi a n).eval z⁻¹ :=
  eval_polyRev (natDegree_opucRecPhi_le a n) hz

/-- Companion Szegő recurrence for the reversed polynomials:
$\Phi_{n+1}^*(z) = \Phi_n^*(z) - a_n z \Phi_n(z)$. -/
theorem opucRecPhiStar_succ (a : ℕ → ℂ) (n : ℕ) :
    opucRecPhiStar a (n + 1) = opucRecPhiStar a n - C (a n) * X * opucRecPhi a n := by
  rw [opucRecPhiStar, opucRecPhi_succ, opucRecPhiStar, polyRev_sub, polyRev_succ_X_mul,
    polyRev_C_mul, polyRev_succ_of_natDegree_le (natDegree_polyRev_le n _),
    polyRev_polyRev (natDegree_opucRecPhi_le a n)]
  ring

/-- The OPUC normalization constants $h_0 = 1$, $h_n = \prod_{k=0}^{n-1} (1 - a_k^2)$
(`\label{h_n}`, Eq. (3.6)). -/
def opucNormH (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ range n, (1 - (a k) ^ 2)

@[simp, grind =]
theorem opucNormH_zero (a : ℕ → ℝ) : opucNormH a 0 = 1 :=
  rfl

theorem opucNormH_succ (a : ℕ → ℝ) (n : ℕ) :
    opucNormH a (n + 1) = opucNormH a n * (1 - (a n) ^ 2) :=
  prod_range_succ _ n

/-- Under the Verblunsky condition $|a_k| < 1$ (`\label{a<1}`, Eq. (3.3)), every normalization
constant $h_n$ is strictly positive (`\label{h_n}`, Eq. (3.6)). -/
theorem opucNormH_pos {a : ℕ → ℝ} {n : ℕ} (ha : ∀ k < n, |a k| < 1) :
    0 < opucNormH a n := by
  rw [opucNormH]
  refine prod_pos fun k hk ↦ ?_
  have hlt : |a k| < 1 := ha k (mem_range.mp hk)
  have hsq : (a k) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (a k)]
  linarith

/-- On polynomials with real coefficients, the unconjugated reversal `polyRev n p` coincides with
the canonical OPUC reversal `Polynomial.circleStar n p`. -/
theorem polyRev_eq_circleStar (n : ℕ) {p : ℂ[X]}
    (hreal : ∀ k : ℕ, starRingEnd ℂ (p.coeff k) = p.coeff k) :
    polyRev n p = Polynomial.circleStar n p := by
  ext k
  rw [coeff_polyRev, Polynomial.coeff_circleStar]
  split_ifs with hk
  · exact (hreal (n - k)).symm
  · rfl

/-- Real Verblunsky parameters generate polynomials `opucRecPhi a n` with real coefficients. -/
theorem opucRecPhi_coeff_real {a : ℕ → ℂ} (hreal : ∀ k : ℕ, starRingEnd ℂ (a k) = a k)
    (n k : ℕ) : starRingEnd ℂ ((opucRecPhi a n).coeff k) = (opucRecPhi a n).coeff k := by
  induction n generalizing k with
  | zero =>
    rw [opucRecPhi_zero, coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [opucRecPhi_succ, coeff_sub, map_sub, coeff_C_mul, map_mul, hreal m, opucRecPhiStar,
      coeff_polyRev]
    congr 1
    · cases k with
      | zero => simp
      | succ j => rw [coeff_X_mul, ih j]
    · split_ifs with hk
      · rw [ih (m - k)]
      · simp

/-- Unification with `PaperLib.Analysis.OrthogonalPolynomials.UnitCircle`: for any finite Borel
measure `μ` on `Circle` with infinite support whose Verblunsky coefficients
`Polynomial.verblunskyAlpha μ (k + 1)` are real, the monic Szegő recursion `opucRecPhi` with
`a k = -Polynomial.verblunskyAlpha μ (k + 1)` recovers `Polynomial.opucPhi μ` and
`Polynomial.opucPhiStar μ`. -/
theorem opucRecPhi_eq_opucPhi {μ : MeasureTheory.Measure Circle}
    [MeasureTheory.IsFiniteMeasure μ] (hsupp : μ.support.Infinite)
    (hreal : ∀ k : ℕ, starRingEnd ℂ (Polynomial.verblunskyAlpha μ (k + 1)) =
      Polynomial.verblunskyAlpha μ (k + 1)) (n : ℕ) :
    opucRecPhi (fun k ↦ -Polynomial.verblunskyAlpha μ (k + 1)) n = Polynomial.opucPhi μ n ∧
      opucRecPhiStar (fun k ↦ -Polynomial.verblunskyAlpha μ (k + 1)) n =
        Polynomial.opucPhiStar μ n := by
  have ha_real : ∀ k : ℕ, starRingEnd ℂ (-Polynomial.verblunskyAlpha μ (k + 1)) =
      -Polynomial.verblunskyAlpha μ (k + 1) := fun k ↦ by rw [map_neg, hreal k]
  induction n with
  | zero =>
    rw [opucRecPhi_zero, opucRecPhiStar_zero, Polynomial.opucPhi_zero, Polynomial.opucPhiStar_zero]
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hphi : opucRecPhi (fun k ↦ -Polynomial.verblunskyAlpha μ (k + 1)) (m + 1) =
        Polynomial.opucPhi μ (m + 1) := by
      rw [opucRecPhi_succ, Polynomial.opucPhi_succ_eq hsupp m, ih.1, ih.2, map_neg, neg_mul,
        sub_neg_eq_add]
    refine ⟨hphi, ?_⟩
    rw [opucRecPhiStar, polyRev_eq_circleStar (m + 1) (opucRecPhi_coeff_real ha_real (m + 1)),
      hphi, Polynomial.opucPhiStar_def]

/-- Norm-constant bridge: under the hypotheses of `opucRecPhi_eq_opucPhi`, the algebraic product
`opucNormH` agrees with the `L²(Circle, μ)` squared norms `Polynomial.opucNormSq μ` up to the
total mass `Polynomial.opucNormSq μ 0`. -/
theorem opucNormH_mul_opucNormSq_zero {μ : MeasureTheory.Measure Circle}
    [MeasureTheory.IsFiniteMeasure μ] (hsupp : μ.support.Infinite)
    (hreal : ∀ k : ℕ, starRingEnd ℂ (Polynomial.verblunskyAlpha μ (k + 1)) =
      Polynomial.verblunskyAlpha μ (k + 1)) (n : ℕ) :
    opucNormH (fun k ↦ (-Polynomial.verblunskyAlpha μ (k + 1)).re) n *
        Polynomial.opucNormSq μ 0 = Polynomial.opucNormSq μ n := by
  induction n with
  | zero => rw [opucNormH_zero, one_mul]
  | succ m ih =>
    have him : (Polynomial.verblunskyAlpha μ (m + 1)).im = 0 :=
      Complex.conj_eq_iff_im.mp (hreal m)
    have hnorm_sq : ‖Polynomial.verblunskyAlpha μ (m + 1)‖ ^ 2 =
        (-Polynomial.verblunskyAlpha μ (m + 1)).re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, Complex.neg_re]; ring
    rw [opucNormH_succ, mul_right_comm, ih, Polynomial.opucNormSq_succ hsupp m, hnorm_sq, mul_comm]

/-! ### Section 3.2.1: CMV Laurent Polynomials -/

theorem laurent_invert_invert (p : LaurentPolynomial ℂ) :
    p.invert.invert = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | C_mul_T k a =>
    rw [map_mul, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, neg_neg]

/-- Pointwise evaluation of a Laurent polynomial $p \in \mathbb{C}[T; T^{-1}]$ at $z \in \mathbb{C}$
via $\sum_{k \in \mathrm{supp}(p)} p_k z^k$. -/
def laurentEval (p : LaurentPolynomial ℂ) (z : ℂ) : ℂ :=
  p.coeff.sum fun k c ↦ c * z ^ k

theorem laurentEval_def (p : LaurentPolynomial ℂ) (z : ℂ) :
    laurentEval p z = p.coeff.sum fun k c ↦ c * z ^ k :=
  rfl

@[simp, grind =]
theorem laurentEval_zero (z : ℂ) : laurentEval 0 z = 0 := by
  simp [laurentEval_def]

@[simp, grind =]
theorem laurentEval_add (p q : LaurentPolynomial ℂ) (z : ℂ) :
    laurentEval (p + q) z = laurentEval p z + laurentEval q z := by
  simp [laurentEval_def, Finsupp.sum_add_index, add_mul]

@[simp, grind =]
theorem laurentEval_neg (p : LaurentPolynomial ℂ) (z : ℂ) :
    laurentEval (-p) z = -laurentEval p z := by
  have h := laurentEval_add p (-p) z
  rw [add_neg_cancel, laurentEval_zero] at h
  linear_combination -h

@[simp, grind =]
theorem laurentEval_sub (p q : LaurentPolynomial ℂ) (z : ℂ) :
    laurentEval (p - q) z = laurentEval p z - laurentEval q z := by
  rw [sub_eq_add_neg, laurentEval_add, laurentEval_neg, sub_eq_add_neg]

@[simp, grind =]
theorem laurentEval_C_mul_T (c : ℂ) (k : ℤ) (z : ℂ) :
    laurentEval (LaurentPolynomial.C c * LaurentPolynomial.T k) z = c * z ^ k := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, laurentEval_def]
  simp [-LaurentPolynomial.single_eq_C_mul_T]

@[simp, grind =]
theorem laurentEval_T (k : ℤ) (z : ℂ) :
    laurentEval (LaurentPolynomial.T k) z = z ^ k := by
  simpa using laurentEval_C_mul_T 1 k z

@[simp, grind =]
theorem laurentEval_C (c : ℂ) (z : ℂ) :
    laurentEval (LaurentPolynomial.C c) z = c := by
  simpa using laurentEval_C_mul_T c 0 z

@[simp, grind =]
theorem laurentEval_one (z : ℂ) :
    laurentEval 1 z = 1 :=
  laurentEval_C 1 z

theorem laurentEval_C_mul (c : ℂ) (p : LaurentPolynomial ℂ) (z : ℂ) :
    laurentEval (LaurentPolynomial.C c * p) z = c * laurentEval p z := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, laurentEval_add, hp, hq, laurentEval_add, mul_add]
  | C_mul_T k a =>
    rw [← mul_assoc, ← map_mul, laurentEval_C_mul_T, laurentEval_C_mul_T, mul_assoc]

theorem laurentEval_mul (p q : LaurentPolynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    laurentEval (p * q) z = laurentEval p z * laurentEval q z := by
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, laurentEval_add, hp₁, hp₂, laurentEval_add, add_mul]
  | C_mul_T k a =>
    induction q using LaurentPolynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [mul_add, laurentEval_add, hq₁, hq₂, laurentEval_add, mul_add]
    | C_mul_T m b =>
      have hmul :
          (LaurentPolynomial.C a * LaurentPolynomial.T k) *
            (LaurentPolynomial.C b * LaurentPolynomial.T m) =
            LaurentPolynomial.C (a * b) * LaurentPolynomial.T (k + m) := by
        rw [map_mul, LaurentPolynomial.T_add]
        ring
      rw [hmul, laurentEval_C_mul_T, laurentEval_C_mul_T, laurentEval_C_mul_T, zpow_add₀ hz]
      ring

@[simp, grind =]
theorem laurentEval_invert (p : LaurentPolynomial ℂ) (z : ℂ) :
    laurentEval p.invert z = laurentEval p z⁻¹ := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, laurentEval_add, hp, hq, laurentEval_add]
  | C_mul_T k a =>
    rw [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, laurentEval_C_mul_T,
      laurentEval_C_mul_T, inv_zpow, zpow_neg]

@[simp, grind =]
theorem laurentEval_toLaurent (p : ℂ[X]) (z : ℂ) :
    laurentEval p.toLaurent z = p.eval z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, laurentEval_add, hp, hq, eval_add]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, laurentEval_C_mul_T, eval_monomial, zpow_natCast]

theorem toLaurent_polyRev {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (polyRev n p).toLaurent = LaurentPolynomial.T (n : ℤ) * p.toLaurent.invert := by
  rw [polyRev_def]
  conv_rhs => rw [p.as_sum_range' (n + 1) (Nat.lt_succ_of_le hp)]
  simp only [map_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Polynomial.toLaurent_C_mul_X_pow, Polynomial.toLaurent_C_mul_T, map_mul,
    LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
  have hT : LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (-(k : ℤ)) =
      (LaurentPolynomial.T ((n - k : ℕ) : ℤ) : LaurentPolynomial ℂ) := by
    rw [← LaurentPolynomial.T_add, Nat.cast_sub hkn, sub_eq_add_neg]
  linear_combination (LaurentPolynomial.C (p.coeff k)) * hT.symm

/-- The CMV Laurent polynomials $\psi_{2n}(z) = z^n \Phi_{2n}(1/z)$ and
$\psi_{2n+1}(z) = z^{-n} \Phi_{2n+1}(z)$ in $\mathbb{C}[T; T^{-1}]$ (`\label{psi_def}`,
Eq. (3.7)). -/
def cmvPsi (a : ℕ → ℂ) (n : ℕ) : LaurentPolynomial ℂ :=
  if Even n then
    LaurentPolynomial.T ((n / 2 : ℕ) : ℤ) * (opucRecPhi a n).toLaurent.invert
  else
    LaurentPolynomial.T (-((n / 2 : ℕ) : ℤ)) * (opucRecPhi a n).toLaurent

/-- Complex function evaluation $\psi_n(z)$ of the CMV Laurent polynomial (`\label{psi_def}`,
Eq. (3.7)). -/
def cmvPsiFun (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  laurentEval (cmvPsi a n) z

theorem cmvPsiFun_def (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    cmvPsiFun a n z = laurentEval (cmvPsi a n) z := rfl

theorem cmvPsiFun_eq_def (a : ℕ → ℂ) (n : ℕ) :
    cmvPsiFun a n = laurentEval (cmvPsi a n) := rfl

@[simp, grind =]
theorem cmvPsi_zero (a : ℕ → ℂ) : cmvPsi a 0 = 1 := by
  simp [cmvPsi]

@[simp, grind =]
theorem cmvPsiFun_zero (a : ℕ → ℂ) (z : ℂ) : cmvPsiFun a 0 z = 1 := by
  simp [cmvPsiFun]

theorem cmvPsi_two_mul (a : ℕ → ℂ) (n : ℕ) :
    cmvPsi a (2 * n) =
      LaurentPolynomial.T (n : ℤ) * (opucRecPhi a (2 * n)).toLaurent.invert := by
  rw [cmvPsi, ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul n)).elim,
    Nat.mul_div_right n two_pos]

theorem cmvPsi_two_mul_add_one (a : ℕ → ℂ) (n : ℕ) :
    cmvPsi a (2 * n + 1) =
      LaurentPolynomial.T (-(n : ℤ)) * (opucRecPhi a (2 * n + 1)).toLaurent := by
  have hnot : ¬Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [cmvPsi, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, hdiv]

theorem cmvPsi_one (a : ℕ → ℂ) :
    cmvPsi a 1 = LaurentPolynomial.T 1 - LaurentPolynomial.C (a 0) := by
  have h := cmvPsi_two_mul_add_one a 0
  simp only [mul_zero, zero_add, Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero, one_mul,
    opucRecPhi_one, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C] at h
  exact h

/-- Pointwise formula $\psi_{2n}(z) = z^n \Phi_{2n}(1/z)$ (`\label{psi_def}`, Eq. (3.7)). -/
theorem cmvPsiFun_two_mul (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    cmvPsiFun a (2 * n) z = z ^ n * (opucRecPhi a (2 * n)).eval z⁻¹ := by
  rw [cmvPsiFun, cmvPsi_two_mul, laurentEval_mul _ _ hz, laurentEval_T, zpow_natCast,
    laurentEval_invert, laurentEval_toLaurent]

/-- Pointwise formula $\psi_{2n+1}(z) = z^{-n} \Phi_{2n+1}(z)$ (`\label{psi_def}`, Eq. (3.7)). -/
theorem cmvPsiFun_two_mul_add_one (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    cmvPsiFun a (2 * n + 1) z = z ^ (-(n : ℤ)) * (opucRecPhi a (2 * n + 1)).eval z := by
  rw [cmvPsiFun, cmvPsi_two_mul_add_one, laurentEval_mul _ _ hz, laurentEval_T,
    laurentEval_toLaurent]

/-- Representation of $\psi_{2n}$ via the reversed OPUC $\Phi_{2n}^*$:
$\psi_{2n}(z) = z^{-n} \Phi_{2n}^*(z)$. -/
theorem cmvPsi_two_mul_eq_opucRecPhiStar (a : ℕ → ℂ) (n : ℕ) :
    cmvPsi a (2 * n) =
      LaurentPolynomial.T (-(n : ℤ)) * (opucRecPhiStar a (2 * n)).toLaurent := by
  rw [opucRecPhiStar, toLaurent_polyRev (natDegree_opucRecPhi_le a (2 * n)), ← mul_assoc,
    ← LaurentPolynomial.T_add, cmvPsi_two_mul]
  congr 2
  push_cast
  ring

/-- Fundamental even CMV step:
$\psi_{2(n+1)}(z) = \psi_{2n+1}(1/z) - a_{2n+1} \psi_{2n+1}(z)$. -/
theorem cmvPsi_even_step (a : ℕ → ℂ) (n : ℕ) :
    cmvPsi a (2 * (n + 1)) =
      (cmvPsi a (2 * n + 1)).invert -
        LaurentPolynomial.C (a (2 * n + 1)) * cmvPsi a (2 * n + 1) := by
  have h1 : cmvPsi a (2 * (n + 1)) =
      LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) * (opucRecPhiStar a (2 * n + 2)).toLaurent :=
    cmvPsi_two_mul_eq_opucRecPhiStar a (n + 1)
  have h2 : (opucRecPhiStar a (2 * n + 1)).toLaurent =
      LaurentPolynomial.T ((2 * n + 1 : ℕ) : ℤ) * (opucRecPhi a (2 * n + 1)).toLaurent.invert :=
    toLaurent_polyRev (natDegree_opucRecPhi_le a (2 * n + 1))
  rw [h1, opucRecPhiStar_succ, map_sub, map_mul, map_mul, h2, Polynomial.toLaurent_X,
    Polynomial.toLaurent_C, cmvPsi_two_mul_add_one, map_mul,
    LaurentPolynomial.invert_T, neg_neg]
  have hT1 : LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) *
      LaurentPolynomial.T ((2 * n + 1 : ℕ) : ℤ) = (LaurentPolynomial.T (n : ℤ) :
        LaurentPolynomial ℂ) := by
    rw [← LaurentPolynomial.T_add]
    congr 1
    push_cast
    ring
  have hT2 : LaurentPolynomial.T (-((n + 1 : ℕ) : ℤ)) * LaurentPolynomial.T 1 =
      (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial ℂ) := by
    rw [← LaurentPolynomial.T_add]
    congr 1
    push_cast
    ring
  linear_combination ((opucRecPhi a (2 * n + 1)).toLaurent.invert) * hT1 -
    (LaurentPolynomial.C (a (2 * n + 1)) * (opucRecPhi a (2 * n + 1)).toLaurent) * hT2

/-- Fundamental odd CMV step:
$\psi_{2n+1}(z) = z \psi_{2n}(1/z) - a_{2n} \psi_{2n}(z)$. -/
theorem cmvPsi_odd_step (a : ℕ → ℂ) (n : ℕ) :
    cmvPsi a (2 * n + 1) =
      LaurentPolynomial.T 1 * (cmvPsi a (2 * n)).invert -
        LaurentPolynomial.C (a (2 * n)) * cmvPsi a (2 * n) := by
  rw [cmvPsi_two_mul_add_one, opucRecPhi_succ, map_sub, map_mul, map_mul,
    Polynomial.toLaurent_X, Polynomial.toLaurent_C, mul_sub, ← mul_assoc,
    mul_left_comm (LaurentPolynomial.T (-(n : ℤ))) (LaurentPolynomial.C (a (2 * n))),
    ← cmvPsi_two_mul_eq_opucRecPhiStar, cmvPsi_two_mul, map_mul, LaurentPolynomial.invert_T,
    laurent_invert_invert]
  ring

/-- Pointwise norm identity $\psi_n(z) \psi_n(z^{-1}) = \Phi_n(z) \Phi_n(z^{-1})$ for $z \ne 0$,
explaining why $\psi_n$ and $\Phi_n$ share the same normalization constants $h_n$ in Eqs. (3.4)
and (3.8). -/
theorem cmvPsiFun_mul_inv (a : ℕ → ℂ) (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    cmvPsiFun a n z * cmvPsiFun a n z⁻¹ =
      (opucRecPhi a n).eval z * (opucRecPhi a n).eval z⁻¹ := by
  have hzinv : z⁻¹ ≠ 0 := inv_ne_zero hz
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [cmvPsiFun_two_mul a k hz, cmvPsiFun_two_mul a k hzinv, inv_inv, inv_pow]
    have hpow : z ^ k * (z ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero k hz)
    linear_combination ((opucRecPhi a (2 * k)).eval z * (opucRecPhi a (2 * k)).eval z⁻¹) * hpow
  · rw [cmvPsiFun_two_mul_add_one a k hz, cmvPsiFun_two_mul_add_one a k hzinv, inv_zpow,
      zpow_neg, inv_inv]
    have hpow : (z ^ (k : ℤ))⁻¹ * z ^ (k : ℤ) = 1 := inv_mul_cancel₀ (zpow_ne_zero _ hz)
    linear_combination
      ((opucRecPhi a (2 * k + 1)).eval z * (opucRecPhi a (2 * k + 1)).eval z⁻¹) * hpow

/-- Unit-circle orthogonality pairing
$\int_{-\pi}^{\pi} f(e^{i\theta}) g(e^{-i\theta}) \rho(\theta)\, d\theta$
(`\label{ort_real}`, Eqs. (3.4) and (3.8)). -/
def unitCircleInner (ρ : ℝ → ℝ) (f g : ℂ → ℂ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi,
    f (Complex.exp (Complex.I * θ)) * g (Complex.exp (-Complex.I * θ)) * (ρ θ : ℂ)

/-- Equality of the diagonal unit-circle inner products of $\psi_n$ and $\Phi_n$ against any weight
$\rho(\theta)$ (`\label{ort_real}`, Eqs. (3.4) and (3.8)). -/
theorem unitCircleInner_cmvPsi_self (ρ : ℝ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    unitCircleInner ρ (cmvPsiFun a n) (cmvPsiFun a n) =
      unitCircleInner ρ (fun z ↦ (opucRecPhi a n).eval z) (fun z ↦ (opucRecPhi a n).eval z) := by
  dsimp only [unitCircleInner]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * θ) = (Complex.exp (Complex.I * θ))⁻¹ := by
    rw [← Complex.exp_neg, neg_mul]
  rw [hexp, cmvPsiFun_mul_inv a n (Complex.exp_ne_zero _)]

end Papers.arxiv_2507_03862
