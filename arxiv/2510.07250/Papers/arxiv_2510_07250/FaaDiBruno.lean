module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# 1D Faà di Bruno Formula, Bell Polynomial Bounds, and Elementary Analytic Helpers

This module establishes the 1D Faà di Bruno formula in terms of partial ordinary Bell polynomials
`ordBellPoly`, multinomial-type and partition-tuple cardinality bounds, and elementary factorial,
exponential, affine-derivative, and improper-integral helpers used across the Gaussian-source
reduction proofs in `arXiv:2510.07250`.

## Main declarations

- `nat_le_exp`, `two_mul_nat_le_exp`, `doubleFactorial_two_mul_nat`, `doubleFactorial_two_mul_eq`,
  `factorial_div_doubleFactorial_eq`, `factorial_div_doubleFactorial_le`,
  `tendsto_atTop_atBot_zero_of_integrable_deriv`, `iteratedDeriv_comp_affine`: elementary
  factorial/double-factorial identities, linear-exponential bounds, boundary vanishing of
  $C^1 \cap L^1$ functions with $L^1$ derivative, and affine-composition iterated derivatives.
- `partitionTuples`, `mem_partitionTuples`, `card_partitionTuples_le_two_pow`,
  `card_partitionTuples_le_pow_div_factorial`, `card_partitionTuples_le`,
  `card_partitionTuples_le_exp_two_sqrt_two`, `card_partitionTuples_le_exp_pi_sqrt`,
  `ordBellPoly_le_sum_Icc_pow`, `ordBellPoly_le_sum_Icc_pow_max`,
  `sum_range_ordBellPoly_div_factorial_le`, `sum_Icc_ordBellPoly_le`: partition-tuple
  cardinality bounds (`≤ 2^{n-1} ≤ n^n / n! ≤ e^n` and Hardy–Ramanujan `≤ e^{2√2 √n} ≤ e^{π√n}`)
  and multinomial-type upper bounds for `ordBellPoly`.
- `iteratedDeriv_comp_eq_sum_bell`, `iteratedDeriv_comp_eq_sum_Icc_bell`,
  `iteratedDeriv_exp_neg_comp`, `iteratedDeriv_gaussian_comp`: exact 1D Faà di Bruno expansion via
  `ordBellPoly` and specializations to $\tau^{-1}\exp(-h(t))$ and standard Gaussian composition.

## Source correspondence

- `proofs/proof-thm-1.tex`,
  `proofs/proof-thm-2.tex`, and
  `appendix.tex`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2510_07250

/-! ### Elementary combinatorics, exponential, and calculus helpers -/

/-- Natural-number linear bound by the exponential: `n ≤ exp n`. -/
theorem nat_le_exp (n : ℕ) : (n : ℝ) ≤ Real.exp n := by
  linarith [Real.add_one_le_exp (n : ℝ)]

/-- Doubled natural-number bound by the exponential: `2 * k ≤ exp k`. -/
theorem two_mul_nat_le_exp (k : ℕ) : 2 * (k : ℝ) ≤ Real.exp k := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  nlinarith [sq_nonneg ((k : ℝ) - 1)]

/-- Even double factorial identity in `ℕ`: `(2 * k)‼ = 2 ^ k * k !`. -/
theorem doubleFactorial_two_mul_nat (k : ℕ) : (2 * k)‼ = 2 ^ k * k ! :=
  Nat.doubleFactorial_two_mul k

/-- Even double factorial identity in `ℝ`: `((2 * k)‼ : ℝ) = 2 ^ k * (k ! : ℝ)`. -/
theorem doubleFactorial_two_mul_eq (k : ℕ) :
    (((2 * k)‼ : ℕ) : ℝ) = (2 : ℝ) ^ k * (k ! : ℝ) := by
  exact_mod_cast Nat.doubleFactorial_two_mul k

/-- Factorial over even double factorial equals the preceding odd double factorial. -/
theorem factorial_div_doubleFactorial_eq (k : ℕ) :
    ((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ) = (((2 * k - 1)‼ : ℕ) : ℝ) := by
  cases k with
  | zero => norm_num
  | succ m =>
    have hnat : (2 * (m + 1))! = (2 * (m + 1))‼ * (2 * (m + 1) - 1)‼ := by
      simpa [Nat.mul_add] using Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    have hpos : (((2 * (m + 1))‼ : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast : ((2 * (m + 1))! : ℝ) =
        (((2 * (m + 1))‼ : ℕ) : ℝ) * (((2 * (m + 1) - 1)‼ : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hcast, mul_div_cancel_left₀ _ hpos]

private lemma odd_doubleFactorial_le_two_mul_pow : ∀ k : ℕ, (2 * k - 1)‼ ≤ (2 * k) ^ k
  | 0 | 1 => by norm_num
  | m + 2 => by
    have ih := odd_doubleFactorial_le_two_mul_pow (m + 1)
    have hstep : 2 * (m + 2) - 1 = (2 * m + 1) + 2 := by omega
    calc (2 * (m + 2) - 1)‼
        = (2 * m + 3) * (2 * (m + 1) - 1)‼ := by rw [hstep, Nat.doubleFactorial_add_two]; rfl
      _ ≤ (2 * (m + 2)) * (2 * (m + 1)) ^ (m + 1) := Nat.mul_le_mul (by omega) ih
      _ ≤ (2 * (m + 2)) * (2 * (m + 2)) ^ (m + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) (m + 1))
      _ = (2 * (m + 2)) ^ (m + 2) := by rw [← pow_succ']

/-- Upper bound `(2 * k)! / (2 * k)‼ ≤ (2 * k) ^ k`. -/
theorem factorial_div_doubleFactorial_le (k : ℕ) :
    ((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ) ≤ (2 * (k : ℝ)) ^ k := by
  rw [factorial_div_doubleFactorial_eq]
  exact_mod_cast odd_doubleFactorial_le_two_mul_pow k

/-- A `C^1` function on `ℝ` integrable together with its derivative vanishes at `±∞` and has
zero total derivative integral. -/
theorem tendsto_atTop_atBot_zero_of_integrable_deriv {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hint : Integrable f volume)
    (hdint : Integrable (deriv f) volume) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) ∧ (∫ t : ℝ, deriv f t) = 0 := by
  have hderiv : ∀ t : ℝ, HasDerivAt f (deriv f t) t :=
    fun t ↦ (hf.differentiable one_ne_zero t).hasDerivAt
  exact ⟨MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun t _ ↦ hderiv t) hdint.integrableOn hint.integrableOn,
    MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (fun t _ ↦ hderiv t) hdint.integrableOn hint.integrableOn,
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hdint hint⟩

/-- Iterated derivative of an affine composition `t ↦ h (a * t + b)`. -/
theorem iteratedDeriv_comp_affine {h : ℝ → ℝ} (hh : ContDiff ℝ ⊤ h) (n : ℕ) (a b x : ℝ) :
    iteratedDeriv n (fun t ↦ h (a * t + b)) x = a ^ n * iteratedDeriv n h (a * x + b) := by
  have hshift : ContDiff ℝ n (fun z : ℝ ↦ h (z + b)) :=
    (hh.of_le le_top).comp (contDiff_id.add contDiff_const)
  rw [show (fun t : ℝ ↦ h (a * t + b)) = fun t ↦ (fun z : ℝ ↦ h (z + b)) (a * t) from rfl,
    congr_fun (iteratedDeriv_comp_const_mul hshift a) x,
    congr_fun (iteratedDeriv_comp_add_const n h b) (a * x)]

/-! ### Partial ordinary Bell polynomials (`ordBellPoly`) -/

/-- Partial ordinary Bell polynomial $B_{n, k}(b_1, b_2, \dots)$ defined by the standard
composition recurrence: $B_{0, 0} = 1$, $B_{n+1, 0} = 0$, $B_{0, k+1} = 0$, and
$B_{n+1, k+1}(b) = \sum_{j=1}^{n+1} b_j B_{n+1-j, k}(b)$. -/
def ordBellPoly {R : Type*} [Semiring R] : ℕ → ℕ → (ℕ → R) → R
  | 0, 0, _ => 1
  | _ + 1, 0, _ => 0
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, b => ∑ j ∈ Finset.Icc 1 (n + 1), b j * ordBellPoly (n + 1 - j) k b

@[simp]
theorem ordBellPoly_zero_zero {R : Type*} [Semiring R] (b : ℕ → R) :
    ordBellPoly 0 0 b = 1 := rfl

@[simp]
theorem ordBellPoly_succ_zero {R : Type*} [Semiring R] (n : ℕ) (b : ℕ → R) :
    ordBellPoly (n + 1) 0 b = 0 := rfl

@[simp]
theorem ordBellPoly_zero_succ {R : Type*} [Semiring R] (k : ℕ) (b : ℕ → R) :
    ordBellPoly 0 (k + 1) b = 0 := rfl

theorem ordBellPoly_succ_succ {R : Type*} [Semiring R] (n k : ℕ) (b : ℕ → R) :
    ordBellPoly (n + 1) (k + 1) b =
      ∑ j ∈ Finset.Icc 1 (n + 1), b j * ordBellPoly (n + 1 - j) k b := rfl

theorem ordBellPoly_eq_zero_of_lt {R : Type*} [Semiring R] :
    ∀ {n k : ℕ}, n < k → ∀ b : ℕ → R, ordBellPoly n k b = 0
  | 0, 0, h, _ => absurd h (lt_irrefl 0)
  | _ + 1, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _, b => ordBellPoly_zero_succ _ b
  | n + 1, k + 1, h, b => by
    rw [ordBellPoly_succ_succ]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [ordBellPoly_eq_zero_of_lt (by omega) b, mul_zero]

@[simp]
theorem ordBellPoly_self {R : Type*} [Semiring R] :
    ∀ (n : ℕ) (b : ℕ → R), ordBellPoly n n b = b 1 ^ n
  | 0, _ => by simp [ordBellPoly_zero_zero]
  | n + 1, b => by
    rw [ordBellPoly_succ_succ, Finset.sum_eq_single 1]
    · simp [ordBellPoly_self n b, pow_succ']
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      rw [ordBellPoly_eq_zero_of_lt (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩) h

theorem ordBellPoly_congr {R : Type*} [Semiring R] :
    ∀ {n k : ℕ} {b c : ℕ → R}, (∀ j, 1 ≤ j → j ≤ n → b j = c j) →
      ordBellPoly n k b = ordBellPoly n k c
  | 0, 0, _, _, _ => rfl
  | _ + 1, 0, _, _, _ => rfl
  | 0, _ + 1, _, _, _ => rfl
  | n + 1, k + 1, b, c, h => by
    simp only [ordBellPoly_succ_succ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [h j hj.1 hj.2, ordBellPoly_congr fun m hm1 hm2 ↦ h m hm1 (by omega)]

theorem ordBellPoly_pow_mul {R : Type*} [CommSemiring R] :
    ∀ (n k : ℕ) (r : R) (b : ℕ → R),
      ordBellPoly n k (fun j ↦ r ^ j * b j) = r ^ n * ordBellPoly n k b
  | 0, 0, r, _ => by simp
  | _ + 1, 0, _, _ => by simp
  | 0, _ + 1, _, _ => by simp
  | n + 1, k + 1, r, b => by
    rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [ordBellPoly_pow_mul (n + 1 - j) k r b]
    have hpow : r ^ j * r ^ (n + 1 - j) = r ^ (n + 1) := by
      rw [← pow_add, Nat.add_sub_of_le hj.2]
    calc r ^ j * b j * (r ^ (n + 1 - j) * ordBellPoly (n + 1 - j) k b)
        = (r ^ j * r ^ (n + 1 - j)) * (b j * ordBellPoly (n + 1 - j) k b) := by ring
      _ = r ^ (n + 1) * (b j * ordBellPoly (n + 1 - j) k b) := by rw [hpow]

theorem ordBellPoly_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    ∀ {n k : ℕ} {b : ℕ → R}, (∀ m, 1 ≤ m → m ≤ n → 0 ≤ b m) → 0 ≤ ordBellPoly n k b
  | 0, 0, _, _ => zero_le_one
  | _ + 1, 0, _, _ => le_rfl
  | 0, _ + 1, _, _ => le_rfl
  | n + 1, k + 1, b, hb => by
    rw [ordBellPoly_succ_succ]
    exact Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hb j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
        (ordBellPoly_nonneg fun m hm1 hm2 ↦ hb m hm1 (by omega))

theorem ordBellPoly_le_of_le {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    ∀ {n k : ℕ} {b c : ℕ → R}, (∀ j, 1 ≤ j → j ≤ n → 0 ≤ b j ∧ b j ≤ c j) →
      ordBellPoly n k b ≤ ordBellPoly n k c
  | 0, 0, _, _, _ => le_rfl
  | _ + 1, 0, _, _, _ => le_rfl
  | 0, _ + 1, _, _, _ => le_rfl
  | n + 1, k + 1, b, c, h => by
    simp only [ordBellPoly_succ_succ]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hb0 : 0 ≤ b j := (h j hj.1 hj.2).1
    have hbc : b j ≤ c j := (h j hj.1 hj.2).2
    have hrec0 : 0 ≤ ordBellPoly (n + 1 - j) k b :=
      ordBellPoly_nonneg fun m hm1 hm2 ↦ (h m hm1 (by omega)).1
    have hrec : ordBellPoly (n + 1 - j) k b ≤ ordBellPoly (n + 1 - j) k c :=
      ordBellPoly_le_of_le fun m hm1 hm2 ↦ h m hm1 (by omega)
    exact mul_le_mul hbc hrec hrec0 (hb0.trans hbc)

theorem abs_ordBellPoly_le :
    ∀ (n k : ℕ) (b : ℕ → ℝ), |ordBellPoly n k b| ≤ ordBellPoly n k (fun j ↦ |b j|)
  | 0, 0, _ => by simp
  | _ + 1, 0, _ => by simp
  | 0, _ + 1, _ => by simp
  | n + 1, k + 1, b => by
    simp only [ordBellPoly_succ_succ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_ordBellPoly_le (n + 1 - j) k b) (abs_nonneg _)

theorem coeff_pow_sum_Icc_of_le {R : Type*} [CommSemiring R] (b : ℕ → R) :
    ∀ {M n : ℕ}, n ≤ M → ∀ k : ℕ,
      ((∑ j ∈ Finset.Icc 1 M, Polynomial.C (b j) * Polynomial.X ^ j) ^ k).coeff n =
        ordBellPoly n k b := by
  intro M n hn k
  induction k generalizing n with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    cases n with
    | zero => simp
    | succ m => simp
  | succ k ih =>
    rw [pow_succ', Polynomial.coeff_mul]
    have hsum : ∀ x ∈ Finset.antidiagonal n,
        (∑ j ∈ Finset.Icc 1 M, Polynomial.C (b j) * Polynomial.X ^ j).coeff x.1 *
          ((∑ j ∈ Finset.Icc 1 M, Polynomial.C (b j) * Polynomial.X ^ j) ^ k).coeff x.2 =
        if 1 ≤ x.1 ∧ x.1 ≤ n then b x.1 * ordBellPoly x.2 k b else 0 := fun x hx ↦ by
      rw [Finset.mem_antidiagonal] at hx
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h1 : 1 ≤ x.1 ∧ x.1 ≤ n
      · rw [ite_eq_left h1, Finset.sum_eq_single x.1]
        · rw [ite_eq_left rfl, ih (by omega)]
        · intro j _ hne; exact ite_eq_right (Ne.symm hne)
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨h1.1, h1.2.trans hn⟩) hmem
      · rw [ite_eq_right h1, Finset.sum_eq_zero, zero_mul]
        intro j hj; rw [Finset.mem_Icc] at hj
        exact ite_eq_right fun (hjeq : x.1 = j) ↦ h1 ⟨by omega, by omega⟩
    rw [Finset.sum_congr rfl hsum]
    cases n with
    | zero =>
      rw [ordBellPoly_zero_succ]
      refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right (by omega)
    | succ m =>
      rw [ordBellPoly_succ_succ]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
        exact Finset.mem_Icc.mpr hx.2
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx₁ hx₂
        exact Prod.ext h (by omega)
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨(j, m + 1 - j), Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr (by omega), hj⟩, rfl⟩
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
        rw [show m + 1 - x.1 = x.2 by omega]

theorem ordBellPoly_eq_sum_tuples {R : Type*} [CommSemiring R] :
    ∀ (n k : ℕ) (b : ℕ → R),
      ordBellPoly n k b =
        ∑ c ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun c ↦ ∑ i, c i = n),
          ∏ i, b (c i)
  | 0, 0, b => by
    have hfilt : ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 1 0).filter
        (fun c ↦ ∑ i, c i = 0)) = {Fin.elim0} := by
      ext c
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ ⟨fun i ↦ Fin.elim0 i, by simp⟩⟩
    rw [ordBellPoly_zero_zero, hfilt, Finset.sum_singleton]; simp
  | n + 1, 0, b => by
    have hfilt : ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 1 (n + 1)).filter
        (fun c ↦ ∑ i, c i = n + 1)) = ∅ := by
      ext c; simp
    rw [ordBellPoly_succ_zero, hfilt, Finset.sum_empty]
  | 0, k + 1, b => by
    have hfilt : ((Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc 1 0).filter
        (fun c ↦ ∑ i, c i = 0)) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.notMem_empty,
        iff_false, not_and]
      intro h
      have h1 := (h 0).1
      have h2 := (h 0).2
      omega
    rw [ordBellPoly_zero_succ, hfilt, Finset.sum_empty]
  | n + 1, k + 1, b => by
    rw [ordBellPoly_succ_succ]
    simp_rw [ordBellPoly_eq_sum_tuples]
    let S := (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc 1 (n + 1)).filter
      (fun c ↦ ∑ i, c i = n + 1)
    let T := (Finset.Icc 1 (n + 1)).sigma fun j ↦
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 (n + 1 - j)).filter
        (fun c ↦ ∑ i, c i = n + 1 - j)
    have hbij : ∑ p ∈ T, b p.1 * ∏ i : Fin k, b (p.2 i) = ∑ c ∈ S, ∏ i : Fin (k + 1), b (c i) := by
      refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [T, Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_Icc] at hp
        simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨fun i ↦ ?_, ?_⟩
        · cases i using Fin.cases with
          | zero => simpa using hp.1
          | succ r =>
            have hr := hp.2.1 r
            simp only [Fin.cons_succ]
            omega
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [hp.2.2]
          omega
      · intro p₁ _ p₂ _ h
        have h0 : p₁.1 = p₂.1 := by simpa using congr_fun h 0
        have htail : p₁.2 = p₂.2 := funext fun r ↦ by simpa using congr_fun h r.succ
        exact Sigma.ext h0 (heq_of_eq htail)
      · intro c hc
        simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hc
        have hsum_tail : ∑ r : Fin k, c r.succ = n + 1 - c 0 := by
          have h := hc.2
          rw [Fin.sum_univ_succ] at h
          omega
        refine ⟨⟨c 0, fun r ↦ c r.succ⟩, ?_, ?_⟩
        · simp only [T, Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
            Finset.mem_Icc]
          refine ⟨hc.1 0, ⟨fun r ↦ ?_, hsum_tail⟩⟩
          have hle : c r.succ ≤ ∑ j : Fin k, c j.succ :=
            Finset.single_le_sum (f := fun j : Fin k ↦ c j.succ)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
          exact ⟨(hc.1 r.succ).1, by omega⟩
        · ext i
          cases i using Fin.cases with
          | zero => simp
          | succ r => simp
      · intro p _
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
    rw [← hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]

theorem ordBellPoly_const_one {R : Type*} [CommSemiring R] :
    ∀ {n k : ℕ}, 1 ≤ n → 1 ≤ k →
      ordBellPoly n k (fun _ ↦ (1 : R)) = ((n - 1).choose (k - 1) : R)
  | 0, _, hn, _ => by omega
  | _, 0, _, hk => by omega
  | n + 1, 1, _, _ => by
    rw [ordBellPoly_succ_succ]
    have h1 : ∀ j ∈ Finset.Icc 1 (n + 1),
        (1 : R) * ordBellPoly (n + 1 - j) 0 (fun _ ↦ 1) =
          if j = n + 1 then (1 : R) else 0 := fun j hj ↦ by
      rw [one_mul]
      by_cases hjn : j = n + 1
      · subst hjn; simp
      · have hpos : ∃ m, n + 1 - j = m + 1 :=
          ⟨n - j, by have := (Finset.mem_Icc.mp hj).2; omega⟩
        rcases hpos with ⟨m, hm⟩
        rw [hm, ordBellPoly_succ_zero, ite_eq_right hjn]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.Icc 1 (n + 1)) (n + 1)]
    simp
  | n + 1, k + 2, _, _ => by
    rw [ordBellPoly_succ_succ]
    have hterm : ∀ j ∈ Finset.Icc 1 (n + 1),
        (1 : R) * ordBellPoly (n + 1 - j) (k + 1) (fun _ ↦ 1) =
          if j ≤ n then (((n - j).choose k : ℕ) : R) else 0 := fun j hj ↦ by
      rw [one_mul]
      rw [Finset.mem_Icc] at hj
      by_cases hjn : j ≤ n
      · rw [ite_eq_left hjn]
        have h := ordBellPoly_const_one (R := R) (n := n + 1 - j) (k := k + 1)
          (by omega) (by omega)
        simpa [show n + 1 - j - 1 = n - j by omega] using h
      · have hjeq : j = n + 1 := by omega
        subst hjeq
        rw [ite_eq_right hjn, Nat.sub_self, ordBellPoly_zero_succ]
    rw [Finset.sum_congr rfl hterm]
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp)]
    simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte, zero_add]
    have hclean : ∑ j ∈ Finset.Icc 1 n, (if j ≤ n then (((n - j).choose k : ℕ) : R) else 0) =
        ∑ j ∈ Finset.Icc 1 n, (((n - j).choose k : ℕ) : R) :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_Icc.mp hj).2
    rw [hclean]
    have hshift : ∑ j ∈ Finset.Icc 1 n, ((n - j).choose k : R) =
        ∑ m ∈ Finset.range n, (m.choose k : R) := by
      refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨n - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hchoose : ∀ m : ℕ, ∑ i ∈ Finset.range m, i.choose k = m.choose (k + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
    rw [hshift, ← Nat.cast_sum, hchoose]
    simp

/-! ### Partition tuples and partial ordinary Bell polynomial bounds -/

/-- Finite set of nonnegative integer partition tuples `m : Fin n → ℕ` satisfying
`∑ j : Fin n, (j + 1) * m_j = n`. -/
def partitionTuples (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
    fun m ↦ ∑ j : Fin n, (j.1 + 1) * m j = n

/-- Membership characterization for `partitionTuples`. -/
@[simp]
theorem mem_partitionTuples {n : ℕ} {m : Fin n → ℕ} :
    m ∈ partitionTuples n ↔ ∑ j : Fin n, (j.1 + 1) * m j = n := by
  simp only [partitionTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum j
  have hle : m j ≤ (j.1 + 1) * m j := Nat.le_mul_of_pos_left (m j) (Nat.succ_pos j.1)
  have hle_sum : (j.1 + 1) * m j ≤ ∑ i : Fin n, (i.1 + 1) * m i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le ((i.1 + 1) * m i)) (Finset.mem_univ j)
  omega

private lemma list_ofFn_getD_eq {L : List ℕ} {k : ℕ} (hk : L.length = k) :
    List.ofFn (fun i : Fin k ↦ L.getD i.1 1) = L :=
  List.ext_getElem (by simp [hk]) fun i hi₁ hi₂ ↦ by
    simp [List.getD_eq_getElem?_getD, hi₂]

private def toPartList {n : ℕ} (m : Fin n → ℕ) : List ℕ :=
  (List.finRange n).flatMap fun j ↦ List.replicate (m j) (j.1 + 1)

private lemma mem_toPartList_pos {n : ℕ} (m : Fin n → ℕ) : ∀ x ∈ toPartList m, 1 ≤ x := by
  intro x hx; simp only [toPartList, List.mem_flatMap, List.mem_replicate] at hx
  rcases hx with ⟨j, _, _, rfl⟩; exact Nat.succ_pos j.1

private lemma length_toPartList {n : ℕ} (m : Fin n → ℕ) :
    (toPartList m).length = ∑ j : Fin n, m j := by
  have aux : ∀ l : List (Fin n),
      (l.flatMap fun j ↦ List.replicate (m j) (j.1 + 1)).length = (l.map m).sum := fun l ↦ by
    induction l with
    | nil => rfl
    | cons j js ih => simp [List.flatMap_cons, ih]
  rw [toPartList, aux, ← Fin.sum_ofFn]; simp [List.ofFn_eq_map]

private lemma sum_toPartList {n : ℕ} (m : Fin n → ℕ) :
    (toPartList m).sum = ∑ j : Fin n, (j.1 + 1) * m j := by
  have aux : ∀ l : List (Fin n),
      (l.flatMap fun j ↦ List.replicate (m j) (j.1 + 1)).sum =
        (l.map fun j ↦ (j.1 + 1) * m j).sum := fun l ↦ by
    induction l with
    | nil => rfl
    | cons j js ih => simp [List.flatMap_cons, smul_eq_mul, mul_comm (m j), ih]
  rw [toPartList, aux, ← Fin.sum_ofFn]; simp [List.ofFn_eq_map]

private lemma count_toPartList {n : ℕ} (m : Fin n → ℕ) (k : Fin n) :
    (toPartList m).count (k.1 + 1) = m k := by
  have aux : ∀ l : List (Fin n), l.Nodup →
      (l.flatMap fun j ↦ List.replicate (m j) (j.1 + 1)).count (k.1 + 1) =
        if k ∈ l then m k else 0 := fun l hn ↦ by
    induction l with
    | nil => simp
    | cons j js ih =>
      rw [List.nodup_cons] at hn
      simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hn.2,
        List.mem_cons]
      by_cases hkj : k = j
      · subst hkj; simp [hn.1]
      · have hne : (j.1 + 1 == k.1 + 1) = false :=
          beq_false_of_ne fun h ↦ hkj (Fin.ext (by omega))
        rw [hne]; simp [hkj]
  rw [toPartList, aux (List.finRange n) (List.nodup_finRange n),
    ite_eq_left (List.mem_finRange k)]

private def bellTuples (n k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun c ↦ ∑ i, c i = n)

private lemma mem_bellTuples_iff {n k : ℕ} {c : Fin k → ℕ} :
    c ∈ bellTuples n k ↔ (∀ i, 1 ≤ c i ∧ c i ≤ n) ∧ ∑ i, c i = n := by
  simp [bellTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Cardinality bound for partition tuples: `|(partitionTuples n)| ≤ 2 ^ (n - 1)` for `n ≥ 1`. -/
theorem card_partitionTuples_le_two_pow {n : ℕ} (hn : 1 ≤ n) :
    (partitionTuples n).card ≤ 2 ^ (n - 1) := by
  let compFin : (Fin n → ℕ) → (k : ℕ) × (Fin (k + 1) → ℕ) :=
    fun m ↦ ⟨(toPartList m).length - 1, fun i ↦ (toPartList m).getD i.1 1⟩
  let T : Finset ((k : ℕ) × (Fin (k + 1) → ℕ)) :=
    (Finset.range n).sigma fun k ↦ bellTuples n (k + 1)
  have hlen_pos : ∀ m : Fin n → ℕ,
      ∑ j : Fin n, (j.1 + 1) * m j = n → 1 ≤ (toPartList m).length := by
    intro m hm'; cases h : toPartList m with
    | nil => have h0 := sum_toPartList m; rw [h, hm'] at h0; simp at h0; omega
    | cons _ _ => simp
  have hmaps : ∀ m ∈ partitionTuples n, compFin m ∈ T := by
    intro m hm; rw [mem_partitionTuples] at hm
    have hsumL : (toPartList m).sum = n := (sum_toPartList m).trans hm
    have hpos := hlen_pos m hm
    have hlen_le : (toPartList m).length ≤ n := by
      calc (toPartList m).length = ∑ j : Fin n, m j := length_toPartList m
        _ ≤ ∑ j : Fin n, (j.1 + 1) * m j :=
            Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (m j) (Nat.succ_pos j.1)
        _ = n := hm
    have hlen_eq : (compFin m).1 + 1 = (toPartList m).length := by dsimp [compFin]; omega
    have hofFn : List.ofFn (compFin m).2 = toPartList m := list_ofFn_getD_eq hlen_eq.symm
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by omega), mem_bellTuples_iff.mpr ⟨?_, ?_⟩⟩
    · intro i
      have hmem : (compFin m).2 i ∈ toPartList m := by
        rw [← hofFn]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
      exact ⟨mem_toPartList_pos m _ hmem, hsumL ▸ List.le_sum_of_mem hmem⟩
    · rw [← Fin.sum_ofFn, hofFn, hsumL]
  have hinj : Set.InjOn compFin (partitionTuples n) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, mem_partitionTuples] at hm₁ hm₂
    have hp₁ := hlen_pos m₁ hm₁; have hp₂ := hlen_pos m₂ hm₂
    have h1 : List.ofFn (compFin m₁).2 = toPartList m₁ :=
      list_ofFn_getD_eq (by dsimp [compFin]; omega)
    have h2 : List.ofFn (compFin m₂).2 = toPartList m₂ :=
      list_ofFn_getD_eq (by dsimp [compFin]; omega)
    have hlist : toPartList m₁ = toPartList m₂ := by
      rw [← h1, ← h2]
      exact congr_arg (fun p : (k : ℕ) × (Fin (k + 1) → ℕ) ↦ List.ofFn p.2) heq
    ext j; rw [← count_toPartList m₁ j, hlist, count_toPartList m₂ j]
  have hTcard : T.card = 2 ^ (n - 1) := by
    rw [Finset.card_sigma]
    have hterm : ∀ k ∈ Finset.range n, (bellTuples n (k + 1)).card = (n - 1).choose k := by
      intro k _
      have h1 := ordBellPoly_eq_sum_tuples n (k + 1) (fun _ ↦ (1 : ℕ))
      have h2 := ordBellPoly_const_one (R := ℕ) hn (Nat.succ_pos k)
      simp only [Finset.prod_const_one, Finset.sum_const, smul_eq_mul, mul_one] at h1
      change ordBellPoly n (k + 1) (fun _ ↦ 1) = (bellTuples n (k + 1)).card at h1
      simpa using h1.symm.trans h2
    rw [Finset.sum_congr rfl hterm]
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact Nat.sum_range_choose (n - 1)
  exact (Finset.card_le_card_of_injOn compFin hmaps hinj).trans hTcard.le

private lemma two_pow_pred_le_pow_div_factorial :
    ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (n - 1) ≤ (n : ℝ) ^ n / (n ! : ℝ)
  | 0, hn => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := two_pow_pred_le_pow_div_factorial (n + 1) (by omega)
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hbern : (2 : ℝ) ≤ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
      have h := one_add_mul_le_pow (a := ((n + 1 : ℕ) : ℝ)⁻¹)
        (by linarith [inv_nonneg.mpr hn1.le]) (n + 1)
      have hc : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn1.ne'
      rw [show ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 + ((n + 1 : ℕ) : ℝ)⁻¹ by
        rw [show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring, add_div,
          div_self hn1.ne', one_div]]
      linarith
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (n + 2) =
        ((n + 2 : ℕ) : ℝ) ^ (n + 1) * ((n + 2 : ℕ) : ℝ) := pow_succ _ (n + 1)
    have hfac_cast : (((n + 2)! : ℕ) : ℝ) =
        ((n + 2 : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    calc (2 : ℝ) ^ ((n + 2) - 1)
        = 2 * (2 : ℝ) ^ ((n + 1) - 1) := by
          rw [show (n + 2) - 1 = ((n + 1) - 1) + 1 by omega, pow_succ']
      _ ≤ (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) *
            (((n + 1 : ℕ) : ℝ) ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)) :=
          mul_le_mul hbern ih (by positivity) (by positivity)
      _ = ((n + 2 : ℕ) : ℝ) ^ (n + 2) / (((n + 2)! : ℕ) : ℝ) := by
          rw [hpow, hfac_cast, div_pow]; field_simp

/-- Partition-tuple cardinality bound `|(partitionTuples n)| ≤ n ^ n / n!` for `n ≥ 1`. -/
theorem card_partitionTuples_le_pow_div_factorial {n : ℕ} (hn : 1 ≤ n) :
    ((partitionTuples n).card : ℝ) ≤ (n : ℝ) ^ n / (n ! : ℝ) :=
  (show ((partitionTuples n).card : ℝ) ≤ (2 : ℝ) ^ (n - 1) by
    exact_mod_cast card_partitionTuples_le_two_pow hn).trans
    (two_pow_pred_le_pow_div_factorial n hn)

/-- Partition-tuple cardinality bound `|(partitionTuples n)| ≤ exp n`. -/
theorem card_partitionTuples_le (n : ℕ) : ((partitionTuples n).card : ℝ) ≤ Real.exp n := by
  cases n with
  | zero =>
    have hcard : (partitionTuples 0).card ≤ ({Fin.elim0} : Finset (Fin 0 → ℕ)).card :=
      Finset.card_le_card fun m _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim m Fin.elim0)
    have hcast : ((partitionTuples 0).card : ℝ) ≤ 1 := by simpa using hcard
    simpa using hcast
  | succ m =>
    have hterm : ((m + 1 : ℕ) : ℝ) ^ (m + 1) / (((m + 1)! : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.range (m + 2), ((m + 1 : ℕ) : ℝ) ^ i / (i ! : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ i / (i ! : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) i) (Nat.cast_nonneg i !))
        (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1)))
    exact (card_partitionTuples_le_pow_div_factorial (Nat.succ_pos m)).trans
      (hterm.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (m + 1)) (m + 2)))

/-- Multinomial-type upper bound for `ordBellPoly` on nonnegative sequences:
`ordBellPoly n k b ≤ (∑ j ∈ Finset.Icc 1 n, b j) ^ k`. -/
theorem ordBellPoly_le_sum_Icc_pow {n k : ℕ} {b : ℕ → ℝ}
    (hb : ∀ j ∈ Finset.Icc 1 n, 0 ≤ b j) :
    ordBellPoly n k b ≤ (∑ j ∈ Finset.Icc 1 n, b j) ^ k := by
  rw [ordBellPoly_eq_sum_tuples, Finset.sum_pow']
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c hc _ ↦ ?_
  exact Finset.prod_nonneg fun i _ ↦ hb (c i) (Fintype.mem_piFinset.mp hc i)

/-- Uniform-in-`k` upper bound for `ordBellPoly` when `k ≤ n`:
`ordBellPoly n k b ≤ max 1 ((∑ j ∈ Finset.Icc 1 n, b j) ^ n)`. -/
theorem ordBellPoly_le_sum_Icc_pow_max {n k : ℕ} {b : ℕ → ℝ}
    (hb : ∀ j ∈ Finset.Icc 1 n, 0 ≤ b j) (hk : k ≤ n) :
    ordBellPoly n k b ≤ max 1 ((∑ j ∈ Finset.Icc 1 n, b j) ^ n) := by
  set S : ℝ := ∑ j ∈ Finset.Icc 1 n, b j
  have hS0 : 0 ≤ S := Finset.sum_nonneg hb
  refine (ordBellPoly_le_sum_Icc_pow hb).trans ?_
  rcases le_or_gt S 1 with hS1 | hS1
  · exact (pow_le_one₀ hS0 hS1).trans (le_max_left 1 _)
  · exact (pow_le_pow_right₀ hS1.le hk).trans (le_max_right 1 _)

/-- Direct sum bound over `k ∈ Finset.Icc 1 n` for `ordBellPoly`. -/
theorem sum_Icc_ordBellPoly_le {n : ℕ} {b : ℕ → ℝ}
    (hb : ∀ j ∈ Finset.Icc 1 n, 0 ≤ b j) :
    ∑ k ∈ Finset.Icc 1 n, ordBellPoly n k b ≤
      Real.exp n * max 1 ((∑ j ∈ Finset.Icc 1 n, b j) ^ n) := by
  set M : ℝ := max 1 ((∑ j ∈ Finset.Icc 1 n, b j) ^ n)
  have hsum : ∑ k ∈ Finset.Icc 1 n, ordBellPoly n k b ≤ ∑ _k ∈ Finset.Icc 1 n, M :=
    Finset.sum_le_sum fun k hk ↦ ordBellPoly_le_sum_Icc_pow_max hb (Finset.mem_Icc.mp hk).2
  have hcard : (∑ _k ∈ Finset.Icc 1 n, M) = (n : ℝ) * M := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  exact hsum.trans (hcard ▸ mul_le_mul_of_nonneg_right (nat_le_exp n) (by positivity))

/-- Factorial-weighted sum bound over `k ∈ Finset.Icc 1 n` for `ordBellPoly`. -/
theorem sum_range_ordBellPoly_div_factorial_le {n : ℕ} {b : ℕ → ℝ}
    (hb : ∀ j ∈ Finset.Icc 1 n, 0 ≤ b j) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k ! : ℝ)) * ordBellPoly n k b ≤
      Real.exp n * max 1 ((∑ j ∈ Finset.Icc 1 n, b j) ^ n) := by
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_Icc_ordBellPoly_le hb)
  rw [Finset.mem_Icc] at hk
  have hnonneg : 0 ≤ ordBellPoly n k b :=
    ordBellPoly_nonneg fun m hm1 hmn ↦ hb m (Finset.mem_Icc.mpr ⟨hm1, hmn⟩)
  exact mul_le_of_le_one_left hnonneg
    (div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos k) (by positivity))

/-! ### Exact 1D Faà di Bruno formula via `ordBellPoly` -/

private lemma hasDerivAt_ordBellPoly_scaled {h : ℝ → ℝ} (hh : ContDiff ℝ ⊤ h)
    (n k : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ ordBellPoly n k (fun j ↦ iteratedDeriv j h t / (j ! : ℝ)))
      (((n + 1 : ℕ) : ℝ) * ordBellPoly (n + 1) k (fun j ↦ iteratedDeriv j h x / (j ! : ℝ)) -
        (k : ℝ) * iteratedDeriv 1 h x *
          ordBellPoly n (k - 1) (fun j ↦ iteratedDeriv j h x / (j ! : ℝ))) x := by
  let a : ℝ → ℕ → ℝ := fun t j ↦ iteratedDeriv j h t / (j ! : ℝ)
  have ha1 : a x 1 = iteratedDeriv 1 h x := by simp [a]
  have hda : ∀ j : ℕ, HasDerivAt (fun t ↦ a t j) (((j + 1 : ℕ) : ℝ) * a x (j + 1)) x := by
    intro j
    have hd := ((hh.differentiable_iteratedDeriv j (by simp) x).hasDerivAt).div_const (j ! : ℝ)
    rw [← iteratedDeriv_succ] at hd
    have hfac : iteratedDeriv (j + 1) h x / (j ! : ℝ) = ((j + 1 : ℕ) : ℝ) * a x (j + 1) := by
      simp only [a, Nat.factorial_succ, Nat.cast_mul]; field_simp
    exact hfac ▸ hd
  change HasDerivAt (fun t ↦ ordBellPoly n k (a t))
    (((n + 1 : ℕ) : ℝ) * ordBellPoly (n + 1) k (a x) -
      (k : ℝ) * iteratedDeriv 1 h x * ordBellPoly n (k - 1) (a x)) x
  induction k generalizing n with
  | zero =>
    have hconst : (fun t ↦ ordBellPoly n 0 (a t)) = fun _ ↦ ordBellPoly n 0 (a x) := by
      ext t; cases n <;> simp
    rw [hconst]; simpa using hasDerivAt_const x (ordBellPoly n 0 (a x))
  | succ m ih =>
    cases n with
    | zero =>
      have hconst : (fun t ↦ ordBellPoly 0 (m + 1) (a t)) = fun _ ↦ 0 := by
        ext t; exact ordBellPoly_zero_succ m (a t)
      have hrhs : ((0 + 1 : ℕ) : ℝ) * ordBellPoly (0 + 1) (m + 1) (a x) -
          ((m + 1 : ℕ) : ℝ) * iteratedDeriv 1 h x * ordBellPoly 0 (m + 1 - 1) (a x) = 0 := by
        cases m with
        | zero => simp [ha1]
        | succ m' =>
          rw [Nat.add_sub_cancel, ordBellPoly_eq_zero_of_lt (by omega), ordBellPoly_zero_succ]; ring
      rw [hconst, hrhs]; exact hasDerivAt_const x 0
    | succ n' =>
      have hfun : (fun t ↦ ordBellPoly (n' + 1) (m + 1) (a t)) =
          fun t ↦ ∑ j ∈ Finset.Icc 1 (n' + 1), a t j * ordBellPoly (n' + 1 - j) m (a t) :=
        funext fun t ↦ ordBellPoly_succ_succ n' m (a t)
      have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 (n' + 1)) fun j _ ↦
        (hda j).mul (ih (n' + 1 - j))
      rw [hfun]; convert hsum using 1
      let S₁ : ℝ := ∑ j ∈ Finset.Icc 1 (n' + 1),
        ((j + 1 : ℕ) : ℝ) * a x (j + 1) * ordBellPoly (n' + 1 - j) m (a x)
      let S₂ : ℝ := ∑ j ∈ Finset.Icc 1 (n' + 1),
        a x j * (((n' + 2 - j : ℕ) : ℝ) * ordBellPoly (n' + 2 - j) m (a x))
      let S₃ : ℝ := ∑ j ∈ Finset.Icc 1 (n' + 1),
        a x j * ((m : ℝ) * iteratedDeriv 1 h x * ordBellPoly (n' + 1 - j) (m - 1) (a x))
      have hcongr : ∀ j ∈ Finset.Icc 1 (n' + 1),
          ((j + 1 : ℕ) : ℝ) * a x (j + 1) * ordBellPoly (n' + 1 - j) m (a x) +
            a x j * (((n' + 1 - j + 1 : ℕ) : ℝ) * ordBellPoly (n' + 1 - j + 1) m (a x) -
              (m : ℝ) * iteratedDeriv 1 h x * ordBellPoly (n' + 1 - j) (m - 1) (a x)) =
          ((j + 1 : ℕ) : ℝ) * a x (j + 1) * ordBellPoly (n' + 1 - j) m (a x) +
            (a x j * (((n' + 2 - j : ℕ) : ℝ) * ordBellPoly (n' + 2 - j) m (a x)) -
              a x j * ((m : ℝ) * iteratedDeriv 1 h x *
                ordBellPoly (n' + 1 - j) (m - 1) (a x))) := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        rw [show n' + 1 - j + 1 = n' + 2 - j by omega, mul_sub]
      have hS1 : S₁ + a x 1 * ordBellPoly (n' + 1) m (a x) =
          ∑ r ∈ Finset.Icc 1 (n' + 2), (r : ℝ) * a x r * ordBellPoly (n' + 2 - r) m (a x) := by
        have hIcc : Finset.Icc 1 (n' + 2) = insert 1 (Finset.Icc 2 (n' + 2)) := by
          ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have htail : S₁ = ∑ r ∈ Finset.Icc 2 (n' + 2),
            (r : ℝ) * a x r * ordBellPoly (n' + 2 - r) m (a x) := by
          refine Finset.sum_bij (fun j _ ↦ j + 1)
            (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
            (fun _ _ _ _ heq ↦ by omega)
            (fun r hr ↦ ⟨r - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hr; omega),
              by rw [Finset.mem_Icc] at hr; omega⟩)
            (fun j _ ↦ by rw [show n' + 2 - (j + 1) = n' + 1 - j by omega])
        rw [htail]; simp [add_comm]
      have hS2 : S₂ = ∑ r ∈ Finset.Icc 1 (n' + 2),
          ((n' + 2 - r : ℕ) : ℝ) * a x r * ordBellPoly (n' + 2 - r) m (a x) := by
        symm; rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n' + 2)]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hS12 : S₁ + a x 1 * ordBellPoly (n' + 1) m (a x) + S₂ =
          ((n' + 2 : ℕ) : ℝ) * ordBellPoly (n' + 2) (m + 1) (a x) := by
        rw [hS1, hS2, ← Finset.sum_add_distrib, ordBellPoly_succ_succ (n' + 1) m (a x),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr2 := (Finset.mem_Icc.mp hr).2
        have hrsum : (r : ℝ) + ((n' + 2 - r : ℕ) : ℝ) = ((n' + 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le hr2
        calc (r : ℝ) * a x r * ordBellPoly (n' + 2 - r) m (a x) +
              ((n' + 2 - r : ℕ) : ℝ) * a x r * ordBellPoly (n' + 2 - r) m (a x)
            = ((r : ℝ) + ((n' + 2 - r : ℕ) : ℝ)) *
                (a x r * ordBellPoly (n' + 2 - r) m (a x)) := by ring
          _ = ((n' + 2 : ℕ) : ℝ) * (a x r * ordBellPoly (n' + 2 - r) m (a x)) := by rw [hrsum]
      have hS3 : S₃ = (m : ℝ) * iteratedDeriv 1 h x * ordBellPoly (n' + 1) m (a x) := by
        cases m with
        | zero => simp [S₃]
        | succ m' =>
          have heq : S₃ = ∑ j ∈ Finset.Icc 1 (n' + 1),
              ((m' + 1 : ℕ) : ℝ) * iteratedDeriv 1 h x *
                (a x j * ordBellPoly (n' + 1 - j) m' (a x)) :=
            Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.add_sub_cancel]; ring
          rw [heq, ← Finset.mul_sum, ← ordBellPoly_succ_succ]
      symm
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← add_sub_assoc]
      change S₁ + S₂ - S₃ =
        ((n' + 1 + 1 : ℕ) : ℝ) * ordBellPoly (n' + 1 + 1) (m + 1) (a x) -
          ((m + 1 : ℕ) : ℝ) * iteratedDeriv 1 h x * ordBellPoly (n' + 1) (m + 1 - 1) (a x)
      rw [show n' + 1 + 1 = n' + 2 by omega, Nat.add_sub_cancel, ← hS12, hS3, ← ha1]
      push_cast; ring

/-- **1D Faà di Bruno formula** via partial ordinary Bell polynomials `ordBellPoly`. -/
theorem iteratedDeriv_comp_eq_sum_bell {g h : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    (hh : ContDiff ℝ ⊤ h) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t ↦ g (h t)) x =
      (n ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (iteratedDeriv k g (h x) / (k ! : ℝ)) *
          ordBellPoly n k (fun j ↦ iteratedDeriv j h x / (j ! : ℝ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let a : ℝ → ℕ → ℝ := fun t j ↦ iteratedDeriv j h t / (j ! : ℝ)
    let G : ℝ → ℕ → ℝ := fun t k ↦ iteratedDeriv k g (h t) / (k ! : ℝ)
    have hfun : iteratedDeriv n (fun t ↦ g (h t)) =
        fun t ↦ (n ! : ℝ) * ∑ k ∈ Finset.range (n + 1), G t k * ordBellPoly n k (a t) :=
      funext fun t ↦ ih t
    have hdG : ∀ k : ℕ, HasDerivAt (fun t ↦ G t k)
        (((k + 1 : ℕ) : ℝ) * G x (k + 1) * iteratedDeriv 1 h x) x := by
      intro k
      have hd1 := ((hg.differentiable_iteratedDeriv k (by simp) (h x)).hasDerivAt.comp x
        (hh.differentiable (by simp) x).hasDerivAt).div_const (k ! : ℝ)
      rw [← iteratedDeriv_succ, ← iteratedDeriv_one] at hd1
      have hfac : iteratedDeriv (k + 1) g (h x) * iteratedDeriv 1 h x / (k ! : ℝ) =
          ((k + 1 : ℕ) : ℝ) * G x (k + 1) * iteratedDeriv 1 h x := by
        simp only [G, Nat.factorial_succ, Nat.cast_mul]; field_simp
      exact hfac ▸ hd1
    have hderiv_tot := (HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ ↦
      (hdG k).mul (hasDerivAt_ordBellPoly_scaled hh n k x)).const_mul (n ! : ℝ)
    have hd := hderiv_tot.deriv
    simp only [Pi.mul_apply] at hd
    let T : ℕ → ℝ := fun k ↦ (k : ℝ) * G x k * iteratedDeriv 1 h x * ordBellPoly n (k - 1) (a x)
    have hTn1 : T (n + 1) =
        ((n + 1 : ℕ) : ℝ) * G x (n + 1) * ordBellPoly (n + 1) (n + 1) (a x) := by
      have ha1 : a x 1 = iteratedDeriv 1 h x := by simp [a]
      simp only [T, Nat.add_sub_cancel, ordBellPoly_self, ha1]; rw [pow_succ']; ring
    have hsum_eq : (n ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        ((((k + 1 : ℕ) : ℝ) * G x (k + 1) * iteratedDeriv 1 h x) * ordBellPoly n k (a x) +
          G x k * (((n + 1 : ℕ) : ℝ) * ordBellPoly (n + 1) k (a x) -
            (k : ℝ) * iteratedDeriv 1 h x * ordBellPoly n (k - 1) (a x))) =
        ((n + 1)! : ℝ) * ∑ k ∈ Finset.range (n + 2), G x k * ordBellPoly (n + 1) k (a x) := by
      have hterm : ∀ k : ℕ,
          (((k + 1 : ℕ) : ℝ) * G x (k + 1) * iteratedDeriv 1 h x) * ordBellPoly n k (a x) +
            G x k * (((n + 1 : ℕ) : ℝ) * ordBellPoly (n + 1) k (a x) -
              (k : ℝ) * iteratedDeriv 1 h x * ordBellPoly n (k - 1) (a x)) =
            ((n + 1 : ℕ) : ℝ) * (G x k * ordBellPoly (n + 1) k (a x)) + (T (k + 1) - T k) := by
        intro k; simp only [T, Nat.add_sub_cancel]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_range_sub T, show T 0 = 0 by simp [T],
        sub_zero, hTn1, ← Finset.mul_sum, Nat.factorial_succ, Nat.cast_mul, Finset.sum_range_succ]
      ring
    rw [iteratedDeriv_succ, hfun, hd, hsum_eq]

/-- `Finset.Icc 1 n` form of the 1D Faà di Bruno formula for `1 ≤ n`. -/
theorem iteratedDeriv_comp_eq_sum_Icc_bell {g h : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    (hh : ContDiff ℝ ⊤ h) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    iteratedDeriv n (fun t ↦ g (h t)) x =
      (n ! : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (iteratedDeriv k g (h x) / (k ! : ℝ)) *
          ordBellPoly n k (fun j ↦ iteratedDeriv j h x / (j ! : ℝ)) := by
  rw [iteratedDeriv_comp_eq_sum_bell hg hh n x]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ', ordBellPoly_succ_zero, mul_zero, add_zero]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by rw [Finset.mem_range] at hk; omega⟩)
    (fun _ _ _ _ heq ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ rfl)

private lemma iteratedDeriv_exp_neg_const_mul (τ : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ τ⁻¹ * Real.exp (-t)) u = τ⁻¹ * (-1 : ℝ) ^ k * Real.exp (-u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun t : ℝ ↦ τ⁻¹ * Real.exp (-t)) =
        fun t ↦ τ⁻¹ * (-1 : ℝ) ^ k * Real.exp (-t) := funext ih
    have hd : HasDerivAt (fun t : ℝ ↦ τ⁻¹ * (-1 : ℝ) ^ k * Real.exp (-t))
        (τ⁻¹ * (-1 : ℝ) ^ (k + 1) * Real.exp (-u)) u := by
      convert ((hasDerivAt_neg u).exp).const_mul (τ⁻¹ * (-1 : ℝ) ^ k) using 1
      rw [pow_succ']; ring
    rw [iteratedDeriv_succ, hfun, hd.deriv]

/-- Specialization of Faà di Bruno to `t ↦ τ⁻¹ * Real.exp (-h t)`. -/
theorem iteratedDeriv_exp_neg_comp {h : ℝ → ℝ} (hh : ContDiff ℝ ⊤ h) (τ : ℝ) (n : ℕ)
    (x : ℝ) :
    iteratedDeriv n (fun t ↦ τ⁻¹ * Real.exp (-h t)) x =
      (n ! : ℝ) * (τ⁻¹ * Real.exp (-h x)) * ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k / (k ! : ℝ)) *
          ordBellPoly n k (fun j ↦ iteratedDeriv j h x / (j ! : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ τ⁻¹ * Real.exp (-u)
  have hg : ContDiff ℝ ⊤ g := contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)
  rw [iteratedDeriv_comp_eq_sum_bell hg hh n x, mul_assoc]; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_exp_neg_const_mul]; ring

/-- Specialization of Faà di Bruno to standard Gaussian composition
`t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h t ^ 2 / 2))`. -/
theorem iteratedDeriv_gaussian_comp {h : ℝ → ℝ} (hh : ContDiff ℝ ⊤ h) (n : ℕ) (x : ℝ) :
    iteratedDeriv n
        (fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h t ^ 2 / 2))) x =
      (n ! : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h x ^ 2 / 2)) *
        ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ k * Polynomial.aeval (h x) (Polynomial.hermite k) / (k ! : ℝ)) *
            ordBellPoly n k (fun j ↦ iteratedDeriv j h x / (j ! : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))
  have hg : ContDiff ℝ ⊤ g :=
    contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2).neg)
  rw [iteratedDeriv_comp_eq_sum_bell hg hh n x, mul_assoc, mul_assoc]; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hgk : iteratedDeriv k g (h x) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ((-1 : ℝ) ^ k * Polynomial.aeval (h x) (Polynomial.hermite k) *
          Real.exp (-(h x ^ 2 / 2))) := by
    rw [show g = fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) from rfl,
      iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian k (h x)]
  rw [hgk]; ring

/-! ### Elementary Hardy–Ramanujan subexponential bound on `(partitionTuples n).card` -/

private lemma sum_range_one_div_add_one_sq_le_two (M : ℕ) :
    ∑ r ∈ Finset.range M, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 2 := by
  cases M with
  | zero => norm_num
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / ((0 : ℝ) + 1) ^ 2 = 1 := by norm_num
    have hle : ∑ r ∈ Finset.range m, (1 : ℝ) / (((r + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        ∑ r ∈ Finset.range m, ((1 : ℝ) / ((r : ℝ) + 1) - (1 : ℝ) / ((r : ℝ) + 2)) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have h1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      push_cast
      have hdiff : (1 : ℝ) / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2) =
          1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
        field_simp [h1.ne', h2.ne']
        ring
      rw [show (r : ℝ) + 1 + 1 = (r : ℝ) + 2 by ring, hdiff,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htel : ∑ r ∈ Finset.range m,
        ((1 : ℝ) / ((r : ℝ) + 1) - (1 : ℝ) / ((r : ℝ) + 2)) =
        1 - (1 : ℝ) / ((m : ℝ) + 1) := by
      have h := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) m
      simpa only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one,
        show ∀ k : ℕ, (k : ℝ) + 1 + 1 = (k : ℝ) + 2 from fun _ ↦ by ring] using h
    have hrem : 0 ≤ (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    simp only [Nat.cast_zero, zero_add, one_pow, div_one] at h0 ⊢
    linarith

private lemma summable_one_div_add_one_sq :
    Summable (fun r : ℕ ↦ (1 : ℝ) / ((r : ℝ) + 1) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) sum_range_one_div_add_one_sq_le_two

private lemma tsum_one_div_add_one_sq_le_two :
    (∑' r : ℕ, (1 : ℝ) / ((r : ℝ) + 1) ^ 2) ≤ 2 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) sum_range_one_div_add_one_sq_le_two

private lemma geom_sum_range_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ (1 - r)⁻¹ := by
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  rw [← one_div, le_div_iff₀ hsub]
  have hmul : (∑ k ∈ Finset.range m, r ^ k) * (1 - r) = 1 - r ^ m := by
    have h := mul_geom_sum r m
    linarith
  linarith [pow_nonneg hr0 m]

private lemma exp_neg_div_one_sub_le_inv {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) / (1 - Real.exp (-u)) ≤ u⁻¹ := by
  have hexp1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hid : Real.exp (-u) / (1 - Real.exp (-u)) = (Real.exp u - 1)⁻¹ := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos u).ne']
  rw [hid, inv_le_inv₀ (by linarith) hu]
  linarith

/-- Elementary Erdős-style Hardy–Ramanujan upper bound
`|(partitionTuples n)| ≤ exp (2 * √2 * √n)` for all `n : ℕ`. -/
theorem card_partitionTuples_le_exp_two_sqrt_two (n : ℕ) :
    ((partitionTuples n).card : ℝ) ≤ Real.exp (2 * Real.sqrt 2 * Real.sqrt n) := by
  cases n with
  | zero =>
    have hcard : (partitionTuples 0).card ≤ ({Fin.elim0} : Finset (Fin 0 → ℕ)).card :=
      Finset.card_le_card fun m _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim m Fin.elim0)
    have hcast : ((partitionTuples 0).card : ℝ) ≤ 1 := by simpa using hcard
    simpa using hcast
  | succ m =>
    let n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let t : ℝ := Real.sqrt (2 / (n : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let x : ℝ := Real.exp (-t)
    have hx_pos : 0 < x := Real.exp_pos (-t)
    have hx_lt1 : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)
    have hcard_mul : ((partitionTuples n).card : ℝ) * x ^ n ≤
        ∏ j : Fin n, (1 - x ^ (j.1 + 1))⁻¹ := by
      have hterm_eq : ∀ u ∈ partitionTuples n,
          ∏ j : Fin n, (x ^ (j.1 + 1)) ^ (u j) = x ^ n := fun u hu ↦ by
        rw [mem_partitionTuples] at hu
        simp_rw [← pow_mul]
        rw [Finset.prod_pow_eq_pow_sum, hu]
      have hsum_pt : ((partitionTuples n).card : ℝ) * x ^ n =
          ∑ u ∈ partitionTuples n, ∏ j : Fin n, (x ^ (j.1 + 1)) ^ (u j) := by
        calc ((partitionTuples n).card : ℝ) * x ^ n
            = ∑ _u ∈ partitionTuples n, x ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ u ∈ partitionTuples n, ∏ j : Fin n, (x ^ (j.1 + 1)) ^ (u j) :=
              Finset.sum_congr rfl fun u hu ↦ (hterm_eq u hu).symm
      let pSet : Finset (Fin n → Fin (n + 1)) :=
        Finset.univ.filter fun u ↦ (∑ j : Fin n, (j.1 + 1) * (u j : ℕ)) = n
      have hsum_bij : ∑ u ∈ partitionTuples n, ∏ j : Fin n, (x ^ (j.1 + 1)) ^ (u j) =
          ∑ u ∈ pSet, ∏ j : Fin n, (x ^ (j.1 + 1)) ^ (u j : ℕ) := by
        refine Finset.sum_bij
          (fun u hu ↦ fun j ↦ ⟨u j, Finset.mem_range.mp
            (Fintype.mem_piFinset.mp (Finset.filter_subset _ _ hu) j)⟩)
          ?_ ?_ ?_ ?_
        · intro u hu
          rw [mem_partitionTuples] at hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        · intro u₁ _ u₂ _ h
          funext j
          exact congrArg Fin.val (congrFun h j)
        · intro v hv
          rw [Finset.mem_filter] at hv
          refine ⟨fun j ↦ (v j : ℕ), mem_partitionTuples.mpr hv.2, ?_⟩
          funext j
          rfl
        · intro _ _
          rfl
      have hsum_le : ∑ u ∈ pSet, ∏ j : Fin n, (x ^ (j.1 + 1)) ^ (u j : ℕ) ≤
          ∑ u : Fin n → Fin (n + 1), ∏ j : Fin n, (x ^ (j.1 + 1)) ^ (u j : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      have hprod_sum : ∑ u : Fin n → Fin (n + 1), ∏ j : Fin n, (x ^ (j.1 + 1)) ^ (u j : ℕ) =
          ∏ j : Fin n, ∑ k ∈ Finset.range (n + 1), (x ^ (j.1 + 1)) ^ k := by
        have hps :=
          (Fintype.prod_sum fun (j : Fin n) (k : Fin (n + 1)) ↦ (x ^ (j.1 + 1)) ^ (k : ℕ)).symm
        refine hps.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
        exact Fin.sum_univ_eq_sum_range (fun k ↦ (x ^ (j.1 + 1)) ^ k) (n + 1)
      have hprod_le : ∏ j : Fin n, ∑ k ∈ Finset.range (n + 1), (x ^ (j.1 + 1)) ^ k ≤
          ∏ j : Fin n, (1 - x ^ (j.1 + 1))⁻¹ := by
        gcongr with j _
        exact geom_sum_range_le_inv (pow_nonneg hx_pos.le _)
          (pow_lt_one₀ hx_pos.le hx_lt1 (Nat.succ_ne_zero j.1)) _
      exact hsum_pt.trans_le (hsum_bij ▸ hsum_le.trans (hprod_sum.trans_le hprod_le))
    have hinv_exp : ∀ j : Fin n, (1 - x ^ (j.1 + 1))⁻¹ =
        Real.exp (-Real.log (1 - x ^ (j.1 + 1))) := fun j ↦ by
      have h1 : 0 < 1 - x ^ (j.1 + 1) :=
        sub_pos.mpr (pow_lt_one₀ hx_pos.le hx_lt1 (Nat.succ_ne_zero j.1))
      rw [Real.exp_neg, Real.exp_log h1]
    have hhs : ∀ j : Fin n, HasSum
        (fun r : ℕ ↦ (x ^ (j.1 + 1)) ^ (r + 1) / ((r : ℝ) + 1))
        (-Real.log (1 - x ^ (j.1 + 1))) := fun j ↦ by
      have habs : |x ^ (j.1 + 1)| < 1 := by
        rw [abs_of_pos (pow_pos hx_pos _)]
        exact pow_lt_one₀ hx_pos.le hx_lt1 (Nat.succ_ne_zero j.1)
      simpa using Real.hasSum_pow_div_log_of_abs_lt_one habs
    have hlog_sum : ∑ j : Fin n, (-Real.log (1 - x ^ (j.1 + 1))) =
        ∑' r : ℕ, ∑ j : Fin n, (x ^ (j.1 + 1)) ^ (r + 1) / ((r : ℝ) + 1) := by
      have h1 : ∑ j ∈ (Finset.univ : Finset (Fin n)), (-Real.log (1 - x ^ (j.1 + 1))) =
          ∑ j ∈ (Finset.univ : Finset (Fin n)),
            ∑' r : ℕ, (x ^ (j.1 + 1)) ^ (r + 1) / ((r : ℝ) + 1) :=
        Finset.sum_congr rfl fun j _ ↦ (hhs j).tsum_eq.symm
      rw [h1, ← Summable.tsum_finsetSum fun j _ ↦ (hhs j).summable]
    have hterm_r : ∀ r : ℕ, (∑ j : Fin n, (x ^ (j.1 + 1)) ^ (r + 1) / ((r : ℝ) + 1)) ≤
        t⁻¹ * (1 / ((r : ℝ) + 1) ^ 2) := fun r ↦ by
      let y : ℝ := x ^ (r + 1)
      have hy0 : 0 < y := pow_pos hx_pos _
      have hy1 : y < 1 := pow_lt_one₀ hx_pos.le hx_lt1 (Nat.succ_ne_zero r)
      have hrew : ∑ j : Fin n, (x ^ (j.1 + 1)) ^ (r + 1) / ((r : ℝ) + 1) =
          ((r : ℝ) + 1)⁻¹ * (y * ∑ j ∈ Finset.range n, y ^ j) := by
        have hpow : ∀ j : Fin n, (x ^ (j.1 + 1)) ^ (r + 1) = y * y ^ j.1 := fun j ↦ by
          dsimp only [y]
          rw [← pow_mul, mul_comm (j.1 + 1) (r + 1), pow_mul, pow_succ']
        simp_rw [hpow, div_eq_inv_mul, ← Finset.mul_sum]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ y ^ k)]
      have hsum_y : y * ∑ j ∈ Finset.range n, y ^ j ≤ y / (1 - y) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (geom_sum_range_le_inv hy0.le hy1 n) hy0.le
      have hy_eq : y = Real.exp (-(((r : ℝ) + 1) * t)) := by
        dsimp [y, x]
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hdiv_le : y / (1 - y) ≤ (((r : ℝ) + 1) * t)⁻¹ := by
        rw [hy_eq]
        exact exp_neg_div_one_sub_le_inv (by positivity)
      calc ∑ j : Fin n, (x ^ (j.1 + 1)) ^ (r + 1) / ((r : ℝ) + 1)
          = ((r : ℝ) + 1)⁻¹ * (y * ∑ j ∈ Finset.range n, y ^ j) := hrew
        _ ≤ ((r : ℝ) + 1)⁻¹ * ((((r : ℝ) + 1) * t)⁻¹) :=
            mul_le_mul_of_nonneg_left (hsum_y.trans hdiv_le) (by positivity)
        _ = t⁻¹ * (1 / ((r : ℝ) + 1) ^ 2) := by
            field_simp [ht_pos.ne']
    have hsum_r_summ : Summable fun r : ℕ ↦
        ∑ j : Fin n, (x ^ (j.1 + 1)) ^ (r + 1) / ((r : ℝ) + 1) :=
      summable_sum fun j _ ↦ (hhs j).summable
    have hbound_log : ∑ j : Fin n, (-Real.log (1 - x ^ (j.1 + 1))) ≤ 2 / t := by
      rw [hlog_sum]
      calc (∑' r : ℕ, ∑ j : Fin n, (x ^ (j.1 + 1)) ^ (r + 1) / ((r : ℝ) + 1))
          ≤ ∑' r : ℕ, t⁻¹ * (1 / ((r : ℝ) + 1) ^ 2) :=
            Summable.tsum_le_tsum hterm_r hsum_r_summ (summable_one_div_add_one_sq.mul_left _)
        _ = t⁻¹ * ∑' r : ℕ, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 := tsum_mul_left
        _ ≤ t⁻¹ * 2 := mul_le_mul_of_nonneg_left tsum_one_div_add_one_sq_le_two (by positivity)
        _ = 2 / t := by ring
    have hcard_exp : ((partitionTuples n).card : ℝ) ≤ Real.exp ((n : ℝ) * t + 2 / t) := by
      have hxn_pos : 0 < x ^ n := pow_pos hx_pos n
      have hxn_inv : (x ^ n)⁻¹ = Real.exp ((n : ℝ) * t) := by
        dsimp [x]
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1
        ring
      have hprod_eq : ∏ j : Fin n, (1 - x ^ (j.1 + 1))⁻¹ =
          Real.exp (∑ j : Fin n, (-Real.log (1 - x ^ (j.1 + 1)))) := by
        simp_rw [hinv_exp, Real.exp_sum]
      have hle1 : ((partitionTuples n).card : ℝ) * x ^ n ≤ Real.exp (2 / t) :=
        hcard_mul.trans (hprod_eq ▸ Real.exp_le_exp.mpr hbound_log)
      calc ((partitionTuples n).card : ℝ)
          = (((partitionTuples n).card : ℝ) * x ^ n) * (x ^ n)⁻¹ := by
            field_simp [hxn_pos.ne']
        _ ≤ Real.exp (2 / t) * Real.exp ((n : ℝ) * t) :=
            mul_le_mul_of_nonneg_right hle1 (by positivity) |>.trans_eq (by rw [hxn_inv])
        _ = Real.exp ((n : ℝ) * t + 2 / t) := by rw [← Real.exp_add, add_comm]
    have hexp_eq : (n : ℝ) * t + 2 / t = 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      have htsq : t ^ 2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
      have h1 : (n : ℝ) * t = Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        conv_lhs =>
          arg 1
          rw [← Real.sqrt_sq hn_pos.le]
        dsimp only [t]
        rw [← Real.sqrt_mul (sq_nonneg _),
          show (n : ℝ) ^ 2 * (2 / (n : ℝ)) = 2 * (n : ℝ) by field_simp [hn_pos.ne'],
          Real.sqrt_mul zero_le_two]
      have h2 : 2 / t = Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        have h2s : (n : ℝ) * t * t = 2 := by
          rw [mul_assoc, ← sq, htsq]; field_simp [hn_pos.ne']
        calc 2 / t = ((n : ℝ) * t * t) / t := by rw [h2s]
          _ = (n : ℝ) * t := by field_simp [ht_pos.ne']
          _ = Real.sqrt 2 * Real.sqrt (n : ℝ) := h1
      linarith
    exact hcard_exp.trans_eq (congrArg Real.exp hexp_eq)

/-- Elementary Hardy–Ramanujan upper bound `|(partitionTuples n)| ≤ exp (π * √n)` for all
`n : ℕ`. -/
theorem card_partitionTuples_le_exp_pi_sqrt (n : ℕ) :
    ((partitionTuples n).card : ℝ) ≤ Real.exp (Real.pi * Real.sqrt n) := by
  refine (card_partitionTuples_le_exp_two_sqrt_two n).trans (Real.exp_le_exp.mpr ?_)
  have h2sqrt2 : 2 * Real.sqrt 2 ≤ Real.pi := by
    have h3 : 2 * Real.sqrt 2 ≤ 3 := by
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    linarith [Real.pi_gt_three]
  exact mul_le_mul_of_nonneg_right h2sqrt2 (Real.sqrt_nonneg _)

end Papers.arxiv_2510_07250
