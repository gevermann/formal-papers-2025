module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2512_11595.ForwardInvariantMeasure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Forward Continuants, Cylinder Intervals, and Diameter Decay (`arXiv:2512.11595`)

Develops the continuants `(pₙ, qₙ)`, Fibonacci denominator lower bounds, forward cylinder sets
`Cᵤ`, chain-rule derivative product identity, and uniform cylinder diameter decay `O(F_{n+1}⁻²)`
for `x ≥ 1`, supporting the exactness and ergodicity proof of Proposition 2.1(1).

## Main declarations

* `forwardContinuants`, `forwardConvPPrev`, `forwardConvQPrev`, `forwardConvP`, `forwardConvQ`:
  Continuant recursion along `u : Fin n → ℕ`, determinant identity, and Fibonacci lower bounds.
* `forwardBranchIter_eq_div`, `hasDerivWithinAt_forwardBranchIter`,
  `strictMonoOn_forwardBranchIter_of_even`, `strictAntiOn_forwardBranchIter_of_odd`:
  Möbius representation, monotonicity, injectivity, and oscillation bounds for `forwardBranchIter`.
* `forwardCylinder`, `measurableSet_forwardCylinder`, `pairwiseDisjoint_forwardCylinder`,
  `iUnion_forwardCylinder_compl_measure_zero`, `forwardCylinder_diam_le`,
  `tendsto_inv_fib_succ_sq`: Forward cylinders and uniform `1 / F_{n+1}²` diameter decay.
-/

public section

namespace Papers.arxiv_2512_11595

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Continuants `(p_n, q_n)`, determinant identity, and Fibonacci lower bound -/

/-- Continuant quadruple `(p_{n-1}, q_{n-1}, p_n, q_n)` along `u : Fin n → ℕ`. -/
noncomputable def forwardContinuants (x : ℝ) : (n : ℕ) → (Fin n → ℕ) → ℝ × ℝ × ℝ × ℝ
  | 0, _ => (1, 0, 0, 1)
  | n + 1, u =>
    let c := forwardContinuants x n (u ∘ Fin.castSucc)
    (c.2.2.1, c.2.2.2,
      (x + (u (Fin.last n) : ℝ)) * c.2.2.1 + x * c.1,
      (x + (u (Fin.last n) : ℝ)) * c.2.2.2 + x * c.2.1)

theorem forwardContinuants_def (x : ℝ) :
    forwardContinuants x = fun n u ↦ match n with
      | 0 => (1, 0, 0, 1)
      | m + 1 =>
        let c := forwardContinuants x m (u ∘ Fin.castSucc)
        (c.2.2.1, c.2.2.2,
          (x + (u (Fin.last m) : ℝ)) * c.2.2.1 + x * c.1,
          (x + (u (Fin.last m) : ℝ)) * c.2.2.2 + x * c.2.1) := by
  funext n u
  cases n <;> rfl

/-- Previous numerator continuant `p_{n-1}` associated with `u : Fin n → ℕ`. -/
noncomputable def forwardConvPPrev (x : ℝ) (n : ℕ) (u : Fin n → ℕ) : ℝ :=
  (forwardContinuants x n u).1

/-- Previous denominator continuant `q_{n-1}` associated with `u : Fin n → ℕ`. -/
noncomputable def forwardConvQPrev (x : ℝ) (n : ℕ) (u : Fin n → ℕ) : ℝ :=
  (forwardContinuants x n u).2.1

/-- Numerator continuant `p_n` associated with `u : Fin n → ℕ`. -/
noncomputable def forwardConvP (x : ℝ) (n : ℕ) (u : Fin n → ℕ) : ℝ :=
  (forwardContinuants x n u).2.2.1

/-- Denominator continuant `q_n` associated with `u : Fin n → ℕ`. -/
noncomputable def forwardConvQ (x : ℝ) (n : ℕ) (u : Fin n → ℕ) : ℝ :=
  (forwardContinuants x n u).2.2.2

theorem forwardConvPPrev_def (x : ℝ) (n : ℕ) (u : Fin n → ℕ) :
    forwardConvPPrev x n u = (forwardContinuants x n u).1 := by rfl

theorem forwardConvQPrev_def (x : ℝ) (n : ℕ) (u : Fin n → ℕ) :
    forwardConvQPrev x n u = (forwardContinuants x n u).2.1 := by rfl

theorem forwardConvP_def (x : ℝ) (n : ℕ) (u : Fin n → ℕ) :
    forwardConvP x n u = (forwardContinuants x n u).2.2.1 := by rfl

theorem forwardConvQ_def (x : ℝ) (n : ℕ) (u : Fin n → ℕ) :
    forwardConvQ x n u = (forwardContinuants x n u).2.2.2 := by rfl

@[simp] theorem forwardConvPPrev_zero (x : ℝ) (u : Fin 0 → ℕ) :
    forwardConvPPrev x 0 u = 1 := by rfl

@[simp] theorem forwardConvQPrev_zero (x : ℝ) (u : Fin 0 → ℕ) :
    forwardConvQPrev x 0 u = 0 := by rfl

@[simp] theorem forwardConvP_zero (x : ℝ) (u : Fin 0 → ℕ) :
    forwardConvP x 0 u = 0 := by rfl

@[simp] theorem forwardConvQ_zero (x : ℝ) (u : Fin 0 → ℕ) :
    forwardConvQ x 0 u = 1 := by rfl

@[simp] theorem forwardConvPPrev_succ (x : ℝ) (n : ℕ) (u : Fin (n + 1) → ℕ) :
    forwardConvPPrev x (n + 1) u = forwardConvP x n (u ∘ Fin.castSucc) := by rfl

@[simp] theorem forwardConvQPrev_succ (x : ℝ) (n : ℕ) (u : Fin (n + 1) → ℕ) :
    forwardConvQPrev x (n + 1) u = forwardConvQ x n (u ∘ Fin.castSucc) := by rfl

@[simp] theorem forwardConvP_succ (x : ℝ) (n : ℕ) (u : Fin (n + 1) → ℕ) :
    forwardConvP x (n + 1) u =
      (x + (u (Fin.last n) : ℝ)) * forwardConvP x n (u ∘ Fin.castSucc) +
        x * forwardConvPPrev x n (u ∘ Fin.castSucc) := by rfl

@[simp] theorem forwardConvQ_succ (x : ℝ) (n : ℕ) (u : Fin (n + 1) → ℕ) :
    forwardConvQ x (n + 1) u =
      (x + (u (Fin.last n) : ℝ)) * forwardConvQ x n (u ∘ Fin.castSucc) +
        x * forwardConvQPrev x n (u ∘ Fin.castSucc) := by rfl

theorem forwardConv_nonneg_pos {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ) :
    0 ≤ forwardConvPPrev x n u ∧ 0 ≤ forwardConvQPrev x n u ∧
      0 ≤ forwardConvP x n u ∧ 0 < forwardConvQ x n u := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hpp, hqp, hp, hq⟩ := ih (u ∘ Fin.castSucc)
    have hcoeff : 0 < x + (u (Fin.last n) : ℝ) := by positivity
    refine ⟨hp, hq.le, add_nonneg (mul_nonneg hcoeff.le hp) (mul_nonneg hx.le hpp),
      add_pos_of_pos_of_nonneg (mul_pos hcoeff hq) (mul_nonneg hx.le hqp)⟩

theorem forwardConvQ_pos {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ) :
    0 < forwardConvQ x n u :=
  (forwardConv_nonneg_pos hx n u).2.2.2

theorem forwardConvQPrev_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ) :
    0 ≤ forwardConvQPrev x n u :=
  (forwardConv_nonneg_pos hx n u).2.1

theorem forwardConvPPrev_mul_Q_sub (x : ℝ) (n : ℕ) (u : Fin n → ℕ) :
    forwardConvPPrev x n u * forwardConvQ x n u -
      forwardConvQPrev x n u * forwardConvP x n u = (-x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (u ∘ Fin.castSucc)
    simp only [forwardConvPPrev_succ, forwardConvQPrev_succ, forwardConvP_succ, forwardConvQ_succ]
    calc
      forwardConvP x n (u ∘ Fin.castSucc) *
          ((x + (u (Fin.last n) : ℝ)) * forwardConvQ x n (u ∘ Fin.castSucc) +
            x * forwardConvQPrev x n (u ∘ Fin.castSucc)) -
        forwardConvQ x n (u ∘ Fin.castSucc) *
          ((x + (u (Fin.last n) : ℝ)) * forwardConvP x n (u ∘ Fin.castSucc) +
            x * forwardConvPPrev x n (u ∘ Fin.castSucc))
        = (-x) * (forwardConvPPrev x n (u ∘ Fin.castSucc) * forwardConvQ x n (u ∘ Fin.castSucc) -
            forwardConvQPrev x n (u ∘ Fin.castSucc) * forwardConvP x n (u ∘ Fin.castSucc)) := by
          ring
      _ = (-x) * (-x) ^ n := by rw [ih']
      _ = (-x) ^ (n + 1) := by ring

theorem forwardConvQPrev_le_forwardConvQ {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (u : Fin n → ℕ) :
    forwardConvQPrev x n u ≤ forwardConvQ x n u := by
  have hx0 : 0 < x := by linarith
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨_, hqp, _, hq⟩ := forwardConv_nonneg_pos hx0 n (u ∘ Fin.castSucc)
    simp only [forwardConvQPrev_succ, forwardConvQ_succ]
    have hc : 1 ≤ x + (u (Fin.last n) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (u (Fin.last n))]
    nlinarith

/-- Fibonacci denominator lower bound for `x ≥ 1`:
`q_{n-1} ≥ √x^(n-1) · F_n` and `q_n ≥ √x^n · F_{n+1}`. -/
theorem sqrt_pow_mul_fib_le_forwardConvQ_pair {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (u : Fin n → ℕ) :
    Real.sqrt x ^ (n - 1) * (Nat.fib n : ℝ) ≤ forwardConvQPrev x n u ∧
      Real.sqrt x ^ n * (Nat.fib (n + 1) : ℝ) ≤ forwardConvQ x n u := by
  have hx0 : 0 < x := by linarith
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hsqrt1 : 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  induction n with
  | zero =>
    simp
  | succ n ih =>
    obtain ⟨ihPrev, ihCurr⟩ := ih (u ∘ Fin.castSucc)
    refine ⟨?_, ?_⟩
    · simpa [forwardConvQPrev_succ, Nat.add_sub_cancel] using ihCurr
    · simp only [forwardConvQ_succ]
      have hcoeff : x ≤ x + (u (Fin.last n) : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (u (Fin.last n))]
      have hqCurr_nn : 0 ≤ forwardConvQ x n (u ∘ Fin.castSucc) :=
        (forwardConvQ_pos hx0 n _).le
      have hqPrev_nn : 0 ≤ forwardConvQPrev x n (u ∘ Fin.castSucc) :=
        forwardConvQPrev_nonneg hx0 n _
      have h1 : x * forwardConvQ x n (u ∘ Fin.castSucc) +
          x * forwardConvQPrev x n (u ∘ Fin.castSucc) ≤
          (x + (u (Fin.last n) : ℝ)) * forwardConvQ x n (u ∘ Fin.castSucc) +
            x * forwardConvQPrev x n (u ∘ Fin.castSucc) := by nlinarith
      cases n with
      | zero =>
        simp only [forwardConvQ_zero, forwardConvQPrev_zero, mul_one, mul_zero, add_zero] at h1 ⊢
        have hfib2 : (Nat.fib (0 + 1 + 1) : ℝ) = 1 := by norm_num [Nat.fib_two]
        rw [hfib2, pow_one, mul_one]
        calc
          Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
          _ ≤ Real.sqrt x * Real.sqrt x := by gcongr
          _ = x := by rw [← sq, hsq]
          _ ≤ x + (u (Fin.last 0) : ℝ) := by
            linarith [Nat.cast_nonneg (α := ℝ) (u (Fin.last 0))]
      | succ m =>
        have hle_sqrt : Real.sqrt x ≤ x := by nlinarith
        have hx1 : Real.sqrt x * (Real.sqrt x ^ (m + 1) * (Nat.fib (m + 2) : ℝ)) ≤
            x * forwardConvQ x (m + 1) (u ∘ Fin.castSucc) := by
          calc
            Real.sqrt x * (Real.sqrt x ^ (m + 1) * (Nat.fib (m + 2) : ℝ))
              ≤ Real.sqrt x * forwardConvQ x (m + 1) (u ∘ Fin.castSucc) := by gcongr
            _ ≤ x * forwardConvQ x (m + 1) (u ∘ Fin.castSucc) := by gcongr
        have hx2 : x * (Real.sqrt x ^ m * (Nat.fib (m + 1) : ℝ)) ≤
            x * forwardConvQPrev x (m + 1) (u ∘ Fin.castSucc) := by
          gcongr
          simpa using ihPrev
        have hfib : (Nat.fib (m + 1 + 1 + 1) : ℝ) =
            (Nat.fib (m + 1) : ℝ) + (Nat.fib (m + 2) : ℝ) := by
          exact_mod_cast Nat.fib_add_two (n := m + 1)
        calc
          Real.sqrt x ^ (m + 2) * (Nat.fib (m + 1 + 1 + 1) : ℝ)
            = Real.sqrt x * (Real.sqrt x ^ (m + 1) * (Nat.fib (m + 2) : ℝ)) +
                Real.sqrt x ^ 2 * (Real.sqrt x ^ m * (Nat.fib (m + 1) : ℝ)) := by
              rw [hfib]; ring
          _ = Real.sqrt x * (Real.sqrt x ^ (m + 1) * (Nat.fib (m + 2) : ℝ)) +
                x * (Real.sqrt x ^ m * (Nat.fib (m + 1) : ℝ)) := by rw [hsq]
          _ ≤ x * forwardConvQ x (m + 1) (u ∘ Fin.castSucc) +
                x * forwardConvQPrev x (m + 1) (u ∘ Fin.castSucc) := add_le_add hx1 hx2
          _ ≤ (x + (u (Fin.last (m + 1)) : ℝ)) * forwardConvQ x (m + 1) (u ∘ Fin.castSucc) +
                x * forwardConvQPrev x (m + 1) (u ∘ Fin.castSucc) := h1

/-- Fibonacci denominator lower bound: `q_n ≥ √x ^ n · F_{n+1}` for `x ≥ 1`. -/
theorem sqrt_pow_mul_fib_le_forwardConvQ {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (u : Fin n → ℕ) :
    Real.sqrt x ^ n * (Nat.fib (n + 1) : ℝ) ≤ forwardConvQ x n u :=
  (sqrt_pow_mul_fib_le_forwardConvQ_pair hx n u).2

/-- Fibonacci denominator lower bound in `rpow` form: `q_n ≥ x ^ (n / 2) · F_{n+1}` for `x ≥ 1`. -/
theorem rpow_half_mul_fib_le_forwardConvQ {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (u : Fin n → ℕ) :
    x ^ ((n : ℝ) / 2) * (Nat.fib (n + 1) : ℝ) ≤ forwardConvQ x n u := by
  have hx0 : 0 ≤ x := by linarith
  have hr : x ^ ((n : ℝ) / 2) = Real.sqrt x ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    congr 1
    ring
  rw [hr]
  exact sqrt_pow_mul_fib_le_forwardConvQ hx n u

/-- Squared Fibonacci denominator lower bound: `x^n · F_{n+1}^2 ≤ q_n^2` for `x ≥ 1`. -/
theorem pow_mul_fib_sq_le_forwardConvQ_sq {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (u : Fin n → ℕ) :
    x ^ n * (Nat.fib (n + 1) : ℝ) ^ 2 ≤ (forwardConvQ x n u) ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hle := sqrt_pow_mul_fib_le_forwardConvQ hx n u
  have hsq : (Real.sqrt x ^ n * (Nat.fib (n + 1) : ℝ)) ^ 2 ≤ (forwardConvQ x n u) ^ 2 := by
    nlinarith [show 0 ≤ Real.sqrt x ^ n * (Nat.fib (n + 1) : ℝ) by positivity]
  have hpow : (Real.sqrt x ^ n * (Nat.fib (n + 1) : ℝ)) ^ 2 =
      x ^ n * (Nat.fib (n + 1) : ℝ) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hx0]
  rwa [hpow] at hsq

theorem measurable_forwardBranchIter (x : ℝ) :
    ∀ (n : ℕ) (u : Fin n → ℕ), Measurable (forwardBranchIter x n u)
  | 0, u => by
    have heq : forwardBranchIter x 0 u = id := funext fun y ↦ forwardBranchIter_zero x u y
    rw [heq]
    exact measurable_id
  | m + 1, u => by
    have heq : forwardBranchIter x (m + 1) u =
        fun y ↦ forwardBranch x (u 0) (forwardBranchIter x m (u ∘ Fin.succ) y) :=
      funext fun y ↦ forwardBranchIter_succ x m u y
    rw [heq]
    exact (measurable_forwardBranch x (u 0)).comp
      (measurable_forwardBranchIter x m (u ∘ Fin.succ))

theorem forwardBranchIter_eq_div {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ) {y : ℝ}
    (hy : 0 ≤ y) :
    forwardBranchIter x n u y =
      (forwardConvP x n u + y * forwardConvPPrev x n u) /
        (forwardConvQ x n u + y * forwardConvQPrev x n u) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [forwardBranchIter_snoc]
    have hz0 : 0 ≤ forwardBranch x (u (Fin.last n)) y := by
      rw [forwardBranch_apply]
      have hd : 0 < x + (u (Fin.last n) : ℝ) + y := by positivity
      exact div_nonneg hx.le hd.le
    rw [ih (u ∘ Fin.castSucc) hz0]
    simp only [forwardConvP_succ, forwardConvPPrev_succ, forwardConvQ_succ, forwardConvQPrev_succ,
      forwardBranch_apply]
    have hden_y : x + (u (Fin.last n) : ℝ) + y ≠ 0 := by positivity
    obtain ⟨_, hqp, _, hq⟩ := forwardConv_nonneg_pos hx n (u ∘ Fin.castSucc)
    have hden_z : forwardConvQ x n (u ∘ Fin.castSucc) +
        x / (x + (u (Fin.last n) : ℝ) + y) *
          forwardConvQPrev x n (u ∘ Fin.castSucc) ≠ 0 := by
      positivity
    have hden_n : ((x + (u (Fin.last n) : ℝ)) * forwardConvQ x n (u ∘ Fin.castSucc) +
          x * forwardConvQPrev x n (u ∘ Fin.castSucc)) +
        y * forwardConvQ x n (u ∘ Fin.castSucc) ≠ 0 := by
      positivity
    field_simp [hden_y, hden_z, hden_n]
    ring

theorem hasDerivWithinAt_forwardBranchIter {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ)
    {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt (forwardBranchIter x n u)
      ((-x) ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) (Ici 0) y := by
  have hden0 : forwardConvQ x n u + y * forwardConvQPrev x n u ≠ 0 := by
    have := forwardConvQ_pos hx n u
    have := forwardConvQPrev_nonneg hx n u
    positivity
  have hnum : HasDerivWithinAt (fun z : ℝ ↦ forwardConvP x n u + z * forwardConvPPrev x n u)
      (forwardConvPPrev x n u) (Ici 0) y := by
    simpa using ((hasDerivWithinAt_id y (Ici 0)).mul_const (forwardConvPPrev x n u)).const_add
      (forwardConvP x n u)
  have hden : HasDerivWithinAt (fun z : ℝ ↦ forwardConvQ x n u + z * forwardConvQPrev x n u)
      (forwardConvQPrev x n u) (Ici 0) y := by
    simpa using ((hasDerivWithinAt_id y (Ici 0)).mul_const (forwardConvQPrev x n u)).const_add
      (forwardConvQ x n u)
  have hdiv := HasDerivWithinAt.fun_div hnum hden hden0
  have hdet := forwardConvPPrev_mul_Q_sub x n u
  have htop : forwardConvPPrev x n u * (forwardConvQ x n u + y * forwardConvQPrev x n u) -
      (forwardConvP x n u + y * forwardConvPPrev x n u) * forwardConvQPrev x n u =
      (-x) ^ n := by
    linarith [show forwardConvPPrev x n u * (forwardConvQ x n u + y * forwardConvQPrev x n u) -
        (forwardConvP x n u + y * forwardConvPPrev x n u) * forwardConvQPrev x n u =
        forwardConvPPrev x n u * forwardConvQ x n u -
          forwardConvQPrev x n u * forwardConvP x n u by ring]
  rw [htop] at hdiv
  exact hdiv.congr (fun z hz ↦ forwardBranchIter_eq_div hx n u hz)
    (forwardBranchIter_eq_div hx n u hy)

theorem hasDerivAt_forwardBranchIter {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ) {y : ℝ}
    (hy : 0 < y) :
    HasDerivAt (forwardBranchIter x n u)
      ((-x) ^ n / (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2) y :=
  (hasDerivWithinAt_forwardBranchIter hx n u hy.le).hasDerivAt (Ici_mem_nhds hy)

theorem forwardBranchIter_sub_eq {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ)
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    forwardBranchIter x n u y₂ - forwardBranchIter x n u y₁ =
      (-x) ^ n * (y₂ - y₁) /
        ((forwardConvQ x n u + y₂ * forwardConvQPrev x n u) *
          (forwardConvQ x n u + y₁ * forwardConvQPrev x n u)) := by
  rw [forwardBranchIter_eq_div hx n u hy₂, forwardBranchIter_eq_div hx n u hy₁]
  have hq := forwardConvQ_pos hx n u
  have hqp := forwardConvQPrev_nonneg hx n u
  have hd1 : forwardConvQ x n u + y₁ * forwardConvQPrev x n u ≠ 0 := by positivity
  have hd2 : forwardConvQ x n u + y₂ * forwardConvQPrev x n u ≠ 0 := by positivity
  have hdet := forwardConvPPrev_mul_Q_sub x n u
  field_simp [hd1, hd2]
  linear_combination (y₂ - y₁) * hdet

theorem strictMonoOn_forwardBranchIter_of_even {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : Even n)
    (u : Fin n → ℕ) :
    StrictMonoOn (forwardBranchIter x n u) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [← sub_pos, forwardBranchIter_sub_eq hx n u hy₁ hy₂]
  have hq := forwardConvQ_pos hx n u
  have hqp := forwardConvQPrev_nonneg hx n u
  have hy₁' : 0 ≤ y₁ := hy₁
  have hy₂' : 0 ≤ y₂ := hy₂
  have hpow : (-x) ^ n = x ^ n := hn.neg_pow x
  rw [hpow]
  have hnum : 0 < x ^ n * (y₂ - y₁) := mul_pos (pow_pos hx n) (sub_pos.mpr hlt)
  have hden : 0 < (forwardConvQ x n u + y₂ * forwardConvQPrev x n u) *
      (forwardConvQ x n u + y₁ * forwardConvQPrev x n u) := by positivity
  exact div_pos hnum hden

theorem strictAntiOn_forwardBranchIter_of_odd {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : Odd n)
    (u : Fin n → ℕ) :
    StrictAntiOn (forwardBranchIter x n u) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [← sub_neg, forwardBranchIter_sub_eq hx n u hy₁ hy₂]
  have hq := forwardConvQ_pos hx n u
  have hqp := forwardConvQPrev_nonneg hx n u
  have hy₁' : 0 ≤ y₁ := hy₁
  have hy₂' : 0 ≤ y₂ := hy₂
  have hpow : (-x) ^ n = -(x ^ n) := hn.neg_pow x
  rw [hpow, neg_mul]
  have hnum : -(x ^ n * (y₂ - y₁)) < 0 := neg_lt_zero.mpr (mul_pos (pow_pos hx n) (sub_pos.mpr hlt))
  have hden : 0 < (forwardConvQ x n u + y₂ * forwardConvQPrev x n u) *
      (forwardConvQ x n u + y₁ * forwardConvQPrev x n u) := by positivity
  exact div_neg_of_neg_of_pos hnum hden

theorem injOn_forwardBranchIter_Ici {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ) :
    InjOn (forwardBranchIter x n u) (Ici 0) := by
  rcases Nat.even_or_odd n with hn | hn
  · exact (strictMonoOn_forwardBranchIter_of_even hx hn u).injOn
  · exact (strictAntiOn_forwardBranchIter_of_odd hx hn u).injOn

theorem abs_forwardBranchIter_sub_le {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc 0 1) (hy₂ : y₂ ∈ Icc 0 1) :
    |forwardBranchIter x n u y₂ - forwardBranchIter x n u y₁| ≤
      x ^ n / (forwardConvQ x n u * (forwardConvQ x n u + forwardConvQPrev x n u)) := by
  have h10 := forwardBranchIter_sub_eq hx n u le_rfl zero_le_one
  have hq := forwardConvQ_pos hx n u
  have hqp := forwardConvQPrev_nonneg hx n u
  have hbound : |forwardBranchIter x n u y₂ - forwardBranchIter x n u y₁| ≤
      |forwardBranchIter x n u 1 - forwardBranchIter x n u 0| := by
    rcases Nat.even_or_odd n with hn | hn
    · have hm := (strictMonoOn_forwardBranchIter_of_even hx hn u).monotoneOn
      have h01 := hm (le_refl (0 : ℝ)) hy₁.1 hy₁.1
      have h11 := hm hy₁.1 zero_le_one hy₁.2
      have h02 := hm (le_refl (0 : ℝ)) hy₂.1 hy₂.1
      have h21 := hm hy₂.1 zero_le_one hy₂.2
      rw [abs_le]
      have hpos : 0 ≤ forwardBranchIter x n u 1 - forwardBranchIter x n u 0 := by linarith
      rw [abs_of_nonneg hpos]
      constructor <;> linarith
    · have hm := (strictAntiOn_forwardBranchIter_of_odd hx hn u).antitoneOn
      have h01 := hm (le_refl (0 : ℝ)) hy₁.1 hy₁.1
      have h11 := hm hy₁.1 zero_le_one hy₁.2
      have h02 := hm (le_refl (0 : ℝ)) hy₂.1 hy₂.1
      have h21 := hm hy₂.1 zero_le_one hy₂.2
      rw [abs_le]
      have hneg : forwardBranchIter x n u 1 - forwardBranchIter x n u 0 ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      constructor <;> linarith
  have h10_abs : |forwardBranchIter x n u 1 - forwardBranchIter x n u 0| =
      x ^ n / (forwardConvQ x n u * (forwardConvQ x n u + forwardConvQPrev x n u)) := by
    have hden_pos :
        0 < (forwardConvQ x n u + forwardConvQPrev x n u) * forwardConvQ x n u := by positivity
    rw [h10, sub_zero, mul_one, one_mul, zero_mul, add_zero, abs_div, abs_pow, abs_neg,
      abs_of_pos hx, abs_of_pos hden_pos, mul_comm (forwardConvQ x n u)]
  rwa [h10_abs] at hbound

/-! ### Forward cylinders, inverse-branch images, and diameter decay -/

/-- Forward `n`-cylinder `C_u` associated with `u : Fin n → ℕ`: points `t ∈ (0, 1]` whose first
`n` digits `forwardDigit x ((forwardGaussMap x)^[k] t)` equal `u k + 1`. -/
def forwardCylinder (x : ℝ) (n : ℕ) (u : Fin n → ℕ) : Set ℝ :=
  {t ∈ Ioc 0 1 | ∀ k : Fin n, forwardDigit x ((forwardGaussMap x)^[(k : ℕ)] t) = u k + 1}

theorem forwardCylinder_def (x : ℝ) (n : ℕ) (u : Fin n → ℕ) :
    forwardCylinder x n u =
      {t ∈ Ioc 0 1 | ∀ k : Fin n, forwardDigit x ((forwardGaussMap x)^[(k : ℕ)] t) = u k + 1} := by
  rfl

@[simp]
theorem mem_forwardCylinder_iff (x : ℝ) (n : ℕ) (u : Fin n → ℕ) (t : ℝ) :
    t ∈ forwardCylinder x n u ↔
      t ∈ Ioc 0 1 ∧ ∀ k : Fin n, forwardDigit x ((forwardGaussMap x)^[(k : ℕ)] t) = u k + 1 := by
  exact Iff.rfl

theorem forwardCylinder_subset_Ioc (x : ℝ) (n : ℕ) (u : Fin n → ℕ) :
    forwardCylinder x n u ⊆ Ioc 0 1 := fun _ ht ↦ ht.1

theorem measurableSet_forwardCylinder (x : ℝ) (n : ℕ) (u : Fin n → ℕ) :
    MeasurableSet (forwardCylinder x n u) := by
  have heq : forwardCylinder x n u =
      Ioc 0 1 ∩ ⋂ k : Fin n,
        (fun t ↦ forwardDigit x ((forwardGaussMap x)^[(k : ℕ)] t)) ⁻¹' {u k + 1} := by
    ext t
    simp [mem_forwardCylinder_iff]
  rw [heq]
  refine measurableSet_Ioc.inter (MeasurableSet.iInter fun k ↦ ?_)
  exact ((measurable_forwardDigit x).comp ((measurable_forwardGaussMap x).iterate k))
    (measurableSet_singleton _)

theorem pairwiseDisjoint_forwardCylinder (x : ℝ) (n : ℕ) :
    Pairwise (Disjoint on forwardCylinder x n) := by
  intro u v huv
  rw [Function.onFun, Set.disjoint_iff]
  rintro t ⟨htu, htv⟩
  apply huv
  ext k
  have hu := htu.2 k
  have hv := htv.2 k
  omega

theorem iUnion_forwardCylinder_compl_measure_zero {x : ℝ} (hx : 0 < x) (n : ℕ) :
    GenContFract.genGaussMeasure x (⋃ u : Fin n → ℕ, forwardCylinder x n u)ᶜ = 0 := by
  have hsub : (⋃ u : Fin n → ℕ, forwardCylinder x n u)ᶜ ⊆
      (Ioc 0 1)ᶜ ∪ ⋃ k : Fin n, ((forwardGaussMap x)^[(k : ℕ)]) ⁻¹' {0} := by
    intro t ht
    by_cases htIoc : t ∈ Ioc (0 : ℝ) 1
    · right
      simp only [mem_iUnion, mem_preimage, mem_singleton_iff]
      by_contra hnz
      push Not at hnz
      apply ht
      refine mem_iUnion.mpr ⟨fun k ↦ forwardDigit x ((forwardGaussMap x)^[(k : ℕ)] t) - 1, ?_⟩
      refine ⟨htIoc, fun k ↦ ?_⟩
      have hne : (forwardGaussMap x)^[(k : ℕ)] t ≠ 0 := hnz k
      have hpos : 1 ≤ forwardDigit x ((forwardGaussMap x)^[(k : ℕ)] t) := by
        rw [forwardDigit_of_ne_zero hne]
        omega
      dsimp only
      omega
    · exact Or.inl htIoc
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · have hsub' : (Ioc (0 : ℝ) 1)ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ {0} := by
      intro t ht
      by_cases ht0 : t = 0
      · exact Or.inr ht0
      · refine Or.inl fun hIcc ↦ ht ⟨lt_of_le_of_ne hIcc.1 (Ne.symm ht0), hIcc.2⟩
    exact measure_mono_null hsub' (measure_union_null (GenContFract.genGaussMeasure_compl_Icc x)
      (GenContFract.genGaussMeasure_singleton x 0))
  · refine measure_iUnion_null fun k ↦ ?_
    rw [(measurePreserving_iterate_forwardGaussMap hx k).measure_preimage
      (measurableSet_singleton 0).nullMeasurableSet]
    exact GenContFract.genGaussMeasure_singleton x 0

private theorem forwardBranchIter_congr_eq {x : ℝ} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {u₁ : Fin n₁ → ℕ} {u₂ : Fin n₂ → ℕ}
    (hu : ∀ (i : ℕ) (h₁ : i < n₁) (h₂ : i < n₂), u₁ ⟨i, h₁⟩ = u₂ ⟨i, h₂⟩) (y : ℝ) :
    forwardBranchIter x n₁ u₁ y = forwardBranchIter x n₂ u₂ y :=
  forwardBranchIter_congr hn (fun i ↦ hu i.1 i.2 (hn ▸ i.2)) y

private theorem forwardBranchIter_cast {x : ℝ} {n m : ℕ} (h : n = m) (u : Fin n → ℕ) (y : ℝ) :
    forwardBranchIter x n u y = forwardBranchIter x m (fun i ↦ u ⟨i.1, by omega⟩) y :=
  forwardBranchIter_congr h (fun _ ↦ by congr 1) y

theorem iterate_forwardGaussMap_forwardBranchIter {x : ℝ} (hx : 0 < x) {n : ℕ} (u : Fin n → ℕ)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (k : ℕ) (hk : k ≤ n) :
    (forwardGaussMap x)^[k] (forwardBranchIter x n u y) =
      forwardBranchIter x (n - k) (fun i : Fin (n - k) ↦ u ⟨k + i.1, by omega⟩) y := by
  induction k generalizing n with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact forwardBranchIter_congr_eq (Nat.sub_zero n).symm
      (u₂ := fun i : Fin (n - 0) ↦ u ⟨0 + i.1, by omega⟩)
      (fun i _ _ ↦ by congr 1; ext; dsimp only; omega) y
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    rw [Function.iterate_succ_apply', ih u hkn]
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - (k + 1), by omega⟩
    have hm' : n - (k + 1) = m := by omega
    rw [forwardBranchIter_cast hm _ y, forwardBranchIter_succ]
    have hmem :
        forwardBranchIter x m
            ((fun i : Fin (m + 1) ↦ (fun i : Fin (n - k) ↦ u ⟨k + i.1, by omega⟩)
              ⟨i.1, by omega⟩) ∘ Fin.succ) y ∈
          Ico 0 1 :=
      ⟨(forwardBranchIter_mem_unit_Ioo hx m _ hy).1.le,
        (forwardBranchIter_mem_unit_Ioo hx m _ hy).2⟩
    rw [forwardGaussMap_forwardBranch hx _ hmem]
    refine forwardBranchIter_congr_eq hm'.symm
      (u₂ := fun i : Fin (n - (k + 1)) ↦ u ⟨k + 1 + i.1, by omega⟩) (fun i h₁ h₂ ↦ ?_) y
    simp only [Function.comp_apply, Fin.succ_mk]
    congr 1
    ext
    dsimp only
    omega

theorem iterate_forwardGaussMap_forwardBranchIter_self {x : ℝ} (hx : 0 < x) (n : ℕ)
    (u : Fin n → ℕ) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    (forwardGaussMap x)^[n] (forwardBranchIter x n u y) = y := by
  rw [iterate_forwardGaussMap_forwardBranchIter hx u hy n le_rfl]
  exact (forwardBranchIter_congr_eq (Nat.sub_self n)
    (u₂ := Fin.elim0) (fun i h _ ↦ absurd h (by omega)) y).trans (forwardBranchIter_zero x _ y)

theorem image_forwardBranchIter_Ioo_subset_forwardCylinder {x : ℝ} (hx : 0 < x) (n : ℕ)
    (u : Fin n → ℕ) :
    forwardBranchIter x n u '' Ioo 0 1 ⊆ forwardCylinder x n u := by
  rintro _ ⟨y, hy, rfl⟩
  have hmem := forwardBranchIter_mem_unit_Ioo hx n u hy
  refine ⟨⟨hmem.1, hmem.2.le⟩, fun k ↦ ?_⟩
  rw [iterate_forwardGaussMap_forwardBranchIter hx u hy k.1 k.isLt.le]
  obtain ⟨m, hm⟩ : ∃ m, n - k.1 = m + 1 := ⟨n - (k.1 + 1), by omega⟩
  rw [forwardBranchIter_cast hm _ y, forwardBranchIter_succ]
  have hsub : forwardBranchIter x m
      ((fun i : Fin (m + 1) ↦ (fun i : Fin (n - k.1) ↦ u ⟨k.1 + i.1, by omega⟩)
        ⟨i.1, by omega⟩) ∘ Fin.succ) y ∈ Ico 0 1 :=
    ⟨(forwardBranchIter_mem_unit_Ioo hx m _ hy).1.le,
      (forwardBranchIter_mem_unit_Ioo hx m _ hy).2⟩
  rw [forwardDigit_forwardBranch hx _ hsub]
  dsimp only
  congr 2

theorem iterate_mem_forwardCylinder_of_mem {x : ℝ} (_hx : 0 < x) {n : ℕ} {u : Fin n → ℕ}
    {t : ℝ} (ht : t ∈ forwardCylinder x n u) (k : ℕ) (hk : k < n) :
    (forwardGaussMap x)^[k] t ∈
      forwardCylinder x (n - k) (fun i : Fin (n - k) ↦ u ⟨k + i.1, by omega⟩) := by
  refine ⟨?_, fun j ↦ ?_⟩
  · cases k with
    | zero => simpa using ht.1
    | succ m =>
      have hco := forwardGaussMap_mem_Ico x ((forwardGaussMap x)^[m] t)
      rw [← Function.iterate_succ_apply' (forwardGaussMap x) m t] at hco
      have hdig := ht.2 ⟨m + 1, hk⟩
      have hne : (forwardGaussMap x)^[m + 1] t ≠ 0 := by
        intro h0
        simp [h0] at hdig
      exact ⟨lt_of_le_of_ne hco.1 (Ne.symm hne), hco.2.le⟩
  · rw [← Function.iterate_add_apply, add_comm]
    simpa using ht.2 ⟨k + j.1, by omega⟩

theorem eq_forwardBranchIter_iterate_of_mem_forwardCylinder {x : ℝ} (hx : 0 < x) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (u : Fin n → ℕ) {t : ℝ}, t ∈ forwardCylinder x n u →
      t = forwardBranchIter x n u ((forwardGaussMap x)^[n] t)
  | 0, hn, _, _, _ => by omega
  | 1, _, u, t, ht => by
    have hdig : forwardDigit x t = u 0 + 1 := by simpa using ht.2 0
    have htIoc := (forwardDigit_eq_add_one_iff_mem_Ioc hx ht.1 (u 0)).mp hdig
    simpa [forwardBranchIter_succ, forwardBranchIter_zero] using
      (forwardBranch_forwardGaussMap_of_mem_Ioc hx htIoc).symm
  | m + 2, _, u, t, ht => by
    have hdig : forwardDigit x t = u 0 + 1 := by simpa using ht.2 0
    have htIoc := (forwardDigit_eq_add_one_iff_mem_Ioc hx ht.1 (u 0)).mp hdig
    have ht1 : forwardGaussMap x t ∈
        forwardCylinder x (m + 1) (u ∘ Fin.succ) := by
      have hm1 := iterate_mem_forwardCylinder_of_mem hx ht 1 (by omega)
      refine ⟨by simpa using hm1.1, fun j ↦ ?_⟩
      have hidx : (⟨1 + j.1, by omega⟩ : Fin (m + 2)) = Fin.succ j :=
        Fin.ext (Nat.add_comm 1 j.1)
      have hj := hm1.2 ⟨j.1, by omega⟩
      dsimp only at hj
      rw [Function.iterate_one, hidx] at hj
      exact hj
    have ih := eq_forwardBranchIter_iterate_of_mem_forwardCylinder hx (Nat.succ_pos m)
      (u ∘ Fin.succ) ht1
    have hcomp : (forwardGaussMap x)^[m + 2] t =
        (forwardGaussMap x)^[m + 1] (forwardGaussMap x t) :=
      Function.iterate_succ_apply (forwardGaussMap x) (m + 1) t
    rw [forwardBranchIter_succ, hcomp, ← ih]
    exact (forwardBranch_forwardGaussMap_of_mem_Ioc hx htIoc).symm

theorem forwardCylinder_subset_image_forwardBranchIter_Icc {x : ℝ} (hx : 0 < x) (n : ℕ)
    (u : Fin n → ℕ) :
    forwardCylinder x n u ⊆ forwardBranchIter x n u '' Icc 0 1 := by
  intro t ht
  cases n with
  | zero =>
    exact ⟨t, Ioc_subset_Icc_self ht.1, forwardBranchIter_zero x u t⟩
  | succ m =>
    have hy := forwardGaussMap_mem_Ico x ((forwardGaussMap x)^[m] t)
    rw [← Function.iterate_succ_apply' (forwardGaussMap x) m t] at hy
    refine ⟨(forwardGaussMap x)^[m + 1] t, ⟨hy.1, hy.2.le⟩, ?_⟩
    exact (eq_forwardBranchIter_iterate_of_mem_forwardCylinder hx (Nat.succ_pos m) u ht).symm

theorem forwardCylinder_sdiff_image_Ioo_subset {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ) :
    forwardCylinder x n u \ (forwardBranchIter x n u '' Ioo 0 1) ⊆
      {forwardBranchIter x n u 0, forwardBranchIter x n u 1} := by
  intro t ⟨htC, htI⟩
  obtain ⟨y, hy, rfl⟩ := forwardCylinder_subset_image_forwardBranchIter_Icc hx n u htC
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · exact Or.inl rfl
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · exact Or.inr rfl
  exact False.elim (htI ⟨y, ⟨hy0, hy1⟩, rfl⟩)

/-- Exact chain-rule product identity on any `n`-cylinder `forwardCylinder x n u`:
`∏ k < n, x / (T_x^[k] t)^2 = (q_n + (T_x^[n] t) * q_{n-1})^2 / x^n`. -/
theorem prod_branch_deriv_eq {x : ℝ} (hx : 0 < x) :
    ∀ (n : ℕ) (u : Fin n → ℕ) {y : ℝ}, 0 ≤ y →
      (∏ k : Fin n,
          x / (forwardBranchIter x (n - k.1)
            (fun i : Fin (n - k.1) ↦ u ⟨k.1 + i.1, by omega⟩) y) ^ 2) =
        (forwardConvQ x n u + y * forwardConvQPrev x n u) ^ 2 / x ^ n
  | 0, _, _, _ => by simp
  | n + 1, u, y, hy => by
    rw [Fin.prod_univ_castSucc]
    set z := forwardBranch x (u (Fin.last n)) y
    have hz0 : 0 ≤ z := by
      dsimp only [z]
      rw [forwardBranch_apply]
      have hden : 0 < x + (u (Fin.last n) : ℝ) + y := by positivity
      exact div_nonneg hx.le hden.le
    have hfront : ∀ k : Fin n,
        forwardBranchIter x (n + 1 - k.castSucc.1)
          (fun i : Fin (n + 1 - k.castSucc.1) ↦ u ⟨k.castSucc.1 + i.1, by omega⟩) y =
        forwardBranchIter x (n - k.1)
          (fun i : Fin (n - k.1) ↦ (u ∘ Fin.castSucc) ⟨k.1 + i.1, by omega⟩) z := by
      intro k
      have hm : n + 1 - k.castSucc.1 = (n - k.1) + 1 := by simp; omega
      rw [forwardBranchIter_cast hm _ y, forwardBranchIter_snoc]
      have hu_last : u ⟨k.castSucc.1 + (Fin.last (n - k.1)).1, by omega⟩ = u (Fin.last n) := by
        congr 1; ext; simp only [Fin.last, Fin.val_castSucc]; omega
      have hstep1 :
          forwardBranch x (u ⟨k.castSucc.1 + (Fin.last (n - k.1)).1, by omega⟩) y = z := by
        dsimp only [z]; rw [hu_last]
      rw [hstep1]
      exact forwardBranchIter_congr_eq rfl
        (u₁ := (fun i : Fin ((n - k.1) + 1) ↦
          (fun i : Fin (n + 1 - k.castSucc.1) ↦ u ⟨k.castSucc.1 + i.1, by omega⟩)
            ⟨i.1, by omega⟩) ∘ Fin.castSucc)
        (u₂ := fun i : Fin (n - k.1) ↦ (u ∘ Fin.castSucc) ⟨k.1 + i.1, by omega⟩)
        (fun i h₁ h₂ ↦ by simp [Fin.castSucc]) z
    have hprod_front :
        (∏ k : Fin n,
          x / (forwardBranchIter x (n + 1 - k.castSucc.1)
            (fun i : Fin (n + 1 - k.castSucc.1) ↦ u ⟨k.castSucc.1 + i.1, by omega⟩) y) ^ 2) =
        (forwardConvQ x n (u ∘ Fin.castSucc) +
            z * forwardConvQPrev x n (u ∘ Fin.castSucc)) ^ 2 / x ^ n := by
      simp_rw [hfront]
      exact prod_branch_deriv_eq hx n (u ∘ Fin.castSucc) hz0
    have hlast :
        x / (forwardBranchIter x (n + 1 - (Fin.last n).1)
          (fun i : Fin (n + 1 - (Fin.last n).1) ↦ u ⟨(Fin.last n).1 + i.1, by omega⟩) y) ^ 2 =
        (x + (u (Fin.last n) : ℝ) + y) ^ 2 / x := by
      have h1 : n + 1 - (Fin.last n).1 = 1 := by simp
      have hiter1 : forwardBranchIter x (n + 1 - (Fin.last n).1)
          (fun i : Fin (n + 1 - (Fin.last n).1) ↦ u ⟨(Fin.last n).1 + i.1, by omega⟩) y =
          forwardBranch x (u (Fin.last n)) y := by
        rw [forwardBranchIter_congr h1 (u₂ := fun _ ↦ u (Fin.last n))
          (fun i ↦ by congr 1; ext; simp only [Fin.last]; omega) y,
          forwardBranchIter_succ, forwardBranchIter_zero]
      rw [hiter1, forwardBranch_apply]
      have hden : x + (u (Fin.last n) : ℝ) + y ≠ 0 := by positivity
      have hx_ne : x ≠ 0 := hx.ne'
      field_simp [hden, hx_ne]
    rw [hprod_front, hlast]
    simp only [forwardConvQ_succ, forwardConvQPrev_succ]
    have hden_y : x + (u (Fin.last n) : ℝ) + y ≠ 0 := by positivity
    have hx_ne : x ≠ 0 := hx.ne'
    dsimp only [z]
    rw [forwardBranch_apply]
    field_simp [hden_y, hx_ne]
    ring

theorem prod_forwardGaussMap_deriv_eq_of_mem_forwardCylinder {x : ℝ} (hx : 0 < x)
    {n : ℕ} (u : Fin n → ℕ) {t : ℝ} (ht : t ∈ forwardCylinder x n u) :
    (∏ k : Fin n, x / ((forwardGaussMap x)^[(k : ℕ)] t) ^ 2) =
      (forwardConvQ x n u + ((forwardGaussMap x)^[n] t) * forwardConvQPrev x n u) ^ 2 /
        x ^ n := by
  have hy0 : 0 ≤ (forwardGaussMap x)^[n] t := by
    cases n with
    | zero => exact ht.1.1.le
    | succ m =>
      rw [Function.iterate_succ_apply']
      exact forwardGaussMap_nonneg x _
  rw [← prod_branch_deriv_eq hx n u hy0]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk_mem := iterate_mem_forwardCylinder_of_mem hx ht k.1 k.isLt
  have hk_pos : 1 ≤ n - k.1 := by omega
  have heq := eq_forwardBranchIter_iterate_of_mem_forwardCylinder hx hk_pos
    (fun i : Fin (n - k.1) ↦ u ⟨k.1 + i.1, by omega⟩) hk_mem
  have hcomp : (forwardGaussMap x)^[n - k.1] ((forwardGaussMap x)^[k.1] t) =
      (forwardGaussMap x)^[n] t := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel k.isLt.le]
  rw [hcomp] at heq
  rw [← heq]

/-- Uniform cylinder diameter bound for `x ≥ 1`: every `n`-cylinder has diameter at most
`1 / (Nat.fib (n + 1))^2`. -/
theorem forwardCylinder_diam_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (u : Fin n → ℕ)
    {s t : ℝ} (hs : s ∈ forwardCylinder x n u) (ht : t ∈ forwardCylinder x n u) :
    |s - t| ≤ 1 / (Nat.fib (n + 1) : ℝ) ^ 2 := by
  have hx0 : 0 < x := by linarith
  obtain ⟨y₁, hy₁, rfl⟩ := forwardCylinder_subset_image_forwardBranchIter_Icc hx0 n u hs
  obtain ⟨y₂, hy₂, rfl⟩ := forwardCylinder_subset_image_forwardBranchIter_Icc hx0 n u ht
  have h1 := abs_forwardBranchIter_sub_le hx0 n u hy₂ hy₁
  have hq := forwardConvQ_pos hx0 n u
  have hqp := forwardConvQPrev_nonneg hx0 n u
  have hden_le : (forwardConvQ x n u) ^ 2 ≤
      forwardConvQ x n u * (forwardConvQ x n u + forwardConvQPrev x n u) := by nlinarith
  have h2 : x ^ n / (forwardConvQ x n u * (forwardConvQ x n u + forwardConvQPrev x n u)) ≤
      x ^ n / (forwardConvQ x n u) ^ 2 :=
    div_le_div_of_nonneg_left (pow_nonneg hx0.le n) (sq_pos_of_pos hq) hden_le
  have hfib_pos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  have h3 : x ^ n / (forwardConvQ x n u) ^ 2 ≤ 1 / (Nat.fib (n + 1) : ℝ) ^ 2 := by
    have hq_fib := pow_mul_fib_sq_le_forwardConvQ_sq hx n u
    rw [div_le_div_iff₀ (sq_pos_of_pos hq) (sq_pos_of_pos hfib_pos), one_mul]
    exact hq_fib
  exact h1.trans (h2.trans h3)

theorem tendsto_inv_fib_succ_sq :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (Nat.fib (n + 1) : ℝ) ^ 2) atTop (𝓝 0) := by
  have hgrow : Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) ^ 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge (max b 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : n ≤ Nat.fib (n + 1) := by have := Nat.le_fib_add_one (n + 1); omega
    have h2 : (n : ℝ) ≤ (Nat.fib (n + 1) : ℝ) := by exact_mod_cast h1
    have hN' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hb1 : max b 1 ≤ (N : ℝ) := hN
    have hn1 : 1 ≤ (Nat.fib (n + 1) : ℝ) := le_trans (le_max_right b 1) (hb1.trans (hN'.trans h2))
    have hbn : b ≤ (Nat.fib (n + 1) : ℝ) := le_trans (le_max_left b 1) (hb1.trans (hN'.trans h2))
    nlinarith
  simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hgrow

end Papers.arxiv_2512_11595
