module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesRecurrence
public import Papers.arxiv_2509_14763.TwoSingularitiesTrajectory

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Truncated Outer Polynomial Differential Recurrence in `X` (`arXiv:2509.14763`, Section 5)

Defines degree-`J` outer polynomial truncations `tsPhiTrunc b c m J X = ∑_{i=0}^J a_{m+i, i} X^i`
from the inner recurrence coefficients `tsCoeff` (`\eqref{ex5:rec}`) and proves the exact polynomial
differential identities modulo `X ^ (J + 1)` (`m = 0`, `tsPhiTrunc_zero_ode`) and modulo
`X ^ (J + 2)` (`m ≥ 1`, `tsPhiTrunc_pos_ode`).
-/

public section

noncomputable section

open Complex Finset
open scoped Real

namespace Papers.arxiv_2509_14763

/-! ### Truncated outer polynomials in `X` and `mod X^{J+1}` differential recurrence -/

/-- Degree-`J` outer polynomial truncation `Φ_{m, J}(X) = ∑_{i=0}^J a_{m + i, i} X^i`. -/
def tsPhiTrunc (b c : ℝ) (m J : ℕ) (X : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (J + 1), (tsCoeff b c (m + i) i : ℂ) * X ^ i

/-- Formal `X`-derivative of `tsPhiTrunc b c m J`. -/
def tsPhiTruncDeriv (b c : ℝ) (m J : ℕ) (X : ℂ) : ℂ :=
  ∑ i ∈ Finset.Icc 1 J, (i : ℂ) * (tsCoeff b c (m + i) i : ℂ) * X ^ (i - 1)

/-- Formal `X`-derivative of `X ↦ X * tsPhiTruncDeriv b c m J X`. -/
def tsXPhiSecond (b c : ℝ) (m J : ℕ) (X : ℂ) : ℂ :=
  ∑ i ∈ Finset.Icc 1 J, ((i : ℂ) ^ 2) * (tsCoeff b c (m + i) i : ℂ) * X ^ (i - 1)

theorem tsPhiTrunc_def (b c : ℝ) (m J : ℕ) (X : ℂ) :
    tsPhiTrunc b c m J X =
      ∑ i ∈ Finset.range (J + 1), (tsCoeff b c (m + i) i : ℂ) * X ^ i := by
  rw [tsPhiTrunc]

theorem tsPhiTruncDeriv_def (b c : ℝ) (m J : ℕ) (X : ℂ) :
    tsPhiTruncDeriv b c m J X =
      ∑ i ∈ Finset.Icc 1 J, (i : ℂ) * (tsCoeff b c (m + i) i : ℂ) * X ^ (i - 1) := by
  rw [tsPhiTruncDeriv]

theorem tsXPhiSecond_def (b c : ℝ) (m J : ℕ) (X : ℂ) :
    tsXPhiSecond b c m J X =
      ∑ i ∈ Finset.Icc 1 J, ((i : ℂ) ^ 2) * (tsCoeff b c (m + i) i : ℂ) * X ^ (i - 1) := by
  rw [tsXPhiSecond]

theorem differentiable_tsPhiTrunc (b c : ℝ) (m J : ℕ) :
    Differentiable ℂ (tsPhiTrunc b c m J) := by
  rw [funext (tsPhiTrunc_def b c m J)]
  intro X
  exact DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_id.pow i).const_mul _

theorem hasDerivAt_tsPhiTrunc (b c : ℝ) (m J : ℕ) (X : ℂ) :
    HasDerivAt (tsPhiTrunc b c m J) (tsPhiTruncDeriv b c m J X) X := by
  rw [funext (tsPhiTrunc_def b c m J), tsPhiTruncDeriv_def]
  have hd : HasDerivAt
      (fun w : ℂ ↦ ∑ i ∈ Finset.range (J + 1), (tsCoeff b c (m + i) i : ℂ) * w ^ i)
      (∑ i ∈ Finset.range (J + 1),
        (tsCoeff b c (m + i) i : ℂ) * ((i : ℂ) * X ^ (i - 1))) X :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i X).const_mul (tsCoeff b c (m + i) i : ℂ)
  refine hd.congr_deriv ?_
  have hsplit : Finset.range (J + 1) = insert 0 (Finset.Icc 1 J) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem hasDerivAt_mul_tsPhiTruncDeriv (b c : ℝ) (m J : ℕ) (X : ℂ) :
    HasDerivAt (fun w ↦ w * tsPhiTruncDeriv b c m J w) (tsXPhiSecond b c m J X) X := by
  have hrw : (fun w ↦ w * tsPhiTruncDeriv b c m J w) =
      fun w ↦ ∑ i ∈ Finset.Icc 1 J, (i : ℂ) * (tsCoeff b c (m + i) i : ℂ) * w ^ i := by
    ext w
    simp only [tsPhiTruncDeriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hpow : w * w ^ (i - 1) = w ^ i := by
      conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    calc
      w * ((i : ℂ) * (tsCoeff b c (m + i) i : ℂ) * w ^ (i - 1))
        = (i : ℂ) * (tsCoeff b c (m + i) i : ℂ) * (w * w ^ (i - 1)) := by ring
      _ = (i : ℂ) * (tsCoeff b c (m + i) i : ℂ) * w ^ i := by rw [hpow]
  rw [hrw, tsXPhiSecond_def]
  have hd : HasDerivAt
      (fun w : ℂ ↦ ∑ i ∈ Finset.Icc 1 J, (i : ℂ) * (tsCoeff b c (m + i) i : ℂ) * w ^ i)
      (∑ i ∈ Finset.Icc 1 J,
        ((i : ℂ) * (tsCoeff b c (m + i) i : ℂ)) * ((i : ℂ) * X ^ (i - 1))) X :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i X).const_mul _
  exact hd.congr_deriv (Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma sum_Icc_one_eq_sum_range (N : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ Finset.Icc 1 N, f i = ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
    ring

private lemma sum_Icc_two_eq_sum_range (N : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ Finset.Icc 2 (N + 1), f i = ∑ j ∈ Finset.range N, f (j + 2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsp : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
    ring

/-- Exact coefficient extraction of `S(X) Φ'_{m, J+1}(X) - (c + X) Φ_{m, J+1}(X)` up to `X^J`,
leaving a remainder `X ^ (J + 1) * R₀(X)` analytic on `ℂ`. -/
private lemma first_order_X_expansion (b c : ℝ) (m J : ℕ) :
    ∃ R₀ : ℂ → ℂ, Differentiable ℂ R₀ ∧ ∀ X : ℂ,
      tsS b c X * tsPhiTruncDeriv b c m (J + 1) X -
          ((c : ℂ) + X) * tsPhiTrunc b c m (J + 1) X =
        (∑ j ∈ Finset.range (J + 1),
          ((((b ^ 2 + c ^ 2) * ((j + 1 : ℕ) : ℝ) * tsCoeff b c (m + j + 1) (j + 1) +
            c * (2 * (j : ℝ) - 1) * tsCoeff b c (m + j) j +
            if 1 ≤ j then ((j : ℝ) - 2) * tsCoeff b c (m + j - 1) (j - 1) else 0 : ℝ) : ℂ)) *
            X ^ j) +
          X ^ (J + 1) * R₀ X := by
  set a : ℕ → ℂ := fun i ↦ (tsCoeff b c (m + i) i : ℂ)
  set R₀ : ℂ → ℂ := fun X ↦
    2 * (c : ℂ) * ((J + 1 : ℕ) : ℂ) * a (J + 1) +
      (((J : ℝ) : ℂ) * a J + (((J + 1 : ℕ) : ℂ) * a (J + 1)) * X) -
      ((c : ℂ) * a (J + 1) + a J + a (J + 1) * X)
  have hR₀_diff : Differentiable ℂ R₀ := by dsimp only [R₀]; fun_prop
  refine ⟨R₀, hR₀_diff, fun X ↦ ?_⟩
  have hS : tsS b c X = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) + 2 * (c : ℂ) * X + X ^ 2 := by
    rw [tsS_def]; push_cast; ring
  have hphi' : tsPhiTruncDeriv b c m (J + 1) X =
      ∑ j ∈ Finset.range (J + 1), ((j + 1 : ℕ) : ℂ) * a (j + 1) * X ^ j := by
    rw [tsPhiTruncDeriv_def, sum_Icc_one_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [a]
  have h_bc_phi' : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * tsPhiTruncDeriv b c m (J + 1) X =
      ∑ j ∈ Finset.range (J + 1),
        ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) * a (j + 1) * X ^ j := by
    rw [hphi', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h_2cX_phi' : 2 * (c : ℂ) * X * tsPhiTruncDeriv b c m (J + 1) X =
      (∑ j ∈ Finset.range (J + 1), 2 * (c : ℂ) * (j : ℂ) * a j * X ^ j) +
        X ^ (J + 1) * (2 * (c : ℂ) * ((J + 1 : ℕ) : ℂ) * a (J + 1)) := by
    rw [hphi', Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range (J + 1),
        2 * (c : ℂ) * X * (((j + 1 : ℕ) : ℂ) * a (j + 1) * X ^ j) =
        ∑ j ∈ Finset.range (J + 1),
          2 * (c : ℂ) * ((j + 1 : ℕ) : ℂ) * a (j + 1) * X ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [h1]
    have hshift : (∑ j ∈ Finset.range (J + 1),
        2 * (c : ℂ) * (j : ℂ) * a j * X ^ j) +
        X ^ (J + 1) * (2 * (c : ℂ) * ((J + 1 : ℕ) : ℂ) * a (J + 1)) =
        ∑ j ∈ Finset.range (J + 2), 2 * (c : ℂ) * (j : ℂ) * a j * X ^ j := by
      rw [Finset.sum_range_succ (n := J + 1)]; ring
    rw [hshift, Finset.sum_range_succ' _ (J + 1)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have h_X2_phi' : X ^ 2 * tsPhiTruncDeriv b c m (J + 1) X =
      (∑ j ∈ Finset.range (J + 1),
        (if 1 ≤ j then (((j : ℝ) - 1 : ℝ) : ℂ) * a (j - 1) else 0) * X ^ j) +
        X ^ (J + 1) * (((J : ℝ) : ℂ) * a J + (((J + 1 : ℕ) : ℂ) * a (J + 1)) * X) := by
    rw [hphi', Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range (J + 1),
        X ^ 2 * (((j + 1 : ℕ) : ℂ) * a (j + 1) * X ^ j) =
        ∑ j ∈ Finset.range (J + 1), ((j + 1 : ℕ) : ℂ) * a (j + 1) * X ^ (j + 2) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1]
    clear R₀ hR₀_diff hphi' h_bc_phi' h_2cX_phi' h1
    induction J with
    | zero =>
      simp [pow_succ]; ring
    | succ k ih =>
      rw [Finset.sum_range_succ (n := k + 1), ih, Finset.sum_range_succ (n := k + 1)]
      simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow_succ X (k + 1), pow_succ X (k + 2)]
      push_cast; ring
  have h_cX_phi : ((c : ℂ) + X) * tsPhiTrunc b c m (J + 1) X =
      (∑ j ∈ Finset.range (J + 1),
        ((c : ℂ) * a j + if 1 ≤ j then a (j - 1) else 0) * X ^ j) +
        X ^ (J + 1) * ((c : ℂ) * a (J + 1) + a J + a (J + 1) * X) := by
    rw [tsPhiTrunc_def]
    change ((c : ℂ) + X) * ∑ i ∈ Finset.range (J + 2), a i * X ^ i = _
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    have hc_part : (∑ i ∈ Finset.range (J + 2), (c : ℂ) * (a i * X ^ i)) =
        (∑ j ∈ Finset.range (J + 1), (c : ℂ) * a j * X ^ j) +
          X ^ (J + 1) * ((c : ℂ) * a (J + 1)) := by
      rw [Finset.sum_range_succ]
      have hs : ∑ x ∈ Finset.range (J + 1), (c : ℂ) * (a x * X ^ x) =
          ∑ j ∈ Finset.range (J + 1), (c : ℂ) * a j * X ^ j :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hs]; ring
    have hX_part : (∑ i ∈ Finset.range (J + 2), X * (a i * X ^ i)) =
        (∑ j ∈ Finset.range (J + 1), (if 1 ≤ j then a (j - 1) else 0) * X ^ j) +
          X ^ (J + 1) * (a J + a (J + 1) * X) := by
      have hrw1 : ∑ i ∈ Finset.range (J + 2), X * (a i * X ^ i) =
          ∑ i ∈ Finset.range (J + 2), a i * X ^ (i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
      rw [hrw1, Finset.sum_range_succ (n := J + 1), Finset.sum_range_succ (n := J)]
      have hsh : (∑ j ∈ Finset.range (J + 1), (if 1 ≤ j then a (j - 1) else 0) * X ^ j) =
          ∑ i ∈ Finset.range J, a i * X ^ (i + 1) := by
        rw [Finset.sum_range_succ']
        simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
          show ∀ k : ℕ, 1 ≤ k + 1 by omega, Nat.add_sub_cancel]
      rw [hsh, pow_succ X (J + 1)]; ring
    rw [hc_part, hX_part]
    have hcomb : (∑ j ∈ Finset.range (J + 1), (c : ℂ) * a j * X ^ j) +
        (∑ j ∈ Finset.range (J + 1), (if 1 ≤ j then a (j - 1) else 0) * X ^ j) =
        ∑ j ∈ Finset.range (J + 1), ((c : ℂ) * a j + if 1 ≤ j then a (j - 1) else 0) * X ^ j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linear_combination hcomb
  rw [hS, add_mul, add_mul, h_bc_phi', h_2cX_phi', h_X2_phi', h_cX_phi]
  dsimp only [R₀]
  have hsum_comb :
      (∑ j ∈ Finset.range (J + 1),
          ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * ((j + 1 : ℕ) : ℂ) * a (j + 1) * X ^ j) +
        (∑ j ∈ Finset.range (J + 1), 2 * (c : ℂ) * (j : ℂ) * a j * X ^ j) +
        (∑ j ∈ Finset.range (J + 1),
          (if 1 ≤ j then (((j : ℝ) - 1 : ℝ) : ℂ) * a (j - 1) else 0) * X ^ j) -
        (∑ j ∈ Finset.range (J + 1),
          ((c : ℂ) * a j + if 1 ≤ j then a (j - 1) else 0) * X ^ j) =
      ∑ j ∈ Finset.range (J + 1),
        ((((b ^ 2 + c ^ 2) * ((j + 1 : ℕ) : ℝ) * tsCoeff b c (m + j + 1) (j + 1) +
          c * (2 * (j : ℝ) - 1) * tsCoeff b c (m + j) j +
          if 1 ≤ j then ((j : ℝ) - 2) * tsCoeff b c (m + j - 1) (j - 1) else 0 : ℝ) : ℂ)) *
          X ^ j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj1 : 1 ≤ j
    · simp only [hj1, ↓reduceIte]
      dsimp only [a]
      rw [show m + (j + 1) = m + j + 1 by omega, show m + j - 1 = m + (j - 1) by omega]
      push_cast; ring
    · simp only [hj1, ↓reduceIte]
      dsimp only [a]
      rw [show m + (j + 1) = m + j + 1 by omega]
      push_cast; ring
  linear_combination hsum_comb

/-- `m = 0` polynomial ODE modulo `X ^ (J + 1)`:
`S(X) Φ'_{0, J+1}(X) - (c + X) Φ_{0, J+1}(X) = X ^ (J + 1) * R₀(X)`. -/
theorem tsPhiTrunc_zero_ode {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (J : ℕ) :
    ∃ R₀ : ℂ → ℂ, Differentiable ℂ R₀ ∧ ∀ X : ℂ,
      tsS b c X * tsPhiTruncDeriv b c 0 (J + 1) X -
        ((c : ℂ) + X) * tsPhiTrunc b c 0 (J + 1) X = X ^ (J + 1) * R₀ X := by
  have hbc : b ^ 2 + c ^ 2 ≠ 0 := (add_pos (pow_pos hb 2) (pow_pos hc 2)).ne'
  obtain ⟨R₀, hR₀_diff, hexp⟩ := first_order_X_expansion b c 0 J
  refine ⟨R₀, hR₀_diff, fun X ↦ ?_⟩
  rw [hexp X]
  suffices hzero : ∑ j ∈ Finset.range (J + 1),
      ((((b ^ 2 + c ^ 2) * ((j + 1 : ℕ) : ℝ) * tsCoeff b c (0 + j + 1) (j + 1) +
        c * (2 * (j : ℝ) - 1) * tsCoeff b c (0 + j) j +
        if 1 ≤ j then ((j : ℝ) - 2) * tsCoeff b c (0 + j - 1) (j - 1) else 0 : ℝ) : ℂ)) *
        X ^ j = 0 by
    rw [hzero, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  suffices hreal : (b ^ 2 + c ^ 2) * ((j + 1 : ℕ) : ℝ) * tsCoeff b c (j + 1) (j + 1) +
      c * (2 * (j : ℝ) - 1) * tsCoeff b c j j +
      (if 1 ≤ j then ((j : ℝ) - 2) * tsCoeff b c (j - 1) (j - 1) else 0) = 0 by
    simp only [Nat.zero_add]
    rw [hreal, Complex.ofReal_zero, zero_mul]
  have hrec := tsCoeff_recurrence b c (n := j + 1) (i := j + 1) (by omega) le_rfl
  rw [tsCoeff_of_lt b c (by omega : j + 1 < j + 2), mul_zero,
    show j + 1 - 1 = j by omega] at hrec
  rw [tsCoeff_of_lt b c (by omega : j < j + 1), mul_zero, add_zero] at hrec
  have hs1 : ∑ k ∈ Finset.Icc 1 (j + 1), tsEigenvalue b c k * tsCoeff b c (j + 1 - k) (j + 1) =
      0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [tsCoeff_of_lt b c (by omega), mul_zero]
  have hs2 : ∑ k ∈ Finset.Icc 0 j, tsEigenvalue b c k * tsCoeff b c (j - k) j =
      tsCoeff b c j j := by
    have hsplit : Finset.Icc 0 j = insert 0 (Finset.Icc 1 j) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.sub_zero, tsEigenvalue_zero, one_mul]
    have htail : ∑ k ∈ Finset.Icc 1 j, tsEigenvalue b c k * tsCoeff b c (j - k) j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [tsCoeff_of_lt b c (by omega), mul_zero]
    rw [htail, add_zero]
  rw [hs1, hs2] at hrec
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [show ¬(1 ≤ 0) by omega, show ¬(2 ≤ 0 + 1 ∧ 2 ≤ 0 + 1) by omega, ↓reduceIte,
      mul_zero, sub_zero, Nat.cast_zero, zero_add, Nat.cast_one] at hrec ⊢
    field_simp [hbc] at hrec
    linarith
  · have hj1 : 1 ≤ j := by omega
    have h2j : 2 ≤ j + 1 ∧ 2 ≤ j + 1 := ⟨by omega, by omega⟩
    simp only [hj1, h2j, and_self, ↓reduceIte, show j + 1 - 2 = j - 1 by omega] at hrec ⊢
    have hs3 : ∑ k ∈ Finset.Icc 0 (j - 1),
        tsEigenvalue b c k * tsCoeff b c (j - 1 - k) (j - 1) =
        tsCoeff b c (j - 1) (j - 1) := by
      have hsplit : Finset.Icc 0 (j - 1) = insert 0 (Finset.Icc 1 (j - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.sub_zero, tsEigenvalue_zero, one_mul]
      have htail : ∑ k ∈ Finset.Icc 1 (j - 1),
          tsEigenvalue b c k * tsCoeff b c (j - 1 - k) (j - 1) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          rw [tsCoeff_of_lt b c (by omega), mul_zero]
      rw [htail, add_zero]
    rw [hs3, Nat.cast_add, Nat.cast_one] at hrec
    field_simp [hbc] at hrec
    linarith [show (b ^ 2 + c ^ 2) * ((j + 1 : ℕ) : ℝ) * tsCoeff b c (j + 1) (j + 1) =
      ((j : ℝ) + 1) * tsCoeff b c (j + 1) (j + 1) * (b ^ 2 + c ^ 2) by push_cast; ring]

/-- Coefficient-level `m ≥ 1` identity deduced from `tsCoeff_recurrence` at `(m + j + 1, j + 1)`. -/
private lemma pos_ode_coeff_eq {b c : ℝ} (hbc : b ^ 2 + c ^ 2 ≠ 0) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (b ^ 2 + c ^ 2) * ((j + 1 : ℕ) : ℝ) * tsCoeff b c (m + j + 1) (j + 1) +
        c * (2 * (j : ℝ) - 1) * tsCoeff b c (m + j) j +
        (if 1 ≤ j then ((j : ℝ) - 2) * tsCoeff b c (m + j - 1) (j - 1) else 0) =
      -(b ^ 2 + c ^ 2) * ((j + 2 : ℕ) : ℝ) ^ 2 * tsCoeff b c (m + j + 1) (j + 2) -
        c * ((j + 1 : ℕ) : ℝ) ^ 2 * tsCoeff b c (m + j) (j + 1) +
        ∑ k ∈ Finset.Icc 1 m, tsEigenvalue b c k *
          ((b ^ 2 + c ^ 2) * tsCoeff b c (m - k + (j + 1)) (j + 1) +
            2 * c * tsCoeff b c (m - k + j) j +
            if 1 ≤ j then tsCoeff b c (m - k + (j - 1)) (j - 1) else 0) := by
  have hrec := tsCoeff_recurrence b c (n := m + j + 1) (i := j + 1) (by omega) (by omega)
  rw [show m + j + 1 - 1 = m + j by omega, Nat.add_sub_cancel] at hrec
  have hs1 : ∑ k ∈ Finset.Icc 1 (m + j + 1),
      tsEigenvalue b c k * tsCoeff b c (m + j + 1 - k) (j + 1) =
      ∑ k ∈ Finset.Icc 1 m, tsEigenvalue b c k * tsCoeff b c (m - k + (j + 1)) (j + 1) := by
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : m ≤ m + j + 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [show m + j + 1 - k = m - k + (j + 1) by omega]
    · intro k hk hnot
      rw [Finset.mem_Icc] at hk hnot
      rw [tsCoeff_of_lt b c (by omega), mul_zero]
  have hs2 : ∑ k ∈ Finset.Icc 0 (m + j), tsEigenvalue b c k * tsCoeff b c (m + j - k) j =
      tsCoeff b c (m + j) j +
        ∑ k ∈ Finset.Icc 1 m, tsEigenvalue b c k * tsCoeff b c (m - k + j) j := by
    have hsp : Finset.Icc 0 (m + j) = insert 0 (Finset.Icc 1 (m + j)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), Nat.sub_zero, tsEigenvalue_zero, one_mul]
    congr 1
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : m ≤ m + j))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [show m + j - k = m - k + j by omega]
    · intro k hk hnot
      rw [Finset.mem_Icc] at hk hnot
      rw [tsCoeff_of_lt b c (by omega), mul_zero]
  rw [hs1, hs2] at hrec
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [show ¬(1 ≤ 0) by omega, show ¬(2 ≤ m + 0 + 1 ∧ 2 ≤ 0 + 1) by omega, ↓reduceIte,
      Nat.zero_add, mul_zero, sub_zero, add_zero] at hrec ⊢
    have hsum_split : ∑ k ∈ Finset.Icc 1 m,
        tsEigenvalue b c k * ((b ^ 2 + c ^ 2) * tsCoeff b c (m - k + 1) 1 +
          2 * c * tsCoeff b c (m - k) 0) =
        (b ^ 2 + c ^ 2) * (∑ k ∈ Finset.Icc 1 m,
            tsEigenvalue b c k * tsCoeff b c (m - k + 1) 1) +
          2 * c * ∑ k ∈ Finset.Icc 1 m,
            tsEigenvalue b c k * tsCoeff b c (m - k) 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_split]
    have hm_mul := congr_arg (· * (b ^ 2 + c ^ 2)) hrec
    field_simp [hbc] at hm_mul
    push_cast at hm_mul ⊢
    linarith
  · have hj1 : 1 ≤ j := by omega
    have h2j : 2 ≤ m + j + 1 ∧ 2 ≤ j + 1 := ⟨by omega, by omega⟩
    simp only [hj1, h2j, and_self, ↓reduceIte,
      show m + j + 1 - 2 = m + j - 1 by omega, show j + 1 - 2 = j - 1 by omega] at hrec ⊢
    have hs3 : ∑ k ∈ Finset.Icc 0 (m + j - 1),
        tsEigenvalue b c k * tsCoeff b c (m + j - 1 - k) (j - 1) =
        tsCoeff b c (m + j - 1) (j - 1) +
          ∑ k ∈ Finset.Icc 1 m, tsEigenvalue b c k * tsCoeff b c (m - k + (j - 1)) (j - 1) := by
      have hsp : Finset.Icc 0 (m + j - 1) = insert 0 (Finset.Icc 1 (m + j - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), Nat.sub_zero, tsEigenvalue_zero, one_mul]
      congr 1
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : m ≤ m + j - 1))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [show m + j - 1 - k = m - k + (j - 1) by omega]
      · intro k hk hnot
        rw [Finset.mem_Icc] at hk hnot
        rw [tsCoeff_of_lt b c (by omega), mul_zero]
    rw [hs3] at hrec
    rw [show m + j - 1 = m + (j - 1) by omega] at hrec ⊢
    have hsum_split : ∑ k ∈ Finset.Icc 1 m,
        tsEigenvalue b c k * ((b ^ 2 + c ^ 2) * tsCoeff b c (m - k + (j + 1)) (j + 1) +
          2 * c * tsCoeff b c (m - k + j) j + tsCoeff b c (m - k + (j - 1)) (j - 1)) =
        (b ^ 2 + c ^ 2) * (∑ k ∈ Finset.Icc 1 m,
            tsEigenvalue b c k * tsCoeff b c (m - k + (j + 1)) (j + 1)) +
          2 * c * (∑ k ∈ Finset.Icc 1 m,
            tsEigenvalue b c k * tsCoeff b c (m - k + j) j) +
          ∑ k ∈ Finset.Icc 1 m,
            tsEigenvalue b c k * tsCoeff b c (m - k + (j - 1)) (j - 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_split]
    have hm_mul := congr_arg (· * (b ^ 2 + c ^ 2)) hrec
    field_simp [hbc] at hm_mul
    push_cast at hm_mul ⊢
    linarith

/-- Expansion of `S(X) Φ_{n, J+2}(X)` up to `X ^ (J + 1)`. -/
private lemma mul_tsS_tsPhiTrunc_expansion (b c : ℝ) (n J : ℕ) :
    ∃ R_S : ℂ → ℂ, Differentiable ℂ R_S ∧ ∀ X : ℂ,
      tsS b c X * tsPhiTrunc b c n (J + 2) X =
        ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * (tsCoeff b c n 0 : ℂ) +
        (∑ j ∈ Finset.range (J + 1),
          ((((b ^ 2 + c ^ 2) * tsCoeff b c (n + (j + 1)) (j + 1) +
            2 * c * tsCoeff b c (n + j) j +
            if 1 ≤ j then tsCoeff b c (n + (j - 1)) (j - 1) else 0 : ℝ) : ℂ)) * X ^ (j + 1)) +
        X ^ (J + 2) * R_S X := by
  set a : ℕ → ℂ := fun i ↦ (tsCoeff b c (n + i) i : ℂ)
  set R_S : ℂ → ℂ := fun X ↦
    ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * a (J + 2) +
      2 * (c : ℂ) * (a (J + 1) + a (J + 2) * X) +
      (a J + a (J + 1) * X + a (J + 2) * X ^ 2)
  have hRS_diff : Differentiable ℂ R_S := by dsimp only [R_S]; fun_prop
  refine ⟨R_S, hRS_diff, fun X ↦ ?_⟩
  have hS : tsS b c X = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) + 2 * (c : ℂ) * X + X ^ 2 := by
    rw [tsS_def]; push_cast; ring
  rw [tsPhiTrunc_def]
  change tsS b c X * ∑ i ∈ Finset.range (J + 3), a i * X ^ i = _
  rw [hS, add_mul, add_mul]
  have hp0 : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * (∑ i ∈ Finset.range (J + 3), a i * X ^ i) =
      ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * a 0 +
      (∑ j ∈ Finset.range (J + 1), ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * a (j + 1) * X ^ (j + 1)) +
      X ^ (J + 2) * (((b ^ 2 + c ^ 2 : ℝ) : ℂ) * a (J + 2)) := by
    rw [Finset.sum_range_succ (n := J + 2), Finset.sum_range_succ' _ (J + 1), pow_zero, mul_one,
      mul_add, mul_add, Finset.mul_sum]
    have hs : ∑ k ∈ Finset.range (J + 1), ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * (a (k + 1) * X ^ (k + 1)) =
        ∑ j ∈ Finset.range (J + 1), ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * a (j + 1) * X ^ (j + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs]; ring
  have hp1 : 2 * (c : ℂ) * X * (∑ i ∈ Finset.range (J + 3), a i * X ^ i) =
      (∑ j ∈ Finset.range (J + 1), 2 * (c : ℂ) * a j * X ^ (j + 1)) +
      X ^ (J + 2) * (2 * (c : ℂ) * (a (J + 1) + a (J + 2) * X)) := by
    rw [Finset.sum_range_succ (n := J + 2), Finset.sum_range_succ (n := J + 1),
      mul_add, mul_add, Finset.mul_sum]
    have hs : ∑ j ∈ Finset.range (J + 1), 2 * (c : ℂ) * X * (a j * X ^ j) =
        ∑ j ∈ Finset.range (J + 1), 2 * (c : ℂ) * a j * X ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [hs, pow_succ X (J + 1)]; ring
  have hp2 : X ^ 2 * (∑ i ∈ Finset.range (J + 3), a i * X ^ i) =
      (∑ j ∈ Finset.range (J + 1), (if 1 ≤ j then a (j - 1) else 0) * X ^ (j + 1)) +
      X ^ (J + 2) * (a J + a (J + 1) * X + a (J + 2) * X ^ 2) := by
    rw [Finset.sum_range_succ (n := J + 2), Finset.sum_range_succ (n := J + 1),
      Finset.sum_range_succ (n := J), mul_add, mul_add, mul_add, Finset.mul_sum]
    have hsh : (∑ j ∈ Finset.range (J + 1), (if 1 ≤ j then a (j - 1) else 0) * X ^ (j + 1)) =
        ∑ i ∈ Finset.range J, X ^ 2 * (a i * X ^ i) := by
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
        show ∀ k : ℕ, 1 ≤ k + 1 by omega, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsh]; ring
  rw [hp0, hp1, hp2]
  dsimp only [R_S]
  have ha0 : a 0 = (tsCoeff b c n 0 : ℂ) := by simp [a]
  rw [ha0]
  have hcomb :
      (∑ j ∈ Finset.range (J + 1), ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * a (j + 1) * X ^ (j + 1)) +
      (∑ j ∈ Finset.range (J + 1), 2 * (c : ℂ) * a j * X ^ (j + 1)) +
      (∑ j ∈ Finset.range (J + 1), (if 1 ≤ j then a (j - 1) else 0) * X ^ (j + 1)) =
      ∑ j ∈ Finset.range (J + 1),
        ((((b ^ 2 + c ^ 2) * tsCoeff b c (n + (j + 1)) (j + 1) +
          2 * c * tsCoeff b c (n + j) j +
          if 1 ≤ j then tsCoeff b c (n + (j - 1)) (j - 1) else 0 : ℝ) : ℂ)) * X ^ (j + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    split_ifs <;> · push_cast; ring
  linear_combination hcomb

/-- `m ≥ 1` polynomial differential recurrence modulo `X ^ (J + 2)`. -/
theorem tsPhiTrunc_pos_ode {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m)
    (J : ℕ) :
    ∃ R_m : ℂ → ℂ, Differentiable ℂ R_m ∧ ∀ X : ℂ,
      X * (tsS b c X * tsPhiTruncDeriv b c m (J + 2) X -
          ((c : ℂ) + X) * tsPhiTrunc b c m (J + 2) X) =
        -tsD b c X * tsXPhiSecond b c (m - 1) (J + 2) X +
          tsS b c X * (∑ k ∈ Finset.Icc 1 m,
            (tsEigenvalue b c k : ℂ) * tsPhiTrunc b c (m - k) (J + 2) X) +
          X ^ (J + 2) * R_m X := by
  have hbc : b ^ 2 + c ^ 2 ≠ 0 := (add_pos (pow_pos hb 2) (pow_pos hc 2)).ne'
  obtain ⟨R₀, hR₀_diff, hexp⟩ := first_order_X_expansion b c m (J + 1)
  choose R_Sk hR_Sk_diff hR_Sk_eq using fun k ↦ mul_tsS_tsPhiTrunc_expansion b c (m - k) J
  set C_top : ℂ :=
    ((((b ^ 2 + c ^ 2) * ((J + 2 : ℕ) : ℝ) * tsCoeff b c (m + (J + 1) + 1) (J + 2) +
      c * (2 * ((J + 1 : ℕ) : ℝ) - 1) * tsCoeff b c (m + (J + 1)) (J + 1) +
      (((J + 1 : ℕ) : ℝ) - 2) * tsCoeff b c (m + J) J : ℝ) : ℂ))
  set R_m : ℂ → ℂ := fun X ↦
    C_top + X * R₀ X +
      (c : ℂ) * (((J + 2 : ℕ) : ℂ) ^ 2) * (tsCoeff b c (m + J + 1) (J + 2) : ℂ) -
      ∑ k ∈ Finset.Icc 1 m, (tsEigenvalue b c k : ℂ) * R_Sk k X
  have hRm_diff : Differentiable ℂ R_m := by
    dsimp only [R_m]
    refine (((differentiable_const _).add (differentiable_id.mul hR₀_diff)).add
      (differentiable_const _)).sub ?_
    intro X
    exact DifferentiableAt.fun_sum fun k _ ↦ ((hR_Sk_diff k) X).const_mul _
  refine ⟨R_m, hRm_diff, fun X ↦ ?_⟩
  -- 1. Expand LHS
  have hlhs : X * (tsS b c X * tsPhiTruncDeriv b c m (J + 2) X -
      ((c : ℂ) + X) * tsPhiTrunc b c m (J + 2) X) =
      (∑ j ∈ Finset.range (J + 1),
        ((((b ^ 2 + c ^ 2) * ((j + 1 : ℕ) : ℝ) * tsCoeff b c (m + j + 1) (j + 1) +
          c * (2 * (j : ℝ) - 1) * tsCoeff b c (m + j) j +
          if 1 ≤ j then ((j : ℝ) - 2) * tsCoeff b c (m + j - 1) (j - 1) else 0 : ℝ) : ℂ)) *
          X ^ (j + 1)) +
      X ^ (J + 2) * (C_top + X * R₀ X) := by
    rw [hexp X, Finset.sum_range_succ (n := J + 1)]
    simp only [show 1 ≤ J + 1 by omega, ↓reduceIte, show m + (J + 1) - 1 = m + J by omega,
      Nat.add_sub_cancel]
    rw [mul_add, mul_add, Finset.mul_sum]
    have hs : ∑ j ∈ Finset.range (J + 1),
        X * (((((b ^ 2 + c ^ 2) * ((j + 1 : ℕ) : ℝ) * tsCoeff b c (m + j + 1) (j + 1) +
          c * (2 * (j : ℝ) - 1) * tsCoeff b c (m + j) j +
          if 1 ≤ j then ((j : ℝ) - 2) * tsCoeff b c (m + j - 1) (j - 1) else 0 : ℝ) : ℂ)) *
            X ^ j) =
        ∑ j ∈ Finset.range (J + 1),
          ((((b ^ 2 + c ^ 2) * ((j + 1 : ℕ) : ℝ) * tsCoeff b c (m + j + 1) (j + 1) +
            c * (2 * (j : ℝ) - 1) * tsCoeff b c (m + j) j +
            if 1 ≤ j then ((j : ℝ) - 2) * tsCoeff b c (m + j - 1) (j - 1) else 0 : ℝ) : ℂ)) *
            X ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [hs]
    dsimp only [C_top]
    have hp1 : X * (C_top * X ^ (J + 1)) = X ^ (J + 2) * C_top := by
      rw [show J + 2 = (J + 1) + 1 by omega, pow_succ]; ring
    have hp2 : X * (X ^ (J + 2) * R₀ X) = X ^ (J + 2) * (X * R₀ X) := by ring
    linear_combination hp1 + hp2
  -- 2. Expand `-tsD * tsXPhiSecond`
  have hrhs1 : -tsD b c X * tsXPhiSecond b c (m - 1) (J + 2) X =
      -((b ^ 2 + c ^ 2 : ℝ) : ℂ) * (tsEigenvalue b c m : ℂ) +
      (∑ j ∈ Finset.range (J + 1),
        (((-(b ^ 2 + c ^ 2) * ((j + 2 : ℕ) : ℝ) ^ 2 * tsCoeff b c (m + j + 1) (j + 2) -
          c * ((j + 1 : ℕ) : ℝ) ^ 2 * tsCoeff b c (m + j) (j + 1) : ℝ) : ℂ)) * X ^ (j + 1)) -
      X ^ (J + 2) * ((c : ℂ) * (((J + 2 : ℕ) : ℂ) ^ 2) *
        (tsCoeff b c (m + J + 1) (J + 2) : ℂ)) := by
    have hD : -tsD b c X = -((b ^ 2 + c ^ 2 : ℝ) : ℂ) - (c : ℂ) * X := by
      rw [tsD_def]; push_cast; ring
    have hsec : tsXPhiSecond b c (m - 1) (J + 2) X =
        (tsEigenvalue b c m : ℂ) +
        ∑ j ∈ Finset.range (J + 1),
          (((j + 2 : ℕ) : ℂ) ^ 2) * (tsCoeff b c (m + j + 1) (j + 2) : ℂ) * X ^ (j + 1) := by
      rw [tsXPhiSecond_def]
      have hsp : Finset.Icc 1 (J + 2) = insert 1 (Finset.Icc 2 (J + 2)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, one_pow, one_mul, Nat.sub_self, pow_zero, mul_one,
        show m - 1 + 1 = m by omega, ← tsEigenvalue_of_ne_zero b c (by omega : m ≠ 0)]
      congr 1
      rw [sum_Icc_two_eq_sum_range (J + 1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [show m - 1 + (j + 2) = m + j + 1 by omega,
        show j + 2 - 1 = j + 1 by omega]
    have hsec_c : (c : ℂ) * X * tsXPhiSecond b c (m - 1) (J + 2) X =
        (∑ j ∈ Finset.range (J + 1),
          (c : ℂ) * (((j + 1 : ℕ) : ℂ) ^ 2) * (tsCoeff b c (m + j) (j + 1) : ℂ) * X ^ (j + 1)) +
        X ^ (J + 2) * ((c : ℂ) * (((J + 2 : ℕ) : ℂ) ^ 2) *
          (tsCoeff b c (m + J + 1) (J + 2) : ℂ)) := by
      rw [tsXPhiSecond_def, sum_Icc_one_eq_sum_range (J + 2),
        Finset.sum_range_succ (n := J + 1), mul_add, Finset.mul_sum]
      simp only [Nat.add_sub_cancel]
      have hs : ∑ j ∈ Finset.range (J + 1),
          (c : ℂ) * X * ((((j + 1 : ℕ) : ℂ) ^ 2) *
            (tsCoeff b c (m - 1 + (j + 1)) (j + 1) : ℂ) * X ^ j) =
          ∑ j ∈ Finset.range (J + 1),
            (c : ℂ) * (((j + 1 : ℕ) : ℂ) ^ 2) *
              (tsCoeff b c (m + j) (j + 1) : ℂ) * X ^ (j + 1) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [show m - 1 + (j + 1) = m + j by omega, pow_succ]; ring
      rw [hs, show m - 1 + (J + 1 + 1) = m + J + 1 by omega,
        show J + 1 + 1 = J + 2 by omega, show J + 2 = (J + 1) + 1 by omega, pow_succ X (J + 1)]
      ring
    rw [hD, sub_mul, hsec_c, hsec, mul_add, Finset.mul_sum]
    have hcomb : (∑ j ∈ Finset.range (J + 1),
          -((b ^ 2 + c ^ 2 : ℝ) : ℂ) *
            ((((j + 2 : ℕ) : ℂ) ^ 2) * (tsCoeff b c (m + j + 1) (j + 2) : ℂ) * X ^ (j + 1))) -
        (∑ j ∈ Finset.range (J + 1),
          (c : ℂ) * (((j + 1 : ℕ) : ℂ) ^ 2) * (tsCoeff b c (m + j) (j + 1) : ℂ) * X ^ (j + 1)) =
        ∑ j ∈ Finset.range (J + 1),
          (((-(b ^ 2 + c ^ 2) * ((j + 2 : ℕ) : ℝ) ^ 2 * tsCoeff b c (m + j + 1) (j + 2) -
            c * ((j + 1 : ℕ) : ℝ) ^ 2 * tsCoeff b c (m + j) (j + 1) : ℝ) : ℂ)) * X ^ (j + 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    linear_combination hcomb
  -- 3. Expand `tsS * ∑ ω_k Φ_{m - k}`
  have hrhs2 : tsS b c X * (∑ k ∈ Finset.Icc 1 m,
      (tsEigenvalue b c k : ℂ) * tsPhiTrunc b c (m - k) (J + 2) X) =
      ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * (tsEigenvalue b c m : ℂ) +
      (∑ j ∈ Finset.range (J + 1),
        ((∑ k ∈ Finset.Icc 1 m, tsEigenvalue b c k *
          ((b ^ 2 + c ^ 2) * tsCoeff b c (m - k + (j + 1)) (j + 1) +
            2 * c * tsCoeff b c (m - k + j) j +
            if 1 ≤ j then tsCoeff b c (m - k + (j - 1)) (j - 1) else 0) : ℝ) : ℂ) * X ^ (j + 1)) +
      X ^ (J + 2) * ∑ k ∈ Finset.Icc 1 m, (tsEigenvalue b c k : ℂ) * R_Sk k X := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.Icc 1 m,
        tsS b c X * ((tsEigenvalue b c k : ℂ) * tsPhiTrunc b c (m - k) (J + 2) X) =
        ((tsEigenvalue b c k : ℂ) * (((b ^ 2 + c ^ 2 : ℝ) : ℂ) * (tsCoeff b c (m - k) 0 : ℂ)) +
          ∑ j ∈ Finset.range (J + 1),
            (tsEigenvalue b c k : ℂ) *
              ((((b ^ 2 + c ^ 2) * tsCoeff b c (m - k + (j + 1)) (j + 1) +
                2 * c * tsCoeff b c (m - k + j) j +
                if 1 ≤ j then tsCoeff b c (m - k + (j - 1)) (j - 1) else 0 : ℝ) : ℂ)) *
                X ^ (j + 1)) +
          X ^ (J + 2) * ((tsEigenvalue b c k : ℂ) * R_Sk k X) := by
      intro k _
      have heq := congr_arg ((tsEigenvalue b c k : ℂ) * ·) (hR_Sk_eq k X)
      have h1 : tsS b c X * ((tsEigenvalue b c k : ℂ) * tsPhiTrunc b c (m - k) (J + 2) X) =
          (tsEigenvalue b c k : ℂ) * (tsS b c X * tsPhiTrunc b c (m - k) (J + 2) X) := by ring
      rw [h1, heq, mul_add, mul_add, Finset.mul_sum]
      have hs : ∑ j ∈ Finset.range (J + 1),
          (tsEigenvalue b c k : ℂ) *
            (((((b ^ 2 + c ^ 2) * tsCoeff b c (m - k + (j + 1)) (j + 1) +
              2 * c * tsCoeff b c (m - k + j) j +
              if 1 ≤ j then tsCoeff b c (m - k + (j - 1)) (j - 1) else 0 : ℝ) : ℂ)) *
              X ^ (j + 1)) =
          ∑ j ∈ Finset.range (J + 1),
            (tsEigenvalue b c k : ℂ) *
              ((((b ^ 2 + c ^ 2) * tsCoeff b c (m - k + (j + 1)) (j + 1) +
                2 * c * tsCoeff b c (m - k + j) j +
                if 1 ≤ j then tsCoeff b c (m - k + (j - 1)) (j - 1) else 0 : ℝ) : ℂ)) *
                X ^ (j + 1) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hc0 : ∑ k ∈ Finset.Icc 1 m,
        (tsEigenvalue b c k : ℂ) * (((b ^ 2 + c ^ 2 : ℝ) : ℂ) * (tsCoeff b c (m - k) 0 : ℂ)) =
        ((b ^ 2 + c ^ 2 : ℝ) : ℂ) * (tsEigenvalue b c m : ℂ) := by
      have hsp : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp; omega), Nat.sub_self, tsCoeff_zero_zero,
        Complex.ofReal_one, mul_one]
      have h0 : ∑ k ∈ Finset.Icc 1 (m - 1),
          (tsEigenvalue b c k : ℂ) * (((b ^ 2 + c ^ 2 : ℝ) : ℂ) * (tsCoeff b c (m - k) 0 : ℂ)) =
          0 := Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [tsCoeff_of_ne_zero_zero b c (by omega), Complex.ofReal_zero, mul_zero, mul_zero]
      rw [h0, add_zero]; ring
    have hcomm : ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range (J + 1),
        (tsEigenvalue b c k : ℂ) *
          ((((b ^ 2 + c ^ 2) * tsCoeff b c (m - k + (j + 1)) (j + 1) +
            2 * c * tsCoeff b c (m - k + j) j +
            if 1 ≤ j then tsCoeff b c (m - k + (j - 1)) (j - 1) else 0 : ℝ) : ℂ)) *
          X ^ (j + 1) =
        ∑ j ∈ Finset.range (J + 1),
          ((∑ k ∈ Finset.Icc 1 m, tsEigenvalue b c k *
            ((b ^ 2 + c ^ 2) * tsCoeff b c (m - k + (j + 1)) (j + 1) +
              2 * c * tsCoeff b c (m - k + j) j +
              if 1 ≤ j then tsCoeff b c (m - k + (j - 1)) (j - 1) else 0) : ℝ) : ℂ) *
          X ^ (j + 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      push_cast; rfl
    rw [hc0, hcomm]
  rw [hlhs, hrhs1, hrhs2]
  dsimp only [R_m]
  have hsum_eq :
      (∑ j ∈ Finset.range (J + 1),
          ((((b ^ 2 + c ^ 2) * ((j + 1 : ℕ) : ℝ) * tsCoeff b c (m + j + 1) (j + 1) +
            c * (2 * (j : ℝ) - 1) * tsCoeff b c (m + j) j +
            if 1 ≤ j then ((j : ℝ) - 2) * tsCoeff b c (m + j - 1) (j - 1) else 0 : ℝ) : ℂ)) *
            X ^ (j + 1)) =
      (∑ j ∈ Finset.range (J + 1),
          (((-(b ^ 2 + c ^ 2) * ((j + 2 : ℕ) : ℝ) ^ 2 * tsCoeff b c (m + j + 1) (j + 2) -
            c * ((j + 1 : ℕ) : ℝ) ^ 2 * tsCoeff b c (m + j) (j + 1) : ℝ) : ℂ)) * X ^ (j + 1)) +
      (∑ j ∈ Finset.range (J + 1),
          ((∑ k ∈ Finset.Icc 1 m, tsEigenvalue b c k *
            ((b ^ 2 + c ^ 2) * tsCoeff b c (m - k + (j + 1)) (j + 1) +
              2 * c * tsCoeff b c (m - k + j) j +
              if 1 ≤ j then tsCoeff b c (m - k + (j - 1)) (j - 1) else 0) : ℝ) : ℂ) *
            X ^ (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, ← Complex.ofReal_add, pos_ode_coeff_eq hbc hm j]
  linear_combination hsum_eq


end Papers.arxiv_2509_14763
