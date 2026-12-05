module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Papers.arxiv_2503_07793.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07793.CubicNonSquare
import Papers.arxiv_2503_07793.DivisibilityLemmas
import Papers.arxiv_2503_07793.PellDivisibility

/-!
# Section 3.3, Case 1: Cubic Times Linear Quartic Witness Construction

This module formalizes Case 1 of Theorem 3.6 in Cung and Duong Hong (`arXiv:2503.07793v1`),
under standard Lean axioms: for $P = A B$ with $\deg A = 3$, $\deg B = 1$, and strictly positive
coefficients on both factors, using `exists_cubic_schinzel_nonSquare` and modular periodicity of
the Pell sequence `pellS` forces $p = e Q(2l) + f$ to divide $B(Q(g(u)))$, yielding infinitely
many $n \ge N$ with $P(n) \ne 0$, $P(n) \mid n!$, and `Nat.maxPrimeFac (P.eval n).natAbs < n`.

## Main declarations

- `Papers.arxiv_2503_07793.quartic_cubic_linear_posCoeffs_witnesses`: Case 1 witness family for
  positive-coefficient cubic-times-linear quartics.

## Source correspondence

- `main.tex`, Section 3.3, Case 1 (lines 228–252).

## Formalization notes

- In `main.tex` line 235, $p = e P(2k) + f$ is a typographical slip for $p = e Q(g(0)) + f =
  e Q(2k) + f$, matching the congruence used on line 250.
-/

open scoped BigOperators Polynomial
open Polynomial Finset

namespace Papers.arxiv_2503_07793

private lemma exists_nat_forall_ge_eval_pos_c1 {Q : ℤ[X]} (hlead : 0 < Q.leadingCoeff) :
    ∃ Y : ℕ, ∀ y ≥ Y, 0 < Q.eval (y : ℤ) := by
  set m := Q.natDegree
  set B : ℤ := ∑ j ∈ Finset.range m, |Q.coeff j|
  refine ⟨B.toNat + 1, fun y hy ↦ ?_⟩
  have hy_pos : (0 : ℤ) < (y : ℤ) := by exact_mod_cast (by omega : 0 < y)
  have hy_gt_B : B < (y : ℤ) := by
    linarith [Int.self_le_toNat B, (by exact_mod_cast hy : (B.toNat : ℤ) + 1 ≤ y)]
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  have hlow : -((y : ℤ) ^ m) < ∑ j ∈ Finset.range m, Q.coeff j * (y : ℤ) ^ j := by
    have habs : |∑ j ∈ Finset.range m, Q.coeff j * (y : ℤ) ^ j| ≤ B * (y : ℤ) ^ (m - 1) := by
      calc |∑ j ∈ Finset.range m, Q.coeff j * (y : ℤ) ^ j|
        _ ≤ ∑ j ∈ Finset.range m, |Q.coeff j * (y : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range m, |Q.coeff j| * (y : ℤ) ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (pow_nonneg hy_pos.le j)]
        _ ≤ ∑ j ∈ Finset.range m, |Q.coeff j| * (y : ℤ) ^ (m - 1) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ y))
              (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _)
        _ = B * (y : ℤ) ^ (m - 1) := by rw [← Finset.sum_mul]
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0]; simp
    · have hpow_gt : B * (y : ℤ) ^ (m - 1) < (y : ℤ) ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        exact mul_lt_mul_of_pos_right hy_gt_B (pow_pos hy_pos (m - 1))
      linarith [(abs_le.mp habs).1]
  have htop : (y : ℤ) ^ m ≤ Q.leadingCoeff * (y : ℤ) ^ m := by
    have h1 : (1 : ℤ) ≤ Q.leadingCoeff := hlead
    nlinarith [pow_pos hy_pos m]
  change -((y : ℤ) ^ m) < _ at hlow
  change 0 < (∑ x ∈ Finset.range m, Q.coeff x * (y : ℤ) ^ x) + Q.leadingCoeff * (y : ℤ) ^ m
  linarith

private lemma natAbs_eval_le_sum_coeff_mul_pow_c1 {P : ℤ[X]} {d : ℕ} (hdeg : P.natDegree ≤ d)
    {z : ℤ} (hz : 1 ≤ z.natAbs) :
    (P.eval z).natAbs ≤ (∑ j ∈ Finset.range (d + 1), (P.coeff j).natAbs) * z.natAbs ^ d := by
  have hz1 : (1 : ℤ) ≤ |z| := by
    have h : (1 : ℤ) ≤ (z.natAbs : ℤ) := by exact_mod_cast hz
    rwa [Int.natCast_natAbs] at h
  have habs : |P.eval z| ≤ (∑ j ∈ Finset.range (d + 1), |P.coeff j|) * |z| ^ d := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    calc |∑ j ∈ Finset.range (d + 1), P.coeff j * z ^ j|
      _ ≤ ∑ j ∈ Finset.range (d + 1), |P.coeff j * z ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (d + 1), |P.coeff j| * |z| ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow]
      _ ≤ ∑ j ∈ Finset.range (d + 1), |P.coeff j| * |z| ^ d :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range (d + 1), |P.coeff j|) * |z| ^ d := by rw [← Finset.sum_mul]
  have hcast : ((P.eval z).natAbs : ℤ) ≤
      (((∑ j ∈ Finset.range (d + 1), (P.coeff j).natAbs) * z.natAbs ^ d : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    refine habs.trans (le_of_eq ?_)
    push_cast
    rfl
  exact Int.ofNat_le.mp hcast

private lemma exists_natAbs_ge_eval_ne_zero_c1 {P : ℤ[X]} (hP : P ≠ 0) :
    ∃ Y : ℕ, ∀ z : ℤ, Y ≤ z.natAbs → P.eval z ≠ 0 := by
  classical
  refine ⟨P.roots.toFinset.sup Int.natAbs + 1, fun z hz hev ↦ ?_⟩
  have hmem : z ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hev)
  have hle : z.natAbs ≤ P.roots.toFinset.sup Int.natAbs := Finset.le_sup hmem
  omega

private lemma case1_u_bound {A₀ B₀ C₀ D₀ r s : ℤ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀)
    (hC₀ : 0 < C₀) (hD₀ : 0 < D₀) (hs : 0 < s) (hr1 : 1 ≤ r) (hr2 : r ≤ (A₀ * C₀ + 1) * s) :
    let u := -(B₀ * C₀ * s ^ 2 + D₀ * r * s)
    let w := s.natAbs
    w ^ 2 ≤ u.natAbs ∧
      u.natAbs ≤ (B₀.natAbs * C₀.natAbs + D₀.natAbs * (A₀.natAbs * C₀.natAbs + 1)) * w ^ 2 := by
  intro u w
  have hw : (w : ℤ) = s := Int.natAbs_of_nonneg hs.le
  have hBC : 1 ≤ B₀ * C₀ := mul_pos hB₀ hC₀
  have h1 : s ^ 2 ≤ B₀ * C₀ * s ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hBC (sq_nonneg s)
  have h2 : 0 ≤ D₀ * r * s := mul_nonneg (mul_nonneg hD₀.le (by linarith only [hr1])) hs.le
  have hneg : u ≤ -(s ^ 2) := by dsimp only [u]; linarith only [h1, h2]
  have hlow : (w : ℤ) ^ 2 ≤ (u.natAbs : ℤ) := by
    rw [hw, Int.natCast_natAbs]; linarith only [hneg, neg_le_abs u]
  have hu_nonpos : u ≤ 0 := by linarith only [hneg, sq_nonneg s]
  have hDrs : D₀ * r * s ≤ D₀ * ((A₀ * C₀ + 1) * s) * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 hD₀.le) hs.le
  have hDrs' : D₀ * ((A₀ * C₀ + 1) * s) * s = D₀ * (A₀ * C₀ + 1) * s ^ 2 := by ring
  have hup_z : (u.natAbs : ℤ) ≤ (B₀ * C₀ + D₀ * (A₀ * C₀ + 1)) * s ^ 2 := by
    rw [Int.natCast_natAbs, abs_of_nonpos hu_nonpos]
    have hu_eq : -u = B₀ * C₀ * s ^ 2 + D₀ * r * s := by dsimp only [u]; ring
    linarith only [hDrs, hDrs', hu_eq]
  have hcast : (B₀ * C₀ + D₀ * (A₀ * C₀ + 1)) * s ^ 2 =
      (((B₀.natAbs * C₀.natAbs + D₀.natAbs * (A₀.natAbs * C₀.natAbs + 1)) * w ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [hw, abs_of_pos hB₀, abs_of_pos hC₀, abs_of_pos hD₀, abs_of_pos hA₀]
  rw [hcast] at hup_z
  exact ⟨Int.ofNat_le.mp (by exact_mod_cast hlow), Int.ofNat_le.mp hup_z⟩

private lemma case1_v_bound {A₀ B₀ C₀ D₀ r s : ℤ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀)
    (hC₀ : 0 < C₀) (hD₀ : 0 < D₀) (hs : 0 < s) (hr1 : 1 ≤ r) (hr2 : r ≤ (A₀ * C₀ + 1) * s) :
    let v := -(B₀ * r * s + A₀ * D₀ * s ^ 2)
    let w := s.natAbs
    w ^ 2 ≤ v.natAbs ∧
      v.natAbs ≤ (B₀.natAbs * (A₀.natAbs * C₀.natAbs + 1) + A₀.natAbs * D₀.natAbs) * w ^ 2 := by
  intro v w
  have hw : (w : ℤ) = s := Int.natAbs_of_nonneg hs.le
  have hAD : 1 ≤ A₀ * D₀ := mul_pos hA₀ hD₀
  have h1 : s ^ 2 ≤ A₀ * D₀ * s ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAD (sq_nonneg s)
  have h2 : 0 ≤ B₀ * r * s := mul_nonneg (mul_nonneg hB₀.le (by linarith only [hr1])) hs.le
  have hneg : v ≤ -(s ^ 2) := by dsimp only [v]; linarith only [h1, h2]
  have hlow : (w : ℤ) ^ 2 ≤ (v.natAbs : ℤ) := by
    rw [hw, Int.natCast_natAbs]; linarith only [hneg, neg_le_abs v]
  have hv_nonpos : v ≤ 0 := by linarith only [hneg, sq_nonneg s]
  have hBrs : B₀ * r * s ≤ B₀ * ((A₀ * C₀ + 1) * s) * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 hB₀.le) hs.le
  have hBrs' : B₀ * ((A₀ * C₀ + 1) * s) * s = B₀ * (A₀ * C₀ + 1) * s ^ 2 := by ring
  have hup_z : (v.natAbs : ℤ) ≤ (B₀ * (A₀ * C₀ + 1) + A₀ * D₀) * s ^ 2 := by
    rw [Int.natCast_natAbs, abs_of_nonpos hv_nonpos]
    have hv_eq : -v = B₀ * r * s + A₀ * D₀ * s ^ 2 := by dsimp only [v]; ring
    linarith only [hBrs, hBrs', hv_eq]
  have hcast : (B₀ * (A₀ * C₀ + 1) + A₀ * D₀) * s ^ 2 =
      (((B₀.natAbs * (A₀.natAbs * C₀.natAbs + 1) + A₀.natAbs * D₀.natAbs) * w ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [hw, abs_of_pos hB₀, abs_of_pos hA₀, abs_of_pos hC₀, abs_of_pos hD₀]
  rw [hcast] at hup_z
  exact ⟨Int.ofNat_le.mp (by exact_mod_cast hlow), Int.ofNat_le.mp hup_z⟩

private lemma case1_g_ge {A₀ B₀ C₀ D₀ l r s : ℤ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀)
    (hC₀ : 0 < C₀) (hD₀ : 0 < D₀) (hl : 0 ≤ l) (hs : 0 < s) (hr1 : 1 ≤ r) :
    let u := -(B₀ * C₀ * s ^ 2 + D₀ * r * s)
    s ^ 4 ≤ (C A₀ * X ^ 2 - C B₀ * X + C (2 * l)).eval u := by
  intro u
  have hBC1 : 1 ≤ B₀ * C₀ := mul_pos hB₀ hC₀
  have h1 : s ^ 2 ≤ B₀ * C₀ * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) hBC1
  have h2 : 0 ≤ D₀ * r * s := mul_nonneg (mul_nonneg hD₀.le (by linarith only [hr1])) hs.le
  have hu_neg : u ≤ -(s ^ 2) := by dsimp only [u]; linarith only [h1, h2]
  have hneg_ge : s ^ 2 ≤ -u := by linarith only [hu_neg]
  have hu_sq : s ^ 4 ≤ u ^ 2 := by
    have hmul := mul_le_mul hneg_ge hneg_ge (sq_nonneg s) (le_trans (sq_nonneg s) hneg_ge)
    have h1' : s ^ 2 * s ^ 2 = s ^ 4 := by ring
    have h2' : (-u) * (-u) = u ^ 2 := by ring
    linarith only [hmul, h1', h2']
  have hg_ev : (C A₀ * X ^ 2 - C B₀ * X + C (2 * l)).eval u =
      A₀ * u ^ 2 + B₀ * (-u) + 2 * l := by
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring
  rw [hg_ev]
  have ht1 : u ^ 2 ≤ A₀ * u ^ 2 := le_mul_of_one_le_left (sq_nonneg u) hA₀
  have ht2 : 0 ≤ B₀ * (-u) := mul_nonneg hB₀.le (le_trans (sq_nonneg s) hneg_ge)
  linarith only [hu_sq, ht1, ht2, hl]

private lemma case1_m_prop_helper {F : ℤ[X]} (hFd : F.natDegree = 3)
    {Y₀ : ℕ} (hY : ∀ z : ℤ, Y₀ ≤ z.natAbs → F.eval z ≠ 0) {K C₁ w : ℕ} {x : ℤ}
    (hw2 : 2 ≤ w) (hwY : Y₀ ≤ w) (hx_low : w ≤ x.natAbs) (hx_up : x.natAbs ≤ K * w ^ 2)
    (hC₁ : (∑ j ∈ Finset.range 4, (F.coeff j).natAbs) * K ^ 3 ≤ C₁) :
    F.eval x ≠ 0 ∧ (F.eval x).natAbs ≤ C₁ * w ^ 6 := by
  have hx1 : 1 ≤ x.natAbs := by omega
  refine ⟨hY x (by omega), ?_⟩
  refine (natAbs_eval_le_sum_coeff_mul_pow_c1 hFd.le hx1).trans ?_
  have hpow : x.natAbs ^ 3 ≤ (K * w ^ 2) ^ 3 := Nat.pow_le_pow_left hx_up 3
  have h1 := Nat.mul_le_mul_left (∑ j ∈ Finset.range 4, (F.coeff j).natAbs) hpow
  have hw_pow : (w ^ 2) ^ 3 = w ^ 6 := by ring
  rw [mul_pow, hw_pow, ← mul_assoc] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hC₁)

private lemma case1_core_witnesses {A B Q R S g h R₁ R₂ S₁ S₂ : ℤ[X]}
    {A₀ B₀ C₀ D₀ : ℤ} {l : ℕ}
    (hB_eq : B = C (B.coeff 1) * X + C (B.coeff 0))
    (he : 0 < B.coeff 1) (hf : 0 < B.coeff 0)
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hC₀ : 0 < C₀) (hD₀ : 0 < D₀)
    (hnsq : ¬ IsSquare (A₀ * C₀)) (hQ2l : 2 ≤ Q.eval (2 * (l : ℤ)))
    (hQ_deg : Q.natDegree = 2) (hQ_lead : 0 < Q.leadingCoeff)
    (hR1d : R₁.natDegree = 3) (hR2d : R₂.natDegree = 3)
    (hS1d : S₁.natDegree = 3) (hS2d : S₂.natDegree = 3)
    (hg_def : g = C A₀ * X ^ 2 - C B₀ * X + C (2 * (l : ℤ)))
    (hh_def : h = C C₀ * X ^ 2 - C D₀ * X + C (2 * (l : ℤ)))
    (hAQ : A.comp Q = R * S) (hRg : R.comp g = R₁ * R₂) (hSh : S.comp h = S₁ * S₂) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ (A * B).eval (n : ℤ) ≠ 0 ∧
      (A * B).eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      Nat.maxPrimeFac ((A * B).eval (n : ℤ)).natAbs < n := by
  set e : ℤ := B.coeff 1
  set f : ℤ := B.coeff 0
  set p : ℤ := e * Q.eval (2 * (l : ℤ)) + f
  have hp_ge3 : 3 ≤ p := by nlinarith only [he, hf, hQ2l]
  have hp_pos : 0 < p := by omega
  set a₁ : Pell.Solution₁ (A₀ * C₀) := pellFund (A₀ * C₀) (mul_pos hA₀ hC₀) hnsq
  obtain ⟨p₀, _, hp₀_pos, hp₀_dvd⟩ :=
    exists_infinite_pellS_dvd a₁ (by omega : 1 ≤ p.natAbs) 1
  have hp_dvd_p₀ : p ∣ pellS a₁ p₀ := by rwa [Int.natAbs_of_nonneg hp_pos.le] at hp₀_dvd
  let idx : ℕ → ℕ := fun n ↦ (n + 1) * p₀
  let r_seq : ℕ → ℤ := fun n ↦ pellR a₁ (idx n)
  let s_seq : ℕ → ℤ := fun n ↦ pellS a₁ (idx n)
  let w : ℕ → ℕ := fun n ↦ (s_seq n).natAbs
  let u_seq : ℕ → ℤ := fun n ↦ -(B₀ * C₀ * (s_seq n) ^ 2 + D₀ * r_seq n * s_seq n)
  let v_seq : ℕ → ℤ := fun n ↦ -(B₀ * r_seq n * s_seq n + A₀ * D₀ * (s_seq n) ^ 2)
  let X_seq : ℕ → ℤ := fun n ↦ Q.eval (g.eval (u_seq n))
  let q_seq : ℕ → ℤ := fun n ↦ B.eval (X_seq n) / p
  have ha₁_x1 : 1 < a₁.x := pellFund_one_lt_x (mul_pos hA₀ hC₀) hnsq
  have ha₁_x : 0 < a₁.x := pellFund_x_pos (mul_pos hA₀ hC₀) hnsq
  have ha₁_y : 0 < a₁.y := pellFund_y_pos (mul_pos hA₀ hC₀) hnsq
  have hs_pos : ∀ n : ℕ, 0 < s_seq n := fun n ↦
    pellS_pos ha₁_x ha₁_y (Nat.mul_pos (Nat.succ_pos n) hp₀_pos)
  have hw_cast : ∀ n : ℕ, (w n : ℤ) = s_seq n := fun n ↦ Int.natAbs_of_nonneg (hs_pos n).le
  have hw_ge : ∀ n : ℕ, n + 1 ≤ w n := by
    intro n
    have hge := pellS_ge_nat ha₁_x1 ha₁_y (idx n)
    have hidx : n + 1 ≤ idx n := Nat.le_mul_of_pos_right (n + 1) hp₀_pos
    exact Int.ofNat_le.mp (by rw [hw_cast]; exact le_trans (by exact_mod_cast hidx) hge)
  have hr_le : ∀ n : ℕ, 1 ≤ r_seq n ∧ r_seq n ≤ (A₀ * C₀ + 1) * s_seq n := fun n ↦
    ⟨pellR_ge_one ha₁_x (idx n), pellR_le_mul_pellS (mul_pos hA₀ hC₀).le ha₁_x ha₁_y
      (Nat.mul_pos (Nat.succ_pos n) hp₀_pos)⟩
  have hgh_eq : ∀ n : ℕ, g.eval (u_seq n) = h.eval (v_seq n) := by
    intro n
    have hpell := pellR_sq_sub_mul_pellS_sq a₁ (idx n)
    have hdiff : g.eval (u_seq n) - h.eval (v_seq n) =
        (A₀ * D₀ ^ 2 - B₀ ^ 2 * C₀) * (s_seq n) ^ 2 *
          ((r_seq n) ^ 2 - (A₀ * C₀) * (s_seq n) ^ 2 - 1) := by
      rw [hg_def, hh_def]
      simp only [u_seq, v_seq, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring
    rw [hpell, sub_self, mul_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  have hp_dvd_B : ∀ n : ℕ, p ∣ B.eval (X_seq n) := by
    intro n
    have hps : p ∣ s_seq n := dvd_trans hp_dvd_p₀ (pellS_dvd_pellS_mul a₁ (n + 1) p₀)
    have hpu : p ∣ u_seq n := by
      have hu : u_seq n = -(B₀ * C₀ * s_seq n + D₀ * r_seq n) * s_seq n := by
        simp only [u_seq]; ring
      rw [hu]; exact dvd_mul_of_dvd_right hps _
    have hg0 : g.eval 0 = 2 * (l : ℤ) := by rw [hg_def]; simp
    have hpg : p ∣ g.eval (u_seq n) - 2 * (l : ℤ) := by
      have hsub : u_seq n - 0 ∣ g.eval (u_seq n) - g.eval 0 := sub_dvd_eval_sub _ _ g
      rw [sub_zero, hg0] at hsub
      exact dvd_trans hpu hsub
    have hpBQ : p ∣ (B.comp Q).eval (g.eval (u_seq n)) - (B.comp Q).eval (2 * (l : ℤ)) :=
      dvd_trans hpg (sub_dvd_eval_sub _ _ (B.comp Q))
    have hev2l : (B.comp Q).eval (2 * (l : ℤ)) = p := by
      rw [eval_comp, hB_eq]; simp [p, e, f]
    rw [hev2l, eval_comp] at hpBQ
    simpa only [sub_add_cancel] using dvd_add hpBQ (dvd_refl p)
  have hu_bounds : ∀ n : ℕ, w n ^ 2 ≤ (u_seq n).natAbs ∧
      (u_seq n).natAbs ≤ (B₀.natAbs * C₀.natAbs + D₀.natAbs * (A₀.natAbs * C₀.natAbs + 1)) *
        w n ^ 2 := fun n ↦
    case1_u_bound hA₀ hB₀ hC₀ hD₀ (hs_pos n) (hr_le n).1 (hr_le n).2
  have hv_bounds : ∀ n : ℕ, w n ^ 2 ≤ (v_seq n).natAbs ∧
      (v_seq n).natAbs ≤ (B₀.natAbs * (A₀.natAbs * C₀.natAbs + 1) + A₀.natAbs * D₀.natAbs) *
        w n ^ 2 := fun n ↦
    case1_v_bound hA₀ hB₀ hC₀ hD₀ (hs_pos n) (hr_le n).1 (hr_le n).2
  have hg_ge : ∀ n : ℕ, (s_seq n) ^ 4 ≤ g.eval (u_seq n) := fun n ↦
    hg_def ▸ case1_g_ge hA₀ hB₀ hC₀ hD₀ (Int.natCast_nonneg l) (hs_pos n) (hr_le n).1
  set Ku : ℕ := B₀.natAbs * C₀.natAbs + D₀.natAbs * (A₀.natAbs * C₀.natAbs + 1) + 1
  set Kv : ℕ := B₀.natAbs * (A₀.natAbs * C₀.natAbs + 1) + A₀.natAbs * D₀.natAbs + 1
  set coeffSum := fun F : ℤ[X] ↦ ∑ j ∈ Finset.range 4, (F.coeff j).natAbs
  set C₁ : ℕ := max p.natAbs (max (max (coeffSum R₁ * Ku ^ 3) (coeffSum R₂ * Ku ^ 3))
    (max (coeffSum S₁ * Kv ^ 3) (coeffSum S₂ * Kv ^ 3))) + 1
  have hC₁ : 0 < C₁ := Nat.succ_pos _
  have hR₁_ne : R₁ ≠ 0 := fun h0 ↦ by simp [h0] at hR1d
  have hR₂_ne : R₂ ≠ 0 := fun h0 ↦ by simp [h0] at hR2d
  have hS₁_ne : S₁ ≠ 0 := fun h0 ↦ by simp [h0] at hS1d
  have hS₂_ne : S₂ ≠ 0 := fun h0 ↦ by simp [h0] at hS2d
  obtain ⟨Yr1, hYr1⟩ := exists_natAbs_ge_eval_ne_zero_c1 hR₁_ne
  obtain ⟨Yr2, hYr2⟩ := exists_natAbs_ge_eval_ne_zero_c1 hR₂_ne
  obtain ⟨Ys1, hYs1⟩ := exists_natAbs_ge_eval_ne_zero_c1 hS₁_ne
  obtain ⟨Ys2, hYs2⟩ := exists_natAbs_ge_eval_ne_zero_c1 hS₂_ne
  have h2Q_lead : 0 < (C (2 : ℤ) * Q - X ^ 2).leadingCoeff := by
    have hdeg_le : (C (2 : ℤ) * Q - X ^ 2).natDegree ≤ 2 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact (natDegree_C_mul_le _ _).trans hQ_deg.le
    have hcoeff2 : 0 < (C (2 : ℤ) * Q - X ^ 2).coeff 2 := by
      have hq2 : 1 ≤ Q.coeff 2 := by rwa [← hQ_deg, ← leadingCoeff]
      simp [coeff_X_pow]; omega
    have hdeg_eq : (C (2 : ℤ) * Q - X ^ 2).natDegree = 2 :=
      le_antisymm hdeg_le (le_natDegree_of_ne_zero hcoeff2.ne')
    rwa [leadingCoeff, hdeg_eq]
  obtain ⟨YQ, hYQ⟩ := exists_nat_forall_ge_eval_pos_c1 h2Q_lead
  set W₀ : ℕ := max (max 2 (C₁ + 1)) (max (max Yr1 Yr2) (max Ys1 (max Ys2 YQ)))
  set N₀ : ℕ := W₀
  let m_seq : ℕ → Fin 5 → ℤ := fun n i ↦
    match i with
    | 0 => R₁.eval (u_seq n)
    | 1 => R₂.eval (u_seq n)
    | 2 => S₁.eval (v_seq n)
    | 3 => S₂.eval (v_seq n)
    | 4 => p
  have hm_prop : ∀ n ≥ N₀, ∀ i ∈ (Finset.univ : Finset (Fin 5)),
      m_seq n i ≠ 0 ∧ (m_seq n i).natAbs ≤ C₁ * w n ^ 6 := by
    intro n hn i _
    have hwn : W₀ ≤ w n := le_trans hn (Nat.le_succ n |>.trans (hw_ge n))
    have hw2 : 2 ≤ w n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hwn
    have hYr1_w : Yr1 ≤ w n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_max_right _ _))) hwn
    have hYr2_w : Yr2 ≤ w n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
      (le_max_right _ _))) hwn
    have hYs1_w : Ys1 ≤ w n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))) hwn
    have hYs2_w : Ys2 ≤ w n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hwn
    have hp_C₁ : p.natAbs ≤ C₁ := le_trans (le_max_left _ _) (Nat.le_succ _)
    have hR1_C₁ : coeffSum R₁ * Ku ^ 3 ≤ C₁ :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
        (Nat.le_succ _)
    have hR2_C₁ : coeffSum R₂ * Ku ^ 3 ≤ C₁ :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
        (Nat.le_succ _)
    have hS1_C₁ : coeffSum S₁ * Kv ^ 3 ≤ C₁ :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        (Nat.le_succ _)
    have hS2_C₁ : coeffSum S₂ * Kv ^ 3 ≤ C₁ :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        (Nat.le_succ _)
    have hu_low : w n ≤ (u_seq n).natAbs :=
      le_trans (Nat.le_self_pow (by omega : 2 ≠ 0) (w n)) (hu_bounds n).1
    have hv_low : w n ≤ (v_seq n).natAbs :=
      le_trans (Nat.le_self_pow (by omega : 2 ≠ 0) (w n)) (hv_bounds n).1
    have hu_up : (u_seq n).natAbs ≤ Ku * w n ^ 2 :=
      (hu_bounds n).2.trans (Nat.mul_le_mul_right _ (by omega))
    have hv_up : (v_seq n).natAbs ≤ Kv * w n ^ 2 :=
      (hv_bounds n).2.trans (Nat.mul_le_mul_right _ (by omega))
    fin_cases i
    · exact case1_m_prop_helper hR1d hYr1 hw2 hYr1_w hu_low hu_up hR1_C₁
    · exact case1_m_prop_helper hR2d hYr2 hw2 hYr2_w hu_low hu_up hR2_C₁
    · exact case1_m_prop_helper hS1d hYs1 hw2 hYs1_w hv_low hv_up hS1_C₁
    · exact case1_m_prop_helper hS2d hYs2 hw2 hYs2_w hv_low hv_up hS2_C₁
    · exact ⟨hp_pos.ne', hp_C₁.trans (Nat.le_mul_of_pos_right C₁ (pow_pos (by omega) 6))⟩
  have hX_lb : ∀ n ≥ N₀, ((1 * w n ^ 7 : ℕ) : ℤ) ≤ X_seq n := by
    intro n hn
    have hwn : W₀ ≤ w n := le_trans hn (Nat.le_succ n |>.trans (hw_ge n))
    have hw2 : 2 ≤ w n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hwn
    have hYQn : YQ ≤ w n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hwn
    have hg_pos : (YQ : ℤ) ≤ g.eval (u_seq n) := by
      have h1 : (YQ : ℤ) ≤ (w n : ℤ) := by exact_mod_cast hYQn
      have h2 : (w n : ℤ) ≤ (w n : ℤ) ^ 4 := by
        exact_mod_cast Nat.le_self_pow (by omega : 4 ≠ 0) (w n)
      have h3 := hg_ge n
      rw [← hw_cast] at h3
      exact h1.trans (h2.trans h3)
    have h2Q := hYQ (g.eval (u_seq n)).toNat (by omega)
    have hg_nn : 0 ≤ g.eval (u_seq n) := by omega
    rw [Int.toNat_of_nonneg hg_nn] at h2Q
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h2Q
    have hgsq : 2 * (w n : ℤ) ^ 7 ≤ (g.eval (u_seq n)) ^ 2 := by
      have h3 : (w n : ℤ) ^ 4 ≤ g.eval (u_seq n) := by rw [hw_cast]; exact hg_ge n
      have hw2z : (2 : ℤ) ≤ (w n : ℤ) := by exact_mod_cast hw2
      have hwnn : (0 : ℤ) ≤ (w n : ℤ) := Int.natCast_nonneg (w n)
      have h8 : 2 * (w n : ℤ) ^ 7 ≤ (w n : ℤ) ^ 8 := by
        calc 2 * (w n : ℤ) ^ 7 ≤ (w n : ℤ) * (w n : ℤ) ^ 7 :=
              mul_le_mul_of_nonneg_right hw2z (pow_nonneg hwnn 7)
          _ = (w n : ℤ) ^ 8 := by ring
      have h4sq : (w n : ℤ) ^ 8 ≤ (g.eval (u_seq n)) ^ 2 := by
        have h4nn : (0 : ℤ) ≤ (w n : ℤ) ^ 4 := pow_nonneg hwnn 4
        have hmul := mul_le_mul h3 h3 h4nn (le_trans h4nn h3)
        have hsq8 : (w n : ℤ) ^ 4 * (w n : ℤ) ^ 4 = (w n : ℤ) ^ 8 := by ring
        have hsqg : g.eval (u_seq n) * g.eval (u_seq n) = g.eval (u_seq n) ^ 2 := by ring
        linarith only [hmul, hsq8, hsqg]
      exact h8.trans h4sq
    push_cast
    rw [one_mul]
    change (w n : ℤ) ^ 7 ≤ Q.eval (g.eval (u_seq n))
    linarith only [h2Q, hgsq]
  have hq_prop : ∀ n ≥ N₀, 1 ≤ q_seq n ∧ q_seq n < X_seq n := by
    intro n hn
    have hwn : W₀ ≤ w n := le_trans hn (Nat.le_succ n |>.trans (hw_ge n))
    have hw2 : 2 ≤ w n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hwn
    have hX1 : 1 ≤ X_seq n := by
      have h1 := hX_lb n hn
      have h2 : (1 : ℤ) ≤ ((1 * w n ^ 7 : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_pos Nat.zero_lt_one (pow_pos (by omega) 7)
      linarith only [h1, h2]
    have hB_pos : 0 < B.eval (X_seq n) := by
      rw [hB_eq]; simp only [eval_add, eval_mul, eval_C, eval_X]
      nlinarith only [he, hf, hX1]
    have hdvd := hp_dvd_B n
    have hmul : p * q_seq n = B.eval (X_seq n) := Int.mul_ediv_cancel' hdvd
    have hq1 : 1 ≤ q_seq n := by nlinarith only [hp_pos, hB_pos, hmul]
    have hpe : f < p - e := by
      have hQ1 : 1 ≤ Q.eval (2 * (l : ℤ)) - 1 := by omega
      have hle := le_mul_of_one_le_right he.le hQ1
      have hid : e * (Q.eval (2 * (l : ℤ)) - 1) = e * Q.eval (2 * (l : ℤ)) - e := by ring
      dsimp only [p]; linarith only [hle, hid, he]
    have hB_lt : B.eval (X_seq n) < p * X_seq n := by
      rw [hB_eq]; simp only [eval_add, eval_mul, eval_C, eval_X]
      have : f < (p - e) * X_seq n := by nlinarith only [hpe, hX1, hf]
      linarith only [this]
    have hq_lt : q_seq n < X_seq n := by nlinarith only [hp_pos, hmul, hB_lt]
    exact ⟨hq1, hq_lt⟩
  obtain ⟨N₁, hN₁⟩ := mul_lt_prod_seq_dvd_factorial_of_poly_bound Finset.univ m_seq q_seq X_seq
    w N₀ 6 C₁ 1 hC₁ Nat.zero_lt_one (fun B ↦ ⟨B, fun n hn ↦ le_trans hn (Nat.le_succ n |>.trans
      (hw_ge n))⟩) hm_prop hq_prop hX_lb
  intro N
  set n : ℕ := max N (max N₀ N₁)
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hX_pos, hdvd_fact⟩ := hN₁ n hn1
  set Xₙ : ℕ := (X_seq n).natAbs
  have hXₙ_cast : (Xₙ : ℤ) = X_seq n := Int.natAbs_of_nonneg hX_pos.le
  have hwn : W₀ ≤ w n := le_trans hn0 (Nat.le_succ n |>.trans (hw_ge n))
  have hw_C1 : C₁ + 1 ≤ w n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hwn
  have hw2 : 2 ≤ w n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hwn
  have hX_lb_n := hX_lb n hn0
  have hXₙ_ge_pow : w n ^ 7 ≤ Xₙ := by
    have h1 : ((1 * w n ^ 7 : ℕ) : ℤ) ≤ (Xₙ : ℤ) := hXₙ_cast ▸ hX_lb_n
    simpa using Int.ofNat_le.mp h1
  have hC1_lt_X : C₁ * w n ^ 6 < Xₙ := by
    calc C₁ * w n ^ 6 < w n * w n ^ 6 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) 6)
      _ = w n ^ 7 := by ring
      _ ≤ Xₙ := hXₙ_ge_pow
  have hN_le : N ≤ Xₙ := by
    have h1 : N ≤ w n := le_trans (le_max_left _ _) (Nat.le_succ n |>.trans (hw_ge n))
    have h2 : w n ≤ w n ^ 7 := Nat.le_self_pow (by omega) (w n)
    omega
  have hXₙ_ge2 : 2 ≤ Xₙ := by
    have : 2 ^ 7 ≤ w n ^ 7 := Nat.pow_le_pow_left hw2 7
    omega
  have hprod_eq : (A * B).eval (Xₙ : ℤ) = q_seq n * ∏ i : Fin 5, m_seq n i := by
    rw [hXₙ_cast]
    have hAB : (A * B).eval (X_seq n) = B.eval (Q.eval (g.eval (u_seq n))) *
        (A.comp Q).eval (g.eval (u_seq n)) := by
      simp only [eval_mul, eval_comp, X_seq]; ring
    have hR_ev : R.eval (g.eval (u_seq n)) = R₁.eval (u_seq n) * R₂.eval (u_seq n) := by
      rw [← eval_comp, hRg, eval_mul]
    have hS_ev : S.eval (g.eval (u_seq n)) = S₁.eval (v_seq n) * S₂.eval (v_seq n) := by
      rw [hgh_eq n, ← eval_comp, hSh, eval_mul]
    have hB_ev : B.eval (X_seq n) = q_seq n * p := by
      have := Int.mul_ediv_cancel' (hp_dvd_B n)
      linarith only [this]
    rw [hAB, hAQ, eval_mul, hR_ev, hS_ev, hB_ev]
    simp only [Fin.prod_univ_five, m_seq]
    ring
  have hAB_ne : (A * B).eval (Xₙ : ℤ) ≠ 0 := by
    rw [hprod_eq]
    refine mul_ne_zero (by linarith only [(hq_prop n hn0).1]) ?_
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    exact (hm_prop n hn0 i hi).1
  have hAB_dvd : (A * B).eval (Xₙ : ℤ) ∣ (Xₙ.factorial : ℤ) := by
    rw [← hprod_eq] at hdvd_fact
    exact hdvd_fact
  have hmax_lt : Nat.maxPrimeFac ((A * B).eval (Xₙ : ℤ)).natAbs < Xₙ := by
    let fac6 : Fin 6 → ℕ := fun i ↦
      match i with
      | 0 => (q_seq n).natAbs
      | 1 => (m_seq n 0).natAbs
      | 2 => (m_seq n 1).natAbs
      | 3 => (m_seq n 2).natAbs
      | 4 => (m_seq n 3).natAbs
      | 5 => (m_seq n 4).natAbs
    have hfac6_eq : ((A * B).eval (Xₙ : ℤ)).natAbs = ∏ i : Fin 6, fac6 i := by
      rw [hprod_eq, Int.natAbs_mul, Fin.prod_univ_five, Fin.prod_univ_six]
      simp only [fac6, Int.natAbs_mul]
      ring
    have hfac6_prop : ∀ i ∈ (Finset.univ : Finset (Fin 6)), fac6 i ≠ 0 ∧ fac6 i ≤ Xₙ - 1 := by
      intro i _
      have hm_bound : ∀ j : Fin 5,
          (m_seq n j).natAbs ≠ 0 ∧ (m_seq n j).natAbs ≤ Xₙ - 1 := fun j ↦ by
        have hm := hm_prop n hn0 j (Finset.mem_univ _)
        exact ⟨Int.natAbs_ne_zero.mpr hm.1, hm.2.trans (Nat.le_sub_one_of_lt hC1_lt_X)⟩
      fin_cases i
      · have hq := hq_prop n hn0
        have hq_pos : 0 < q_seq n := Int.lt_of_lt_of_le Int.zero_lt_one hq.1
        have hq_cast : ((q_seq n).natAbs : ℤ) = q_seq n := Int.natAbs_of_nonneg hq_pos.le
        have hq_lt_X : (q_seq n).natAbs < Xₙ :=
          Int.ofNat_lt.mp (by rw [hq_cast, hXₙ_cast]; exact hq.2)
        exact ⟨Int.natAbs_ne_zero.mpr hq_pos.ne', Nat.le_sub_one_of_lt hq_lt_X⟩
      · exact hm_bound 0
      · exact hm_bound 1
      · exact hm_bound 2
      · exact hm_bound 3
      · exact hm_bound 4
    rw [hfac6_eq]
    have hXₙ_pos : 0 < Xₙ := Nat.lt_of_lt_of_le (by decide : 0 < 2) hXₙ_ge2
    have hlt_sub : Nat.maxPrimeFac (∏ i : Fin 6, fac6 i) ≤ Xₙ - 1 :=
      maxPrimeFac_prod_le Finset.univ fac6 (by omega : 1 ≤ Xₙ - 1) hfac6_prop
    exact Nat.lt_of_le_of_lt hlt_sub (Nat.sub_lt hXₙ_pos Nat.zero_lt_one)
  exact ⟨Xₙ, hN_le, Nat.lt_of_lt_of_le (by decide : 0 < 2) hXₙ_ge2, hAB_ne, hAB_dvd, hmax_lt⟩

public section

/-- Case 1 of Theorem 3.6: if `A, B : ℤ[X]` have degrees `3` and `1` and strictly positive
coefficients, then there exist infinitely many `n ≥ 1` with `(A * B).eval n ≠ 0`,
`(A * B).eval n ∣ n!`, and `Nat.maxPrimeFac ((A * B).eval n).natAbs < n`. -/
theorem quartic_cubic_linear_posCoeffs_witnesses {A B : ℤ[X]} (hAd : A.natDegree = 3)
    (hBd : B.natDegree = 1) (hAp : HasPositiveCoeffs A) (hBp : HasPositiveCoeffs B) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ (A * B).eval (n : ℤ) ≠ 0 ∧
      (A * B).eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      Nat.maxPrimeFac ((A * B).eval (n : ℤ)).natAbs < n := by
  set a : ℤ := A.coeff 3; set b : ℤ := A.coeff 2; set c : ℤ := A.coeff 1; set d : ℤ := A.coeff 0
  set e : ℤ := B.coeff 1; set f : ℤ := B.coeff 0
  have ha : 0 < a := hAp.2 3 (by omega)
  have he : 0 < e := hBp.2 1 (by omega)
  have hf : 0 < f := hBp.2 0 (by omega)
  have hA_eq : A = C a * X ^ 3 + C b * X ^ 2 + C c * X + C d := by
    ext i
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases i with _ | _ | _ | _ | i
    · simp [d]
    · simp [c]
    · simp [b]
    · simp [a]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  have hB_eq : B = C e * X + C f := by
    ext i
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    rcases i with _ | _ | i
    · simp [f]
    · simp [e]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  obtain ⟨k, _, l, _, _, _, hnsq, hA₀, hB₀, hC₀, hD₀, hQ2l, hQ_deg, hQ_lead, _, _, _, _,
      hR1d, _, hR2d, _, hS1d, _, hS2d, _⟩ :=
    exists_cubic_schinzel_nonSquare (b := b) (c := c) (d := d) ha 1 1 2
  set Q := cubicSchinzelInner a b c d (k : ℤ)
  set R := cubicSchinzelFactor a b c d (k : ℤ)
  set S := cubicSchinzelCofactor a b c d (k : ℤ)
  have hAQ : A.comp Q = R * S := by rw [hA_eq]; exact cubic_comp_schinzel_eq_mul a b c d (k : ℤ)
  exact case1_core_witnesses hB_eq he hf hA₀ hB₀ hC₀ hD₀ hnsq hQ2l hQ_deg hQ_lead
    hR1d hR2d hS1d hS2d rfl rfl hAQ
    (cubicSchinzelFactor_comp_inner_eq_mul a b c d (k : ℤ) (l : ℤ))
    (cubicSchinzelCofactor_comp_inner_eq_mul a b c d (k : ℤ) (l : ℤ))

end

end Papers.arxiv_2503_07793
