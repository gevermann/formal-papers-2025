module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "An elementary question
   of Erdős and Graham", arXiv:2503.24201 (v1), https://arxiv.org/abs/2503.24201v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_24201/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors

import PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Erdős–Graham Question on Intersections of `A_k = {r(k - r) : 1 ≤ r < k}`

This module formalizes the foundational definitions, divisor-pair bound (Theorem 1.1), and
asymptotic upper bounds (Corollary 1.2 and Question 1) from Sections 1–3 of Norbert Hegyvári,
"An elementary question of Erdős and Graham" (`arXiv:2503.24201v1`).

## Main declarations

- `Papers.arxiv_2503_24201.A`: the finite set `{r * (k - r) : 1 ≤ r < k}` together with
  `A_def`, `mem_A`, `mem_A_iff_le_half`, `strictMonoOn_mul_sub`, `pos_of_mem_A`, `A_zero`, `A_one`,
  `A_two`, `A_six`, and `card_A_eq_div_two`.
- `Papers.arxiv_2503_24201.T` and `Papers.arxiv_2503_24201.tau`: the restricted divisor-pair
  set `{(M, N) : M * N = m ^ 2 - n ^ 2, M + N < 2 * m, 0 < M ≤ N < M + 2 * n}` and its
  cardinality `tau m n`, with `T_def`, `tau_def`, `mem_T`, `tau_le_card_divisors`, and concrete
  witnesses including `tau_13_11` (`3`) and `card_inter_A_11_13` (`1`).
- `Papers.arxiv_2503_24201.card_inter_A_le_tau` and
  `Papers.arxiv_2503_24201.card_inter_A_eq_tau_of_even_of_odd`: upper bound
  `(A n ∩ A m).card ≤ tau m n` for `n < m`, with equality when `m` is even and `n` is odd.
- `Papers.arxiv_2503_24201.card_inter_A_lt_rpow`,
  `Papers.arxiv_2503_24201.card_inter_A_lt_mul_rpow`, and
  `Papers.arxiv_2503_24201.card_inter_A_lt_mul_rpow_of_mul_ge`: the subpolynomial asymptotic
  upper bounds `(A n ∩ A m).card < m ^ ((2 + ε) * log 2 / log (log m))` and
  `(A n ∩ A m).card < (m * n) ^ ε`.

## Source correspondence

Sections 1–3 of `main.tex` (`arXiv:2503.24201v1`):
- Definition of `A_k` (Section 1): `A`, `A_def`, `mem_A`, `mem_A_iff_le_half`,
  `strictMonoOn_mul_sub`, `card_A_eq_div_two`.
- Definition of `T_{m,n}` and `\tau_{m,n}` (Section 1): `T`, `tau`, `T_def`, `tau_def`, `mem_T`,
  `tau_le_card_divisors`.
- Theorem 1.1: `card_inter_A_le_tau`, `card_inter_A_eq_tau_of_even_of_odd`.
- Corollary 1.2 & Question 1 upper bound: `card_inter_A_lt_rpow`, `card_inter_A_lt_mul_rpow`,
  `card_inter_A_lt_mul_rpow_of_mul_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_24201

/-! ### The Set `A_k` -/

section SetA

/-- The finite set `{r * (k - r) : 1 ≤ r < k}` of products of complementary positive parts of
`k`. -/
def A (k : ℕ) : Finset ℕ := (Finset.Ico 1 k).image fun r ↦ r * (k - r)

/-- Definitional equality for `A`. -/
theorem A_def (k : ℕ) : A k = (Finset.Ico 1 k).image fun r ↦ r * (k - r) := rfl

/-- Membership characterization for `A k`. -/
@[simp, grind =]
theorem mem_A {k x : ℕ} : x ∈ A k ↔ ∃ r, 1 ≤ r ∧ r < k ∧ r * (k - r) = x := by
  simp [A, and_assoc]

/-- Every element of `A k` is realized by a representative `r` with `1 ≤ r` and `2 * r ≤ k`. -/
theorem mem_A_iff_le_half {k x : ℕ} : x ∈ A k ↔ ∃ r, 1 ≤ r ∧ 2 * r ≤ k ∧ r * (k - r) = x := by
  rw [mem_A]
  constructor
  · rintro ⟨r, hr1, hrk, rfl⟩
    by_cases h2 : 2 * r ≤ k
    · exact ⟨r, hr1, h2, rfl⟩
    · refine ⟨k - r, by omega, by omega, ?_⟩
      rw [Nat.sub_sub_self hrk.le, mul_comm]
  · rintro ⟨r, hr1, h2, rfl⟩
    exact ⟨r, hr1, by omega, rfl⟩

/-- The map `r ↦ r * (k - r)` is strictly increasing on `{r | 1 ≤ r ∧ 2 * r ≤ k}`. -/
theorem strictMonoOn_mul_sub (k : ℕ) :
    StrictMonoOn (fun r : ℕ ↦ r * (k - r)) {r | 1 ≤ r ∧ 2 * r ≤ k} := by
  rintro r₁ ⟨_, h₁⟩ r₂ ⟨_, h₂⟩ hlt
  have hr₁_le : r₁ ≤ k := by omega
  have hr₂_le : r₂ ≤ k := by omega
  zify [hr₁_le, hr₂_le]
  have hlt_z : (r₁ : ℤ) < (r₂ : ℤ) := by exact_mod_cast hlt
  have hsum : (r₁ : ℤ) + (r₂ : ℤ) < (k : ℤ) := by omega
  nlinarith

/-- Every element of `A k` is strictly positive. -/
theorem pos_of_mem_A {k x : ℕ} (hx : x ∈ A k) : 0 < x := by
  obtain ⟨r, hr1, hrk, rfl⟩ := mem_A.mp hx
  exact Nat.mul_pos hr1 (Nat.sub_pos_of_lt hrk)

/-- `A 0` is empty. -/
@[simp]
theorem A_zero : A 0 = ∅ := by simp [A]

/-- `A 1` is empty. -/
@[simp]
theorem A_one : A 1 = ∅ := by simp [A]

/-- Concrete witness: `A 2 = {1}`. -/
theorem A_two : A 2 = {1} := by decide

/-- Concrete witness: `A 6 = {5, 8, 9}`. -/
theorem A_six : A 6 = {5, 8, 9} := by decide

/-- Cardinality of `A k`: `|A k| = k / 2`. -/
theorem card_A_eq_div_two (k : ℕ) : (A k).card = k / 2 := by
  have himg : A k = (Finset.Icc 1 (k / 2)).image fun r ↦ r * (k - r) := by
    ext x
    rw [mem_A_iff_le_half, Finset.mem_image]
    constructor
    · rintro ⟨r, hr1, hr2, rfl⟩
      exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      rw [Finset.mem_Icc] at hr
      exact ⟨r, hr.1, by omega, rfl⟩
  rw [himg, Finset.card_image_of_injOn]
  · simp
  · refine (strictMonoOn_mul_sub k).injOn.mono ?_
    intro r hr
    rw [Finset.mem_coe, Finset.mem_Icc] at hr
    exact ⟨hr.1, by omega⟩

end SetA

/-! ### The Divisor-Pair Set `T m n` and Upper/Equality Bounds -/

section TheoremOneOne

/-- The finite set of ordered divisor pairs `(M, N)` of `m ^ 2 - n ^ 2` satisfying
`M + N < 2 * m` and `0 < M ≤ N < M + 2 * n`. -/
def T (m n : ℕ) : Finset (ℕ × ℕ) :=
  (m ^ 2 - n ^ 2).divisorsAntidiagonal.filter
    fun p ↦ p.1 + p.2 < 2 * m ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + 2 * n

/-- Cardinality of the restricted divisor-pair set `T m n`. -/
def tau (m n : ℕ) : ℕ := (T m n).card

/-- Definitional equality for `T`. -/
theorem T_def (m n : ℕ) :
    T m n = (m ^ 2 - n ^ 2).divisorsAntidiagonal.filter
      fun p ↦ p.1 + p.2 < 2 * m ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + 2 * n := rfl

/-- Definitional equality for `tau`. -/
theorem tau_def (m n : ℕ) : tau m n = (T m n).card := rfl

/-- Membership characterization for `T m n` when `n < m`. -/
@[simp, grind =]
theorem mem_T {m n : ℕ} (hnm : n < m) {p : ℕ × ℕ} :
    p ∈ T m n ↔
      p.1 * p.2 = m ^ 2 - n ^ 2 ∧ p.1 + p.2 < 2 * m ∧ p.1 ≤ p.2 ∧ p.2 < p.1 + 2 * n := by
  have hne : m ^ 2 - n ^ 2 ≠ 0 := Nat.sub_ne_zero_of_lt (by nlinarith)
  simp [T, Nat.mem_divisorsAntidiagonal, hne]

/-- The restricted divisor-pair count `tau m n` is bounded above by the divisor count of
`m ^ 2 - n ^ 2`. -/
theorem tau_le_card_divisors {m n : ℕ} (hnm : n < m) :
    tau m n ≤ (m ^ 2 - n ^ 2).divisors.card := by
  have hne : m ^ 2 - n ^ 2 ≠ 0 := Nat.sub_ne_zero_of_lt (by nlinarith)
  rw [tau_def]
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, mem_T hnm] at hp
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨p.2, hp.1.symm⟩, hne⟩)
  · intro p hp q hq hpq
    rw [Finset.mem_coe, mem_T hnm] at hp hq
    have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at hp
      exact hne hp.1.symm
    have hmul : p.1 * p.2 = p.1 * q.2 := by
      calc
        p.1 * p.2 = m ^ 2 - n ^ 2 := hp.1
        _ = q.1 * q.2 := hq.1.symm
        _ = p.1 * q.2 := by rw [hpq]
    exact Prod.ext hpq (mul_left_cancel₀ hp1_pos.ne' hmul)

/-- Concrete witness: `T 13 11 = {(3, 16), (4, 12), (6, 8)}`. -/
theorem T_13_11 : T 13 11 = {(3, 16), (4, 12), (6, 8)} := by decide

/-- Concrete witness: `tau 13 11 = 3`. -/
theorem tau_13_11 : tau 13 11 = 3 := by decide

/-- Concrete witness: `A 11 ∩ A 13 = {30}`. -/
theorem inter_A_11_13 : A 11 ∩ A 13 = {30} := by decide

/-- Concrete witness: `(A 11 ∩ A 13).card = 1`. -/
theorem card_inter_A_11_13 : (A 11 ∩ A 13).card = 1 := by decide

/-- Concrete witness showing strict inequality can occur when both `m` and `n` are odd:
`(A 11 ∩ A 13).card < tau 13 11`. -/
theorem card_inter_A_11_13_lt_tau : (A 11 ∩ A 13).card < tau 13 11 := by decide

/-- Concrete equality witness for even `m = 12` and odd `n = 9`: `tau 12 9 = 1`. -/
theorem tau_12_9 : tau 12 9 = 1 := by decide

/-- Concrete equality witness for even `m = 12` and odd `n = 9`: `(A 9 ∩ A 12).card = 1`. -/
theorem card_inter_A_9_12 : (A 9 ∩ A 12).card = 1 := by decide

private lemma sq_diff_eq_of_mul_sub {m n r k x : ℕ} (hrm : r ≤ m) (hkn : k ≤ n)
    (hrx : r * (m - r) = x) (hkx : k * (n - k) = x) :
    ((m : ℤ) - 2 * r) ^ 2 - ((n : ℤ) - 2 * k) ^ 2 = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
  have hm_eq : (m : ℤ) ^ 2 - ((m : ℤ) - 2 * r) ^ 2 = 4 * ((r : ℤ) * ((m : ℤ) - r)) := by ring
  have hn_eq : (n : ℤ) ^ 2 - ((n : ℤ) - 2 * k) ^ 2 = 4 * ((k : ℤ) * ((n : ℤ) - k)) := by ring
  have hrx_z : (r : ℤ) * ((m : ℤ) - r) = (x : ℤ) := by zify [hrm] at hrx; exact hrx
  have hkx_z : (k : ℤ) * ((n : ℤ) - k) = (x : ℤ) := by zify [hkn] at hkx; exact hkx
  linarith

private lemma mul_sub_eq_of_factorization {m n r k M N : ℤ}
    (hm : 4 * r = 2 * m - M - N) (hn : 4 * k = 2 * n + M - N)
    (hprod : M * N = m ^ 2 - n ^ 2) :
    r * (m - r) = k * (n - k) := by
  have h16 : 16 * (r * (m - r)) = 16 * (k * (n - k)) := by
    calc
      16 * (r * (m - r)) = (4 * r) * (4 * m - 4 * r) := by ring
      _ = (2 * m - (M + N)) * (2 * m + (M + N)) := by rw [hm]; ring
      _ = 4 * m ^ 2 - (M + N) ^ 2 := by ring
      _ = 4 * n ^ 2 - (M - N) ^ 2 := by
        have hsq : (M + N) ^ 2 - (M - N) ^ 2 = 4 * (M * N) := by ring
        linarith
      _ = (2 * n + M - N) * (2 * n - M + N) := by ring
      _ = (4 * k) * (4 * n - 4 * k) := by rw [hn]; ring
      _ = 16 * (k * (n - k)) := by ring
  linarith

private lemma mod_four_pair_of_prod_eq_sub_sq {a b p₁ p₂ : ℕ}
    (hprod : p₁ * p₂ = (2 * a) ^ 2 - (2 * b + 1) ^ 2)
    (hlt : (2 * b + 1) ^ 2 < (2 * a) ^ 2) :
    (p₁ % 4 = 1 ∧ p₂ % 4 = 3) ∨ (p₁ % 4 = 3 ∧ p₂ % 4 = 1) := by
  have hadd : p₁ * p₂ + (2 * b + 1) ^ 2 = (2 * a) ^ 2 := by omega
  have hmod : (p₁ * p₂ + (2 * b + 1) ^ 2) % 4 = ((2 * a) ^ 2) % 4 := by rw [hadd]
  have h2a : ((2 * a) ^ 2) % 4 = 0 := by
    rw [show (2 * a) ^ 2 = 4 * a ^ 2 by ring, Nat.mul_mod_right]
  have h2b : ((2 * b + 1) ^ 2) % 4 = 1 := by
    rw [show (2 * b + 1) ^ 2 = 4 * (b ^ 2 + b) + 1 by ring]
    omega
  rw [h2a, Nat.add_mod, h2b, Nat.mul_mod] at hmod
  have h1 := Nat.mod_lt p₁ (by decide : 0 < 4)
  have h2 := Nat.mod_lt p₂ (by decide : 0 < 4)
  interval_cases p₁ % 4 <;> interval_cases p₂ % 4 <;> simp_all

/-- For any `n < m`, the cardinality of `A n ∩ A m` is at most `tau m n`. -/
theorem card_inter_A_le_tau {m n : ℕ} (hnm : n < m) : (A n ∩ A m).card ≤ tau m n := by
  classical
  have hex : ∀ x : ℕ, x ∈ A n ∩ A m →
      ∃ p : ℕ × ℕ, p ∈ T m n ∧
        ∃ r : ℕ, 1 ≤ r ∧ 2 * r ≤ m ∧ r * (m - r) = x ∧ p.1 + p.2 = 2 * m - 4 * r := by
    intro x hx
    rw [Finset.mem_inter] at hx
    obtain ⟨k, hk1, hk2, hkx⟩ := mem_A_iff_le_half.mp hx.1
    obtain ⟨r, hr1, hr2, hrx⟩ := mem_A_iff_le_half.mp hx.2
    have hsq : ((m : ℤ) - 2 * r) ^ 2 - ((n : ℤ) - 2 * k) ^ 2 = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 :=
      sq_diff_eq_of_mul_sub (by omega) (by omega) hrx hkx
    have hdiff_lt : n - 2 * k < m - 2 * r := by
      have hmn_z : (n : ℤ) < (m : ℤ) := by exact_mod_cast hnm
      have hm2r_nonneg : (0 : ℤ) ≤ (m : ℤ) - 2 * r := by omega
      have hn2k_nonneg : (0 : ℤ) ≤ (n : ℤ) - 2 * k := by omega
      have hlt_z : (n : ℤ) - 2 * k < (m : ℤ) - 2 * r := by nlinarith
      omega
    let M : ℕ := (m - 2 * r) - (n - 2 * k)
    let N : ℕ := (m - 2 * r) + (n - 2 * k)
    refine ⟨(M, N), (mem_T hnm).mpr ⟨?_, ?_, ?_, ?_⟩, r, hr1, hr2, hrx, ?_⟩
    · have h1 : n - 2 * k ≤ m - 2 * r := hdiff_lt.le
      have h2 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
      dsimp [M, N]
      zify [h1, h2, hk2, hr2]
      calc ((m : ℤ) - 2 * r - (n - 2 * k)) * (m - 2 * r + (n - 2 * k))
          = ((m : ℤ) - 2 * r) ^ 2 - ((n : ℤ) - 2 * k) ^ 2 := by ring
        _ = (m : ℤ) ^ 2 - n ^ 2 := hsq
    · dsimp [M, N]; omega
    · dsimp [M, N]; omega
    · dsimp [M, N]; omega
    · dsimp [M, N]; omega
  let f : ℕ → ℕ × ℕ := fun x ↦
    if hx : x ∈ A n ∩ A m then (hex x hx).choose else (0, 0)
  rw [tau_def]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    dsimp [f]
    rw [dite_eq_left hx]
    exact (hex x hx).choose_spec.1
  · intro x₁ hx₁ x₂ hx₂ hf
    rw [Finset.mem_coe] at hx₁ hx₂
    have h1 := (hex x₁ hx₁).choose_spec
    have h2 := (hex x₂ hx₂).choose_spec
    dsimp [f] at hf
    rw [dite_eq_left hx₁, dite_eq_left hx₂] at hf
    obtain ⟨r₁, -, hr₁_le, hr₁_eq, hsum₁⟩ := h1.2
    obtain ⟨r₂, -, hr₂_le, hr₂_eq, hsum₂⟩ := h2.2
    have hsum_eq : (hex x₁ hx₁).choose.1 + (hex x₁ hx₁).choose.2 =
        (hex x₂ hx₂).choose.1 + (hex x₂ hx₂).choose.2 := by rw [hf]
    rw [hsum₁, hsum₂] at hsum_eq
    have hr_eq : r₁ = r₂ := by omega
    rw [← hr₁_eq, ← hr₂_eq, hr_eq]

/-- When `m` is even, `n` is odd, and `n < m`, equality holds: `(A n ∩ A m).card = tau m n`. -/
theorem card_inter_A_eq_tau_of_even_of_odd {m n : ℕ} (hnm : n < m)
    (hm : Even m) (hn : Odd n) : (A n ∩ A m).card = tau m n := by
  refine le_antisymm (card_inter_A_le_tau hnm) ?_
  rcases hm with ⟨a, ha⟩
  rcases hn with ⟨b, rfl⟩
  have hm_eq : m = 2 * a := by omega
  subst hm_eq
  have hmn_sq : (2 * b + 1) ^ 2 < (2 * a) ^ 2 := Nat.pow_lt_pow_left hnm (by decide)
  let g : ℕ × ℕ → ℕ := fun p ↦
    let r := (2 * (2 * a) - p.1 - p.2) / 4
    r * (2 * a - r)
  rw [tau_def]
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, mem_T hnm] at hp
    rcases hp with ⟨hprod, hsum, hle, hdiff⟩
    have huv_cases := mod_four_pair_of_prod_eq_sub_sq hprod hmn_sq
    have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at hprod; omega
    have hdvd_r : 4 ∣ 2 * (2 * a) - p.1 - p.2 :=
      Nat.dvd_of_mod_eq_zero (by rcases huv_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
    have hdvd_k : 4 ∣ 2 * (2 * b + 1) + p.1 - p.2 :=
      Nat.dvd_of_mod_eq_zero (by rcases huv_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
    let r := (2 * (2 * a) - p.1 - p.2) / 4
    let k := (2 * (2 * b + 1) + p.1 - p.2) / 4
    have hr_mul : 4 * r = 2 * (2 * a) - p.1 - p.2 := Nat.mul_div_cancel' hdvd_r
    have hk_mul : 4 * k = 2 * (2 * b + 1) + p.1 - p.2 := Nat.mul_div_cancel' hdvd_k
    have hr1 : 1 ≤ r := by omega
    have hr2 : 2 * r ≤ 2 * a := by omega
    have hk1 : 1 ≤ k := by omega
    have hk2 : 2 * k ≤ 2 * b + 1 := by omega
    have hrk_eq : r * (2 * a - r) = k * (2 * b + 1 - k) := by
      zify [show r ≤ 2 * a by omega, show k ≤ 2 * b + 1 by omega]
      have hr_z : (4 : ℤ) * r = 2 * (2 * (a : ℤ)) - p.1 - p.2 := by zify at hr_mul; omega
      have hk_z : (4 : ℤ) * k = 2 * (2 * (b : ℤ) + 1) + p.1 - p.2 := by zify at hk_mul; omega
      have hprod_z : (p.1 : ℤ) * p.2 = (2 * (a : ℤ)) ^ 2 - (2 * (b : ℤ) + 1) ^ 2 := by
        zify [hmn_sq.le] at hprod
        exact hprod
      exact mul_sub_eq_of_factorization hr_z hk_z hprod_z
    rw [Finset.mem_coe, Finset.mem_inter]
    refine ⟨mem_A_iff_le_half.mpr ⟨k, hk1, hk2, ?_⟩, mem_A_iff_le_half.mpr ⟨r, hr1, hr2, rfl⟩⟩
    dsimp [g, r]
    exact hrk_eq.symm
  · intro p hp q hq hgpq
    rw [Finset.mem_coe, mem_T hnm] at hp hq
    have hp_cases := mod_four_pair_of_prod_eq_sub_sq hp.1 hmn_sq
    have hq_cases := mod_four_pair_of_prod_eq_sub_sq hq.1 hmn_sq
    have hdiv_r1 : 4 ∣ 2 * (2 * a) - p.1 - p.2 :=
      Nat.dvd_of_mod_eq_zero (by rcases hp_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
    have hdiv_r2 : 4 ∣ 2 * (2 * a) - q.1 - q.2 :=
      Nat.dvd_of_mod_eq_zero (by rcases hq_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
    let r₁ := (2 * (2 * a) - p.1 - p.2) / 4
    let r₂ := (2 * (2 * a) - q.1 - q.2) / 4
    have hr1_mul : 4 * r₁ = 2 * (2 * a) - p.1 - p.2 := Nat.mul_div_cancel' hdiv_r1
    have hr2_mul : 4 * r₂ = 2 * (2 * a) - q.1 - q.2 := Nat.mul_div_cancel' hdiv_r2
    have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at hp; omega
    have hq1_pos : 0 < q.1 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at hq; omega
    have hr_eq : r₁ = r₂ :=
      (strictMonoOn_mul_sub (2 * a)).injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hgpq
    have hsum_eq : p.1 + p.2 = q.1 + q.2 := by omega
    have hprod_eq : p.1 * p.2 = q.1 * q.2 := hp.1.trans hq.1.symm
    have hroot : ((p.1 : ℤ) - q.1) * ((p.1 : ℤ) - q.2) = 0 := by
      have hs : (p.1 : ℤ) + p.2 = q.1 + q.2 := by exact_mod_cast hsum_eq
      have hpz : (p.1 : ℤ) * p.2 = q.1 * q.2 := by exact_mod_cast hprod_eq
      nlinarith
    rcases mul_eq_zero.mp hroot with h1 | h2
    · exact Prod.ext (by omega) (by omega)
    · have hp1_le : p.1 ≤ p.2 := hp.2.2.1
      have hq1_le : q.1 ≤ q.2 := hq.2.2.1
      exact Prod.ext (by omega) (by omega)

end TheoremOneOne

/-! ### Analytic Upper Bounds -/

section UpperBounds

private lemma exp_exp_one_lt_sixteen : Real.exp (Real.exp 1) < 16 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    ring
  have hexp_lt : Real.exp 1 < Real.log 16 := by linarith
  calc
    Real.exp (Real.exp 1) < Real.exp (Real.log 16) := Real.exp_strictMono hexp_lt
    _ = 16 := Real.exp_log (by norm_num)

private lemma two_lt_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 2 < Real.log x := by
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  calc
    (2 : ℝ) < 4 * Real.log 2 := by linarith
    _ = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]; ring
    _ ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)

private lemma div_log_mono_of_exp_one_le {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hlog_u_ge : 1 ≤ Real.log u := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) hu
  have hlog_u_pos : 0 < Real.log u := zero_lt_one.trans_le hlog_u_ge
  have hlog_v_pos : 0 < Real.log v := hlog_u_pos.trans_le (Real.log_le_log hu_pos huv)
  have hsub : Real.log (v / u) ≤ v / u - 1 :=
    Real.log_le_sub_one_of_pos (_root_.div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hsub
  have hu_mul : u * (Real.log v - Real.log u) ≤ v - u := by
    calc
      u * (Real.log v - Real.log u) ≤ u * (v / u - 1) :=
        mul_le_mul_of_nonneg_left hsub hu_pos.le
      _ = v - u := by field_simp [hu_pos.ne']
  have hv_sub_nonneg : 0 ≤ v - u := sub_nonneg.mpr huv
  have hbound : u * Real.log v - u * Real.log u ≤ (v - u) * Real.log u := by
    calc
      u * Real.log v - u * Real.log u = u * (Real.log v - Real.log u) := by ring
      _ ≤ v - u := hu_mul
      _ ≤ (v - u) * Real.log u := le_mul_of_one_le_right hv_sub_nonneg hlog_u_ge
  have hcross : u * Real.log v ≤ v * Real.log u := by linarith
  exact (div_le_div_iff₀ hlog_u_pos hlog_v_pos).mpr hcross

private lemma log_div_log_log_mono_of_sixteen_le {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) :
    Real.log x / Real.log (Real.log x) ≤ Real.log y / Real.log (Real.log y) := by
  have hx_pos : 0 < x := by linarith
  have hlog_x_ge : Real.exp 1 ≤ Real.log x := by
    calc
      Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) (exp_exp_one_lt_sixteen.le.trans hx)
  exact div_log_mono_of_exp_one_le hlog_x_ge (Real.log_le_log hx_pos hxy)

/-- For every `ε > 0`, there exists `n₀` such that for all `n₀ < n < m`,
`((A n ∩ A m).card : ℝ) < (m : ℝ) ^ ((2 + ε) * Real.log 2 / Real.log (Real.log (m : ℝ)))`. -/
theorem card_inter_A_lt_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {m n : ℕ}, n₀ < n → n < m →
      ((A n ∩ A m).card : ℝ) <
        (m : ℝ) ^ ((2 + ε) * Real.log 2 / Real.log (Real.log (m : ℝ))) := by
  have hev := Nat.eventually_card_divisors_le_two_rpow_log_div_log_log (by positivity : 0 < ε / 4)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 16 N, fun {m n} hn hnm ↦ ?_⟩
  have h16_le_n : 16 ≤ n := by omega
  have hN_le_n : N ≤ n := by omega
  have h16_le_m : 16 ≤ m := h16_le_n.trans hnm.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h16_le_m
  have hlogm_gt2 : 2 < Real.log (m : ℝ) := two_lt_log_of_sixteen_le hm_r
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hloglogm_pos : 0 < Real.log (Real.log (m : ℝ)) := Real.log_pos (by linarith)
  have hdiff_ge_N : N ≤ m ^ 2 - n ^ 2 := by
    have hsq_id : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    have hsq : (n + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm 2
    omega
  have hdiff_ge_16 : 16 ≤ m ^ 2 - n ^ 2 := by
    have hsq_id : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    have hsq : (n + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm 2
    omega
  have hdiff_le_sq : ((m ^ 2 - n ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast Nat.sub_le (m ^ 2) (n ^ 2)
  have hdiv_bound : ((m ^ 2 - n ^ 2).divisors.card : ℝ) ≤
      (2 : ℝ) ^ ((1 + ε / 4) * Real.log ((m ^ 2 - n ^ 2 : ℕ) : ℝ) /
        Real.log (Real.log ((m ^ 2 - n ^ 2 : ℕ) : ℝ))) := hN (m ^ 2 - n ^ 2) hdiff_ge_N
  have hmono : Real.log ((m ^ 2 - n ^ 2 : ℕ) : ℝ) /
        Real.log (Real.log ((m ^ 2 - n ^ 2 : ℕ) : ℝ)) ≤
      Real.log ((m : ℝ) ^ 2) / Real.log (Real.log ((m : ℝ) ^ 2)) :=
    log_div_log_log_mono_of_sixteen_le (by exact_mod_cast hdiff_ge_16) hdiff_le_sq
  have hlog_sq_le : Real.log ((m : ℝ) ^ 2) / Real.log (Real.log ((m : ℝ) ^ 2)) ≤
      2 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) := by
    rw [Real.log_pow]
    norm_num
    exact div_le_div_of_nonneg_left (by positivity) hloglogm_pos
      (Real.log_le_log hlogm_pos (by linarith))
  have hexp_lt :
      (1 + ε / 4) * Real.log ((m ^ 2 - n ^ 2 : ℕ) : ℝ) /
          Real.log (Real.log ((m ^ 2 - n ^ 2 : ℕ) : ℝ)) <
        (2 + ε) * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) := by
    have hle1 : (1 + ε / 4) * Real.log ((m ^ 2 - n ^ 2 : ℕ) : ℝ) /
          Real.log (Real.log ((m ^ 2 - n ^ 2 : ℕ) : ℝ)) ≤
        (1 + ε / 4) * (2 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hmono.trans hlog_sq_le) (by positivity)
    have hlt2 : (1 + ε / 4) * (2 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) <
        (2 + ε) * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) := by
      have hratio_pos : 0 < Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) :=
        _root_.div_pos hlogm_pos hloglogm_pos
      calc
        (1 + ε / 4) * (2 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))
            = (2 + ε / 2) * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) := by ring
        _ < (2 + ε) * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) := by
          exact mul_lt_mul_of_pos_right (by linarith) hratio_pos
        _ = (2 + ε) * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) := by ring
    exact hle1.trans_lt hlt2
  have hrpow_eq :
      (2 : ℝ) ^ ((2 + ε) * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) =
        (m : ℝ) ^ ((2 + ε) * Real.log 2 / Real.log (Real.log (m : ℝ))) := by
    rw [Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos hm_pos]
    congr 1
    ring
  have hcard_le : ((A n ∩ A m).card : ℝ) ≤ ((m ^ 2 - n ^ 2).divisors.card : ℝ) := by
    exact_mod_cast (card_inter_A_le_tau hnm).trans (tau_le_card_divisors hnm)
  calc
    ((A n ∩ A m).card : ℝ) ≤ ((m ^ 2 - n ^ 2).divisors.card : ℝ) := hcard_le
    _ ≤ (2 : ℝ) ^ ((1 + ε / 4) * Real.log ((m ^ 2 - n ^ 2 : ℕ) : ℝ) /
          Real.log (Real.log ((m ^ 2 - n ^ 2 : ℕ) : ℝ))) := hdiv_bound
    _ < (2 : ℝ) ^ ((2 + ε) * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
    _ = (m : ℝ) ^ ((2 + ε) * Real.log 2 / Real.log (Real.log (m : ℝ))) := hrpow_eq

/-- For every `ε > 0`, there exists `n₀` such that for all `n₀ < n < m`,
`((A n ∩ A m).card : ℝ) < ((m : ℝ) * (n : ℝ)) ^ ε`. -/
theorem card_inter_A_lt_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {m n : ℕ}, n₀ < n → n < m →
      ((A n ∩ A m).card : ℝ) < ((m : ℝ) * (n : ℝ)) ^ ε := by
  obtain ⟨N₁, hN₁⟩ := card_inter_A_lt_rpow zero_lt_one
  have htend_loglog :
      Filter.Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend_ratio : Filter.Tendsto (fun m : ℕ ↦ 3 * Real.log 2 / Real.log (Real.log (m : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop htend_loglog
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (htend_ratio.eventually (eventually_le_nhds hε))
  refine ⟨max N₁ (max N₂ 16), fun {m n} hn hnm ↦ ?_⟩
  have hn_N₁ : N₁ < n := by omega
  have hm_N₂ : N₂ ≤ m := by omega
  have hn_ge1 : 1 ≤ n := by omega
  have hm_ge1 : 1 ≤ m := by omega
  have h1 := hN₁ hn_N₁ hnm
  have hexp_le : (2 + 1) * Real.log 2 / Real.log (Real.log (m : ℝ)) ≤ ε := by
    simpa only [show (2 + 1 : ℝ) = 3 by norm_num] using hN₂ m hm_N₂
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
  have hmn_le : (m : ℝ) ≤ (m : ℝ) * (n : ℝ) := le_mul_of_one_le_right (by positivity) hn_one
  calc
    ((A n ∩ A m).card : ℝ)
        < (m : ℝ) ^ ((2 + 1) * Real.log 2 / Real.log (Real.log (m : ℝ))) := h1
    _ ≤ (m : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hm_one hexp_le
    _ ≤ ((m : ℝ) * (n : ℝ)) ^ ε := Real.rpow_le_rpow (by positivity) hmn_le hε.le

/-- Answer to the asymptotic upper-bound part of the Erdős–Graham question: for every `ε > 0`,
if `m * n` is sufficiently large with `1 ≤ n`, `1 ≤ m`, and `n ≠ m`, then
`|(A n ∩ A m)| < (m * n) ^ ε`. -/
theorem card_inter_A_lt_mul_rpow_of_mul_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {m n : ℕ}, 1 ≤ n → 1 ≤ m → n ≠ m → N₀ ≤ m * n →
      ((A n ∩ A m).card : ℝ) < ((m : ℝ) * (n : ℝ)) ^ ε := by
  obtain ⟨n₀, hn₀⟩ := card_inter_A_lt_mul_rpow hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (((_root_.tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop (n₀ : ℝ)))
  refine ⟨max N₁ 1, fun {m n} hn1 hm1 hne hmn ↦ ?_⟩
  suffices hlt : ∀ {a b : ℕ}, 1 ≤ a → a < b → max N₁ 1 ≤ b * a →
      ((A a ∩ A b).card : ℝ) < ((b : ℝ) * (a : ℝ)) ^ ε by
    rcases lt_or_gt_of_ne hne with hnm | hmn_lt
    · exact hlt hn1 hnm hmn
    · rw [Finset.inter_comm, mul_comm (m : ℝ) (n : ℝ)]
      exact hlt hm1 hmn_lt (by simpa [Nat.mul_comm] using hmn)
  intro a b ha1 hab hba
  by_cases ha : n₀ < a
  · exact hn₀ ha hab
  · have hle : ((A a ∩ A b).card : ℝ) ≤ (n₀ : ℝ) := by
      have h1 : (A a ∩ A b).card ≤ (A a).card := Finset.card_le_card Finset.inter_subset_left
      have h2 : (A a).card = a / 2 := card_A_eq_div_two a
      have h3 : (A a ∩ A b).card ≤ n₀ := by omega
      exact_mod_cast h3
    have hN₁_le : N₁ ≤ b * a := le_trans (le_max_left _ _) hba
    have hpow1 : (n₀ : ℝ) < (N₁ : ℝ) ^ ε := hN₁ N₁ le_rfl
    have hpow2 : (N₁ : ℝ) ^ ε ≤ ((b : ℝ) * (a : ℝ)) ^ ε := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hε.le
      exact_mod_cast hN₁_le
    exact hle.trans_lt (hpow1.trans_le hpow2)

end UpperBounds

end Papers.arxiv_2503_24201
