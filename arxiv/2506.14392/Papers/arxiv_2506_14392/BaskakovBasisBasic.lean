module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Continuous Functions by a Modified Meyer-König and
   Zeller-Type Operator", arXiv:2506.14392, https://arxiv.org/abs/2506.14392. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14392.Defs
import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Baskakov Basis Identities, Central Moments, and Propositions 4.1–4.2 (`arXiv:2506.14392`)

Proves basic properties of the Baskakov basis functions `\mathcal{P}_{n,k}`, recurrence identities
(4.1), summability and factorial moments, central moments (4.2), identities and derivatives of
`T_{n,k}` (4.3)–(4.5) and (6.8), derivatives of `\mathcal{P}_{n,k}`, and Propositions 4.1–4.2 from
Gadjev, Parvanov, and Uluchev (`arXiv:2506.14392`).
-/

namespace Papers.arxiv_2506_14392

public section

open Filter Topology

/-! ### Section 1: Basic Properties, Eq. (4.1), Summability, and Factorial Moments -/

/-- Nonnegativity of the Baskakov basis functions `\mathcal{P}_{n,k}(x)` for `x ≥ 0`. -/
theorem baskakovBasis_nonneg {n k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ baskakovBasis n k x := by
  rw [baskakovBasis_apply]
  positivity

/-- Value of `\mathcal{P}_{n,k}(0)`: equals `1` if `k = 0` and `0` otherwise. -/
theorem baskakovBasis_at_zero {n k : ℕ} :
    baskakovBasis n k 0 = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [baskakovBasis_apply]
  | succ k => simp [baskakovBasis_apply]

/-- First recurrence of eq. (4.1): `(k + 1) \mathcal{P}_{n, k+1}(x) = n x \mathcal{P}_{n+1, k}(x)`.
-/
theorem mul_baskakovBasis_eq {n k : ℕ} {x : ℝ} :
    ((k + 1 : ℕ) : ℝ) * baskakovBasis n (k + 1) x =
      (n : ℝ) * x * baskakovBasis (n + 1) k x := by
  have hchoose : (n + k).choose (k + 1) * (k + 1) = (n + k).choose k * n := by
    simpa [Nat.add_sub_cancel] using Nat.choose_succ_right_eq (n + k) k
  have hchooseR : ((k + 1 : ℕ) : ℝ) * ((n + k).choose (k + 1) : ℝ) =
      (n : ℝ) * ((n + k).choose k : ℝ) := by
    exact_mod_cast (mul_comm _ _).trans (hchoose.trans (mul_comm _ _))
  have h1 : n + (k + 1) - 1 = n + k := by omega
  have h2 : (n + 1) + k - 1 = n + k := by omega
  simp only [baskakovBasis_apply, h1, h2]
  rw [show (-(↑n + ↑(k + 1) : ℤ)) = -(↑(n + 1) + ↑k : ℤ) by push_cast; omega, pow_succ']
  calc
    ((k + 1 : ℕ) : ℝ) * (((n + k).choose (k + 1) : ℝ) * (x * x ^ k) *
        (1 + x) ^ (-(↑(n + 1) + ↑k : ℤ)))
      = (((k + 1 : ℕ) : ℝ) * ((n + k).choose (k + 1) : ℝ)) * (x * x ^ k) *
        (1 + x) ^ (-(↑(n + 1) + ↑k : ℤ)) := by ring
    _ = ((n : ℝ) * ((n + k).choose k : ℝ)) * (x * x ^ k) *
        (1 + x) ^ (-(↑(n + 1) + ↑k : ℤ)) := by rw [hchooseR]
    _ = (n : ℝ) * x * (((n + k).choose k : ℝ) * x ^ k *
        (1 + x) ^ (-(↑(n + 1) + ↑k : ℤ))) := by ring

/-- Second recurrence of eq. (4.1):
`(n + k) \mathcal{P}_{n,k}(x) = n (1 + x) \mathcal{P}_{n+1, k}(x)`. -/
theorem add_mul_baskakovBasis_eq {n k : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) :
    ((n + k : ℕ) : ℝ) * baskakovBasis n k x =
      (n : ℝ) * (1 + x) * baskakovBasis (n + 1) k x := by
  have h1x : (1 : ℝ) + x ≠ 0 := by linarith
  have hchoose : (n + k) * (n + k - 1).choose k = n * (n + k).choose k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsym1 : (m + k).choose k = (m + k).choose m := by rw [← Nat.choose_symm_add]
    have hsym2 : (m + 1 + k).choose k = (m + 1 + k).choose (m + 1) := by
      rw [show m + 1 + k = (m + 1) + k from rfl, ← Nat.choose_symm_add]
    have hmul := Nat.add_one_mul_choose_eq (m + k) m
    rw [show m + 1 + k - 1 = m + k by omega, hsym1, hsym2,
      show m + 1 + k = m + k + 1 by omega]
    linarith
  have hchooseR : ((n + k : ℕ) : ℝ) * ((n + k - 1).choose k : ℝ) =
      (n : ℝ) * ((n + k).choose k : ℝ) := by
    exact_mod_cast hchoose
  have hsub : (n + 1) + k - 1 = n + k := by omega
  have hzpow : (1 + x) * (1 + x) ^ (-(↑(n + 1) + ↑k : ℤ)) = (1 + x) ^ (-(↑n + ↑k : ℤ)) := by
    rw [show (-(↑(n + 1) + ↑k : ℤ)) = -(↑n + ↑k : ℤ) - 1 by push_cast; omega, zpow_sub_one₀ h1x]
    field_simp [h1x]
  simp only [baskakovBasis_apply, hsub]
  calc
    ((n + k : ℕ) : ℝ) * (((n + k - 1).choose k : ℝ) * x ^ k * (1 + x) ^ (-(↑n + ↑k : ℤ)))
      = (((n + k : ℕ) : ℝ) * ((n + k - 1).choose k : ℝ)) * x ^ k *
        (1 + x) ^ (-(↑n + ↑k : ℤ)) := by ring
    _ = ((n : ℝ) * ((n + k).choose k : ℝ)) * x ^ k *
        ((1 + x) * (1 + x) ^ (-(↑(n + 1) + ↑k : ℤ))) := by rw [hchooseR, hzpow]
    _ = (n : ℝ) * (1 + x) * (((n + k).choose k : ℝ) * x ^ k *
        (1 + x) ^ (-(↑(n + 1) + ↑k : ℤ))) := by ring

/-- Partition of unity for the Baskakov basis: `\sum_{k=0}^\infty \mathcal{P}_{n,k}(x) = 1`. -/
theorem hasSum_baskakovBasis {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k => baskakovBasis n k x) 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1x : 0 < 1 + x := by linarith
  have hy : |x / (1 + x)| < 1 := by
    rw [abs_of_nonneg (div_nonneg hx h1x.le), div_lt_one h1x]
    linarith
  have hsum := (Real.hasSum_choose_add_mul_pow d hy).mul_left ((1 + x) ^ (d + 1))⁻¹
  have hval : ((1 + x) ^ (d + 1))⁻¹ * (1 - x / (1 + x))⁻¹ ^ (d + 1) = 1 := by
    have h1sub : 1 - x / (1 + x) = (1 + x)⁻¹ := by field_simp [h1x.ne']; ring
    rw [h1sub, inv_inv]
    exact inv_mul_cancel₀ (pow_ne_zero _ h1x.ne')
  rw [hval] at hsum
  refine hsum.congr_fun fun k => ?_
  have hidx : d + 1 + k - 1 = k + d := by omega
  simp only [baskakovBasis_apply, hidx]
  rw [div_pow, show (-(↑(d + 1) + ↑k : ℤ)) = -((d + 1 + k : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, pow_add]
  field_simp [h1x.ne']

/-- Partition of unity in `tsum` form: `\sum_{k=0}^\infty \mathcal{P}_{n,k}(x) = 1`. -/
theorem tsum_baskakovBasis {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ∑' k, baskakovBasis n k x = 1 :=
  (hasSum_baskakovBasis hn hx).tsum_eq

/-- Summability of `k^m \mathcal{P}_{n,k}(x)` for all `m : ℕ`, `1 ≤ n`, and `0 ≤ x`. -/
theorem summable_pow_mul_baskakovBasis {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ => (k : ℝ) ^ m * baskakovBasis n k x) := by
  induction m generalizing n with
  | zero =>
    simpa using (hasSum_baskakovBasis hn hx).summable
  | succ m ih =>
    rw [← summable_nat_add_iff 1]
    have hdom : Summable (fun k : ℕ =>
        ((2 : ℝ) ^ m * (n : ℝ) * x) *
          ((k : ℝ) ^ m * baskakovBasis (n + 1) k x + baskakovBasis (n + 1) k x)) :=
      ((ih (Nat.succ_le_succ (Nat.zero_le n))).add
        (hasSum_baskakovBasis (Nat.succ_le_succ (Nat.zero_le n)) hx).summable).mul_left _
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (baskakovBasis_nonneg hx))
      (fun k => ?_) hdom
    have hrec := mul_baskakovBasis_eq (n := n) (k := k) (x := x)
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ m ≤ (2 : ℝ) ^ m * ((k : ℝ) ^ m + 1) := by
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_pow]
        nlinarith [one_le_pow₀ (a := (2 : ℝ)) (by norm_num) (n := m),
          show (0 : ℝ) ≤ (0 : ℝ) ^ m by positivity]
      | succ j =>
        have hle : ((j + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc
          ((j + 1 + 1 : ℕ) : ℝ) ^ m ≤ (2 * ((j + 1 : ℕ) : ℝ)) ^ m :=
            pow_le_pow_left₀ (by positivity) hle m
          _ = (2 : ℝ) ^ m * ((j + 1 : ℕ) : ℝ) ^ m := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ m * (((j + 1 : ℕ) : ℝ) ^ m + 1) := by
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
    calc
      ((k + 1 : ℕ) : ℝ) ^ (m + 1) * baskakovBasis n (k + 1) x
        = ((k + 1 : ℕ) : ℝ) ^ m * (((k + 1 : ℕ) : ℝ) * baskakovBasis n (k + 1) x) := by
          rw [pow_succ]; ring
      _ = ((k + 1 : ℕ) : ℝ) ^ m * ((n : ℝ) * x * baskakovBasis (n + 1) k x) := by rw [hrec]
      _ ≤ ((2 : ℝ) ^ m * ((k : ℝ) ^ m + 1)) * ((n : ℝ) * x * baskakovBasis (n + 1) k x) :=
        mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (by positivity) (baskakovBasis_nonneg hx))
      _ = ((2 : ℝ) ^ m * (n : ℝ) * x) *
          ((k : ℝ) ^ m * baskakovBasis (n + 1) k x + baskakovBasis (n + 1) k x) := by ring

/-- `HasSum` form of the first factorial moment: `\sum_{k=0}^\infty k \mathcal{P}_{n,k}(x) = n x`.
-/
theorem hasSum_mul_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => (k : ℝ) * baskakovBasis n k x) ((n : ℝ) * x) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_baskakovBasis (Nat.succ_le_succ (Nat.zero_le n)) hx).mul_left ((n : ℝ) * x)
  rw [mul_one] at h
  exact h.congr_fun fun k => mul_baskakovBasis_eq

/-- First factorial moment: `\sum_{k=0}^\infty k \mathcal{P}_{n,k}(x) = n x`. -/
theorem tsum_mul_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ∑' k : ℕ, (k : ℝ) * baskakovBasis n k x = (n : ℝ) * x :=
  (hasSum_mul_baskakovBasis hx).tsum_eq

private theorem hasSum_falling2_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * baskakovBasis n k x)
      ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_mul_baskakovBasis (n := n + 1) hx).mul_left ((n : ℝ) * x)
  rw [show (n : ℝ) * x * (((n + 1 : ℕ) : ℝ) * x) = (n : ℝ) * ((n : ℝ) + 1) * x ^ 2 by
    push_cast; ring] at h
  refine h.congr_fun fun k => ?_
  have hrec := mul_baskakovBasis_eq (n := n) (k := k) (x := x)
  symm
  calc
    (n : ℝ) * x * ((k : ℝ) * baskakovBasis (n + 1) k x)
      = (k : ℝ) * ((n : ℝ) * x * baskakovBasis (n + 1) k x) := by ring
    _ = (k : ℝ) * (((k + 1 : ℕ) : ℝ) * baskakovBasis n (k + 1) x) := by rw [← hrec]
    _ = ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * baskakovBasis n (k + 1) x := by
      push_cast; ring

/-- Second factorial moment:
`\sum_{k=0}^\infty k (k - 1) \mathcal{P}_{n,k}(x) = n (n + 1) x^2`. -/
theorem tsum_falling2_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * baskakovBasis n k x =
      (n : ℝ) * ((n : ℝ) + 1) * x ^ 2 :=
  (hasSum_falling2_baskakovBasis hx).tsum_eq

private theorem hasSum_falling3_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * baskakovBasis n k x)
      ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * x ^ 3) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_falling2_baskakovBasis (n := n + 1) hx).mul_left ((n : ℝ) * x)
  rw [show (n : ℝ) * x * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) * x ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * x ^ 3 by push_cast; ring] at h
  refine h.congr_fun fun k => ?_
  have hrec := mul_baskakovBasis_eq (n := n) (k := k) (x := x)
  symm
  calc
    (n : ℝ) * x * ((k : ℝ) * ((k : ℝ) - 1) * baskakovBasis (n + 1) k x)
      = (k : ℝ) * ((k : ℝ) - 1) * ((n : ℝ) * x * baskakovBasis (n + 1) k x) := by ring
    _ = (k : ℝ) * ((k : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) * baskakovBasis n (k + 1) x) := by rw [← hrec]
    _ = ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) *
        baskakovBasis n (k + 1) x := by push_cast; ring

/-- Third factorial moment:
`\sum_{k=0}^\infty k (k - 1) (k - 2) \mathcal{P}_{n,k}(x) = n (n + 1) (n + 2) x^3`. -/
theorem tsum_falling3_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * baskakovBasis n k x =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * x ^ 3 :=
  (hasSum_falling3_baskakovBasis hx).tsum_eq

private theorem hasSum_falling4_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    HasSum
      (fun k : ℕ =>
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * baskakovBasis n k x)
      ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * x ^ 4) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_falling3_baskakovBasis (n := n + 1) hx).mul_left ((n : ℝ) * x)
  rw [show (n : ℝ) * x * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) *
        (((n + 1 : ℕ) : ℝ) + 2) * x ^ 3) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * x ^ 4 by
    push_cast; ring] at h
  refine h.congr_fun fun k => ?_
  have hrec := mul_baskakovBasis_eq (n := n) (k := k) (x := x)
  symm
  calc
    (n : ℝ) * x * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * baskakovBasis (n + 1) k x)
      = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) *
        ((n : ℝ) * x * baskakovBasis (n + 1) k x) := by ring
    _ = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) *
        (((k + 1 : ℕ) : ℝ) * baskakovBasis n (k + 1) x) := by rw [← hrec]
    _ = ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2) *
        (((k + 1 : ℕ) : ℝ) - 3) * baskakovBasis n (k + 1) x := by push_cast; ring

/-- Fourth factorial moment:
`\sum_{k=0}^\infty k (k - 1) (k - 2) (k - 3) \mathcal{P}_{n,k}(x)
  = n (n + 1) (n + 2) (n + 3) x^4`. -/
theorem tsum_falling4_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * baskakovBasis n k x =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * x ^ 4 :=
  (hasSum_falling4_baskakovBasis hx).tsum_eq

/-! ### Section 2: Central Moments Eq. (4.2) -/

private theorem hasSum_sq_mul_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * baskakovBasis n k x)
      ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2 + (n : ℝ) * x) :=
  ((hasSum_falling2_baskakovBasis hx).add (hasSum_mul_baskakovBasis hx)).congr_fun
    fun _ => by ring

private theorem hasSum_cube_mul_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 3 * baskakovBasis n k x)
      ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * x ^ 3 +
        3 * ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2) + (n : ℝ) * x) :=
  (((hasSum_falling3_baskakovBasis hx).add
    ((hasSum_falling2_baskakovBasis hx).mul_left 3)).add
    (hasSum_mul_baskakovBasis hx)).congr_fun fun _ => by ring

private theorem hasSum_pow4_mul_baskakovBasis {n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 4 * baskakovBasis n k x)
      ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * x ^ 4 +
        6 * ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * x ^ 3) +
        7 * ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2) + (n : ℝ) * x) :=
  ((((hasSum_falling4_baskakovBasis hx).add
    ((hasSum_falling3_baskakovBasis hx).mul_left 6)).add
    ((hasSum_falling2_baskakovBasis hx).mul_left 7)).add
    (hasSum_mul_baskakovBasis hx)).congr_fun fun _ => by ring

/-- `HasSum` form of the first central moment (eq. (4.2)). -/
theorem hasSum_baskakovMoment_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => ((k : ℝ) / (n : ℝ) - x) * baskakovBasis n k x) 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := ((hasSum_mul_baskakovBasis (n := n) hx).mul_left (n : ℝ)⁻¹).sub
    ((hasSum_baskakovBasis hn hx).mul_left x)
  rw [show (n : ℝ)⁻¹ * ((n : ℝ) * x) - x * 1 = 0 by field_simp [hn0]; ring] at h
  exact h.congr_fun fun _ => by ring

/-- `HasSum` form of the second central moment (eq. (4.2)). -/
theorem hasSum_baskakovMoment_two {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => ((k : ℝ) / (n : ℝ) - x) ^ 2 * baskakovBasis n k x)
      (psiWeight x / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := (((hasSum_sq_mul_baskakovBasis (n := n) hx).mul_left ((n : ℝ) ^ 2)⁻¹).sub
    ((hasSum_mul_baskakovBasis (n := n) hx).mul_left (2 * x / (n : ℝ)))).add
    ((hasSum_baskakovBasis hn hx).mul_left (x ^ 2))
  have hval : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2 + (n : ℝ) * x) -
      2 * x / (n : ℝ) * ((n : ℝ) * x) + x ^ 2 * 1 = psiWeight x / (n : ℝ) := by
    simp only [psiWeight_apply]; field_simp [hn0]; ring
  rw [hval] at h
  exact h.congr_fun fun _ => by field_simp [hn0]; ring

/-- `HasSum` form of the third central moment (eq. (4.2)). -/
theorem hasSum_baskakovMoment_three {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => ((k : ℝ) / (n : ℝ) - x) ^ 3 * baskakovBasis n k x)
      ((1 + 2 * x) * psiWeight x / (n : ℝ) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := ((((hasSum_cube_mul_baskakovBasis (n := n) hx).mul_left ((n : ℝ) ^ 3)⁻¹).sub
    ((hasSum_sq_mul_baskakovBasis (n := n) hx).mul_left (3 * x / (n : ℝ) ^ 2))).add
    ((hasSum_mul_baskakovBasis (n := n) hx).mul_left (3 * x ^ 2 / (n : ℝ)))).sub
    ((hasSum_baskakovBasis hn hx).mul_left (x ^ 3))
  have hval : ((n : ℝ) ^ 3)⁻¹ * ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * x ^ 3 +
        3 * ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2) + (n : ℝ) * x) -
      3 * x / (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2 + (n : ℝ) * x) +
      3 * x ^ 2 / (n : ℝ) * ((n : ℝ) * x) - x ^ 3 * 1 =
      (1 + 2 * x) * psiWeight x / (n : ℝ) ^ 2 := by
    simp only [psiWeight_apply]; field_simp [hn0]; ring
  rw [hval] at h
  exact h.congr_fun fun _ => by field_simp [hn0]; ring

/-- `HasSum` form of the fourth central moment. -/
theorem hasSum_baskakovMoment_four {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => ((k : ℝ) / (n : ℝ) - x) ^ 4 * baskakovBasis n k x)
      (3 * (psiWeight x) ^ 2 / (n : ℝ) ^ 2 +
        psiWeight x * (1 + 6 * psiWeight x) / (n : ℝ) ^ 3) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := (((((hasSum_pow4_mul_baskakovBasis (n := n) hx).mul_left ((n : ℝ) ^ 4)⁻¹).sub
    ((hasSum_cube_mul_baskakovBasis (n := n) hx).mul_left (4 * x / (n : ℝ) ^ 3))).add
    ((hasSum_sq_mul_baskakovBasis (n := n) hx).mul_left (6 * x ^ 2 / (n : ℝ) ^ 2))).sub
    ((hasSum_mul_baskakovBasis (n := n) hx).mul_left (4 * x ^ 3 / (n : ℝ)))).add
    ((hasSum_baskakovBasis hn hx).mul_left (x ^ 4))
  have hval : ((n : ℝ) ^ 4)⁻¹ *
        ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * x ^ 4 +
          6 * ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * x ^ 3) +
          7 * ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2) + (n : ℝ) * x) -
      4 * x / (n : ℝ) ^ 3 *
        ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * x ^ 3 +
          3 * ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2) + (n : ℝ) * x) +
      6 * x ^ 2 / (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2 + (n : ℝ) * x) -
      4 * x ^ 3 / (n : ℝ) * ((n : ℝ) * x) + x ^ 4 * 1 =
      3 * (psiWeight x) ^ 2 / (n : ℝ) ^ 2 +
        psiWeight x * (1 + 6 * psiWeight x) / (n : ℝ) ^ 3 := by
    simp only [psiWeight_apply]; field_simp [hn0]; ring
  rw [hval] at h
  exact h.congr_fun fun _ => by field_simp [hn0]; ring

/-- Zeroth central moment (eq. (4.2)): `\mu_{n,0}(x) = 1`. -/
theorem baskakovMoment_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    baskakovMoment n 0 x = 1 := by
  rw [baskakovMoment_def]
  simpa using tsum_baskakovBasis hn hx

/-- First central moment (eq. (4.2)): `\mu_{n,1}(x) = 0`. -/
theorem baskakovMoment_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    baskakovMoment n 1 x = 0 := by
  rw [baskakovMoment_def]
  simpa using (hasSum_baskakovMoment_one hn hx).tsum_eq

/-- Second central moment (eq. (4.2)): `\mu_{n,2}(x) = \psi(x) / n`. -/
theorem baskakovMoment_two {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    baskakovMoment n 2 x = psiWeight x / (n : ℝ) := by
  rw [baskakovMoment_def]
  exact (hasSum_baskakovMoment_two hn hx).tsum_eq

/-- Third central moment (eq. (4.2)): `\mu_{n,3}(x) = (1 + 2x) \psi(x) / n^2`. -/
theorem baskakovMoment_three {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    baskakovMoment n 3 x = (1 + 2 * x) * psiWeight x / (n : ℝ) ^ 2 := by
  rw [baskakovMoment_def]
  exact (hasSum_baskakovMoment_three hn hx).tsum_eq

/-- Fourth central moment: `\mu_{n,4}(x) = 3 \psi(x)^2 / n^2 + \psi(x)(1 + 6\psi(x)) / n^3`. -/
theorem baskakovMoment_four {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    baskakovMoment n 4 x =
      3 * (psiWeight x) ^ 2 / (n : ℝ) ^ 2 +
        psiWeight x * (1 + 6 * psiWeight x) / (n : ℝ) ^ 3 := by
  rw [baskakovMoment_def]
  exact (hasSum_baskakovMoment_four hn hx).tsum_eq

/-! ### Section 3: `baskakovT` Identities and Derivatives (Eqs. (4.3)–(4.5), (6.8)) -/

/-- Second line of eq. (4.3): expresses `T_{n,k}(x)` as a quadratic polynomial in `k/n - x`. -/
theorem baskakovT_eq_moment_form {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    baskakovT n k x =
      (n : ℝ) * (-1 - (1 + 2 * x) / psiWeight x * ((k : ℝ) / (n : ℝ) - x) +
        (n : ℝ) / psiWeight x * ((k : ℝ) / (n : ℝ) - x) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx0 : x ≠ 0 := hx.ne'
  have h1x : 1 + x ≠ 0 := by linarith
  simp only [baskakovT_apply, psiWeight_apply]
  field_simp [hn0, hx0, h1x]
  ring

/-- First derivative of `T_{n,k}` (eq. (4.4)). -/
theorem hasDerivAt_baskakovT {n k : ℕ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (baskakovT n k)
      (-((k : ℝ) * ((k : ℝ) - 1) / x ^ 2) +
        ((n : ℝ) + k) * ((n : ℝ) + k + 1) / (1 + x) ^ 2) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have h1x : 1 + x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y : ℝ => (1 + y) / y) (-(1 / x ^ 2)) x := by
    have hd := ((hasDerivAt_id' x).const_add 1).fun_div (hasDerivAt_id' x) hx0
    convert hd using 1
    field_simp [hx0]; ring
  have h2 : HasDerivAt (fun y : ℝ => y / (1 + y)) (1 / (1 + x) ^ 2) x := by
    have hd := (hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).const_add 1) h1x
    convert hd using 1
    field_simp [h1x]; ring
  have h := ((h1.const_mul ((k : ℝ) * ((k : ℝ) - 1))).fun_sub
    (hasDerivAt_const x (2 * (k : ℝ) * ((n : ℝ) + (k : ℝ))))).fun_add
    (h2.const_mul (((n : ℝ) + (k : ℝ)) * ((n : ℝ) + (k : ℝ) + 1)))
  convert h using 1
  · ext y; simp [baskakovT_apply]
  · ring

/-- Second derivative of `T_{n,k}` (eq. (4.5)). -/
theorem hasDerivAt_deriv_baskakovT {n k : ℕ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (baskakovT n k))
      (2 * (k : ℝ) * ((k : ℝ) - 1) / x ^ 3 -
        2 * ((n : ℝ) + k) * ((n : ℝ) + k + 1) / (1 + x) ^ 3) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have h1x : 1 + x ≠ 0 := by linarith
  have heq : deriv (baskakovT n k) =ᶠ[𝓝 x]
      fun y : ℝ => -((k : ℝ) * ((k : ℝ) - 1) / y ^ 2) +
        ((n : ℝ) + k) * ((n : ℝ) + k + 1) / (1 + y) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_baskakovT hy).deriv
  have h1 : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-2 / x ^ 3) x := by
    convert (hasDerivAt_pow 2 x).fun_inv (pow_ne_zero 2 hx0) using 1
    field_simp [hx0]; ring
  have h2 : HasDerivAt (fun y : ℝ => ((1 + y) ^ 2)⁻¹) (-2 / (1 + x) ^ 3) x := by
    have hpow : HasDerivAt (fun y : ℝ => (1 + y) ^ 2) (2 * (1 + x) ^ (2 - 1) * 1) x := by
      simpa using ((hasDerivAt_id x).const_add 1).fun_pow 2
    convert hpow.fun_inv (pow_ne_zero 2 h1x) using 1
    field_simp [h1x]; ring
  have h := (h1.const_mul (-((k : ℝ) * ((k : ℝ) - 1)))).fun_add
    (h2.const_mul (((n : ℝ) + (k : ℝ)) * ((n : ℝ) + (k : ℝ) + 1)))
  have h' : HasDerivAt
      (fun y : ℝ => -((k : ℝ) * ((k : ℝ) - 1) / y ^ 2) +
        ((n : ℝ) + k) * ((n : ℝ) + k + 1) / (1 + y) ^ 2)
      (2 * (k : ℝ) * ((k : ℝ) - 1) / x ^ 3 -
        2 * ((n : ℝ) + k) * ((n : ℝ) + k + 1) / (1 + x) ^ 3) x := by
    convert h using 1
    · ext y; ring
    · ring
  exact h'.congr_of_eventuallyEq heq

/-- Index shift identity for `T_{n,k}` (eq. (6.8)). -/
theorem baskakovT_eq_succ_add {n k : ℕ} {x : ℝ} (hx : 0 < x) :
    baskakovT n k x =
      baskakovT (n + 1) k x +
        2 * ((n : ℝ) + 1) / (1 + x) * ((k : ℝ) / ((n : ℝ) + 1) - x) := by
  have hx0 : x ≠ 0 := hx.ne'
  have h1x : 1 + x ≠ 0 := by linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [baskakovT_apply, Nat.cast_add, Nat.cast_one]
  field_simp [hx0, h1x, hn1]
  ring

/-- Second-derivative index shift identity for `T_{n,k}` (Section 6, part (i)). -/
theorem deriv2_baskakovT_eq_succ_add {n k : ℕ} {x : ℝ} (hx : 0 < x) :
    deriv (deriv (baskakovT n k)) x =
      deriv (deriv (baskakovT (n + 1) k)) x + 4 * ((n : ℝ) + k + 1) / (1 + x) ^ 3 := by
  rw [(hasDerivAt_deriv_baskakovT (n := n) (k := k) hx).deriv,
    (hasDerivAt_deriv_baskakovT (n := n + 1) (k := k) hx).deriv]
  push_cast
  ring

/-! ### Section 4: Derivatives of `baskakovBasis` and Propositions 4.1–4.2 -/

private theorem hasDerivAt_baskakovBasis_of_neg_one_lt {n k : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : -1 < x) :
    HasDerivAt (baskakovBasis n k)
      ((n : ℝ) *
        ((if k = 0 then 0 else baskakovBasis (n + 1) (k - 1) x) -
          baskakovBasis (n + 1) k x)) x := by
  have h1x : 1 + x ≠ 0 := by linarith
  have hpow : HasDerivAt (fun y : ℝ => y ^ k) ((k : ℝ) * x ^ (k - 1)) x := hasDerivAt_pow k x
  have hzpow : HasDerivAt (fun y : ℝ => (1 + y) ^ (-(n + k : ℤ)))
      ((-(n + k : ℤ) : ℝ) * (1 + x) ^ (-(n + k : ℤ) - 1)) x := by
    have hcomp := (hasDerivAt_zpow (-(n + k : ℤ)) (1 + x) (Or.inl h1x)).comp x
      ((hasDerivAt_id x).const_add 1)
    convert hcomp using 1
    · ext y; simp
    · push_cast; ring
  have hmul := (hpow.fun_mul hzpow).const_mul ((n + k - 1).choose k : ℝ)
  have hchoose2 : ((n + k : ℕ) : ℝ) * ((n + k - 1).choose k : ℝ) =
      (n : ℝ) * ((n + k).choose k : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsym1 : (m + k).choose k = (m + k).choose m := by rw [← Nat.choose_symm_add]
    have hsym2 : (m + 1 + k).choose k = (m + 1 + k).choose (m + 1) := by
      rw [show m + 1 + k = (m + 1) + k from rfl, ← Nat.choose_symm_add]
    have h := Nat.add_one_mul_choose_eq (m + k) m
    have hnat : (m + 1 + k) * (m + 1 + k - 1).choose k = (m + 1) * (m + 1 + k).choose k := by
      rw [show m + 1 + k - 1 = m + k by omega, hsym1, hsym2,
        show m + 1 + k = m + k + 1 by omega]
      linarith
    exact_mod_cast hnat
  have heq_fn : (fun y : ℝ => ((n + k - 1).choose k : ℝ) * (y ^ k * (1 + y) ^ (-(n + k : ℤ)))) =
      baskakovBasis n k := by
    ext y; simp [baskakovBasis_apply, mul_assoc]
  rw [heq_fn] at hmul
  convert hmul using 1
  have hsub2 : (n + 1) + k - 1 = n + k := by omega
  have hexp2 : -(n + k : ℤ) - 1 = -((n + 1 : ℕ) + (k : ℕ) : ℤ) := by push_cast; omega
  cases k with
  | zero =>
    simp only [ite_true, zero_sub, Nat.cast_zero, zero_mul, add_zero, baskakovBasis_apply, hsub2]
    rw [show (-(↑(n + 1) : ℤ)) = -(↑n : ℤ) - 1 by push_cast; omega]
    simp [Nat.choose_zero_right]
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, baskakovBasis_apply, hsub2]
    have hsub1 : (n + 1) + j - 1 = n + j := by omega
    have hsub0 : n + (j + 1) - 1 = n + j := by omega
    rw [hsub1, hsub0, hexp2]
    have hchoose1 : ((j + 1 : ℕ) : ℝ) * ((n + j).choose (j + 1) : ℝ) =
        (n : ℝ) * ((n + j).choose j : ℝ) := by
      have h := Nat.choose_succ_right_eq (n + j) j
      rw [Nat.add_sub_cancel] at h
      exact_mod_cast (mul_comm _ _).trans (h.trans (mul_comm _ _))
    have hexp1 : -((n : ℤ) + (j + 1 : ℕ)) = -((n + 1 : ℕ) + (j : ℕ) : ℤ) := by push_cast; omega
    rw [hexp1]
    push_cast at hchoose1 hchoose2 ⊢
    rw [show ((n + (j + 1) - 1 : ℕ) : ℕ) = n + j by omega] at hchoose2
    calc
      (n : ℝ) * (((n + j).choose j : ℝ) * x ^ j * (1 + x) ^ (-(↑n + 1 + ↑j : ℤ)) -
          ((n + (j + 1)).choose (j + 1) : ℝ) * x ^ (j + 1) *
            (1 + x) ^ (-(↑n + 1 + (↑j + 1) : ℤ)))
        = ((n : ℝ) * ((n + j).choose j : ℝ)) * x ^ j * (1 + x) ^ (-(↑n + 1 + ↑j : ℤ)) -
          ((n : ℝ) * ((n + (j + 1)).choose (j + 1) : ℝ)) * x ^ (j + 1) *
            (1 + x) ^ (-(↑n + 1 + (↑j + 1) : ℤ)) := by ring
      _ = (((j : ℝ) + 1) * ((n + j).choose (j + 1) : ℝ)) * x ^ j *
            (1 + x) ^ (-(↑n + 1 + ↑j : ℤ)) -
          (((n : ℝ) + ((j : ℝ) + 1)) * ((n + j).choose (j + 1) : ℝ)) * x ^ (j + 1) *
            (1 + x) ^ (-(↑n + 1 + (↑j + 1) : ℤ)) := by rw [← hchoose1, ← hchoose2]
      _ = ((n + j).choose (j + 1) : ℝ) *
          (((j : ℝ) + 1) * x ^ j * (1 + x) ^ (-(↑n + 1 + ↑j : ℤ)) +
            x ^ (j + 1) * (-((n : ℝ) + ((j : ℝ) + 1)) *
              (1 + x) ^ (-(↑n + 1 + (↑j + 1) : ℤ)))) := by ring

/-- First derivative of the Baskakov basis function `\mathcal{P}_{n,k}` for `1 ≤ n` and `0 ≤ x`. -/
theorem hasDerivAt_baskakovBasis {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (baskakovBasis n k)
      ((n : ℝ) *
        ((if k = 0 then 0 else baskakovBasis (n + 1) (k - 1) x) -
          baskakovBasis (n + 1) k x)) x :=
  hasDerivAt_baskakovBasis_of_neg_one_lt hn (by linarith)

/-- `deriv` form of the first derivative of `\mathcal{P}_{n,k}`. -/
theorem deriv_baskakovBasis {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    deriv (baskakovBasis n k) x =
      (n : ℝ) *
        ((if k = 0 then 0 else baskakovBasis (n + 1) (k - 1) x) -
          baskakovBasis (n + 1) k x) :=
  (hasDerivAt_baskakovBasis hn hx).deriv

/-- Second derivative of the Baskakov basis function `\mathcal{P}_{n,k}` for `1 ≤ n`, `0 ≤ x`. -/
theorem hasDerivAt_deriv_baskakovBasis {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (deriv (baskakovBasis n k))
      ((n : ℝ) * ((n : ℝ) + 1) *
        ((if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) -
          2 * (if k = 0 then 0 else baskakovBasis (n + 2) (k - 1) x) +
          baskakovBasis (n + 2) k x)) x := by
  have heq : deriv (baskakovBasis n k) =ᶠ[𝓝 x]
      fun y : ℝ => (n : ℝ) *
        ((if k = 0 then 0 else baskakovBasis (n + 1) (k - 1) y) -
          baskakovBasis (n + 1) k y) := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < x)] with y hy
    exact (hasDerivAt_baskakovBasis_of_neg_one_lt hn hy).deriv
  have hn1 : 1 ≤ n + 1 := by omega
  have hd2 := hasDerivAt_baskakovBasis (n := n + 1) (k := k) hn1 hx
  have hd : HasDerivAt
      (fun y : ℝ => (n : ℝ) *
        ((if k = 0 then 0 else baskakovBasis (n + 1) (k - 1) y) -
          baskakovBasis (n + 1) k y))
      ((n : ℝ) * ((n : ℝ) + 1) *
        ((if k < 2 then 0 else baskakovBasis (n + 2) (k - 2) x) -
          2 * (if k = 0 then 0 else baskakovBasis (n + 2) (k - 1) x) +
          baskakovBasis (n + 2) k x)) x := by
    cases k with
    | zero =>
      simp only [ite_true, Nat.zero_lt_two, zero_sub, mul_zero]
      convert (hd2.neg).const_mul (n : ℝ) using 1
      push_cast; ring
    | succ j =>
      have hd1 := hasDerivAt_baskakovBasis (n := n + 1) (k := j) hn1 hx
      have h := (hd1.sub hd2).const_mul (n : ℝ)
      cases j with
      | zero =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.lt_succ_self, ite_true]
        convert h using 1
        simp only [ite_true, zero_sub, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        push_cast; ring
      | succ m =>
        have hnotlt : ¬(m + 1 + 1 < 2) := by omega
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hnotlt]
        convert h using 1
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [show m + 1 + 1 - 2 = m by omega]
        push_cast; ring
  exact hd.congr_of_eventuallyEq heq

/-- Two-step shift relation for `\mathcal{P}_{n+2, k}(x)` in terms of `\mathcal{P}_{n, k}(x)`. -/
theorem baskakovBasis_add_two_eq {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    baskakovBasis (n + 2) k x =
      ((n : ℝ) + k) * ((n : ℝ) + k + 1) / ((n : ℝ) * ((n : ℝ) + 1) * (1 + x) ^ 2) *
        baskakovBasis n k x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1x : 1 + x ≠ 0 := by linarith
  have h1 := add_mul_baskakovBasis_eq (n := n) (k := k) hn hx
  have h2 := add_mul_baskakovBasis_eq (n := n + 1) (k := k) (by omega) hx
  push_cast at h1 h2
  have hcomb : ((n : ℝ) + k) * ((n : ℝ) + k + 1) * baskakovBasis n k x =
      (n : ℝ) * ((n : ℝ) + 1) * (1 + x) ^ 2 * baskakovBasis (n + 2) k x := by
    calc
      ((n : ℝ) + k) * ((n : ℝ) + k + 1) * baskakovBasis n k x
        = ((n : ℝ) + k + 1) * (((n : ℝ) + k) * baskakovBasis n k x) := by ring
      _ = ((n : ℝ) + k + 1) * ((n : ℝ) * (1 + x) * baskakovBasis (n + 1) k x) := by rw [h1]
      _ = (n : ℝ) * (1 + x) * (((n : ℝ) + 1 + k) * baskakovBasis (n + 1) k x) := by ring
      _ = (n : ℝ) * (1 + x) * (((n : ℝ) + 1) * (1 + x) * baskakovBasis (n + 2) k x) := by rw [h2]
      _ = (n : ℝ) * ((n : ℝ) + 1) * (1 + x) ^ 2 * baskakovBasis (n + 2) k x := by ring
  field_simp [hn0, hn1, h1x]
  linarith

/-- Two-step diagonal shift relation for `\mathcal{P}_{n+2, m}(x)` in terms of
`\mathcal{P}_{n, m+2}(x)`. -/
theorem baskakovBasis_add_two_sub_two_eq {n m : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    baskakovBasis (n + 2) m x =
      ((m : ℝ) + 2) * ((m : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1) * x ^ 2) *
        baskakovBasis n (m + 2) x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hx0 : x ≠ 0 := hx.ne'
  have h1 := mul_baskakovBasis_eq (n := n) (k := m + 1) (x := x)
  have h2 := mul_baskakovBasis_eq (n := n + 1) (k := m) (x := x)
  push_cast at h1 h2
  have hcomb : ((m : ℝ) + 2) * ((m : ℝ) + 1) * baskakovBasis n (m + 2) x =
      (n : ℝ) * ((n : ℝ) + 1) * x ^ 2 * baskakovBasis (n + 2) m x := by
    calc
      ((m : ℝ) + 2) * ((m : ℝ) + 1) * baskakovBasis n (m + 2) x
        = ((m : ℝ) + 1) * (((m : ℝ) + 1 + 1) * baskakovBasis n (m + 1 + 1) x) := by ring
      _ = ((m : ℝ) + 1) * ((n : ℝ) * x * baskakovBasis (n + 1) (m + 1) x) := by rw [h1]
      _ = (n : ℝ) * x * (((m : ℝ) + 1) * baskakovBasis (n + 1) (m + 1) x) := by ring
      _ = (n : ℝ) * x * (((n : ℝ) + 1) * x * baskakovBasis (n + 2) m x) := by rw [h2]
      _ = (n : ℝ) * ((n : ℝ) + 1) * x ^ 2 * baskakovBasis (n + 2) m x := by ring
  field_simp [hn0, hn1, hx0]
  linarith

/-- Proposition 4.1(a) (eq. (4.6)):
`\widetilde{\mathcal{D}} \mathcal{P}_{n,k}(x) = T_{n,k}(x) \mathcal{P}_{n,k}(x)`. -/
theorem wcD_baskakovBasis_eq {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    wcD (baskakovBasis n k) x = baskakovT n k x * baskakovBasis n k x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · cases k with
    | zero => simp [wcD_apply, psiWeight_apply, baskakovT_apply]
    | succ j => simp [wcD_apply, psiWeight_apply]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hx0 : x ≠ 0 := hxpos.ne'
    have h1x : 1 + x ≠ 0 := by linarith
    rw [wcD_apply, (hasDerivAt_deriv_baskakovBasis hn hx).deriv]
    have hP2k := baskakovBasis_add_two_eq (n := n) (k := k) hn hx
    cases k with
    | zero =>
      simp only [Nat.zero_lt_two, ite_true, zero_sub, mul_zero, Nat.cast_zero,
        add_zero, baskakovT_apply, psiWeight_apply]
      rw [hP2k]
      field_simp [hn0, hn1, h1x]
      ring
    | succ j =>
      have hP2km1 : baskakovBasis (n + 2) j x =
          ((j : ℝ) + 1) * ((n : ℝ) + j + 1) / ((n : ℝ) * ((n : ℝ) + 1) * x * (1 + x)) *
            baskakovBasis n (j + 1) x := by
        have h1 := mul_baskakovBasis_eq (n := n) (k := j) (x := x)
        have h2 := add_mul_baskakovBasis_eq (n := n + 1) (k := j) (by omega) hx
        push_cast at h1 h2
        have hcomb : ((j : ℝ) + 1) * ((n : ℝ) + j + 1) * baskakovBasis n (j + 1) x =
            (n : ℝ) * ((n : ℝ) + 1) * x * (1 + x) * baskakovBasis (n + 2) j x := by
          calc
            ((j : ℝ) + 1) * ((n : ℝ) + j + 1) * baskakovBasis n (j + 1) x
              = ((n : ℝ) + 1 + j) * (((j : ℝ) + 1) * baskakovBasis n (j + 1) x) := by ring
            _ = ((n : ℝ) + 1 + j) * ((n : ℝ) * x * baskakovBasis (n + 1) j x) := by rw [h1]
            _ = (n : ℝ) * x * (((n : ℝ) + 1 + j) * baskakovBasis (n + 1) j x) := by ring
            _ = (n : ℝ) * x * (((n : ℝ) + 1) * (1 + x) * baskakovBasis (n + 2) j x) := by rw [h2]
            _ = (n : ℝ) * ((n : ℝ) + 1) * x * (1 + x) * baskakovBasis (n + 2) j x := by ring
        field_simp [hn0, hn1, hx0, h1x]
        linarith
      cases j with
      | zero =>
        simp only [Nat.lt_succ_self, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
          baskakovT_apply, psiWeight_apply]
        rw [hP2k, hP2km1]
        push_cast
        field_simp [hn0, hn1, hx0, h1x]
        ring
      | succ m =>
        have hnotlt : ¬(m + 1 + 1 < 2) := by omega
        have hP2km2 := baskakovBasis_add_two_sub_two_eq (n := n) (m := m) hn hxpos
        simp only [hnotlt, ite_false, Nat.succ_ne_zero, Nat.add_sub_cancel,
          baskakovT_apply, psiWeight_apply]
        rw [show m + 1 + 1 - 2 = m by omega, hP2k, hP2km1, hP2km2]
        push_cast
        field_simp [hn0, hn1, hx0, h1x]
        ring

/-- Explicit formula for the modified Baskakov basis:
`\widetilde{\mathcal{P}}_{n,k}(x) = (1 - n^{-1} T_{n,k}(x)) \mathcal{P}_{n,k}(x)`. -/
theorem modBaskakovBasis_eq {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    modBaskakovBasis n k x = (1 - (n : ℝ)⁻¹ * baskakovT n k x) * baskakovBasis n k x := by
  rw [modBaskakovBasis_apply, wcD_baskakovBasis_eq hn hx]
  ring

/-- `HasSum` form of Proposition 4.1(b) (`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:576-594`) on
`0 < x`. See `baskakovPhi_ne_at_zero` for the failure at `x = 0`. -/
theorem hasSum_baskakovPhi {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (α - (n : ℝ)⁻¹ * baskakovT n k x) ^ 2 * baskakovBasis n k x)
      (α ^ 2 + 2 + 2 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpsi : psiWeight x ≠ 0 := by rw [psiWeight_apply]; positivity
  have h0 := (hasSum_baskakovBasis hn hx.le).mul_left ((α + 1) ^ 2)
  have h1 := (hasSum_baskakovMoment_one hn hx.le).mul_left
    (2 * (α + 1) * ((1 + 2 * x) / psiWeight x))
  have h2 := (hasSum_baskakovMoment_two hn hx.le).mul_left
    (((1 + 2 * x) / psiWeight x) ^ 2 - 2 * (α + 1) * ((n : ℝ) / psiWeight x))
  have h3 := (hasSum_baskakovMoment_three hn hx.le).mul_left
    (-(2 * ((1 + 2 * x) / psiWeight x) * ((n : ℝ) / psiWeight x)))
  have h4 := (hasSum_baskakovMoment_four hn hx.le).mul_left (((n : ℝ) / psiWeight x) ^ 2)
  have hsum := (((h0.add h1).add h2).add h3).add h4
  have hval : (α + 1) ^ 2 * 1 +
      2 * (α + 1) * ((1 + 2 * x) / psiWeight x) * 0 +
      (((1 + 2 * x) / psiWeight x) ^ 2 - 2 * (α + 1) * ((n : ℝ) / psiWeight x)) *
        (psiWeight x / (n : ℝ)) +
      -(2 * ((1 + 2 * x) / psiWeight x) * ((n : ℝ) / psiWeight x)) *
        ((1 + 2 * x) * psiWeight x / (n : ℝ) ^ 2) +
      ((n : ℝ) / psiWeight x) ^ 2 *
        (3 * (psiWeight x) ^ 2 / (n : ℝ) ^ 2 +
          psiWeight x * (1 + 6 * psiWeight x) / (n : ℝ) ^ 3) =
      α ^ 2 + 2 + 2 / (n : ℝ) := by
    have hpsi_def : psiWeight x = x * (1 + x) := psiWeight_apply x
    field_simp [hn0, hpsi]
    rw [hpsi_def]
    ring
  rw [hval] at hsum
  refine hsum.congr_fun fun k => ?_
  rw [baskakovT_eq_moment_form hn hx]
  field_simp [hn0, hpsi]
  ring

/-- Proposition 4.1(b) (`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:576-594`):
`\Phi_n(\alpha) = \alpha^2 + 2 + 2/n` for `1 ≤ n` and `x > 0`. -/
theorem baskakovPhi_eq {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    baskakovPhi n α x = α ^ 2 + 2 + 2 / (n : ℝ) := by
  rw [baskakovPhi_def]
  exact (hasSum_baskakovPhi hn α hx).tsum_eq

/-- At `x = 0`, `\mathcal{P}_{n,k}(0) = \delta_{k,0}` and `T_{n,0}(0) = 0`, so
`\Phi_n(\alpha)(0) = \alpha^2`. -/
theorem baskakovPhi_at_zero (n : ℕ) (α : ℝ) :
    baskakovPhi n α 0 = α ^ 2 := by
  rw [baskakovPhi_def, tsum_eq_single 0]
  · simp [baskakovT_apply]
  · intro k hk
    simp [hk]

/-- Counterexample to the literal `x ∈ [0, ∞)` domain stated in Proposition 4.1(b)
(`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:576-594`): at `x = 0`,
`\Phi_n(\alpha)(0) = \alpha^2 ≠ \alpha^2 + 2 + 2/n` for all `n ≥ 1` and `α : ℝ`. -/
theorem baskakovPhi_ne_at_zero {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    baskakovPhi n α 0 ≠ α ^ 2 + 2 + 2 / (n : ℝ) := by
  rw [baskakovPhi_at_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  linarith [div_pos (zero_lt_two' ℝ) hn_pos]

/-- Negation of the literal `0 ≤ x` statement of Proposition 4.1(b)
(`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:576-594`) for every `n ≥ 1` and `α : ℝ`. -/
theorem not_forall_nonneg_baskakovPhi_eq {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    ¬ ∀ x : ℝ, 0 ≤ x → baskakovPhi n α x = α ^ 2 + 2 + 2 / (n : ℝ) :=
  fun h => baskakovPhi_ne_at_zero hn α (h 0 le_rfl)

/-- Right-hand limit of `\Phi_n(\alpha)(x)` as `x → 0^+` equals `\alpha^2 + 2 + 2/n`. -/
theorem tendsto_baskakovPhi_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    Tendsto (baskakovPhi n α) (𝓝[>] (0 : ℝ)) (𝓝 (α ^ 2 + 2 + 2 / (n : ℝ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (baskakovPhi_eq hn α hx).symm

/-- `HasSum` form of Proposition 4.2. -/
theorem hasSum_baskakovT_mul_sub {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => baskakovT n k x * ((k : ℝ) / (n : ℝ) - x) * baskakovBasis n k x) 0 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · have hzero : (fun k : ℕ => baskakovT n k 0 * ((k : ℝ) / (n : ℝ) - 0) * baskakovBasis n k 0) =
        fun _ => (0 : ℝ) := by
      ext k
      cases k with
      | zero => simp
      | succ j => simp
    rw [hzero]
    exact hasSum_zero
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpsi : psiWeight x ≠ 0 := by rw [psiWeight_apply]; positivity
    have h1 := (hasSum_baskakovMoment_one hn hxpos.le).mul_left (-(n : ℝ))
    have h2 := (hasSum_baskakovMoment_two hn hxpos.le).mul_left
      (-((n : ℝ) * (1 + 2 * x) / psiWeight x))
    have h3 := (hasSum_baskakovMoment_three hn hxpos.le).mul_left ((n : ℝ) ^ 2 / psiWeight x)
    have hsum := (h1.add h2).add h3
    have hval : -(n : ℝ) * 0 + -((n : ℝ) * (1 + 2 * x) / psiWeight x) * (psiWeight x / (n : ℝ)) +
        (n : ℝ) ^ 2 / psiWeight x * ((1 + 2 * x) * psiWeight x / (n : ℝ) ^ 2) = 0 := by
      field_simp [hn0, hpsi]
      ring
    rw [hval] at hsum
    refine hsum.congr_fun fun k => ?_
    rw [baskakovT_eq_moment_form hn hxpos]
    field_simp [hn0, hpsi]
    ring

/-- Proposition 4.2: `\sum_{k=0}^\infty T_{n,k}(x) (k/n - x) \mathcal{P}_{n,k}(x) = 0`. -/
theorem tsum_baskakovT_mul_sub_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ∑' k : ℕ, baskakovT n k x * ((k : ℝ) / (n : ℝ) - x) * baskakovBasis n k x = 0 :=
  (hasSum_baskakovT_mul_sub hn hx).tsum_eq

end

end Papers.arxiv_2506_14392
