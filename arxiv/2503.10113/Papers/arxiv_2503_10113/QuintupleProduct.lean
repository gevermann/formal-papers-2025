module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivashankar C., HemanthKumar B., D. S.
   Gireesh, "On 2-color partitions where one of the color is multiples of $5^k$",
   arXiv:2503.10113, https://arxiv.org/abs/2503.10113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10113.Definitions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Watson's Quintuple Product Specialization at $q = X^5$

Formalizes the finite-support Jacobi-sum identities and Watson's quintuple product specializations
at $q = X^5$, $x = -X^r$ ($r \in \{1, 2\}$) over $\mathbb{Z}$, used to establish Ramanujan's
$5$-dissection of Euler's product $f_1$ (`\eqref{c19}`).

## Main declarations

* `quintuple_product_five_one_int`: Watson's quintuple product identity at $q = X^5$, $x = -X$.
* `quintuple_product_five_two_int`: Watson's quintuple product identity at $q = X^5$, $x = -X^2$.

## Source correspondence

Supports Section 4 (`\eqref{c19}`) of `main.tex`
(`arXiv:2503.10113`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_10113

open PowerSeries
open scoped PowerSeries.WithPiTopology

private lemma two_mul_tri_pos (z : ℤ) : 2 * (z * (z + 1) / 2) = z * (z + 1) := by
  rcases Int.even_or_odd z with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [show (c + c) * (c + c + 1) = 2 * (c * (2 * c + 1)) by ring]; omega
  · rw [show (2 * c + 1) * (2 * c + 1 + 1) = 2 * ((2 * c + 1) * (c + 1)) by ring]; omega

private lemma two_mul_tri_neg (z : ℤ) : 2 * (z * (z - 1) / 2) = z * (z - 1) := by
  rcases Int.even_or_odd z with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [show (c + c) * (c + c - 1) = 2 * (c * (2 * c - 1)) by ring]; omega
  · rw [show (2 * c + 1) * (2 * c + 1 - 1) = 2 * ((2 * c + 1) * c) by ring]; omega

private lemma tri_pos_nonneg (z : ℤ) : 0 ≤ z * (z + 1) / 2 := by
  refine Int.ediv_nonneg ?_ (by decide)
  cases lt_or_ge z 0 with
  | inl h => exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  | inr h => exact mul_nonneg h (by linarith)

private lemma tri_neg_nonneg (z : ℤ) : 0 ≤ z * (z - 1) / 2 := by
  refine Int.ediv_nonneg ?_ (by decide)
  cases le_or_gt z 0 with
  | inl h => exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
  | inr h => exact mul_nonneg (by linarith) (by linarith)

lemma coeff_jacobiTerm_X_pow (R : Type*) [CommRing R] (sa sb : R) (a b d : ℕ) (k : ℤ) :
    coeff d (QAnalogue.jacobiTerm (C sa * (X : R⟦X⟧) ^ a) (C sb * (X : R⟦X⟧) ^ b) k) =
      if (d : ℤ) = (a : ℤ) * (k * (k + 1) / 2) + (b : ℤ) * (k * (k - 1) / 2) then
        sa ^ (k * (k + 1) / 2).toNat * sb ^ (k * (k - 1) / 2).toNat
      else 0 := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, mul_pow, mul_pow,
      ← map_pow C, ← map_pow C,
      ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← map_mul C, ← pow_add, coeff_C_mul, coeff_X_pow]
    have h1 : ((n : ℤ) * ((n : ℤ) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
      push_cast; omega
    have h2 : ((n : ℤ) * ((n : ℤ) - 1) / 2) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
      cases n with
      | zero => rfl
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have h2a := two_mul_tri_neg ((m : ℤ) + 1)
        have h2b : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
          rw [mul_comm (m + 1) m]
          exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
        have h2c : (2 : ℤ) * (((m + 1) * m / 2 : ℕ) : ℤ) = ((m : ℤ) + 1) * (m : ℤ) := by
          exact_mod_cast h2b
        push_cast; linarith
    rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
    norm_cast
    split_ifs with h1' <;> simp_all
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, mul_pow, mul_pow, ← map_pow C, ← map_pow C,
      ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← map_mul C, ← pow_add, coeff_C_mul, coeff_X_pow]
    have h1 : ((Int.negSucc n) * ((Int.negSucc n) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
      have h2a := two_mul_tri_pos (Int.negSucc n)
      have h2b : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have h2c : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) =
          (Int.negSucc n) * ((Int.negSucc n) + 1) := by
        rw [Int.negSucc_eq]
        have h2b' : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
          exact_mod_cast h2b
        linarith
      linarith
    have h2 : ((Int.negSucc n) * ((Int.negSucc n) - 1) / 2) =
        (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) := by
      have h2a := two_mul_tri_neg (Int.negSucc n)
      have h2b : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
      have h2c : (2 : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) =
          (Int.negSucc n) * ((Int.negSucc n) - 1) := by
        rw [Int.negSucc_eq]
        have h2b' : (2 : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) =
            ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
          exact_mod_cast h2b
        linarith
      linarith
    rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
    norm_cast
    split_ifs with h1' <;> simp_all

lemma neg_one_pow_jacobi_exp (R : Type*) [Ring R] (k : ℤ) :
    (-1 : R) ^ (k * (k + 1) / 2).toNat * (-1 : R) ^ (k * (k - 1) / 2).toNat =
      ((Int.negOnePow k : ℤ) : R) := by
  have h1 : 0 ≤ k * (k + 1) / 2 := tri_pos_nonneg k
  have h2 : 0 ≤ k * (k - 1) / 2 := tri_neg_nonneg k
  have hsum : ((k * (k + 1) / 2).toNat + (k * (k - 1) / 2).toNat : ℤ) = k * k := by
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    have hk1 := two_mul_tri_pos k
    have hk2 := two_mul_tri_neg k
    have h2eq : 2 * (k * (k + 1) / 2 + k * (k - 1) / 2) = 2 * (k * k) := by
      linear_combination hk1 + hk2
    linarith
  rw [← pow_add]
  have hnat' : (k * (k + 1) / 2).toNat + (k * (k - 1) / 2).toNat = k.natAbs * k.natAbs := by
    exact_mod_cast (by rw [hsum, ← Int.natAbs_mul_self, Nat.cast_mul] :
      ((k * (k + 1) / 2).toNat + (k * (k - 1) / 2).toNat : ℤ) =
        ((k.natAbs * k.natAbs : ℕ) : ℤ))
  rw [hnat']
  rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have hev : Even ((c + c).natAbs * (c + c).natAbs) := by
      rw [← two_mul, Int.natAbs_mul]
      exact Even.mul_right (Even.mul_right ⟨1, rfl⟩ _) _
    rw [hev.neg_one_pow, Int.negOnePow_add, Int.units_mul_self, Units.val_one, Int.cast_one]
  · have hodd : Odd ((2 * c + 1).natAbs * (2 * c + 1).natAbs) := by
      refine Odd.mul ?_ ?_ <;> exact Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow, Int.negOnePow_add, show (2 : ℤ) * c = c + c by ring,
      Int.negOnePow_add, Int.units_mul_self, one_mul,
      Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

lemma coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (sa sb : R) {a b n d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hnd : n ≤ d) :
    coeff n (∑' k : ℤ, QAnalogue.jacobiTerm (C sa * (X : R⟦X⟧) ^ a) (C sb * (X : R⟦X⟧) ^ b) k) =
      ∑ k ∈ Finset.Icc (-(d : ℤ)) d,
        if (n : ℤ) = (a : ℤ) * (k * (k + 1) / 2) + (b : ℤ) * (k * (k - 1) / 2) then
          sa ^ (k * (k + 1) / 2).toNat * sb ^ (k * (k - 1) / 2).toNat
        else 0 := by
  have ha0 : constantCoeff (C sa * (X : R⟦X⟧) ^ a) = 0 := by simp [zero_pow (by omega : a ≠ 0)]
  have hb0 : constantCoeff (C sb * (X : R⟦X⟧) ^ b) = 0 := by simp [zero_pow (by omega : b ≠ 0)]
  rw [coeff_tsum_jacobiTerm ha0 hb0, map_sum]
  have hterm : ∀ k ∈ Finset.Icc (-(n : ℤ)) n,
      coeff n (QAnalogue.jacobiTerm (C sa * (X : R⟦X⟧) ^ a) (C sb * (X : R⟦X⟧) ^ b) k) =
        if (n : ℤ) = (a : ℤ) * (k * (k + 1) / 2) + (b : ℤ) * (k * (k - 1) / 2) then
          sa ^ (k * (k + 1) / 2).toNat * sb ^ (k * (k - 1) / 2).toNat
        else 0 := fun k _ ↦ coeff_jacobiTerm_X_pow R sa sb a b n k
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have h1 : 0 ≤ k * (k + 1) / 2 := tri_pos_nonneg k
  have h2 : 0 ≤ k * (k - 1) / 2 := tri_neg_nonneg k
  have hkk : (n : ℤ) < k * k := by
    rcases hk with hlt | hgt <;> nlinarith
  have hexp : (n : ℤ) < (a : ℤ) * (k * (k + 1) / 2) + (b : ℤ) * (k * (k - 1) / 2) := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have hk1 := two_mul_tri_pos k
    have hk2 := two_mul_tri_neg k
    nlinarith
  simp [ne_of_lt hexp]

lemma sum_ite_bij {α β M : Type*} [AddCommMonoid M] {s : Finset α} {t : Finset β}
    {P : α → Prop} [DecidablePred P] {Q : β → Prop} [DecidablePred Q]
    {f : α → M} {g : β → M}
    (toFun : ∀ a ∈ s, P a → β)
    (invFun : ∀ b ∈ t, Q b → α)
    (to_mem : ∀ a (ha : a ∈ s) (hp : P a), toFun a ha hp ∈ t)
    (to_Q : ∀ a (ha : a ∈ s) (hp : P a), Q (toFun a ha hp))
    (inv_mem : ∀ b (hb : b ∈ t) (hq : Q b), invFun b hb hq ∈ s)
    (inv_P : ∀ b (hb : b ∈ t) (hq : Q b), P (invFun b hb hq))
    (left_inv : ∀ a (ha : a ∈ s) (hp : P a),
      invFun (toFun a ha hp) (to_mem a ha hp) (to_Q a ha hp) = a)
    (right_inv : ∀ b (hb : b ∈ t) (hq : Q b),
      toFun (invFun b hb hq) (inv_mem b hb hq) (inv_P b hb hq) = b)
    (val_eq : ∀ a (ha : a ∈ s) (hp : P a), f a = g (toFun a ha hp)) :
    (∑ a ∈ s, if P a then f a else 0) = ∑ b ∈ t, if Q b then g b else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun a ha ↦ toFun a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨to_mem _ _ _, to_Q _ _ _⟩)
    (fun a1 ha1 a2 ha2 h ↦ ?_)
    (fun b hb ↦ ⟨invFun b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2,
      Finset.mem_filter.mpr ⟨inv_mem _ _ _, inv_P _ _ _⟩, right_inv _ _ _⟩)
    (fun a ha ↦ val_eq _ _ _)
  have h1 := left_inv a1 (Finset.mem_filter.mp ha1).1 (Finset.mem_filter.mp ha1).2
  have h2 := left_inv a2 (Finset.mem_filter.mp ha2).1 (Finset.mem_filter.mp ha2).2
  rw [← h1, ← h2]; simp [h]

private lemma jacobi_prod_expand_pentagonal_coeff (a b c d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    coeff d (expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) *
      ((X : ℤ⟦X⟧) ^ c * ∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b) m)) =
    ∑ u ∈ Finset.Icc (-(d : ℤ)) d, ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
      if (d : ℤ) = 10 * (u * (u + 1) / 2 + 2 * (u * (u - 1) / 2)) +
          (c : ℤ) + ((a : ℤ) * (m * (m + 1) / 2) + (b : ℤ) * (m * (m - 1) / 2)) then
        (Int.negOnePow (u + m) : ℤ)
      else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (expand 10 (NeZero.ne 10) (pentagonalSeries ℤ)) *
      coeff j ((X : ℤ⟦X⟧) ^ c *
        ∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b) m))]
  have hp_eq : ∀ p ∈ Finset.range (d + 1),
      coeff p (expand 10 (NeZero.ne 10) (pentagonalSeries ℤ)) =
        ∑ u ∈ Finset.Icc (-(d : ℤ)) d,
          if (p : ℤ) = 10 * (u * (u + 1) / 2 + 2 * (u * (u - 1) / 2)) then
            (Int.negOnePow u : ℤ)
          else 0 := by
    intro p hp
    rw [Finset.mem_range] at hp
    by_cases h10 : 10 ∣ p
    · obtain ⟨q, rfl⟩ := h10
      rw [coeff_expand_mul]
      have hpent : ∀ u : ℤ, u * (u + 1) / 2 + 2 * (u * (u - 1) / 2) = (pentagonal u : ℤ) := by
        intro u
        have h1 := two_mul_tri_pos u
        have h2 := two_mul_tri_neg u
        have hp2 := two_mul_natCast_pentagonal u
        linarith
      by_cases hq : ∃ u : ℤ, q = pentagonal u
      · obtain ⟨u, rfl⟩ := hq
        rw [coeff_pentagonalSeries_pentagonal]
        have hu_mem : u ∈ Finset.Icc (-(d : ℤ)) d := by
          have hp2 := two_mul_natCast_pentagonal u
          have hsq : 0 ≤ u * u := mul_self_nonneg u
          have h1 : 0 ≤ u * (u + 1) := by
            have := two_mul_tri_pos u; have := tri_pos_nonneg u; linarith
          have h2 : 0 ≤ u * (u - 1) := by
            have := two_mul_tri_neg u; have := tri_neg_nonneg u; linarith
          rw [Finset.mem_Icc]
          constructor <;> linarith
        symm
        trans (if ((10 * pentagonal u : ℕ) : ℤ) =
            10 * (u * (u + 1) / 2 + 2 * (u * (u - 1) / 2)) then (Int.negOnePow u : ℤ) else 0)
        · refine Finset.sum_eq_single u (fun u' _ hne ↦ ?_) (fun hnot ↦ absurd hu_mem hnot)
          rw [ite_eq_right_iff]
          intro heq
          exfalso; apply hne
          rw [hpent] at heq
          have heq' : (pentagonal u : ℤ) = (pentagonal u' : ℤ) := by push_cast at heq; omega
          have hp_u := two_mul_natCast_pentagonal u
          have hp_u' := two_mul_natCast_pentagonal u'
          have hprod : (u - u') * (3 * (u + u') - 1) = 0 := by
            linear_combination -hp_u + hp_u' + 2 * heq'
          rcases mul_eq_zero.mp hprod with hsub | hlin
          · exact (sub_eq_zero.mp hsub).symm
          · omega
        · exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by rw [hpent]; push_cast; ring) hnot
      · rw [coeff_pentagonalSeries_eq_zero ℤ (by simpa [Set.mem_range, eq_comm] using hq)]
        symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [ite_eq_right_iff]; intro heq; exfalso; apply hq
        refine ⟨u, ?_⟩
        rw [hpent] at heq
        omega
    · rw [coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ h10]
      symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [ite_eq_right_iff]; intro h1
      exfalso; apply h10; refine ⟨(u * (u + 1) / 2 + 2 * (u * (u - 1) / 2)).toNat, ?_⟩; omega
  have hs_eq : ∀ p ∈ Finset.range (d + 1),
      coeff (d - p) ((X : ℤ⟦X⟧) ^ c *
        ∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b) m) =
        ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
          if ((d - p : ℕ) : ℤ) =
              (c : ℤ) + ((a : ℤ) * (m * (m + 1) / 2) + (b : ℤ) * (m * (m - 1) / 2)) then
            (Int.negOnePow m : ℤ)
          else 0 := by
    intro p hp
    rw [Finset.mem_range] at hp
    by_cases hcp : c ≤ d - p
    · rw [coeff_X_pow_mul']
      have hsub : d - p - c ≤ d := by omega
      have hrewrite : (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b) m) =
          ∑' m : ℤ,
            QAnalogue.jacobiTerm (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ a) (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ b) m := by
        congr 1; funext m; simp
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcp hnot,
        hrewrite, coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc ℤ (-1) (-1) ha hb hsub]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [neg_one_pow_jacobi_exp]
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    · rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h hcp]
      symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hm1 : 0 ≤ m * (m + 1) / 2 := tri_pos_nonneg m
      have hm2 : 0 ≤ m * (m - 1) / 2 := tri_neg_nonneg m
      have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
      have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
      rw [ite_eq_right_iff]; intro h1; exfalso; nlinarith
  calc ∑ p ∈ Finset.range (d + 1),
        coeff p (expand 10 (NeZero.ne 10) (pentagonalSeries ℤ)) *
          coeff (d - p) ((X : ℤ⟦X⟧) ^ c *
            ∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ a) (-(X : ℤ⟦X⟧) ^ b) m)
      = ∑ p ∈ Finset.range (d + 1),
          (∑ u ∈ Finset.Icc (-(d : ℤ)) d,
            if (p : ℤ) = 10 * (u * (u + 1) / 2 + 2 * (u * (u - 1) / 2)) then
              (Int.negOnePow u : ℤ) else 0) *
          (∑ m ∈ Finset.Icc (-(d : ℤ)) d,
            if ((d - p : ℕ) : ℤ) =
                (c : ℤ) + ((a : ℤ) * (m * (m + 1) / 2) + (b : ℤ) * (m * (m - 1) / 2)) then
              (Int.negOnePow m : ℤ)
            else 0) := by
          refine Finset.sum_congr rfl fun p hp ↦ by rw [hp_eq p hp, hs_eq p hp]
    _ = ∑ u ∈ Finset.Icc (-(d : ℤ)) d, ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
          ∑ p ∈ Finset.range (d + 1),
            if (p : ℤ) = 10 * (u * (u + 1) / 2 + 2 * (u * (u - 1) / 2)) ∧
               ((d - p : ℕ) : ℤ) =
                 (c : ℤ) + ((a : ℤ) * (m * (m + 1) / 2) + (b : ℤ) * (m * (m - 1) / 2)) then
              (Int.negOnePow (u + m) : ℤ)
            else 0 := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Int.negOnePow_add, Units.val_mul]
          split_ifs with h1 h2 h3 <;> simp_all
    _ = ∑ u ∈ Finset.Icc (-(d : ℤ)) d, ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
          if (d : ℤ) = 10 * (u * (u + 1) / 2 + 2 * (u * (u - 1) / 2)) +
              (c : ℤ) + ((a : ℤ) * (m * (m + 1) / 2) + (b : ℤ) * (m * (m - 1) / 2)) then
            (Int.negOnePow (u + m) : ℤ)
          else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          set E1 : ℤ := 10 * (u * (u + 1) / 2 + 2 * (u * (u - 1) / 2))
          set E2 : ℤ := (c : ℤ) + ((a : ℤ) * (m * (m + 1) / 2) + (b : ℤ) * (m * (m - 1) / 2))
          have hE1 : 0 ≤ E1 := by
            have := tri_pos_nonneg u; have := tri_neg_nonneg u; dsimp [E1]; nlinarith
          have hE2 : 0 ≤ E2 := by
            have := tri_pos_nonneg m; have := tri_neg_nonneg m
            have : (1 : ℤ) ≤ a := by exact_mod_cast ha
            have : (1 : ℤ) ≤ b := by exact_mod_cast hb
            dsimp [E2]; nlinarith
          split_ifs with hd
          · rw [Finset.sum_eq_single E1.toNat]
            · rw [ite_eq_left_iff]; intro hnot; exfalso; apply hnot
              refine ⟨Int.toNat_of_nonneg hE1, ?_⟩
              have : E1.toNat ≤ d := by omega
              omega
            · intro p hp hne
              rw [ite_eq_right_iff]; rintro ⟨hp1, _⟩; exfalso; apply hne; omega
            · intro hmem
              exfalso; apply hmem; rw [Finset.mem_range]; omega
          · refine Finset.sum_eq_zero fun p hp ↦ ?_
            rw [Finset.mem_range] at hp
            rw [ite_eq_right_iff]; rintro ⟨hp1, hp2⟩; exfalso; apply hd; omega

private lemma lhs_jacobi_prod_coeff (a1 b1 a2 b2 d : ℕ)
    (ha1 : 1 ≤ a1) (hb1 : 1 ≤ b1) (ha2 : 1 ≤ a2) (hb2 : 1 ≤ b2) :
    coeff d ((∑' k : ℤ, QAnalogue.jacobiTerm ((X : ℤ⟦X⟧) ^ a1) ((X : ℤ⟦X⟧) ^ b1) k) *
      (∑' j : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ a2) (-(X : ℤ⟦X⟧) ^ b2) j)) =
    ∑ k ∈ Finset.Icc (-(d : ℤ)) d, ∑ j ∈ Finset.Icc (-(d : ℤ)) d,
      if (d : ℤ) = ((a1 : ℤ) * (k * (k + 1) / 2) + (b1 : ℤ) * (k * (k - 1) / 2)) +
          ((a2 : ℤ) * (j * (j + 1) / 2) + (b2 : ℤ) * (j * (j - 1) / 2)) then
        (Int.negOnePow j : ℤ)
      else 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (∑' k : ℤ, QAnalogue.jacobiTerm ((X : ℤ⟦X⟧) ^ a1) ((X : ℤ⟦X⟧) ^ b1) k) *
      coeff j (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ a2) (-(X : ℤ⟦X⟧) ^ b2) m))]
  have h1 : ∀ p ∈ Finset.range (d + 1),
      coeff p (∑' k : ℤ, QAnalogue.jacobiTerm ((X : ℤ⟦X⟧) ^ a1) ((X : ℤ⟦X⟧) ^ b1) k) =
        ∑ k ∈ Finset.Icc (-(d : ℤ)) d,
          if (p : ℤ) = (a1 : ℤ) * (k * (k + 1) / 2) + (b1 : ℤ) * (k * (k - 1) / 2) then
            (1 : ℤ) else 0 := by
    intro p hp; rw [Finset.mem_range] at hp
    have hr : (∑' k : ℤ, QAnalogue.jacobiTerm ((X : ℤ⟦X⟧) ^ a1) ((X : ℤ⟦X⟧) ^ b1) k) =
        ∑' k : ℤ,
          QAnalogue.jacobiTerm (C (1 : ℤ) * (X : ℤ⟦X⟧) ^ a1) (C (1 : ℤ) * (X : ℤ⟦X⟧) ^ b1) k := by
      congr 1; funext k; simp
    rw [hr, coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc ℤ 1 1 ha1 hb1 (by omega : p ≤ d)]
    simp
  have h2 : ∀ p ∈ Finset.range (d + 1),
      coeff (d - p) (∑' j : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ a2) (-(X : ℤ⟦X⟧) ^ b2) j) =
        ∑ j ∈ Finset.Icc (-(d : ℤ)) d,
          if ((d - p : ℕ) : ℤ) = (a2 : ℤ) * (j * (j + 1) / 2) + (b2 : ℤ) * (j * (j - 1) / 2) then
            (Int.negOnePow j : ℤ)
          else 0 := by
    intro p hp; rw [Finset.mem_range] at hp
    have hr : (∑' j : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ a2) (-(X : ℤ⟦X⟧) ^ b2) j) =
        ∑' j : ℤ,
          QAnalogue.jacobiTerm (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ a2) (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ b2) j := by
      congr 1; funext j; simp
    rw [hr, coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc ℤ (-1) (-1) ha2 hb2 (by omega : d - p ≤ d)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_one_pow_jacobi_exp]
    split_ifs with h1' <;> rfl
  calc ∑ p ∈ Finset.range (d + 1),
        coeff p (∑' k : ℤ, QAnalogue.jacobiTerm ((X : ℤ⟦X⟧) ^ a1) ((X : ℤ⟦X⟧) ^ b1) k) *
          coeff (d - p) (∑' j : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ a2) (-(X : ℤ⟦X⟧) ^ b2) j)
      = ∑ p ∈ Finset.range (d + 1),
          (∑ k ∈ Finset.Icc (-(d : ℤ)) d,
            if (p : ℤ) = (a1 : ℤ) * (k * (k + 1) / 2) + (b1 : ℤ) * (k * (k - 1) / 2) then
              (1 : ℤ) else 0) *
          (∑ j ∈ Finset.Icc (-(d : ℤ)) d,
            if ((d - p : ℕ) : ℤ) = (a2 : ℤ) * (j * (j + 1) / 2) + (b2 : ℤ) * (j * (j - 1) / 2) then
              (Int.negOnePow j : ℤ)
            else 0) := by
          refine Finset.sum_congr rfl fun p hp ↦ by rw [h1 p hp, h2 p hp]
    _ = ∑ k ∈ Finset.Icc (-(d : ℤ)) d, ∑ j ∈ Finset.Icc (-(d : ℤ)) d,
          ∑ p ∈ Finset.range (d + 1),
            if (p : ℤ) = (a1 : ℤ) * (k * (k + 1) / 2) + (b1 : ℤ) * (k * (k - 1) / 2) ∧
               ((d - p : ℕ) : ℤ) = (a2 : ℤ) * (j * (j + 1) / 2) + (b2 : ℤ) * (j * (j - 1) / 2) then
              (Int.negOnePow j : ℤ)
            else 0 := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs with h1 h2 h3 <;> simp_all
    _ = ∑ k ∈ Finset.Icc (-(d : ℤ)) d, ∑ j ∈ Finset.Icc (-(d : ℤ)) d,
          if (d : ℤ) = ((a1 : ℤ) * (k * (k + 1) / 2) + (b1 : ℤ) * (k * (k - 1) / 2)) +
              ((a2 : ℤ) * (j * (j + 1) / 2) + (b2 : ℤ) * (j * (j - 1) / 2)) then
            (Int.negOnePow j : ℤ)
          else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          set E1 : ℤ := (a1 : ℤ) * (k * (k + 1) / 2) + (b1 : ℤ) * (k * (k - 1) / 2)
          set E2 : ℤ := (a2 : ℤ) * (j * (j + 1) / 2) + (b2 : ℤ) * (j * (j - 1) / 2)
          have hE1 : 0 ≤ E1 := by
            have := tri_pos_nonneg k; have := tri_neg_nonneg k
            have : (1 : ℤ) ≤ a1 := by exact_mod_cast ha1
            have : (1 : ℤ) ≤ b1 := by exact_mod_cast hb1
            dsimp [E1]; nlinarith
          have hE2 : 0 ≤ E2 := by
            have := tri_pos_nonneg j; have := tri_neg_nonneg j
            have : (1 : ℤ) ≤ a2 := by exact_mod_cast ha2
            have : (1 : ℤ) ≤ b2 := by exact_mod_cast hb2
            dsimp [E2]; nlinarith
          split_ifs with hd
          · rw [Finset.sum_eq_single E1.toNat]
            · rw [ite_eq_left_iff]; intro hnot; exfalso; apply hnot
              refine ⟨Int.toNat_of_nonneg hE1, ?_⟩
              have : E1.toNat ≤ d := by omega
              omega
            · intro p hp hne
              rw [ite_eq_right_iff]; rintro ⟨hp1, _⟩; exfalso; apply hne; omega
            · intro hmem
              exfalso; apply hmem; rw [Finset.mem_range]; omega
          · refine Finset.sum_eq_zero fun p hp ↦ ?_
            rw [Finset.mem_range] at hp
            rw [ite_eq_right_iff]; rintro ⟨hp1, hp2⟩; exfalso; apply hd; omega

private def term0Inv (x : ℤ × ℤ) : ℤ × ℤ :=
  let m := (x.1 + 2 * x.2 + 1) / 3
  (2 * x.2 - m + 1, 2 * m - x.2 - 1)

private lemma term0Inv_invol {x : ℤ × ℤ} (hmod : (x.1 + 2 * x.2 + 1) % 3 = 0) :
    term0Inv (term0Inv x) = x := by
  dsimp [term0Inv]
  set m := (x.1 + 2 * x.2 + 1) / 3
  have hm3 : x.1 + 2 * x.2 + 1 = 3 * m := by omega
  have hm' : ((2 * x.2 - m + 1) + 2 * (2 * m - x.2 - 1) + 1) / 3 = m := by
    rw [show (2 * x.2 - m + 1) + 2 * (2 * m - x.2 - 1) + 1 = 3 * m by ring]; omega
  rw [hm']
  ext <;> dsimp <;> omega

private lemma two_mul_tri_quad (a b c e k j : ℤ) :
    2 * ((a * (k * (k + 1) / 2) + b * (k * (k - 1) / 2)) +
      (c * (j * (j + 1) / 2) + e * (j * (j - 1) / 2))) =
    a * (k * (k + 1)) + b * (k * (k - 1)) +
      c * (j * (j + 1)) + e * (j * (j - 1)) := by
  have hk1 := two_mul_tri_pos k
  have hk2 := two_mul_tri_neg k
  have hj1 := two_mul_tri_pos j
  have hj2 := two_mul_tri_neg j
  linear_combination a * hk1 + b * hk2 + c * hj1 + e * hj2

private lemma two_mul_tri_quad_eq {a b c e k j a' b' c' e' u m δ : ℤ}
    (hpoly : a * (k * (k + 1)) + b * (k * (k - 1)) + c * (j * (j + 1)) + e * (j * (j - 1)) =
      a' * (u * (u + 1)) + b' * (u * (u - 1)) + c' * (m * (m + 1)) + e' * (m * (m - 1)) + 2 * δ) :
    (a * (k * (k + 1) / 2) + b * (k * (k - 1) / 2)) +
      (c * (j * (j + 1) / 2) + e * (j * (j - 1) / 2)) =
    (a' * (u * (u + 1) / 2) + b' * (u * (u - 1) / 2)) +
      (c' * (m * (m + 1) / 2) + e' * (m * (m - 1) / 2)) + δ := by
  have h1 := two_mul_tri_quad a b c e k j
  have h2 := two_mul_tri_quad a' b' c' e' u m
  omega

private lemma term0Inv_props {r d : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) {x : ℤ × ℤ}
    (hp : (x.1 + 2 * x.2 + 1) % 3 = 0 ∧
      (d : ℤ) = ((r : ℤ) * (x.1 * (x.1 + 1) / 2) + (5 - (r : ℤ)) * (x.1 * (x.1 - 1) / 2)) +
          ((5 + 2 * (r : ℤ)) * (x.2 * (x.2 + 1) / 2) + (5 - 2 * (r : ℤ)) * (x.2 * (x.2 - 1) / 2))) :
    term0Inv x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d ∧
    ((term0Inv x).1 + 2 * (term0Inv x).2 + 1) % 3 = 0 ∧
    (d : ℤ) = ((r : ℤ) * ((term0Inv x).1 * ((term0Inv x).1 + 1) / 2) +
        (5 - (r : ℤ)) * ((term0Inv x).1 * ((term0Inv x).1 - 1) / 2)) +
      ((5 + 2 * (r : ℤ)) * ((term0Inv x).2 * ((term0Inv x).2 + 1) / 2) +
        (5 - 2 * (r : ℤ)) * ((term0Inv x).2 * ((term0Inv x).2 - 1) / 2)) := by
  rcases hp with ⟨hmod, hd⟩
  dsimp [term0Inv]
  set m := (x.1 + 2 * x.2 + 1) / 3
  set u := x.2 - m
  have hkm : x.1 = m - 2 * u - 1 := by omega
  have hjm : x.2 = m + u := by omega
  have hquad := two_mul_tri_quad (r : ℤ) (5 - (r : ℤ)) (5 + 2 * (r : ℤ)) (5 - 2 * (r : ℤ)) x.1 x.2
  have hpoly : (r : ℤ) * (x.1 * (x.1 + 1)) + (5 - (r : ℤ)) * (x.1 * (x.1 - 1)) +
      (5 + 2 * (r : ℤ)) * (x.2 * (x.2 + 1)) + (5 - 2 * (r : ℤ)) * (x.2 * (x.2 - 1)) =
      30 * u * u + 30 * u + 15 * m * m + (6 * (r : ℤ) - 15) * m + (10 - 2 * (r : ℤ)) := by
    rw [hkm, hjm]; ring
  have hid : 2 * (d : ℤ) =
      30 * u * u + 30 * u + 15 * m * m + (6 * (r : ℤ) - 15) * m + (10 - 2 * (r : ℤ)) := by
    rw [hd, hquad, hpoly]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hu_pos : 0 ≤ u * (u + 1) := by
      have := two_mul_tri_pos u; have := tri_pos_nonneg u; linarith
    have hu_neg : 0 ≤ u * (u - 1) := by
      have := two_mul_tri_neg u; have := tri_neg_nonneg u; linarith
    have hu1_pos : 0 ≤ (u + 1) * (u + 2) := by
      have := two_mul_tri_pos (u + 1); have := tri_pos_nonneg (u + 1); linarith
    have hm_pos : 0 ≤ m * (m + 1) := by
      have := two_mul_tri_pos m; have := tri_pos_nonneg m; linarith
    have hm_neg : 0 ≤ m * (m - 1) := by
      have := two_mul_tri_neg m; have := tri_neg_nonneg m; linarith
    have hsq1 : 0 ≤ u * u := mul_self_nonneg u
    have hsq2 : 0 ≤ m * m := mul_self_nonneg m
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;>
      · norm_num at hid
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [show (2 * x.2 - m + 1) + 2 * (2 * m - x.2 - 1) + 1 = 3 * m by ring]
    omega
  · obtain ⟨k', hk'⟩ : ∃ k', k' = 2 * x.2 - m + 1 := ⟨_, rfl⟩
    obtain ⟨j', hj'⟩ : ∃ j', j' = 2 * m - x.2 - 1 := ⟨_, rfl⟩
    rw [← hk', ← hj']
    have hk'1 := two_mul_tri_pos k'
    have hk'2 := two_mul_tri_neg k'
    have hj'1 := two_mul_tri_pos j'
    have hj'2 := two_mul_tri_neg j'
    have hpoly' : (r : ℤ) * (k' * (k' + 1)) + (5 - (r : ℤ)) * (k' * (k' - 1)) +
        (5 + 2 * (r : ℤ)) * (j' * (j' + 1)) + (5 - 2 * (r : ℤ)) * (j' * (j' - 1)) =
        30 * u * u + 30 * u + 15 * m * m + (6 * (r : ℤ) - 15) * m + (10 - 2 * (r : ℤ)) := by
      rw [hk', hj']; dsimp [u]; ring
    have h2eq : 2 * ((r : ℤ) * (k' * (k' + 1) / 2) + (5 - (r : ℤ)) * (k' * (k' - 1) / 2) +
        ((5 + 2 * (r : ℤ)) * (j' * (j' + 1) / 2) + (5 - 2 * (r : ℤ)) * (j' * (j' - 1) / 2))) =
        2 * (d : ℤ) := by
      rw [hid]
      linear_combination (r : ℤ) * hk'1 + (5 - (r : ℤ)) * hk'2 +
        (5 + 2 * (r : ℤ)) * hj'1 + (5 - 2 * (r : ℤ)) * hj'2 + hpoly'
    omega

private lemma quintuple_term0_eq_zero {r d : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    (∑ x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      if (x.1 + 2 * x.2 + 1) % 3 = 0 ∧
          (d : ℤ) = ((r : ℤ) * (x.1 * (x.1 + 1) / 2) + (5 - (r : ℤ)) * (x.1 * (x.1 - 1) / 2)) +
              ((5 + 2 * (r : ℤ)) * (x.2 * (x.2 + 1) / 2) +
                (5 - 2 * (r : ℤ)) * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) = 0 := by
  set S := Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d
  have hinv :
      (∑ x ∈ S, if (x.1 + 2 * x.2 + 1) % 3 = 0 ∧
          (d : ℤ) = ((r : ℤ) * (x.1 * (x.1 + 1) / 2) + (5 - (r : ℤ)) * (x.1 * (x.1 - 1) / 2)) +
              ((5 + 2 * (r : ℤ)) * (x.2 * (x.2 + 1) / 2) +
                (5 - 2 * (r : ℤ)) * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) =
      ∑ x ∈ S, if (x.1 + 2 * x.2 + 1) % 3 = 0 ∧
          (d : ℤ) = ((r : ℤ) * (x.1 * (x.1 + 1) / 2) + (5 - (r : ℤ)) * (x.1 * (x.1 - 1) / 2)) +
              ((5 + 2 * (r : ℤ)) * (x.2 * (x.2 + 1) / 2) +
                (5 - 2 * (r : ℤ)) * (x.2 * (x.2 - 1) / 2)) then
        -(Int.negOnePow x.2 : ℤ) else 0 := by
    refine sum_ite_bij
      (toFun := fun x _ _ ↦ term0Inv x)
      (invFun := fun y _ _ ↦ term0Inv y)
      (to_mem := fun _ _ hp ↦ (term0Inv_props hr1 hr2 hp).1)
      (to_Q := fun _ _ hp ↦ (term0Inv_props hr1 hr2 hp).2)
      (inv_mem := fun _ _ hq ↦ (term0Inv_props hr1 hr2 hq).1)
      (inv_P := fun _ _ hq ↦ (term0Inv_props hr1 hr2 hq).2)
      (left_inv := fun _ _ hp ↦ term0Inv_invol hp.1)
      (right_inv := fun _ _ hq ↦ term0Inv_invol hq.1)
      (val_eq := fun x _ _ ↦ ?_)
    dsimp [term0Inv]
    set m := (x.1 + 2 * x.2 + 1) / 3
    rw [show 2 * m - x.2 - 1 = (m + m) + -(x.2 + 1) by ring,
      Int.negOnePow_add, Int.negOnePow_add, Int.units_mul_self, one_mul,
      Int.negOnePow_neg, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul]
    simp
  have hneg :
      (∑ x ∈ S, if (x.1 + 2 * x.2 + 1) % 3 = 0 ∧
          (d : ℤ) = ((r : ℤ) * (x.1 * (x.1 + 1) / 2) + (5 - (r : ℤ)) * (x.1 * (x.1 - 1) / 2)) +
              ((5 + 2 * (r : ℤ)) * (x.2 * (x.2 + 1) / 2) +
                (5 - 2 * (r : ℤ)) * (x.2 * (x.2 - 1) / 2)) then
        -(Int.negOnePow x.2 : ℤ) else 0) =
      -(∑ x ∈ S, if (x.1 + 2 * x.2 + 1) % 3 = 0 ∧
          (d : ℤ) = ((r : ℤ) * (x.1 * (x.1 + 1) / 2) + (5 - (r : ℤ)) * (x.1 * (x.1 - 1) / 2)) +
              ((5 + 2 * (r : ℤ)) * (x.2 * (x.2 + 1) / 2) +
                (5 - 2 * (r : ℤ)) * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  omega

private lemma quad_bound_u_pos (u : ℤ) :
    2 * u ≤ 30 * u * u + 10 * u ∧ -2 * u ≤ 30 * u * u + 10 * u := by
  have h1 : 0 ≤ u * (u + 1) := by have := two_mul_tri_pos u; have := tri_pos_nonneg u; linarith
  have h2 : 0 ≤ u * (u - 1) := by have := two_mul_tri_neg u; have := tri_neg_nonneg u; linarith
  have hsq : 0 ≤ u * u := mul_self_nonneg u
  constructor <;> linarith

private lemma quad_bound_u_neg (u : ℤ) :
    4 * u ≤ 30 * u * u - 10 * u ∧ -4 * u ≤ 30 * u * u - 10 * u ∧
    2 * u ≤ 30 * u * u - 10 * u ∧ -2 * u ≤ 30 * u * u - 10 * u := by
  have h1 : 0 ≤ u * (u + 1) := by have := two_mul_tri_pos u; have := tri_pos_nonneg u; linarith
  have h2 : 0 ≤ u * (u - 1) := by have := two_mul_tri_neg u; have := tri_neg_nonneg u; linarith
  have hsq : 0 ≤ u * u := mul_self_nonneg u
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma quad_bound_m1 (m : ℤ) :
    2 * m ≤ 15 * m * m + m ∧ -2 * m ≤ 15 * m * m + m ∧
    2 * m ≤ 15 * m * m - m ∧ -2 * m ≤ 15 * m * m - m := by
  have h1 : 0 ≤ m * (m + 1) := by have := two_mul_tri_pos m; have := tri_pos_nonneg m; linarith
  have h2 : 0 ≤ m * (m - 1) := by have := two_mul_tri_neg m; have := tri_neg_nonneg m; linarith
  have hsq : 0 ≤ m * m := mul_self_nonneg m
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma quad_bound_m2 (m : ℤ) :
    2 * m ≤ 15 * m * m + 7 * m ∧ -2 * m ≤ 15 * m * m + 7 * m ∧
    2 * m ≤ 15 * m * m - 7 * m ∧ -2 * m ≤ 15 * m * m - 7 * m := by
  have h1 : 0 ≤ m * (m + 1) := by have := two_mul_tri_pos m; have := tri_pos_nonneg m; linarith
  have h2 : 0 ≤ m * (m - 1) := by have := two_mul_tri_neg m; have := tri_neg_nonneg m; linarith
  have hsq : 0 ≤ m * m := mul_self_nonneg m
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma quad_bound_m11 (m : ℤ) :
    2 * m + 2 ≤ 15 * m * m + 11 * m + 2 ∧ -(2 * m + 2) ≤ 15 * m * m + 11 * m + 2 ∧
    2 * m ≤ 15 * m * m + 11 * m + 2 ∧ -2 * m ≤ 15 * m * m + 11 * m + 2 := by
  have h1 : 0 ≤ m * (m + 1) := by have := two_mul_tri_pos m; have := tri_pos_nonneg m; linarith
  have h2 : 0 ≤ m * (m - 1) := by have := two_mul_tri_neg m; have := tri_neg_nonneg m; linarith
  have hsq : 0 ≤ m * m := mul_self_nonneg m
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma sum_ite_bij_Icc_prod {d : ℕ}
    {P : ℤ × ℤ → Prop} {Q : ℤ → ℤ → Prop}
    {instP : DecidablePred P} {instQ : ∀ u m, Decidable (Q u m)}
    {f : ℤ × ℤ → ℤ} {g : ℤ → ℤ → ℤ}
    (toFun : ℤ × ℤ → ℤ × ℤ) (invFun : ℤ × ℤ → ℤ × ℤ)
    (to_mem : ∀ x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      P x → toFun x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d)
    (to_Q : ∀ x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      P x → Q (toFun x).1 (toFun x).2)
    (inv_mem : ∀ y ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      Q y.1 y.2 → invFun y ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d)
    (inv_P : ∀ y ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      Q y.1 y.2 → P (invFun y))
    (left_inv : ∀ x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      P x → invFun (toFun x) = x)
    (right_inv : ∀ y ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      Q y.1 y.2 → toFun (invFun y) = y)
    (val_eq : ∀ x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      P x → f x = g (toFun x).1 (toFun x).2) :
    (∑ x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      @ite _ (P x) (instP x) (f x) 0) =
      ∑ u ∈ Finset.Icc (-(d : ℤ)) d, ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
        @ite _ (Q u m) (instQ u m) (g u m) 0 := by
  rw [← Finset.sum_product']
  exact @sum_ite_bij _ _ _ _ _ _ P instP (fun y ↦ Q y.1 y.2) (fun y ↦ instQ y.1 y.2)
    f (fun y ↦ g y.1 y.2)
    (fun x _ _ ↦ toFun x) (fun y _ _ ↦ invFun y)
    to_mem to_Q inv_mem inv_P left_inv right_inv val_eq

private lemma quintuple_term1_eq {r d : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    (∑ x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      if (x.1 + 2 * x.2 + 1) % 3 = 1 ∧
          (d : ℤ) = ((r : ℤ) * (x.1 * (x.1 + 1) / 2) + (5 - (r : ℤ)) * (x.1 * (x.1 - 1) / 2)) +
              ((5 + 2 * (r : ℤ)) * (x.2 * (x.2 + 1) / 2) +
                (5 - 2 * (r : ℤ)) * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) =
    ∑ u ∈ Finset.Icc (-(d : ℤ)) d, ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
      if (d : ℤ) = 10 * (u * (u + 1) / 2 + 2 * (u * (u - 1) / 2)) +
          0 + ((5 + 3 * (r : ℤ)) * (m * (m + 1) / 2) +
            (10 - 3 * (r : ℤ)) * (m * (m - 1) / 2)) then
        (Int.negOnePow (u + m) : ℤ) else 0 := by
  refine sum_ite_bij_Icc_prod
    (fun x ↦ (-x.2 + (x.1 + 2 * x.2 + 1) / 3, (x.1 + 2 * x.2 + 1) / 3))
    (fun y ↦ (y.2 + 2 * y.1, y.2 - y.1))
    ?_ ?_ ?_ ?_ ?_ (fun y _ _ ↦ by ext <;> dsimp <;> omega) ?_
  · intro x _ hp
    rcases hp with ⟨hmod, hd⟩
    set m := (x.1 + 2 * x.2 + 1) / 3
    set u := x.2 - m
    have hkm : x.1 = m - 2 * u := by omega
    have hjm : x.2 = m + u := by omega
    have hquad := two_mul_tri_quad (r : ℤ) (5 - (r : ℤ)) (5 + 2 * (r : ℤ)) (5 - 2 * (r : ℤ)) x.1 x.2
    have hpoly : (r : ℤ) * (x.1 * (x.1 + 1)) + (5 - (r : ℤ)) * (x.1 * (x.1 - 1)) +
        (5 + 2 * (r : ℤ)) * (x.2 * (x.2 + 1)) + (5 - 2 * (r : ℤ)) * (x.2 * (x.2 - 1)) =
        30 * u * u + 10 * u + 15 * m * m + (6 * (r : ℤ) - 5) * m := by
      rw [hkm, hjm]; ring
    have hid : 2 * (d : ℤ) = 30 * u * u + 10 * u + 15 * m * m + (6 * (r : ℤ) - 5) * m := by
      rw [hd, hquad, hpoly]
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hbu := quad_bound_u_pos u
    have hbm1 := quad_bound_m1 m
    have hbm2 := quad_bound_m2 m
    dsimp only
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;>
      · norm_num at hid
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro x _ hp
    rcases hp with ⟨hmod, hd⟩
    set m := (x.1 + 2 * x.2 + 1) / 3
    set u := x.2 - m
    have hkm : x.1 = m - 2 * u := by omega
    have hjm : x.2 = m + u := by omega
    dsimp only
    rw [show -x.2 + m = -u by omega]
    rw [two_mul_tri_quad_eq (a' := 10) (b' := 20)
        (c' := 5 + 3 * (r : ℤ)) (e' := 10 - 3 * (r : ℤ)) (u := -u) (m := m) (δ := 0)
        (by rw [hkm, hjm]; ring)] at hd
    omega
  · intro y _ hq
    have hquad := two_mul_tri_quad 10 20 (5 + 3 * (r : ℤ)) (10 - 3 * (r : ℤ)) y.1 y.2
    have hid : 2 * (d : ℤ) =
        30 * y.1 * y.1 - 10 * y.1 + 15 * y.2 * y.2 + (6 * (r : ℤ) - 5) * y.2 := by
      have hq' : 2 * (d : ℤ) = 2 * ((10 * (y.1 * (y.1 + 1) / 2) + 20 * (y.1 * (y.1 - 1) / 2)) +
          ((5 + 3 * (r : ℤ)) * (y.2 * (y.2 + 1) / 2) +
            (10 - 3 * (r : ℤ)) * (y.2 * (y.2 - 1) / 2))) := by omega
      rw [hq', hquad]; ring
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hbu := quad_bound_u_neg y.1
    have hbm1 := quad_bound_m1 y.2
    have hbm2 := quad_bound_m2 y.2
    dsimp only
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl <;>
      · norm_num at hid
        refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro y _ hq
    constructor
    · omega
    · obtain ⟨k, hk_def⟩ : ∃ k, k = y.2 + 2 * y.1 := ⟨_, rfl⟩
      obtain ⟨j, hj_def⟩ : ∃ j, j = y.2 - y.1 := ⟨_, rfl⟩
      dsimp only
      rw [← hk_def, ← hj_def, two_mul_tri_quad_eq (a' := 10) (b' := 20)
        (c' := 5 + 3 * (r : ℤ)) (e' := 10 - 3 * (r : ℤ)) (u := y.1) (m := y.2) (δ := 0)
        (by rw [hk_def, hj_def]; ring)]
      omega
  · intro x _ hp
    rcases hp with ⟨hmod, _⟩
    ext <;> dsimp <;> omega
  · intro x _ _
    dsimp only
    set u := x.2 - (x.1 + 2 * x.2 + 1) / 3
    rw [show -x.2 + (x.1 + 2 * x.2 + 1) / 3 + (x.1 + 2 * x.2 + 1) / 3 = x.2 - (u + u) by omega,
      Int.negOnePow_sub, Int.negOnePow_add, Units.val_mul, Int.units_mul_self]
    simp

private lemma quintuple_term2_one_eq (d : ℕ) :
    (∑ x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      if (x.1 + 2 * x.2 + 1) % 3 = 2 ∧
          (d : ℤ) = (1 * (x.1 * (x.1 + 1) / 2) + 4 * (x.1 * (x.1 - 1) / 2)) +
              (7 * (x.2 * (x.2 + 1) / 2) + 3 * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) =
    ∑ u ∈ Finset.Icc (-(d : ℤ)) d, ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
      if (d : ℤ) = 10 * (u * (u + 1) / 2 + 2 * (u * (u - 1) / 2)) +
          1 + (13 * (m * (m + 1) / 2) + 2 * (m * (m - 1) / 2)) then
        (Int.negOnePow (u + m) : ℤ) else 0 := by
  refine sum_ite_bij_Icc_prod
    (fun x ↦ (x.2 - (x.1 + 2 * x.2 + 1) / 3, (x.1 + 2 * x.2 + 1) / 3))
    (fun y ↦ (y.2 + 1 - 2 * y.1, y.2 + y.1))
    ?_ ?_ ?_ ?_ ?_ (fun y _ _ ↦ by ext <;> dsimp <;> omega)
    (fun x _ _ ↦ by
      dsimp only
      have hsum : x.2 - (x.1 + 2 * x.2 + 1) / 3 + (x.1 + 2 * x.2 + 1) / 3 = x.2 := by omega
      rw [hsum])
  · intro x _ hp
    rcases hp with ⟨hmod, hd⟩
    set m := (x.1 + 2 * x.2 + 1) / 3
    set u := x.2 - m
    have hkm : x.1 = m + 1 - 2 * u := by omega
    have hjm : x.2 = m + u := by omega
    have hquad := two_mul_tri_quad 1 4 7 3 x.1 x.2
    have hpoly : 1 * (x.1 * (x.1 + 1)) + 4 * (x.1 * (x.1 - 1)) +
        7 * (x.2 * (x.2 + 1)) + 3 * (x.2 * (x.2 - 1)) =
        30 * u * u - 10 * u + 15 * m * m + 11 * m + 2 := by rw [hkm, hjm]; ring
    have hid : 2 * (d : ℤ) = 30 * u * u - 10 * u + 15 * m * m + 11 * m + 2 := by
      rw [hd, hquad, hpoly]
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hbu := quad_bound_u_neg u
    have hbm := quad_bound_m11 m
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro x _ hp
    rcases hp with ⟨hmod, hd⟩
    set m := (x.1 + 2 * x.2 + 1) / 3
    set u := x.2 - m
    have hkm : x.1 = m + 1 - 2 * u := by omega
    have hjm : x.2 = m + u := by omega
    dsimp only
    rw [two_mul_tri_quad_eq (a' := 10) (b' := 20)
        (c' := 13) (e' := 2) (u := u) (m := m) (δ := 1)
        (by rw [hkm, hjm]; ring)] at hd
    omega
  · intro y _ hq
    have hquad := two_mul_tri_quad 10 20 13 2 y.1 y.2
    have hid : 2 * (d : ℤ) = 30 * y.1 * y.1 - 10 * y.1 + 15 * y.2 * y.2 + 11 * y.2 + 2 := by
      have hq' : 2 * (d : ℤ) = 2 * ((10 * (y.1 * (y.1 + 1) / 2) + 20 * (y.1 * (y.1 - 1) / 2)) +
          (13 * (y.2 * (y.2 + 1) / 2) + 2 * (y.2 * (y.2 - 1) / 2))) + 2 := by omega
      rw [hq', hquad]; ring
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hbu := quad_bound_u_neg y.1
    have hbm := quad_bound_m11 y.2
    have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    dsimp only
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro y _ hq
    constructor
    · omega
    · obtain ⟨k, hk_def⟩ : ∃ k, k = y.2 + 1 - 2 * y.1 := ⟨_, rfl⟩
      obtain ⟨j, hj_def⟩ : ∃ j, j = y.2 + y.1 := ⟨_, rfl⟩
      dsimp only
      rw [← hk_def, ← hj_def, two_mul_tri_quad_eq (a' := 10) (b' := 20)
        (c' := 13) (e' := 2) (u := y.1) (m := y.2) (δ := 1)
        (by rw [hk_def, hj_def]; ring)]
      omega
  · intro x _ hp
    rcases hp with ⟨hmod, _⟩
    ext <;> dsimp <;> omega

private lemma quintuple_term2_two_eq (d : ℕ) :
    (∑ x ∈ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d,
      if (x.1 + 2 * x.2 + 1) % 3 = 2 ∧
          (d : ℤ) = (2 * (x.1 * (x.1 + 1) / 2) + 3 * (x.1 * (x.1 - 1) / 2)) +
              (9 * (x.2 * (x.2 + 1) / 2) + 1 * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) =
    -(∑ u ∈ Finset.Icc (-(d : ℤ)) d, ∑ m ∈ Finset.Icc (-(d : ℤ)) d,
      if (d : ℤ) = 10 * (u * (u + 1) / 2 + 2 * (u * (u - 1) / 2)) +
          1 + (1 * (m * (m + 1) / 2) + 14 * (m * (m - 1) / 2)) then
        (Int.negOnePow (u + m) : ℤ) else 0) := by
  simp_rw [← Finset.sum_neg_distrib, neg_ite, neg_zero]
  refine sum_ite_bij_Icc_prod
    (fun x ↦ (x.2 - (x.1 + 2 * x.2 + 1) / 3, (x.1 + 2 * x.2 + 1) / 3 + 1))
    (fun y ↦ (y.2 - 2 * y.1, y.2 - 1 + y.1))
    ?_ ?_ ?_ ?_ ?_
    (fun y _ _ ↦ by
      dsimp only
      have h3y : y.2 - 2 * y.1 + 2 * (y.2 - 1 + y.1) + 1 = 3 * y.2 - 1 := by ring
      rw [h3y]
      ext <;> dsimp <;> omega) ?_
  · intro x _ hp
    rcases hp with ⟨hmod, hd⟩
    set m := (x.1 + 2 * x.2 + 1) / 3
    set u := x.2 - m
    have hkm : x.1 = m + 1 - 2 * u := by omega
    have hjm : x.2 = m + u := by omega
    have hquad := two_mul_tri_quad 2 3 9 1 x.1 x.2
    have hid : 2 * (2 * (x.1 * (x.1 + 1) / 2) + 3 * (x.1 * (x.1 - 1) / 2) +
        (9 * (x.2 * (x.2 + 1) / 2) + 1 * (x.2 * (x.2 - 1) / 2))) =
        30 * u * u - 10 * u + 15 * (m + 1) * (m + 1) - 13 * (m + 1) + 2 := by
      rw [hquad, hkm, hjm]; ring
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1),
        sq_nonneg (m + 1), sq_nonneg m, sq_nonneg (m + 2)]
  · intro x _ hp
    rcases hp with ⟨hmod, hd⟩
    set m := (x.1 + 2 * x.2 + 1) / 3
    set u := x.2 - m
    set m' := m + 1
    have hkm : x.1 = m' - 2 * u := by omega
    have hjm : x.2 = m' - 1 + u := by omega
    dsimp only
    rw [two_mul_tri_quad_eq (a' := 10) (b' := 20)
        (c' := 1) (e' := 14) (u := u) (m := m') (δ := 1)
        (by rw [hkm, hjm]; ring)] at hd
    omega
  · intro y _ hq
    have hquad := two_mul_tri_quad 10 20 1 14 y.1 y.2
    have hid : 2 * (10 * (y.1 * (y.1 + 1) / 2 + 2 * (y.1 * (y.1 - 1) / 2)) +
        1 + (1 * (y.2 * (y.2 + 1) / 2) + 14 * (y.2 * (y.2 - 1) / 2))) =
        30 * y.1 * y.1 - 10 * y.1 + 15 * y.2 * y.2 - 13 * y.2 + 2 := by
      rw [show 2 * (10 * (y.1 * (y.1 + 1) / 2 + 2 * (y.1 * (y.1 - 1) / 2)) +
          1 + (1 * (y.2 * (y.2 + 1) / 2) + 14 * (y.2 * (y.2 - 1) / 2))) =
          2 * ((10 * (y.1 * (y.1 + 1) / 2) + 20 * (y.1 * (y.1 - 1) / 2)) +
            (1 * (y.2 * (y.2 + 1) / 2) + 14 * (y.2 * (y.2 - 1) / 2))) + 2 by ring, hquad]
      ring
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      nlinarith [sq_nonneg y.1, sq_nonneg (y.1 - 1), sq_nonneg (y.1 + 1),
        sq_nonneg y.2, sq_nonneg (y.2 - 1), sq_nonneg (y.2 + 1)]
  · intro y _ hq
    dsimp only
    constructor
    · rw [show y.2 - 2 * y.1 + 2 * (y.2 - 1 + y.1) + 1 = 3 * y.2 - 1 by ring]; omega
    · obtain ⟨k, hk_def⟩ : ∃ k, k = y.2 - 2 * y.1 := ⟨_, rfl⟩
      obtain ⟨j, hj_def⟩ : ∃ j, j = y.2 - 1 + y.1 := ⟨_, rfl⟩
      rw [← hk_def, ← hj_def, two_mul_tri_quad_eq (a' := 10) (b' := 20)
        (c' := 1) (e' := 14) (u := y.1) (m := y.2) (δ := 1)
        (by rw [hk_def, hj_def]; ring)]
      omega
  · intro x _ hp
    rcases hp with ⟨hmod, _⟩
    ext <;> dsimp <;> omega
  · intro x _ _
    dsimp only
    rw [show x.2 - (x.1 + 2 * x.2 + 1) / 3 + ((x.1 + 2 * x.2 + 1) / 3 + 1) = x.2 + 1 by omega,
      Int.negOnePow_add, Int.negOnePow_one, Units.val_mul]
    simp

/-- Euler's pentagonal number theorem as a bilateral Jacobi theta sum over $\mathbb{Z}$. -/
theorem pentagonalSeries_eq_tsum_jacobiTerm_int :
    pentagonalSeries ℤ =
      ∑' k : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧)) (-(X : ℤ⟦X⟧) ^ 2) k := by
  ext d
  have hrewrite : (∑' k : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧)) (-(X : ℤ⟦X⟧) ^ 2) k) =
      ∑' k : ℤ,
        QAnalogue.jacobiTerm (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 1) (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 2) k := by
    congr 1; funext k; simp
  rw [hrewrite,
    coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc ℤ (-1) (-1) (by omega) (by omega) (le_refl d)]
  simp_rw [neg_one_pow_jacobi_exp, Nat.cast_one, Nat.cast_ofNat, one_mul]
  have hpent : ∀ u : ℤ, u * (u + 1) / 2 + 2 * (u * (u - 1) / 2) = (pentagonal u : ℤ) := by
    intro u
    have h1 := two_mul_tri_pos u
    have h2 := two_mul_tri_neg u
    have hp2 := two_mul_natCast_pentagonal u
    linarith
  by_cases hd : ∃ u : ℤ, d = pentagonal u
  · obtain ⟨u, rfl⟩ := hd
    rw [coeff_pentagonalSeries_pentagonal]
    have hu_mem : u ∈ Finset.Icc (-((pentagonal u : ℕ) : ℤ)) (pentagonal u) := by
      have hp2 := two_mul_natCast_pentagonal u
      have hsq : 0 ≤ u * u := mul_self_nonneg u
      have h1 : 0 ≤ u * (u + 1) := by
        have := two_mul_tri_pos u; have := tri_pos_nonneg u; linarith
      have h2 : 0 ≤ u * (u - 1) := by
        have := two_mul_tri_neg u; have := tri_neg_nonneg u; linarith
      rw [Finset.mem_Icc]
      constructor <;> linarith
    symm
    trans (if ((pentagonal u : ℕ) : ℤ) = u * (u + 1) / 2 + 2 * (u * (u - 1) / 2) then
        (Int.negOnePow u : ℤ) else 0)
    · refine Finset.sum_eq_single u (fun u' _ hne ↦ ?_) (fun hnot ↦ absurd hu_mem hnot)
      rw [ite_eq_right_iff]; intro heq; exfalso; apply hne
      rw [hpent] at heq
      have hp_u := two_mul_natCast_pentagonal u
      have hp_u' := two_mul_natCast_pentagonal u'
      have hprod : (u - u') * (3 * (u + u') - 1) = 0 := by
        linear_combination -hp_u + hp_u' + 2 * heq
      rcases mul_eq_zero.mp hprod with hsub | hlin
      · exact (sub_eq_zero.mp hsub).symm
      · omega
    · exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hpent u).symm hnot
  · rw [coeff_pentagonalSeries_eq_zero ℤ (by simpa [Set.mem_range, eq_comm] using hd)]
    symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [ite_eq_right_iff]; intro heq; exfalso; apply hd
    refine ⟨u, ?_⟩
    rw [hpent] at heq
    exact Int.ofNat.inj heq

/-- Watson's quintuple product identity specialized at $q = X^5$ and $x = -X$ ($r = 1$)
over $\mathbb{Z}$. -/
theorem quintuple_product_five_one_int :
    expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) *
      ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
       (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4))) *
       (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7))) *
       (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3)))) =
    (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 8) (-(X : ℤ⟦X⟧) ^ 7) m) +
    (X : ℤ⟦X⟧) *
      (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 13) (-(X : ℤ⟦X⟧) ^ 2) m) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hjtp1 := jacobi_triple_product (R := ℤ) (a := (X : ℤ⟦X⟧) ^ 1)
    (b := (X : ℤ⟦X⟧) ^ 4) (by simp) (by simp [zero_pow (by decide : 4 ≠ 0)])
  have hjtp2 := jacobi_triple_product (R := ℤ) (a := -(X : ℤ⟦X⟧) ^ 7)
    (b := -(X : ℤ⟦X⟧) ^ 3) (by simp [zero_pow (by decide : 7 ≠ 0)])
    (by simp [zero_pow (by decide : 3 ≠ 0)])
  have hab1 : (X : ℤ⟦X⟧) ^ 1 * (X : ℤ⟦X⟧) ^ 4 = (X : ℤ⟦X⟧) ^ 5 := by ring
  have hab2 : (-(X : ℤ⟦X⟧) ^ 7) * (-(X : ℤ⟦X⟧) ^ 3) = (X : ℤ⟦X⟧) ^ 10 := by ring
  rw [hab1] at hjtp1; rw [hab2] at hjtp2
  have hf5 : expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) =
      ∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 5) ^ (n + 1)) := by
    rw [expand_pentagonalSeries_eq_tprod]; congr 1; funext n; rw [← pow_mul]
  have hf10 : expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) =
      ∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 10) ^ (n + 1)) := by
    rw [expand_pentagonalSeries_eq_tprod]; congr 1; funext n; rw [← pow_mul]
  have hp_lhs :
      expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) *
        (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) *
          ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
           (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4))) *
           (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7))) *
           (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3))))) =
      (∑' k : ℤ, QAnalogue.jacobiTerm ((X : ℤ⟦X⟧) ^ 1) ((X : ℤ⟦X⟧) ^ 4) k) *
        (∑' j : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 7) (-(X : ℤ⟦X⟧) ^ 3) j) := by
    rw [← hjtp1, ← hjtp2, hf5, hf10]
    have e1 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 1 * ((X : ℤ⟦X⟧) ^ 5) ^ n)) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1)) := by
      congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 1 (5 * n)]
    have e2 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 5) ^ n)) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4)) := by
      congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 4 (5 * n)]
    have e3 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 7) * ((X : ℤ⟦X⟧) ^ 10) ^ n)) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7)) := by
      congr 1; funext n; rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add, add_comm 7 (10 * n)]
    have e4 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 3) * ((X : ℤ⟦X⟧) ^ 10) ^ n)) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3)) := by
      congr 1; funext n; rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add, add_comm 3 (10 * n)]
    rw [e1, e2, e3, e4]; ring
  apply (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 10)).mul_left_cancel
  rw [hp_lhs, mul_add]
  ext d
  rw [map_add,
    show expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) *
      (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 8) (-(X : ℤ⟦X⟧) ^ 7) m) =
      expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) * ((X : ℤ⟦X⟧) ^ 0 *
        ∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 8) (-(X : ℤ⟦X⟧) ^ 7) m) by simp,
    show expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) * ((X : ℤ⟦X⟧) *
      ∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 13) (-(X : ℤ⟦X⟧) ^ 2) m) =
      expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) * ((X : ℤ⟦X⟧) ^ 1 *
        ∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 13) (-(X : ℤ⟦X⟧) ^ 2) m) by simp,
    jacobi_prod_expand_pentagonal_coeff 8 7 0 d (by omega) (by omega),
    jacobi_prod_expand_pentagonal_coeff 13 2 1 d (by omega) (by omega),
    lhs_jacobi_prod_coeff 1 4 7 3 d (by omega) (by omega) (by omega) (by omega)]
  set S := Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d
  have hlhs_part :
      (∑ k ∈ Finset.Icc (-(d : ℤ)) d, ∑ j ∈ Finset.Icc (-(d : ℤ)) d,
        if (d : ℤ) = (1 * (k * (k + 1) / 2) + 4 * (k * (k - 1) / 2)) +
            (7 * (j * (j + 1) / 2) + 3 * (j * (j - 1) / 2)) then
          (Int.negOnePow j : ℤ) else 0) =
      (∑ x ∈ S, if (x.1 + 2 * x.2 + 1) % 3 = 1 ∧
          (d : ℤ) = (1 * (x.1 * (x.1 + 1) / 2) + 4 * (x.1 * (x.1 - 1) / 2)) +
              (7 * (x.2 * (x.2 + 1) / 2) + 3 * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) +
      (∑ x ∈ S, if (x.1 + 2 * x.2 + 1) % 3 = 2 ∧
          (d : ℤ) = (1 * (x.1 * (x.1 + 1) / 2) + 4 * (x.1 * (x.1 - 1) / 2)) +
              (7 * (x.2 * (x.2 + 1) / 2) + 3 * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) +
      (∑ x ∈ S, if (x.1 + 2 * x.2 + 1) % 3 = 0 ∧
          (d : ℤ) = (1 * (x.1 * (x.1 + 1) / 2) + 4 * (x.1 * (x.1 - 1) / 2)) +
              (7 * (x.2 * (x.2 + 1) / 2) + 3 * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) := by
    rw [← Finset.sum_product']
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hm0 := Int.emod_nonneg (x.1 + 2 * x.2 + 1) (by decide : (3 : ℤ) ≠ 0)
    have hm3 := Int.emod_lt_of_pos (x.1 + 2 * x.2 + 1) (by decide : (0 : ℤ) < 3)
    set r0 := (x.1 + 2 * x.2 + 1) % 3
    interval_cases r0 <;> simp
  have hq1 := quintuple_term1_eq (r := 1) (d := d) (by omega) (by omega)
  have hq2 := quintuple_term2_one_eq d
  have hq0 := quintuple_term0_eq_zero (r := 1) (d := d) (by omega) (by omega)
  norm_num at hlhs_part hq1 hq2 hq0 ⊢
  rw [hlhs_part, hq1, hq2, hq0, add_zero]

/-- Watson's quintuple product identity specialized at $q = X^5$ and $x = -X^2$ ($r = 2$)
over $\mathbb{Z}$. -/
theorem quintuple_product_five_two_int :
    expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) *
      ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
       (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
       (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9))) *
       (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1)))) =
    (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 11) (-(X : ℤ⟦X⟧) ^ 4) m) -
    (X : ℤ⟦X⟧) *
      (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 1) (-(X : ℤ⟦X⟧) ^ 14) m) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hjtp1 := jacobi_triple_product (R := ℤ) (a := (X : ℤ⟦X⟧) ^ 2)
    (b := (X : ℤ⟦X⟧) ^ 3) (by simp [zero_pow (by decide : 2 ≠ 0)])
    (by simp [zero_pow (by decide : 3 ≠ 0)])
  have hjtp2 := jacobi_triple_product (R := ℤ) (a := -(X : ℤ⟦X⟧) ^ 9)
    (b := -(X : ℤ⟦X⟧) ^ 1) (by simp [zero_pow (by decide : 9 ≠ 0)])
    (by simp)
  have hab1 : (X : ℤ⟦X⟧) ^ 2 * (X : ℤ⟦X⟧) ^ 3 = (X : ℤ⟦X⟧) ^ 5 := by ring
  have hab2 : (-(X : ℤ⟦X⟧) ^ 9) * (-(X : ℤ⟦X⟧) ^ 1) = (X : ℤ⟦X⟧) ^ 10 := by ring
  rw [hab1] at hjtp1; rw [hab2] at hjtp2
  have hf5 : expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) =
      ∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 5) ^ (n + 1)) := by
    rw [expand_pentagonalSeries_eq_tprod]; congr 1; funext n; rw [← pow_mul]
  have hf10 : expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) =
      ∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 10) ^ (n + 1)) := by
    rw [expand_pentagonalSeries_eq_tprod]; congr 1; funext n; rw [← pow_mul]
  have hp_lhs :
      expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) *
        (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) *
          ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
           (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
           (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9))) *
           (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1))))) =
      (∑' k : ℤ, QAnalogue.jacobiTerm ((X : ℤ⟦X⟧) ^ 2) ((X : ℤ⟦X⟧) ^ 3) k) *
        (∑' j : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 9) (-(X : ℤ⟦X⟧) ^ 1) j) := by
    rw [← hjtp1, ← hjtp2, hf5, hf10]
    have e1 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 5) ^ n)) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2)) := by
      congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 2 (5 * n)]
    have e2 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 3 * ((X : ℤ⟦X⟧) ^ 5) ^ n)) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3)) := by
      congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 3 (5 * n)]
    have e3 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 9) * ((X : ℤ⟦X⟧) ^ 10) ^ n)) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9)) := by
      congr 1; funext n; rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add, add_comm 9 (10 * n)]
    have e4 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 1) * ((X : ℤ⟦X⟧) ^ 10) ^ n)) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1)) := by
      congr 1; funext n; rw [neg_mul, ← sub_eq_add_neg, ← pow_mul, ← pow_add, add_comm 1 (10 * n)]
    rw [e1, e2, e3, e4]; ring
  apply (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 10)).mul_left_cancel
  rw [hp_lhs, mul_sub]
  ext d
  rw [map_sub,
    show expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) *
      (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 11) (-(X : ℤ⟦X⟧) ^ 4) m) =
      expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) * ((X : ℤ⟦X⟧) ^ 0 *
        ∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 11) (-(X : ℤ⟦X⟧) ^ 4) m) by simp,
    show expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) * ((X : ℤ⟦X⟧) *
      ∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 1) (-(X : ℤ⟦X⟧) ^ 14) m) =
      expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) * ((X : ℤ⟦X⟧) ^ 1 *
        ∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 1) (-(X : ℤ⟦X⟧) ^ 14) m) by simp,
    jacobi_prod_expand_pentagonal_coeff 11 4 0 d (by omega) (by omega),
    jacobi_prod_expand_pentagonal_coeff 1 14 1 d (by omega) (by omega),
    lhs_jacobi_prod_coeff 2 3 9 1 d (by omega) (by omega) (by omega) (by omega)]
  set S := Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d
  have hlhs_part :
      (∑ k ∈ Finset.Icc (-(d : ℤ)) d, ∑ j ∈ Finset.Icc (-(d : ℤ)) d,
        if (d : ℤ) = (2 * (k * (k + 1) / 2) + 3 * (k * (k - 1) / 2)) +
            (9 * (j * (j + 1) / 2) + 1 * (j * (j - 1) / 2)) then
          (Int.negOnePow j : ℤ) else 0) =
      (∑ x ∈ S, if (x.1 + 2 * x.2 + 1) % 3 = 1 ∧
          (d : ℤ) = (2 * (x.1 * (x.1 + 1) / 2) + 3 * (x.1 * (x.1 - 1) / 2)) +
              (9 * (x.2 * (x.2 + 1) / 2) + 1 * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) +
      (∑ x ∈ S, if (x.1 + 2 * x.2 + 1) % 3 = 2 ∧
          (d : ℤ) = (2 * (x.1 * (x.1 + 1) / 2) + 3 * (x.1 * (x.1 - 1) / 2)) +
              (9 * (x.2 * (x.2 + 1) / 2) + 1 * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) +
      (∑ x ∈ S, if (x.1 + 2 * x.2 + 1) % 3 = 0 ∧
          (d : ℤ) = (2 * (x.1 * (x.1 + 1) / 2) + 3 * (x.1 * (x.1 - 1) / 2)) +
              (9 * (x.2 * (x.2 + 1) / 2) + 1 * (x.2 * (x.2 - 1) / 2)) then
        (Int.negOnePow x.2 : ℤ) else 0) := by
    rw [← Finset.sum_product']
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hm0 := Int.emod_nonneg (x.1 + 2 * x.2 + 1) (by decide : (3 : ℤ) ≠ 0)
    have hm3 := Int.emod_lt_of_pos (x.1 + 2 * x.2 + 1) (by decide : (0 : ℤ) < 3)
    set r0 := (x.1 + 2 * x.2 + 1) % 3
    interval_cases r0 <;> simp
  have hq1 := quintuple_term1_eq (r := 2) (d := d) (by omega) (by omega)
  have hq2 := quintuple_term2_two_eq d
  have hq0 := quintuple_term0_eq_zero (r := 2) (d := d) (by omega) (by omega)
  norm_num at hlhs_part hq1 hq2 hq0 ⊢
  rw [hlhs_part, hq1, hq2, hq0, add_zero, ← sub_eq_add_neg]

end Papers.arxiv_2503_10113
