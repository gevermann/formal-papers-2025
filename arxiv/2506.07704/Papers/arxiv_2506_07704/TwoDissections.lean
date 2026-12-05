module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed L. Nadji, Moussa Ahmia, "On the
   arithmetic properties of partitions into parts simultaneously $4$-regular and $9$-distinct",
   arXiv:2506.07704, https://arxiv.org/abs/2506.07704. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07704.ThetaSeries

/-!
# Lemma 2.1: $2$-Dissections of $f_3^2 / f_1^2$ and $f_3^3 / f_1$

Formalizes Lemma 2.1 (`\label{lemma1}`, equations `\eqref{lemma1.1}` and `\eqref{lemma1.2}`,
lines 148–156) of Nadji and Ahmia, *On the arithmetic properties of partitions into parts
simultaneously $4$-regular and $9$-distinct* (`arXiv:2506.07704`):
* `Papers.arxiv_2506_07704.eulerProd_three_cube_mul_inv_two_dissection` (`\eqref{lemma1.2}`):
  $f_3^3 / f_1 = \frac{f_4^3 f_6^2}{f_2^2 f_{12}} + q \frac{f_{12}^3}{f_4}$.
* `Papers.arxiv_2506_07704.eulerProd_three_sq_mul_inv_sq_two_dissection` (`\eqref{lemma1.1}`):
  $f_3^2 / f_1^2 = \frac{f_4^4 f_6 f_{12}^2}{f_2^5 f_8 f_{24}} +
  2 q \frac{f_4 f_6^2 f_8 f_{24}}{f_2^4 f_{12}}$.
-/

@[expose] public section

namespace Papers.arxiv_2506_07704

open Finset PowerSeries PowerSeries.WithPiTopology

section Lemma2_1

private lemma tprod_one_sub_X_pow_pow_succ_eq_eulerProd {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (k : ℕ) (hk : k ≠ 0) :
    (∏' n : ℕ, (1 - ((X : R⟦X⟧) ^ k) ^ (n + 1))) = eulerProd R k hk := by
  rw [eulerProd_eq_tprod k hk]
  refine tprod_congr fun n ↦ ?_
  rw [← pow_mul]

private lemma expand_expand_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) : expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f :=
  (expand_mul p hp q hq f).symm

private lemma rescale_expand {R : Type*} [CommRing R] (k : ℕ) (hk : k ≠ 0) (a : R)
    (f : R⟦X⟧) : rescale a (expand k hk f) = expand k hk (rescale (a ^ k) f) := by
  ext n
  by_cases h : k ∣ n
  · obtain ⟨m, rfl⟩ := h
    simp [coeff_rescale, coeff_expand_mul, pow_mul]
  · simp [coeff_rescale, coeff_expand_of_not_dvd k hk _ h]

private lemma rescale_neg_one_eulerProd_of_even {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0)
    (heven : Even k) : rescale (-1) (eulerProd R k hk) = eulerProd R k hk := by
  rw [eulerProd_def, rescale_expand k hk, heven.neg_one_pow, rescale_one, RingHom.id_apply]

private lemma tprod_three_one_five_eq_eulerProd :
    (let _ : TopologicalSpace ℤ := ⊥
     (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 1))) *
       (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 5))) *
       eulerProd ℤ 6 (NeZero.ne 6)) =
      eulerProd ℤ 1 (NeZero.ne 1) * eulerProd ℤ 6 (NeZero.ne 6) ^ 2 *
        Ring.inverse (eulerProd ℤ 2 (NeZero.ne 2) * eulerProd ℤ 3 (NeZero.ne 3)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  set f1 := eulerProd ℤ 1 (NeZero.ne 1)
  set f2 := eulerProd ℤ 2 (NeZero.ne 2)
  set f3 := eulerProd ℤ 3 (NeZero.ne 3)
  set f6 := eulerProd ℤ 6 (NeZero.ne 6)
  set P1 := ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 1))
  set P5 := ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 5))
  have hmod2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) * f2 = f1 := by
    simpa [f1, f2, eulerProd_def] using tprod_one_sub_odd_mul_expand_two (R := ℤ)
  have hmod2_3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) * f6 = f3 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hmod2
    rw [map_mul, expand_eulerProd_eq _ _ (NeZero.ne 6) rfl,
      expand_eulerProd_eq _ _ (NeZero.ne 3) rfl,
      expand_tprod (hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [sub_sub_cancel_left]
        refine dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) ?_)
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable] at h
    dsimp only [f3, f6]
    rw [← h]
    congr 1; refine tprod_congr fun n ↦ ?_
    rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
  have hodd_split : P1 * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) * P5 =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) := by
    have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
      (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * i + 1))
      (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
    rw [h]
    congr 1
    · congr 1
      · refine tprod_congr fun n ↦ ?_; congr 2; omega
      · refine tprod_congr fun n ↦ ?_; congr 2; omega
    · refine tprod_congr fun n ↦ ?_; congr 2; omega
  have hu23 : IsUnit (f2 * f3) := (isUnit_eulerProd ℤ 2 _).mul (isUnit_eulerProd ℤ 3 _)
  refine hu23.mul_right_cancel ?_
  calc P1 * P5 * f6 * (f2 * f3)
      = P1 * P5 * f6 * (f2 * ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) * f6)) := by
          rw [← hmod2_3]
    _ = ((P1 * (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) * P5) * f2) * f6 ^ 2 := by ring
    _ = f1 * f6 ^ 2 := by rw [hodd_split, hmod2]
    _ = f1 * f6 ^ 2 * Ring.inverse (f2 * f3) * (f2 * f3) := by
          rw [mul_assoc (f1 * f6 ^ 2), Ring.inverse_mul_cancel _ hu23, mul_one]

private lemma tprod_three_two_ten_eq_eulerProd :
    (let _ : TopologicalSpace ℤ := ⊥
     (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 2))) *
       (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (12 * n + 10))) *
       eulerProd ℤ 12 (NeZero.ne 12)) =
      eulerProd ℤ 2 (NeZero.ne 2) * eulerProd ℤ 12 (NeZero.ne 12) ^ 2 *
        Ring.inverse (eulerProd ℤ 4 (NeZero.ne 4) * eulerProd ℤ 6 (NeZero.ne 6)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h := congrArg (expand 2 (NeZero.ne 2)) tprod_three_one_five_eq_eulerProd
  dsimp only at h ⊢
  rw [map_mul, map_mul, map_mul, map_mul, map_pow,
    expand_eulerProd_eq _ _ (NeZero.ne 12) rfl,
    expand_eulerProd_eq _ _ (NeZero.ne 2) rfl,
    expand_ringInverse_of_isUnit (NeZero.ne 2)
      ((isUnit_eulerProd ℤ 2 _).mul (isUnit_eulerProd ℤ 3 _)),
    map_mul, expand_eulerProd_eq _ _ (NeZero.ne 4) rfl,
    expand_eulerProd_eq _ _ (NeZero.ne 6) rfl,
    expand_tprod (hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [sub_sub_cancel_left]
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))).multipliable,
    expand_tprod (hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [sub_sub_cancel_left]
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))).multipliable] at h
  rw [← h]
  congr 1
  congr 1
  · refine tprod_congr fun n ↦ ?_
    rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
  · refine tprod_congr fun n ↦ ?_
    rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega

private theorem eulerProd_three_cube_mul_inv_two_dissection_int :
    eulerProd ℤ 3 (NeZero.ne 3) ^ 3 * Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1)) =
      eulerProd ℤ 4 (NeZero.ne 4) ^ 3 * eulerProd ℤ 6 (NeZero.ne 6) ^ 2 *
          Ring.inverse (eulerProd ℤ 2 (NeZero.ne 2) ^ 2 * eulerProd ℤ 12 (NeZero.ne 12)) +
        X * (eulerProd ℤ 12 (NeZero.ne 12) ^ 3 * Ring.inverse (eulerProd ℤ 4 (NeZero.ne 4))) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  set f1 := eulerProd ℤ 1 (NeZero.ne 1)
  set f2 := eulerProd ℤ 2 (NeZero.ne 2)
  set f3 := eulerProd ℤ 3 (NeZero.ne 3)
  set f4 := eulerProd ℤ 4 (NeZero.ne 4)
  set f6 := eulerProd ℤ 6 (NeZero.ne 6)
  set f12 := eulerProd ℤ 12 (NeZero.ne 12)
  have hF15 : ramanujanF (X : ℤ⟦X⟧) (X ^ 5) =
      f2 ^ 2 * f3 * f12 * Ring.inverse (f1 * f4 * f6) := by
    rw [ramanujanF_eq_tprod constantCoeff_X (by simp)]
    have hab : (X : ℤ⟦X⟧) * X ^ 5 = X ^ 6 := by ring
    rw [hab, tprod_one_sub_X_pow_pow_succ_eq_eulerProd 6 (NeZero.ne 6)]
    have hu3 : IsUnit (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) := by
      have h := isUnit_tprod_one_add_mul_pow (R := ℤ) (c := X ^ 3) (q := X ^ 6) (by simp) (by simp)
      rw [show (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) =
          ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 3 * (X ^ 6) ^ n) by
        refine tprod_congr fun n ↦ ?_
        rw [← pow_mul, ← pow_add, add_comm 3]]
      exact h
    have hsplit : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) * (X ^ 6) ^ n)) *
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 5 * (X ^ 6) ^ n)) *
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1)) := by
      have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
        (g := fun i : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (2 * i + 1))
        (fun d ↦ ⟨d + 1, fun i hi ↦ by
          rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)⟩)
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
      rw [h]
      have ha : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) * (X ^ 6) ^ n)) =
          ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 0) + 1)) := by
        refine tprod_congr fun n ↦ ?_; rw [← pow_mul, ← pow_succ']; congr 2; omega
      have hb : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 5 * (X ^ 6) ^ n)) =
          ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 2) + 1)) := by
        refine tprod_congr fun n ↦ ?_; rw [← pow_mul, ← pow_add]; congr 2; omega
      have hc : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) =
          ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * (3 * n + 1) + 1)) := by
        refine tprod_congr fun n ↦ ?_; congr 2; omega
      rw [ha, hb, hc]; ring
    have hodd : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) * f1 * f4 = f2 ^ 2 := by
      have h1 := tprod_one_add_odd_mul_expand_two (R := ℤ)
      have h2 := rescale_neg_one_pentagonalSeries_mul (R := ℤ)
      calc (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) * f1 * f4
          = (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) * f1 * f4 *
              (f2 * Ring.inverse f2) := by
            rw [Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 2 _), mul_one]
        _ = ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) * f2) * f1 * f4 * Ring.inverse f2 := by
            ring
        _ = rescale (-1) (pentagonalSeries ℤ) * pentagonalSeries ℤ *
              expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) * Ring.inverse f2 := by
            dsimp only [f1, f2, f4, eulerProd_def]; rw [h1, expand_one_apply]
        _ = f2 ^ 3 * Ring.inverse f2 := by rw [h2]; rfl
        _ = f2 ^ 2 * (f2 * Ring.inverse f2) := by ring
        _ = f2 ^ 2 := by rw [Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 2 _), mul_one]
    have hodd3 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) * f3 * f12 = f6 ^ 2 := by
      have h := congrArg (expand 3 (NeZero.ne 3)) hodd
      rw [map_mul, map_mul, map_pow,
        expand_eulerProd_eq _ _ (NeZero.ne 3) rfl,
        expand_eulerProd_eq _ _ (NeZero.ne 12) rfl,
        expand_eulerProd_eq _ _ (NeZero.ne 6) rfl,
        expand_tprod (hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
          rw [add_sub_cancel_left]
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
          exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)).multipliable] at h
      rw [← h]
      congr 1; congr 1; refine tprod_congr fun n ↦ ?_
      rw [map_add, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
    have hu146 : IsUnit (f1 * f4 * f6) :=
      ((isUnit_eulerProd ℤ 1 _).mul (isUnit_eulerProd ℤ 4 _)).mul (isUnit_eulerProd ℤ 6 _)
    refine (hu3.mul hu146).mul_right_cancel ?_
    calc (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) * (X ^ 6) ^ n)) *
          (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 5 * (X ^ 6) ^ n)) * f6 *
          ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) * (f1 * f4 * f6))
        = ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) * (X ^ 6) ^ n)) *
            (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 5 * (X ^ 6) ^ n)) *
            (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3)))) * f1 * f4 * f6 ^ 2 := by ring
      _ = ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1))) * f1 * f4) * f6 ^ 2 := by rw [hsplit]
      _ = f2 ^ 2 * f6 ^ 2 := by rw [hodd]
      _ = f2 ^ 2 * ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) * f3 * f12) := by rw [hodd3]
      _ = (f2 ^ 2 * f3 * f12 * Ring.inverse (f1 * f4 * f6)) *
            ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) * (f1 * f4 * f6)) := by
          calc f2 ^ 2 * ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) * f3 * f12)
              = (f2 ^ 2 * f3 * f12 * (Ring.inverse (f1 * f4 * f6) * (f1 * f4 * f6))) *
                  (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (6 * n + 3))) := by
                rw [Ring.inverse_mul_cancel _ hu146, mul_one]; ring
            _ = _ := by ring
  have hF33 : ramanujanF (-(X : ℤ⟦X⟧) ^ 3) (-X ^ 3) = f3 ^ 2 * Ring.inverse f6 := by
    rw [ramanujanF_eq_tprod (by simp) (by simp)]
    have hab : (-(X : ℤ⟦X⟧) ^ 3) * (-X ^ 3) = X ^ 6 := by ring
    rw [hab, tprod_one_sub_X_pow_pow_succ_eq_eulerProd 6 (NeZero.ne 6)]
    have hmod2_3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) * f6 = f3 := by
      have h := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_sub_odd_mul_expand_two (R := ℤ))
      rw [map_mul, ← eulerProd_def, ← eulerProd_def,
        expand_eulerProd_eq _ _ (NeZero.ne 6) rfl,
        expand_tprod (hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
          rw [sub_sub_cancel_left]
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
          exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))).multipliable] at h
      dsimp only [f3, f6]
      rw [← h]
      congr 1; refine tprod_congr fun n ↦ ?_
      rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
    have hterm : (∏' n : ℕ, (1 + -(X : ℤ⟦X⟧) ^ 3 * (X ^ 6) ^ n)) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3)) := by
      refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_add, add_comm 3, ← sub_eq_add_neg]
    rw [hterm]
    refine (isUnit_eulerProd ℤ 6 (NeZero.ne 6)).mul_right_cancel (b := f6) ?_
    calc (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) * eulerProd ℤ 6 (NeZero.ne 6) * f6
        = ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * n + 3))) * f6) ^ 2 := by
          dsimp only [f6]; ring
      _ = f3 ^ 2 := by rw [hmod2_3]
      _ = f3 ^ 2 * Ring.inverse f6 * f6 := by
          rw [mul_assoc, Ring.inverse_mul_cancel _ (isUnit_eulerProd ℤ 6 _), mul_one]
  have hF48 : ramanujanF (-(X : ℤ⟦X⟧) ^ 4) (-X ^ 8) = f4 := by
    rw [ramanujanF_eq_tprod (by simp) (by simp)]
    have hab : (-(X : ℤ⟦X⟧) ^ 4) * (-X ^ 8) = X ^ 12 := by ring
    rw [hab, tprod_one_sub_X_pow_pow_succ_eq_eulerProd 12 (NeZero.ne 12)]
    have h := congrArg (expand 4 (NeZero.ne 4)) (tprod_one_sub_mod_three_mul_expand_three (R := ℤ))
    rw [map_mul, map_mul, ← eulerProd_def, ← eulerProd_def,
      expand_eulerProd_eq _ _ (NeZero.ne 12) rfl,
      expand_tprod (hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [sub_sub_cancel_left]
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
        exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))).multipliable,
      expand_tprod (hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [sub_sub_cancel_left]
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
        exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))).multipliable] at h
    dsimp only [f4]
    rw [← h]
    congr 1; congr 1
    · refine tprod_congr fun n ↦ ?_
      have he : 4 * (3 * n + 1) = 12 * n + 4 := by ring
      rw [map_sub, map_one, map_pow, expand_X, ← pow_mul, ← pow_mul, neg_mul, ← pow_add,
        add_comm 4, ← sub_eq_add_neg, he]
    · refine tprod_congr fun n ↦ ?_
      have he : 4 * (3 * n + 2) = 12 * n + 8 := by ring
      rw [map_sub, map_one, map_pow, expand_X, ← pow_mul, ← pow_mul, neg_mul, ← pow_add,
        add_comm 8, ← sub_eq_add_neg, he]
  have hF210 : ramanujanF (-(X : ℤ⟦X⟧) ^ 2) (-X ^ 10) =
      f2 * f12 ^ 2 * Ring.inverse (f4 * f6) := by
    rw [ramanujanF_eq_tprod (by simp) (by simp)]
    have hab : (-(X : ℤ⟦X⟧) ^ 2) * (-X ^ 10) = X ^ 12 := by ring
    rw [hab, tprod_one_sub_X_pow_pow_succ_eq_eulerProd 12 (NeZero.ne 12)]
    rw [← tprod_three_two_ten_eq_eulerProd]
    congr 1; congr 1
    · refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_add, add_comm 2, ← sub_eq_add_neg]
    · refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_add, add_comm 10, ← sub_eq_add_neg]
  have hid := entry29_f_one_five_identity
  rw [hF15, hF33, hF48, hF210] at hid
  have hu_all : IsUnit (f1 * f2 ^ 4 * f4 * f12 ^ 2) :=
    (((isUnit_eulerProd ℤ 1 _).mul (isUnit_eulerProd_pow 2 _ 4)).mul
      (isUnit_eulerProd ℤ 4 _)).mul (isUnit_eulerProd_pow 12 _ 2)
  refine hu_all.mul_left_cancel ?_
  have h1 : f1 * Ring.inverse f1 = 1 := Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 1 _)
  have h4 : f4 * Ring.inverse f4 = 1 := Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 4 _)
  have h6 : f6 * Ring.inverse f6 = 1 := Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 6 _)
  have h146 : (f1 * f4 * f6) * Ring.inverse (f1 * f4 * f6) = 1 :=
    Ring.mul_inverse_cancel _
      (((isUnit_eulerProd ℤ 1 _).mul (isUnit_eulerProd ℤ 4 _)).mul (isUnit_eulerProd ℤ 6 _))
  have h46 : (f4 * f6) * Ring.inverse (f4 * f6) = 1 :=
    Ring.mul_inverse_cancel _ ((isUnit_eulerProd ℤ 4 _).mul (isUnit_eulerProd ℤ 6 _))
  have h212 : (f2 ^ 2 * f12) * Ring.inverse (f2 ^ 2 * f12) = 1 :=
    Ring.mul_inverse_cancel _ ((isUnit_eulerProd_pow 2 _ 2).mul (isUnit_eulerProd ℤ 12 _))
  have hid2 := congrArg (· * (f1 * f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12)) hid
  calc f1 * f2 ^ 4 * f4 * f12 ^ 2 * (f3 ^ 3 * Ring.inverse f1)
      = (f1 * f2 ^ 4 * f4 * f12 ^ 2 * (f3 ^ 3 * Ring.inverse f1)) *
          ((f1 * f4 * f6) * Ring.inverse (f1 * f4 * f6)) * (f6 * Ring.inverse f6) := by
        rw [h146, h6, mul_one, mul_one]
    _ = (f2 ^ 2 * f3 * f12 * Ring.inverse (f1 * f4 * f6)) * (f3 ^ 2 * Ring.inverse f6) *
          (f1 * f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12) * (f1 * Ring.inverse f1) := by ring
    _ = (f2 ^ 2 * f3 * f12 * Ring.inverse (f1 * f4 * f6)) * (f3 ^ 2 * Ring.inverse f6) *
          (f1 * f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12) := by rw [h1, mul_one]
    _ = (f4 ^ 2 + X * (f2 * f12 ^ 2 * Ring.inverse (f4 * f6)) ^ 2) *
          (f1 * f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12) := hid2
    _ = f1 * f2 ^ 2 * f4 ^ 4 * f6 ^ 2 * f12 +
          X * f1 * f2 ^ 4 * f12 ^ 5 * ((f4 * f6) * Ring.inverse (f4 * f6)) ^ 2 := by ring
    _ = f1 * f2 ^ 2 * f4 ^ 4 * f6 ^ 2 * f12 + X * f1 * f2 ^ 4 * f12 ^ 5 := by
        rw [h46, one_pow, mul_one]
    _ = f1 * f2 ^ 4 * f4 * f12 ^ 2 *
          (f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12) + X * (f12 ^ 3 * Ring.inverse f4)) := by
        rw [mul_add (f1 * f2 ^ 4 * f4 * f12 ^ 2)]
        have ht1 : f1 * f2 ^ 4 * f4 * f12 ^ 2 *
            (f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12)) =
            (f1 * f2 ^ 2 * f4 ^ 4 * f6 ^ 2 * f12) *
              ((f2 ^ 2 * f12) * Ring.inverse (f2 ^ 2 * f12)) := by ring
        have ht2 : f1 * f2 ^ 4 * f4 * f12 ^ 2 * (X * (f12 ^ 3 * Ring.inverse f4)) =
            (X * f1 * f2 ^ 4 * f12 ^ 5) * (f4 * Ring.inverse f4) := by ring
        rw [ht1, ht2, h212, h4, mul_one, mul_one]

/-- **Lemma 2.1, Equation (2)** (`\label{lemma1}`, `\eqref{lemma1.2}`):
$\frac{f_3^3}{f_1} = \frac{f_4^3 f_6^2}{f_2^2 f_{12}} + q \frac{f_{12}^3}{f_4}$. -/
theorem eulerProd_three_cube_mul_inv_two_dissection (R : Type*) [CommRing R] :
    eulerProd R 3 (NeZero.ne 3) ^ 3 * Ring.inverse (eulerProd R 1 (NeZero.ne 1)) =
      eulerProd R 4 (NeZero.ne 4) ^ 3 * eulerProd R 6 (NeZero.ne 6) ^ 2 *
          Ring.inverse (eulerProd R 2 (NeZero.ne 2) ^ 2 * eulerProd R 12 (NeZero.ne 12)) +
        X * (eulerProd R 12 (NeZero.ne 12) ^ 3 * Ring.inverse (eulerProd R 4 (NeZero.ne 4))) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    eulerProd_three_cube_mul_inv_two_dissection_int
  simp only [map_mul, map_pow, map_add, map_X, map_eulerProd,
    map_ringInverse_of_isUnit _ (isUnit_eulerProd ℤ 1 _),
    map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 2 _ 2).mul (isUnit_eulerProd ℤ 12 _)),
    map_ringInverse_of_isUnit _ (isUnit_eulerProd ℤ 4 _)] at h
  exact h

private lemma modular_quartic_diff_int :
    let f2 := eulerProd ℤ 2 (NeZero.ne 2)
    let f4 := eulerProd ℤ 4 (NeZero.ne 4)
    let f6 := eulerProd ℤ 6 (NeZero.ne 6)
    let f8 := eulerProd ℤ 8 (NeZero.ne 8)
    let f12 := eulerProd ℤ 12 (NeZero.ne 12)
    let f24 := eulerProd ℤ 24 (NeZero.ne 24)
    f4 ^ 6 * f12 ^ 6 - f2 ^ 4 * f6 ^ 4 * f8 ^ 2 * f24 ^ 2 =
      (4 : ℕ) • (X ^ 2 * f2 ^ 2 * f6 ^ 2 * f8 ^ 4 * f24 ^ 4) := by
  intro f2 f4 f6 f8 f12 f24
  have hpsi26 :
      (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) ^ 2 -
        (expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPsi ℤ)) *
          expand 6 (NeZero.ne 6) (rescale (-1) (ramanujanPsi ℤ))) ^ 2 =
      (4 : ℕ) • (X ^ 2 * expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
        expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) *
        expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) * expand 24 (NeZero.ne 24) (ramanujanPsi ℤ)) := by
    have ha := congrArg (expand 2 (NeZero.ne 2)) (ramanujanPsi_mul_expand_three_eq (R := ℤ))
    have hb := congrArg (expand 2 (NeZero.ne 2))
      (rescale_neg_one_ramanujanPsi_mul_expand_three_eq (R := ℤ))
    simp only [map_mul, map_add, map_sub, expand_X] at ha hb
    simp only [expand_expand_eq] at ha hb
    rw [ha, hb]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hpsi2 : f2 * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) = f4 ^ 2 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (pentagonalSeries_mul_ramanujanPsi (R := ℤ))
    rw [map_mul, map_pow, expand_expand_eq, ← eulerProd_def, ← eulerProd_def] at h; exact h
  have hpsi6 : f6 * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ) = f12 ^ 2 := by
    have h := congrArg (expand 6 (NeZero.ne 6)) (pentagonalSeries_mul_ramanujanPsi (R := ℤ))
    rw [map_mul, map_pow, expand_expand_eq, ← eulerProd_def, ← eulerProd_def] at h; exact h
  have hpsi2n : expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPsi ℤ)) * f4 = f2 * f8 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) (rescale_neg_one_ramanujanPsi_mul (R := ℤ))
    rw [map_mul, map_mul, expand_expand_eq, expand_expand_eq, ← eulerProd_def, ← eulerProd_def,
      ← eulerProd_def] at h
    exact h
  have hpsi6n : expand 6 (NeZero.ne 6) (rescale (-1) (ramanujanPsi ℤ)) * f12 = f6 * f24 := by
    have h := congrArg (expand 6 (NeZero.ne 6)) (rescale_neg_one_ramanujanPsi_mul (R := ℤ))
    rw [map_mul, map_mul, expand_expand_eq, expand_expand_eq, ← eulerProd_def, ← eulerProd_def,
      ← eulerProd_def] at h
    exact h
  have hphi4psi8 : expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
      expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) * f4 ^ 2 = f8 ^ 4 := by
    have hp := congrArg (expand 4 (NeZero.ne 4))
      (ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := ℤ))
    have hs := congrArg (expand 8 (NeZero.ne 8)) (pentagonalSeries_mul_ramanujanPsi (R := ℤ))
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← eulerProd_def, ← eulerProd_def,
      expand_eulerProd_eq _ _ (NeZero.ne 16) rfl,
      expand_eulerProd_eq _ _ (NeZero.ne 8) rfl] at hp
    rw [map_mul, map_pow, expand_expand_eq, ← eulerProd_def, ← eulerProd_def] at hs
    refine (isUnit_eulerProd_pow 16 (NeZero.ne 16) 2).mul_right_cancel
      (b := eulerProd ℤ 16 (NeZero.ne 16) ^ 2) ?_
    calc expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
          expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) * f4 ^ 2 *
          eulerProd ℤ 16 (NeZero.ne 16) ^ 2
        = expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) * f4 ^ 2 *
            eulerProd ℤ 16 (NeZero.ne 16) ^ 2 *
            expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) := by ring
      _ = f8 ^ 5 * expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) := by rw [hp]
      _ = f8 ^ 4 * (f8 * expand 8 (NeZero.ne 8) (ramanujanPsi ℤ)) := by ring
      _ = f8 ^ 4 * eulerProd ℤ 16 (NeZero.ne 16) ^ 2 := by rw [hs]
  have hphi12psi24 : expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) *
      expand 24 (NeZero.ne 24) (ramanujanPsi ℤ) * f12 ^ 2 = f24 ^ 4 := by
    have hp := congrArg (expand 12 (NeZero.ne 12))
      (ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := ℤ))
    have hs := congrArg (expand 24 (NeZero.ne 24)) (pentagonalSeries_mul_ramanujanPsi (R := ℤ))
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← eulerProd_def, ← eulerProd_def,
      expand_eulerProd_eq _ _ (NeZero.ne 48) rfl,
      expand_expand_eq, ← eulerProd_def] at hp
    rw [map_mul, map_pow, expand_expand_eq, ← eulerProd_def, ← eulerProd_def] at hs
    refine (isUnit_eulerProd_pow 48 (NeZero.ne 48) 2).mul_right_cancel
      (b := eulerProd ℤ 48 (NeZero.ne 48) ^ 2) ?_
    calc expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) *
          expand 24 (NeZero.ne 24) (ramanujanPsi ℤ) * f12 ^ 2 *
          eulerProd ℤ 48 (NeZero.ne 48) ^ 2
        = expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) * f12 ^ 2 *
            eulerProd ℤ 48 (NeZero.ne 48) ^ 2 *
            expand 24 (NeZero.ne 24) (ramanujanPsi ℤ) := by ring
      _ = f24 ^ 5 * expand 24 (NeZero.ne 24) (ramanujanPsi ℤ) := by rw [hp]
      _ = f24 ^ 4 * (f24 * expand 24 (NeZero.ne 24) (ramanujanPsi ℤ)) := by ring
      _ = f24 ^ 4 * eulerProd ℤ 48 (NeZero.ne 48) ^ 2 := by rw [hs]
  have hm := congrArg (· * (f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12 ^ 2)) hpsi26
  rw [sub_mul, smul_mul_assoc] at hm
  have hL1 : (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) *
      expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) ^ 2 * (f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12 ^ 2) =
      f4 ^ 6 * f12 ^ 6 := by
    calc (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ) *
          expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) ^ 2 * (f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12 ^ 2)
        = (f2 * expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) ^ 2 *
            (f6 * expand 6 (NeZero.ne 6) (ramanujanPsi ℤ)) ^ 2 * (f4 ^ 2 * f12 ^ 2) := by ring
      _ = f4 ^ 6 * f12 ^ 6 := by rw [hpsi2, hpsi6]; ring
  have hL2 : (expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPsi ℤ)) *
      expand 6 (NeZero.ne 6) (rescale (-1) (ramanujanPsi ℤ))) ^ 2 *
      (f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12 ^ 2) =
      f2 ^ 4 * f6 ^ 4 * f8 ^ 2 * f24 ^ 2 := by
    calc (expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPsi ℤ)) *
          expand 6 (NeZero.ne 6) (rescale (-1) (ramanujanPsi ℤ))) ^ 2 *
          (f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12 ^ 2)
        = (expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPsi ℤ)) * f4) ^ 2 *
            (expand 6 (NeZero.ne 6) (rescale (-1) (ramanujanPsi ℤ)) * f12) ^ 2 *
            (f2 ^ 2 * f6 ^ 2) := by ring
      _ = f2 ^ 4 * f6 ^ 4 * f8 ^ 2 * f24 ^ 2 := by rw [hpsi2n, hpsi6n]; ring
  have hR : X ^ 2 * expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
      expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) *
      expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) * expand 24 (NeZero.ne 24) (ramanujanPsi ℤ) *
      (f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12 ^ 2) =
      X ^ 2 * f2 ^ 2 * f6 ^ 2 * f8 ^ 4 * f24 ^ 4 := by
    calc X ^ 2 * expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
          expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) *
          expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) * expand 24 (NeZero.ne 24) (ramanujanPsi ℤ) *
          (f2 ^ 2 * f4 ^ 2 * f6 ^ 2 * f12 ^ 2)
        = X ^ 2 * f2 ^ 2 * f6 ^ 2 *
            (expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) *
              expand 8 (NeZero.ne 8) (ramanujanPsi ℤ) * f4 ^ 2) *
            (expand 12 (NeZero.ne 12) (ramanujanPhi ℤ) *
              expand 24 (NeZero.ne 24) (ramanujanPsi ℤ) * f12 ^ 2) := by ring
      _ = X ^ 2 * f2 ^ 2 * f6 ^ 2 * f8 ^ 4 * f24 ^ 4 := by rw [hphi4psi8, hphi12psi24]
  rwa [hL1, hL2, hR] at hm

private theorem eulerProd_three_sq_mul_inv_sq_two_dissection_int :
    eulerProd ℤ 3 (NeZero.ne 3) ^ 2 * Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 2) =
      eulerProd ℤ 4 (NeZero.ne 4) ^ 4 * eulerProd ℤ 6 (NeZero.ne 6) *
          eulerProd ℤ 12 (NeZero.ne 12) ^ 2 *
          Ring.inverse (eulerProd ℤ 2 (NeZero.ne 2) ^ 5 * eulerProd ℤ 8 (NeZero.ne 8) *
            eulerProd ℤ 24 (NeZero.ne 24)) +
        (2 : ℕ) • (X * (eulerProd ℤ 4 (NeZero.ne 4) * eulerProd ℤ 6 (NeZero.ne 6) ^ 2 *
          eulerProd ℤ 8 (NeZero.ne 8) * eulerProd ℤ 24 (NeZero.ne 24) *
          Ring.inverse (eulerProd ℤ 2 (NeZero.ne 2) ^ 4 * eulerProd ℤ 12 (NeZero.ne 12)))) := by
  set f1 := eulerProd ℤ 1 (NeZero.ne 1)
  set f2 := eulerProd ℤ 2 (NeZero.ne 2)
  set f3 := eulerProd ℤ 3 (NeZero.ne 3)
  set f4 := eulerProd ℤ 4 (NeZero.ne 4)
  set f6 := eulerProd ℤ 6 (NeZero.ne 6)
  set f8 := eulerProd ℤ 8 (NeZero.ne 8)
  set f12 := eulerProd ℤ 12 (NeZero.ne 12)
  set f24 := eulerProd ℤ 24 (NeZero.ne 24)
  set E := f4 ^ 4 * f6 * f12 ^ 2 * Ring.inverse (f2 ^ 5 * f8 * f24)
  set R := (2 : ℕ) • (f4 * f6 ^ 2 * f8 * f24 * Ring.inverse (f2 ^ 4 * f12))
  set O := f4 ^ 8 * f24 ^ 2 * Ring.inverse (f2 ^ 6 * f8 ^ 2 * f12 ^ 2) +
    f8 ^ 2 * f12 ^ 8 * Ring.inverse (f2 ^ 2 * f4 ^ 2 * f6 ^ 4 * f24 ^ 2)
  have h12 := eulerProd_three_cube_mul_inv_two_dissection_int
  have h13 : Ring.inverse (f1 * f3) =
      f8 ^ 2 * f12 ^ 5 * Ring.inverse (f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2) +
        X * (f4 ^ 5 * f24 ^ 2 * Ring.inverse (f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12)) := by
    simpa [f1, f2, f3, f4, f6, f8, f12, f24, eulerProd_def] using
      inv_pentagonalSeries_mul_expand_three_two_dissection (R := ℤ)
  have hdiff := modular_quartic_diff_int
  have hm2 :
      f4 ^ 2 * f6 ^ 3 * f8 * f24 = f2 * f8 ^ 4 * f12 ^ 2 + X ^ 2 * f2 * f4 ^ 2 * f24 ^ 4 := by
    have h2 := congrArg (expand 2 (NeZero.ne 2)) eulerProd_three_cube_mul_inv_two_dissection_int
    simp only [map_mul, map_pow, map_add, expand_X, expand_eulerProd,
      expand_ringInverse_of_isUnit (NeZero.ne 2) (isUnit_eulerProd ℤ 1 _),
      expand_ringInverse_of_isUnit (NeZero.ne 2)
        ((isUnit_eulerProd_pow 2 _ 2).mul (isUnit_eulerProd ℤ 12 _)),
      expand_ringInverse_of_isUnit (NeZero.ne 2) (isUnit_eulerProd ℤ 4 _)] at h2
    have hinv2 : f2 * Ring.inverse f2 = 1 := Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 2 _)
    have hinv8 : f8 * Ring.inverse f8 = 1 := Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 8 _)
    have hinv424 : (f4 ^ 2 * f24) * Ring.inverse (f4 ^ 2 * f24) = 1 :=
      Ring.mul_inverse_cancel _ ((isUnit_eulerProd_pow 4 _ 2).mul (isUnit_eulerProd ℤ 24 _))
    have hmul := congrArg (· * (f2 * f4 ^ 2 * f8 * f24)) h2
    have hL : f6 ^ 3 * Ring.inverse f2 * (f2 * f4 ^ 2 * f8 * f24) = f4 ^ 2 * f6 ^ 3 * f8 * f24 := by
      calc f6 ^ 3 * Ring.inverse f2 * (f2 * f4 ^ 2 * f8 * f24)
          = f4 ^ 2 * f6 ^ 3 * f8 * f24 * (f2 * Ring.inverse f2) := by ring
        _ = f4 ^ 2 * f6 ^ 3 * f8 * f24 := by rw [hinv2, mul_one]
    have hR : (f8 ^ 3 * f12 ^ 2 * Ring.inverse (f4 ^ 2 * f24) +
        X ^ 2 * (f24 ^ 3 * Ring.inverse f8)) * (f2 * f4 ^ 2 * f8 * f24) =
        f2 * f8 ^ 4 * f12 ^ 2 + X ^ 2 * f2 * f4 ^ 2 * f24 ^ 4 := by
      rw [add_mul]
      have ha : f8 ^ 3 * f12 ^ 2 * Ring.inverse (f4 ^ 2 * f24) * (f2 * f4 ^ 2 * f8 * f24) =
          f2 * f8 ^ 4 * f12 ^ 2 * ((f4 ^ 2 * f24) * Ring.inverse (f4 ^ 2 * f24)) := by ring
      have hb : X ^ 2 * (f24 ^ 3 * Ring.inverse f8) * (f2 * f4 ^ 2 * f8 * f24) =
          X ^ 2 * f2 * f4 ^ 2 * f24 ^ 4 * (f8 * Ring.inverse f8) := by ring
      rw [ha, hb, hinv424, hinv8, mul_one, mul_one]
    rwa [hL, hR] at hmul
  have hsplit : f3 ^ 2 * Ring.inverse (f1 ^ 2) = E + X * O := by
    have hu_den : IsUnit (f2 ^ 12 * f4 ^ 2 * f6 ^ 8 * f8 ^ 4 * f12 ^ 4 * f24 ^ 4) :=
      (((((isUnit_eulerProd_pow 2 _ 12).mul (isUnit_eulerProd_pow 4 _ 2)).mul
        (isUnit_eulerProd_pow 6 _ 8)).mul (isUnit_eulerProd_pow 8 _ 4)).mul
        (isUnit_eulerProd_pow 12 _ 4)).mul (isUnit_eulerProd_pow 24 _ 4)
    have hprod_eq : f3 ^ 2 * Ring.inverse (f1 ^ 2) =
        (f3 ^ 3 * Ring.inverse f1) * Ring.inverse (f1 * f3) := by
      refine ((isUnit_eulerProd_pow 1 (NeZero.ne 1) 2).mul
        (isUnit_eulerProd ℤ 3 (NeZero.ne 3))).mul_right_cancel (b := f1 ^ 2 * f3) ?_
      have hi1 : f1 * Ring.inverse f1 = 1 := Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 1 _)
      have hi1_sq : f1 ^ 2 * Ring.inverse (f1 ^ 2) = 1 :=
        Ring.mul_inverse_cancel _ (isUnit_eulerProd_pow 1 _ 2)
      have hi13 : (f1 * f3) * Ring.inverse (f1 * f3) = 1 :=
        Ring.mul_inverse_cancel _ ((isUnit_eulerProd ℤ 1 _).mul (isUnit_eulerProd ℤ 3 _))
      calc f3 ^ 2 * Ring.inverse (f1 ^ 2) * (f1 ^ 2 * f3)
          = f3 ^ 3 * (f1 ^ 2 * Ring.inverse (f1 ^ 2)) := by ring
        _ = f3 ^ 3 := by rw [hi1_sq, mul_one]
        _ = f3 ^ 3 * (f1 * Ring.inverse f1) * ((f1 * f3) * Ring.inverse (f1 * f3)) := by
            rw [hi1, hi13]; ring
        _ = f3 ^ 3 * Ring.inverse f1 * Ring.inverse (f1 * f3) * (f1 ^ 2 * f3) := by ring
    rw [hprod_eq, h12, h13]
    refine hu_den.mul_left_cancel ?_
    have hi2_12 : (f2 ^ 2 * f12) * Ring.inverse (f2 ^ 2 * f12) = 1 :=
      Ring.mul_inverse_cancel _ ((isUnit_eulerProd_pow 2 _ 2).mul (isUnit_eulerProd ℤ 12 _))
    have hi4 : f4 * Ring.inverse f4 = 1 := Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 4 _)
    have hid1 : (f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2) *
        Ring.inverse (f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2) = 1 :=
      Ring.mul_inverse_cancel _ ((((isUnit_eulerProd_pow 2 _ 2).mul (isUnit_eulerProd ℤ 4 _)).mul
        (isUnit_eulerProd_pow 6 _ 4)).mul (isUnit_eulerProd_pow 24 _ 2))
    have hid2 : (f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12) *
        Ring.inverse (f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12) = 1 :=
      Ring.mul_inverse_cancel _ ((((isUnit_eulerProd_pow 2 _ 4).mul
        (isUnit_eulerProd_pow 6 _ 2)).mul (isUnit_eulerProd_pow 8 _ 2)).mul
        (isUnit_eulerProd ℤ 12 _))
    have hiE : (f2 ^ 5 * f8 * f24) * Ring.inverse (f2 ^ 5 * f8 * f24) = 1 :=
      Ring.mul_inverse_cancel _ (((isUnit_eulerProd_pow 2 _ 5).mul (isUnit_eulerProd ℤ 8 _)).mul
        (isUnit_eulerProd ℤ 24 _))
    have hiO1 : (f2 ^ 6 * f8 ^ 2 * f12 ^ 2) * Ring.inverse (f2 ^ 6 * f8 ^ 2 * f12 ^ 2) = 1 :=
      Ring.mul_inverse_cancel _ (((isUnit_eulerProd_pow 2 _ 6).mul
        (isUnit_eulerProd_pow 8 _ 2)).mul (isUnit_eulerProd_pow 12 _ 2))
    have hiO2 : (f2 ^ 2 * f4 ^ 2 * f6 ^ 4 * f24 ^ 2) *
        Ring.inverse (f2 ^ 2 * f4 ^ 2 * f6 ^ 4 * f24 ^ 2) = 1 :=
      Ring.mul_inverse_cancel _ ((((isUnit_eulerProd_pow 2 _ 2).mul
        (isUnit_eulerProd_pow 4 _ 2)).mul (isUnit_eulerProd_pow 6 _ 4)).mul
        (isUnit_eulerProd_pow 24 _ 2))
    set D := f2 ^ 12 * f4 ^ 2 * f6 ^ 8 * f8 ^ 4 * f12 ^ 4 * f24 ^ 4
    have hL :
        D * ((f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12) + X * (f12 ^ 3 * Ring.inverse f4)) *
        (f8 ^ 2 * f12 ^ 5 * Ring.inverse (f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2) +
          X * (f4 ^ 5 * f24 ^ 2 * Ring.inverse (f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12)))) =
        (f2 * f8 ^ 4 * f12 ^ 2 + X ^ 2 * f2 * f4 ^ 2 * f24 ^ 4) *
          (f2 ^ 7 * f4 ^ 4 * f6 ^ 6 * f8 ^ 2 * f12 ^ 6 * f24 ^ 2) +
        X * (f2 ^ 6 * f4 ^ 10 * f6 ^ 8 * f8 ^ 2 * f12 ^ 2 * f24 ^ 6 +
          f2 ^ 10 * f6 ^ 4 * f8 ^ 6 * f12 ^ 12 * f24 ^ 2) := by
      dsimp only [D]
      calc f2 ^ 12 * f4 ^ 2 * f6 ^ 8 * f8 ^ 4 * f12 ^ 4 * f24 ^ 4 *
            ((f4 ^ 3 * f6 ^ 2 * Ring.inverse (f2 ^ 2 * f12) + X * (f12 ^ 3 * Ring.inverse f4)) *
              (f8 ^ 2 * f12 ^ 5 * Ring.inverse (f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2) +
                X * (f4 ^ 5 * f24 ^ 2 * Ring.inverse (f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12))))
          = ((f2 ^ 2 * f12) * Ring.inverse (f2 ^ 2 * f12)) *
              ((f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2) * Ring.inverse (f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2)) *
              (f2 ^ 8 * f4 ^ 4 * f6 ^ 6 * f8 ^ 6 * f12 ^ 8 * f24 ^ 2) +
            X ^ 2 * ((f4 * Ring.inverse f4) *
              ((f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12) * Ring.inverse (f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12)) *
              (f2 ^ 8 * f4 ^ 6 * f6 ^ 6 * f8 ^ 2 * f12 ^ 6 * f24 ^ 6)) +
            X * (((f2 ^ 2 * f12) * Ring.inverse (f2 ^ 2 * f12)) *
              ((f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12) * Ring.inverse (f2 ^ 4 * f6 ^ 2 * f8 ^ 2 * f12)) *
              (f2 ^ 6 * f4 ^ 10 * f6 ^ 8 * f8 ^ 2 * f12 ^ 2 * f24 ^ 6) +
              (f4 * Ring.inverse f4) *
              ((f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2) * Ring.inverse (f2 ^ 2 * f4 * f6 ^ 4 * f24 ^ 2)) *
              (f2 ^ 10 * f6 ^ 4 * f8 ^ 6 * f12 ^ 12 * f24 ^ 2)) := by ring
        _ = (f2 * f8 ^ 4 * f12 ^ 2 + X ^ 2 * f2 * f4 ^ 2 * f24 ^ 4) *
              (f2 ^ 7 * f4 ^ 4 * f6 ^ 6 * f8 ^ 2 * f12 ^ 6 * f24 ^ 2) +
            X * (f2 ^ 6 * f4 ^ 10 * f6 ^ 8 * f8 ^ 2 * f12 ^ 2 * f24 ^ 6 +
              f2 ^ 10 * f6 ^ 4 * f8 ^ 6 * f12 ^ 12 * f24 ^ 2) := by
            rw [hi2_12, hid1, hi4, hid2]; ring
    have hR : D * (E + X * O) =
        (f4 ^ 2 * f6 ^ 3 * f8 * f24) *
          (f2 ^ 7 * f4 ^ 4 * f6 ^ 6 * f8 ^ 2 * f12 ^ 6 * f24 ^ 2) +
        X * (f2 ^ 6 * f4 ^ 10 * f6 ^ 8 * f8 ^ 2 * f12 ^ 2 * f24 ^ 6 +
          f2 ^ 10 * f6 ^ 4 * f8 ^ 6 * f12 ^ 12 * f24 ^ 2) := by
      dsimp only [D, E, O]
      calc f2 ^ 12 * f4 ^ 2 * f6 ^ 8 * f8 ^ 4 * f12 ^ 4 * f24 ^ 4 *
            (f4 ^ 4 * f6 * f12 ^ 2 * Ring.inverse (f2 ^ 5 * f8 * f24) +
              X * (f4 ^ 8 * f24 ^ 2 * Ring.inverse (f2 ^ 6 * f8 ^ 2 * f12 ^ 2) +
                f8 ^ 2 * f12 ^ 8 * Ring.inverse (f2 ^ 2 * f4 ^ 2 * f6 ^ 4 * f24 ^ 2)))
          = ((f2 ^ 5 * f8 * f24) * Ring.inverse (f2 ^ 5 * f8 * f24)) *
              (f4 ^ 2 * f6 ^ 3 * f8 * f24) *
              (f2 ^ 7 * f4 ^ 4 * f6 ^ 6 * f8 ^ 2 * f12 ^ 6 * f24 ^ 2) +
            X * (((f2 ^ 6 * f8 ^ 2 * f12 ^ 2) * Ring.inverse (f2 ^ 6 * f8 ^ 2 * f12 ^ 2)) *
              (f2 ^ 6 * f4 ^ 10 * f6 ^ 8 * f8 ^ 2 * f12 ^ 2 * f24 ^ 6) +
              ((f2 ^ 2 * f4 ^ 2 * f6 ^ 4 * f24 ^ 2) *
                Ring.inverse (f2 ^ 2 * f4 ^ 2 * f6 ^ 4 * f24 ^ 2)) *
              (f2 ^ 10 * f6 ^ 4 * f8 ^ 6 * f12 ^ 12 * f24 ^ 2)) := by ring
        _ = (f4 ^ 2 * f6 ^ 3 * f8 * f24) *
              (f2 ^ 7 * f4 ^ 4 * f6 ^ 6 * f8 ^ 2 * f12 ^ 6 * f24 ^ 2) +
            X * (f2 ^ 6 * f4 ^ 10 * f6 ^ 8 * f8 ^ 2 * f12 ^ 2 * f24 ^ 6 +
              f2 ^ 10 * f6 ^ 4 * f8 ^ 6 * f12 ^ 12 * f24 ^ 2) := by
            rw [hiE, hiO1, hiO2]; ring
    rw [hL, hR, hm2]
  have hneg : rescale (-1) (f3 ^ 2 * Ring.inverse (f1 ^ 2)) = E - X * O := by
    have hf2 : rescale (-1) (eulerProd ℤ 2 (NeZero.ne 2)) = eulerProd ℤ 2 (NeZero.ne 2) :=
      rescale_neg_one_eulerProd_of_even _ (by decide : Even 2)
    have hf4 : rescale (-1) (eulerProd ℤ 4 (NeZero.ne 4)) = eulerProd ℤ 4 (NeZero.ne 4) :=
      rescale_neg_one_eulerProd_of_even _ (by decide : Even 4)
    have hf6 : rescale (-1) (eulerProd ℤ 6 (NeZero.ne 6)) = eulerProd ℤ 6 (NeZero.ne 6) :=
      rescale_neg_one_eulerProd_of_even _ (by decide : Even 6)
    have hf8 : rescale (-1) (eulerProd ℤ 8 (NeZero.ne 8)) = eulerProd ℤ 8 (NeZero.ne 8) :=
      rescale_neg_one_eulerProd_of_even _ (by decide : Even 8)
    have hf12 : rescale (-1) (eulerProd ℤ 12 (NeZero.ne 12)) = eulerProd ℤ 12 (NeZero.ne 12) :=
      rescale_neg_one_eulerProd_of_even _ (by decide : Even 12)
    have hf24 : rescale (-1) (eulerProd ℤ 24 (NeZero.ne 24)) = eulerProd ℤ 24 (NeZero.ne 24) :=
      rescale_neg_one_eulerProd_of_even _ (by decide : Even 24)
    have hE : rescale (-1) E = E := by
      dsimp only [E, f2, f4, f6, f8, f12, f24]
      simp only [map_mul, map_pow,
        rescale_ringInverse_of_isUnit (-1)
          (((isUnit_eulerProd_pow 2 _ 5).mul (isUnit_eulerProd ℤ 8 _)).mul
            (isUnit_eulerProd ℤ 24 _)),
        hf2, hf4, hf6, hf8, hf12, hf24]
    have hO : rescale (-1) O = O := by
      dsimp only [O, f2, f4, f6, f8, f12, f24]
      simp only [map_add, map_mul, map_pow,
        rescale_ringInverse_of_isUnit (-1)
          (((isUnit_eulerProd_pow 2 _ 6).mul (isUnit_eulerProd_pow 8 _ 2)).mul
            (isUnit_eulerProd_pow 12 _ 2)),
        rescale_ringInverse_of_isUnit (-1)
          ((((isUnit_eulerProd_pow 2 _ 2).mul (isUnit_eulerProd_pow 4 _ 2)).mul
            (isUnit_eulerProd_pow 6 _ 4)).mul (isUnit_eulerProd_pow 24 _ 2)),
        hf2, hf4, hf6, hf8, hf12, hf24]
    rw [hsplit, map_add, hE, map_mul, rescale_neg_one_X, hO, neg_mul, ← sub_eq_add_neg]
  have hprod_neg : (f3 ^ 2 * Ring.inverse (f1 ^ 2)) *
      rescale (-1) (f3 ^ 2 * Ring.inverse (f1 ^ 2)) =
      f4 ^ 2 * f6 ^ 6 * Ring.inverse (f2 ^ 6 * f12 ^ 2) := by
    have hr1 : rescale (-1) f1 = f2 ^ 3 * Ring.inverse (f1 * f4) := by
      have h := rescale_neg_one_pentagonalSeries_mul (R := ℤ)
      refine ((isUnit_eulerProd ℤ 1 (NeZero.ne 1)).mul
        (isUnit_eulerProd ℤ 4 (NeZero.ne 4))).mul_right_cancel (b := f1 * f4) ?_
      calc rescale (-1) f1 * (f1 * f4)
          = rescale (-1) (pentagonalSeries ℤ) * pentagonalSeries ℤ *
              expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) := by
            dsimp only [f1, f4, eulerProd_def]; rw [expand_one_apply]; ring
        _ = f2 ^ 3 := h
        _ = f2 ^ 3 * Ring.inverse (f1 * f4) * (f1 * f4) := by
            rw [mul_assoc, Ring.inverse_mul_cancel _
              ((isUnit_eulerProd ℤ 1 _).mul (isUnit_eulerProd ℤ 4 _)), mul_one]
    have hr3 : rescale (-1) f3 = f6 ^ 3 * Ring.inverse (f3 * f12) := by
      have h := congrArg (expand 3 (NeZero.ne 3)) hr1
      have he2 : expand 3 (NeZero.ne 3) f2 = f6 := expand_eulerProd_eq _ _ (NeZero.ne 6) rfl
      have he1 : expand 3 (NeZero.ne 3) f1 = f3 := expand_eulerProd_eq _ _ (NeZero.ne 3) rfl
      have he4 : expand 3 (NeZero.ne 3) f4 = f12 := expand_eulerProd_eq _ _ (NeZero.ne 12) rfl
      have hres3 : expand 3 (NeZero.ne 3) (rescale (-1) f1) = rescale (-1) f3 := by
        dsimp only [f1, f3, eulerProd_def]
        rw [expand_one_apply, rescale_expand 3 (NeZero.ne 3) (-1) (pentagonalSeries ℤ),
          show (-1 : ℤ) ^ 3 = -1 by norm_num]
      rw [hres3, map_mul, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 3)
        ((isUnit_eulerProd ℤ 1 _).mul (isUnit_eulerProd ℤ 4 _)), map_mul, he2, he1, he4] at h
      exact h
    rw [map_mul, map_pow, rescale_ringInverse_of_isUnit (-1) (isUnit_eulerProd_pow 1 _ 2),
      map_pow, hr1, hr3]
    refine (((isUnit_eulerProd_pow 1 (NeZero.ne 1) 2).mul
      (isUnit_eulerProd_pow 2 (NeZero.ne 2) 6)).mul
      (isUnit_eulerProd_pow 12 (NeZero.ne 12) 2)).mul_right_cancel
      (b := f1 ^ 2 * f2 ^ 6 * f12 ^ 2) ?_
    have hi1 : f1 * Ring.inverse f1 = 1 := Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 1 _)
    have hi3 : f3 * Ring.inverse f3 = 1 := Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 3 _)
    have hi14 : (f1 * f4) * Ring.inverse (f1 * f4) = 1 :=
      Ring.mul_inverse_cancel _ ((isUnit_eulerProd ℤ 1 _).mul (isUnit_eulerProd ℤ 4 _))
    have hi312 : (f3 * f12) * Ring.inverse (f3 * f12) = 1 :=
      Ring.mul_inverse_cancel _ ((isUnit_eulerProd ℤ 3 _).mul (isUnit_eulerProd ℤ 12 _))
    have hi212 : (f2 ^ 6 * f12 ^ 2) * Ring.inverse (f2 ^ 6 * f12 ^ 2) = 1 :=
      Ring.mul_inverse_cancel _ ((isUnit_eulerProd_pow 2 _ 6).mul (isUnit_eulerProd_pow 12 _ 2))
    have hinv_sq : Ring.inverse (f2 ^ 3 * Ring.inverse (f1 * f4)) ^ 2 * (f2 ^ 6) =
        (f1 * f4) ^ 2 := by
      have hu_rhs : IsUnit (f2 ^ 3 * Ring.inverse (f1 * f4)) := by
        refine IsUnit.of_mul_eq_one ((f1 * f4) * Ring.inverse (f2 ^ 3)) ?_
        calc (f2 ^ 3 * Ring.inverse (f1 * f4)) * ((f1 * f4) * Ring.inverse (f2 ^ 3))
            = ((f1 * f4) * Ring.inverse (f1 * f4)) * (f2 ^ 3 * Ring.inverse (f2 ^ 3)) := by ring
          _ = 1 := by
              rw [hi14, Ring.mul_inverse_cancel _ (isUnit_eulerProd_pow 2 _ 3), mul_one]
      refine (hu_rhs.pow 2).mul_left_cancel ?_
      calc (f2 ^ 3 * Ring.inverse (f1 * f4)) ^ 2 *
            (Ring.inverse (f2 ^ 3 * Ring.inverse (f1 * f4)) ^ 2 * f2 ^ 6)
          = ((f2 ^ 3 * Ring.inverse (f1 * f4)) *
              Ring.inverse (f2 ^ 3 * Ring.inverse (f1 * f4))) ^ 2 * f2 ^ 6 := by ring
        _ = f2 ^ 6 := by rw [Ring.mul_inverse_cancel _ hu_rhs, one_pow, one_mul]
        _ = (f2 ^ 3 * Ring.inverse (f1 * f4)) ^ 2 * (f1 * f4) ^ 2 := by
            calc f2 ^ 6 = f2 ^ 6 * ((f1 * f4) * Ring.inverse (f1 * f4)) ^ 2 := by
                  rw [hi14, one_pow, mul_one]
              _ = (f2 ^ 3 * Ring.inverse (f1 * f4)) ^ 2 * (f1 * f4) ^ 2 := by ring
    calc f3 ^ 2 * Ring.inverse (f1 ^ 2) *
          ((f6 ^ 3 * Ring.inverse (f3 * f12)) ^ 2 *
            Ring.inverse ((f2 ^ 3 * Ring.inverse (f1 * f4)) ^ 2)) *
          (f1 ^ 2 * f2 ^ 6 * f12 ^ 2)
        = (f1 * Ring.inverse f1) ^ 2 * ((f3 * f12) * Ring.inverse (f3 * f12)) ^ 2 * f6 ^ 6 *
            (Ring.inverse (f2 ^ 3 * Ring.inverse (f1 * f4)) ^ 2 * f2 ^ 6) := by
          rw [← Ring.inverse_pow (r := f1),
            Ring.inverse_pow (r := f2 ^ 3 * Ring.inverse (f1 * f4))]; ring
      _ = f6 ^ 6 * (f1 * f4) ^ 2 := by
          rw [hi1, hi312, hinv_sq, one_pow, one_mul, one_mul]
      _ = f4 ^ 2 * f6 ^ 6 * ((f2 ^ 6 * f12 ^ 2) * Ring.inverse (f2 ^ 6 * f12 ^ 2)) * f1 ^ 2 := by
          rw [hi212]; ring
      _ = f4 ^ 2 * f6 ^ 6 * Ring.inverse (f2 ^ 6 * f12 ^ 2) * (f1 ^ 2 * f2 ^ 6 * f12 ^ 2) := by
          ring
  have hsq_diff : X ^ 2 * (O ^ 2 - R ^ 2) = 0 := by
    have h1 := hprod_neg
    rw [hneg, hsplit] at h1
    have hE2_sub : E ^ 2 - f4 ^ 2 * f6 ^ 6 * Ring.inverse (f2 ^ 6 * f12 ^ 2) = X ^ 2 * R ^ 2 := by
      refine (((isUnit_eulerProd_pow 2 (NeZero.ne 2) 10).mul
        (isUnit_eulerProd_pow 8 (NeZero.ne 8) 2)).mul
        (isUnit_eulerProd_pow 12 (NeZero.ne 12) 2) |>.mul
        (isUnit_eulerProd_pow 24 (NeZero.ne 24) 2)).mul_left_cancel
        (a := f2 ^ 10 * f8 ^ 2 * f12 ^ 2 * f24 ^ 2) ?_
      have hiR : (f2 ^ 4 * f12) * Ring.inverse (f2 ^ 4 * f12) = 1 :=
        Ring.mul_inverse_cancel _ ((isUnit_eulerProd_pow 2 _ 4).mul (isUnit_eulerProd ℤ 12 _))
      have hiE : (f2 ^ 5 * f8 * f24) * Ring.inverse (f2 ^ 5 * f8 * f24) = 1 :=
        Ring.mul_inverse_cancel _ (((isUnit_eulerProd_pow 2 _ 5).mul (isUnit_eulerProd ℤ 8 _)).mul
          (isUnit_eulerProd ℤ 24 _))
      have hi212 : (f2 ^ 6 * f12 ^ 2) * Ring.inverse (f2 ^ 6 * f12 ^ 2) = 1 :=
        Ring.mul_inverse_cancel _ ((isUnit_eulerProd_pow 2 _ 6).mul (isUnit_eulerProd_pow 12 _ 2))
      have hL : f2 ^ 10 * f8 ^ 2 * f12 ^ 2 * f24 ^ 2 *
          (E ^ 2 - f4 ^ 2 * f6 ^ 6 * Ring.inverse (f2 ^ 6 * f12 ^ 2)) =
          f4 ^ 2 * f6 ^ 2 * (f4 ^ 6 * f12 ^ 6 - f2 ^ 4 * f6 ^ 4 * f8 ^ 2 * f24 ^ 2) := by
        dsimp only [E]
        calc f2 ^ 10 * f8 ^ 2 * f12 ^ 2 * f24 ^ 2 *
              ((f4 ^ 4 * f6 * f12 ^ 2 * Ring.inverse (f2 ^ 5 * f8 * f24)) ^ 2 -
                f4 ^ 2 * f6 ^ 6 * Ring.inverse (f2 ^ 6 * f12 ^ 2))
            = f4 ^ 8 * f6 ^ 2 * f12 ^ 6 *
                ((f2 ^ 5 * f8 * f24) * Ring.inverse (f2 ^ 5 * f8 * f24)) ^ 2 -
                f2 ^ 4 * f4 ^ 2 * f6 ^ 6 * f8 ^ 2 * f24 ^ 2 *
                  ((f2 ^ 6 * f12 ^ 2) * Ring.inverse (f2 ^ 6 * f12 ^ 2)) := by ring
          _ = f4 ^ 2 * f6 ^ 2 * (f4 ^ 6 * f12 ^ 6 - f2 ^ 4 * f6 ^ 4 * f8 ^ 2 * f24 ^ 2) := by
              rw [hiE, hi212, one_pow, mul_one, mul_one]; ring
      have hR : f2 ^ 10 * f8 ^ 2 * f12 ^ 2 * f24 ^ 2 * (X ^ 2 * R ^ 2) =
          f4 ^ 2 * f6 ^ 2 * ((4 : ℕ) • (X ^ 2 * f2 ^ 2 * f6 ^ 2 * f8 ^ 4 * f24 ^ 4)) := by
        dsimp only [R]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        calc f2 ^ 10 * f8 ^ 2 * f12 ^ 2 * f24 ^ 2 *
              (X ^ 2 * (2 * (f4 * f6 ^ 2 * f8 * f24 * Ring.inverse (f2 ^ 4 * f12))) ^ 2)
            = f4 ^ 2 * f6 ^ 2 * (4 * (X ^ 2 * f2 ^ 2 * f6 ^ 2 * f8 ^ 4 * f24 ^ 4)) *
                ((f2 ^ 4 * f12) * Ring.inverse (f2 ^ 4 * f12)) ^ 2 := by ring
          _ = f4 ^ 2 * f6 ^ 2 * (4 * (X ^ 2 * f2 ^ 2 * f6 ^ 2 * f8 ^ 4 * f24 ^ 4)) := by
              rw [hiR, one_pow, mul_one]
      rw [hL, hR, hdiff]
    have hE2 : E ^ 2 - X ^ 2 * O ^ 2 = f4 ^ 2 * f6 ^ 6 * Ring.inverse (f2 ^ 6 * f12 ^ 2) := by
      calc E ^ 2 - X ^ 2 * O ^ 2 = (E + X * O) * (E - X * O) := by ring
        _ = f4 ^ 2 * f6 ^ 6 * Ring.inverse (f2 ^ 6 * f12 ^ 2) := h1
    calc X ^ 2 * (O ^ 2 - R ^ 2)
        = (E ^ 2 - (E ^ 2 - X ^ 2 * O ^ 2)) - X ^ 2 * R ^ 2 := by ring
      _ = (E ^ 2 - f4 ^ 2 * f6 ^ 6 * Ring.inverse (f2 ^ 6 * f12 ^ 2)) - X ^ 2 * R ^ 2 := by
          rw [hE2]
      _ = X ^ 2 * R ^ 2 - X ^ 2 * R ^ 2 := by rw [hE2_sub]
      _ = 0 := sub_self _
  have hOR : O = R := by
    have hprod0 : (O - R) * (O + R) = 0 := by
      have hX2 : (X : ℤ⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero 2 X_ne_zero
      have hfac : X ^ 2 * ((O - R) * (O + R)) = 0 := by
        calc X ^ 2 * ((O - R) * (O + R)) = X ^ 2 * (O ^ 2 - R ^ 2) := by ring
          _ = 0 := hsq_diff
      exact (mul_eq_zero.mp hfac).resolve_left hX2
    have hne : O + R ≠ 0 := by
      intro h0
      have hcc := congrArg (constantCoeff (R := ℤ)) h0
      have hcc_O : constantCoeff O = 2 := by
        have hinv1 : constantCoeff (Ring.inverse (f2 ^ 6 * f8 ^ 2 * f12 ^ 2)) = 1 := by
          have hu : IsUnit (f2 ^ 6 * f8 ^ 2 * f12 ^ 2) :=
            ((isUnit_eulerProd_pow 2 (NeZero.ne 2) 6).mul
              (isUnit_eulerProd_pow 8 (NeZero.ne 8) 2)).mul
              (isUnit_eulerProd_pow 12 (NeZero.ne 12) 2)
          have hm := congrArg constantCoeff (Ring.mul_inverse_cancel _ hu)
          simp only [f2, f8, f12, map_mul, map_pow, constantCoeff_eulerProd, one_pow, mul_one,
            one_mul, map_one] at hm
          exact hm
        have hinv2 :
            constantCoeff (Ring.inverse (f2 ^ 2 * f4 ^ 2 * f6 ^ 4 * f24 ^ 2)) = 1 := by
          have hu : IsUnit (f2 ^ 2 * f4 ^ 2 * f6 ^ 4 * f24 ^ 2) :=
            (((isUnit_eulerProd_pow 2 (NeZero.ne 2) 2).mul
              (isUnit_eulerProd_pow 4 (NeZero.ne 4) 2)).mul
              (isUnit_eulerProd_pow 6 (NeZero.ne 6) 4)).mul
              (isUnit_eulerProd_pow 24 (NeZero.ne 24) 2)
          have hm := congrArg constantCoeff (Ring.mul_inverse_cancel _ hu)
          simp only [f2, f4, f6, f24, map_mul, map_pow, constantCoeff_eulerProd, one_pow, mul_one,
            one_mul, map_one] at hm
          exact hm
        dsimp only [O]
        simp only [f4, f8, f12, f24, map_add, map_mul, map_pow, constantCoeff_eulerProd,
          one_pow, mul_one, hinv1, hinv2]
        norm_num
      have hcc_R : constantCoeff R = 2 := by
        have hinv : constantCoeff (Ring.inverse (f2 ^ 4 * f12)) = 1 := by
          have hu : IsUnit (f2 ^ 4 * f12) :=
            (isUnit_eulerProd_pow 2 (NeZero.ne 2) 4).mul (isUnit_eulerProd ℤ 12 (NeZero.ne 12))
          have hm := congrArg constantCoeff (Ring.mul_inverse_cancel _ hu)
          simp only [f2, f12, map_mul, map_pow, constantCoeff_eulerProd, one_pow, mul_one,
            one_mul, map_one] at hm
          exact hm
        dsimp only [R]
        simp only [f4, f6, f8, f24, map_mul, map_pow, map_nsmul, constantCoeff_eulerProd,
          one_pow, mul_one, hinv]
        norm_num
      rw [map_add, hcc_O, hcc_R, map_zero] at hcc
      norm_num at hcc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hne)
  rw [hsplit, hOR]
  dsimp only [E, R]
  rw [mul_smul_comm]

/-- **Lemma 2.1, Equation (1)** (`\label{lemma1}`, `\eqref{lemma1.1}`):
$\frac{f_3^2}{f_1^2} = \frac{f_4^4 f_6 f_{12}^2}{f_2^5 f_8 f_{24}} +
2 q \frac{f_4 f_6^2 f_8 f_{24}}{f_2^4 f_{12}}$. -/
theorem eulerProd_three_sq_mul_inv_sq_two_dissection (R : Type*) [CommRing R] :
    eulerProd R 3 (NeZero.ne 3) ^ 2 * Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 2) =
      eulerProd R 4 (NeZero.ne 4) ^ 4 * eulerProd R 6 (NeZero.ne 6) *
          eulerProd R 12 (NeZero.ne 12) ^ 2 *
          Ring.inverse (eulerProd R 2 (NeZero.ne 2) ^ 5 * eulerProd R 8 (NeZero.ne 8) *
            eulerProd R 24 (NeZero.ne 24)) +
        (2 : ℕ) • (X * (eulerProd R 4 (NeZero.ne 4) * eulerProd R 6 (NeZero.ne 6) ^ 2 *
          eulerProd R 8 (NeZero.ne 8) * eulerProd R 24 (NeZero.ne 24) *
          Ring.inverse (eulerProd R 2 (NeZero.ne 2) ^ 4 * eulerProd R 12 (NeZero.ne 12)))) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    eulerProd_three_sq_mul_inv_sq_two_dissection_int
  simp only [map_mul, map_pow, map_add, map_nsmul, map_X, map_eulerProd,
    map_ringInverse_of_isUnit _ (isUnit_eulerProd_pow 1 _ 2),
    map_ringInverse_of_isUnit _ (((isUnit_eulerProd_pow 2 _ 5).mul (isUnit_eulerProd ℤ 8 _)).mul
      (isUnit_eulerProd ℤ 24 _)),
    map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 2 _ 4).mul (isUnit_eulerProd ℤ 12 _))] at h
  exact h

end Lemma2_1

end Papers.arxiv_2506_07704
