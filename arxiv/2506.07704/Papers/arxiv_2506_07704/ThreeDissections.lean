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

public import Papers.arxiv_2506_07704.TwoDissections
public import Papers.arxiv_2506_07704.PrimeDissections

/-!
# Three-Dissection Identities for Theta Products

Establishes the $3$-dissections of $\psi(q) = f_2^2 / f_1$, $\varphi(-q) = f_1^2 / f_2$, and
$f_2 / f_1^2$, together with $3$-dissection projection helpers used in Lemma 2.6 and Section 1
of Nadji and Ahmia, *On the arithmetic properties of partitions into parts simultaneously
$4$-regular and $9$-distinct* (`arXiv:2506.07704`).
-/

@[expose] public section

namespace Papers.arxiv_2506_07704

open Finset PowerSeries PowerSeries.WithPiTopology QAnalogue

section ThreeDissections

private lemma rescale_expand {R : Type*} [CommRing R] (a : R) {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    rescale a (expand k hk f) = expand k hk (rescale (a ^ k) f) := by
  ext n
  simp only [coeff_rescale, coeff_expand]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk), pow_mul]
  · ring

private lemma coeff_mul_eq_of_le {R : Type*} [CommRing R] {f₁ g₁ f₂ g₂ : R⟦X⟧} {N : ℕ}
    (h1 : ∀ n ≤ N, coeff n f₁ = coeff n g₁) (h2 : ∀ n ≤ N, coeff n f₂ = coeff n g₂) :
    ∀ n ≤ N, coeff n (f₁ * f₂) = coeff n (g₁ * g₂) := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma coeff_pow_eq_of_le {R : Type*} [CommRing R] {f g : R⟦X⟧} {N : ℕ}
    (h : ∀ n ≤ N, coeff n f = coeff n g) (k : ℕ) :
    ∀ n ≤ N, coeff n (f ^ k) = coeff n (g ^ k) := by
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    simpa only [pow_succ] using coeff_mul_eq_of_le ih h

lemma dissect_three_zero_three_part {R : Type*} [CommRing R] (A B C : R⟦X⟧) :
    dissect 3 0
      (expand 3 (NeZero.ne 3) A + X * expand 3 (NeZero.ne 3) B +
        X ^ 2 * expand 3 (NeZero.ne 3) C) = A := by
  ext n
  rw [coeff_dissect, map_add, map_add, add_zero, coeff_expand_mul]
  have h1 : coeff (3 * n) (X * expand 3 (NeZero.ne 3) B) = 0 := by
    rcases n with _ | m
    · simp [coeff_mul]
    · rw [coeff_mul, Finset.sum_eq_zero]
      intro p hp
      have hp' := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 1
      · have hndvd : ¬ 3 ∣ p.2 := by omega
        simp [coeff_expand, hndvd]
      · simp [coeff_X, hp1]
  have h2 : coeff (3 * n) (X ^ 2 * expand 3 (NeZero.ne 3) C) = 0 := by
    rw [coeff_mul, Finset.sum_eq_zero]
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 2
    · have hndvd : ¬ 3 ∣ p.2 := by omega
      simp [coeff_expand, hndvd]
    · simp [coeff_X_pow, hp1]
  rw [h1, h2, add_zero, add_zero]

lemma dissect_three_one_three_part {R : Type*} [CommRing R] (A B C : R⟦X⟧) :
    dissect 3 1
      (expand 3 (NeZero.ne 3) A + X * expand 3 (NeZero.ne 3) B +
        X ^ 2 * expand 3 (NeZero.ne 3) C) = B := by
  ext n
  rw [coeff_dissect, map_add, map_add]
  have h0 : coeff (3 * n + 1) (expand 3 (NeZero.ne 3) A) = 0 := by
    rw [coeff_expand]; exact ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ by omega
  have h1 : coeff (3 * n + 1) (X * expand 3 (NeZero.ne 3) B) = coeff n B := by
    rw [coeff_mul, Finset.sum_eq_single (1, 3 * n)]
    · simp [coeff_X, coeff_expand, Nat.mul_div_cancel_left n (by decide : 0 < 3)]
    · intro p hp hp1
      have hp' := Finset.mem_antidiagonal.mp hp
      have hp1' : p.1 ≠ 1 := fun h ↦ hp1 (Prod.ext h (by omega))
      simp [coeff_X, hp1']
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  have h2 : coeff (3 * n + 1) (X ^ 2 * expand 3 (NeZero.ne 3) C) = 0 := by
    rw [coeff_mul, Finset.sum_eq_zero]
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 2
    · have hndvd : ¬ 3 ∣ p.2 := by omega
      simp [coeff_expand, hndvd]
    · simp [coeff_X_pow, hp1]
  rw [h0, h1, h2, zero_add, add_zero]

lemma dissect_three_two_three_part {R : Type*} [CommRing R] (A B C : R⟦X⟧) :
    dissect 3 2
      (expand 3 (NeZero.ne 3) A + X * expand 3 (NeZero.ne 3) B +
        X ^ 2 * expand 3 (NeZero.ne 3) C) = C := by
  ext n
  rw [coeff_dissect, map_add, map_add]
  have h0 : coeff (3 * n + 2) (expand 3 (NeZero.ne 3) A) = 0 := by
    rw [coeff_expand]; exact ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ by omega
  have h1 : coeff (3 * n + 2) (X * expand 3 (NeZero.ne 3) B) = 0 := by
    rw [coeff_mul, Finset.sum_eq_zero]
    intro p hp
    have hp' := Finset.mem_antidiagonal.mp hp
    by_cases hp1 : p.1 = 1
    · have hndvd : ¬ 3 ∣ p.2 := by omega
      simp [coeff_expand, hndvd]
    · simp [coeff_X, hp1]
  have h2 : coeff (3 * n + 2) (X ^ 2 * expand 3 (NeZero.ne 3) C) = coeff n C := by
    rw [coeff_mul, Finset.sum_eq_single (2, 3 * n)]
    · simp [coeff_X_pow, coeff_expand, Nat.mul_div_cancel_left n (by decide : 0 < 3)]
    · intro p hp hp1
      have hp' := Finset.mem_antidiagonal.mp hp
      have hp1' : p.1 ≠ 2 := fun h ↦ hp1 (Prod.ext h (by omega))
      simp [coeff_X_pow, hp1']
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  rw [h0, h1, h2, zero_add, zero_add]

private lemma ramanujanF_six_three_eq_eulerProd :
    ramanujanF ((X : ℤ⟦X⟧) ^ 6) (X ^ 3) =
      eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9) ^ 2 *
        Ring.inverse (eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have ha : constantCoeff ((X : ℤ⟦X⟧) ^ 6) = 0 := by simp
  have hb : constantCoeff ((X : ℤ⟦X⟧) ^ 3) = 0 := by simp
  rw [ramanujanF_eq_tprod ha hb]
  have hab : (X : ℤ⟦X⟧) ^ 6 * X ^ 3 = X ^ 9 := by ring
  have h9p : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 9) ^ (n + 1))) = eulerProd ℤ 9 (NeZero.ne 9) := by
    rw [eulerProd_eq_tprod 9 (NeZero.ne 9)]
    refine tprod_congr fun n ↦ ?_
    rw [← pow_mul]
  rw [hab, h9p]
  have h1 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 6 * (X ^ 9) ^ n)) *
      (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 3 * (X ^ 9) ^ n)) *
      (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (9 * (n + 1)))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (n + 1))) := by
    have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
      (g := fun i : ℕ ↦ 1 + (X : ℤ⟦X⟧) ^ (3 * (i + 1)))
      (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [add_sub_cancel_left]
        exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)⟩)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
    rw [h]
    have ha0 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (3 * n + 0 + 1)))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 3 * (X ^ 9) ^ n) := by
      refine tprod_congr fun n ↦ ?_; rw [← pow_mul, ← pow_add]; congr 2; omega
    have ha1 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (3 * n + 1 + 1)))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 6 * (X ^ 9) ^ n) := by
      refine tprod_congr fun n ↦ ?_; rw [← pow_mul, ← pow_add]; congr 2; omega
    have ha2 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (3 * n + 2 + 1)))) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (9 * (n + 1))) := by
      refine tprod_congr fun n ↦ ?_; congr 2; omega
    rw [ha0, ha1, ha2]; ring
  have hadd3 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (n + 1)))) *
      eulerProd ℤ 3 (NeZero.ne 3) = eulerProd ℤ 6 (NeZero.ne 6) := by
    rw [eulerProd_eq_tprod 3 (NeZero.ne 3), eulerProd_eq_tprod 6 (NeZero.ne 6),
      ← Multipliable.tprod_mul
        (hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
          rw [add_sub_cancel_left]
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
          exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)).multipliable
        (hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
          rw [sub_sub_cancel_left]
          have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
          exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))).multipliable]
    refine tprod_congr fun n ↦ ?_; ring_nf
  have hadd9 : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (9 * (n + 1)))) *
      eulerProd ℤ 9 (NeZero.ne 9) = eulerProd ℤ 18 (NeZero.ne 18) := by
    have h := congrArg (expand 3 (NeZero.ne 3)) hadd3
    rw [map_mul, expand_eulerProd_eq _ _ (NeZero.ne 9) rfl,
      expand_eulerProd_eq _ _ (NeZero.ne 18) rfl,
      expand_tprod (hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
        rw [add_sub_cancel_left]
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
        exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)).multipliable] at h
    have hexp : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (9 * (n + 1)))) =
        ∏' i : ℕ, expand 3 (NeZero.ne 3) (1 + (X : ℤ⟦X⟧) ^ (3 * (i + 1))) := by
      refine tprod_congr fun n ↦ ?_
      rw [map_add, map_one, map_pow, expand_X, ← pow_mul]; congr 2; omega
    rw [hexp]
    exact h
  have hu318 : IsUnit (eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18)) :=
    (isUnit_eulerProd ℤ 3 _).mul (isUnit_eulerProd ℤ 18 _)
  refine hu318.mul_right_cancel ?_
  calc (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 6 * (X ^ 9) ^ n)) *
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 3 * (X ^ 9) ^ n)) *
        eulerProd ℤ 9 (NeZero.ne 9) *
        (eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18))
      = ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 6 * (X ^ 9) ^ n)) *
          (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 3 * (X ^ 9) ^ n)) *
          ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (9 * (n + 1)))) * eulerProd ℤ 9 (NeZero.ne 9))) *
          eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 9 (NeZero.ne 9) := by
          rw [hadd9]; ring
    _ = ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (3 * (n + 1)))) * eulerProd ℤ 3 (NeZero.ne 3)) *
          eulerProd ℤ 9 (NeZero.ne 9) ^ 2 := by rw [← h1]; ring
    _ = eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9) ^ 2 := by rw [hadd3]
    _ = eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9) ^ 2 *
          Ring.inverse (eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18)) *
          (eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18)) := by
          rw [mul_assoc (eulerProd ℤ 6 _ * eulerProd ℤ 9 _ ^ 2),
            Ring.inverse_mul_cancel _ hu318, mul_one]

private lemma ramanujanF_fifteen_three_eq_eulerProd :
    ramanujanF (-(X : ℤ⟦X⟧) ^ 15) (-X ^ 3) =
      eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18) ^ 2 *
        Ring.inverse (eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have ha : constantCoeff (-(X : ℤ⟦X⟧) ^ 15) = 0 := by simp
  have hb : constantCoeff (-(X : ℤ⟦X⟧) ^ 3) = 0 := by simp
  rw [ramanujanF_eq_tprod ha hb]
  have hab : (-(X : ℤ⟦X⟧) ^ 15) * (-X ^ 3) = X ^ 18 := by ring
  have h18p : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 18) ^ (n + 1))) = eulerProd ℤ 18 (NeZero.ne 18) := by
    rw [eulerProd_eq_tprod 18 (NeZero.ne 18)]
    refine tprod_congr fun n ↦ ?_
    rw [← pow_mul]
  rw [hab, h18p]
  have hsplit3 := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 6)
    (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (3 * (i + 1)))
    (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
    ← eulerProd_eq_tprod 3 (NeZero.ne 3)] at hsplit3
  have hsplit6 := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
    (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (6 * (i + 1)))
    (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
    ← eulerProd_eq_tprod 6 (NeZero.ne 6)] at hsplit6
  have hsplit9 := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 2)
    (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (9 * (i + 1)))
    (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩)
  rw [Finset.prod_range_succ, Finset.prod_range_one,
    ← eulerProd_eq_tprod 9 (NeZero.ne 9)] at hsplit9
  have h0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * (6 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 3) * (X ^ 18) ^ n) := by
    refine tprod_congr fun n ↦ ?_
    have hexp : 3 * (6 * n + 0 + 1) = 3 + 18 * n := by omega
    rw [hexp, pow_add, pow_mul, neg_mul, sub_eq_add_neg]
  have h1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * (6 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * (3 * n + 0 + 1))) := by
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  have h2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * (6 * n + 2 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (9 * (2 * n + 0 + 1))) := by
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  have h3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * (6 * n + 3 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * (3 * n + 1 + 1))) := by
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  have h4 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * (6 * n + 4 + 1)))) =
      ∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 15) * (X ^ 18) ^ n) := by
    refine tprod_congr fun n ↦ ?_
    have hexp : 3 * (6 * n + 4 + 1) = 15 + 18 * n := by omega
    rw [hexp, pow_add, pow_mul, neg_mul, sub_eq_add_neg]
  have h5 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (3 * (6 * n + 5 + 1)))) =
      eulerProd ℤ 18 (NeZero.ne 18) := by
    rw [eulerProd_eq_tprod 18 (NeZero.ne 18)]
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  have h6_2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * (3 * n + 2 + 1)))) =
      eulerProd ℤ 18 (NeZero.ne 18) := by
    rw [eulerProd_eq_tprod 18 (NeZero.ne 18)]
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  have h9_1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (9 * (2 * n + 1 + 1)))) =
      eulerProd ℤ 18 (NeZero.ne 18) := by
    rw [eulerProd_eq_tprod 18 (NeZero.ne 18)]
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  rw [h0, h1, h2, h3, h4, h5] at hsplit3
  rw [h6_2] at hsplit6
  rw [h9_1] at hsplit9
  have hu69 : IsUnit (eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9)) :=
    (isUnit_eulerProd ℤ 6 _).mul (isUnit_eulerProd ℤ 9 _)
  refine hu69.mul_right_cancel ?_
  calc (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 15) * (X ^ 18) ^ n)) *
        (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 3) * (X ^ 18) ^ n)) *
        eulerProd ℤ 18 (NeZero.ne 18) *
        (eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9))
      = (((∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 3) * (X ^ 18) ^ n)) *
            (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * (3 * n + 0 + 1)))) *
            (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (9 * (2 * n + 0 + 1)))) *
            (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (6 * (3 * n + 1 + 1)))) *
            (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧) ^ 15) * (X ^ 18) ^ n))) *
          eulerProd ℤ 18 (NeZero.ne 18)) * eulerProd ℤ 18 (NeZero.ne 18) ^ 2 := by
          rw [hsplit6, hsplit9]; ring
    _ = eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18) ^ 2 := by rw [← hsplit3]
    _ = eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18) ^ 2 *
          (Ring.inverse (eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9)) *
            (eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9))) := by
          rw [Ring.inverse_mul_cancel _ hu69, mul_one]
    _ = eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18) ^ 2 *
          Ring.inverse (eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9)) *
          (eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9)) := by ring

private lemma ramanujanF_neg_X_neg_X_eq :
    ramanujanF (-(X : ℤ⟦X⟧)) (-X) =
      eulerProd ℤ 1 (NeZero.ne 1) ^ 2 * Ring.inverse (eulerProd ℤ 2 (NeZero.ne 2)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [ramanujanF_eq_tprod (by simp) (by simp)]
  have hXX : (-(X : ℤ⟦X⟧)) * (-X) = X ^ 2 := by ring
  have h2p : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 2) ^ (n + 1))) = eulerProd ℤ 2 (NeZero.ne 2) := by
    rw [eulerProd_eq_tprod 2 (NeZero.ne 2)]
    refine tprod_congr fun n ↦ ?_
    rw [← pow_mul]
  rw [hXX, h2p]
  have hodd : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧)) * (X ^ 2) ^ n)) *
      eulerProd ℤ 2 (NeZero.ne 2) = eulerProd ℤ 1 (NeZero.ne 1) := by
    have h := tprod_one_sub_odd_mul_expand_two (R := ℤ)
    rw [← eulerProd_def, ← eulerProd_one] at h
    have h1 : (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧)) * (X ^ 2) ^ n)) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1)) := by
      refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
    rw [h1]
    exact h
  have hu2 : IsUnit (eulerProd ℤ 2 (NeZero.ne 2)) := isUnit_eulerProd ℤ 2 _
  refine hu2.mul_right_cancel ?_
  calc (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧)) * (X ^ 2) ^ n)) *
        (∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧)) * (X ^ 2) ^ n)) *
        eulerProd ℤ 2 (NeZero.ne 2) * eulerProd ℤ 2 (NeZero.ne 2)
      = ((∏' n : ℕ, (1 + (-(X : ℤ⟦X⟧)) * (X ^ 2) ^ n)) * eulerProd ℤ 2 (NeZero.ne 2)) ^ 2 := by ring
    _ = eulerProd ℤ 1 (NeZero.ne 1) ^ 2 := by rw [hodd]
    _ = eulerProd ℤ 1 (NeZero.ne 1) ^ 2 * Ring.inverse (eulerProd ℤ 2 (NeZero.ne 2)) *
          eulerProd ℤ 2 (NeZero.ne 2) := by
          rw [mul_assoc, Ring.inverse_mul_cancel _ hu2, mul_one]

/-- $3$-dissection of
$\psi(q) = \frac{f_2^2}{f_1} = \frac{f_6 f_9^2}{f_3 f_{18}} + q \frac{f_{18}^2}{f_9}$. -/
lemma ramanujanPsi_three_dissection_int :
    ramanujanPsi ℤ =
      eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9) ^ 2 *
          Ring.inverse (eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18)) +
        (X : ℤ⟦X⟧) * (eulerProd ℤ 18 (NeZero.ne 18) ^ 2 *
          Ring.inverse (eulerProd ℤ 9 (NeZero.ne 9))) := by
  have h := ramanujanPsi_prime_dissection ℤ Nat.prime_three (by decide)
  rw [Finset.range_one, Finset.sum_singleton] at h
  simp only [Nat.zero_mul, zero_add, Nat.zero_div, pow_zero, pow_one, one_mul, Nat.reducePow,
    Nat.reduceSub, Nat.reduceDiv] at h
  rw [ramanujanF_six_three_eq_eulerProd] at h
  rw [h]
  congr 2
  have hmul := congrArg (expand 9 (NeZero.ne 9)) (@pentagonalSeries_mul_ramanujanPsi ℤ _)
  rw [map_mul, map_pow, ← eulerProd_def, ← eulerProd_def,
    expand_eulerProd_eq (R := ℤ) (NeZero.ne 9) (NeZero.ne 2) (NeZero.ne 18) (by decide)] at hmul
  refine (isUnit_eulerProd ℤ 9 (NeZero.ne 9)).mul_left_cancel ?_
  rw [hmul, mul_left_comm, Ring.mul_inverse_cancel _ (isUnit_eulerProd ℤ 9 (NeZero.ne 9)), mul_one]

/-- $3$-dissection of $\varphi(-q) = \frac{f_1^2}{f_2} =
$\frac{f_9^2}{f_{18}} - 2 q \frac{f_3 f_{18}^2}{f_6 f_9}$. -/
theorem eulerProd_one_sq_mul_inv_two_three_dissection (R : Type*) [CommRing R] :
    eulerProd R 1 (NeZero.ne 1) ^ 2 * Ring.inverse (eulerProd R 2 (NeZero.ne 2)) =
      eulerProd R 9 (NeZero.ne 9) ^ 2 * Ring.inverse (eulerProd R 18 (NeZero.ne 18)) -
        (2 : ℕ) • (X * (eulerProd R 3 (NeZero.ne 3) * eulerProd R 18 (NeZero.ne 18) ^ 2 *
          Ring.inverse (eulerProd R 6 (NeZero.ne 6) * eulerProd R 9 (NeZero.ne 9)))) := by
  suffices hint : eulerProd ℤ 1 (NeZero.ne 1) ^ 2 * Ring.inverse (eulerProd ℤ 2 (NeZero.ne 2)) =
      eulerProd ℤ 9 (NeZero.ne 9) ^ 2 * Ring.inverse (eulerProd ℤ 18 (NeZero.ne 18)) -
        (2 : ℕ) • (X * (eulerProd ℤ 3 (NeZero.ne 3) * eulerProd ℤ 18 (NeZero.ne 18) ^ 2 *
          Ring.inverse (eulerProd ℤ 6 (NeZero.ne 6) * eulerProd ℤ 9 (NeZero.ne 9)))) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hint
    simp only [map_sub, map_mul, map_pow, map_nsmul, map_X, map_eulerProd,
      map_ringInverse_of_isUnit _ (isUnit_eulerProd ℤ 2 _),
      map_ringInverse_of_isUnit _ (isUnit_eulerProd ℤ 18 _),
      map_ringInverse_of_isUnit _ ((isUnit_eulerProd ℤ 6 _).mul (isUnit_eulerProd ℤ 9 _))] at h
    exact h
  rw [← ramanujanF_neg_X_neg_X_eq, ← ramanujanF_fifteen_three_eq_eulerProd]
  have hexp9 : eulerProd ℤ 9 (NeZero.ne 9) ^ 2 * Ring.inverse (eulerProd ℤ 18 (NeZero.ne 18)) =
      expand 9 (NeZero.ne 9) (ramanujanF (-(X : ℤ⟦X⟧)) (-X)) := by
    rw [ramanujanF_neg_X_neg_X_eq, map_mul, map_pow,
      expand_eulerProd_eq (NeZero.ne 9) (NeZero.ne 1) (NeZero.ne 9) (mul_one 9),
      expand_ringInverse_of_isUnit (NeZero.ne 9) (isUnit_eulerProd ℤ 2 _),
      expand_eulerProd_eq (NeZero.ne 9) (NeZero.ne 2) (NeZero.ne 18) (by decide)]
  rw [hexp9]
  ext N
  rw [map_sub, coeff_expand]
  set B : ℤ := (N : ℤ) + 2
  have hB : B = (N : ℤ) + 2 := rfl
  have hL := coeff_ramanujanF_neg_card (a := 1) (b := 1) (B := B) (n := N)
    (by decide) (by decide) (by omega)
  simp only [pow_one, Nat.cast_one, one_mul] at hL
  rw [hL]
  have hquad1 : ∀ k : ℤ, k * (k + 1) / 2 + k * (k - 1) / 2 = k ^ 2 := by
    intro k; have := int_two_mul_tri k; have := int_two_mul_tri_pred k; linarith
  simp_rw [hquad1]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc (-B - 1) B).filter fun k : ℤ ↦ k ^ 2 = (N : ℤ)) (fun k : ℤ ↦ (3 : ℤ) ∣ k)]
  have hdiv3 : ∑ k ∈ ((Finset.Icc (-B - 1) B).filter fun k : ℤ ↦ k ^ 2 = (N : ℤ)).filter
        (fun k : ℤ ↦ (3 : ℤ) ∣ k), (k.negOnePow : ℤ) =
      if 9 ∣ N then coeff (N / 9) (ramanujanF (-(X : ℤ⟦X⟧)) (-X)) else 0 := by
    split_ifs with h9
    · obtain ⟨M, rfl⟩ := h9
      rw [Nat.mul_div_cancel_left M (by decide)]
      have hM := coeff_ramanujanF_neg_card (a := 1) (b := 1) (B := B) (n := M)
        (by decide) (by decide) (by omega)
      simp only [pow_one, Nat.cast_one, one_mul] at hM
      rw [hM]
      simp_rw [hquad1]
      symm
      refine Finset.sum_bij (fun (m : ℤ) _ ↦ 3 * m) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter] at hm ⊢
        have hm_sq : m ^ 2 = (M : ℤ) := hm.2
        have hbox : 3 * m ∈ Finset.Icc (-B - 1) B := by
          rw [Finset.mem_Icc]
          rcases eq_or_ne M 0 with rfl | hM0
          · have : m = 0 := sq_eq_zero_iff.mp (by simpa using hm_sq); subst this; simp [B]
          · have hM1 : (1 : ℤ) ≤ M := by omega
            have hB9 : B = 9 * (M : ℤ) + 2 := by rw [hB]; push_cast; ring
            have h3m_sq : (3 * m) ^ 2 = 9 * (M : ℤ) := by linear_combination 9 * hm_sq
            constructor <;> nlinarith
        exact ⟨⟨hbox, by push_cast; linear_combination 9 * hm_sq⟩, dvd_mul_right 3 m⟩
      · intro m₁ _ m₂ _ h; omega
      · intro k hk
        simp only [Finset.mem_filter] at hk
        rcases hk.2 with ⟨m, hm_k⟩
        have hm_eq : m ^ 2 = (M : ℤ) := by
          have h1 := hk.1.2
          rw [hm_k] at h1
          push_cast at h1
          linarith
        have hm_box := Finset.mem_Icc.mp hk.1.1
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm_eq⟩,
          hm_k.symm⟩
      · intro m _
        congr 1; rw [Int.negOnePow_eq_iff]; exact ⟨-m, by ring⟩
    · rw [Finset.sum_eq_zero]
      intro k hk
      simp only [Finset.mem_filter] at hk
      rcases hk.2 with ⟨m, hm_k⟩
      exfalso; apply h9
      have hm_nonneg : 0 ≤ m ^ 2 := sq_nonneg m
      refine ⟨(m ^ 2).toNat, ?_⟩
      have h1 := hk.1.2
      rw [hm_k] at h1
      zify; rw [Int.toNat_of_nonneg hm_nonneg]; linarith
  rw [hdiv3, sub_eq_add_neg]
  congr 1
  rcases N with _ | M
  · have hsum0 : ∑ k ∈ ((Finset.Icc (-B - 1) B).filter fun k : ℤ ↦ k ^ 2 = ((0 : ℕ) : ℤ)).filter
        (fun k : ℤ ↦ ¬ (3 : ℤ) ∣ k), (k.negOnePow : ℤ) = 0 := by
      rw [Finset.sum_eq_zero]
      intro k hk
      simp only [Finset.mem_filter] at hk
      have : k = 0 := sq_eq_zero_iff.mp hk.1.2
      subst this; exact absurd ⟨0, rfl⟩ hk.2
    simp only [sub_eq_add_neg] at hsum0
    rw [hsum0, nsmul_eq_mul, Nat.cast_ofNat, coeff_ofNat_mul, coeff_mul, Finset.sum_eq_zero]
    · simp
    · intro ab hab
      have := Finset.mem_antidiagonal.mp hab
      simp [coeff_X, show ab.1 ≠ 1 by omega]
  · have hX_mul : ∀ P : ℤ⟦X⟧, coeff (M + 1) (X * P) = coeff M P := by
      intro P
      rw [coeff_mul, Finset.sum_eq_single (1, M)]
      · simp [coeff_X]
      · intro ab hab hab1
        have := Finset.mem_antidiagonal.mp hab
        have h1 : ab.1 ≠ 1 := fun h ↦ hab1 (Prod.ext h (by omega))
        simp [coeff_X, h1]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
    rw [nsmul_eq_mul, Nat.cast_ofNat, coeff_ofNat_mul, hX_mul]
    have hR := coeff_ramanujanF_neg_card (a := 15) (b := 3) (B := B) (n := M)
      (by decide) (by decide) (by omega)
    simp only [Nat.cast_ofNat] at hR
    rw [hR]
    have hquad15 : ∀ m : ℤ,
        (15 : ℤ) * (m * (m + 1) / 2) + (3 : ℤ) * (m * (m - 1) / 2) = 9 * m ^ 2 + 6 * m := by
      intro m; have := int_two_mul_tri m; have := int_two_mul_tri_pred m; linarith
    simp_rw [hquad15]
    simp only [← sub_eq_add_neg]
    set S1 := ((Finset.Icc (-B - 1) B).filter fun k : ℤ ↦ k ^ 2 = ((M + 1 : ℕ) : ℤ)).filter
      (fun k : ℤ ↦ ¬ (3 : ℤ) ∣ k)
    set T := (Finset.Icc (-B - 1) B).filter fun m : ℤ ↦ 9 * m ^ 2 + 6 * m = (M : ℤ)
    rw [← Finset.sum_filter_add_sum_filter_not S1 (fun k : ℤ ↦ k % 3 = 1)]
    have hpart1 : ∑ k ∈ S1.filter (fun k : ℤ ↦ k % 3 = 1), (k.negOnePow : ℤ) =
        -(∑ m ∈ T, (m.negOnePow : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun (m : ℤ) _ ↦ 3 * m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, T, S1] at hm ⊢
        have hm_sq : m ^ 2 ≤ (M : ℤ) := by
          rcases le_or_gt m 0 with h | h <;> nlinarith [hm.2]
        have hbox : 3 * m + 1 ∈ Finset.Icc (-B - 1) B := by
          rw [Finset.mem_Icc]
          rcases eq_or_ne M 0 with rfl | hM0
          · have : m = 0 := sq_eq_zero_iff.mp (le_antisymm hm_sq (sq_nonneg m)); subst this
            simp only [mul_zero, zero_add, B]; omega
          · have hM1 : (1 : ℤ) ≤ M := by omega
            have hBM : B = (M : ℤ) + 3 := by rw [hB]; push_cast; ring
            have h3m1 : (3 * m + 1) ^ 2 = (M : ℤ) + 1 := by linear_combination hm.2
            constructor <;> nlinarith
        refine ⟨⟨⟨hbox, ?_⟩, fun ⟨r, hr⟩ ↦ by omega⟩, by omega⟩
        push_cast; linear_combination hm.2
      · intro m₁ _ m₂ _ h; omega
      · intro k hk
        simp only [Finset.mem_filter, S1] at hk
        set m := (k - 1) / 3
        have hk_eq : k = 3 * m + 1 := by omega
        have hm_eq : 9 * m ^ 2 + 6 * m = (M : ℤ) := by
          have hsq := hk.1.1.2; rw [hk_eq] at hsq; push_cast at hsq; linear_combination hsq
        have hbox_k := Finset.mem_Icc.mp hk.1.1.1
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm_eq⟩,
          hk_eq.symm⟩
      · intro m _
        have hpar : (3 * m + 1).negOnePow = -(m.negOnePow) := by
          rw [Int.negOnePow_succ, show (3 * m).negOnePow = m.negOnePow by
            rw [Int.negOnePow_eq_iff]; exact ⟨m, by ring⟩]
        exact_mod_cast hpar.symm
    have hpart2 : ∑ k ∈ S1.filter (fun k : ℤ ↦ ¬ k % 3 = 1), (k.negOnePow : ℤ) =
        -(∑ m ∈ T, (m.negOnePow : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun (m : ℤ) _ ↦ -3 * m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, T, S1] at hm ⊢
        have hm_sq : m ^ 2 ≤ (M : ℤ) := by
          rcases le_or_gt m 0 with h | h <;> nlinarith [hm.2]
        have hbox : -3 * m - 1 ∈ Finset.Icc (-B - 1) B := by
          rw [Finset.mem_Icc]
          rcases eq_or_ne M 0 with rfl | hM0
          · have : m = 0 := sq_eq_zero_iff.mp (le_antisymm hm_sq (sq_nonneg m)); subst this
            simp only [mul_zero, zero_sub, B]; omega
          · have hM1 : (1 : ℤ) ≤ M := by omega
            have hBM : B = (M : ℤ) + 3 := by rw [hB]; push_cast; ring
            have h3m1 : (-3 * m - 1) ^ 2 = (M : ℤ) + 1 := by linear_combination hm.2
            constructor <;> nlinarith
        refine ⟨⟨⟨hbox, ?_⟩, fun ⟨r, hr⟩ ↦ by omega⟩, by omega⟩
        push_cast; linear_combination hm.2
      · intro m₁ _ m₂ _ h; omega
      · intro k hk
        simp only [Finset.mem_filter, S1] at hk
        have hkmod : k % 3 = 2 := by omega
        set m := (-k - 1) / 3
        have hk_eq : k = -3 * m - 1 := by omega
        have hm_eq : 9 * m ^ 2 + 6 * m = (M : ℤ) := by
          have hsq := hk.1.1.2; rw [hk_eq] at hsq; push_cast at hsq; linear_combination hsq
        have hbox_k := Finset.mem_Icc.mp hk.1.1.1
        refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm_eq⟩,
          hk_eq.symm⟩
      · intro m _
        have hpar : (-3 * m - 1).negOnePow = -(m.negOnePow) := by
          have hsub : -3 * m - 1 = (-3 * m - 2) + 1 := by ring
          rw [hsub, Int.negOnePow_succ, show (-3 * m - 2).negOnePow = m.negOnePow by
            rw [Int.negOnePow_eq_iff]; exact ⟨-2 * m - 1, by ring⟩]
        exact_mod_cast hpar.symm
    rw [hpart1, hpart2]; ring

private structure Cyclo3 where
  re : ℤ
  im : ℤ
  deriving DecidableEq

private lemma Cyclo3.ext_iff (a b : Cyclo3) : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  cases a; cases b; simp

private instance instZeroCyclo3 : Zero Cyclo3 := ⟨⟨0, 0⟩⟩
private instance instOneCyclo3 : One Cyclo3 := ⟨⟨1, 0⟩⟩
private instance instAddCyclo3 : Add Cyclo3 := ⟨fun a b ↦ ⟨a.re + b.re, a.im + b.im⟩⟩
private instance instNegCyclo3 : Neg Cyclo3 := ⟨fun a ↦ ⟨-a.re, -a.im⟩⟩
private instance instSubCyclo3 : Sub Cyclo3 := ⟨fun a b ↦ ⟨a.re - b.re, a.im - b.im⟩⟩
private instance instMulCyclo3 : Mul Cyclo3 :=
  ⟨fun a b ↦ ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩⟩
private instance instNatCastCyclo3 : NatCast Cyclo3 := ⟨fun n ↦ ⟨n, 0⟩⟩
private instance instIntCastCyclo3 : IntCast Cyclo3 := ⟨fun n ↦ ⟨n, 0⟩⟩

private lemma Cyclo3.zero_re : (0 : Cyclo3).re = 0 := rfl
private lemma Cyclo3.zero_im : (0 : Cyclo3).im = 0 := rfl
private lemma Cyclo3.one_re : (1 : Cyclo3).re = 1 := rfl
private lemma Cyclo3.one_im : (1 : Cyclo3).im = 0 := rfl
private lemma Cyclo3.add_re (a b : Cyclo3) : (a + b).re = a.re + b.re := rfl
private lemma Cyclo3.add_im (a b : Cyclo3) : (a + b).im = a.im + b.im := rfl
private lemma Cyclo3.neg_re (a : Cyclo3) : (-a).re = -a.re := rfl
private lemma Cyclo3.neg_im (a : Cyclo3) : (-a).im = -a.im := rfl
private lemma Cyclo3.mul_re (a b : Cyclo3) : (a * b).re = a.re * b.re - a.im * b.im := rfl
private lemma Cyclo3.mul_im (a b : Cyclo3) :
    (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl

private instance instCommRingCyclo3 : CommRing Cyclo3 where
  add_assoc a b c := by
    rw [Cyclo3.ext_iff]; exact ⟨add_assoc _ _ _, add_assoc _ _ _⟩
  zero_add a := by
    rw [Cyclo3.ext_iff]; exact ⟨zero_add _, zero_add _⟩
  add_zero a := by
    rw [Cyclo3.ext_iff]; exact ⟨add_zero _, add_zero _⟩
  nsmul := nsmulRec
  add_comm a b := by
    rw [Cyclo3.ext_iff]; exact ⟨add_comm _ _, add_comm _ _⟩
  left_distrib a b c := by
    rw [Cyclo3.ext_iff]; simp only [Cyclo3.mul_re, Cyclo3.mul_im, Cyclo3.add_re, Cyclo3.add_im]
    exact ⟨by ring, by ring⟩
  right_distrib a b c := by
    rw [Cyclo3.ext_iff]; simp only [Cyclo3.mul_re, Cyclo3.mul_im, Cyclo3.add_re, Cyclo3.add_im]
    exact ⟨by ring, by ring⟩
  zero_mul a := by
    rw [Cyclo3.ext_iff]; simp only [Cyclo3.mul_re, Cyclo3.mul_im, Cyclo3.zero_re, Cyclo3.zero_im]
    exact ⟨by ring, by ring⟩
  mul_zero a := by
    rw [Cyclo3.ext_iff]; simp only [Cyclo3.mul_re, Cyclo3.mul_im, Cyclo3.zero_re, Cyclo3.zero_im]
    exact ⟨by ring, by ring⟩
  mul_assoc a b c := by
    rw [Cyclo3.ext_iff]; simp only [Cyclo3.mul_re, Cyclo3.mul_im]
    exact ⟨by ring, by ring⟩
  one_mul a := by
    rw [Cyclo3.ext_iff]; simp only [Cyclo3.mul_re, Cyclo3.mul_im, Cyclo3.one_re, Cyclo3.one_im]
    exact ⟨by ring, by ring⟩
  mul_one a := by
    rw [Cyclo3.ext_iff]; simp only [Cyclo3.mul_re, Cyclo3.mul_im, Cyclo3.one_re, Cyclo3.one_im]
    exact ⟨by ring, by ring⟩
  zsmul := zsmulRec
  neg_add_cancel a := by
    rw [Cyclo3.ext_iff]
    simp only [Cyclo3.add_re, Cyclo3.add_im, Cyclo3.neg_re, Cyclo3.neg_im,
      Cyclo3.zero_re, Cyclo3.zero_im]
    exact ⟨by ring, by ring⟩
  mul_comm a b := by
    rw [Cyclo3.ext_iff]; simp only [Cyclo3.mul_re, Cyclo3.mul_im]
    exact ⟨by ring, by ring⟩
  natCast_zero := rfl
  natCast_succ _ := rfl
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl

private def omegaC : Cyclo3 := ⟨0, 1⟩

private lemma omegaC_sq_add_omegaC_add_one : omegaC ^ 2 + omegaC + 1 = 0 := by decide

private lemma omegaC_cube : omegaC ^ 3 = 1 := by decide

private lemma intCast_cyclo3_injective : Function.Injective (Int.cast : ℤ → Cyclo3) :=
  fun _ _ h ↦ (Cyclo3.mk.inj h).1

private lemma cyclo3_three_root_factor (k : ℕ) (t : Cyclo3⟦X⟧) :
    (1 - t) * (1 - C (omegaC ^ k) * t) * (1 - C ((omegaC ^ 2) ^ k) * t) =
      if 3 ∣ k then (1 - t) ^ 3 else 1 - t ^ 3 := by
  have h1 : C (omegaC ^ 2 + omegaC + 1) = (0 : Cyclo3⟦X⟧) := by
    rw [omegaC_sq_add_omegaC_add_one, map_zero]
  have h3 : omegaC ^ 3 = 1 := omegaC_cube
  have h3C : C (omegaC ^ 3) = (1 : Cyclo3⟦X⟧) := by rw [h3, map_one]
  simp only [map_add, map_pow, map_one] at h1 h3C
  have hk : omegaC ^ k = omegaC ^ (k % 3) := by
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3, one_pow, one_mul]
  have hk2 : (omegaC ^ 2) ^ k = (omegaC ^ 2) ^ (k % 3) := by
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, ← pow_mul,
      show 2 * (3 * (k / 3)) = 3 * (2 * (k / 3)) by ring, pow_mul, h3, one_pow, one_mul]
  rw [hk, hk2]
  have hmod : k % 3 < 3 := Nat.mod_lt k (by decide)
  interval_cases h : k % 3
  · have hdvd : 3 ∣ k := Nat.dvd_of_mod_eq_zero h
    simp only [hdvd, ↓reduceIte, pow_zero, map_one, one_mul]; ring
  · have hndvd : ¬ 3 ∣ k := fun hd ↦ by omega
    simp only [hndvd, ↓reduceIte, pow_one, map_pow]
    linear_combination (t ^ 2 - t) * h1 + (t ^ 2 - t ^ 3) * h3C
  · have hndvd : ¬ 3 ∣ k := fun hd ↦ by omega
    simp only [hndvd, ↓reduceIte]
    have hw4 : (omegaC ^ 2) ^ 2 = omegaC := by
      calc (omegaC ^ 2) ^ 2 = omegaC ^ 3 * omegaC := by ring
        _ = omegaC := by rw [h3, one_mul]
    rw [hw4, map_pow]
    linear_combination (t ^ 2 - t) * h1 + (t ^ 2 - t ^ 3) * h3C

private lemma cyclo3_finite_poly_identity (M : ℕ) :
    (∏ k ∈ Finset.Icc 1 (3 * M), (1 - (X : Cyclo3⟦X⟧) ^ k)) *
      (∏ k ∈ Finset.Icc 1 (3 * M), (1 - C (omegaC ^ k) * (X : Cyclo3⟦X⟧) ^ k)) *
      (∏ k ∈ Finset.Icc 1 (3 * M), (1 - C ((omegaC ^ 2) ^ k) * (X : Cyclo3⟦X⟧) ^ k)) *
      (∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (9 * j))) =
      (∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (3 * j))) ^ 3 *
        (∏ k ∈ Finset.Icc 1 (3 * M), (1 - (X : Cyclo3⟦X⟧) ^ (3 * k))) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [cyclo3_three_root_factor]
  rw [Finset.prod_ite]
  have hdiv3_prod : ∏ k ∈ (Finset.Icc 1 (3 * M)).filter (fun k ↦ 3 ∣ k),
      (1 - (X : Cyclo3⟦X⟧) ^ k) ^ 3 =
      (∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (3 * j))) ^ 3 := by
    rw [← Finset.prod_pow]
    symm
    refine Finset.prod_bij (fun (j : ℕ) _ ↦ 3 * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
    · intro j₁ _ j₂ _ h; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨j, hk_eq⟩
      exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk_eq.symm⟩
    · intro _ _; rfl
  have hjoin : (∏ k ∈ (Finset.Icc 1 (3 * M)).filter (fun k ↦ ¬ 3 ∣ k),
      (1 - (X : Cyclo3⟦X⟧) ^ (3 * k))) *
      (∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (9 * j))) =
      ∏ k ∈ Finset.Icc 1 (3 * M), (1 - (X : Cyclo3⟦X⟧) ^ (3 * k)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (3 * M)) (fun k ↦ 3 ∣ k),
      mul_comm]
    congr 1
    refine Finset.prod_bij (fun (j : ℕ) _ ↦ 3 * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
    · intro j₁ _ j₂ _ h; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rcases hk.2 with ⟨j, hk_eq⟩
      exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk_eq.symm⟩
    · intro j _; congr 2; omega
  simp_rw [← pow_mul, Nat.mul_comm _ 3] at hjoin ⊢
  rw [hdiv3_prod, mul_assoc, hjoin]

private lemma eulerProd_one_cyclo3_triple :
    eulerProd Cyclo3 1 (NeZero.ne 1) * rescale omegaC (eulerProd Cyclo3 1 (NeZero.ne 1)) *
      rescale (omegaC ^ 2) (eulerProd Cyclo3 1 (NeZero.ne 1)) =
      eulerProd Cyclo3 3 (NeZero.ne 3) ^ 4 * Ring.inverse (eulerProd Cyclo3 9 (NeZero.ne 9)) := by
  refine (isUnit_eulerProd Cyclo3 9 (NeZero.ne 9)).mul_right_cancel ?_
  rw [mul_assoc (eulerProd Cyclo3 3 _ ^ 4), Ring.inverse_mul_cancel _ (isUnit_eulerProd Cyclo3 9 _),
    mul_one]
  ext N
  let _ : TopologicalSpace Cyclo3 := ⊥
  have _ : DiscreteTopology Cyclo3 := ⟨rfl⟩
  set M := N + 1
  have hXpow_lt : ∀ (d k : ℕ) (P : Cyclo3⟦X⟧), k < d → coeff k (X ^ d * P) = 0 := by
    intro d k P hkd
    rw [coeff_mul, Finset.sum_eq_zero]
    intro ab hab
    have := Finset.mem_antidiagonal.mp hab
    simp [coeff_X_pow, show ab.1 ≠ d by omega]
  have htrunc_one : ∀ (L n : ℕ), n < L →
      coeff n (eulerProd Cyclo3 1 (NeZero.ne 1)) =
        coeff n (∏ k ∈ Finset.Icc 1 L, (1 - (X : Cyclo3⟦X⟧) ^ k)) := by
    intro L n hnL
    have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d : ℕ ↦ Finset.range (d + 1))
      (g := fun i : ℕ ↦ 1 - (X : Cyclo3⟦X⟧) ^ (i + 1)) fun _ i hi ↦ by
        rw [sub_sub_cancel_left]
        have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
        exact dvd_neg.mpr (pow_dvd_pow (X : Cyclo3⟦X⟧) (by omega))
    have hIcc : ∏ k ∈ Finset.Icc 1 L, (1 - (X : Cyclo3⟦X⟧) ^ k) =
        ∏ i ∈ Finset.range L, (1 - (X : Cyclo3⟦X⟧) ^ (i + 1)) := by
      refine Finset.prod_bij (fun (k : ℕ) _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
        exact ⟨i + 1, ⟨by omega, by omega⟩, Nat.add_sub_cancel i 1⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk; congr 2; omega
    have h1p : eulerProd Cyclo3 1 (NeZero.ne 1) =
        ∏' i : ℕ, (1 - (X : Cyclo3⟦X⟧) ^ (i + 1)) := by
      rw [eulerProd_eq_tprod 1 (NeZero.ne 1)]
      refine tprod_congr fun i ↦ ?_
      rw [one_mul]
    rw [h1p, hp.tprod_eq, coeff_mk, hIcc]
    have hev : ∀ d ≥ n + 1,
        coeff n (∏ i ∈ Finset.range d, (1 - (X : Cyclo3⟦X⟧) ^ (i + 1))) =
          coeff n (∏ i ∈ Finset.range (n + 1), (1 - (X : Cyclo3⟦X⟧) ^ (i + 1))) := by
      intro d hd
      induction d, hd using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub, mul_comm,
          hXpow_lt (k + 1) n _ (by omega), sub_zero, ih]
    exact (hev L (by omega)).symm
  have he1 : ∀ (a : Cyclo3) (n : ℕ) (hn : n ≤ N),
      coeff n (rescale a (eulerProd Cyclo3 1 (NeZero.ne 1))) =
        coeff n (∏ k ∈ Finset.Icc 1 (3 * M), (1 - C (a ^ k) * (X : Cyclo3⟦X⟧) ^ k)) := by
    intro a n hn
    rw [coeff_rescale]
    have hprod : ∏ k ∈ Finset.Icc 1 (3 * M), (1 - C (a ^ k) * (X : Cyclo3⟦X⟧) ^ k) =
        rescale a (∏ k ∈ Finset.Icc 1 (3 * M), (1 - (X : Cyclo3⟦X⟧) ^ k)) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [map_sub, map_one, map_pow (rescale a), rescale_X, mul_pow, map_pow]
    rw [hprod, coeff_rescale]
    congr 1
    exact htrunc_one (3 * M) n (by omega)
  have he3_3M : ∀ n ≤ N, coeff n (eulerProd Cyclo3 3 (NeZero.ne 3)) =
      coeff n (∏ k ∈ Finset.Icc 1 (3 * M), (1 - (X : Cyclo3⟦X⟧) ^ (3 * k))) := by
    intro n hn
    have h := congrArg (coeff n) (expand_eulerProd_eq (R := Cyclo3) (NeZero.ne 3) (NeZero.ne 1)
      (NeZero.ne 3) (mul_one 3)).symm
    have hexp_prod : (∏ k ∈ Finset.Icc 1 (3 * M), (1 - (X : Cyclo3⟦X⟧) ^ (3 * k))) =
        expand 3 (NeZero.ne 3) (∏ k ∈ Finset.Icc 1 (3 * M), (1 - (X : Cyclo3⟦X⟧) ^ k)) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]
    rw [h, hexp_prod, coeff_expand, coeff_expand]
    split_ifs with hd3
    · obtain ⟨q, rfl⟩ := hd3
      rw [Nat.mul_div_cancel_left q (by decide)]
      have h1 := he1 1 q (by omega)
      simpa only [rescale_one, RingHom.id_apply, one_pow, map_one, one_mul] using h1
    · rfl
  have he3_M : ∀ n ≤ N, coeff n (eulerProd Cyclo3 3 (NeZero.ne 3)) =
      coeff n (∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (3 * j))) := by
    intro n hn
    rw [he3_3M n hn]
    have hIcc_split : Finset.Icc 1 (3 * M) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (3 * M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hIcc_split, Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_Icc] at hx1 hx2; omega)]
    have hprod_dvd : ∀ s : Finset ℕ,
        (∀ j ∈ s, (X : Cyclo3⟦X⟧) ^ (3 * (M + 1)) ∣ (1 - (X : Cyclo3⟦X⟧) ^ (3 * j)) - 1) →
        (X : Cyclo3⟦X⟧) ^ (3 * (M + 1)) ∣
          (∏ j ∈ s, (1 - (X : Cyclo3⟦X⟧) ^ (3 * j))) - 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        obtain ⟨QA, hQA⟩ := hs a (Finset.mem_insert_self a s)
        obtain ⟨QB, hQB⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
        refine ⟨QA * (∏ j ∈ s, (1 - (X : Cyclo3⟦X⟧) ^ (3 * j))) + QB, ?_⟩
        linear_combination (∏ j ∈ s, (1 - (X : Cyclo3⟦X⟧) ^ (3 * j))) * hQA + hQB
    have htail := hprod_dvd (Finset.Icc (M + 1) (3 * M)) fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : Cyclo3⟦X⟧) (by omega))
    obtain ⟨Q, hQ⟩ := htail
    have heq_tail : (∏ j ∈ Finset.Icc (M + 1) (3 * M), (1 - (X : Cyclo3⟦X⟧) ^ (3 * j))) =
        1 + (X : Cyclo3⟦X⟧) ^ (3 * (M + 1)) * Q := by linear_combination hQ
    rw [heq_tail, mul_add, mul_one, map_add, add_eq_left,
      show (∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (3 * j))) *
        ((X : Cyclo3⟦X⟧) ^ (3 * (M + 1)) * Q) =
        (X : Cyclo3⟦X⟧) ^ (3 * (M + 1)) *
          (Q * ∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (3 * j))) by ring]
    exact hXpow_lt (3 * (M + 1)) n _ (by omega)
  have he9 : ∀ n ≤ N, coeff n (eulerProd Cyclo3 9 (NeZero.ne 9)) =
      coeff n (∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (9 * j))) := by
    intro n hn
    have h := congrArg (coeff n) (expand_eulerProd_eq (R := Cyclo3) (NeZero.ne 9) (NeZero.ne 1)
      (NeZero.ne 9) (mul_one 9)).symm
    have hexp_prod : (∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (9 * j))) =
        expand 9 (NeZero.ne 9) (∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ j)) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]
    rw [h, hexp_prod, coeff_expand, coeff_expand]
    split_ifs with hd9
    · obtain ⟨q, rfl⟩ := hd9
      rw [Nat.mul_div_cancel_left q (by decide)]
      exact htrunc_one M q (by omega)
    · rfl
  have hLHS : coeff N (eulerProd Cyclo3 1 (NeZero.ne 1) *
      rescale omegaC (eulerProd Cyclo3 1 (NeZero.ne 1)) *
      rescale (omegaC ^ 2) (eulerProd Cyclo3 1 (NeZero.ne 1)) *
      eulerProd Cyclo3 9 (NeZero.ne 9)) =
      coeff N ((∏ k ∈ Finset.Icc 1 (3 * M), (1 - (X : Cyclo3⟦X⟧) ^ k)) *
        (∏ k ∈ Finset.Icc 1 (3 * M), (1 - C (omegaC ^ k) * (X : Cyclo3⟦X⟧) ^ k)) *
        (∏ k ∈ Finset.Icc 1 (3 * M), (1 - C ((omegaC ^ 2) ^ k) * (X : Cyclo3⟦X⟧) ^ k)) *
        (∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (9 * j)))) := by
    refine coeff_mul_eq_of_le (coeff_mul_eq_of_le (coeff_mul_eq_of_le ?_ ?_) ?_) he9 N le_rfl
    · intro n hn
      simpa only [rescale_one, RingHom.id_apply, one_pow, map_one, one_mul] using he1 1 n hn
    · exact he1 omegaC
    · exact he1 (omegaC ^ 2)
  have hRHS : coeff N ((∏ j ∈ Finset.Icc 1 M, (1 - (X : Cyclo3⟦X⟧) ^ (3 * j))) ^ 3 *
      (∏ k ∈ Finset.Icc 1 (3 * M), (1 - (X : Cyclo3⟦X⟧) ^ (3 * k)))) =
      coeff N (eulerProd Cyclo3 3 (NeZero.ne 3) ^ 4) := by
    rw [show eulerProd Cyclo3 3 (NeZero.ne 3) ^ 4 =
      eulerProd Cyclo3 3 (NeZero.ne 3) ^ 3 * eulerProd Cyclo3 3 (NeZero.ne 3) by ring]
    exact coeff_mul_eq_of_le (coeff_pow_eq_of_le (fun n hn ↦ (he3_M n hn).symm) 3)
      (fun n hn ↦ (he3_3M n hn).symm) N le_rfl
  rw [hLHS, cyclo3_finite_poly_identity M, hRHS]

/-- $3$-dissection of $f_2 / f_1^2$:
$\frac{f_2}{f_1^2} = \frac{f_6^4 f_9^6}{f_3^8 f_{18}^3} + 2 q \frac{f_6^3 f_9^3}{f_3^7} +
4 q^2 \frac{f_6^2 f_{18}^3}{f_3^6}$. -/
theorem eulerProd_two_mul_inv_one_sq_three_dissection (R : Type*) [CommRing R] :
    eulerProd R 2 (NeZero.ne 2) * Ring.inverse (eulerProd R 1 (NeZero.ne 1) ^ 2) =
      eulerProd R 6 (NeZero.ne 6) ^ 4 * eulerProd R 9 (NeZero.ne 9) ^ 6 *
          Ring.inverse (eulerProd R 3 (NeZero.ne 3) ^ 8 * eulerProd R 18 (NeZero.ne 18) ^ 3) +
        (2 : ℕ) • (X * (eulerProd R 6 (NeZero.ne 6) ^ 3 * eulerProd R 9 (NeZero.ne 9) ^ 3 *
          Ring.inverse (eulerProd R 3 (NeZero.ne 3) ^ 7))) +
        (4 : ℕ) • (X ^ 2 * (eulerProd R 6 (NeZero.ne 6) ^ 2 * eulerProd R 18 (NeZero.ne 18) ^ 3 *
          Ring.inverse (eulerProd R 3 (NeZero.ne 3) ^ 6))) := by
  suffices hint : eulerProd ℤ 2 (NeZero.ne 2) * Ring.inverse (eulerProd ℤ 1 (NeZero.ne 1) ^ 2) =
      eulerProd ℤ 6 (NeZero.ne 6) ^ 4 * eulerProd ℤ 9 (NeZero.ne 9) ^ 6 *
          Ring.inverse (eulerProd ℤ 3 (NeZero.ne 3) ^ 8 * eulerProd ℤ 18 (NeZero.ne 18) ^ 3) +
        (2 : ℕ) • (X * (eulerProd ℤ 6 (NeZero.ne 6) ^ 3 * eulerProd ℤ 9 (NeZero.ne 9) ^ 3 *
          Ring.inverse (eulerProd ℤ 3 (NeZero.ne 3) ^ 7))) +
        (4 : ℕ) • (X ^ 2 * (eulerProd ℤ 6 (NeZero.ne 6) ^ 2 * eulerProd ℤ 18 (NeZero.ne 18) ^ 3 *
          Ring.inverse (eulerProd ℤ 3 (NeZero.ne 3) ^ 6))) by
    have h := congrArg (PowerSeries.map (Int.castRingHom R)) hint
    simp only [map_add, map_mul, map_pow, map_nsmul, map_X, map_eulerProd,
      map_ringInverse_of_isUnit _ (isUnit_eulerProd_pow 1 _ 2),
      map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 3 _ 8).mul (isUnit_eulerProd_pow 18 _ 3)),
      map_ringInverse_of_isUnit _ (isUnit_eulerProd_pow 3 _ 7),
      map_ringInverse_of_isUnit _ (isUnit_eulerProd_pow 3 _ 6)] at h
    exact h
  have hinj : Function.Injective (PowerSeries.map (Int.castRingHom Cyclo3)) := by
    intro f g h; ext n; exact intCast_cyclo3_injective (congrArg (coeff n) h)
  apply hinj
  simp only [map_add, map_mul, map_pow, map_nsmul, map_X, map_eulerProd,
    map_ringInverse_of_isUnit _ (isUnit_eulerProd_pow 1 _ 2),
    map_ringInverse_of_isUnit _ ((isUnit_eulerProd_pow 3 _ 8).mul (isUnit_eulerProd_pow 18 _ 3)),
    map_ringInverse_of_isUnit _ (isUnit_eulerProd_pow 3 _ 7),
    map_ringInverse_of_isUnit _ (isUnit_eulerProd_pow 3 _ 6)]
  set f1 := eulerProd Cyclo3 1 (NeZero.ne 1)
  set f2 := eulerProd Cyclo3 2 (NeZero.ne 2)
  set f3 := eulerProd Cyclo3 3 (NeZero.ne 3)
  set f6 := eulerProd Cyclo3 6 (NeZero.ne 6)
  set f9 := eulerProd Cyclo3 9 (NeZero.ne 9)
  set f18 := eulerProd Cyclo3 18 (NeZero.ne 18)
  have ht1 : f1 * rescale omegaC f1 * rescale (omegaC ^ 2) f1 = f3 ^ 4 * Ring.inverse f9 :=
    eulerProd_one_cyclo3_triple
  have hw3 : omegaC ^ 3 = 1 := omegaC_cube
  have hw2_3 : (omegaC ^ 2) ^ 3 = 1 := by calc (omegaC ^ 2) ^ 3 = (omegaC ^ 3) ^ 2 := by ring
    _ = 1 := by rw [hw3, one_pow]
  have ht2 : f2 * rescale omegaC f2 * rescale (omegaC ^ 2) f2 = f6 ^ 4 * Ring.inverse f18 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) eulerProd_one_cyclo3_triple
    simp only [map_mul, map_pow,
      expand_eulerProd_eq (R := Cyclo3) (NeZero.ne 2) (NeZero.ne 1) (NeZero.ne 2) (mul_one 2),
      expand_eulerProd_eq (R := Cyclo3) (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) (by decide),
      expand_ringInverse_of_isUnit (NeZero.ne 2) (isUnit_eulerProd Cyclo3 9 _),
      expand_eulerProd_eq (R := Cyclo3) (NeZero.ne 2) (NeZero.ne 9) (NeZero.ne 18) (by decide)] at h
    have hw4 : (omegaC ^ 2) ^ 2 = omegaC := by
      calc (omegaC ^ 2) ^ 2 = omegaC ^ 3 * omegaC := by ring
        _ = omegaC := by rw [hw3, one_mul]
    have he2 : ∀ a : Cyclo3,
        expand 2 (NeZero.ne 2) (rescale (a ^ 2) (eulerProd Cyclo3 1 (NeZero.ne 1))) =
          rescale a (eulerProd Cyclo3 2 (NeZero.ne 2)) := by
      intro a
      rw [← expand_eulerProd_eq (R := Cyclo3) (NeZero.ne 2) (NeZero.ne 1) (NeZero.ne 2)
        (mul_one 2), rescale_expand]
    conv_lhs at h =>
      arg 1; arg 2
      rw [← hw4, he2 (omegaC ^ 2)]
    rw [he2 omegaC] at h
    calc f2 * rescale omegaC f2 * rescale (omegaC ^ 2) f2
        = f2 * rescale (omegaC ^ 2) f2 * rescale omegaC f2 := by ring
      _ = f6 ^ 4 * Ring.inverse f18 := h
  have hphi := eulerProd_one_sq_mul_inv_two_three_dissection Cyclo3
  have hfix : ∀ (a : Cyclo3) (ha : a ^ 3 = 1) (k : ℕ) (hk : 3 ∣ k) (hne : k ≠ 0),
      rescale a (eulerProd Cyclo3 k hne) = eulerProd Cyclo3 k hne := by
    intro a ha k hk hne
    obtain ⟨m, rfl⟩ := hk
    have hm : m ≠ 0 := by intro hm0; subst hm0; exact hne rfl
    rw [← expand_eulerProd_eq (R := Cyclo3) (NeZero.ne 3) hm hne rfl, rescale_expand, ha,
      rescale_one, RingHom.id_apply]
  have hphi_w : rescale omegaC (f1 ^ 2 * Ring.inverse f2) =
      f9 ^ 2 * Ring.inverse f18 -
        omegaC • ((2 : ℕ) • (X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9)))) := by
    have h := congrArg (rescale omegaC) hphi
    simp only [map_sub, map_mul, map_pow, map_nsmul, rescale_X,
      hfix omegaC hw3 3 ⟨1, rfl⟩ _, hfix omegaC hw3 6 ⟨2, rfl⟩ _,
      hfix omegaC hw3 9 ⟨3, rfl⟩ _, hfix omegaC hw3 18 ⟨6, rfl⟩ _,
      rescale_ringInverse_of_isUnit omegaC (isUnit_eulerProd Cyclo3 18 _),
      rescale_ringInverse_of_isUnit omegaC
        ((isUnit_eulerProd Cyclo3 6 _).mul (isUnit_eulerProd Cyclo3 9 _))] at h
    rw [map_mul, map_pow, h]
    congr 1
    simp only [nsmul_eq_mul, Algebra.smul_def, algebraMap_eq]
    ring
  have hphi_w2 : rescale (omegaC ^ 2) (f1 ^ 2 * Ring.inverse f2) =
      f9 ^ 2 * Ring.inverse f18 -
        (omegaC ^ 2) • ((2 : ℕ) • (X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9)))) := by
    have h := congrArg (rescale (omegaC ^ 2)) hphi
    simp only [map_sub, map_mul, map_pow, map_nsmul, rescale_X,
      hfix (omegaC ^ 2) hw2_3 3 ⟨1, rfl⟩ _, hfix (omegaC ^ 2) hw2_3 6 ⟨2, rfl⟩ _,
      hfix (omegaC ^ 2) hw2_3 9 ⟨3, rfl⟩ _, hfix (omegaC ^ 2) hw2_3 18 ⟨6, rfl⟩ _,
      rescale_ringInverse_of_isUnit (omegaC ^ 2) (isUnit_eulerProd Cyclo3 18 _),
      rescale_ringInverse_of_isUnit (omegaC ^ 2)
        ((isUnit_eulerProd Cyclo3 6 _).mul (isUnit_eulerProd Cyclo3 9 _))] at h
    rw [map_mul, map_pow, h]
    congr 1
    have hw2C : C (omegaC ^ 2) = C omegaC ^ 2 := map_pow C omegaC 2
    simp only [nsmul_eq_mul, Algebra.smul_def, algebraMap_eq]
    rw [hw2C]
    ring
  have hprod_phi : rescale omegaC (f1 ^ 2 * Ring.inverse f2) *
      rescale (omegaC ^ 2) (f1 ^ 2 * Ring.inverse f2) =
      (f9 ^ 2 * Ring.inverse f18) ^ 2 +
        (2 : ℕ) • (X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9))) * (f9 ^ 2 * Ring.inverse f18) +
        ((2 : ℕ) • (X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9)))) ^ 2 := by
    rw [hphi_w, hphi_w2]
    set A := f9 ^ 2 * Ring.inverse f18
    set B := (2 : ℕ) • (X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9)))
    have hw2C : C (omegaC ^ 2) = C omegaC ^ 2 := map_pow C omegaC 2
    simp only [Algebra.smul_def, algebraMap_eq, hw2C]
    have h1 : C (omegaC ^ 2 + omegaC + 1) = (0 : Cyclo3⟦X⟧) := by
      rw [omegaC_sq_add_omegaC_add_one, map_zero]
    have hw3C : C (omegaC ^ 3) = (1 : Cyclo3⟦X⟧) := by
      rw [omegaC_cube, map_one]
    simp only [map_add, map_pow, map_one] at h1 hw3C
    linear_combination -A * B * h1 + B ^ 2 * hw3C
  have hu1 : IsUnit (f1 ^ 2) := isUnit_eulerProd_pow 1 _ 2
  have hu2 : IsUnit f2 := isUnit_eulerProd Cyclo3 2 _
  have hu3_8_18_3 : IsUnit (f3 ^ 8 * f18 ^ 3) :=
    (isUnit_eulerProd_pow 3 _ 8).mul (isUnit_eulerProd_pow 18 _ 3)
  have hu3_7 : IsUnit (f3 ^ 7) := isUnit_eulerProd_pow 3 _ 7
  have hu3_6 : IsUnit (f3 ^ 6) := isUnit_eulerProd_pow 3 _ 6
  have hu69 : IsUnit (f6 * f9) := (isUnit_eulerProd Cyclo3 6 _).mul (isUnit_eulerProd Cyclo3 9 _)
  have hu9 : IsUnit f9 := isUnit_eulerProd Cyclo3 9 _
  have hu18 : IsUnit f18 := isUnit_eulerProd Cyclo3 18 _
  have hu_rw2 : IsUnit (rescale (omegaC ^ 2) f2) :=
    (PowerSeries.rescale (omegaC ^ 2)).isUnit_map hu2
  have hu_rw : IsUnit (rescale omegaC f2) :=
    (PowerSeries.rescale omegaC).isUnit_map hu2
  have hrel : f2 * f3 ^ 8 * f6 ^ 2 * f18 ^ 3 =
      f1 ^ 2 * (f6 ^ 6 * f9 ^ 6 + (2 : ℕ) • (X * (f3 * f6 ^ 5 * f9 ^ 3 * f18 ^ 3)) +
        (4 : ℕ) • (X ^ 2 * (f3 ^ 2 * f6 ^ 4 * f18 ^ 6))) := by
    have h1 : rescale omegaC (f1 ^ 2 * Ring.inverse f2) *
        rescale (omegaC ^ 2) (f1 ^ 2 * Ring.inverse f2) *
        (f1 ^ 2 * (f2 * rescale omegaC f2 * rescale (omegaC ^ 2) f2)) =
        (f1 * rescale omegaC f1 * rescale (omegaC ^ 2) f1) ^ 2 * f2 := by
      simp only [map_mul, map_pow,
        rescale_ringInverse_of_isUnit omegaC hu2,
        rescale_ringInverse_of_isUnit (omegaC ^ 2) hu2]
      calc rescale omegaC f1 ^ 2 * Ring.inverse (rescale omegaC f2) *
            (rescale (omegaC ^ 2) f1 ^ 2 * Ring.inverse (rescale (omegaC ^ 2) f2)) *
            (f1 ^ 2 * (f2 * rescale omegaC f2 * rescale (omegaC ^ 2) f2))
          = (f1 * rescale omegaC f1 * rescale (omegaC ^ 2) f1) ^ 2 * f2 *
              (rescale omegaC f2 * Ring.inverse (rescale omegaC f2)) *
              (rescale (omegaC ^ 2) f2 * Ring.inverse (rescale (omegaC ^ 2) f2)) := by ring
        _ = (f1 * rescale omegaC f1 * rescale (omegaC ^ 2) f1) ^ 2 * f2 := by
              rw [Ring.mul_inverse_cancel _ hu_rw, Ring.mul_inverse_cancel _ hu_rw2,
                mul_one, mul_one]
    rw [hprod_phi, ht1, ht2] at h1
    have h2 := congrArg (· * (f6 ^ 2 * f9 ^ 2 * f18 ^ 3)) h1
    have hL2 : ((f9 ^ 2 * Ring.inverse f18) ^ 2 +
          (2 : ℕ) • (X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9))) * (f9 ^ 2 * Ring.inverse f18) +
          ((2 : ℕ) • (X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9)))) ^ 2) *
          (f1 ^ 2 * (f6 ^ 4 * Ring.inverse f18)) * (f6 ^ 2 * f9 ^ 2 * f18 ^ 3) =
        f1 ^ 2 * (f6 ^ 6 * f9 ^ 6 + (2 : ℕ) • (X * (f3 * f6 ^ 5 * f9 ^ 3 * f18 ^ 3)) +
          (4 : ℕ) • (X ^ 2 * (f3 ^ 2 * f6 ^ 4 * f18 ^ 6))) := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      calc ((f9 ^ 2 * Ring.inverse f18) ^ 2 +
              2 * (X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9))) * (f9 ^ 2 * Ring.inverse f18) +
              (2 * (X * (f3 * f18 ^ 2 * Ring.inverse (f6 * f9)))) ^ 2) *
            (f1 ^ 2 * (f6 ^ 4 * Ring.inverse f18)) * (f6 ^ 2 * f9 ^ 2 * f18 ^ 3)
          = f1 ^ 2 * (f6 ^ 6 * f9 ^ 6 * (f18 * Ring.inverse f18) ^ 3 +
              2 * (X * (f3 * f6 ^ 5 * f9 ^ 3 * f18 ^ 3)) * (f18 * Ring.inverse f18) ^ 2 *
                ((f6 * f9) * Ring.inverse (f6 * f9)) +
              4 * (X ^ 2 * (f3 ^ 2 * f6 ^ 4 * f18 ^ 6)) * (f18 * Ring.inverse f18) *
                ((f6 * f9) * Ring.inverse (f6 * f9)) ^ 2) := by ring
        _ = f1 ^ 2 * (f6 ^ 6 * f9 ^ 6 + 2 * (X * (f3 * f6 ^ 5 * f9 ^ 3 * f18 ^ 3)) +
              4 * (X ^ 2 * (f3 ^ 2 * f6 ^ 4 * f18 ^ 6))) := by
              rw [Ring.mul_inverse_cancel _ hu18, Ring.mul_inverse_cancel _ hu69]
              ring
    have hR2 : (f3 ^ 4 * Ring.inverse f9) ^ 2 * f2 * (f6 ^ 2 * f9 ^ 2 * f18 ^ 3) =
        f2 * f3 ^ 8 * f6 ^ 2 * f18 ^ 3 := by
      calc (f3 ^ 4 * Ring.inverse f9) ^ 2 * f2 * (f6 ^ 2 * f9 ^ 2 * f18 ^ 3)
          = f2 * f3 ^ 8 * f6 ^ 2 * f18 ^ 3 * (f9 * Ring.inverse f9) ^ 2 := by ring
        _ = f2 * f3 ^ 8 * f6 ^ 2 * f18 ^ 3 := by
              rw [Ring.mul_inverse_cancel _ hu9]; ring
    rw [hL2, hR2] at h2
    exact h2.symm
  have hu6_2 : IsUnit (f6 ^ 2) := isUnit_eulerProd_pow 6 _ 2
  refine (hu1.mul (hu6_2.mul ((hu3_8_18_3.mul hu3_7).mul hu3_6))).mul_right_cancel ?_
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  have hLHS_cancel : f2 * Ring.inverse (f1 ^ 2) *
      (f1 ^ 2 * (f6 ^ 2 * (f3 ^ 8 * f18 ^ 3 * f3 ^ 7 * f3 ^ 6))) =
      (f2 * f3 ^ 8 * f6 ^ 2 * f18 ^ 3) * f3 ^ 13 := by
    calc f2 * Ring.inverse (f1 ^ 2) *
          (f1 ^ 2 * (f6 ^ 2 * (f3 ^ 8 * f18 ^ 3 * f3 ^ 7 * f3 ^ 6)))
        = (f2 * f3 ^ 8 * f6 ^ 2 * f18 ^ 3) * f3 ^ 13 * (f1 ^ 2 * Ring.inverse (f1 ^ 2)) := by ring
      _ = (f2 * f3 ^ 8 * f6 ^ 2 * f18 ^ 3) * f3 ^ 13 := by
            rw [Ring.mul_inverse_cancel _ hu1, mul_one]
  rw [hLHS_cancel, hrel]
  have hRHS1 : f6 ^ 4 * f9 ^ 6 * Ring.inverse (f3 ^ 8 * f18 ^ 3) *
      (f1 ^ 2 * (f6 ^ 2 * (f3 ^ 8 * f18 ^ 3 * f3 ^ 7 * f3 ^ 6))) =
      f1 ^ 2 * f6 ^ 6 * f9 ^ 6 * f3 ^ 13 := by
    calc f6 ^ 4 * f9 ^ 6 * Ring.inverse (f3 ^ 8 * f18 ^ 3) *
          (f1 ^ 2 * (f6 ^ 2 * (f3 ^ 8 * f18 ^ 3 * f3 ^ 7 * f3 ^ 6)))
        = f1 ^ 2 * f6 ^ 6 * f9 ^ 6 * f3 ^ 13 *
            ((f3 ^ 8 * f18 ^ 3) * Ring.inverse (f3 ^ 8 * f18 ^ 3)) := by ring
      _ = f1 ^ 2 * f6 ^ 6 * f9 ^ 6 * f3 ^ 13 := by
            rw [Ring.mul_inverse_cancel _ hu3_8_18_3, mul_one]
  have hRHS2 : 2 * (X * (f6 ^ 3 * f9 ^ 3 * Ring.inverse (f3 ^ 7))) *
      (f1 ^ 2 * (f6 ^ 2 * (f3 ^ 8 * f18 ^ 3 * f3 ^ 7 * f3 ^ 6))) =
      2 * X * f1 ^ 2 * f3 ^ 14 * f6 ^ 5 * f9 ^ 3 * f18 ^ 3 := by
    calc 2 * (X * (f6 ^ 3 * f9 ^ 3 * Ring.inverse (f3 ^ 7))) *
          (f1 ^ 2 * (f6 ^ 2 * (f3 ^ 8 * f18 ^ 3 * f3 ^ 7 * f3 ^ 6)))
        = 2 * X * f1 ^ 2 * f3 ^ 14 * f6 ^ 5 * f9 ^ 3 * f18 ^ 3 *
            (f3 ^ 7 * Ring.inverse (f3 ^ 7)) := by ring
      _ = 2 * X * f1 ^ 2 * f3 ^ 14 * f6 ^ 5 * f9 ^ 3 * f18 ^ 3 := by
            rw [Ring.mul_inverse_cancel _ hu3_7, mul_one]
  have hRHS3 : 4 * (X ^ 2 * (f6 ^ 2 * f18 ^ 3 * Ring.inverse (f3 ^ 6))) *
      (f1 ^ 2 * (f6 ^ 2 * (f3 ^ 8 * f18 ^ 3 * f3 ^ 7 * f3 ^ 6))) =
      4 * X ^ 2 * f1 ^ 2 * f3 ^ 15 * f6 ^ 4 * f18 ^ 6 := by
    calc 4 * (X ^ 2 * (f6 ^ 2 * f18 ^ 3 * Ring.inverse (f3 ^ 6))) *
          (f1 ^ 2 * (f6 ^ 2 * (f3 ^ 8 * f18 ^ 3 * f3 ^ 7 * f3 ^ 6)))
        = 4 * X ^ 2 * f1 ^ 2 * f3 ^ 15 * f6 ^ 4 * f18 ^ 6 *
            (f3 ^ 6 * Ring.inverse (f3 ^ 6)) := by ring
      _ = 4 * X ^ 2 * f1 ^ 2 * f3 ^ 15 * f6 ^ 4 * f18 ^ 6 := by
            rw [Ring.mul_inverse_cancel _ hu3_6, mul_one]
  rw [add_mul, add_mul, hRHS1, hRHS2, hRHS3]
  ring

end ThreeDissections


end Papers.arxiv_2506_07704
