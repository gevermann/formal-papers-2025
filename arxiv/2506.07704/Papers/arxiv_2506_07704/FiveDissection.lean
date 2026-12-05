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
# Lemma 2.2: Ramanujan's $5$-Dissection of $f_1$

Formalizes Lemma 2.2 (`\label{lemma2}`, equation `\eqref{lemma2.1}`, lines 158–163) of Nadji and
Ahmia, *On the arithmetic properties of partitions into parts simultaneously $4$-regular and
$9$-distinct* (`arXiv:2506.07704`), together with an explicit counterexample to the misprinted
denominator base $q^{20}$ in `ONTHEA_1.TEX` (line 162):
* `Papers.arxiv_2506_07704.rogersRamanujanFiveInv`: the Rogers--Ramanujan product quotient
  $a = (q^{10}, q^{15}; q^{25})_\infty / (q^5, q^{20}; q^{25})_\infty$.
* `Papers.arxiv_2506_07704.eulerProd_one_five_dissection` (`\eqref{lemma2.1}`):
  $f_1 = f_{25}\left(a - q - \frac{q^2}{a}\right)$.
* `Papers.arxiv_2506_07704.misprinted_lemma2_counterexample`: verifies that replacing the
  denominator base $q^{25}$ by the misprinted $q^{20}$ produces $[q^{10}] = 1 \ne 0 = [q^{10}] f_1$.
-/

@[expose] public section

namespace Papers.arxiv_2506_07704

open Finset PowerSeries PowerSeries.WithPiTopology

section Lemma2_2

/-- The integer-coefficient $q$-Pochhammer numerator
$(q^{10}, q^{15}; q^{25})_\infty = \prod_{n \ge 0} (1 - q^{25n+10})(1 - q^{25n+15})$
appearing in the Rogers–Ramanujan continued fraction $R(q^5)$. -/
noncomputable def rrFiveNumInt : ℤ⟦X⟧ :=
  let _ : TopologicalSpace ℤ := ⊥
  (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 10))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 15)))

/-- The integer-coefficient $q$-Pochhammer denominator
$(q^5, q^{20}; q^{25})_\infty = \prod_{n \ge 0} (1 - q^{25n+5})(1 - q^{25n+20})$
appearing in the Rogers–Ramanujan continued fraction $R(q^5)$. -/
noncomputable def rrFiveDenInt : ℤ⟦X⟧ :=
  let _ : TopologicalSpace ℤ := ⊥
  (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 5))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 20)))

lemma isUnit_rrFiveNumInt : IsUnit rrFiveNumInt := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  dsimp only [rrFiveNumInt]
  have h1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 10))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ 10 * (X ^ 25) ^ n) := by
    refine tprod_congr fun n ↦ ?_; rw [← pow_mul, ← pow_add, add_comm 10]
  have h2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 15))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ 15 * (X ^ 25) ^ n) := by
    refine tprod_congr fun n ↦ ?_; rw [← pow_mul, ← pow_add, add_comm 15]
  rw [h1, h2]
  exact (isUnit_tprod_one_sub_mul_pow (by simp) (by simp)).mul
    (isUnit_tprod_one_sub_mul_pow (by simp) (by simp))

lemma isUnit_rrFiveDenInt : IsUnit rrFiveDenInt := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  dsimp only [rrFiveDenInt]
  have h1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 5))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ 5 * (X ^ 25) ^ n) := by
    refine tprod_congr fun n ↦ ?_; rw [← pow_mul, ← pow_add, add_comm 5]
  have h2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 20))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ 20 * (X ^ 25) ^ n) := by
    refine tprod_congr fun n ↦ ?_; rw [← pow_mul, ← pow_add, add_comm 20]
  rw [h1, h2]
  exact (isUnit_tprod_one_sub_mul_pow (by simp) (by simp)).mul
    (isUnit_tprod_one_sub_mul_pow (by simp) (by simp))

/-- The Rogers--Ramanujan continued fraction inverse
$a = (q^{10}, q^{15}; q^{25})_\infty / (q^5, q^{20}; q^{25})_\infty$ (Lemma 2.2, line 162,
with the denominator base $q^{20}$ in `ONTHEA_1.TEX` corrected to $q^{25}$). -/
noncomputable def rogersRamanujanFiveInv (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.map (Int.castRingHom R) (rrFiveNumInt * Ring.inverse rrFiveDenInt)

lemma isUnit_rogersRamanujanFiveInv (R : Type*) [CommRing R] :
    IsUnit (rogersRamanujanFiveInv R) :=
  (PowerSeries.map (Int.castRingHom R)).isUnit_map
    (isUnit_rrFiveNumInt.mul ⟨⟨Ring.inverse rrFiveDenInt, rrFiveDenInt,
      by rw [mul_comm]; exact Ring.mul_inverse_cancel _ isUnit_rrFiveDenInt,
      Ring.mul_inverse_cancel _ isUnit_rrFiveDenInt⟩, rfl⟩)

/-- `rogersRamanujanFiveInv R` is a power series in $q^5$, i.e., `expand 5 _ c` for a unit `c`. -/
theorem exists_expand_five_rogersRamanujanFiveInv (R : Type*) [CommRing R] :
    ∃ c : R⟦X⟧, IsUnit c ∧ rogersRamanujanFiveInv R = expand 5 (NeZero.ne 5) c := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hfin_supp : ∀ (a b : ℕ), 5 ∣ a → 5 ∣ b → ∀ (s : Finset ℕ) (m : ℕ),
      ¬ 5 ∣ m → coeff m (∏ n ∈ s, (1 - (X : ℤ⟦X⟧) ^ (a * n + b))) = 0 := by
    intro a b ha hb s
    induction s using Finset.induction_on with
    | empty => intro m hm; simp [coeff_one, show m ≠ 0 by omega]
    | @insert x s hx ih =>
      intro m hm
      rw [Finset.prod_insert hx, coeff_mul, Finset.sum_eq_zero]
      intro ab hab
      have hab' := Finset.mem_antidiagonal.mp hab
      by_cases ha5 : 5 ∣ ab.1
      · rw [ih ab.2 (by omega), mul_zero]
      · rw [map_sub, coeff_one, coeff_X_pow]
        simp [show ab.1 ≠ 0 by omega, show ab.1 ≠ a * x + b by
          intro h; apply ha5; rw [h]; exact dvd_add (dvd_mul_of_dvd_left ha x) hb]
  have htprod_supp : ∀ (a b : ℕ), 20 ≤ a → 5 ∣ a → 5 ∣ b → ∀ (m : ℕ),
      ¬ 5 ∣ m → coeff m (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (a * n + b))) = 0 := by
    intro a b ha20 ha5 hb5 m hm
    have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d : ℕ ↦ Finset.range (d + 1))
      (g := fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (a * n + b)) fun d i hi ↦ by
        have hid : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith))
    rw [hp.tprod_eq, coeff_mk]
    exact hfin_supp a b ha5 hb5 _ m hm
  have h5_num : ∀ m : ℕ, ¬ 5 ∣ m → coeff m rrFiveNumInt = 0 := by
    intro m hm
    dsimp only [rrFiveNumInt]
    rw [coeff_mul, Finset.sum_eq_zero]
    intro ab hab
    have hab' := Finset.mem_antidiagonal.mp hab
    by_cases ha5 : 5 ∣ ab.1
    · rw [htprod_supp 25 15 (by decide) (by decide) (by decide) ab.2 (by omega), mul_zero]
    · rw [htprod_supp 25 10 (by decide) (by decide) (by decide) ab.1 ha5, zero_mul]
  have h5_den : ∀ m : ℕ, ¬ 5 ∣ m → coeff m rrFiveDenInt = 0 := by
    intro m hm
    dsimp only [rrFiveDenInt]
    rw [coeff_mul, Finset.sum_eq_zero]
    intro ab hab
    have hab' := Finset.mem_antidiagonal.mp hab
    by_cases ha5 : 5 ∣ ab.1
    · rw [htprod_supp 25 20 (by decide) (by decide) (by decide) ab.2 (by omega), mul_zero]
    · rw [htprod_supp 25 5 (by decide) (by decide) (by decide) ab.1 ha5, zero_mul]
  set cNum : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ coeff (5 * k) rrFiveNumInt
  set cDen : ℤ⟦X⟧ := PowerSeries.mk fun k ↦ coeff (5 * k) rrFiveDenInt
  have hNum_eq : rrFiveNumInt = expand 5 (NeZero.ne 5) cNum := by
    ext m
    by_cases hm : 5 ∣ m
    · obtain ⟨k, rfl⟩ := hm
      simp [cNum, coeff_expand, Nat.mul_div_cancel_left k (by decide : 0 < 5)]
    · simp [h5_num m hm, coeff_expand, hm]
  have hDen_eq : rrFiveDenInt = expand 5 (NeZero.ne 5) cDen := by
    ext m
    by_cases hm : 5 ∣ m
    · obtain ⟨k, rfl⟩ := hm
      simp [cDen, coeff_expand, Nat.mul_div_cancel_left k (by decide : 0 < 5)]
    · simp [h5_den m hm, coeff_expand, hm]
  have huDen : IsUnit cDen := by
    have h0 := isUnit_iff_constantCoeff.mp isUnit_rrFiveDenInt
    rw [hDen_eq, constantCoeff_expand] at h0
    exact isUnit_iff_constantCoeff.mpr h0
  refine ⟨PowerSeries.map (Int.castRingHom R) (cNum * Ring.inverse cDen), ?_, ?_⟩
  · exact (PowerSeries.map (Int.castRingHom R)).isUnit_map
      ((isUnit_iff_constantCoeff.mpr (by
        have h0 := isUnit_iff_constantCoeff.mp isUnit_rrFiveNumInt
        rw [hNum_eq, constantCoeff_expand] at h0; exact h0)).mul
        (IsUnit.of_mul_eq_one cDen (Ring.inverse_mul_cancel cDen huDen)))
  · dsimp only [rogersRamanujanFiveInv]
    rw [hNum_eq, hDen_eq, ← expand_ringInverse_of_isUnit (NeZero.ne 5) huDen, ← map_mul]
    ext m
    by_cases hm : 5 ∣ m
    · obtain ⟨k, rfl⟩ := hm
      simp
    · simp

private lemma int_two_sq_le_five_sq_sub_three (j : ℤ) : 2 * j ^ 2 ≤ 5 * j ^ 2 - 3 * j := by
  rcases le_or_gt j 0 with h | h <;> nlinarith

private lemma int_two_sq_le_five_sq_sub_one (k : ℤ) : 2 * k ^ 2 ≤ 5 * k ^ 2 - k := by
  rcases le_or_gt k 0 with h | h <;> nlinarith

private lemma int_five_mul_emod (x : ℤ) : (5 * x) % 5 = 0 := by omega

private lemma int_neg_five_mul_add_one_emod (x : ℤ) : (-5 * x + 1) % 5 = 1 := by omega

private lemma int_neg_five_mul_add_two_emod (x : ℤ) : (-5 * x + 2) % 5 = 2 := by omega

private def rrFiveBox (N : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := 2 * N + 2
  Finset.Icc (-B - 1) B ×ˢ Finset.Icc (-B - 1) B

private def rrFiveUVSet (N : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := 2 * N + 2
  (Finset.Icc (-3 * B - 3) (3 * B + 3) ×ˢ Finset.Icc (-3 * B - 3) (3 * B + 3)).filter
    fun w : ℤ × ℤ ↦ (w.1 ^ 2 - w.1) + (w.2 ^ 2 - w.2) = 2 * (N : ℤ) ∧ (5 : ℤ) ∣ 2 * w.1 - w.2

private lemma rrFive_mem_box {N : ℕ} {x : ℤ} (hx : x ^ 2 ≤ (N : ℤ)) :
    x ∈ Finset.Icc (-(2 * (N : ℤ) + 2) - 1) (2 * (N : ℤ) + 2) := by
  rw [Finset.mem_Icc]
  rcases eq_or_ne N 0 with rfl | hN
  · have : x = 0 := sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x)); subst this; simp
  · have hN1 : (1 : ℤ) ≤ N := by omega
    constructor <;> nlinarith

private lemma rrFive_hUV (N : ℕ) :
    coeff N (ramanujanF (-X : ℤ⟦X⟧) (-X ^ 4) * ramanujanF (-(X : ℤ⟦X⟧) ^ 2) (-X ^ 3)) =
      ∑ w ∈ rrFiveUVSet N, ((w.1 + w.2).negOnePow : ℤ) := by
  have hLHS_card : coeff N (ramanujanF (-X : ℤ⟦X⟧) (-X ^ 4) *
      ramanujanF (-(X : ℤ⟦X⟧) ^ 2) (-X ^ 3)) =
      ∑ p ∈ (rrFiveBox N).filter (fun p : ℤ × ℤ ↦
          (5 * p.1 ^ 2 - 3 * p.1) + (5 * p.2 ^ 2 - p.2) = 2 * (N : ℤ)),
        ((p.1 + p.2).negOnePow : ℤ) := by
    have h := coeff_ramanujanF_neg_mul_neg_shift_box (a₁ := 1) (b₁ := 4) (a₂ := 2) (b₂ := 3)
      (by decide) (by decide) (by decide) (by decide)
      (by omega : (N : ℤ) ≤ 2 * (N : ℤ) + 2) (Nat.zero_le N)
    simp only [Nat.sub_zero, pow_one] at h
    rw [h]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [rrFiveBox, Finset.mem_filter, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, add_zero]
    refine and_congr_right fun _ ↦ ?_
    have h1 := int_two_mul_tri p.1; have h2 := int_two_mul_tri_pred p.1
    have h3 := int_two_mul_tri p.2; have h4 := int_two_mul_tri_pred p.2
    constructor <;> intro hp <;> linarith
  rw [hLHS_card]
  refine Finset.sum_bij (fun (p : ℤ × ℤ) _ ↦ (p.1 + 2 * p.2, 2 * p.1 - p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [rrFiveBox, rrFiveUVSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hp ⊢
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨?_, ⟨p.2, by ring⟩⟩⟩
    linarith [hp.2]
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · intro w hw
    simp only [rrFiveBox, rrFiveUVSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hw ⊢
    obtain ⟨r, hr⟩ := hw.2.2
    set j := (w.1 + 2 * w.2) / 5
    set k := (2 * w.1 - w.2) / 5
    have hw1 : w.1 = j + 2 * k := by omega
    have hw2 : w.2 = 2 * j - k := by omega
    have heq : (5 * j ^ 2 - 3 * j) + (5 * k ^ 2 - k) = 2 * (N : ℤ) := by
      have hsub := hw.2.1; rw [hw1, hw2] at hsub; linarith
    have hj_bound : j ^ 2 ≤ (N : ℤ) := by
      have h1 := int_two_sq_le_five_sq_sub_three j
      have h2 := int_two_sq_le_five_sq_sub_one k
      linarith [sq_nonneg k]
    have hk_bound : k ^ 2 ≤ (N : ℤ) := by
      have h1 := int_two_sq_le_five_sq_sub_three j
      have h2 := int_two_sq_le_five_sq_sub_one k
      linarith [sq_nonneg j]
    refine ⟨(j, k), ⟨⟨Finset.mem_Icc.mp (rrFive_mem_box hj_bound),
      Finset.mem_Icc.mp (rrFive_mem_box hk_bound)⟩, heq⟩,
      Prod.ext (by omega) (by omega)⟩
  · intro p _
    have hpar : (p.1 + p.2).negOnePow = (p.1 + 2 * p.2 + (2 * p.1 - p.2)).negOnePow := by
      rw [Int.negOnePow_eq_iff]; exact ⟨-p.1, by ring⟩
    rw [hpar]

private lemma rrFive_hmod5_part (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) :
    ∑ w ∈ S, f w =
      (∑ w ∈ S.filter (fun w ↦ w.1 % 5 = 0), f w) +
      (∑ w ∈ S.filter (fun w ↦ w.1 % 5 = 1), f w) +
      (∑ w ∈ S.filter (fun w ↦ w.1 % 5 = 2), f w) +
      (∑ w ∈ S.filter (fun w ↦ w.1 % 5 = 3), f w) +
      (∑ w ∈ S.filter (fun w ↦ w.1 % 5 = 4), f w) := by
  have h01 := Finset.sum_filter_add_sum_filter_not S (fun w : ℤ × ℤ ↦ w.1 % 5 = 0) f
  have h12 := Finset.sum_filter_add_sum_filter_not
    (S.filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 0)) (fun w : ℤ × ℤ ↦ w.1 % 5 = 1) f
  have h23 := Finset.sum_filter_add_sum_filter_not
    ((S.filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 0)).filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 1))
    (fun w : ℤ × ℤ ↦ w.1 % 5 = 2) f
  have h34 := Finset.sum_filter_add_sum_filter_not
    (((S.filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 0)).filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 1)).filter
      (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 2))
    (fun w : ℤ × ℤ ↦ w.1 % 5 = 3) f
  have hf1 : (S.filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 0)).filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 1) =
      S.filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 1) := by
    ext w; simp only [Finset.mem_filter, and_assoc]; refine and_congr_right fun _ ↦ ?_; omega
  have hf2 : ((S.filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 0)).filter
      (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 1)).filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 2) =
      S.filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 2) := by
    ext w; simp only [Finset.mem_filter, and_assoc]; refine and_congr_right fun _ ↦ ?_; omega
  have hf3 : (((S.filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 0)).filter
      (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 1)).filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 2)).filter
      (fun w : ℤ × ℤ ↦ w.1 % 5 = 3) =
      S.filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 3) := by
    ext w; simp only [Finset.mem_filter, and_assoc]; refine and_congr_right fun _ ↦ ?_; omega
  have hf4 : (((S.filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 0)).filter
      (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 1)).filter (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 2)).filter
      (fun w : ℤ × ℤ ↦ ¬ w.1 % 5 = 3) =
      S.filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 4) := by
    ext w; simp only [Finset.mem_filter, and_assoc]; refine and_congr_right fun _ ↦ ?_; omega
  rw [← h01, ← h12, ← h23, ← h34, hf1, hf2, hf3, hf4]; ring

private lemma rrFive_quad_iff_tri_0 (m s N : ℤ) :
    (5 * m) ^ 2 - 5 * m + ((5 * s) ^ 2 - 5 * s) = 2 * N ↔
      ↑10 * (m * (m + 1) / 2) + ↑15 * (m * (m - 1) / 2) +
        (↑10 * (s * (s + 1) / 2) + ↑15 * (s * (s - 1) / 2)) + ↑0 = N := by
  have h1 := int_two_mul_tri m; have h2 := int_two_mul_tri_pred m
  have h3 := int_two_mul_tri s; have h4 := int_two_mul_tri_pred s
  constructor <;> intro h <;> linarith

private lemma rrFive_quad_iff_tri_1 (m s N : ℤ) :
    (-5 * m + 1) ^ 2 - (-5 * m + 1) + ((-5 * s + 2) ^ 2 - (-5 * s + 2)) = 2 * N ↔
      ↑10 * (m * (m + 1) / 2) + ↑15 * (m * (m - 1) / 2) +
        (↑5 * (s * (s + 1) / 2) + ↑20 * (s * (s - 1) / 2)) + ↑1 = N := by
  have h1 := int_two_mul_tri m; have h2 := int_two_mul_tri_pred m
  have h3 := int_two_mul_tri s; have h4 := int_two_mul_tri_pred s
  constructor <;> intro h <;> linarith

private lemma rrFive_quad_iff_tri_2 (m s N : ℤ) :
    (-5 * m + 2) ^ 2 - (-5 * m + 2) + ((5 * s - 1) ^ 2 - (5 * s - 1)) = 2 * N ↔
      ↑5 * (m * (m + 1) / 2) + ↑20 * (m * (m - 1) / 2) +
        (↑5 * (s * (s + 1) / 2) + ↑20 * (s * (s - 1) / 2)) + ↑2 = N := by
  have h1 := int_two_mul_tri m; have h2 := int_two_mul_tri_pred m
  have h3 := int_two_mul_tri s; have h4 := int_two_mul_tri_pred s
  constructor <;> intro h <;> linarith

private lemma rrFive_hS0 (N : ℕ) :
    ∑ w ∈ (rrFiveUVSet N).filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 0), ((w.1 + w.2).negOnePow : ℤ) =
      coeff N (ramanujanF (-(X : ℤ⟦X⟧) ^ 10) (-X ^ 15) *
        ramanujanF (-(X : ℤ⟦X⟧) ^ 10) (-X ^ 15)) := by
  have h := coeff_ramanujanF_neg_mul_neg_shift_box (a₁ := 10) (b₁ := 15) (a₂ := 10) (b₂ := 15)
    (by decide) (by decide) (by decide) (by decide)
    (by omega : (N : ℤ) ≤ 2 * (N : ℤ) + 2) (Nat.zero_le N)
  simp only [Nat.sub_zero] at h
  rw [h]
  refine Finset.sum_bij (fun (w : ℤ × ℤ) _ ↦ (w.1 / 5, w.2 / 5)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, rrFiveUVSet, Finset.mem_product] at hw ⊢
    obtain ⟨r, hr⟩ := hw.1.2.2
    set m := w.1 / 5; set s := w.2 / 5
    have hm : w.1 = 5 * m := by omega
    have hs : w.2 = 5 * s := by omega
    have heq := hw.1.2.1; rw [hm, hs] at heq
    refine ⟨⟨rrFive_mem_box (by nlinarith [sq_nonneg s, sq_nonneg (m - 1)]),
      rrFive_mem_box (by nlinarith [sq_nonneg m, sq_nonneg (s - 1)])⟩,
      (rrFive_quad_iff_tri_0 m s (N : ℤ)).mp heq⟩
  · intro w₁ hw₁ w₂ hw₂ h
    simp only [Finset.mem_filter, rrFiveUVSet, Prod.mk.injEq] at hw₁ hw₂ h
    obtain ⟨r₁, hr₁⟩ := hw₁.1.2.2; obtain ⟨r₂, hr₂⟩ := hw₂.1.2.2
    exact Prod.ext (by omega) (by omega)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    have hq_quad := (rrFive_quad_iff_tri_0 q.1 q.2 (N : ℤ)).mpr hq.2
    have hq1_sq : q.1 ^ 2 ≤ (N : ℤ) := by
      have ha := int_two_sq_le_five_sq_sub_one q.1
      have hb := int_two_sq_le_five_sq_sub_one q.2
      linarith [sq_nonneg q.2]
    have hq2_sq : q.2 ^ 2 ≤ (N : ℤ) := by
      have ha := int_two_sq_le_five_sq_sub_one q.1
      have hb := int_two_sq_le_five_sq_sub_one q.2
      linarith [sq_nonneg q.1]
    have hq1_lin : -(N : ℤ) ≤ q.1 ∧ q.1 ≤ (N : ℤ) := by
      rcases eq_or_ne N 0 with rfl | hN
      · have h0 : q.1 = 0 := sq_eq_zero_iff.mp (le_antisymm hq1_sq (sq_nonneg q.1))
        rw [h0]; simp
      · have hN1 : (1 : ℤ) ≤ N := by omega
        constructor <;> nlinarith
    have hq2_lin : -(N : ℤ) ≤ q.2 ∧ q.2 ≤ (N : ℤ) := by
      rcases eq_or_ne N 0 with rfl | hN
      · have h0 : q.2 = 0 := sq_eq_zero_iff.mp (le_antisymm hq2_sq (sq_nonneg q.2))
        rw [h0]; simp
      · have hN1 : (1 : ℤ) ≤ N := by omega
        constructor <;> nlinarith
    refine ⟨(5 * q.1, 5 * q.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        ⟨hq_quad, ⟨2 * q.1 - q.2, by ring⟩⟩⟩,
      int_five_mul_emod q.1⟩, Prod.ext (by omega) (by omega)⟩
  · intro w hw
    simp only [Finset.mem_filter, rrFiveUVSet] at hw
    obtain ⟨r, hr⟩ := hw.1.2.2
    have hpar : (w.1 / 5 + w.2 / 5).negOnePow = (w.1 + w.2).negOnePow := by
      rw [Int.negOnePow_eq_iff]; exact ⟨-2 * (w.1 / 5 + w.2 / 5), by omega⟩
    rw [hpar]

private lemma rrFive_hS1 (N : ℕ) :
    ∑ w ∈ (rrFiveUVSet N).filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 1), ((w.1 + w.2).negOnePow : ℤ) =
      -(coeff N (X * (ramanujanF (-(X : ℤ⟦X⟧) ^ 10) (-X ^ 15) *
        ramanujanF (-(X : ℤ⟦X⟧) ^ 5) (-X ^ 20)))) := by
  rcases N with _ | M
  · have hempty : (rrFiveUVSet 0).filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw hmod
      rw [rrFiveUVSet, Finset.mem_filter] at hw
      obtain ⟨r, hr⟩ := hw.2.2
      have h0 : w.1 ^ 2 - w.1 + (w.2 ^ 2 - w.2) = 0 := by simpa using hw.2.1
      have hcases : (w.1 ≤ -4 ∨ 1 ≤ w.1) ∧ (w.2 ≤ -3 ∨ 2 ≤ w.2) := by omega
      rcases hcases with ⟨h1 | h1, h2 | h2⟩ <;> nlinarith [h0]
    rw [hempty, Finset.sum_empty]; simp
  · rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul]
    have hB' : ((M + 1 : ℕ) : ℤ) ≤ 2 * ((M + 1 : ℕ) : ℤ) + 2 := by omega
    have h := coeff_ramanujanF_neg_mul_neg_shift_box (s := 1) (a₁ := 10) (b₁ := 15)
      (a₂ := 5) (b₂ := 20) (by decide) (by decide) (by decide) (by decide) hB' (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [pow_one, h, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun (w : ℤ × ℤ) _ ↦ (-((w.1 - 1) / 5), -((w.2 - 2) / 5))) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, rrFiveUVSet, Finset.mem_product] at hw ⊢
      obtain ⟨r, hr⟩ := hw.1.2.2
      set m := -((w.1 - 1) / 5); set s := -((w.2 - 2) / 5)
      have hm : w.1 = -5 * m + 1 := by omega
      have hs : w.2 = -5 * s + 2 := by omega
      have heq := hw.1.2.1; rw [hm, hs] at heq
      have htri := (rrFive_quad_iff_tri_1 m s ((M + 1 : ℕ) : ℤ)).mp heq
      refine ⟨⟨rrFive_mem_box (by nlinarith [sq_nonneg s, sq_nonneg (m - 1)]),
        rrFive_mem_box (by nlinarith [sq_nonneg m, sq_nonneg (s - 1)])⟩, by simpa using htri⟩
    · intro w₁ hw₁ w₂ hw₂ h
      simp only [Finset.mem_filter, rrFiveUVSet, Prod.mk.injEq] at hw₁ hw₂ h
      obtain ⟨r₁, hr₁⟩ := hw₁.1.2.2; obtain ⟨r₂, hr₂⟩ := hw₂.1.2.2
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      have hq_quad := (rrFive_quad_iff_tri_1 q.1 q.2 ((M + 1 : ℕ) : ℤ)).mpr (by simpa using hq.2)
      have hq1_sq : q.1 ^ 2 ≤ ((M + 1 : ℕ) : ℤ) := by
        have ha := int_two_sq_le_five_sq_sub_one q.1
        have hb := int_two_sq_le_five_sq_sub_three q.2
        linarith [sq_nonneg q.2]
      have hq2_sq : q.2 ^ 2 ≤ ((M + 1 : ℕ) : ℤ) := by
        have ha := int_two_sq_le_five_sq_sub_one q.1
        have hb := int_two_sq_le_five_sq_sub_three q.2
        linarith [sq_nonneg q.1]
      have hM1 : (1 : ℤ) ≤ ((M + 1 : ℕ) : ℤ) := by omega
      have hq1_lin : -((M + 1 : ℕ) : ℤ) ≤ q.1 ∧ q.1 ≤ ((M + 1 : ℕ) : ℤ) := by
        constructor <;> nlinarith
      have hq2_lin : -((M + 1 : ℕ) : ℤ) ≤ q.2 ∧ q.2 ≤ ((M + 1 : ℕ) : ℤ) := by
        constructor <;> nlinarith
      refine ⟨(-5 * q.1 + 1, -5 * q.2 + 2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
          ⟨hq_quad, ⟨-2 * q.1 + q.2, by ring⟩⟩⟩,
        int_neg_five_mul_add_one_emod q.1⟩, Prod.ext (by omega) (by omega)⟩
    · intro w hw
      simp only [Finset.mem_filter, rrFiveUVSet] at hw
      obtain ⟨r, hr⟩ := hw.1.2.2
      set m := -((w.1 - 1) / 5); set s := -((w.2 - 2) / 5)
      have hpar : (w.1 + w.2).negOnePow = -((m + s).negOnePow) := by
        rw [neg_eq_neg_one_mul, show (-1 : ℤˣ) = (1 : ℤ).negOnePow by rfl,
          ← Int.negOnePow_add, Int.negOnePow_eq_iff]
        exact ⟨-3 * m - 3 * s + 1, by omega⟩
      rw [hpar]; simp

private lemma rrFive_hS2 (N : ℕ) :
    ∑ w ∈ (rrFiveUVSet N).filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 2), ((w.1 + w.2).negOnePow : ℤ) =
      -(coeff N (X ^ 2 * (ramanujanF (-(X : ℤ⟦X⟧) ^ 5) (-X ^ 20) *
        ramanujanF (-(X : ℤ⟦X⟧) ^ 5) (-X ^ 20)))) := by
  by_cases hN2 : N < 2
  · have hempty : (rrFiveUVSet N).filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw hmod
      rw [rrFiveUVSet, Finset.mem_filter] at hw
      obtain ⟨r, hr⟩ := hw.2.2
      have hcases : (w.1 ≤ -3 ∨ 2 ≤ w.1) ∧ (w.2 ≤ -1 ∨ 4 ≤ w.2) := by omega
      rcases hcases with ⟨h1 | h1, h2 | h2⟩ <;> nlinarith [hw.2.1]
    rw [hempty, Finset.sum_empty]
    have h0 : coeff N (X ^ 2 * (ramanujanF (-(X : ℤ⟦X⟧) ^ 5) (-X ^ 20) *
        ramanujanF (-(X : ℤ⟦X⟧) ^ 5) (-X ^ 20))) = 0 := by
      rw [coeff_X_pow_mul']; simp [hN2]
    rw [h0, neg_zero]
  · push Not at hN2
    rw [coeff_X_pow_mul']
    simp only [hN2, ↓reduceIte]
    have h := coeff_ramanujanF_neg_mul_neg_shift_box (a₁ := 5) (b₁ := 20) (a₂ := 5) (b₂ := 20)
      (by decide) (by decide) (by decide) (by decide)
      (by omega : (N : ℤ) ≤ 2 * (N : ℤ) + 2) hN2
    rw [h, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun (w : ℤ × ℤ) _ ↦ (-((w.1 - 2) / 5), (w.2 + 1) / 5)) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, rrFiveUVSet, Finset.mem_product] at hw ⊢
      obtain ⟨r, hr⟩ := hw.1.2.2
      set m := -((w.1 - 2) / 5); set s := (w.2 + 1) / 5
      have hm : w.1 = -5 * m + 2 := by omega
      have hs : w.2 = 5 * s - 1 := by omega
      have heq := hw.1.2.1; rw [hm, hs] at heq
      refine ⟨⟨rrFive_mem_box (by nlinarith [sq_nonneg s, sq_nonneg (m - 1)]),
        rrFive_mem_box (by nlinarith [sq_nonneg m, sq_nonneg (s - 1)])⟩,
        (rrFive_quad_iff_tri_2 m s (N : ℤ)).mp heq⟩
    · intro w₁ hw₁ w₂ hw₂ h
      simp only [Finset.mem_filter, rrFiveUVSet, Prod.mk.injEq] at hw₁ hw₂ h
      obtain ⟨r₁, hr₁⟩ := hw₁.1.2.2; obtain ⟨r₂, hr₂⟩ := hw₂.1.2.2
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      have hq_quad := (rrFive_quad_iff_tri_2 q.1 q.2 (N : ℤ)).mpr hq.2
      have hq1_sq : q.1 ^ 2 ≤ (N : ℤ) := by
        have ha := int_two_sq_le_five_sq_sub_three q.1
        have hb := int_two_sq_le_five_sq_sub_three q.2
        linarith [sq_nonneg q.2]
      have hq2_sq : q.2 ^ 2 ≤ (N : ℤ) := by
        have ha := int_two_sq_le_five_sq_sub_three q.1
        have hb := int_two_sq_le_five_sq_sub_three q.2
        linarith [sq_nonneg q.1]
      have hN1 : (1 : ℤ) ≤ N := by omega
      have hq1_lin : -(N : ℤ) ≤ q.1 ∧ q.1 ≤ (N : ℤ) := by
        constructor <;> nlinarith
      have hq2_lin : -(N : ℤ) ≤ q.2 ∧ q.2 ≤ (N : ℤ) := by
        constructor <;> nlinarith
      refine ⟨(-5 * q.1 + 2, 5 * q.2 - 1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
          ⟨hq_quad, ⟨-2 * q.1 - q.2 + 1, by ring⟩⟩⟩,
        int_neg_five_mul_add_two_emod q.1⟩, Prod.ext (by omega) (by omega)⟩
    · intro w hw
      simp only [Finset.mem_filter, rrFiveUVSet] at hw
      obtain ⟨r, hr⟩ := hw.1.2.2
      set m := -((w.1 - 2) / 5); set s := (w.2 + 1) / 5
      have hpar : (w.1 + w.2).negOnePow = -((m + s).negOnePow) := by
        rw [neg_eq_neg_one_mul, show (-1 : ℤˣ) = (1 : ℤ).negOnePow by rfl,
          ← Int.negOnePow_add, Int.negOnePow_eq_iff]
        exact ⟨-3 * m + 2 * s, by omega⟩
      rw [hpar]; simp

private lemma rrFive_hS3 (N : ℕ) :
    ∑ w ∈ (rrFiveUVSet N).filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 3),
      ((w.1 + w.2).negOnePow : ℤ) = 0 := by
  refine Finset.sum_involution (fun w _ ↦ (-w.1 + 1, w.2)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, rrFiveUVSet] at hw
    have hpar : ((-w.1 + 1, w.2).1 + (-w.1 + 1, w.2).2).negOnePow = -((w.1 + w.2).negOnePow) := by
      rw [neg_eq_neg_one_mul (w.1 + w.2).negOnePow,
        show (-1 : ℤˣ) = (1 : ℤ).negOnePow by rfl, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨-w.1, by omega⟩
    rw [hpar]; simp
  · intro w hw _
    simp only [Finset.mem_filter, rrFiveUVSet] at hw
    intro h; have h1 := congrArg Prod.fst h; dsimp only at h1; omega
  · intro w hw
    simp only [Finset.mem_filter, rrFiveUVSet, Finset.mem_product, Finset.mem_Icc] at hw ⊢
    obtain ⟨r, hr⟩ := hw.1.2.2
    set q := w.1 / 5
    have hw1 : w.1 = 5 * q + 3 := by omega
    have hmod : (-w.1 + 1) % 5 = 3 := by rw [hw1]; omega
    have hw1_gt : -3 * (2 * (N : ℤ) + 2) - 2 ≤ w.1 := by
      have h1 : 0 ≤ w.2 ^ 2 - w.2 := by rcases le_or_gt w.2 0 with h | h <;> nlinarith
      nlinarith [hw.1.2.1]
    refine ⟨⟨⟨⟨by linarith [hw.1.1.1.2], by linarith [hw1_gt]⟩, hw.1.1.2⟩,
      ⟨by linarith [hw.1.2.1], ⟨-4 * q + r - 2, by linarith⟩⟩⟩, hmod⟩
  · intro w _; exact Prod.ext (by omega) rfl

private lemma rrFive_hS4 (N : ℕ) :
    ∑ w ∈ (rrFiveUVSet N).filter (fun w : ℤ × ℤ ↦ w.1 % 5 = 4),
      ((w.1 + w.2).negOnePow : ℤ) = 0 := by
  refine Finset.sum_involution (fun w _ ↦ (w.1, -w.2 + 1)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, rrFiveUVSet] at hw
    have hpar : ((w.1, -w.2 + 1).1 + (w.1, -w.2 + 1).2).negOnePow = -((w.1 + w.2).negOnePow) := by
      rw [neg_eq_neg_one_mul (w.1 + w.2).negOnePow,
        show (-1 : ℤˣ) = (1 : ℤ).negOnePow by rfl, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
      exact ⟨-w.2, by omega⟩
    rw [hpar]; simp
  · intro w hw _
    simp only [Finset.mem_filter, rrFiveUVSet] at hw
    intro h; have h2 := congrArg Prod.snd h; dsimp only at h2; omega
  · intro w hw
    simp only [Finset.mem_filter, rrFiveUVSet, Finset.mem_product, Finset.mem_Icc] at hw ⊢
    obtain ⟨r, hr⟩ := hw.1.2.2
    set q := w.1 / 5
    have hw1 : w.1 = 5 * q + 4 := by omega
    have hw2_gt : -3 * (2 * (N : ℤ) + 2) - 2 ≤ w.2 := by
      have h1 : 0 ≤ w.1 ^ 2 - w.1 := by rcases le_or_gt w.1 0 with h | h <;> nlinarith
      nlinarith [hw.1.2.1]
    refine ⟨⟨⟨hw.1.1.1, ⟨by linarith [hw.1.1.2.2], by linarith [hw2_gt]⟩⟩,
      ⟨by linarith [hw.1.2.1], ⟨4 * q - r + 3, by linarith⟩⟩⟩, hw.2⟩
  · intro w _; exact Prod.ext rfl (by omega)

private lemma rrFive_ramanujanF_identity :
    ramanujanF (-X : ℤ⟦X⟧) (-X ^ 4) * ramanujanF (-(X : ℤ⟦X⟧) ^ 2) (-X ^ 3) =
      ramanujanF (-(X : ℤ⟦X⟧) ^ 10) (-X ^ 15) ^ 2 -
        X * (ramanujanF (-(X : ℤ⟦X⟧) ^ 10) (-X ^ 15) *
          ramanujanF (-(X : ℤ⟦X⟧) ^ 5) (-X ^ 20)) -
        X ^ 2 * ramanujanF (-(X : ℤ⟦X⟧) ^ 5) (-X ^ 20) ^ 2 := by
  ext N
  rw [map_sub, map_sub, rrFive_hUV,
    rrFive_hmod5_part (rrFiveUVSet N) (fun w ↦ ((w.1 + w.2).negOnePow : ℤ)),
    rrFive_hS0, rrFive_hS1, rrFive_hS2, rrFive_hS3, rrFive_hS4, sq, sq]; ring_nf

private lemma rrFive_mul_eulerProd25 :
    rrFiveNumInt * rrFiveDenInt * eulerProd ℤ 25 (NeZero.ne 25) =
      eulerProd ℤ 5 (NeZero.ne 5) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  dsimp only [rrFiveNumInt, rrFiveDenInt]
  have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 5)
    (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (5 * (i + 1)))
    (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  rw [eulerProd_eq_tprod 5 (NeZero.ne 5), eulerProd_eq_tprod 25 (NeZero.ne 25), h]
  have h0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * (5 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 5)) := by
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  have h1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * (5 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 10)) := by
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  have h2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * (5 * n + 2 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 15)) := by
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  have h3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * (5 * n + 3 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 20)) := by
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  have h4 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * (5 * n + 4 + 1)))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * (n + 1))) := by
    refine tprod_congr fun n ↦ ?_; congr 2; omega
  rw [h0, h1, h2, h3, h4]; ring

private lemma rrFive_product_identity_int :
    eulerProd ℤ 1 (NeZero.ne 1) * eulerProd ℤ 5 (NeZero.ne 5) =
      (eulerProd ℤ 25 (NeZero.ne 25) * rrFiveNumInt) ^ 2 -
        X * (eulerProd ℤ 5 (NeZero.ne 5) * eulerProd ℤ 25 (NeZero.ne 25)) -
        X ^ 2 * (eulerProd ℤ 25 (NeZero.ne 25) * rrFiveDenInt) ^ 2 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  set f1 := eulerProd ℤ 1 (NeZero.ne 1)
  set f5 := eulerProd ℤ 5 (NeZero.ne 5)
  set f25 := eulerProd ℤ 25 (NeZero.ne 25)
  have h5_split : rrFiveNumInt * rrFiveDenInt * f25 = f5 := rrFive_mul_eulerProd25
  have h1_split : f1 =
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4))) * f5 := by
    dsimp only [f1, f5]
    have h := tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 5)
      (g := fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (i + 1))
      (fun d ↦ ⟨d + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩)
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
    rw [eulerProd_eq_tprod 1 (NeZero.ne 1), eulerProd_eq_tprod 5 (NeZero.ne 5)]
    simp only [one_mul]
    have h0 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 0 + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1)) := by
      refine tprod_congr fun n ↦ ?_; congr 2
    have h1 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1 + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2)) := by
      refine tprod_congr fun n ↦ ?_; congr 2
    have h2 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2 + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3)) := by
      refine tprod_congr fun n ↦ ?_; congr 2
    have h3 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3 + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4)) := by
      refine tprod_congr fun n ↦ ?_; congr 2
    have h4 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4 + 1))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * (n + 1))) := by
      refine tprod_congr fun n ↦ ?_; congr 2
    rw [h, h0, h1, h2, h3, h4]
  have hF14 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4))) * f5 =
      ramanujanF (-X : ℤ⟦X⟧) (-X ^ 4) := by
    dsimp only [f5]
    rw [ramanujanF_eq_tprod (by simp) (by simp), eulerProd_eq_tprod 5 (NeZero.ne 5)]
    have hab : (-X : ℤ⟦X⟧) * (-X ^ 4) = X ^ 5 := by ring
    rw [hab]
    congr 1
    · congr 1
      · refine tprod_congr fun n ↦ ?_
        rw [← pow_mul, neg_mul, ← pow_succ', ← sub_eq_add_neg]
      · refine tprod_congr fun n ↦ ?_
        rw [← pow_mul, neg_mul, ← pow_add, add_comm 4, ← sub_eq_add_neg]
    · refine tprod_congr fun n ↦ ?_; rw [← pow_mul]
  have hF23 : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
      (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3))) * f5 =
      ramanujanF (-(X : ℤ⟦X⟧) ^ 2) (-X ^ 3) := by
    dsimp only [f5]
    rw [ramanujanF_eq_tprod (by simp) (by simp), eulerProd_eq_tprod 5 (NeZero.ne 5)]
    have hab : (-(X : ℤ⟦X⟧) ^ 2) * (-X ^ 3) = X ^ 5 := by ring
    rw [hab]
    congr 1
    · congr 1
      · refine tprod_congr fun n ↦ ?_
        rw [← pow_mul, neg_mul, ← pow_add, add_comm 2, ← sub_eq_add_neg]
      · refine tprod_congr fun n ↦ ?_
        rw [← pow_mul, neg_mul, ← pow_add, add_comm 3, ← sub_eq_add_neg]
    · refine tprod_congr fun n ↦ ?_; rw [← pow_mul]
  have hFN : f25 * rrFiveNumInt = ramanujanF (-(X : ℤ⟦X⟧) ^ 10) (-X ^ 15) := by
    dsimp only [rrFiveNumInt, f25]
    rw [ramanujanF_eq_tprod (by simp) (by simp), eulerProd_eq_tprod 25 (NeZero.ne 25)]
    have hab : (-(X : ℤ⟦X⟧) ^ 10) * (-X ^ 15) = X ^ 25 := by ring
    rw [hab]
    have ha : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 10))) =
        ∏' n : ℕ, (1 + -(X : ℤ⟦X⟧) ^ 10 * (X ^ 25) ^ n) := by
      refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_add, add_comm 10, ← sub_eq_add_neg]
    have hb : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 15))) =
        ∏' n : ℕ, (1 + -X ^ 15 * (X ^ 25) ^ n) := by
      refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_add, add_comm 15, ← sub_eq_add_neg]
    have hc : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * (n + 1)))) =
        ∏' n : ℕ, (1 - (X ^ 25) ^ (n + 1)) := by
      refine tprod_congr fun n ↦ ?_; rw [← pow_mul]
    rw [ha, hb, hc]; ring
  have hFD : f25 * rrFiveDenInt = ramanujanF (-(X : ℤ⟦X⟧) ^ 5) (-X ^ 20) := by
    dsimp only [rrFiveDenInt, f25]
    rw [ramanujanF_eq_tprod (by simp) (by simp), eulerProd_eq_tprod 25 (NeZero.ne 25)]
    have hab : (-(X : ℤ⟦X⟧) ^ 5) * (-X ^ 20) = X ^ 25 := by ring
    rw [hab]
    have ha : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 5))) =
        ∏' n : ℕ, (1 + -(X : ℤ⟦X⟧) ^ 5 * (X ^ 25) ^ n) := by
      refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_add, add_comm 5, ← sub_eq_add_neg]
    have hb : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 20))) =
        ∏' n : ℕ, (1 + -X ^ 20 * (X ^ 25) ^ n) := by
      refine tprod_congr fun n ↦ ?_
      rw [← pow_mul, neg_mul, ← pow_add, add_comm 20, ← sub_eq_add_neg]
    have hc : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * (n + 1)))) =
        ∏' n : ℕ, (1 - (X ^ 25) ^ (n + 1)) := by
      refine tprod_congr fun n ↦ ?_; rw [← pow_mul]
    rw [ha, hb, hc]; ring
  have hLHS : f1 * f5 =
      ramanujanF (-X : ℤ⟦X⟧) (-X ^ 4) * ramanujanF (-(X : ℤ⟦X⟧) ^ 2) (-X ^ 3) := by
    rw [← hF14, ← hF23, h1_split]; ring
  have hMID : f5 * f25 =
      ramanujanF (-(X : ℤ⟦X⟧) ^ 10) (-X ^ 15) * ramanujanF (-(X : ℤ⟦X⟧) ^ 5) (-X ^ 20) := by
    rw [← hFN, ← hFD, ← h5_split]; ring
  rw [hLHS, hFN, hFD, hMID]
  exact rrFive_ramanujanF_identity

/-- **Lemma 2.2** (`\label{lemma2}`, `\eqref{lemma2.1}`): Ramanujan's $5$-dissection of $f_1$:
$f_1 = f_{25}\left(a - q - \frac{q^2}{a}\right)$, where
$a = (q^{10}, q^{15}; q^{25})_\infty / (q^5, q^{20}; q^{25})_\infty$. -/
theorem eulerProd_one_five_dissection (R : Type*) [CommRing R] :
    eulerProd R 1 (NeZero.ne 1) =
      eulerProd R 25 (NeZero.ne 25) *
        (rogersRamanujanFiveInv R - X - X ^ 2 * Ring.inverse (rogersRamanujanFiveInv R)) := by
  have hint : eulerProd ℤ 1 (NeZero.ne 1) =
      eulerProd ℤ 25 (NeZero.ne 25) *
        (rogersRamanujanFiveInv ℤ - X - X ^ 2 * Ring.inverse (rogersRamanujanFiveInv ℤ)) := by
    have h := rrFive_product_identity_int
    have ha : rogersRamanujanFiveInv ℤ = rrFiveNumInt * Ring.inverse rrFiveDenInt := by
      simp [rogersRamanujanFiveInv]
    have hainv : Ring.inverse (rogersRamanujanFiveInv ℤ) =
        rrFiveDenInt * Ring.inverse rrFiveNumInt := by
      refine (isUnit_rogersRamanujanFiveInv ℤ).mul_left_cancel ?_
      rw [Ring.mul_inverse_cancel _ (isUnit_rogersRamanujanFiveInv ℤ), ha]
      symm
      calc (rrFiveNumInt * Ring.inverse rrFiveDenInt) * (rrFiveDenInt * Ring.inverse rrFiveNumInt)
          = (rrFiveNumInt * Ring.inverse rrFiveNumInt) *
              (rrFiveDenInt * Ring.inverse rrFiveDenInt) := by ring
        _ = 1 * 1 := by
              rw [Ring.mul_inverse_cancel _ isUnit_rrFiveNumInt,
                Ring.mul_inverse_cancel _ isUnit_rrFiveDenInt]
        _ = 1 := mul_one 1
    rw [hainv, ha]
    refine (isUnit_eulerProd ℤ 5 (NeZero.ne 5)).mul_right_cancel ?_
    have hn : rrFiveNumInt * Ring.inverse rrFiveNumInt = 1 :=
      Ring.mul_inverse_cancel _ isUnit_rrFiveNumInt
    have hd : rrFiveDenInt * Ring.inverse rrFiveDenInt = 1 :=
      Ring.mul_inverse_cancel _ isUnit_rrFiveDenInt
    rw [h, ← rrFive_mul_eulerProd25]
    calc (eulerProd ℤ 25 (NeZero.ne 25) * rrFiveNumInt) ^ 2 -
          X * (rrFiveNumInt * rrFiveDenInt * eulerProd ℤ 25 (NeZero.ne 25) *
            eulerProd ℤ 25 (NeZero.ne 25)) -
          X ^ 2 * (eulerProd ℤ 25 (NeZero.ne 25) * rrFiveDenInt) ^ 2
        = eulerProd ℤ 25 (NeZero.ne 25) ^ 2 * rrFiveNumInt ^ 2 *
            (rrFiveDenInt * Ring.inverse rrFiveDenInt) -
          X * (rrFiveNumInt * rrFiveDenInt * eulerProd ℤ 25 (NeZero.ne 25)) *
            eulerProd ℤ 25 (NeZero.ne 25) -
          X ^ 2 * eulerProd ℤ 25 (NeZero.ne 25) ^ 2 * rrFiveDenInt ^ 2 *
            (rrFiveNumInt * Ring.inverse rrFiveNumInt) := by
              rw [hd, hn]; ring
      _ = eulerProd ℤ 25 (NeZero.ne 25) *
            (rrFiveNumInt * Ring.inverse rrFiveDenInt - X -
              X ^ 2 * (rrFiveDenInt * Ring.inverse rrFiveNumInt)) *
            (rrFiveNumInt * rrFiveDenInt * eulerProd ℤ 25 (NeZero.ne 25)) := by ring
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hint
  have haR : PowerSeries.map (Int.castRingHom R) (rogersRamanujanFiveInv ℤ) =
      rogersRamanujanFiveInv R := by
    simp [rogersRamanujanFiveInv]
  simp only [map_mul, map_sub, map_pow, map_X, map_eulerProd,
    map_ringInverse_of_isUnit _ (isUnit_rogersRamanujanFiveInv ℤ), haR] at hm
  exact hm

/-- Counterexample to the misprinted denominator base $q^{20}$ in Lemma 2.2 (line 162 of
`ONTHEA_1.TEX`), where $a_{\mathrm{mis}} = (q^{10}, q^{15}; q^{25})_\infty /
(q^{10}, q^5; q^{20})_\infty$: the $q^{10}$ coefficient of $f_{25}(a_{\mathrm{mis}} - q -
q^2 / a_{\mathrm{mis}})$ is $1 \ne 0 = [q^{10}] f_1$. -/
theorem misprinted_lemma2_counterexample :
    let _ : TopologicalSpace ℤ := ⊥
    let amis : ℤ⟦X⟧ :=
      ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 10))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 15)))) *
      Ring.inverse ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (20 * n + 10))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (20 * n + 5))))
    coeff 10 (eulerProd ℤ 25 (NeZero.ne 25) * (amis - X - X ^ 2 * Ring.inverse amis)) ≠
      coeff 10 (eulerProd ℤ 1 (NeZero.ne 1)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  dsimp only
  set num := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 10))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 15)))
  set den := (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (20 * n + 10))) *
    (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (20 * n + 5)))
  set amis := num * Ring.inverse den
  have h1_10 : coeff 10 (eulerProd ℤ 1 (NeZero.ne 1)) = 0 := by
    rw [eulerProd_one]
    refine coeff_pentagonalSeries_eq_zero ℤ ?_
    rintro ⟨k, hk⟩
    have hcases : k ≤ -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    rcases hcases with h | rfl | rfl | rfl | rfl | rfl | h
    · have : (30 : ℤ) ≤ k * (3 * k - 1) := by nlinarith
      have : (15 : ℤ) ≤ k * (3 * k - 1) / 2 := Int.le_ediv_of_mul_le (by decide) this
      rw [pentagonal_def] at hk; omega
    · grind [pentagonal_def]
    · grind [pentagonal_def]
    · grind [pentagonal_def]
    · grind [pentagonal_def]
    · grind [pentagonal_def]
    · have : (24 : ℤ) ≤ k * (3 * k - 1) := by nlinarith
      have : (12 : ℤ) ≤ k * (3 * k - 1) / 2 := Int.le_ediv_of_mul_le (by decide) this
      rw [pentagonal_def] at hk; omega
  have hprod_high : ∀ (s : Finset ℕ) (e : ℕ → ℕ) (k : ℕ),
      (∀ n ∈ s, k < e n) →
      coeff k (∏ n ∈ s, (1 - (X : ℤ⟦X⟧) ^ e n)) = if k = 0 then 1 else 0 := by
    intro s e k hgt
    induction s using Finset.induction_on with
    | empty => simp [coeff_one]
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, coeff_mul, Finset.sum_eq_single (0, k)]
      · have hxe : k < e x := hgt x (Finset.mem_insert_self x s)
        have h0 : coeff 0 (1 - (X : ℤ⟦X⟧) ^ e x) = 1 := by
          rw [map_sub, coeff_one, coeff_X_pow]
          simp [show 0 ≠ e x by omega]
        rw [h0, one_mul]
        exact ih fun n hn ↦ hgt n (Finset.mem_insert_of_mem hn)
      · intro p hp hp0
        have hp' := Finset.mem_antidiagonal.mp hp
        have hp1 : p.1 ≠ 0 := fun h ↦ hp0 (Prod.ext h (by omega))
        have hxe : k < e x := hgt x (Finset.mem_insert_self x s)
        have hcp1 : coeff p.1 (1 - (X : ℤ⟦X⟧) ^ e x) = 0 := by
          rw [map_sub, coeff_one, coeff_X_pow]
          simp [hp1, show p.1 ≠ e x by omega]
        rw [hcp1, zero_mul]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot
  have htprod_coeff : ∀ (a b : ℕ) (ha : 20 ≤ a) (hb : 0 < b) (k : ℕ), k ≤ 10 →
      coeff k (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (a * n + b))) =
        (if k = 0 then 1 else 0) - (if k = b then 1 else 0) := by
    intro a b ha hb k hk
    have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d : ℕ ↦ Finset.range (d + 1))
      (g := fun n : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (a * n + b)) fun d i hi ↦ by
        have hid : d + 1 ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith))
    rw [hp.tprod_eq, coeff_mk, Finset.prod_range_succ', mul_comm, coeff_mul,
      Finset.sum_eq_single (k, 0)]
    · have htail := hprod_high (Finset.range k) (fun n ↦ a * (n + 1) + b) 0
        (fun n _ ↦ by nlinarith)
      simp only [↓reduceIte] at htail
      rw [htail, mul_one, mul_zero, zero_add, map_sub, coeff_one, coeff_X_pow]
    · intro p hp hp0
      have hp' := Finset.mem_antidiagonal.mp hp
      have hp2 : p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext (by omega) h)
      have htail := hprod_high (Finset.range k) (fun n ↦ a * (n + 1) + b) p.2
        (fun n _ ↦ by nlinarith)
      simp only [hp2, ↓reduceIte] at htail
      rw [htail, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) hnot
  have hnum_coeff : ∀ k ≤ 10, coeff k num = if k = 0 then 1 else if k = 10 then -1 else 0 := by
    intro k hk
    dsimp only [num]
    rw [coeff_mul]
    have h1 : ∀ i ≤ 10, coeff i (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 10))) =
        if i = 0 then 1 else if i = 10 then -1 else 0 := by
      intro i hi
      rw [htprod_coeff 25 10 (by decide) (by decide) i hi]
      split_ifs <;> omega
    have h2 : ∀ j ≤ 10, coeff j (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (25 * n + 15))) =
        if j = 0 then 1 else 0 := by
      intro j hj
      rw [htprod_coeff 25 15 (by decide) (by decide) j hj]
      split_ifs <;> omega
    rw [Finset.sum_eq_single (k, 0)]
    · simp [h1 k hk, h2 0 (by decide)]
    · intro p hp hp0
      have hp' := Finset.mem_antidiagonal.mp hp
      have hp2 : p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext (by omega) h)
      simp [h2 p.2 (by omega), hp2]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero k)) hnot
  have hden_coeff : ∀ k ≤ 10, coeff k den =
      if k = 0 then 1 else if k = 5 then -1 else if k = 10 then -1 else 0 := by
    intro k hk
    dsimp only [den]
    rw [coeff_mul]
    have h1 : ∀ i ≤ 10, coeff i (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (20 * n + 10))) =
        if i = 0 then 1 else if i = 10 then -1 else 0 := by
      intro i hi
      rw [htprod_coeff 20 10 (by decide) (by decide) i hi]
      split_ifs <;> omega
    have h2 : ∀ j ≤ 10, coeff j (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (20 * n + 5))) =
        if j = 0 then 1 else if j = 5 then -1 else 0 := by
      intro j hj
      rw [htprod_coeff 20 5 (by decide) (by decide) j hj]
      split_ifs <;> omega
    rcases eq_or_lt_of_le hk with rfl | hk10
    · rw [← Finset.sum_subset (s₁ := {(0, 10), (10, 0)})]
      · rw [Finset.sum_pair (by decide)]
        simp [h1 0 (by decide), h1 10 (by decide), h2 0 (by decide), h2 10 (by decide)]
      · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (by decide)
      · intro p hp hnot
        have hp' := Finset.mem_antidiagonal.mp hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hp1 : p.1 ≠ 0 ∧ p.1 ≠ 10 :=
          ⟨fun h ↦ hnot.1 (Prod.ext h (by omega)), fun h ↦ hnot.2 (Prod.ext h (by omega))⟩
        simp [h1 p.1 (by omega), hp1.1, hp1.2]
    · rw [Finset.sum_eq_single (0, k)]
      · simp only [h1 0 (by decide), ↓reduceIte, one_mul, h2 k hk]
        split_ifs <;> omega
      · intro p hp hp0
        have hp' := Finset.mem_antidiagonal.mp hp
        have hp1 : p.1 ≠ 0 := fun h ↦ hp0 (Prod.ext h (by omega))
        simp [h1 p.1 (by omega), hp1, show p.1 ≠ 10 by omega]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot
  have huden : IsUnit den := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hden_coeff 0 (by decide)]
    norm_num
  have hinv_den : ∀ k ≤ 10, coeff k (Ring.inverse den) =
      if k = 0 then 1 else if k = 5 then 1 else if k = 10 then 2 else 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hmul := congrArg (coeff k) (Ring.mul_inverse_cancel den huden)
      rw [coeff_mul, coeff_one] at hmul
      by_cases hk5 : k < 5
      · rw [Finset.sum_eq_single (0, k)] at hmul
        · simp only [hden_coeff 0 (by decide), ↓reduceIte, one_mul] at hmul
          rw [hmul]; split_ifs <;> omega
        · intro p hp hp0
          have hp' := Finset.mem_antidiagonal.mp hp
          have hp1 : p.1 ≠ 0 := fun h ↦ hp0 (Prod.ext h (by omega))
          simp [hden_coeff p.1 (by omega), hp1, show p.1 ≠ 5 by omega, show p.1 ≠ 10 by omega]
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot
      · by_cases hk10 : k < 10
        · rw [← Finset.sum_subset (s₁ := {(0, k), (5, k - 5)})] at hmul
          · rw [Finset.sum_pair (fun h ↦ by have := congrArg Prod.fst h; simp at this)] at hmul
            simp only [hden_coeff 0 (by decide), hden_coeff 5 (by decide), ↓reduceIte,
              OfNat.ofNat_ne_zero, one_mul, neg_one_mul] at hmul
            have ih' := ih (k - 5) (by omega) (by omega)
            rw [ih'] at hmul
            split_ifs at hmul ⊢ <;> omega
          · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (by omega)
          · intro p hp hnot
            have hp' := Finset.mem_antidiagonal.mp hp
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hp1 : p.1 ≠ 0 ∧ p.1 ≠ 5 :=
              ⟨fun h ↦ hnot.1 (Prod.ext h (by omega)), fun h ↦ hnot.2 (Prod.ext h (by omega))⟩
            simp [hden_coeff p.1 (by omega), hp1.1, hp1.2, show p.1 ≠ 10 by omega]
        · have hk_eq : k = 10 := by omega
          subst hk_eq
          rw [← Finset.sum_subset (s₁ := {(0, 10), (5, 5), (10, 0)})] at hmul
          · have hsum3 : ∑ x ∈ ({(0, 10), (5, 5), (10, 0)} : Finset (ℕ × ℕ)),
                coeff x.1 den * coeff x.2 (Ring.inverse den) =
                coeff 0 den * coeff 10 (Ring.inverse den) +
                  (coeff 5 den * coeff 5 (Ring.inverse den) +
                    coeff 10 den * coeff 0 (Ring.inverse den)) := by
              rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
            rw [hsum3] at hmul
            have hd0 := hden_coeff 0 (by decide)
            have hd5 := hden_coeff 5 (by decide)
            have hd10 := hden_coeff 10 (by decide)
            have ih5 := ih 5 (by omega) (by omega)
            have ih0 := ih 0 (by omega) (by omega)
            simp only [↓reduceIte, OfNat.ofNat_ne_zero] at hd0 hd5 hd10 ih5 ih0
            rw [hd0, hd5, hd10, ih5, ih0] at hmul
            omega
          · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (by decide)
          · intro p hp hnot
            have hp' := Finset.mem_antidiagonal.mp hp
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hp1 : p.1 ≠ 0 ∧ p.1 ≠ 5 ∧ p.1 ≠ 10 :=
              ⟨fun h ↦ hnot.1 (Prod.ext h (by omega)),
               fun h ↦ hnot.2.1 (Prod.ext h (by omega)),
               fun h ↦ hnot.2.2 (Prod.ext h (by omega))⟩
            simp [hden_coeff p.1 (by omega), hp1.1, hp1.2.1, hp1.2.2]
  have hamis_coeff : ∀ k ≤ 10, coeff k amis =
      if k = 0 then 1 else if k = 5 then 1 else if k = 10 then 1 else 0 := by
    intro k hk
    dsimp only [amis]
    rw [coeff_mul]
    rcases eq_or_lt_of_le hk with rfl | hk10
    · rw [← Finset.sum_subset (s₁ := {(0, 10), (10, 0)})]
      · rw [Finset.sum_pair (by decide)]
        simp [hnum_coeff 0 (by decide), hnum_coeff 10 (by decide),
          hinv_den 0 (by decide), hinv_den 10 (by decide)]
      · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (by decide)
      · intro p hp hnot
        have hp' := Finset.mem_antidiagonal.mp hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hp1 : p.1 ≠ 0 ∧ p.1 ≠ 10 :=
          ⟨fun h ↦ hnot.1 (Prod.ext h (by omega)), fun h ↦ hnot.2 (Prod.ext h (by omega))⟩
        simp [hnum_coeff p.1 (by omega), hp1.1, hp1.2]
    · rw [Finset.sum_eq_single (0, k)]
      · simp only [hnum_coeff 0 (by decide), ↓reduceIte, one_mul, hinv_den k hk]
        split_ifs <;> omega
      · intro p hp hp0
        have hp' := Finset.mem_antidiagonal.mp hp
        have hp1 : p.1 ≠ 0 := fun h ↦ hp0 (Prod.ext h (by omega))
        simp [hnum_coeff p.1 (by omega), hp1, show p.1 ≠ 10 by omega]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot
  have huamis : IsUnit amis := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hamis_coeff 0 (by decide)]
    norm_num
  have hinv_amis8 : coeff 8 (Ring.inverse amis) = 0 := by
    have hinv_le : ∀ k ≤ 8, coeff k (Ring.inverse amis) =
        if k = 0 then 1 else if k = 5 then -1 else 0 := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have hmul := congrArg (coeff k) (Ring.mul_inverse_cancel amis huamis)
        rw [coeff_mul, coeff_one] at hmul
        by_cases hk5 : k < 5
        · rw [Finset.sum_eq_single (0, k)] at hmul
          · simp only [hamis_coeff 0 (by decide), ↓reduceIte, one_mul] at hmul
            rw [hmul]; split_ifs <;> omega
          · intro p hp hp0
            have hp' := Finset.mem_antidiagonal.mp hp
            have hp1 : p.1 ≠ 0 := fun h ↦ hp0 (Prod.ext h (by omega))
            simp [hamis_coeff p.1 (by omega), hp1, show p.1 ≠ 5 by omega, show p.1 ≠ 10 by omega]
          · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hnot
        · rw [← Finset.sum_subset (s₁ := {(0, k), (5, k - 5)})] at hmul
          · rw [Finset.sum_pair (fun h ↦ by have := congrArg Prod.fst h; simp at this)] at hmul
            simp only [hamis_coeff 0 (by decide), hamis_coeff 5 (by decide), ↓reduceIte,
              OfNat.ofNat_ne_zero, one_mul] at hmul
            have ih' := ih (k - 5) (by omega) (by omega)
            rw [ih'] at hmul
            split_ifs at hmul ⊢ <;> omega
          · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> exact Finset.mem_antidiagonal.mpr (by omega)
          · intro p hp hnot
            have hp' := Finset.mem_antidiagonal.mp hp
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hp1 : p.1 ≠ 0 ∧ p.1 ≠ 5 :=
              ⟨fun h ↦ hnot.1 (Prod.ext h (by omega)), fun h ↦ hnot.2 (Prod.ext h (by omega))⟩
            simp [hamis_coeff p.1 (by omega), hp1.1, hp1.2, show p.1 ≠ 10 by omega]
    exact hinv_le 8 (by decide)
  have hf25 : ∀ k ≤ 10, coeff k (eulerProd ℤ 25 (NeZero.ne 25)) = if k = 0 then 1 else 0 := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_eulerProd ℤ 25 (by decide)
    · simp only [hk0, ↓reduceIte, eulerProd_def]
      exact coeff_expand_of_not_dvd 25 (by decide) _ (by omega)
  have hL :
      coeff 10 (eulerProd ℤ 25 (NeZero.ne 25) * (amis - X - X ^ 2 * Ring.inverse amis)) = 1 := by
    rw [coeff_mul, Finset.sum_eq_single (0, 10)]
    · simp only [hf25 0 (by decide), ↓reduceIte, one_mul, map_sub, hamis_coeff 10 (by decide),
        coeff_X, coeff_X_pow_mul', show 2 ≤ 10 by decide, Nat.reduceSub, hinv_amis8]
      norm_num
    · intro p hp hp0
      have hp' := Finset.mem_antidiagonal.mp hp
      have hp1 : p.1 ≠ 0 := fun h ↦ hp0 (Prod.ext h (by omega))
      simp [hf25 p.1 (by omega), hp1]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add 10)) hnot
  rw [hL, h1_10]
  norm_num

end Lemma2_2

end Papers.arxiv_2506_07704
