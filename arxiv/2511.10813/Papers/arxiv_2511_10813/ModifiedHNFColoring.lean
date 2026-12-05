module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Eng, Timothy Harris, Mike Krebs,
   Mason Meeks, Claudia Maria Schmidt, "Four plane unit vectors generate a $3$-colorable graph",
   arXiv:2511.10813, https://arxiv.org/abs/2511.10813. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10813.ModifiedHNFStep5

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Colorability of Modified HNF ($y_{11} = 1$) and Almost-mHNF Lemma

Completes Theorem 4.6 (`chromaticNumber_of_isModifiedHNF`) and Lemma 4.7 (`almost_mHNF_lemma`)
for `arXiv:2511.10813` (*Four plane unit vectors generate a $3$-colorable graph*) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `colorable_three_of_isModifiedHNF_top_eq_one`: any loopless non-exceptional modified HNF
  matrix with $y_{11} = 1$ generates a $3$-colorable SACG.
* `colorable_three_of_isModifiedHNF_nonexceptional`: any loopless non-exceptional modified HNF
  matrix generates a $3$-colorable SACG.
* `chromaticNumber_of_isModifiedHNF_nonexceptional`, `chromaticNumber_of_isModifiedHNF`: full
  chromatic number classification for loopless modified HNF matrices (Theorem 4.6).
* `almost_mHNF_lemma`: Lemma 4.7 restricting matrices with $4$-chromatic SACG and equal
  left-column entries in rows $2$ and $3$.
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-! ### Elementary Combinatorial, Arithmetic, and Interval Helpers -/

private theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private theorem mat32_of_ext {A B : Matrix (Fin 3) (Fin 2) ℤ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) : A = B := by
  ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin2_cases j with rfl | rfl <;> assumption

private theorem mat32_eq_of_top (M : Matrix (Fin 3) (Fin 2) ℤ) (h00 : M 0 0 = 1)
    (h01 : M 0 1 = 0) : M = Matrix.of ![![1, 0], ![M 1 0, M 1 1], ![M 2 0, M 2 1]] :=
  mat32_of_ext h00 h01 rfl rfl rfl rfl

private theorem abs_ge_one {x : ℤ} (hx : x ≠ 0) : 1 ≤ |x| := by
  rcases lt_or_gt_of_ne hx with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega

private theorem abs_ge_three {x : ℤ} (h3 : (3 : ℤ) ∣ x) (hx : x ≠ 0) : 3 ≤ |x| := by
  rcases h3 with ⟨q, rfl⟩
  rcases lt_or_gt_of_ne hx with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega

private theorem signed_abs_decomp (x : ℤ) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ x = s * |x| := by
  rcases le_or_gt 0 x with h | h
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩

private theorem third_of_rat_bounds {n d : ℚ} (hd : 0 < d) (h1 : d ≤ 3 * n) (h2 : 3 * n ≤ 2 * d) :
    1 / 3 ≤ n / d ∧ n / d ≤ 2 / 3 :=
  ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

private theorem third_of_int_bounds (n d : ℤ) (hd : 0 < d) (h1 : d ≤ 3 * n) (h2 : 3 * n ≤ 2 * d) :
    (1 : ℚ) / 3 ≤ (n : ℚ) / d ∧ (n : ℚ) / d ≤ 2 / 3 :=
  third_of_rat_bounds (by exact_mod_cast hd) (by exact_mod_cast h1) (by exact_mod_cast h2)

private theorem abs_add_eq_of_mul_nonneg {u v : ℚ} (h : 0 ≤ u * v) : |u + v| = |u| + |v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg (add_nonneg hu hv)]
  · rcases mul_eq_zero.mp (le_antisymm (by nlinarith only [hu, hv]) h) with rfl | rfl <;> simp
  · rcases mul_eq_zero.mp (le_antisymm (by nlinarith only [hu, hv]) h) with rfl | rfl <;> simp
  · rw [abs_of_nonpos hu, abs_of_nonpos hv, abs_of_nonpos (add_nonpos hu hv)]; ring

private theorem colorable_three_of_top_one_rat (y21 y31 a b : ℤ) (x₁ x₂ x₃ : ℚ)
    (hx₁ : 1 / 3 ≤ x₁ ∧ x₁ ≤ 2 / 3) (hx₂ : 1 / 3 ≤ x₂ ∧ x₂ ≤ 2 / 3)
    (hx₃ : 1 / 3 ≤ x₃ ∧ x₃ ≤ 2 / 3) (h0 : ∃ z : ℤ, x₁ + (y21 : ℚ) * x₂ + (y31 : ℚ) * x₃ = z)
    (h1 : ∃ z : ℤ, (a : ℚ) * x₂ + (b : ℚ) * x₃ = z) :
    (sacgGraph (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])).Colorable 3 := by
  refine colorable_three_of_rational_interval (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])
    ![x₁, x₂, x₃] (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> assumption) fun j ↦ ?_
  rcases fin2_cases j with rfl | rfl <;> [rcases h0 with ⟨z, hz⟩; rcases h1 with ⟨z, hz⟩] <;>
    exact ⟨z, by rw [Fin.sum_univ_three]; simpa using hz⟩

private theorem colorable_three_of_top_one_S (y21 y31 a b : ℤ) (x₂ x₃ : ℚ)
    (hx₂ : 1 / 3 ≤ x₂ ∧ x₂ ≤ 2 / 3) (hx₃ : 1 / 3 ≤ x₃ ∧ x₃ ≤ 2 / 3)
    (hS : ∃ k : ℤ, (k : ℚ) + 1 / 3 ≤ (y21 : ℚ) * x₂ + (y31 : ℚ) * x₃ ∧
      (y21 : ℚ) * x₂ + (y31 : ℚ) * x₃ ≤ (k : ℚ) + 2 / 3)
    (h1 : ∃ z : ℤ, (a : ℚ) * x₂ + (b : ℚ) * x₃ = z) :
    (sacgGraph (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])).Colorable 3 := by
  rcases hS with ⟨k, hlo, hhi⟩
  exact colorable_three_of_top_one_rat y21 y31 a b ((k : ℚ) + 1 - ((y21 : ℚ) * x₂ + y31 * x₃))
    x₂ x₃ ⟨by linarith, by linarith⟩ hx₂ hx₃ ⟨k + 1, by push_cast; ring⟩ h1

private theorem colorable_three_neg_row1 {y2p r a b : ℤ}
    (h : (sacgGraph (Matrix.of ![![1, 0], ![-y2p, -a], ![r, b]])).Colorable 3) :
    (sacgGraph (Matrix.of ![![1, 0], ![y2p, a], ![r, b]])).Colorable 3 := by
  have hPM : negRowMatrix 1 * Matrix.of ![![1, 0], ![-y2p, -a], ![r, b]] =
      Matrix.of ![![1, 0], ![y2p, a], ![r, b]] := by
    ext i j; rw [negRowMatrix_mul_apply]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
  rw [← hPM]; exact (colorable_signedPerm_mul_iff _ (isSignedPermMatrix_negRowMatrix 1) 3).mpr h

private theorem exists_third_rat_add_mul_int (s : ℚ) {d : ℤ} (hd : 3 ≤ |d|) :
    ∃ x : ℚ, (1 / 3 ≤ x ∧ x ≤ 2 / 3) ∧ ∃ z : ℤ, s + (d : ℚ) * x = z := by
  have exists_in (lo hi : ℚ) (h : lo + 1 ≤ hi) : ∃ z : ℤ, lo ≤ z ∧ (z : ℚ) ≤ hi :=
    ⟨-Int.floor (-lo), (by have := Int.floor_le (-lo); push_cast; linarith),
      (by have := Int.lt_floor_add_one (-lo); push_cast; linarith)⟩
  rcases le_or_gt 0 d with hd0 | hd0
  · have hdQ : (3 : ℚ) ≤ d :=
      (by exact_mod_cast (by rwa [abs_of_nonneg hd0] at hd : (3 : ℤ) ≤ d))
    obtain ⟨z, hlo, hhi⟩ := exists_in (s + d / 3) (s + 2 * d / 3) (by linarith)
    exact ⟨((z : ℚ) - s) / d, ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
      (div_le_iff₀ (by linarith)).mpr (by linarith)⟩, z,
      (by rw [mul_div_cancel₀ _ (by linarith)]; ring)⟩
  · have hdQ : (d : ℚ) ≤ -3 :=
      (by exact_mod_cast (by rw [abs_of_neg hd0] at hd; linarith : d ≤ -3))
    obtain ⟨z, hlo, hhi⟩ := exists_in (s + 2 * d / 3) (s + d / 3) (by linarith)
    exact ⟨((z : ℚ) - s) / d, ⟨(le_div_iff_of_neg (by linarith)).mpr (by linarith),
      (div_le_iff_of_neg (by linarith)).mpr (by linarith)⟩, z,
      (by rw [mul_div_cancel₀ _ (by linarith)]; ring)⟩


private theorem ceil_div_le (L m : ℤ) (hm : 0 < m) :
    L ≤ m * ((L + m - 1) / m) ∧ m * ((L + m - 1) / m) ≤ L + m - 1 := by
  have := Int.mul_ediv_add_emod (L + m - 1) m
  have := Int.emod_nonneg (L + m - 1) hm.ne'; have := Int.emod_lt_of_pos (L + m - 1) hm; omega

private theorem floor_div_le (R m : ℤ) (hm : 0 < m) :
    R - m + 1 ≤ m * (R / m) ∧ m * (R / m) ≤ R := by
  have := Int.mul_ediv_add_emod R m
  have := Int.emod_nonneg R hm.ne'; have := Int.emod_lt_of_pos R hm; omega

private theorem ceil_3m_bounds {b m : ℤ} (hm : 1 ≤ m) (h2m : 2 * m ≤ b) :
    1 ≤ (b + 3 * m - 1) / (3 * m) ∧ b ≤ 3 * ((b + 3 * m - 1) / (3 * m)) * m ∧
      3 * ((b + 3 * m - 1) / (3 * m)) * m ≤ 2 * b := by
  set k : ℤ := (b + 3 * m - 1) / (3 * m)
  have hcd : b ≤ 3 * m * k ∧ 3 * m * k ≤ b + 3 * m - 1 := ceil_div_le b (3 * m) (by omega)
  have hk1 : 1 ≤ k := by by_contra! hk0; nlinarith only [hm, h2m, hcd.1, hk0]
  rcases eq_or_lt_of_le hk1 with hk_eq | hk2
  · rw [← hk_eq] at hcd ⊢; exact ⟨le_rfl, by omega, by omega⟩
  · have : 3 * m ≤ b - 1 := (by nlinarith only [hm, hcd.2, hk2])
    exact ⟨by omega, by nlinarith only [hcd.1], by nlinarith only [hcd.2, this]⟩

private theorem int_k_div_lemma {b m : ℤ} (hm : 2 ≤ m) (h2m : 2 * m ≤ b) :
    1 ≤ (b + 3 * m - 1) / (3 * m) ∧ b ≤ 3 * ((b + 3 * m - 1) / (3 * m)) * m ∧
      3 * ((b + 3 * m - 1) / (3 * m)) * m ≤ 2 * b ∧ 3 * ((b + 3 * m - 1) / (3 * m)) ≤ b := by
  obtain ⟨hk1, h1, h2⟩ := ceil_3m_bounds (by omega : 1 ≤ m) h2m
  exact ⟨hk1, h1, h2, by nlinarith only [hm, hk1, h2]⟩


/-! ### Step 0 (Sign Reduction) and Step 1 (`ZMod 3` Elimination) -/

private theorem not_exceptional_of_negCol1 {y21 y31 b : ℤ}
    (hne : ¬ IsExceptionalMHNF (Matrix.of ![![1, 0], ![y21, -b], ![y31, -b]])) :
    ¬ IsExceptionalMHNF (Matrix.of ![![1, 0], ![y21, b], ![y31, b]]) := by
  intro hex; rw [isExceptionalMHNF_iff] at hex
  rcases hex with ⟨k, _, hk, _, heq⟩ | ⟨k, _, hk, _, heq⟩ | ⟨k, hk, heq⟩ |
      ⟨k, hk, heq⟩ | ⟨k, _, hk, _, heq⟩ | ⟨k, a', hk, ha', hloop, heq⟩ <;>
    first
    | (have h1 := congrFun (congrFun heq 1) 1; have h2 := congrFun (congrFun heq 2) 1;
       simp at h1 h2; linarith [show (1 : ℤ) ≤ k by exact_mod_cast hk])
    | (have hy21 : y21 = -1 := congrFun (congrFun heq 1) 0
       have hy31 : y31 = -1 := congrFun (congrFun heq 2) 0
       have h11 : b = a' := congrFun (congrFun heq 1) 1
       have h21 : b = a' + 3 * ((k : ℤ) - 1) := congrFun (congrFun heq 2) 1
       have hk1 : k = 1 := (by omega); apply hne; rw [isExceptionalMHNF_iff]
       refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, -a', le_rfl,
         fun hd ↦ ha' (dvd_neg.mp hd), fun h ↦ hloop ⟨hk1, by rcases h.2 with h1 | h1 <;> omega⟩,
         mat32_of_ext rfl rfl hy21 (by simp [h11]) hy31 (by simp [h11])⟩)))))

private theorem step0_reduce_nonneg (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hM : IsModifiedHNF M) (hnoloop : ¬ HasLoops M) (hne : ¬ IsExceptionalMHNF M)
    (h1 : M 0 0 = 1) :
    (∀ y21 y31 a b : ℤ, 1 ≤ b → a ≤ b → |a| ≤ b → a ≡ b [ZMOD 3] →
      (a ≠ 0 → -|a| ≤ 2 * y21 ∧ y21 ≤ 0) → (a = 0 → -b ≤ 2 * y31 ∧ y31 ≤ 0) →
      ¬ HasLoops (Matrix.of ![![1, 0], ![y21, a], ![y31, b]]) →
      ¬ IsExceptionalMHNF (Matrix.of ![![1, 0], ![y21, a], ![y31, b]]) →
      (sacgGraph (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])).Colorable 3) →
    (sacgGraph M).Colorable 3 := by
  intro hsolve; have hM_eq := mat32_eq_of_top M h1 hM.topRight_zero
  set a := M 1 1; set b := M 2 1; set y21 := M 1 0; set y31 := M 2 0
  have hb0 : b ≠ 0 := fun hb ↦ by
    have ha0 : a = 0 := abs_nonpos_iff.mp (by
      have h := hM.botRight_abs_le; change |a| ≤ |b| at h; rwa [hb, abs_zero] at h)
    obtain ⟨i, hi⟩ := (hasNoZeroCols_iff M).mp hM.noZeroCols 1
    rcases fin3_cases i with rfl | rfl | rfl <;>
      first | exact absurd hM.topRight_zero hi | exact absurd ha0 hi | exact absurd hb hi
  rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
  · have ha_eq : a = b := by
      have hge := hM.botRight_ge; have habs := hM.botRight_abs_le
      change a ≤ b at hge; change |a| ≤ |b| at habs; rw [abs_of_neg hb_neg] at habs
      have := abs_le.mp habs; omega
    have hlb : -|-b| ≤ 2 * y21 ∧ y21 ≤ 0 := by
      have h := hM.left_bound; split_ifs at h with ha0
      · simpa [a, ha_eq, abs_neg] using h
      · exact absurd (by omega : a = 0) (fun heq ↦ hb0 (ha_eq.symm.trans heq))
    let M' := M * negColMatrix 1
    have hM'_eq : M' = Matrix.of ![![1, 0], ![y21, -b], ![y31, -b]] := by
      ext i j; simp only [M', mul_negColMatrix_apply]
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [h1, hM.topRight_zero, a, b, y21, y31, ha_eq]
    have hMb : Matrix.of ![![1, 0], ![y21, -(-b)], ![y31, -(-b)]] = M := by
      rw [neg_neg, hM_eq, ha_eq]
    refine (colorable_mul_unimodular_iff M (isUnimodular_negColMatrix 1) 3).mp ?_
    change (sacgGraph M').Colorable 3; rw [hM'_eq]
    exact hsolve y21 y31 (-b) (-b) (by omega) le_rfl (by rw [abs_of_pos (by omega)])
      (Int.ModEq.refl _) (fun _ ↦ hlb) (fun h ↦ absurd h (by omega))
      (by rw [← hM'_eq]; simpa [M', hasLoops_mul_unimodular M (isUnimodular_negColMatrix 1)]
            using hnoloop)
      (not_exceptional_of_negCol1 (hMb.symm ▸ hne))
  · have hmod : a ≡ b [ZMOD 3] := hM.modThree_cond.resolve_left (by rw [h1]; decide)
    have hlb1 : a ≠ 0 → -|a| ≤ 2 * y21 ∧ y21 ≤ 0 := fun ha ↦ by
      have h := hM.left_bound; split_ifs at h with h' <;> [exact h; exact absurd ha h']
    have hlb2 : a = 0 → -b ≤ 2 * y31 ∧ y31 ≤ 0 := fun ha ↦ by
      have h := hM.left_bound; split_ifs at h with h'
      · exact absurd ha h'
      · change -|b| ≤ 2 * y31 ∧ y31 ≤ 0 at h; rwa [abs_of_pos hb_pos] at h
    have habs : |a| ≤ b := by
      have h := hM.botRight_abs_le; change |a| ≤ |b| at h; rwa [abs_of_pos hb_pos] at h
    rw [hM_eq]; exact hsolve y21 y31 a b hb_pos hM.botRight_ge habs hmod hlb1 hlb2
      (by rwa [← hM_eq]) (by rwa [← hM_eq])

private theorem step1_zmod3_elim (y21 y31 a b : ℤ) (hmod : a ≡ b [ZMOD 3])
    (hnoloop : ¬ HasLoops (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])) :
    (y21 ≡ y31 [ZMOD 3] → ((3 : ℤ) ∣ a → (3 : ℤ) ∣ y21 ∧ (3 : ℤ) ∣ y31) →
      ¬ (y21 = 0 ∧ y31 = 0) →
      (sacgGraph (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])).Colorable 3) →
    (sacgGraph (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])).Colorable 3 := by
  intro hrem
  have zmod_col (u₁ u₂ : ZMod 3) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
      (hc0 : (y21 : ZMod 3) * u₁ + (y31 : ZMod 3) * u₂ ≠ 0)
      (hc1 : (a : ZMod 3) * u₁ + (b : ZMod 3) * u₂ = 0) :=
    colorable_three_of_zmod_hom (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])
      ![-((y21 : ZMod 3) * u₁ + (y31 : ZMod 3) * u₂), u₁, u₂]
      (fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;>
        first | exact neg_ne_zero.mpr hc0 | exact hu₁ | exact hu₂)
      fun j ↦ by
        rcases fin2_cases j with rfl | rfl <;> rw [Fin.sum_univ_three]
        · simp
        · simpa using hc1
  have habZ : (a : ZMod 3) = (b : ZMod 3) := (ZMod.intCast_eq_intCast_iff a b 3).mpr hmod
  by_cases hymod : y21 ≡ y31 [ZMOD 3]
  · by_cases hdvd : (3 : ℤ) ∣ a → (3 : ℤ) ∣ y21 ∧ (3 : ℤ) ∣ y31
    · refine hrem hymod hdvd fun ⟨hy0, hz0⟩ ↦ hnoloop ?_
      rw [hasLoops_iff]; refine ⟨0, ![1, 0], funext fun i ↦ ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [hy0, hz0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have haZ : (a : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mpr
        (by by_contra h; exact hdvd (fun ha ↦ absurd ha h))
      by_cases hs1 : (y21 : ZMod 3) * 1 + (y31 : ZMod 3) * 1 = 0
      · have hs2 : (y21 : ZMod 3) * 1 + (y31 : ZMod 3) * 2 ≠ 0 := fun hs2 ↦ by
          have hy31Z : (y31 : ZMod 3) = 0 := by linear_combination hs2 - hs1
          have hy21Z : (y21 : ZMod 3) = 0 := by simpa [hy31Z] using hs1
          exact hdvd fun _ ↦ ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd y21 3).mp hy21Z,
            (ZMod.intCast_zmod_eq_zero_iff_dvd y31 3).mp hy31Z⟩
        exact zmod_col 1 2 (by decide) (by decide) hs2 (by simp [haZ, ← habZ])
      · exact zmod_col 1 1 (by decide) (by decide) hs1 (by simp [haZ, ← habZ])
  · have hneZ : (y21 : ZMod 3) * 1 + (y31 : ZMod 3) * 2 ≠ 0 := fun h0 ↦ hymod <| by
      have hZ : (y21 : ZMod 3) = (y31 : ZMod 3) := by
        linear_combination h0 - (by decide : (1 + 2 : ZMod 3) = 0) * (y31 : ZMod 3)
      exact (ZMod.intCast_eq_intCast_iff y21 y31 3).mp hZ
    exact zmod_col 1 2 (by decide) (by decide) hneZ
      (by rw [habZ, ← mul_add, show (1 : ZMod 3) + 2 = 0 by decide, mul_zero])

/-! ### Step 2 ($a = 0$), Step 3 ($|a| = 1$), and Step 4 ($b = |a| \ge 2$) -/

private theorem step2_a_zero (y21 y31 b : ℤ) (hb : 1 ≤ b) (hmod : (0 : ℤ) ≡ b [ZMOD 3])
    (hy1 : (3 : ℤ) ∣ y21) (hy2 : (3 : ℤ) ∣ y31) (hnz : ¬ (y21 = 0 ∧ y31 = 0))
    (hlb : -b ≤ 2 * y31 ∧ y31 ≤ 0) :
    (sacgGraph (Matrix.of ![![1, 0], ![y21, 0], ![y31, b]])).Colorable 3 := by
  rcases Int.modEq_zero_iff_dvd.mp hmod.symm with ⟨qb, hqb⟩; have hb_ge3 : 3 ≤ b := (by omega)
  by_cases hy21_0 : y21 = 0
  · have hy31_ne : y31 ≠ 0 := fun h ↦ hnz ⟨hy21_0, h⟩; rcases hy2 with ⟨qy, hqy⟩; set m : ℤ := -y31
    obtain ⟨hk1, hlo, hhi, hk3b⟩ := int_k_div_lemma (by omega : 2 ≤ m) (by omega : 2 * m ≤ b)
    set k : ℤ := (b + 3 * m - 1) / (3 * m); have hbQ : (0 : ℚ) < b := (by exact_mod_cast hb)
    have hx1 := third_of_int_bounds (k * m) b hb (by linarith) (by linarith); push_cast at hx1
    have hk3Q : 3 * (k : ℚ) ≤ b := (by exact_mod_cast hk3b)
    have hqyQ : (y31 : ℚ) = 3 * qy := (by exact_mod_cast hqy)
    have hqbQ : (b : ℚ) = 3 * qb := (by exact_mod_cast hqb)
    have hmQ : (m : ℚ) = -3 * qy := (by exact_mod_cast (by omega : m = -3 * qy))
    refine colorable_three_of_top_one_rat y21 y31 0 b ((k : ℚ) * m / b) (1 / 2)
      (1 / 3 + (k : ℚ) / b) hx1 (by norm_num)
      ⟨by linarith [div_nonneg (by positivity : (0 : ℚ) ≤ k) hbQ.le],
       by linarith [(div_le_iff₀ hbQ).mpr (by linarith : (k : ℚ) ≤ 1 / 3 * b)]⟩
      ⟨qy, by rw [hy21_0, Int.cast_zero, zero_mul, add_zero, hqyQ, hmQ]; field_simp; ring⟩
      ⟨qb + k, by rw [Int.cast_zero, zero_mul, zero_add]; field_simp; rw [hqbQ]; push_cast; ring⟩
  · obtain ⟨x₂, hx₂, z₀, hz₀⟩ :=
      exists_third_rat_add_mul_int (1 / 2 + (y31 : ℚ) / 3) (abs_ge_three hy1 hy21_0)
    have hqbQ : (b : ℚ) = 3 * qb := (by exact_mod_cast hqb)
    exact colorable_three_of_top_one_rat y21 y31 0 b (1 / 2) x₂ (1 / 3)
      (by norm_num) hx₂ (by norm_num) ⟨z₀, by linarith⟩ ⟨qb, by rw [hqbQ]; ring⟩

private theorem step3_shared {y31 a b u s m₁ m₂ : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : 1 ≤ b) (hu : 1 ≤ u) (hs : s = 1 ∨ s = -1)
    (hy31 : y31 = s * (3 * u)) (hm1_lo : u ≤ m₁) (hm1_hi : m₁ < 2 * u)
    (hI12 : b * (3 * m₁ + 1) ≤ 3 * u * (3 * m₂ + 2))
    (hI21 : 3 * u * (3 * m₂ + 1) ≤ b * (3 * m₁ + 2)) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, a], ![y31, b]])).Colorable 3 := by
  let l₁ : ℚ := (3 * (m₁ : ℚ) + 1) / (9 * u); let r₁ : ℚ := (3 * (m₁ : ℚ) + 2) / (9 * u)
  let l₂ : ℚ := (3 * (m₂ : ℚ) + 1) / (3 * b); let r₂ : ℚ := (3 * (m₂ : ℚ) + 2) / (3 * b)
  let x₃ : ℚ := max l₁ l₂
  have huQ : (0 : ℚ) < u := (by exact_mod_cast hu); have hbQ : (0 : ℚ) < b := (by exact_mod_cast hb)
  have hx3_I1 : l₁ ≤ x₃ ∧ x₃ ≤ r₁ := ⟨le_max_left _ _,
    max_le (by dsimp [l₁, r₁]; gcongr; norm_num) (by
      dsimp [l₂, r₁]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by nlinarith only [hI21] : (3 * m₂ + 1) * (9 * u) ≤ (3 * m₁ + 2) * (3 * b)))⟩
  have hx3_I2 : l₂ ≤ x₃ ∧ x₃ ≤ r₂ := ⟨le_max_right _ _,
    max_le (by
      dsimp [l₁, r₂]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by nlinarith only [hI12] : (3 * m₁ + 1) * (3 * b) ≤ (3 * m₂ + 2) * (9 * u)))
      (by dsimp [l₂, r₂]; gcongr; norm_num)⟩
  have h3u : (m₁ : ℚ) + 1 / 3 ≤ 3 * (u : ℚ) * x₃ ∧ 3 * (u : ℚ) * x₃ ≤ m₁ + 2 / 3 :=
    ⟨by linarith [(div_le_iff₀ (by positivity : (0 : ℚ) < 9 * u)).mp hx3_I1.1],
     by linarith [(le_div_iff₀ (by positivity : (0 : ℚ) < 9 * u)).mp hx3_I1.2]⟩
  have hbx3 : (m₂ : ℚ) + 1 / 3 ≤ (b : ℚ) * x₃ ∧ (b : ℚ) * x₃ ≤ m₂ + 2 / 3 :=
    ⟨by linarith [(div_le_iff₀ (by positivity : (0 : ℚ) < 3 * b)).mp hx3_I2.1],
     by linarith [(le_div_iff₀ (by positivity : (0 : ℚ) < 3 * b)).mp hx3_I2.2]⟩
  have hu_lo : (u : ℚ) ≤ m₁ := (by exact_mod_cast hm1_lo)
  have hu_hi : (m₁ : ℚ) ≤ 2 * u - 1 := (by exact_mod_cast (by omega : m₁ ≤ 2 * u - 1))
  have hx3 : 1 / 3 ≤ x₃ ∧ x₃ ≤ 2 / 3 :=
    ⟨((le_div_iff₀ (by positivity : (0 : ℚ) < 9 * u)).mpr (by linarith)).trans hx3_I1.1,
      hx3_I1.2.trans ((div_le_iff₀ (by positivity : (0 : ℚ) < 9 * u)).mpr (by linarith))⟩
  let x₁ : ℚ := if s = 1 then (m₁ : ℚ) + 1 - 3 * u * x₃ else 3 * u * x₃ - m₁
  let x₂ : ℚ := if a = 1 then (m₂ : ℚ) + 1 - b * x₃ else b * x₃ - m₂
  refine colorable_three_of_top_one_rat 0 y31 a b x₁ x₂ x₃
    (by dsimp [x₁]; split_ifs <;> constructor <;> linarith)
    (by dsimp [x₂]; split_ifs <;> constructor <;> linarith) hx3 ?_ ?_
  · rcases hs with rfl | rfl <;>
      [exact ⟨m₁ + 1, by simp [x₁, hy31]⟩; exact ⟨-m₁, by simp [x₁, hy31]; ring⟩]
  · rcases ha with rfl | rfl <;> [exact ⟨m₂ + 1, by simp [x₂]⟩; exact ⟨m₂, by simp [x₂]⟩]

private theorem step3_abs_a_one (y21 y31 a b : ℤ) (ha : a = 1 ∨ a = -1)
    (hb : 1 ≤ b) (hmod : a ≡ b [ZMOD 3]) (hnz : ¬ (y21 = 0 ∧ y31 = 0))
    (hy31_mod : y21 ≡ y31 [ZMOD 3]) (hlb : -|a| ≤ 2 * y21 ∧ y21 ≤ 0)
    (hne : ¬ IsExceptionalMHNF (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])) :
    (sacgGraph (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])).Colorable 3 := by
  have hy21 : y21 = 0 := by
    rcases ha with rfl | rfl <;> [rw [abs_one] at hlb; rw [abs_neg, abs_one] at hlb] <;> omega
  subst hy21; have hy31_ne : y31 ≠ 0 := fun h ↦ hnz ⟨rfl, h⟩
  rcases Int.modEq_zero_iff_dvd.mp hy31_mod.symm with ⟨q, hq⟩
  set u : ℤ := |q|; have hu : 1 ≤ u := abs_ge_one (by omega : q ≠ 0)
  obtain ⟨s, hs, hq_eq⟩ := signed_abs_decomp q
  have hy31_eq : y31 = s * (3 * u) := by rw [hq, hq_eq]; ring
  have h3_ba : (3 : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp hmod
  have hb_ne2 : b ≠ 2 := fun hb2 ↦ by
    subst hb2; have ha_neg : a = -1 := by rcases ha with rfl | rfl <;> [omega; rfl]
    subst ha_neg; apply hne; rw [isExceptionalMHNF_iff]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u.toNat, s, by omega, hs, ?_⟩))))
    rw [show ((u.toNat : ℕ) : ℤ) = u by omega, ← hy31_eq]
  have hb_ne_exc : b ≠ a + 3 * u := fun hba ↦ by
    apply hne; rw [isExceptionalMHNF_iff]
    rcases ha with rfl | rfl <;> [refine Or.inl ⟨u.toNat, s, by omega, hs, ?_⟩;
        refine Or.inr (Or.inl ⟨u.toNat, s, by omega, hs, ?_⟩)] <;>
      rw [show ((u.toNat : ℕ) : ℤ) = u by omega, ← hy31_eq, ← hba]
  by_cases hb1 : b = 1
  · subst hb1; exact step3_shared (m₁ := u) (m₂ := 0) ha hb hu hs hy31_eq le_rfl (by omega)
      (by nlinarith) (by nlinarith)
  · have hb3 : 3 ≤ b := (by omega)
    by_cases h2b3u : 2 * b ≤ 3 * u
    · set m₂ : ℤ := b / 2; set m₁ : ℤ := (3 * u * (3 * m₂ + 2) - b) / (3 * b)
      have hfl := floor_div_le (3 * u * (3 * m₂ + 2) - b) (3 * b) (by omega)
      have h3m2 : b + 2 ≤ 3 * m₂ + 2 := (by omega); have h3m2' : 3 * m₂ + 2 ≤ 2 * b := (by omega)
      have hN_lo : 3 * b * u ≤ 3 * u * (3 * m₂ + 2) - b - 3 * b + 1 := (by nlinarith)
      have hN_hi : 3 * u * (3 * m₂ + 2) - b < 6 * b * u := (by nlinarith)
      exact step3_shared (m₁ := m₁) (m₂ := m₂) ha hb hu hs hy31_eq (by nlinarith) (by nlinarith)
        (by linarith [hfl.2]) (by linarith [hfl.1, h2b3u])
    · by_cases h6ub : 6 * u ≤ b
      · set m₁ : ℤ := (3 * u) / 2; set m₂ : ℤ := (b * (3 * m₁ + 2) - 3 * u) / (9 * u)
        have hfl := floor_div_le (b * (3 * m₁ + 2) - 3 * u) (9 * u) (by omega)
        exact step3_shared (m₁ := m₁) (m₂ := m₂) ha hb hu hs hy31_eq (by omega) (by omega)
          (by linarith [hfl.1, h6ub]) (by linarith [hfl.2])
      · rcases ha with rfl | rfl
        · set t : ℤ := (b - 1) / 3; have h3t : 3 * t = b - 1 := Int.mul_ediv_cancel' h3_ba
          rcases lt_or_gt_of_ne hb_ne_exc with hb_lt | hb_gt
          · exact step3_shared (m₁ := u) (m₂ := t) (Or.inl rfl) hb hu hs hy31_eq le_rfl
              (by omega) (by nlinarith) (by nlinarith)
          · obtain ⟨q0, hq0⟩ := h3_ba
            set d : ℤ := b - 3 * u; set k : ℤ := if 9 * u ≤ 2 * b then 0 else (u + d - 1) / d
            have hdk_nn : 0 ≤ k := by
              dsimp [k]; split_ifs <;> [exact le_rfl; exact Int.ediv_nonneg (by omega) (by omega)]
            have hk_lt_u : k < u := by
              dsimp [k]; split_ifs with h9; · omega
              · have hcd := ceil_div_le u d (by omega); have hu3 : 3 ≤ u := (by omega)
                by_contra! hu_le; have := Int.mul_le_mul_of_nonneg_left hu_le (by omega : 0 ≤ d)
                nlinarith
            have h3dk_lo : 9 * u ≤ 3 * d * k + 2 * b := by
              dsimp [k]; split_ifs with h9; · omega
              · have hcd := ceil_div_le u d (by omega); nlinarith
            have h3dk_hi : 3 * d * k + b ≤ 12 * u := by
              dsimp [k]; split_ifs with h9; · omega
              · have hcd := ceil_div_le u d (by omega); nlinarith
            exact step3_shared (m₁ := u + k) (m₂ := t + k + 1) (Or.inl rfl) hb hu hs hy31_eq
              (by omega) (by omega) (by nlinarith [show d = b - 3 * u from rfl])
              (by nlinarith [show d = b - 3 * u from rfl])
        · set t : ℤ := (b + 1) / 3
          have h3t : 3 * t = b + 1 := Int.mul_ediv_cancel' (by simpa using h3_ba)
          rcases lt_or_gt_of_ne hb_ne_exc with hb_lt | hb_gt
          · obtain ⟨q0, hq0⟩ := h3_ba
            set d : ℤ := 3 * u - b; set k : ℤ := if 3 * u ≤ 4 * d then 0 else (u + d - 1) / d
            have hu3 : 3 ≤ u := (by omega)
            have hk_nn : 0 ≤ k := by
              dsimp [k]; split_ifs <;> [exact le_rfl; exact Int.ediv_nonneg (by omega) (by omega)]
            have hk_hi : k + 1 < u := by
              dsimp [k]; split_ifs with h34; · omega
              · have hcd := ceil_div_le u d (by omega); have hu6 : 6 ≤ u := (by omega)
                have hk1 : 1 ≤ (u + d - 1) / d := (by nlinarith); nlinarith
            have hI12 : b * (3 * (u + k + 1) + 1) ≤ 3 * u * (3 * (t + k) + 2) := by
              dsimp [k] at *; split_ifs at * with h34
              · have : 4 * b ≤ 9 * u := (by omega); nlinarith
              · have hcd := ceil_div_le u d (by omega); nlinarith
            have hI21 : 3 * u * (3 * (t + k) + 1) ≤ b * (3 * (u + k + 1) + 2) := by
              dsimp [k] at *; split_ifs at * with h34; · nlinarith
              · have hcd := ceil_div_le u d (by omega); nlinarith
            exact step3_shared (m₁ := u + k + 1) (m₂ := t + k) (Or.inr rfl) hb hu hs hy31_eq
              (by omega) (by omega) hI12 hI21
          · exact step3_shared (m₁ := u) (m₂ := t) (Or.inr rfl) hb hu hs hy31_eq le_rfl
              (by omega) (by nlinarith) (by nlinarith)

private theorem step4_eq_abs (y21 y31 a b : ℤ) (hb2 : 2 ≤ b) (heq_abs : b = |a|)
    (hmod : a ≡ b [ZMOD 3]) (hdvd3 : (3 : ℤ) ∣ a → (3 : ℤ) ∣ y21 ∧ (3 : ℤ) ∣ y31)
    (hy_mod : y21 ≡ y31 [ZMOD 3]) (hnz : ¬ (y21 = 0 ∧ y31 = 0))
    (hlb : -|a| ≤ 2 * y21 ∧ y21 ≤ 0)
    (hne : ¬ IsExceptionalMHNF (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])) :
    (sacgGraph (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])).Colorable 3 := by
  have hbQ : (0 : ℚ) < b := (by exact_mod_cast (by omega : 0 < b))
  rcases eq_or_eq_neg_of_abs_eq heq_abs.symm with hab_eq | ha_neg
  · rw [hab_eq] at hmod hdvd3 hlb hne ⊢
    by_cases hy_eq : y21 = y31
    · subst hy_eq; set m : ℤ := -y21
      have h2m : 2 * m ≤ b := by rw [abs_of_pos (by omega)] at hlb; omega
      have hm_ne1 : m ≠ 1 := fun hm1 ↦ by
        have hy_neg1 : y21 = -1 := (by omega)
        by_cases ha3 : (3 : ℤ) ∣ b
        · have := (hdvd3 ha3).1; rw [hy_neg1] at this; omega
        · apply hne; rw [isExceptionalMHNF_iff]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, b, le_rfl, ha3,
            fun h ↦ by rcases h.2 with h1 | h1 <;> omega, by rw [hy_neg1]; simp⟩))))
      obtain ⟨hk1, hlo, hhi, hk3b⟩ := int_k_div_lemma (by omega : 2 ≤ m) h2m
      set k : ℤ := (b + 3 * m - 1) / (3 * m)
      have hx1 := third_of_int_bounds (m * k) b (by omega) (by linarith) (by linarith)
      have hx2 := third_of_int_bounds (b + k) (2 * b) (by omega) (by omega) (by omega)
      push_cast at hx1 hx2
      refine colorable_three_of_top_one_rat y21 y21 b b ((m : ℚ) * k / b)
        (((b : ℚ) + k) / (2 * b)) (((b : ℚ) + k) / (2 * b)) hx1 hx2 hx2 ⟨-m, ?_⟩ ⟨b + k, ?_⟩
      · have hyQ : (y21 : ℚ) = -(m : ℚ) := (by exact_mod_cast (by omega : y21 = -m))
        rw [hyQ]; field_simp; push_cast; ring
      · field_simp; push_cast; ring
    · obtain ⟨x₂, hx₂, z, hz⟩ := exists_third_rat_add_mul_int (1 / 2 + (y31 : ℚ))
        (abs_ge_three (Int.modEq_iff_dvd.mp hy_mod.symm) (sub_ne_zero.mpr hy_eq))
      exact colorable_three_of_top_one_rat y21 y31 b b (1 / 2) x₂ (1 - x₂) (by norm_num) hx₂
        ⟨by linarith, by linarith⟩ ⟨z, by push_cast at hz ⊢; linarith⟩ ⟨b, by ring⟩
  · rw [ha_neg] at hmod hdvd3 hlb hne ⊢
    have hb3 : (3 : ℤ) ∣ b := by
      have := Int.modEq_iff_dvd.mp hmod; rw [show b - -b = 2 * b by ring] at this; omega
    obtain ⟨hy1, hy2⟩ := hdvd3 (dvd_neg.mpr hb3)
    by_cases hsum0 : y21 + y31 = 0
    · set m : ℤ := -y21
      have hm3 : 3 ≤ m := by rw [abs_of_neg (by omega)] at hlb; obtain ⟨q, hq⟩ := hy1; omega
      have h2m : 2 * m ≤ b := by rw [abs_of_neg (by omega)] at hlb; omega
      obtain ⟨hk1, hlo, hhi, hk3b⟩ := int_k_div_lemma (by omega : 2 ≤ m) h2m
      set k : ℤ := (b + 3 * m - 1) / (3 * m)
      have hx1_raw := third_of_int_bounds (m * k) b (by omega) (by linarith) (by linarith)
      push_cast at hx1_raw; have hk3Q : 3 * (k : ℚ) ≤ b := (by exact_mod_cast hk3b)
      refine colorable_three_of_top_one_rat y21 y31 (-b) b (1 - (m : ℚ) * k / b) (1 / 3)
        (1 / 3 + (k : ℚ) / b) ⟨by linarith, by linarith⟩ (by norm_num)
        ⟨by linarith [(div_nonneg (by positivity) hbQ.le : 0 ≤ (k : ℚ) / b)],
         by linarith [(div_le_iff₀ hbQ).mpr (by linarith : (k : ℚ) ≤ 1 / 3 * b)]⟩ ⟨1, ?_⟩ ⟨k, ?_⟩
      · have hy21Q : (y21 : ℚ) = -(m : ℚ) := (by exact_mod_cast (by omega : y21 = -m))
        have hy31Q : (y31 : ℚ) = m := (by exact_mod_cast (by omega : y31 = m))
        rw [hy21Q, hy31Q]; field_simp; ring
      · push_cast; field_simp; ring
    · obtain ⟨x₂, hx₂, z, hz⟩ := exists_third_rat_add_mul_int (1 / 2)
        (abs_ge_three (dvd_add hy1 hy2) hsum0)
      exact colorable_three_of_top_one_rat y21 y31 (-b) b (1 / 2) x₂ x₂ (by norm_num) hx₂ hx₂
        ⟨z, by push_cast at hz ⊢; linarith⟩ ⟨0, by push_cast; ring⟩

/-! ### Step 5 ($2 \le |a| < b$, $4 \le b$) -/


/-- Any loopless, non-exceptional modified Hermite normal form matrix with $y_{11} = 1$
generates a $3$-colorable SACG. -/
theorem colorable_three_of_isModifiedHNF_top_eq_one (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hM : IsModifiedHNF M) (hnoloop : ¬ HasLoops M)
    (hne : ¬ IsExceptionalMHNF M) (h1 : M 0 0 = 1) :
    (sacgGraph M).Colorable 3 := by
  refine step0_reduce_nonneg M hM hnoloop hne h1 fun y21 y31 a b hb hab_le habs hmod hlb1 hlb2
      hnoloop' hne' ↦ ?_
  refine step1_zmod3_elim y21 y31 a b hmod hnoloop' fun hy_mod hdvd3 hnz ↦ ?_
  by_cases ha0 : a = 0
  · subst ha0; exact step2_a_zero y21 y31 b hb hmod (hdvd3 (dvd_zero 3)).1
      (hdvd3 (dvd_zero 3)).2 hnz (hlb2 rfl)
  · by_cases ha1 : |a| = 1
    · exact step3_abs_a_one y21 y31 a b (eq_or_eq_neg_of_abs_eq ha1) hb hmod hnz hy_mod
        (hlb1 ha0) hne'
    · have ha2 : 2 ≤ |a| := by have := abs_ge_one ha0; omega
      by_cases heq_abs : b = |a|
      · exact step4_eq_abs y21 y31 a b (by omega) heq_abs hmod hdvd3 hy_mod hnz (hlb1 ha0) hne'
      · have hab : |a| < b := lt_of_le_of_ne habs (Ne.symm heq_abs)
        exact step5_shift_and_bound y21 y31 a b ha2 hab hmod hdvd3 hy_mod (hlb1 ha0) hnoloop'
          hne' fun y2p r hb4 hr1 hr2 hymod h3 ↦
            step5_main y2p r a b ha2 hab hb4 hmod hr1 hr2 hymod h3

/-- Any loopless, non-exceptional modified Hermite normal form matrix generates a $3$-colorable
SACG. -/
theorem colorable_three_of_isModifiedHNF_nonexceptional (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hM : IsModifiedHNF M) (hnoloop : ¬ HasLoops M) (hne : ¬ IsExceptionalMHNF M) :
    (sacgGraph M).Colorable 3 := by
  have hpos := hM.topLeft_pos
  rcases (by omega : M 0 0 = 1 ∨ M 0 0 = 2 ∨ 3 ≤ M 0 0) with h1 | h2 | h3
  · exact colorable_three_of_isModifiedHNF_top_eq_one M hM hnoloop hne h1
  · exact colorable_three_of_isModifiedHNF_top_eq_two M hM h2
  · exact colorable_three_of_isModifiedHNF_top_ge_three M hM hnoloop h3

/-- A loopless, non-exceptional modified Hermite normal form matrix with at least one odd column
sum generates an SACG with chromatic number $3$. -/
theorem chromaticNumber_of_isModifiedHNF_nonexceptional (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hM : IsModifiedHNF M) (hnoloop : ¬ HasLoops M)
    (hodd : ¬ ∀ j : Fin 2, Even (∑ i : Fin 3, M i j)) (hne : ¬ IsExceptionalMHNF M) :
    (sacgGraph M).chromaticNumber = 3 := by
  have hle :=
    (colorable_three_of_isModifiedHNF_nonexceptional M hM hnoloop hne).chromaticNumber_le
  have hnot2 : ¬ (sacgGraph M).IsBipartite := by rwa [isBipartite_iff_even_colSum M hnoloop]
  rw [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite] at hnot2
  have hge : (3 : ℕ∞) ≤ (sacgGraph M).chromaticNumber := by
    rcases le_or_gt (3 : ℕ∞) (sacgGraph M).chromaticNumber with h | h
    · exact h
    · exact absurd (Order.le_of_lt_add_one
        (by simpa only [show (2 : ℕ∞) + 1 = 3 by norm_num] using h)) hnot2
  exact le_antisymm hle hge

/-- Full classification of the chromatic number of any loopless modified Hermite normal form SACG
(Theorem 4.6). -/
theorem chromaticNumber_of_isModifiedHNF (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hM : IsModifiedHNF M) (hnoloop : ¬ HasLoops M) :
    ((∀ j : Fin 2, Even (∑ i : Fin 3, M i j)) → (sacgGraph M).chromaticNumber = 2) ∧
      ((¬ ∀ j : Fin 2, Even (∑ i : Fin 3, M i j)) → IsExceptionalMHNF M →
        (sacgGraph M).chromaticNumber = 4) ∧
      ((¬ ∀ j : Fin 2, Even (∑ i : Fin 3, M i j)) → ¬ IsExceptionalMHNF M →
        (sacgGraph M).chromaticNumber = 3) :=
  ⟨fun heven ↦ chromaticNumber_eq_two_of_isModifiedHNF M hM heven,
   fun _ hex ↦ chromaticNumber_eq_four_of_isExceptionalMHNF M hex,
   fun hodd hex ↦ chromaticNumber_of_isModifiedHNF_nonexceptional M hM hnoloop hodd hex⟩

private theorem colorable_three_of_almost_zero (y22 y32 : ℤ)
    (h22 : |y22| ≠ 1) (h32 : |y32| ≠ 1) :
    (sacgGraph (Matrix.of ![![1, 0], ![0, y22], ![0, y32]])).Colorable 3 := by
  let M : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, y22], ![0, y32]]
  let M' : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of ![![y22], ![y32]]
  have hnoloop' : ¬ HasLoops M' := by
    rw [tomato_cage_loops]; rintro ⟨i, hi | hi⟩
    · have h : M' i 0 = 1 := by simpa using congrFun hi i
      rcases fin2_cases i with rfl | rfl
      · exact h22 (by change y22 = 1 at h; rw [h]; norm_num)
      · exact h32 (by change y32 = 1 at h; rw [h]; norm_num)
    · have h : M' i 0 = -1 := by simpa using congrFun hi i
      rcases fin2_cases i with rfl | rfl
      · exact h22 (by change y22 = -1 at h; rw [h]; norm_num)
      · exact h32 (by change y32 = -1 at h; rw [h]; norm_num)
  have hcol' : (sacgGraph M').Colorable 3 :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp <| by
      rcases Int.even_or_odd (∑ i : Fin 2, M' i 0) with hev | hod
      · rw [tomato_cage_even (by decide) M' hnoloop' hev]; norm_num
      · rw [tomato_cage_odd M' hnoloop' hod]; norm_num
  let proj : (Fin 3 → ℤ) →+ (Fin 2 → ℤ) :=
    { toFun := fun v i ↦ v i.succ, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hmapH : ∀ v ∈ heubergerSubgroup M, proj v ∈ heubergerSubgroup M' := by
    rintro _ ⟨u, rfl⟩; refine ⟨![u 1], ?_⟩
    ext i; fin_cases i <;> simp [proj, M, M', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let φ : sacgGroup M →+ sacgGroup M' :=
    QuotientAddGroup.map (heubergerSubgroup M) (heubergerSubgroup M') proj hmapH
  have hφ_mk : ∀ v : Fin 3 → ℤ, φ (sacgMk M v) = sacgMk M' (proj v) := fun v ↦ by
    rw [sacgMk_apply, sacgMk_apply]; exact QuotientAddGroup.map_mk _ _ _ _ v
  have hsingle0 : sacgMk M (Pi.single 0 1) = 0 := by
    rw [sacgMk_apply, QuotientAddGroup.eq_zero_iff, mem_heubergerSubgroup_iff]
    refine ⟨![1, 0], ?_⟩; ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have step_adj {x y : sacgGroup M} (j : Fin 2) (s : ℤ) (hs : s = 1 ∨ s = -1)
      (hstep : -φ x + φ y = sacgMk M' (s • Pi.single j 1)) : (sacgGraph M').Adj (φ x) (φ y) := by
    rw [sacgGraph_adj_iff]; refine ⟨fun heq ↦ hnoloop' ⟨j, ?_⟩, j, ?_⟩
    · have h0 : sacgMk M' (s • Pi.single j 1) = 0 := by rw [← hstep, heq, neg_add_cancel]
      rcases hs with rfl | rfl
      · simpa using (QuotientAddGroup.eq_zero_iff _).mp h0
      · simpa using (heubergerSubgroup M').neg_mem ((QuotientAddGroup.eq_zero_iff _).mp h0)
    · rcases hs with rfl | rfl <;>
        [exact Or.inl (by simpa using hstep); exact Or.inr (by simpa using hstep)]
  refine hcol'.of_hom { toFun := φ, map_rel' := fun {x y} hadj ↦ ?_ }
  rw [sacgGraph_adj_iff] at hadj; rcases hadj with ⟨hxy, i, hi | hi⟩
  · have hdiff : -φ x + φ y = sacgMk M' (proj (Pi.single i 1)) := by
      rw [← map_neg, ← map_add, hi, hφ_mk]
    rcases fin3_cases i with rfl | rfl | rfl
    · exfalso; exact hxy (neg_add_eq_zero.mp (hi.trans hsingle0))
    · exact step_adj 0 1 (Or.inl rfl) (by convert hdiff using 2; ext k; fin_cases k <;> rfl)
    · exact step_adj 1 1 (Or.inl rfl) (by convert hdiff using 2; ext k; fin_cases k <;> rfl)
  · have hdiff : -φ x + φ y = sacgMk M' (proj (-Pi.single i 1)) := by
      rw [← map_neg, ← map_add, hi, hφ_mk]
    rcases fin3_cases i with rfl | rfl | rfl
    · exfalso; exact hxy (neg_add_eq_zero.mp (by rw [hi, map_neg, hsingle0, neg_zero]))
    · exact step_adj 0 (-1) (Or.inr rfl) (by convert hdiff using 2; ext k; fin_cases k <;> rfl)
    · exact step_adj 1 (-1) (Or.inr rfl) (by convert hdiff using 2; ext k; fin_cases k <;> rfl)

/-- Almost-mHNF Lemma (Lemma 4.7): if a matrix with rows $(1, 0)$, $(y_{21}, y_{22})$,
$(y_{21}, y_{32})$, no zero rows or columns, $y_{22} \equiv y_{32} \pmod 3$, and
$y_{22} \neq y_{32}$ generates an SACG of chromatic number $4$, then $|y_{22}| \in \{1, 2\}$,
$|y_{32}| \in \{1, 2\}$, or $|y_{21}| = 1$. -/
theorem almost_mHNF_lemma (y21 y22 y32 : ℤ)
    (hrows : HasNoZeroRows (Matrix.of ![![1, 0], ![y21, y22], ![y21, y32]]))
    (hcols : HasNoZeroCols (Matrix.of ![![1, 0], ![y21, y22], ![y21, y32]]))
    (hmod : y22 ≡ y32 [ZMOD 3]) (hne : y22 ≠ y32)
    (hchi : (sacgGraph (Matrix.of ![![1, 0], ![y21, y22], ![y21, y32]])).chromaticNumber = 4) :
    |y22| = 1 ∨ |y22| = 2 ∨ |y32| = 1 ∨ |y32| = 2 ∨ |y21| = 1 := by
  by_contra hcontra; simp only [not_or] at hcontra
  rcases hcontra with ⟨h22_1, h22_2, h32_1, h32_2, h21_1⟩
  let M : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![y21, y22], ![y21, y32]]
  have hcol3 : (sacgGraph M).Colorable 3 := by
    by_cases hy21 : y21 = 0
    · subst hy21; exact colorable_three_of_almost_zero y22 y32 h22_1 h32_1
    · have hnoloop : ¬ HasLoops M := by
        rw [hasLoops_iff]; rintro ⟨i, u, hu⟩
        have hmul (r : Fin 3) : (M *ᵥ u) r = M r 0 * u 0 + M r 1 * u 1 := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hr0 : u 0 = if 0 = i then 1 else 0 := by
          have h := congrFun hu 0; rw [hmul 0] at h; simpa [M, Pi.single_apply] using h
        have hr1 : y21 * u 0 + y22 * u 1 = if 1 = i then 1 else 0 := by
          have h := congrFun hu 1; rw [hmul 1] at h; simpa [M, Pi.single_apply] using h
        have hr2 : y21 * u 0 + y32 * u 1 = if 2 = i then 1 else 0 := by
          have h := congrFun hu 2; rw [hmul 2] at h; simpa [M, Pi.single_apply] using h
        rcases fin3_cases i with rfl | rfl | rfl
        · simp only [↓reduceIte, Fin.reduceEq] at hr0 hr1 hr2
          have hu1 : u 1 = 0 := (mul_eq_zero.mp
            (by linarith : (y22 - y32) * u 1 = 0)).resolve_left (sub_ne_zero.mpr hne)
          rw [hu1, mul_zero, add_zero, hr0, mul_one] at hr1; exact hy21 hr1
        · simp only [Fin.reduceEq, ↓reduceIte] at hr0 hr1 hr2
          rw [hr0, mul_zero, zero_add] at hr1
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hr1 with ⟨h, _⟩ | ⟨h, _⟩ <;>
            exact h22_1 (by rw [h]; norm_num)
        · simp only [Fin.reduceEq, ↓reduceIte] at hr0 hr1 hr2
          rw [hr0, mul_zero, zero_add] at hr2
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hr2 with ⟨h, _⟩ | ⟨h, _⟩ <;>
            exact h32_1 (by rw [h]; norm_num)
      obtain ⟨P, U, hP, hU, hP0, _, _, hMHNF, h00⟩ :=
        exists_modifiedHNF_of_row0_one_zero M hrows hcols rfl rfl hmod
      let M' := P * M * U
      have hnoloop' : ¬ HasLoops M' := by
        simpa [M', hasLoops_mul_unimodular _ hU, hasLoops_signedPerm_mul M hP] using hnoloop
      have hne' : ¬ IsExceptionalMHNF M' := by
        rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, ε, hε, rfl⟩
        have hσ0 : σ 0 = 0 := by
          by_contra hne0
          have hz : (Matrix.of fun i j ↦ if j = σ i then ε i else 0) 0 0 = 0 := by
            simp [Ne.symm hne0]
          rcases hP0 with h1 | h1 <;> rw [hz] at h1 <;> norm_num at h1
        have hPM_row (i : Fin 3) (j : Fin 2) :
            ((Matrix.of fun i j ↦ if j = σ i then ε i else 0) * M) i j = ε i * M (σ i) j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
          · simp
          · intro k _ hk; simp [hk]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        have hM'_apply (i : Fin 3) (j : Fin 2) :
            M' i j = ε i * M (σ i) 0 * U 0 j + ε i * M (σ i) 1 * U 1 j := by
          dsimp [M']; rw [Matrix.mul_apply, Fin.sum_univ_two, hPM_row, hPM_row]
        have hP00 := hε 0; have h00' : M' 0 0 = 1 := h00
        have h01' : M' 0 1 = 0 := hMHNF.topRight_zero
        have hU00 : U 0 0 = ε 0 := by
          have h := hM'_apply 0 0; rw [h00', hσ0] at h
          rcases hP00 with he | he <;> rw [he] at h ⊢ <;> simp [M] at h <;> linarith
        have hU01 : U 0 1 = 0 := by
          have h := hM'_apply 0 1; rw [h01', hσ0] at h
          rcases hP00 with he | he <;> rw [he] at h <;> simp [M] at h <;> linarith
        have hU11 : U 1 1 = 1 ∨ U 1 1 = -1 := by
          have hd := (isUnimodular_fin2_iff U).mp hU; rw [hU00, hU01, zero_mul, sub_zero] at hd
          rcases hP00 with he | he <;> rw [he] at hd <;> rcases hd with hd | hd <;> omega
        have hσ_12 : (σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 1 = 2 ∧ σ 2 = 1) := by
          have hne1 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans hσ0.symm)) (by decide)
          have hne2 : σ 2 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans hσ0.symm)) (by decide)
          have hne12 : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
          rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
            rcases fin3_cases (σ 2) with h2 | h2 | h2 <;>
            first | exact absurd h1 hne1 | exact absurd h2 hne2 |
              (exfalso; exact hne12 (h1.trans h2.symm)) |
              exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        have hM11_abs : |M' 1 1| ≠ 1 ∧ |M' 1 1| ≠ 2 := by
          have h11 := hM'_apply 1 1; rw [hU01, mul_zero, zero_add] at h11
          have hpm1 : |ε 1| = 1 := by rcases hε 1 with h | h <;> simp [h]
          have hpmU : |U 1 1| = 1 := by rcases hU11 with h | h <;> simp [h]
          rw [h11, abs_mul, abs_mul, hpm1, hpmU, one_mul, mul_one]
          rcases hσ_12 with ⟨hs1, _⟩ | ⟨hs1, _⟩ <;> rw [hs1] <;>
            simp [M, h22_1, h22_2, h32_1, h32_2]
        intro hex; rw [isExceptionalMHNF_iff] at hex
        rcases hex with ⟨k, s, hk, _, heq⟩ | ⟨k, s, hk, _, heq⟩ | ⟨k, hk, heq⟩ |
            ⟨k, hk, heq⟩ | ⟨k, s, hk, _, heq⟩ | ⟨k, a', hk, ha', hloop, heq⟩
        · exact hM11_abs.1 (by
            have h : M' 1 1 = 1 := by simpa using congrFun (congrFun heq 1) 1
            rw [h]; decide)
        · exact hM11_abs.1 (by
            have h : M' 1 1 = -1 := by simpa using congrFun (congrFun heq 1) 1
            rw [h]; decide)
        · exact hM11_abs.2 (by
            have h : M' 1 1 = 2 := by simpa using congrFun (congrFun heq 1) 1
            rw [h]; decide)
        · exact hM11_abs.2 (by
            have h : M' 1 1 = -2 := by simpa using congrFun (congrFun heq 1) 1
            rw [h]; decide)
        · exact hM11_abs.1 (by
            have h : M' 1 1 = -1 := by simpa using congrFun (congrFun heq 1) 1
            rw [h]; decide)
        · have h10 : M' 1 0 = -1 := by simpa using congrFun (congrFun heq 1) 0
          have h20 : M' 2 0 = -1 := by simpa using congrFun (congrFun heq 2) 0
          have hPM10 := hM'_apply 1 0; have hPM20 := hM'_apply 2 0
          have hm10 : M (σ 1) 0 = y21 :=
            (by rcases hσ_12 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl)
          have hm20 : M (σ 2) 0 = y21 :=
            (by rcases hσ_12 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl)
          rw [hm10] at hPM10; rw [hm20] at hPM20
          have hsub : U 1 0 * (M (σ 1) 1 - M (σ 2) 1) = ε 2 - ε 1 := by
            have h1' : y21 * U 0 0 + M (σ 1) 1 * U 1 0 = -ε 1 := by
              rcases hε 1 with hs | hs <;> rw [hs] at hPM10 <;> linarith
            have h2' : y21 * U 0 0 + M (σ 2) 1 * U 1 0 = -ε 2 := by
              rcases hε 2 with hs | hs <;> rw [hs] at hPM20 <;> linarith
            linarith
          have hd3 : (3 : ℤ) ∣ M (σ 1) 1 - M (σ 2) 1 := by
            rcases hσ_12 with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> rw [hs1, hs2]
            · exact Int.modEq_iff_dvd.mp hmod.symm
            · exact Int.modEq_iff_dvd.mp hmod
          have hne_sig : M (σ 1) 1 ≠ M (σ 2) 1 := by
            rcases hσ_12 with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> rw [hs1, hs2]
            · exact hne
            · exact hne.symm
          obtain ⟨t, ht⟩ := hd3; have ht0 : t ≠ 0 := (by omega)
          have hU10 : U 1 0 = 0 := by
            have hprod : U 1 0 * (3 * t) = ε 2 - ε 1 := by rw [← ht]; exact hsub
            have hbd : -2 ≤ ε 2 - ε 1 ∧ ε 2 - ε 1 ≤ 2 := by
              rcases hε 1 with h1 | h1 <;> rcases hε 2 with h2 | h2 <;> rw [h1, h2] <;> omega
            rcases lt_trichotomy (U 1 0) 0 with hu | hu | hu
            · rcases lt_or_gt_of_ne ht0 with ht1 | ht1 <;> nlinarith only [hprod, hbd, hu, ht1]
            · exact hu
            · rcases lt_or_gt_of_ne ht0 with ht1 | ht1 <;> nlinarith only [hprod, hbd, hu, ht1]
          rw [hU10, mul_zero, add_zero, h10] at hPM10
          have hy_pm : y21 = 1 ∨ y21 = -1 := by
            rcases hε 1 with h1 | h1 <;> rcases hP00 with h0 | h0 <;>
              rw [h0] at hU00 <;> rw [h1, hU00] at hPM10 <;>
              first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
          exact h21_1 (by rcases hy_pm with rfl | rfl <;> decide)
      exact (colorable_signedPerm_mul_iff M hP 3).mp
        ((colorable_mul_unimodular_iff (P * M) hU 3).mp
          (colorable_three_of_isModifiedHNF_top_eq_one M' hMHNF hnoloop' hne' h00))
  have hle3 : (sacgGraph M).chromaticNumber ≤ ((3 : ℕ) : ℕ∞) := hcol3.chromaticNumber_le
  rw [hchi] at hle3; norm_num at hle3

end Papers.arxiv_2511_10813
