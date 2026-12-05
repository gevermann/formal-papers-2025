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

public import Papers.arxiv_2511_10813.ModifiedHNF

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step 5 Coloring of Modified HNF ($2 \le |a| < b$, $4 \le b$)

Implements Step 5 (`step5_shift_and_bound` and `step5_main`) of the $y_{11} = 1$ case of
Theorem 4.6 (`chromaticNumber_of_isModifiedHNF`) for `arXiv:2511.10813` (*Four plane unit vectors
generate a $3$-colorable graph*) under standard Lean axioms.

## Main declarations

* `step5_shift_and_bound`: unimodular column shift reducing $|a| < b$ to $|r| \le b/2$ and
  $|y_{21}'| + |r| \ge 3$ unless exceptional.
* `step5_main`: $3$-colorability of all remaining Step 5 modified HNF matrices.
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

private theorem affine_intermediate {f : ℚ → ℚ} {c : ℚ}
    (hf : ∀ x y : ℚ, f x - f y = c * (x - y)) {a b : ℚ} (w : ℚ) (hab : a ≤ b)
    (hw_lo : min (f a) (f b) ≤ w) (hw_hi : w ≤ max (f a) (f b)) :
    ∃ x : ℚ, a ≤ x ∧ x ≤ b ∧ f x = w := by
  by_cases hfab : f a = f b
  · rw [hfab, min_self] at hw_lo; rw [hfab, max_self] at hw_hi
    exact ⟨a, le_rfl, hab, by rw [hfab]; exact le_antisymm hw_lo hw_hi⟩
  · let t : ℚ := (w - f a) / (f b - f a)
    have ht0 : 0 ≤ t := by
      rcases lt_or_gt_of_ne hfab with h | h
      · rw [min_eq_left h.le] at hw_lo; exact div_nonneg (by linarith) (by linarith)
      · rw [max_eq_left h.le] at hw_hi; exact div_nonneg_of_nonpos (by linarith) (by linarith)
    have ht1 : t ≤ 1 := by
      rcases lt_or_gt_of_ne hfab with h | h
      · rw [max_eq_right h.le] at hw_hi; exact (div_le_one (by linarith)).mpr (by linarith)
      · rw [min_eq_right h.le] at hw_lo; rw [div_le_iff_of_neg (by linarith)]; linarith
    refine ⟨a + t * (b - a), by nlinarith only [hab, ht0], by nlinarith only [hab, ht1], ?_⟩
    have hd := hf (a + t * (b - a)) a; have hfb := hf b a
    have hc : t * (f b - f a) = w - f a := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hfab))
    rw [show c * (a + t * (b - a) - a) = t * (c * (b - a)) by ring, ← hfb] at hd; linarith

private theorem open_third_step {x y : ℚ} {m n : ℤ} (hx : (m : ℚ) - 1 / 3 < x ∧ x < m + 1 / 3)
    (hy : (n : ℚ) - 1 / 3 < y ∧ y < n + 1 / 3) (hxy : |y - x| ≤ 1 / 3) : n = m := by
  have := abs_le.mp hxy
  have hlt : |((n - m : ℤ) : ℚ)| < 1 := by push_cast; rw [abs_lt]; constructor <;> linarith
  rcases abs_lt.mp (by exact_mod_cast hlt : |n - m| < 1) with ⟨_, _⟩; omega

private theorem affine_open_third {g : ℚ → ℚ} {c a b : ℚ}
    (hg : ∀ x y : ℚ, g x - g y = c * (x - y)) (hab : a ≤ b)
    (hno : ∀ x : ℚ, a ≤ x → x ≤ b → ∀ k : ℤ, ¬ ((k : ℚ) + 1 / 3 ≤ g x ∧ g x ≤ k + 2 / 3)) :
    let m := Int.floor (g a + 1 / 3)
    ∀ x : ℚ, a ≤ x → x ≤ b → (m : ℚ) - 1 / 3 < g x ∧ g x < (m : ℚ) + 1 / 3 := by
  intro m x hx1 hx2
  have hfl := Int.floor_le (g a + 1 / 3); have hlt := Int.lt_floor_add_one (g a + 1 / 3)
  have hga_lo : (m : ℚ) - 1 / 3 < g a := by
    by_contra! h; exact hno a le_rfl hab (m - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hga_hi : g a < (m : ℚ) + 1 / 3 := by
    by_contra! h; exact hno a le_rfl hab m ⟨h, by linarith⟩
  constructor
  · by_contra! h
    obtain ⟨w, hw1, hw2, _⟩ := affine_intermediate hg ((m : ℚ) - 1 / 3) hx1
      (by rw [min_eq_right (by linarith)]; exact h) (by rw [max_eq_left (by linarith)]; linarith)
    exact hno w hw1 (hw2.trans hx2) (m - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
  · by_contra! h
    obtain ⟨w, hw1, hw2, _⟩ := affine_intermediate hg ((m : ℚ) + 1 / 3) hx1
      (by rw [min_eq_left (by linarith)]; linarith) (by rw [max_eq_right (by linarith)]; exact h)
    exact hno w hw1 (hw2.trans hx2) m ⟨by linarith, by linarith⟩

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



/-- Shift column $0$ by a multiple of column $1$ to achieve $|2 r| \le b$ and
$3 \le |y_{2p}| + |r|$ for a non-exceptional loopless Step 5 matrix. -/
theorem step5_shift_and_bound (y21 y31 a b : ℤ) (ha2 : 2 ≤ |a|) (hab : |a| < b)
    (hmod : a ≡ b [ZMOD 3]) (hdvd3 : (3 : ℤ) ∣ a → (3 : ℤ) ∣ y21 ∧ (3 : ℤ) ∣ y31)
    (hy_mod : y21 ≡ y31 [ZMOD 3]) (hlb : -|a| ≤ 2 * y21 ∧ y21 ≤ 0)
    (hnoloop : ¬ HasLoops (Matrix.of ![![1, 0], ![y21, a], ![y31, b]]))
    (hne : ¬ IsExceptionalMHNF (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])) :
    (∀ y2p r : ℤ, 4 ≤ b → -b ≤ 2 * r → 2 * r ≤ b → y2p ≡ r [ZMOD 3] → 3 ≤ |y2p| + |r| →
      (sacgGraph (Matrix.of ![![1, 0], ![y2p, a], ![r, b]])).Colorable 3) →
    (sacgGraph (Matrix.of ![![1, 0], ![y21, a], ![y31, b]])).Colorable 3 := by
  intro hsolve
  have hb4 : 4 ≤ b := by
    by_contra! hlt; have hb3 : b = 3 := (by omega); have ha_abs2 : |a| = 2 := (by omega)
    rcases eq_or_eq_neg_of_abs_eq ha_abs2 with rfl | rfl <;>
      rw [hb3] at hmod <;> exact absurd hmod (by decide)
  have hdiv := Int.mul_ediv_add_emod y31 b
  have hr0_lo := Int.emod_nonneg y31 (by omega : b ≠ 0)
  have hr0_hi := Int.emod_lt_of_pos y31 (by omega : 0 < b)
  let q : ℤ := if 2 * (y31 % b) ≤ b then y31 / b else y31 / b + 1
  set y2p : ℤ := y21 - q * a; set r : ℤ := y31 - q * b
  have hr_bd : -b ≤ 2 * r ∧ 2 * r ≤ b := by dsimp [r, q]; split_ifs <;> constructor <;> linarith
  have hmod_pr : y2p ≡ r [ZMOD 3] := hy_mod.sub (Int.ModEq.mul_left q hmod)
  let M := Matrix.of ![![1, 0], ![y21, a], ![y31, b]]; let M' := M * addColMatrix 1 0 (-q)
  have hM'_eq : M' = Matrix.of ![![1, 0], ![y2p, a], ![r, b]] := by
    ext i j; simp only [M', mul_addColMatrix_apply (hne := (by decide : (1 : Fin 2) ≠ 0))]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp [M, y2p, r, sub_eq_add_neg]
  have hnoloop' : ¬ HasLoops (Matrix.of ![![1, 0], ![y2p, a], ![r, b]]) := by
    rw [← hM'_eq]; simpa [M', hasLoops_mul_unimodular M (isUnimodular_addColMatrix
      (by decide : (1 : Fin 2) ≠ 0) (-q))] using hnoloop
  have h3_sum : 3 ≤ |y2p| + |r| := by
    by_contra! hle
    have := le_abs_self y2p; have := neg_le_abs y2p; have := le_abs_self r; have := neg_le_abs r
    obtain ⟨k3, hk3⟩ := Int.modEq_iff_dvd.mp hmod_pr; have hy_eq_r : y2p = r := (by omega)
    have hr_abs1 : |r| ≤ 1 := by rw [hy_eq_r] at hle; omega
    obtain ⟨hr_lo, hr_hi⟩ := abs_le.mp hr_abs1
    rcases (by omega : r = 0 ∨ r = -1 ∨ r = 1) with hr0 | hr1 | hr1
    · apply hnoloop'; rw [hasLoops_iff]; refine ⟨0, ![1, 0], funext fun i ↦ ?_⟩
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy_eq_r, hr0]
    · have hy1 : y2p = -1 := hy_eq_r.trans hr1
      have hq0 : q = 0 := by
        have h1 : y21 = -1 + q * a := (by linarith only [show y2p = y21 - q * a from rfl, hy1])
        rw [h1] at hlb; by_contra hqne
        rcases le_or_gt 0 a with ha0 | ha0 <;>
          [rw [abs_of_nonneg ha0] at hlb ha2; rw [abs_of_neg ha0] at hlb ha2] <;>
          rcases lt_or_gt_of_ne hqne with hq | hq <;> nlinarith only [hlb.1, hlb.2, ha2, hq]
      have hqa0 : q * a = 0 := by rw [hq0, zero_mul]
      have hqb0 : q * b = 0 := by rw [hq0, zero_mul]
      have hy21_eq : y21 = -1 := (by linarith only [show y2p = y21 - q * a from rfl, hy1, hqa0])
      have hy31_eq : y31 = -1 := (by linarith only [show r = y31 - q * b from rfl, hr1, hqb0])
      have hna3 : ¬ (3 : ℤ) ∣ a := fun ha3 ↦ by
        have := (hdvd3 ha3).1; rw [hy21_eq] at this; omega
      obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod
      have : a < b := lt_of_le_of_lt (le_abs_self a) hab; have hm_pos : 1 ≤ m := (by omega)
      apply hne; rw [isExceptionalMHNF_iff]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(m + 1).toNat, a, by omega, hna3,
        by omega, ?_⟩))))
      have hb_eq : b = a + 3 * (((m + 1).toNat : ℤ) - 1) := (by omega)
      ext i j; rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [hy21_eq, hy31_eq, hb_eq]
    · have hy1 : y2p = 1 := hy_eq_r.trans hr1
      have h1 : y21 = 1 + q * a := (by linarith only [show y2p = y21 - q * a from rfl, hy1])
      have h2 : y31 = 1 + q * b := (by linarith only [show r = y31 - q * b from rfl, hr1])
      rw [h1] at hlb; have hqa_neg : q * a ≤ -1 := (by omega)
      have hqa_abs : 2 * |q| * |a| ≤ |a| + 2 := by
        have := abs_mul q a; have hneg : |q * a| = -(q * a) := abs_of_neg (by omega)
        nlinarith only [this, hneg, hlb.1]
      have hq_abs : |q| = 1 := by
        have hq_ge1 : 1 ≤ |q| := abs_ge_one (fun h ↦ by rw [h, zero_mul] at hqa_neg; omega)
        by_contra hqne; have hq2 : 2 ≤ |q| := (by omega); nlinarith only [hqa_abs, ha2, hq2]
      have ha_abs2 : |a| = 2 := by rw [hq_abs, mul_one] at hqa_abs; omega
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
      rcases eq_or_eq_neg_of_abs_eq ha_abs2 with rfl | rfl
      · have hq_eq : q = -1 := by
          rcases eq_or_eq_neg_of_abs_eq hq_abs with h | h <;> rw [h] at hqa_neg <;> omega
        rw [hq_eq] at h1 h2; apply hne; rw [isExceptionalMHNF_iff]
        refine Or.inr (Or.inr (Or.inl ⟨k.toNat, by omega, ?_⟩))
        have hy : y21 = -1 ∧ b = 2 + 3 * (k.toNat : ℤ) ∧ y31 = -1 - 3 * (k.toNat : ℤ) := (by omega)
        ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
          rcases fin2_cases j with rfl | rfl <;> simp [hy.1, hy.2.1, hy.2.2]
      · have hq_eq : q = 1 := by
          rcases eq_or_eq_neg_of_abs_eq hq_abs with h | h <;> rw [h] at hqa_neg <;> omega
        rw [hq_eq] at h1 h2; apply hne; rw [isExceptionalMHNF_iff]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨k.toNat, by omega, ?_⟩)))
        have hy : y21 = -1 ∧ b = -2 + 3 * (k.toNat : ℤ) ∧ y31 = -1 + 3 * (k.toNat : ℤ) := (by omega)
        ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
          rcases fin2_cases j with rfl | rfl <;> simp [hy.1, hy.2.1, hy.2.2]
  refine (colorable_mul_unimodular_iff M (isUnimodular_addColMatrix
    (by decide : (1 : Fin 2) ≠ 0) (-q)) 3).mp ?_
  change (sacgGraph M').Colorable 3; rw [hM'_eq]
  exact hsolve y2p r hb4 hr_bd.1 hr_bd.2 hmod_pr h3_sum

private theorem step5_D_zero (y2p r a b : ℤ) (ha2 : 2 ≤ |a|) (hab : |a| < b)
    (hr1 : -b ≤ 2 * r) (hr2 : 2 * r ≤ b) (h3 : 3 ≤ |y2p| + |r|)
    (hD0 : a * r - b * y2p = 0) :
    (sacgGraph (Matrix.of ![![1, 0], ![y2p, a], ![r, b]])).Colorable 3 := by
  have solve_pos (y a' : ℤ) (ha' : 2 ≤ a') (hab' : a' < b) (h3' : 3 ≤ |y| + |r|)
      (hD' : a' * r - b * y = 0) :
      (sacgGraph (Matrix.of ![![1, 0], ![y, a'], ![r, b]])).Colorable 3 := by
    let g : ℤ := (Int.gcd a' b : ℤ)
    have hg_pos : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right a' (by omega))
    let a₀ : ℤ := a' / g; let b₀ : ℤ := b / g
    have ha_eq : g * a₀ = a' := Int.mul_ediv_cancel' (Int.gcd_dvd_left a' b)
    have hb_eq : g * b₀ = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a' b)
    have ha0_pos : 0 < a₀ := by by_contra! h; nlinarith only [hg_pos, ha_eq, ha', h]
    have hb0_pos : 0 < b₀ := by by_contra! h; nlinarith only [hg_pos, hb_eq, ha', hab', h]
    have hbez1 : a₀ * Int.gcdA a' b + b₀ * Int.gcdB a' b = 1 := mul_left_cancel₀ hg_pos.ne' <| by
      have hg := Int.gcd_eq_gcd_ab a' b
      linear_combination Int.gcdA a' b * ha_eq + Int.gcdB a' b * hb_eq - hg
    have har : a₀ * r = b₀ * y := mul_left_cancel₀ hg_pos.ne' <| by
      linear_combination r * ha_eq - y * hb_eq + hD'
    let k : ℤ := y * Int.gcdA a' b + r * Int.gcdB a' b
    have hr_eq : r = k * b₀ := by linear_combination -r * hbez1 + Int.gcdA a' b * har
    have hy_eq : y = k * a₀ :=
      mul_left_cancel₀ hb0_pos.ne' <| by linear_combination -har + a₀ * hr_eq
    have hk_ne : k ≠ 0 := fun hk0 ↦ by
      rw [hr_eq, hy_eq, hk0, zero_mul, zero_mul, abs_zero] at h3'; omega
    have h2k_le : 2 * |k| ≤ g := by
      have h1b : -(g * b₀) ≤ 2 * (k * b₀) := by rw [hb_eq, ← hr_eq]; exact hr1
      have h2b : 2 * (k * b₀) ≤ g * b₀ := by rw [hb_eq, ← hr_eq]; exact hr2
      have h1 : -g ≤ 2 * k := (by nlinarith only [hb0_pos, h1b])
      have h2 : 2 * k ≤ g := (by nlinarith only [hb0_pos, h2b])
      rcases le_or_gt 0 k with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> omega
    let d : ℤ := (Int.gcd k g : ℤ)
    have hd_pos : 0 < d := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left g hk_ne)
    let k₁ : ℤ := k / d; let g₁ : ℤ := g / d
    have hk_eq : d * k₁ = k := Int.mul_ediv_cancel' (Int.gcd_dvd_left k g)
    have hg_eq : d * g₁ = g := Int.mul_ediv_cancel' (Int.gcd_dvd_right k g)
    have h2d_le : 2 * d ≤ g := by
      have hk1_abs : 1 ≤ |k₁| := abs_ge_one fun h ↦ hk_ne (by rw [← hk_eq, h, mul_zero])
      have : |k| = d * |k₁| := by rw [← hk_eq, abs_mul, abs_of_pos hd_pos]
      nlinarith only [h2k_le, hk1_abs, this, hd_pos]
    have hbez2 : k₁ * Int.gcdA k g + g₁ * Int.gcdB k g = 1 := mul_left_cancel₀ hd_pos.ne' <| by
      have hg := Int.gcd_eq_gcd_ab k g
      linear_combination Int.gcdA k g * hk_eq + Int.gcdB k g * hg_eq - hg
    obtain ⟨_, hrem_lo0, hrem_hi0⟩ := ceil_3m_bounds hd_pos h2d_le
    set q_t : ℤ := (g + 3 * d - 1) / (3 * d); set rem_target : ℤ := d * q_t
    let z' : ℤ := q_t * Int.gcdA k g
    have hzdvd : g ∣ k * z' - rem_target := ⟨-(q_t * Int.gcdB k g), by
      dsimp [z', rem_target]
      linear_combination -q_t * Int.gcdA k g * hk_eq - q_t * Int.gcdB k g * hg_eq +
        (q_t * d) * hbez2⟩
    set z₀ : ℤ := (a' + b + 2) / 3; have hcd_z0 := ceil_div_le (a' + b) 3 (by omega)
    let z : ℤ := z₀ + (z' - z₀) % g
    have hrem_mod := Int.emod_nonneg (z' - z₀) hg_pos.ne'
    have hrem_lt := Int.emod_lt_of_pos (z' - z₀) hg_pos
    have ha0_lt : a₀ < b₀ := (by nlinarith only [hg_pos, ha_eq, hb_eq, hab'])
    have ha0_1 : 1 ≤ a₀ := ha0_pos; have hb0_2 : 2 ≤ b₀ := (by omega)
    have h3g : 3 * g ≤ a' + b := (by nlinarith only [ha_eq, hb_eq, ha0_1, hb0_2, hg_pos])
    have hz_lo : a' + b ≤ 3 * z := by change a' + b ≤ 3 * (z₀ + (z' - z₀) % g); omega
    have hz_hi : 3 * z ≤ 2 * (a' + b) := by
      change 3 * (z₀ + (z' - z₀) % g) ≤ 2 * (a' + b); omega
    have hkz_dvd : g ∣ k * z - rem_target := by
      have hzz' : g ∣ z - z' := ⟨-((z' - z₀) / g), by
        have := Int.mul_ediv_add_emod (z' - z₀) g; dsimp [z]; linarith⟩
      rw [show k * z - rem_target = k * (z - z') + (k * z' - rem_target) by ring]
      exact dvd_add (dvd_mul_of_dvd_right hzz' k) hzdvd
    rcases hkz_dvd with ⟨Q, hQ⟩
    have hx1_raw := third_of_int_bounds rem_target g hg_pos (by linarith) (by linarith)
    have hx2 := third_of_int_bounds z (a' + b) (by omega) hz_lo hz_hi; push_cast at hx2
    refine colorable_three_of_top_one_rat y r a' b (1 - (rem_target : ℚ) / g)
      ((z : ℚ) / (a' + b)) ((z : ℚ) / (a' + b))
      ⟨by linarith, by linarith⟩ hx2 hx2 ⟨1 + Q, ?_⟩ ⟨z, ?_⟩
    · have ha_eqQ : (a' : ℚ) = g * a₀ := (by exact_mod_cast ha_eq.symm)
      have hb_eqQ : (b : ℚ) = g * b₀ := (by exact_mod_cast hb_eq.symm)
      have hy_eqQ : (y : ℚ) = k * a₀ := (by exact_mod_cast hy_eq)
      have hr_eqQ : (r : ℚ) = k * b₀ := (by exact_mod_cast hr_eq)
      have hkzQ : (k : ℚ) * z = rem_target + g * Q :=
        (by exact_mod_cast (by omega : k * z = rem_target + g * Q))
      have ha0_b0 : (a₀ : ℚ) + b₀ ≠ 0 := (by exact_mod_cast (by omega : a₀ + b₀ ≠ 0))
      have hgQ : (g : ℚ) ≠ 0 := (by exact_mod_cast hg_pos.ne')
      rw [hy_eqQ, hr_eqQ, show (a' : ℚ) + b = g * (a₀ + b₀) by rw [ha_eqQ, hb_eqQ]; ring]
      calc 1 - (rem_target : ℚ) / g + k * a₀ * (z / (g * (a₀ + b₀))) +
            k * b₀ * (z / (g * (a₀ + b₀)))
          = 1 - (rem_target : ℚ) / g + (k * z * (a₀ + b₀)) / (g * (a₀ + b₀)) := by ring
        _ = 1 - (rem_target : ℚ) / g + (k * z) / g := by rw [mul_div_mul_right _ _ ha0_b0]
        _ = ((1 + Q : ℤ) : ℚ) := by rw [hkzQ]; field_simp; push_cast; ring
    · have habQ : (a' : ℚ) + b ≠ 0 := (by exact_mod_cast (by omega : a' + b ≠ 0))
      field_simp
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, abs_zero] at ha2; omega
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · exact colorable_three_neg_row1 (solve_pos (-y2p) (-a)
      (by rw [abs_of_neg ha_neg] at ha2; exact ha2)
      (by rw [abs_of_neg ha_neg] at hab; exact hab) (by simpa [abs_neg] using h3) (by linarith))
  · exact solve_pos y2p a (by rw [abs_of_pos ha_pos] at ha2; exact ha2)
      (by rw [abs_of_pos ha_pos] at hab; exact hab) h3 hD0

private theorem step5_D_large (y2p r a b : ℤ) (ha2 : 2 ≤ |a|) (hab : |a| < b)
    (hb4 : 4 ≤ b) (hmod : a ≡ b [ZMOD 3]) (hD : 3 * b ≤ |a * r - b * y2p|) :
    (sacgGraph (Matrix.of ![![1, 0], ![y2p, a], ![r, b]])).Colorable 3 := by
  have hbQ : (0 : ℚ) < b := (by exact_mod_cast (by omega : 0 < b))
  have hslice : ∃ (lo₂ hi₂ : ℚ) (z₂ : ℤ), 1 / 3 ≤ lo₂ ∧ hi₂ ≤ 2 / 3 ∧ lo₂ + 1 / 4 ≤ hi₂ ∧
      ∀ x₂ : ℚ, lo₂ ≤ x₂ → x₂ ≤ hi₂ →
        1 / 3 ≤ ((z₂ : ℚ) - a * x₂) / b ∧ ((z₂ : ℚ) - a * x₂) / b ≤ 2 / 3 := by
    by_cases ha_pos : 0 < a
    · have h3ba : 3 ≤ b - a := by
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod; have := abs_lt.mp hab; omega
      let z₂ : ℤ := (b + 2 * a + 2) / 3; have hcd := ceil_div_le (b + 2 * a) 3 (by omega)
      refine ⟨1 / 3, 2 / 3, z₂, le_rfl, le_rfl, by norm_num, fun x₂ hxlo hxhi ↦ ?_⟩
      have haQ : (0 : ℚ) < a := (by exact_mod_cast ha_pos)
      have hz1 : (b : ℚ) + 2 * a ≤ 3 * z₂ := (by exact_mod_cast (by omega : b + 2 * a ≤ 3 * z₂))
      have hz2 : 3 * (z₂ : ℚ) ≤ 2 * b + a := (by exact_mod_cast (by omega : 3 * z₂ ≤ 2 * b + a))
      exact third_of_rat_bounds hbQ (by nlinarith only [haQ, hxhi, hz1])
        (by nlinarith only [haQ, hxlo, hz2])
    · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) fun h ↦ by
        rw [h, abs_zero] at ha2; omega
      have haQ : (a : ℚ) < 0 := (by exact_mod_cast ha_neg)
      by_cases hba1 : b + a = 1
      · have hb5 : 5 ≤ b := by
          have ha_eq : a = 1 - b := (by omega)
          rw [ha_eq] at hmod; obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod; omega
        have hb5Q : (5 : ℚ) ≤ b := (by exact_mod_cast hb5)
        have hbaQ : (0 : ℚ) < b - 1 := (by exact_mod_cast (by omega : 0 < b - 1))
        have ha_eqQ : (a : ℚ) = 1 - b := (by exact_mod_cast (by omega : a = 1 - b))
        refine ⟨1 / 3, (2 * (b : ℚ) / 3 - 1) / (b - 1), 1, le_rfl,
          (div_le_iff₀ hbaQ).mpr (by linarith), (le_div_iff₀ hbaQ).mpr (by linarith),
          fun x₂ hxlo hxhi ↦ ?_⟩
        have hx_mul : x₂ * (b - 1) ≤ 2 * (b : ℚ) / 3 - 1 := (le_div_iff₀ hbaQ).mp hxhi
        exact third_of_rat_bounds hbQ (by rw [ha_eqQ]; push_cast; nlinarith only [hb5Q, hxlo])
          (by rw [ha_eqQ]; push_cast; nlinarith only [hx_mul])
      · have := abs_lt.mp hab; have hba2 : 2 ≤ b + a := (by omega)
        by_cases hba_eq2 : b + a = 2
        · refine ⟨1 / 3, 2 / 3, 1, le_rfl, le_rfl, by norm_num, fun x₂ hxlo hxhi ↦ ?_⟩
          have ha_eqQ : (a : ℚ) = 2 - b := (by exact_mod_cast (by omega : a = 2 - b))
          have hbQ4 : (4 : ℚ) ≤ b := (by exact_mod_cast hb4)
          exact third_of_rat_bounds hbQ (by rw [ha_eqQ]; push_cast; nlinarith only [hbQ4, hxlo])
            (by rw [ha_eqQ]; push_cast; nlinarith only [hbQ4, hxhi])
        · let z₂ : ℤ := (b + a + 2) / 3; have hcd := ceil_div_le (b + a) 3 (by omega)
          refine ⟨1 / 3, 2 / 3, z₂, le_rfl, le_rfl, by norm_num, fun x₂ hxlo hxhi ↦ ?_⟩
          have hz1 : (b : ℚ) + a ≤ 3 * z₂ := (by exact_mod_cast (by omega : b + a ≤ 3 * z₂))
          have hz2 : 3 * (z₂ : ℚ) ≤ 2 * (b + a) :=
            (by exact_mod_cast (by omega : 3 * z₂ ≤ 2 * (b + a)))
          exact third_of_rat_bounds hbQ (by nlinarith only [haQ, hxlo, hz1])
            (by nlinarith only [haQ, hxhi, hz2])
  rcases hslice with ⟨lo₂, hi₂, z₂, hlo_bd, hhi_bd, hwid, hx3_valid⟩
  let D : ℤ := a * r - b * y2p; let f : ℚ → ℚ := fun x₂ ↦ ((r : ℚ) * z₂ - D * x₂) / b
  have hf_eq : ∀ x₂ : ℚ, (y2p : ℚ) * x₂ + (r : ℚ) * (((z₂ : ℚ) - a * x₂) / b) = f x₂ :=
    fun x₂ ↦ by dsimp [f, D]; field_simp; push_cast; ring
  have hlen : min (f lo₂) (f hi₂) + 2 / 3 ≤ max (f lo₂) (f hi₂) := by
    have hDQ : 3 * (b : ℚ) ≤ |(D : ℚ)| := (by exact_mod_cast hD)
    have hdiff : max (f lo₂) (f hi₂) - min (f lo₂) (f hi₂) = |f hi₂ - f lo₂| := by
      rcases le_total (f lo₂) (f hi₂) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    have hval : f hi₂ - f lo₂ = -(D : ℚ) * (hi₂ - lo₂) / b := by dsimp [f]; ring
    rw [← le_sub_iff_add_le', hdiff, hval, abs_div, abs_mul, abs_neg, abs_of_pos hbQ,
      abs_of_nonneg (by linarith : 0 ≤ hi₂ - lo₂), le_div_iff₀ hbQ]
    nlinarith only [hDQ, hwid, hbQ]
  let k : ℤ := Int.floor (min (f lo₂) (f hi₂) + 1 / 3)
  have hfl := Int.floor_le (min (f lo₂) (f hi₂) + 1 / 3)
  have hlt := Int.lt_floor_add_one (min (f lo₂) (f hi₂) + 1 / 3)
  let w : ℚ := max (min (f lo₂) (f hi₂)) ((k : ℚ) + 1 / 3)
  obtain ⟨x₂, hx2_lo, hx2_hi, hx2_fx⟩ := affine_intermediate (c := -(D : ℚ) / b)
    (fun x y ↦ by dsimp [f]; ring) w (by linarith) (le_max_left _ _)
    (max_le (by linarith) (by linarith))
  exact colorable_three_of_top_one_S y2p r a b x₂ (((z₂ : ℚ) - a * x₂) / b)
    ⟨hlo_bd.trans hx2_lo, hx2_hi.trans hhi_bd⟩ (hx3_valid x₂ hx2_lo hx2_hi)
    ⟨k, by rw [hf_eq, hx2_fx]; exact le_max_right _ _,
      by rw [hf_eq, hx2_fx]; exact max_le (by linarith) (by linarith)⟩ ⟨z₂, by field_simp; ring⟩

private theorem step5_half_r (y2p r a b : ℤ) (hb6 : 6 ≤ b) (h2r : 2 * |r| = b) :
    (sacgGraph (Matrix.of ![![1, 0], ![y2p, a], ![r, b]])).Colorable 3 := by
  obtain ⟨ε, hε, hr_eq⟩ := signed_abs_decomp r
  have h2r_eq : 2 * r = ε * b := by rw [hr_eq, ← h2r]; ring
  set z₀ : ℤ := (a + b + 2) / 3; have hcd := ceil_div_le (a + b) 3 (by omega)
  let N : ℤ → ℤ := fun z ↦ 2 * y2p + ε * (3 * z - a)
  have hz_choice : ∃ z : ℤ, (z = z₀ ∨ z = z₀ + 1) ∧ 2 ≤ N z % 6 ∧ N z % 6 ≤ 4 := by
    have := Int.emod_nonneg (N z₀) (by norm_num : (6 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (N z₀) (by norm_num : (0 : ℤ) < 6)
    have := Int.mul_ediv_add_emod (N z₀) 6
    by_cases hok : 2 ≤ N z₀ % 6 ∧ N z₀ % 6 ≤ 4
    · exact ⟨z₀, Or.inl rfl, hok⟩
    · refine ⟨z₀ + 1, Or.inr rfl, ?_⟩
      have hstep : N (z₀ + 1) = N z₀ + 3 * ε := by dsimp [N]; ring
      rw [hstep]; rcases hε with h1 | h1 <;> rw [h1] at * <;> omega
  rcases hz_choice with ⟨z, hz_or, hrem_lo, hrem_hi⟩
  have hx3 := third_of_int_bounds (3 * z - a) (3 * b) (by omega)
    (by rcases hz_or with rfl | rfl <;> omega) (by rcases hz_or with rfl | rfl <;> omega)
  push_cast at hx3; have hbQ : (0 : ℚ) < b := (by exact_mod_cast (by omega : 0 < b))
  let qN : ℤ := N z / 6; let remN : ℤ := N z % 6
  have hS : (y2p : ℚ) * (1 / 3) + (r : ℚ) * ((3 * (z : ℚ) - a) / (3 * b)) =
      qN + (remN : ℚ) / 6 := by
    have h2rQ : 2 * (r : ℚ) = ε * b := (by exact_mod_cast h2r_eq)
    have hNQ : (N z : ℚ) = 2 * y2p + ε * (3 * z - a) := (by exact_mod_cast rfl)
    have hdivQ : (N z : ℚ) = 6 * qN + remN :=
      (by exact_mod_cast (Int.mul_ediv_add_emod (N z) 6).symm)
    calc (y2p : ℚ) * (1 / 3) + (r : ℚ) * ((3 * z - a) / (3 * b))
        = (2 * (y2p : ℚ) * b + (2 * r) * (3 * z - a)) / (6 * b) := by field_simp; ring
      _ = (2 * (y2p : ℚ) * b + (ε * b) * (3 * z - a)) / (6 * b) := by rw [h2rQ]
      _ = (N z : ℚ) / 6 := by rw [hNQ]; field_simp
      _ = qN + (remN : ℚ) / 6 := by rw [hdivQ]; ring
  have hremQ : (2 : ℚ) ≤ remN ∧ (remN : ℚ) ≤ 4 :=
    ⟨by exact_mod_cast hrem_lo, by exact_mod_cast hrem_hi⟩
  exact colorable_three_of_top_one_S y2p r a b (1 / 3) ((3 * (z : ℚ) - a) / (3 * b))
    (by norm_num) hx3 ⟨qN, by rw [hS]; linarith, by rw [hS]; linarith⟩ ⟨z, by field_simp; ring⟩

private theorem step5_s_one (y2p r a b : ℤ) (hb9 : 9 ≤ b) (hmod : a ≡ b [ZMOD 3])
    (hy_mod : y2p ≡ r [ZMOD 3]) (hs1 : b - 2 * |r| = 1) :
    (sacgGraph (Matrix.of ![![1, 0], ![y2p, a], ![r, b]])).Colorable 3 := by
  obtain ⟨ε, hε, hr_eq⟩ := signed_abs_decomp r
  have h2r_eq : 2 * r = ε * (b - 1) := by rw [hr_eq]; linear_combination -ε * hs1
  have hbQ : (0 : ℚ) < b := (by exact_mod_cast (by omega : 0 < b))
  have hbQ9 : (9 : ℚ) ≤ b := (by exact_mod_cast hb9)
  by_cases ha_even : (2 : ℤ) ∣ a
  · set mid : ℤ := (2 * a + 3 * b) / 6
    have := Int.mul_ediv_add_emod (2 * a + 3 * b) 6
    have := Int.emod_nonneg (2 * a + 3 * b) (by norm_num : (6 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (2 * a + 3 * b) (by norm_num : (0 : ℤ) < 6)
    let N : ℤ → ℤ := fun z ↦ 2 * y2p + ε * (3 * z - a)
    have hN_mod3 : ∀ z : ℤ, (3 : ℤ) ∣ N z + ε := fun z ↦ by
      have h1 : N z + ε = 2 * (y2p - r) + ε * (b - a) + 3 * ε * z + (2 * r - ε * b + ε) := by
        dsimp [N]; ring
      rw [h1, show 2 * r - ε * b + ε = 0 by linarith, add_zero]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hy_mod.symm) 2)
        (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hmod) ε))
        (dvd_mul_of_dvd_left (dvd_mul_right 3 ε) z)
    have hN_step : N (mid + 1) = N mid + 3 * ε := by dsimp [N]; ring
    have hz_choice : ∃ z : ℤ, (z = mid ∨ z = mid + 1) ∧
        ((ε = 1 ∧ N z % 6 = 5) ∨ (ε = -1 ∧ N z % 6 = 1)) := by
      rcases hN_mod3 mid with ⟨t, ht⟩; rcases hε with h1 | h1 <;> rw [h1] at ht
      · rcases (by omega : N mid % 6 = 2 ∨ N mid % 6 = 5) with h2 | h5
        · exact ⟨mid + 1, Or.inr rfl, Or.inl ⟨h1, by rw [hN_step, h1]; omega⟩⟩
        · exact ⟨mid, Or.inl rfl, Or.inl ⟨h1, h5⟩⟩
      · rcases (by omega : N mid % 6 = 1 ∨ N mid % 6 = 4) with h1' | h4
        · exact ⟨mid, Or.inl rfl, Or.inr ⟨h1, h1'⟩⟩
        · exact ⟨mid + 1, Or.inr rfl, Or.inr ⟨h1, by rw [hN_step, h1]; omega⟩⟩
    rcases hz_choice with ⟨z, hz_or, hrem⟩
    have hdiff_bd : -5 ≤ 6 * z - 2 * a - 3 * b ∧ 6 * z - 2 * a - 3 * b ≤ 5 := by
      rcases hz_or with rfl | rfl <;> omega
    have hx3 := third_of_int_bounds (3 * z - a) (3 * b) (by omega) (by omega) (by omega)
    push_cast at hx3; set qN : ℤ := N z / 6
    have hS : (y2p : ℚ) * (1 / 3) + (r : ℚ) * ((3 * (z : ℚ) - a) / (3 * b)) =
        (N z : ℚ) / 6 - (ε : ℚ) * (3 * z - a) / (6 * b) := by
      have h2rQ : 2 * (r : ℚ) = ε * (b - 1) := (by exact_mod_cast h2r_eq)
      have hNQ : (N z : ℚ) = 2 * y2p + ε * (3 * z - a) := (by exact_mod_cast rfl)
      calc (y2p : ℚ) * (1 / 3) + (r : ℚ) * ((3 * z - a) / (3 * b))
          = (2 * (y2p : ℚ) * b + (2 * r) * (3 * z - a)) / (6 * b) := by field_simp; ring
        _ = (2 * (y2p : ℚ) * b + (ε * (b - 1)) * (3 * z - a)) / (6 * b) := by rw [h2rQ]
        _ = (N z : ℚ) / 6 - (ε : ℚ) * (3 * z - a) / (6 * b) := by rw [hNQ]; field_simp; ring
    have hdiffQ : -5 ≤ 6 * (z : ℚ) - 2 * a - 3 * b ∧ 6 * (z : ℚ) - 2 * a - 3 * b ≤ 5 :=
      (by exact_mod_cast hdiff_bd)
    have hfrac_lo : (1 : ℚ) / 6 ≤ (3 * (z : ℚ) - a) / (6 * b) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hfrac_hi : (3 * (z : ℚ) - a) / (6 * b) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hNdiv := Int.mul_ediv_add_emod (N z) 6
    refine colorable_three_of_top_one_S y2p r a b (1 / 3) ((3 * (z : ℚ) - a) / (3 * b))
      (by norm_num) hx3 ⟨qN, ?_⟩ ⟨z, by field_simp; ring⟩
    rw [hS]; rcases hrem with ⟨h1, h5⟩ | ⟨h1, h1'⟩
    · have hNQ : (N z : ℚ) = 6 * qN + 5 := (by exact_mod_cast (by omega : N z = 6 * qN + 5))
      have hεQ : (ε : ℚ) = 1 := (by exact_mod_cast h1)
      rw [hNQ, hεQ, one_mul]; constructor <;> linarith
    · have hNQ : (N z : ℚ) = 6 * qN + 1 := (by exact_mod_cast (by omega : N z = 6 * qN + 1))
      have hεQ : (ε : ℚ) = -1 := (by exact_mod_cast h1)
      have hsimp : (6 * (qN : ℚ) + 1) / 6 - -(1 : ℚ) * (3 * z - a) / (6 * b) =
          qN + 1 / 6 + (3 * z - a) / (6 * b) := (by ring)
      rw [hNQ, hεQ, hsimp]; constructor <;> linarith
  · set mid : ℤ := (a + b) / 2; have hmid_eq : 2 * mid = a + b := (by omega)
    have hx3_mid := third_of_int_bounds (2 * mid - a) (2 * b) (by omega) (by omega) (by omega)
    have hx3_next :=
      third_of_int_bounds (2 * (mid + 1) - a) (2 * b) (by omega) (by omega) (by omega)
    push_cast at hx3_mid hx3_next
    rcases Int.even_or_odd (y2p + r) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hS1 : (y2p : ℚ) * (1 / 2) + (r : ℚ) * ((2 * ((mid : ℚ) + 1) - a) / (2 * b)) =
          q + (ε : ℚ) * (1 / 2 - 1 / (2 * b)) := by
        have hqQ : (y2p : ℚ) + r = 2 * q := (by exact_mod_cast (by linarith : y2p + r = 2 * q))
        have hmidQ : 2 * ((mid : ℚ) + 1) - a = b + 2 :=
          (by exact_mod_cast (by omega : 2 * (mid + 1) - a = b + 2))
        have h2rQ : 2 * (r : ℚ) = ε * (b - 1) := (by exact_mod_cast h2r_eq); rw [hmidQ]
        calc (y2p : ℚ) * (1 / 2) + (r : ℚ) * ((b + 2) / (2 * b))
            = ((y2p : ℚ) + r) / 2 + (2 * r) / (2 * b) := by field_simp; ring
          _ = q + (ε : ℚ) * (1 / 2 - 1 / (2 * b)) := by rw [hqQ, h2rQ]; field_simp
      have hinv_le : 1 / (2 * (b : ℚ)) ≤ 1 / 18 :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      have hinv_pos : (0 : ℚ) < 1 / (2 * b) := (by positivity)
      rcases hε with rfl | rfl
      · exact colorable_three_of_top_one_S y2p r a b (1 / 2) ((2 * ((mid : ℚ) + 1) - a) / (2 * b))
          (by norm_num) hx3_next ⟨q, by rw [hS1, Int.cast_one, one_mul]; constructor <;> linarith⟩
          ⟨mid + 1, by push_cast; field_simp; ring⟩
      · exact colorable_three_of_top_one_S y2p r a b (1 / 2) ((2 * ((mid : ℚ) + 1) - a) / (2 * b))
          (by norm_num) hx3_next
          ⟨q - 1, by rw [hS1, Int.cast_neg, Int.cast_one, neg_one_mul]; push_cast
                     constructor <;> linarith⟩ ⟨mid + 1, by push_cast; field_simp; ring⟩
    · have hS0 : (y2p : ℚ) * (1 / 2) + (r : ℚ) * ((2 * (mid : ℚ) - a) / (2 * b)) = q + 1 / 2 := by
        have hqQ : (y2p : ℚ) + r = 2 * q + 1 := (by exact_mod_cast hq)
        have hmidQ : 2 * (mid : ℚ) - a = b := (by exact_mod_cast (by omega : 2 * mid - a = b))
        have hhb : (b : ℚ) / (2 * b) = 1 / 2 := (by field_simp); rw [hmidQ, hhb]; linarith
      exact colorable_three_of_top_one_S y2p r a b (1 / 2) ((2 * (mid : ℚ) - a) / (2 * b))
        (by norm_num) hx3_mid ⟨q, by rw [hS0]; linarith, by rw [hS0]; linarith⟩
        ⟨mid, by field_simp; ring⟩

private theorem step5_chain (y2p r a b : ℤ) (ha2 : 2 ≤ |a|) (hab : |a| < b)
    (hb18 : 18 ≤ b) (h3r : 3 * |r| ≤ b) (h3sum : 3 ≤ |y2p| + |r|) :
    (sacgGraph (Matrix.of ![![1, 0], ![y2p, a], ![r, b]])).Colorable 3 := by
  have solve_pos (y a' : ℤ) (ha' : 2 ≤ a') (hab' : a' < b) (h3' : 3 ≤ |y| + |r|) :
      (sacgGraph (Matrix.of ![![1, 0], ![y, a'], ![r, b]])).Colorable 3 := by
    have hbQ : (0 : ℚ) < b := (by exact_mod_cast (by omega : 0 < b))
    have haQ : (0 : ℚ) < a' := (by exact_mod_cast (by omega : 0 < a'))
    have hb18Q : (18 : ℚ) ≤ b := (by exact_mod_cast hb18)
    let f : ℚ → ℤ → ℚ := fun x₂ z ↦ (y : ℚ) * x₂ + (r : ℚ) * (((z : ℚ) - a' * x₂) / b)
    let xlo : ℤ → ℚ := fun z ↦ max (1 / 3) ((3 * (z : ℚ) - 2 * b) / (3 * a'))
    let xhi : ℤ → ℚ := fun z ↦ min (2 / 3) ((3 * (z : ℚ) - b) / (3 * a'))
    let zlo : ℤ := (b + a' + 2) / 3; let zhi : ℤ := (2 * b + 2 * a') / 3
    have hx_valid (z : ℤ) (x₂ : ℚ) (hlo : xlo z ≤ x₂) (hhi : x₂ ≤ xhi z) :
        (1 / 3 ≤ x₂ ∧ x₂ ≤ 2 / 3) ∧
        (1 / 3 ≤ ((z : ℚ) - a' * x₂) / b ∧ ((z : ℚ) - a' * x₂) / b ≤ 2 / 3) := by
      have h3 := (div_le_iff₀ (by positivity : (0 : ℚ) < 3 * a')).mp
        ((le_max_right _ _).trans hlo)
      have h4 := (le_div_iff₀ (by positivity : (0 : ℚ) < 3 * a')).mp
        (hhi.trans (min_le_right _ _))
      exact ⟨⟨(le_max_left _ _).trans hlo, hhi.trans (min_le_left _ _)⟩,
        third_of_rat_bounds hbQ (by linarith) (by linarith)⟩
    by_cases hhit : ∃ (z : ℤ) (x₂ : ℚ) (k : ℤ),
        xlo z ≤ x₂ ∧ x₂ ≤ xhi z ∧ (k : ℚ) + 1 / 3 ≤ f x₂ z ∧ f x₂ z ≤ (k : ℚ) + 2 / 3
    · rcases hhit with ⟨z, x₂, k, hlo, hhi, h1, h2⟩; have hv := hx_valid z x₂ hlo hhi
      exact colorable_three_of_top_one_S y r a' b x₂ (((z : ℚ) - a' * x₂) / b)
        hv.1 hv.2 ⟨k, h1, h2⟩ ⟨z, by field_simp; ring⟩
    · exfalso
      have hno (z : ℤ) (x₂ : ℚ) (hlo : xlo z ≤ x₂) (hhi : x₂ ≤ xhi z) (k : ℤ) :
          ¬ ((k : ℚ) + 1 / 3 ≤ f x₂ z ∧ f x₂ z ≤ (k : ℚ) + 2 / 3) :=
        fun hk ↦ hhit ⟨z, x₂, k, hlo, hhi, hk.1, hk.2⟩
      have hcd0 := ceil_div_le (b + a') 3 (by omega)
      have hfl0 := floor_div_le (2 * b + 2 * a') 3 (by omega)
      have hxlo_le_xhi (z : ℤ) (hz1 : zlo ≤ z) (hz2 : z ≤ zhi) : xlo z ≤ xhi z := by
        have hz1Q : (b : ℚ) + a' ≤ 3 * z := (by exact_mod_cast (by omega : b + a' ≤ 3 * z))
        have hz2Q : 3 * (z : ℚ) ≤ 2 * b + 2 * a' :=
          (by exact_mod_cast (by omega : 3 * z ≤ 2 * b + 2 * a'))
        exact max_le (le_min (by norm_num) ((le_div_iff₀ (by positivity)).mpr (by linarith)))
          (le_min ((div_le_iff₀ (by positivity)).mpr (by linarith))
            (div_le_div_of_nonneg_right (by linarith) (by positivity)))
      let kz : ℤ → ℤ := fun z ↦ Int.floor (f (xlo z) z + 1 / 3)
      have hslice_open (z : ℤ) (x₂ : ℚ) (hz1 : zlo ≤ z) (hz2 : z ≤ zhi) :
          xlo z ≤ x₂ → x₂ ≤ xhi z →
          (kz z : ℚ) - 1 / 3 < f x₂ z ∧ f x₂ z < (kz z : ℚ) + 1 / 3 :=
        affine_open_third (c := (y : ℚ) - r * a' / b)
          (fun u v ↦ by dsimp [f]; field_simp; ring) (hxlo_le_xhi z hz1 hz2)
          (fun w hw1 hw2 ↦ hno z w hw1 hw2) x₂
      have hkz_step (z : ℤ) (hz1 : zlo ≤ z) (hz2 : z < zhi) : kz (z + 1) = kz z := by
        have hz1Q : (b : ℚ) + a' ≤ 3 * z := (by exact_mod_cast (by omega : b + a' ≤ 3 * z))
        have hz2Q : 3 * ((z + 1 : ℤ) : ℚ) ≤ 2 * b + 2 * a' :=
          (by exact_mod_cast (by omega : 3 * (z + 1) ≤ 2 * b + 2 * a'))
        have hov : xlo (z + 1) ≤ xhi z := max_le
          (le_min (by norm_num) ((le_div_iff₀ (by positivity)).mpr (by linarith)))
          (le_min ((div_le_iff₀ (by positivity)).mpr (by linarith))
            (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)))
        have hx1 : xlo z ≤ xlo (z + 1) :=
          max_le_max_left _ (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity))
        have hstep : |f (xlo (z + 1)) (z + 1) - f (xlo (z + 1)) z| ≤ 1 / 3 := by
          have hval : f (xlo (z + 1)) (z + 1) - f (xlo (z + 1)) z = (r : ℚ) / b := by
            dsimp [f]; push_cast; ring
          have hrQ : 3 * |(r : ℚ)| ≤ b := (by exact_mod_cast h3r)
          rw [hval, abs_div, abs_of_pos hbQ]; exact (div_le_iff₀ hbQ).mpr (by linarith)
        exact open_third_step (hslice_open z (xlo (z + 1)) hz1 (by omega) hx1 hov)
          (hslice_open (z + 1) (xlo (z + 1)) (by omega) hz2 le_rfl
            (hxlo_le_xhi (z + 1) (by omega) hz2)) hstep
      have hkz_const (z : ℤ) (hz1 : zlo ≤ z) (hz2 : z ≤ zhi) : kz z = kz zlo := by
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z - zlo)
        have hind : ∀ k : ℕ, (k : ℤ) ≤ zhi - zlo → kz (zlo + k) = kz zlo := fun k ↦ by
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk; rw [Nat.cast_succ, ← add_assoc]
            exact (hkz_step _ (by omega) (by omega)).trans (ih (by omega))
        rw [show z = zlo + n by omega]; exact hind n (by omega)
      have hspan_lt (z₁ z₂ : ℤ) (x₁ x₂ : ℚ) (hz1a : zlo ≤ z₁) (hz1b : z₁ ≤ zhi)
          (hz2a : zlo ≤ z₂) (hz2b : z₂ ≤ zhi) (hx1a : xlo z₁ ≤ x₁) (hx1b : x₁ ≤ xhi z₁)
          (hx2a : xlo z₂ ≤ x₂) (hx2b : x₂ ≤ xhi z₂) : |f x₁ z₁ - f x₂ z₂| < 2 / 3 := by
        have ho1 := hslice_open z₁ x₁ hz1a hz1b hx1a hx1b
        have ho2 := hslice_open z₂ x₂ hz2a hz2b hx2a hx2b
        rw [hkz_const z₁ hz1a hz1b] at ho1; rw [hkz_const z₂ hz2a hz2b] at ho2
        rw [abs_lt]; constructor <;> linarith
      have hclo (c₂ : ℤ) (hc₂ : c₂ = 1 ∨ c₂ = 2) : ∃ z : ℤ, zlo ≤ z ∧ z ≤ zhi ∧
          xlo z ≤ (c₂ : ℚ) / 3 ∧ (c₂ : ℚ) / 3 ≤ xhi z ∧
          ((z : ℚ) - a' * ((c₂ : ℚ) / 3)) / b ≤ 1 / 3 + 2 / (3 * b) := by
        set z := (c₂ * a' + b + 2) / 3; have hcd := ceil_div_le (c₂ * a' + b) 3 (by omega)
        have hzQ1 : (c₂ : ℚ) * a' + b ≤ 3 * z :=
          (by exact_mod_cast (by omega : c₂ * a' + b ≤ 3 * z))
        have hzQ2 : 3 * (z : ℚ) ≤ c₂ * a' + b + 2 :=
          (by exact_mod_cast (by omega : 3 * z ≤ c₂ * a' + b + 2))
        have hcQ : (1 : ℚ) ≤ c₂ ∧ (c₂ : ℚ) ≤ 2 := by rcases hc₂ with rfl | rfl <;> norm_num
        refine ⟨z, by rcases hc₂ with rfl | rfl <;> omega, by rcases hc₂ with rfl | rfl <;> omega,
          max_le (by linarith) ((div_le_iff₀ (by positivity)).mpr (by linarith)),
          le_min (by linarith) ((le_div_iff₀ (by positivity)).mpr (by linarith)),
          (div_le_iff₀ hbQ).mpr ?_⟩
        calc (z : ℚ) - a' * (c₂ / 3) ≤ (c₂ * a' + b + 2) / 3 - a' * (c₂ / 3) := by linarith
          _ = (1 / 3 + 2 / (3 * b)) * b := by field_simp; ring
      have hchi (c₂ : ℤ) (hc₂ : c₂ = 1 ∨ c₂ = 2) : ∃ z : ℤ, zlo ≤ z ∧ z ≤ zhi ∧
          xlo z ≤ (c₂ : ℚ) / 3 ∧ (c₂ : ℚ) / 3 ≤ xhi z ∧
          2 / 3 - 2 / (3 * b) ≤ ((z : ℚ) - a' * ((c₂ : ℚ) / 3)) / b := by
        set z := (c₂ * a' + 2 * b) / 3; have hfl := floor_div_le (c₂ * a' + 2 * b) 3 (by omega)
        have hzQ1 : (c₂ : ℚ) * a' + 2 * b - 2 ≤ 3 * z :=
          (by exact_mod_cast (by omega : c₂ * a' + 2 * b - 2 ≤ 3 * z))
        have hzQ2 : 3 * (z : ℚ) ≤ c₂ * a' + 2 * b :=
          (by exact_mod_cast (by omega : 3 * z ≤ c₂ * a' + 2 * b))
        have hcQ : (1 : ℚ) ≤ c₂ ∧ (c₂ : ℚ) ≤ 2 := by rcases hc₂ with rfl | rfl <;> norm_num
        refine ⟨z, by rcases hc₂ with rfl | rfl <;> omega, by rcases hc₂ with rfl | rfl <;> omega,
          max_le (by linarith) ((div_le_iff₀ (by positivity)).mpr (by linarith)),
          le_min (by linarith) ((le_div_iff₀ (by positivity)).mpr (by linarith)),
          (le_div_iff₀ hbQ).mpr ?_⟩
        calc (2 / 3 - 2 / (3 * b)) * b = (2 * (b : ℚ) - 2) / 3 := by field_simp
          _ ≤ (z : ℚ) - a' * (c₂ / 3) := by linarith
      obtain ⟨z1, hz1a, hz1b, hx1a, hx1b, hx3_1b⟩ := hclo 1 (Or.inl rfl)
      obtain ⟨z2, hz2a, hz2b, hx2a, hx2b, hx3_2b⟩ := hchi 1 (Or.inl rfl)
      obtain ⟨z3, hz3a, hz3b, hx3a, hx3b, hx3_3a⟩ := hclo 2 (Or.inr rfl)
      obtain ⟨z4, hz4a, hz4b, hx4a, hx4b, hx3_4a⟩ := hchi 2 (Or.inr rfl)
      push_cast at hx1a hx1b hx2a hx2b hx3a hx3b hx4a hx4b hx3_1b hx3_2b hx3_3a hx3_4a
      have h24 : 2 / (3 * (b : ℚ)) + 2 / (3 * b) = 4 / (3 * b) := (by ring)
      have h4b : 4 / (3 * (b : ℚ)) ≤ 2 / 27 :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      have hgap : (2 : ℚ) / 3 < |(y : ℚ)| / 3 + |(r : ℚ)| * (1 / 3 - 4 / (3 * b)) := by
        have hsumQ : (3 : ℚ) ≤ |(y : ℚ)| + |(r : ℚ)| := (by exact_mod_cast h3')
        nlinarith only [hsumQ, h4b, abs_nonneg (y : ℚ), abs_nonneg (r : ℚ)]
      have hfail (zA zB : ℤ) (sR dx3 : ℚ) (hsR : |sR| = |(r : ℚ)|)
          (hzA1 : zlo ≤ zA) (hzA2 : zA ≤ zhi) (hzB1 : zlo ≤ zB) (hzB2 : zB ≤ zhi)
          (hxA1 : xlo zA ≤ 2 / 3) (hxA2 : 2 / 3 ≤ xhi zA)
          (hxB1 : xlo zB ≤ 1 / 3) (hxB2 : 1 / 3 ≤ xhi zB)
          (hdx : 1 / 3 - 4 / (3 * (b : ℚ)) ≤ dx3)
          (hdiff : f (2 / 3) zA - f (1 / 3) zB = (y : ℚ) * (1 / 3) + sR * dx3)
          (hmul : 0 ≤ ((y : ℚ) * (1 / 3)) * (sR * dx3)) : False := by
        have hlt := hspan_lt zA zB (2 / 3) (1 / 3) hzA1 hzA2 hzB1 hzB2 hxA1 hxA2 hxB1 hxB2
        rw [hdiff, abs_add_eq_of_mul_nonneg hmul, abs_mul, abs_mul, hsR,
          abs_of_pos (by norm_num : (0 : ℚ) < 1 / 3),
          abs_of_nonneg (by linarith : 0 ≤ dx3)] at hlt
        nlinarith only [hlt, hgap, hdx, abs_nonneg (r : ℚ)]
      by_cases hsign : 0 ≤ y * r
      · set dx3 : ℚ := (((z4 : ℚ) - a' * (2 / 3)) / b) - (((z1 : ℚ) - a' * (1 / 3)) / b)
        have hdx : 1 / 3 - 4 / (3 * (b : ℚ)) ≤ dx3 := by dsimp [dx3]; linarith [h24]
        have hmul : 0 ≤ ((y : ℚ) * (1 / 3)) * ((r : ℚ) * dx3) := by
          have : 0 ≤ (y : ℚ) * r := (by exact_mod_cast hsign); nlinarith only [this, h4b, hdx]
        exact hfail z4 z1 r dx3 rfl hz4a hz4b hz1a hz1b hx4a hx4b hx1a hx1b hdx
          (by dsimp [f, dx3]; ring) hmul
      · set dx3 : ℚ := (((z2 : ℚ) - a' * (1 / 3)) / b) - (((z3 : ℚ) - a' * (2 / 3)) / b)
        have hdx : 1 / 3 - 4 / (3 * (b : ℚ)) ≤ dx3 := by dsimp [dx3]; linarith [h24]
        have hmul : 0 ≤ ((y : ℚ) * (1 / 3)) * (-(r : ℚ) * dx3) := by
          have : (y : ℚ) * r ≤ 0 := (by exact_mod_cast (by omega : y * r ≤ 0))
          nlinarith only [this, h4b, hdx]
        exact hfail z3 z2 (-r) dx3 (abs_neg _) hz3a hz3b hz2a hz2b hx3a hx3b hx2a hx2b hdx
          (by dsimp [f, dx3]; ring) hmul
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, abs_zero] at ha2; omega
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · exact colorable_three_neg_row1 (solve_pos (-y2p) (-a)
      (by rw [abs_of_neg ha_neg] at ha2; exact ha2)
      (by rw [abs_of_neg ha_neg] at hab; exact hab) (by simpa [abs_neg] using h3sum))
  · exact solve_pos y2p a (by rw [abs_of_pos ha_pos] at ha2; exact ha2)
      (by rw [abs_of_pos ha_pos] at hab; exact hab) h3sum

private theorem step5_pocket (y2p r a b : ℤ) (hb24 : 24 ≤ b) (h3r : b < 3 * |r|)
    (hs2 : 2 ≤ b - 2 * |r|) :
    (sacgGraph (Matrix.of ![![1, 0], ![y2p, a], ![r, b]])).Colorable 3 := by
  set s : ℤ := b - 2 * |r|; obtain ⟨ε, hε, hr_eq⟩ := signed_abs_decomp r
  have h2r_eq : 2 * r = ε * (b - s) := by rw [hr_eq]; dsimp [s]; ring
  set z_lo : ℤ := (2 * b + 3 * a + 5) / 6; set z_hi : ℤ := (4 * b + 3 * a) / 6
  have hcd := ceil_div_le (2 * b + 3 * a) 6 (by omega)
  have hfl := floor_div_le (4 * b + 3 * a) 6 (by omega)
  set k : ℤ := (z_hi - z_lo - 1) / 2
  have hflk := floor_div_le (z_hi - z_lo - 1) 2 (by omega); have hk3 : 3 ≤ k := (by omega)
  have h3ks : b ≤ 3 * (2 * k - 1) * s := by
    by_cases hb28 : 28 ≤ b
    · have : 2 * b - 28 ≤ 6 * (2 * k - 1) := (by omega); nlinarith only [hb28, hs2, this]
    · have : 30 ≤ 6 * (2 * k - 1) := (by omega); nlinarith only [hb24, hb28, hs2, this]
  have hbQ : (0 : ℚ) < b := (by exact_mod_cast (by omega : 0 < b))
  let f : ℤ → ℚ := fun z ↦ (y2p : ℚ) * (1 / 2) + (r : ℚ) * ((2 * (z : ℚ) - a) / (2 * b))
  by_cases hhit : ∃ z : ℤ, z_lo ≤ z ∧ z ≤ z_hi ∧
      ∃ m : ℤ, (m : ℚ) + 1 / 3 ≤ f z ∧ f z ≤ (m : ℚ) + 2 / 3
  · rcases hhit with ⟨z, hz1, hz2, m, hm1, hm2⟩
    have hx3 := third_of_int_bounds (2 * z - a) (2 * b) (by omega) (by omega) (by omega)
    push_cast at hx3
    exact colorable_three_of_top_one_S y2p r a b (1 / 2) ((2 * (z : ℚ) - a) / (2 * b))
      (by norm_num) hx3 ⟨m, hm1, hm2⟩ ⟨z, by field_simp; ring⟩
  · exfalso
    have hno (z : ℤ) (h1 : z_lo ≤ z) (h2 : z ≤ z_hi) (m : ℤ) :
        ¬ ((m : ℚ) + 1 / 3 ≤ f z ∧ f z ≤ (m : ℚ) + 2 / 3) :=
      fun hm ↦ hhit ⟨z, h1, h2, m, hm.1, hm.2⟩
    let W : ℤ → ℤ → ℚ := fun z₀ j ↦ f (z₀ + 2 * j) - (ε : ℚ) * j
    have h2rQ : 2 * (r : ℚ) = ε * (b - s) := (by exact_mod_cast h2r_eq)
    have hs_pos : (0 : ℚ) < s := (by exact_mod_cast (by omega : 0 < s))
    have h3sQ : 3 * (s : ℚ) < b := (by exact_mod_cast (by omega : 3 * s < b))
    have hstep_bd : (s : ℚ) / b < 1 / 3 := (div_lt_iff₀ hbQ).mpr (by linarith)
    have hprog (z₀ : ℤ) (hz1 : z_lo ≤ z₀) (hz2 : z₀ + 2 * k ≤ z_hi) :
        ∃ m : ℤ, ∀ j : ℤ, 0 ≤ j → j ≤ k →
          (m : ℚ) - 1 / 3 < W z₀ j ∧ W z₀ j < (m : ℚ) + 1 / 3 := by
      let mj : ℤ → ℤ := fun j ↦ Int.floor (W z₀ j + 1 / 3)
      have hpt (j : ℤ) (hj1 : 0 ≤ j) (hj2 : j ≤ k) :
          (mj j : ℚ) - 1 / 3 < W z₀ j ∧ W z₀ j < (mj j : ℚ) + 1 / 3 := by
        have hfl := Int.floor_le (W z₀ j + 1 / 3)
        have hlt := Int.lt_floor_add_one (W z₀ j + 1 / 3)
        constructor <;> by_contra! hle <;>
          [refine hno (z₀ + 2 * j) (by omega) (by omega) (mj j - 1 + ε * j) ⟨?_, ?_⟩;
           refine hno (z₀ + 2 * j) (by omega) (by omega) (mj j + ε * j) ⟨?_, ?_⟩] <;>
          (dsimp [W] at *; push_cast; linarith)
      refine ⟨mj 0, fun j hj1 hj2 ↦ ?_⟩
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hj1; subst hn
      have hconst : ∀ n : ℕ, (n : ℤ) ≤ k → mj n = mj 0 := fun n hn_le ↦ by
        induction n with
        | zero => rfl
        | succ n ih =>
          have habs : |W z₀ ((n : ℤ) + 1) - W z₀ n| ≤ 1 / 3 := by
            have hW : W z₀ ((n : ℤ) + 1) - W z₀ n = -(ε : ℚ) * (s : ℚ) / b := by
              have hfz : f (z₀ + 2 * (n : ℤ) + 2) - f (z₀ + 2 * n) = (2 * (r : ℚ)) / b := by
                dsimp [f]; push_cast; field_simp; ring
              have h2n : z₀ + 2 * ((n : ℤ) + 1) = z₀ + 2 * n + 2 := (by ring)
              calc W z₀ ((n : ℤ) + 1) - W z₀ n
                  = (f (z₀ + 2 * (n : ℤ) + 2) - f (z₀ + 2 * n)) - ε := by
                      dsimp [W]; rw [h2n]; push_cast; ring
                _ = -(ε : ℚ) * (s : ℚ) / b := by rw [hfz, h2rQ]; field_simp; ring
            rw [hW]; rcases hε with h1 | h1 <;> rw [h1] <;>
              simpa [abs_div, abs_of_pos hbQ, abs_of_pos hs_pos] using hstep_bd.le
          rw [Nat.cast_succ]
          exact (open_third_step (hpt n (by omega) (by omega))
            (hpt ((n : ℤ) + 1) (by omega) (by simpa [Nat.cast_succ] using hn_le)) habs).trans
            (ih (by omega))
      rw [← hconst n hj2]; exact hpt n hj1 hj2
    obtain ⟨m, hm⟩ := hprog z_lo le_rfl (by omega)
    obtain ⟨n, hn⟩ := hprog (z_lo + 1) (by omega) (by omega)
    have hu_span : W z_lo k - W z_lo 0 = -(ε : ℚ) * (k : ℚ) * (s : ℚ) / b := by
      have : W z_lo k - W z_lo 0 = (2 * (r : ℚ)) * k / b - ε * k := by
        dsimp [W, f]; push_cast; field_simp; ring
      rw [this, h2rQ]; field_simp; ring
    have hvu (j : ℤ) : W (z_lo + 1) j - W z_lo j = (ε : ℚ) * (1 / 2 - (s : ℚ) / (2 * b)) := by
      have : W (z_lo + 1) j - W z_lo j = (2 * (r : ℚ)) / (2 * b) := by
        dsimp [W, f]; push_cast; field_simp; ring
      rw [this, h2rQ]; field_simp
    have hm0 := hm 0 le_rfl (by omega); have hmk := hm k (by omega) le_rfl
    have hn0 := hn 0 le_rfl (by omega); have hnk := hn k (by omega) le_rfl
    have hvu0 := hvu 0; have hvuk := hvu k
    have hdelta_bd : (s : ℚ) / (2 * b) < 1 / 6 := by
      rw [show (s : ℚ) / (2 * b) = ((s : ℚ) / b) / 2 by ring]; linarith
    have hdelta_pos : (0 : ℚ) < (s : ℚ) / (2 * b) := (by positivity)
    have huk_lt : |W z_lo k - W z_lo 0| < 1 / 6 + (s : ℚ) / (2 * b) := by
      rcases hε with h1 | h1 <;> rw [h1] at hvu0 hvuk <;>
        simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hvu0 hvuk
      · have h1' : n < m + 2 := (by exact_mod_cast (by linarith : (n : ℚ) < m + 2))
        have h2' : m - 1 < n := (by exact_mod_cast (by linarith : (m : ℚ) - 1 < n))
        rcases (by omega : n = m ∨ n = m + 1) with rfl | rfl <;>
          (push_cast at hn0 hnk; rw [abs_lt]; constructor <;> linarith)
      · have h1' : n < m + 1 := (by exact_mod_cast (by linarith : (n : ℚ) < m + 1))
        have h2' : m - 2 < n := (by exact_mod_cast (by linarith : (m : ℚ) - 2 < n))
        rcases (by omega : n = m ∨ n = m - 1) with rfl | rfl <;>
          (push_cast at hn0 hnk; rw [abs_lt]; constructor <;> linarith)
    have hk_eq : |W z_lo k - W z_lo 0| = (k : ℚ) * (s : ℚ) / b := by
      rw [hu_span]; rcases hε with h1 | h1 <;> rw [h1] <;>
        simp [abs_div, abs_mul, abs_of_pos hbQ, abs_of_pos hs_pos,
          abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ k) : (0 : ℚ) ≤ k)]
    rw [hk_eq, div_lt_iff₀ hbQ] at huk_lt
    have h6ksQ : 6 * (k : ℚ) * s < b + 3 * s := by
      have heq : (1 / 6 + (s : ℚ) / (2 * b)) * b * 6 = b + 3 * s := (by field_simp; ring); linarith
    have h6ksZ : 6 * k * s < b + 3 * s := (by exact_mod_cast h6ksQ)
    linarith [h3ks, show 3 * (2 * k - 1) * s = 6 * k * s - 3 * s by ring]

private def hasMod6RatSol (a b ymod r : ℤ) : Bool :=
  ([3, 2, 4] : List ℤ).any fun c₂ ↦
    let lo : ℤ := (2 * b + a * c₂ + 5) / 6; let hi : ℤ := (4 * b + a * c₂) / 6
    (List.range (Int.toNat (hi - lo + 1))).any fun t ↦
      let v : ℤ := (ymod * c₂ * b + r * (6 * (lo + (t : ℤ)) - a * c₂)) % (6 * b)
      2 * b ≤ v && v ≤ 4 * b

private theorem hasMod6RatSol_def (a b ymod r : ℤ) :
    hasMod6RatSol a b ymod r =
      ([3, 2, 4] : List ℤ).any fun c₂ ↦
        let lo : ℤ := (2 * b + a * c₂ + 5) / 6; let hi : ℤ := (4 * b + a * c₂) / 6
        (List.range (Int.toNat (hi - lo + 1))).any fun t ↦
          let v : ℤ := (ymod * c₂ * b + r * (6 * (lo + (t : ℤ)) - a * c₂)) % (6 * b)
          2 * b ≤ v && v ≤ 4 * b := rfl

private theorem colorable_three_of_hasMod6RatSol (y2p r a b : ℤ) (hb : 1 ≤ b)
    (hsol : hasMod6RatSol a b (y2p % 6) r = true) :
    (sacgGraph (Matrix.of ![![1, 0], ![y2p, a], ![r, b]])).Colorable 3 := by
  rw [hasMod6RatSol_def, List.any_eq_true] at hsol
  rcases hsol with ⟨c₂, hc₂_mem, ht_any⟩; rw [List.any_eq_true] at ht_any
  rcases ht_any with ⟨t, ht_mem, hv_ok⟩; rw [List.mem_range] at ht_mem
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv_ok
  set lo : ℤ := (2 * b + a * c₂ + 5) / 6; set hi : ℤ := (4 * b + a * c₂) / 6
  set z₂ : ℤ := lo + (t : ℤ)
  set N : ℤ := (y2p % 6) * c₂ * b + r * (6 * z₂ - a * c₂); set v : ℤ := N % (6 * b)
  have hcd := ceil_div_le (2 * b + a * c₂) 6 (by omega)
  have hfl := floor_div_le (4 * b + a * c₂) 6 (by omega)
  have hc2_bd : (2 : ℤ) ≤ c₂ ∧ c₂ ≤ 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₂_mem
    rcases hc₂_mem with rfl | rfl | rfl <;> omega
  have hbQ : (0 : ℚ) < b := (by exact_mod_cast (by omega : 0 < b))
  have hx1_raw := third_of_int_bounds v (6 * b) (by omega) (by linarith [hv_ok.1])
    (by linarith [hv_ok.2])
  have hx3 := third_of_int_bounds (6 * z₂ - a * c₂) (6 * b) (by omega) (by omega) (by omega)
  have hc2Q : (2 : ℚ) ≤ c₂ ∧ (c₂ : ℚ) ≤ 4 :=
    ⟨by exact_mod_cast hc2_bd.1, by exact_mod_cast hc2_bd.2⟩
  push_cast at hx1_raw hx3; set q₆ : ℤ := y2p / 6; set qN : ℤ := N / (6 * b)
  refine colorable_three_of_top_one_rat y2p r a b (1 - (v : ℚ) / (6 * b))
    ((c₂ : ℚ) / 6) ((6 * (z₂ : ℚ) - a * c₂) / (6 * b))
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hx3
    ⟨1 + q₆ * c₂ + qN, ?_⟩ ⟨z₂, by field_simp; ring⟩
  have hyQ : (y2p : ℚ) = 6 * q₆ + (y2p % 6 : ℤ) :=
    (by exact_mod_cast (Int.mul_ediv_add_emod y2p 6).symm)
  have hNQ : (N : ℚ) = (y2p % 6 : ℤ) * c₂ * b + r * (6 * z₂ - a * c₂) := (by exact_mod_cast rfl)
  have hNdivQ : (N : ℚ) = 6 * b * qN + v :=
    (by exact_mod_cast (Int.mul_ediv_add_emod N (6 * b)).symm)
  calc 1 - (v : ℚ) / (6 * b) + y2p * (c₂ / 6) + r * ((6 * z₂ - a * c₂) / (6 * b))
      = 1 + q₆ * c₂ + (N - v) / (6 * b) := by rw [hyQ, hNQ]; field_simp; ring
    _ = ((1 + q₆ * c₂ + qN : ℤ) : ℚ) := by rw [hNdivQ]; push_cast; field_simp; ring

private def checkSmallB (loB countB : ℕ) : Bool :=
  (List.range countB).all fun db ↦
    let b : ℤ := (loB : ℤ) + (db : ℤ)
    (List.range (Int.toNat ((2 * b - 1) / 3))).all fun ia ↦
      let a : ℤ := b - 3 * ((ia : ℤ) + 1)
      if decide (2 ≤ |a| ∧ |a| < b) then
        (List.range (Int.toNat (b + 1))).all fun ir ↦
          let r : ℤ := (ir : ℤ) - b / 2
          if decide (-b ≤ 2 * r ∧ 2 * r ≤ b ∧ 1 ≤ |r| ∧
              (6 ≤ b → 2 * |r| ≠ b) ∧ (9 ≤ b → b - 2 * |r| ≠ 1) ∧
              (18 ≤ b → b < 3 * |r|)) then
            let ky_lo : ℤ := ((a * r - 3 * b) / b - 1 - r) / 3 - 1
            let ky_hi : ℤ := ((a * r + 3 * b) / b + 1 - r) / 3 + 1
            (List.range (Int.toNat (ky_hi - ky_lo + 1))).all fun ik ↦
              let y2p : ℤ := r + 3 * (ky_lo + (ik : ℤ)); let D : ℤ := a * r - b * y2p
              if decide (0 < |D| ∧ |D| < 3 * b ∧ 3 ≤ |y2p| + |r|) then
                hasMod6RatSol a b (y2p % 6) r
              else true
          else true
      else true

private theorem checkSmallB_4_11 : checkSmallB 4 8 = true := by decide
private theorem checkSmallB_12_17 : checkSmallB 12 6 = true := by decide
private theorem checkSmallB_18_23 : checkSmallB 18 6 = true := by decide

private theorem checkSmallB_sound {loB countB : ℕ} (hchk : checkSmallB loB countB = true)
    {y2p r a b : ℤ} (hlo : (loB : ℤ) ≤ b) (hhi : b < (loB + countB : ℤ))
    (ha2 : 2 ≤ |a|) (hab : |a| < b) (hmod : a ≡ b [ZMOD 3])
    (hr1 : -b ≤ 2 * r) (hr2 : 2 * r ≤ b) (hr_ne : 1 ≤ |r|)
    (hr_half : 6 ≤ b → 2 * |r| ≠ b) (hr_s1 : 9 ≤ b → b - 2 * |r| ≠ 1)
    (hr_3 : 18 ≤ b → b < 3 * |r|) (hymod : y2p ≡ r [ZMOD 3])
    (hD_pos : 0 < |a * r - b * y2p|) (hD_hi : |a * r - b * y2p| < 3 * b)
    (h3 : 3 ≤ |y2p| + |r|) :
    hasMod6RatSol a b (y2p % 6) r = true := by
  dsimp [checkSmallB] at hchk; rw [List.all_eq_true] at hchk
  have h1 := hchk (b - loB).toNat (List.mem_range.mpr (by omega))
  have hb_eq : (loB : ℤ) + ((b - (loB : ℤ)).toNat : ℤ) = b := (by omega)
  simp only [hb_eq, List.all_eq_true] at h1
  obtain ⟨ka, hka⟩ := Int.modEq_iff_dvd.mp hmod
  have hfl_ka := floor_div_le (2 * b - 1) 3 (by omega)
  have hka_bd : 1 ≤ ka ∧ ka ≤ (2 * b - 1) / 3 := by
    have := abs_lt.mp hab; exact ⟨by omega, by omega⟩
  have h2 := h1 (ka - 1).toNat (List.mem_range.mpr (by omega))
  have ha_eq : b - 3 * (((ka - 1).toNat : ℤ) + 1) = a := (by omega)
  have hca : decide (2 ≤ |a| ∧ |a| < b) = true := decide_eq_true ⟨ha2, hab⟩
  rw [ha_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hca h), List.all_eq_true] at h2
  have h3' := h2 (r + b / 2).toNat (List.mem_range.mpr (by omega))
  have hr_eq : ((r + b / 2).toNat : ℤ) - b / 2 = r := (by omega)
  have hcr : decide (-b ≤ 2 * r ∧ 2 * r ≤ b ∧ 1 ≤ |r| ∧
      (6 ≤ b → 2 * |r| ≠ b) ∧ (9 ≤ b → b - 2 * |r| ≠ 1) ∧ (18 ≤ b → b < 3 * |r|)) = true :=
    decide_eq_true ⟨hr1, hr2, hr_ne, hr_half, hr_s1, hr_3⟩
  rw [hr_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hcr h), List.all_eq_true] at h3'
  obtain ⟨ky, hky⟩ := Int.modEq_iff_dvd.mp hymod.symm
  set ylo : ℤ := (a * r - 3 * b) / b - 1; set yhi : ℤ := (a * r + 3 * b) / b + 1
  set ky_lo : ℤ := (ylo - r) / 3 - 1; set ky_hi : ℤ := (yhi - r) / 3 + 1
  have hb_pos : 0 < b := by have := abs_nonneg a; omega
  have hfl_lo := floor_div_le (a * r - 3 * b) b (by omega)
  have hfl_hi := floor_div_le (a * r + 3 * b) b (by omega)
  have hD_bd := abs_lt.mp hD_hi
  have hy_bd1 : ylo ≤ y2p := by
    have : (a * r - 3 * b) / b < y2p :=
      (by nlinarith only [hb_pos, show b * ((a * r - 3 * b) / b) < b * y2p by omega])
    omega
  have hy_bd2 : y2p ≤ yhi := by
    have : y2p < (a * r + 3 * b) / b + 1 :=
      (by nlinarith only [hb_pos, show b * y2p < b * ((a * r + 3 * b) / b) + b by omega])
    omega
  have hfl_kyl := floor_div_le (ylo - r) 3 (by omega)
  have hfl_kyh := floor_div_le (yhi - r) 3 (by omega)
  have h4 := h3' (ky - ky_lo).toNat (List.mem_range.mpr (by omega))
  have hy_eq : r + 3 * (ky_lo + ((ky - ky_lo).toNat : ℤ)) = y2p := (by omega)
  have hcy : decide (0 < |a * r - b * y2p| ∧ |a * r - b * y2p| < 3 * b ∧
      3 ≤ |y2p| + |r|) = true := decide_eq_true ⟨hD_pos, hD_hi, h3⟩
  rw [hy_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hcy h)] at h4; exact h4

/-- Any normalized Step 5 modified HNF matrix with $2 \le |a| < b$, $4 \le b$, $|2 r| \le b$,
$y_{2p} \equiv r \pmod 3$, and $3 \le |y_{2p}| + |r|$ generates a $3$-colorable SACG. -/
theorem step5_main (y2p r a b : ℤ) (ha2 : 2 ≤ |a|) (hab : |a| < b)
    (hb4 : 4 ≤ b) (hmod : a ≡ b [ZMOD 3]) (hr1 : -b ≤ 2 * r) (hr2 : 2 * r ≤ b)
    (hymod : y2p ≡ r [ZMOD 3]) (h3 : 3 ≤ |y2p| + |r|) :
    (sacgGraph (Matrix.of ![![1, 0], ![y2p, a], ![r, b]])).Colorable 3 := by
  by_cases hD0 : a * r - b * y2p = 0
  · exact step5_D_zero y2p r a b ha2 hab hr1 hr2 h3 hD0
  · by_cases hD_large : 3 * b ≤ |a * r - b * y2p|
    · exact step5_D_large y2p r a b ha2 hab hb4 hmod hD_large
    · have hD_pos : 0 < |a * r - b * y2p| := abs_pos.mpr hD0
      have hD_hi : |a * r - b * y2p| < 3 * b := lt_of_not_ge hD_large
      have hr_ne : 1 ≤ |r| := by
        by_contra! hr0
        have hr_eq : r = 0 := abs_eq_zero.mp (by have := abs_nonneg r; omega)
        rw [hr_eq, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by omega)] at hD_hi
        have : |y2p| < 3 := (by nlinarith only [hD_hi, hb4]); omega
      by_cases h2rb : 6 ≤ b ∧ 2 * |r| = b
      · exact step5_half_r y2p r a b h2rb.1 h2rb.2
      · by_cases hs1 : 9 ≤ b ∧ b - 2 * |r| = 1
        · exact step5_s_one y2p r a b hs1.1 hmod hymod hs1.2
        · by_cases h3r : 18 ≤ b ∧ 3 * |r| ≤ b
          · exact step5_chain y2p r a b ha2 hab h3r.1 h3r.2 h3
          · by_cases hb24 : 24 ≤ b
            · have h2r_le : 2 * |r| ≤ b := by
                rcases le_or_gt 0 r with hr | hr <;>
                  [rw [abs_of_nonneg hr]; rw [abs_of_neg hr]] <;> omega
              have hs2 : 2 ≤ b - 2 * |r| := by
                have h2ne : 2 * |r| ≠ b := fun h ↦ h2rb ⟨by omega, h⟩
                have hs1ne : b - 2 * |r| ≠ 1 := fun h ↦ hs1 ⟨by omega, h⟩
                omega
              exact step5_pocket y2p r a b hb24 (lt_of_not_ge fun h ↦ h3r ⟨by omega, h⟩) hs2
            · have go {lo c : ℕ} (hchk : checkSmallB lo c = true) (hlo : (lo : ℤ) ≤ b)
                  (hhi : b < (lo + c : ℤ)) :=
                checkSmallB_sound hchk hlo hhi ha2 hab hmod hr1 hr2 hr_ne
                  (fun h6 h ↦ h2rb ⟨h6, h⟩) (fun h9 h ↦ hs1 ⟨h9, h⟩)
                  (fun h18 ↦ lt_of_not_ge fun h ↦ h3r ⟨h18, h⟩) hymod hD_pos hD_hi h3
              refine colorable_three_of_hasMod6RatSol y2p r a b (by omega) ?_
              rcases (by omega : b < 12 ∨ (12 ≤ b ∧ b < 18) ∨ (18 ≤ b ∧ b < 24)) with
                  hb12 | ⟨hb12, hb18⟩ | ⟨hb18, hb24'⟩
              · exact go checkSmallB_4_11 (by omega) (by omega)
              · exact go checkSmallB_12_17 (by omega) (by omega)
              · exact go checkSmallB_18_23 (by omega) (by omega)

/-! ### Main Theorems: Modified HNF ($y_{11} = 1$), Theorem 4.6, and Lemma 4.7 -/

end Papers.arxiv_2511_10813
