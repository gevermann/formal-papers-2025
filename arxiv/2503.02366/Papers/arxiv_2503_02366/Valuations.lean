module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. S. Gireesh, HemanthKumar B, "On
   $7^k$-regular partitions modulo powers of $7$", arXiv:2503.02366,
   https://arxiv.org/abs/2503.02366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02366.Defs

/-!
# $7$-Adic Valuation Bounds and Power-Series Divisibility (`arXiv:2503.02366`)

Lower bounds on the $7$-adic valuation `pi7` for Garvan's coefficient sequences `garvanX`,
`coeffYOdd`, and `coeffYEven`, together with exact divisibility corollaries, the Chowla
counterexample valuation on `garvanX 3 1`, and coefficient extraction helpers for `ℤ⟦X⟧`.

## Main declarations

* **Additional matrix valuation bound**: `garvanM_pi7_four_add_one_ge`.
* **Valuations of Garvan's vectors `garvanX`**: `pi7_garvanX_one_one`, `pi7_garvanX_one_two`,
  `pi7_garvanX_odd`, `pi7_garvanX_even`, `pi7_garvanX_two_mul_sub_one`,
  `pow_dvd_garvanX_two_mul_sub_one`, `pow_dvd_garvanX_even`, `pow_dvd_garvanX_odd`.
* **Valuations of `coeffYOdd` and `coeffYEven`**: `pi7_coeffYOdd_odd`, `pi7_coeffYOdd_even`,
  `pow_dvd_coeffYOdd_odd`, `pow_dvd_coeffYOdd_even`, `pi7_coeffYEven`, `pow_dvd_coeffYEven`.
* **Exact Chowla counterexample valuation**: `garvanX_two_one`, `pi7_garvanX_two_one`,
  `garvanX_three_one_mod`, `not_pow_dvd_garvanX_three_one`, `pi7_garvanX_three_one`.
* **Power-series divisibility extraction**: `pow_dvd_coeff_of_eq_sum_pow_dvd`,
  `pow_dvd_nat_of_intCast_dvd`.

## Source correspondence

* `main.tex`:
  - Section 1 (`\label{intro}`, line 69): Chowla's observation on $p(243) \not\equiv 0 \pmod{7^3}$
    via `garvanX 3 1` (`garvanX_three_one_mod`, `not_pow_dvd_garvanX_three_one`).
  - Section 4 (`\label{pi1}`--`\label{pi11}`, lines 333--342): `pi7_garvanX_one_one`,
    `pi7_garvanX_one_two`, `pi7_garvanX_odd`, `pi7_garvanX_even`, `pi7_garvanX_two_mul_sub_one`.
  - Section 4 (`\label{pi4}`--`\label{pi5}`, lines 343--380): `pi7_coeffYOdd_odd`,
    `pi7_coeffYOdd_even`.
  - Section 4 (`\label{pi6}`, lines 381--401): `pi7_coeffYEven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_02366

open PowerSeries

/-! ### 1. Auxiliary `pi7` Helpers and Additional Matrix Bound -/

private lemma le_pi7_mul_of_le_add {c a b : ℕ} {x y : ℤ} (hle : c ≤ a + b)
    (hx : (a : WithTop ℕ) ≤ pi7 x) (hy : (b : WithTop ℕ) ≤ pi7 y) :
    (c : WithTop ℕ) ≤ pi7 (x * y) := by
  have hc : (c : WithTop ℕ) ≤ ((a + b : ℕ) : WithTop ℕ) := Nat.cast_le.mpr hle
  rw [Nat.cast_add] at hc
  exact hc.trans (by rw [pi7_mul]; exact add_le_add hx hy)

private lemma pi7_eq_of_dvd_of_not_dvd {n : ℤ} {k : ℕ} (hd : (7 : ℤ) ^ k ∣ n)
    (hnd : ¬ (7 : ℤ) ^ (k + 1) ∣ n) : pi7 n = k := by
  have hle : (k : WithTop ℕ) ≤ pi7 n := le_pi7_iff_pow_dvd.mpr hd
  have hnot : ¬ ((k + 1 : ℕ) : WithTop ℕ) ≤ pi7 n := by
    rw [le_pi7_iff_pow_dvd]
    exact hnd
  have hne : pi7 n ≠ ⊤ := fun htop ↦ hnot (by rw [htop]; exact le_top)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hm] at hle hnot
  have hle' : k ≤ m := WithTop.coe_le_coe.mp (by simpa using hle)
  have hnot' : ¬ k + 1 ≤ m := fun h ↦ hnot (by simpa using WithTop.coe_le_coe.mpr h)
  have hmk : m = k := by omega
  simpa [hmk] using hm.symm

private lemma div_four_add_ge_garvanX_odd {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (7 * j - 4) / 4 ≤ (7 * i - 6) / 4 + (7 * j - i - 3) / 4 := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp [show 7 * j - 1 - 3 = 7 * j - 4 by omega]
  · have h1 := Nat.div_add_mod (7 * i - 6) 4
    have hr1 := Nat.mod_lt (7 * i - 6) (by omega : 0 < 4)
    have h2 := Nat.div_add_mod (7 * j - i - 3) 4
    have hr2 := Nat.mod_lt (7 * j - i - 3) (by omega : 0 < 4)
    have h0 := Nat.div_add_mod (7 * j - 4) 4
    have hr0 := Nat.mod_lt (7 * j - 4) (by omega : 0 < 4)
    omega

private lemma div_four_add_ge_coeffYOdd_even {i j : ℕ} (hi : 1 ≤ i) :
    (7 * j - 7) / 4 ≤ (7 * i - 7) / 4 + (7 * j - i - 6) / 4 := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp [show 7 * j - 1 - 6 = 7 * j - 7 by omega]
  · have h1 := Nat.div_add_mod (7 * i - 7) 4
    have hr1 := Nat.mod_lt (7 * i - 7) (by omega : 0 < 4)
    have h2 := Nat.div_add_mod (7 * j - i - 6) 4
    have hr2 := Nat.mod_lt (7 * j - i - 6) (by omega : 0 < 4)
    have h0 := Nat.div_add_mod (7 * j - 7) 4
    have hr0 := Nat.mod_lt (7 * j - 7) (by omega : 0 < 4)
    omega

private lemma div_four_add_ge_coeffYOdd_odd {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    1 + (7 * j - 7) / 4 ≤ (7 * i - 7) / 4 + (7 * j - i - 2) / 4 := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · have h0 := Nat.div_add_mod (7 * j - 7) 4
    have hr0 := Nat.mod_lt (7 * j - 7) (by omega : 0 < 4)
    have h2 := Nat.div_add_mod (7 * j - 1 - 2) 4
    have hr2 := Nat.mod_lt (7 * j - 1 - 2) (by omega : 0 < 4)
    simp only [mul_one, Nat.sub_self, Nat.zero_div, zero_add]
    omega
  · have h1 := Nat.div_add_mod (7 * i - 7) 4
    have hr1 := Nat.mod_lt (7 * i - 7) (by omega : 0 < 4)
    have h2 := Nat.div_add_mod (7 * j - i - 2) 4
    have hr2 := Nat.mod_lt (7 * j - i - 2) (by omega : 0 < 4)
    have h0 := Nat.div_add_mod (7 * j - 7) 4
    have hr0 := Nat.mod_lt (7 * j - 7) (by omega : 0 < 4)
    omega

private lemma div_four_add_ge_coeffYEven {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    1 + (7 * j - 7) / 4 ≤ (7 * i - 7) / 4 + (7 * j - i - 1) / 4 := by
  have h1 := Nat.div_add_mod (7 * i - 7) 4
  have hr1 := Nat.mod_lt (7 * i - 7) (by omega : 0 < 4)
  have h2 := Nat.div_add_mod (7 * j - i - 1) 4
  have hr2 := Nat.mod_lt (7 * j - i - 1) (by omega : 0 < 4)
  have h0 := Nat.div_add_mod (7 * j - 7) 4
  have hr0 := Nat.mod_lt (7 * j - 7) (by omega : 0 < 4)
  omega

/-- Specialization of `garvanM_pi7_ge` to `(4 * i + 1, i + j)`. -/
theorem garvanM_pi7_four_add_one_ge {i j : ℕ} :
    (((7 * j - i - 3) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanM (4 * i + 1) (i + j)) := by
  have h := garvanM_pi7_ge (4 * i + 1) (i + j)
  rwa [show 7 * (i + j) - 2 * (4 * i + 1) - 1 = 7 * j - i - 3 by omega] at h

/-! ### 2. $7$-Adic Valuations of `garvanX` -/

/-- Exact $7$-adic valuation `pi7 (garvanX 1 1) = 1`. -/
theorem pi7_garvanX_one_one : pi7 (garvanX 1 1) = 1 := by
  rw [garvanX_one_one, pi7_seven]

/-- Exact $7$-adic valuation `pi7 (garvanX 1 2) = 2`. -/
theorem pi7_garvanX_one_two : pi7 (garvanX 1 2) = 2 := by
  rw [garvanX_one_two, pi7_seven_pow]
  rfl

private theorem garvanX_two_eq {j : ℕ} (hj : 1 ≤ j) :
    garvanX 2 j = 7 * garvanM 4 (1 + j) + 49 * garvanM 8 (2 + j) := by
  rw [garvanX_succ_of_odd_eq_sum (k := 1) (i := j) (le_refl 1) odd_one hj]
  have hsub : Finset.Icc 1 (7 * j) = insert 1 (insert 2 (Finset.Icc 3 (7 * j))) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hrest : ∑ r ∈ Finset.Icc 3 (7 * j), garvanX 1 r * garvanM (4 * r) (r + j) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [garvanX_one_of_three_le (Finset.mem_Icc.mp hr).1, zero_mul]
  rw [hrest, add_zero, garvanX_one_one, garvanX_one_two]
  norm_num

private theorem pi7_garvanX_two {j : ℕ} (hj : 1 ≤ j) :
    ((2 + (7 * j - 6) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX 2 j) := by
  rw [garvanX_two_eq hj]
  refine (le_min ?_ ?_).trans (min_le_pi7_add _ _)
  · refine le_pi7_mul_of_le_add (a := 1) (b := (7 * j - 2) / 4) (by omega) ?_
      (garvanM_pi7_four_ge 1 j)
    rw [pi7_seven]
    rfl
  · refine le_pi7_mul_of_le_add (a := 2) (b := (7 * j - 3) / 4) (by omega) ?_
      (garvanM_pi7_four_ge 2 j)
    rw [show (49 : ℤ) = (7 : ℤ) ^ 2 by norm_num, pi7_seven_pow]

private theorem pi7_garvanX_odd_of_even {k : ℕ} (hk : 1 ≤ k)
    (heven : ∀ {j : ℕ}, 1 ≤ j →
      ((k + 1 + (7 * j - 6) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * k) j))
    {j : ℕ} (hj : 1 ≤ j) :
    ((k + 1 + (7 * j - 4) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * k + 1) j) := by
  rw [garvanX_succ_of_even_eq_sum (k := 2 * k) (i := j) (by omega) (even_two_mul k) hj]
  refine le_pi7_finset_sum _ _ _ fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  refine le_pi7_mul_of_le_add (a := k + 1 + (7 * i - 6) / 4) (b := (7 * j - i - 3) / 4)
    ?_ (heven hi1) (garvanM_pi7_four_add_one_ge (i := i) (j := j))
  have hdiv := div_four_add_ge_garvanX_odd hi1 hj
  omega

private theorem pi7_garvanX_even_succ_of_odd {k : ℕ} (hk : 1 ≤ k)
    (hodd : ∀ {j : ℕ}, 1 ≤ j →
      ((k + 1 + (7 * j - 4) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * k + 1) j))
    {j : ℕ} (hj : 1 ≤ j) :
    (((k + 1) + 1 + (7 * j - 6) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * (k + 1)) j) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    garvanX_succ_of_odd_eq_sum (k := 2 * k + 1) (i := j) (by omega) ⟨k, rfl⟩ hj]
  refine le_pi7_finset_sum _ _ _ fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  exact le_pi7_mul_of_le_add (a := k + 1 + (7 * i - 4) / 4) (b := (7 * j - i - 1) / 4)
    (by omega) (hodd hi1) (garvanM_pi7_four_ge i j)

private theorem pi7_garvanX_even_and_odd {k : ℕ} (hk : 1 ≤ k) :
    (∀ {j : ℕ}, 1 ≤ j →
      ((k + 1 + (7 * j - 6) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * k) j)) ∧
    (∀ {j : ℕ}, 1 ≤ j →
      ((k + 1 + (7 * j - 4) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * k + 1) j)) := by
  refine Nat.le_induction ?_ ?_ k hk
  · have heven1 : ∀ {j : ℕ}, 1 ≤ j →
        ((1 + 1 + (7 * j - 6) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * 1) j) :=
      fun hj ↦ by simpa using pi7_garvanX_two hj
    exact ⟨heven1, fun hj ↦ pi7_garvanX_odd_of_even (le_refl 1) heven1 hj⟩
  · intro m hm ih
    have heven' : ∀ {j : ℕ}, 1 ≤ j →
        (((m + 1) + 1 + (7 * j - 6) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * (m + 1)) j) :=
      fun hj ↦ pi7_garvanX_even_succ_of_odd hm ih.2 hj
    exact ⟨heven', fun hj ↦ pi7_garvanX_odd_of_even (by omega) heven' hj⟩

/-- Lower bound on the $7$-adic valuation of `garvanX (2 * k + 1) j` for `1 ≤ k` and `1 ≤ j`. -/
theorem pi7_garvanX_odd {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ((k + 1 + (7 * j - 4) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * k + 1) j) :=
  (pi7_garvanX_even_and_odd hk).2 hj

/-- Lower bound on the $7$-adic valuation of `garvanX (2 * k) j` for `1 ≤ k` and `1 ≤ j`. -/
theorem pi7_garvanX_even {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ((k + 1 + (7 * j - 6) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * k) j) :=
  (pi7_garvanX_even_and_odd hk).1 hj

/-- Unified lower bound on the $7$-adic valuation of `garvanX (2 * k - 1) j` for `1 ≤ k` and
`1 ≤ j`. -/
theorem pi7_garvanX_two_mul_sub_one {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ((k + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX (2 * k - 1) j) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · by_cases hj1 : j = 1
    · subst hj1
      rw [show 2 * 1 - 1 = 1 by rfl, pi7_garvanX_one_one]
      norm_num
    · by_cases hj2 : j = 2
      · subst hj2
        rw [show 2 * 1 - 1 = 1 by rfl, pi7_garvanX_one_two]
        norm_num
      · have hj3 : 3 ≤ j := by omega
        rw [show 2 * 1 - 1 = 1 by rfl, garvanX_one_of_three_le hj3, pi7_zero]
        exact le_top
  · have hodd := pi7_garvanX_odd (k := k - 1) (j := j) (by omega) hj
    rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at hodd
    have hle : ((k + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤
        ((k - 1 + 1 + (7 * j - 4) / 4 : ℕ) : WithTop ℕ) :=
      Nat.cast_le.mpr (by omega)
    exact hle.trans hodd

/-- Divisibility corollary for `garvanX (2 * k - 1) j` when `1 ≤ k` and `1 ≤ j`. -/
theorem pow_dvd_garvanX_two_mul_sub_one {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (7 : ℤ) ^ k ∣ garvanX (2 * k - 1) j := by
  rw [← le_pi7_iff_pow_dvd]
  have hle : (k : WithTop ℕ) ≤ ((k + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) :=
    Nat.cast_le.mpr (by omega)
  exact hle.trans (pi7_garvanX_two_mul_sub_one hk hj)

/-- Divisibility corollary for `garvanX (2 * k) j` when `1 ≤ k` and `1 ≤ j`. -/
theorem pow_dvd_garvanX_even {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (7 : ℤ) ^ (k + 1) ∣ garvanX (2 * k) j := by
  rw [← le_pi7_iff_pow_dvd]
  have hle : ((k + 1 : ℕ) : WithTop ℕ) ≤ ((k + 1 + (7 * j - 6) / 4 : ℕ) : WithTop ℕ) :=
    Nat.cast_le.mpr (by omega)
  exact hle.trans (pi7_garvanX_even hk hj)

/-- Divisibility corollary for `garvanX (2 * k + 1) j` when `1 ≤ k` and `1 ≤ j`. -/
theorem pow_dvd_garvanX_odd {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (7 : ℤ) ^ (k + 1) ∣ garvanX (2 * k + 1) j := by
  rw [← le_pi7_iff_pow_dvd]
  have hle : ((k + 1 : ℕ) : WithTop ℕ) ≤ ((k + 1 + (7 * j - 4) / 4 : ℕ) : WithTop ℕ) :=
    Nat.cast_le.mpr (by omega)
  exact hle.trans (pi7_garvanX_odd hk hj)

/-! ### 3. $7$-Adic Valuations of `coeffYOdd` -/

private theorem pi7_coeffYOdd_even_of_odd {k β : ℕ}
    (hodd : ∀ {j : ℕ}, 1 ≤ j →
      ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (coeffYOdd k (2 * β + 1) j))
    {j : ℕ} (hj : 1 ≤ j) :
    ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (coeffYOdd k (2 * β + 2) j) := by
  rw [show 2 * β + 2 = (2 * β + 1) + 1 by omega,
    coeffYOdd_succ_of_odd_eq_sum (k := k) (β := 2 * β + 1) (j := j) (by omega) ⟨β, rfl⟩ hj]
  refine le_pi7_finset_sum _ _ _ fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  refine le_pi7_mul_of_le_add (a := k + β + (7 * i - 7) / 4) (b := (7 * j - i - 6) / 4)
    ?_ (hodd hi1) (garvanM_pi7_four_sub_one_ge hi1 hj)
  have hdiv := div_four_add_ge_coeffYOdd_even (j := j) hi1
  omega

private theorem pi7_coeffYOdd_odd_succ_of_even {k β : ℕ}
    (heven : ∀ {j : ℕ}, 1 ≤ j →
      ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (coeffYOdd k (2 * β + 2) j))
    {j : ℕ} (hj : 1 ≤ j) :
    ((k + (β + 1) + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤
      pi7 (coeffYOdd k (2 * (β + 1) + 1) j) := by
  rw [show 2 * (β + 1) + 1 = (2 * β + 2) + 1 by omega,
    coeffYOdd_succ_of_even_eq_sum (k := k) (β := 2 * β + 2) (j := j)
      (by omega) ⟨β + 1, by omega⟩ hj]
  refine le_pi7_finset_sum _ _ _ fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  refine le_pi7_mul_of_le_add (a := k + β + (7 * i - 7) / 4) (b := (7 * j - i - 2) / 4)
    ?_ (heven hi1) (garvanM_pi7_four_sub_three_ge hi1 hj)
  have hdiv := div_four_add_ge_coeffYOdd_odd hi1 hj
  omega

private theorem pi7_coeffYOdd_odd_and_even {k β : ℕ} (hk : 1 ≤ k) :
    (∀ {j : ℕ}, 1 ≤ j →
      ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (coeffYOdd k (2 * β + 1) j)) ∧
    (∀ {j : ℕ}, 1 ≤ j →
      ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (coeffYOdd k (2 * β + 2) j)) := by
  induction β with
  | zero =>
    have hodd0 : ∀ {j : ℕ}, 1 ≤ j →
        ((k + 0 + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (coeffYOdd k (2 * 0 + 1) j) :=
      fun hj ↦ by simpa using pi7_garvanX_two_mul_sub_one hk hj
    exact ⟨hodd0, fun hj ↦ pi7_coeffYOdd_even_of_odd hodd0 hj⟩
  | succ β ih =>
    have hodd' : ∀ {j : ℕ}, 1 ≤ j →
        ((k + (β + 1) + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤
          pi7 (coeffYOdd k (2 * (β + 1) + 1) j) :=
      fun hj ↦ pi7_coeffYOdd_odd_succ_of_even ih.2 hj
    exact ⟨hodd', fun hj ↦ pi7_coeffYOdd_even_of_odd hodd' hj⟩

/-- Lower bound on the $7$-adic valuation of `coeffYOdd k (2 * β + 1) j` for `1 ≤ k` and
`1 ≤ j`. -/
theorem pi7_coeffYOdd_odd {k β j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (coeffYOdd k (2 * β + 1) j) :=
  (pi7_coeffYOdd_odd_and_even hk).1 hj

/-- Lower bound on the $7$-adic valuation of `coeffYOdd k (2 * β + 2) j` for `1 ≤ k` and
`1 ≤ j`. -/
theorem pi7_coeffYOdd_even {k β j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (coeffYOdd k (2 * β + 2) j) :=
  (pi7_coeffYOdd_odd_and_even hk).2 hj

/-- Divisibility corollary for `coeffYOdd k (2 * β + 1) j` when `1 ≤ k` and `1 ≤ j`. -/
theorem pow_dvd_coeffYOdd_odd {k β j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (7 : ℤ) ^ (k + β) ∣ coeffYOdd k (2 * β + 1) j := by
  rw [← le_pi7_iff_pow_dvd]
  have hle : ((k + β : ℕ) : WithTop ℕ) ≤ ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) :=
    Nat.cast_le.mpr (by omega)
  exact hle.trans (pi7_coeffYOdd_odd hk hj)

/-- Divisibility corollary for `coeffYOdd k (2 * β + 2) j` when `1 ≤ k` and `1 ≤ j`. -/
theorem pow_dvd_coeffYOdd_even {k β j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (7 : ℤ) ^ (k + β) ∣ coeffYOdd k (2 * β + 2) j := by
  rw [← le_pi7_iff_pow_dvd]
  have hle : ((k + β : ℕ) : WithTop ℕ) ≤ ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) :=
    Nat.cast_le.mpr (by omega)
  exact hle.trans (pi7_coeffYOdd_even hk hj)

/-! ### 4. $7$-Adic Valuations of `coeffYEven` -/

/-- Lower bound on the $7$-adic valuation of `coeffYEven k (β + 1) j` for `1 ≤ k` and
`1 ≤ j`. -/
theorem pi7_coeffYEven {k β j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) ≤ pi7 (coeffYEven k (β + 1) j) := by
  induction β generalizing j with
  | zero =>
    simpa using pi7_garvanX_two_mul_sub_one hk hj
  | succ β ih =>
    rw [coeffYEven_succ_eq_sum (k := k) (β := β + 1) (j := j) (by omega) hj]
    refine le_pi7_finset_sum _ _ _ fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    refine le_pi7_mul_of_le_add (a := k + β + (7 * i - 7) / 4) (b := (7 * j - i - 1) / 4)
      ?_ (ih hi1) (garvanM_pi7_four_ge i j)
    have hdiv := div_four_add_ge_coeffYEven hi1 hj
    omega

/-- Divisibility corollary for `coeffYEven k (β + 1) j` when `1 ≤ k` and `1 ≤ j`. -/
theorem pow_dvd_coeffYEven {k β j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (7 : ℤ) ^ (k + β) ∣ coeffYEven k (β + 1) j := by
  rw [← le_pi7_iff_pow_dvd]
  have hle : ((k + β : ℕ) : WithTop ℕ) ≤ ((k + β + (7 * j - 7) / 4 : ℕ) : WithTop ℕ) :=
    Nat.cast_le.mpr (by omega)
  exact hle.trans (pi7_coeffYEven hk hj)

/-! ### 5. Exact Chowla Counterexample Valuation on `garvanX 3 1` -/

private theorem garvanM_eight_three : garvanM 8 3 = 2464 := by
  rw [garvanM_rec (by omega) 3]
  have hm52 : garvanM 5 2 = 190 := by
    rw [garvanM_of_le_seven (by omega) (by omega) (by omega)]; rfl
  have hm62 : garvanM 6 2 = 27 := by
    rw [garvanM_of_le_seven (by omega) (by omega) (by omega)]; rfl
  have hm72 : garvanM 7 2 = 1 := by
    rw [garvanM_of_le_seven (by omega) (by omega) (by omega)]; rfl
  have hm11 : garvanM 1 1 = 7 := by
    rw [garvanM_of_le_seven (by omega) (by omega) (by omega)]; rfl
  have hm21 : garvanM 2 1 = 10 := by
    rw [garvanM_of_le_seven (by omega) (by omega) (by omega)]; rfl
  have hm31 : garvanM 3 1 = 3 := by
    rw [garvanM_of_le_seven (by omega) (by omega) (by omega)]; rfl
  have hm41 : garvanM 4 1 = 0 := garvanM_one_of_four_le (by omega)
  have hm51 : garvanM 5 1 = 0 := garvanM_one_of_four_le (by omega)
  have hm61 : garvanM 6 1 = 0 := garvanM_one_of_four_le (by omega)
  have hm71 : garvanM 7 1 = 0 := garvanM_one_of_four_le (by omega)
  norm_num [hm52, hm62, hm72, hm11, hm21, hm31, hm41, hm51, hm61, hm71]

/-- Exact value `garvanX 2 1 = 124754`. -/
theorem garvanX_two_one : garvanX 2 1 = 124754 := by
  rw [garvanX_two_eq (le_refl 1)]
  have hm42 : garvanM 4 2 = 574 := by
    rw [garvanM_of_le_seven (by omega) (by omega) (by omega)]
    decide
  rw [hm42, garvanM_eight_three]
  norm_num

/-- Sharp $7$-adic valuation `pi7 (garvanX 2 1) = 2`. -/
theorem pi7_garvanX_two_one : pi7 (garvanX 2 1) = 2 := by
  rw [garvanX_two_one]
  exact pi7_eq_of_dvd_of_not_dvd (k := 2) (by decide) (by decide)

/-- Exact residue of `garvanX 3 1` modulo `343 = 7 ^ 3`: `garvanX 3 1 % 343 = 245`. -/
theorem garvanX_three_one_mod : garvanX 3 1 % 343 = 245 := by
  rw [garvanX_succ_of_even_eq_sum (k := 2) (i := 1) (by omega) (by decide) (le_refl 1)]
  have hsplit : Finset.Icc 1 (7 * 1) = insert 1 (Finset.Icc 2 7) := by decide
  rw [hsplit, Finset.sum_insert (by decide)]
  have hdvd_tail : (343 : ℤ) ∣ ∑ j ∈ Finset.Icc 2 7, garvanX 2 j * garvanM (4 * j + 1) (j + 1) := by
    refine Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_left ?_ _
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpi : ((3 : ℕ) : WithTop ℕ) ≤ pi7 (garvanX 2 j) :=
      (Nat.cast_le.mpr (by omega)).trans (pi7_garvanX_even (k := 1) (by omega) (by omega))
    exact (show (343 : ℤ) = (7 : ℤ) ^ 3 by norm_num) ▸ le_pi7_iff_pow_dvd.mp hpi
  have hm52 : garvanM 5 2 = 190 := by
    rw [garvanM_of_le_seven (by omega) (by omega) (by omega)]; rfl
  rw [Int.add_emod, Int.emod_eq_zero_of_dvd hdvd_tail, add_zero, Int.emod_emod,
    garvanX_two_one, hm52]
  norm_num

/-- Non-divisibility witness for Chowla's counterexample: `¬ (7 : ℤ) ^ 3 ∣ garvanX 3 1`. -/
theorem not_pow_dvd_garvanX_three_one : ¬ (7 : ℤ) ^ 3 ∣ garvanX 3 1 := by
  intro hdvd
  have hmod : garvanX 3 1 % 343 = 0 :=
    Int.emod_eq_zero_of_dvd (by simpa [show (7 : ℤ) ^ 3 = 343 by norm_num] using hdvd)
  rw [garvanX_three_one_mod] at hmod
  omega

/-- Sharp $7$-adic valuation `pi7 (garvanX 3 1) = 2`. -/
theorem pi7_garvanX_three_one : pi7 (garvanX 3 1) = 2 :=
  pi7_eq_of_dvd_of_not_dvd (pow_dvd_garvanX_odd (k := 1) (j := 1) (le_refl 1) (le_refl 1))
    not_pow_dvd_garvanX_three_one

/-! ### 6. Power-Series Divisibility Extraction Helpers -/

/-- If a formal power series `f : ℤ⟦X⟧` is a finite `ℤ`-linear combination of series whose integer
coefficients are divisible by `7 ^ e`, then every coefficient `f.coeff n` is divisible by
`(7 : ℤ) ^ e`. -/
theorem pow_dvd_coeff_of_eq_sum_pow_dvd {c : ℕ → ℤ} {g : ℕ → ℤ⟦X⟧} {s : Finset ℕ} {e : ℕ}
    {f : ℤ⟦X⟧} (hf : f = ∑ j ∈ s, (c j : ℤ⟦X⟧) * g j) (hc : ∀ j ∈ s, (7 : ℤ) ^ e ∣ c j)
    (n : ℕ) : (7 : ℤ) ^ e ∣ f.coeff n := by
  rw [hf, map_sum]
  refine Finset.dvd_sum fun j hj ↦ ?_
  have hC : (c j : ℤ⟦X⟧) = PowerSeries.C (c j) := by
    rw [← map_intCast (PowerSeries.C (R := ℤ)) (c j), Int.cast_id]
  rw [hC, PowerSeries.coeff_C_mul]
  exact dvd_mul_of_dvd_left (hc j hj) _

/-- Descends `(7 : ℤ) ^ e ∣ (m : ℤ)` from `ℤ` to `ℕ`. -/
theorem pow_dvd_nat_of_intCast_dvd {e m : ℕ} (h : (7 : ℤ) ^ e ∣ (m : ℤ)) : 7 ^ e ∣ m :=
  Int.natCast_dvd_natCast.mp (by simpa using h)

end Papers.arxiv_2503_02366
