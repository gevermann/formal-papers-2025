module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kittipong Subwattanachai, "Formulas for the
   Generalized Frobenius Number of Triangular Numbers", arXiv:2501.08602,
   https://arxiv.org/abs/2501.08602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08602.Sequences
public import Papers.arxiv_2501_08602.ShiftLemmas

/-!
# Inductive Evaluation of Reduced Triangular Denumerants and Frobenius Numbers

This module proves the inductive three-variable denumerant evaluation for the reduced triangular
triple `(triNum n, triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n)` at the shifted
two-variable generalized Frobenius value `g(a_n, b_n; x_s) + y_s * triNum n`, and deduces the
corresponding reduced generalized Frobenius identity, both in the strict regime (`evenBound s < n`
or `oddBound s < n`) and in the non-strict boundary regime (`evenBound s ≤ n` or
`oddBound s ≤ n`) whenever `s ∉ specialB`.

## Main declarations

- `Papers.arxiv_2501_08602.denumerant_tri_reduced_eval`: exact evaluation of the reduced
  3-variable triangular denumerant at `g(a_n, b_n; x_s) + y_s * triNum n` for `0 < n` above the
  strict threshold `evenBound s < n` / `oddBound s < n`.
- `Papers.arxiv_2501_08602.denumerant_tri_reduced_eval_of_not_specialB`: extension of
  `denumerant_tri_reduced_eval` to the non-strict threshold `evenBound s ≤ n` / `oddBound s ≤ n`
  when `¬ specialB s`.
- `Papers.arxiv_2501_08602.genFrobenius_tri_reduced_eq`: exact identity
  `Nat.genFrobenius ![triNum n, triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n] s =`
  `Nat.genFrobenius ![triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n] x_s + y_s * triNum n`
  under strict bounds.
- `Papers.arxiv_2501_08602.genFrobenius_tri_reduced_eq_of_not_specialB`: non-strict variant of
  `genFrobenius_tri_reduced_eq` when `¬ specialB s`.

## Source correspondence

- `main.tex`:
  - Lemma 10: `denumerant_tri_reduced_eval`.
  - Remark following Lemma 10 (boundary `n ≥ N_s^{even}`, `n ≥ N_s^{odd}` for `s ∉ \mathbb{B}`):
    `denumerant_tri_reduced_eval_of_not_specialB`.
  - Theorem 11: `genFrobenius_tri_reduced_eq`.
  - Remark following Theorem 11 (boundary `n ≥ N_s^{even}`, `n ≥ N_s^{odd}` for
    `s ∉ \mathbb{B}`): `genFrobenius_tri_reduced_eq_of_not_specialB`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_08602

private def aTri (n : ℕ) : ℕ :=
  triNum (n + 1) / triGcd n

private def bTri (n : ℕ) : ℕ :=
  triNum (n + 2) / triGcd n

private noncomputable def g2 (n m : ℕ) : ℤ :=
  Nat.genFrobenius ![aTri n, bTri n] m

private noncomputable def d2 (n : ℕ) (z : ℤ) : ℕ :=
  Nat.denumerant ![aTri n, bTri n] z

private noncomputable def d3 (n : ℕ) (z : ℤ) : ℕ :=
  Nat.denumerant ![triNum n, aTri n, bTri n] z

private lemma aTri_pos (n : ℕ) : 0 < aTri n :=
  triNum_succ_div_triGcd_pos n

private lemma bTri_pos (n : ℕ) : 0 < bTri n :=
  triNum_succ_succ_div_triGcd_pos n

private lemma coprime_aTri_bTri (n : ℕ) : Nat.Coprime (aTri n) (bTri n) :=
  coprime_triNum_div_triGcd n

private lemma aTri_dvd_triNum (n : ℕ) : aTri n ∣ triNum n :=
  triNum_div_triGcd_dvd_triNum n

private lemma g2_eq (n m : ℕ) :
    g2 n m = ((m : ℤ) + 1) * aTri n * bTri n - aTri n - bTri n :=
  Nat.genFrobenius_pair (aTri_pos n) (bTri_pos n) (coprime_aTri_bTri n) m

private lemma d2_g2 (n m : ℕ) : d2 n (g2 n m) = m :=
  Nat.denumerant_pair_genFrobenius (aTri_pos n) (bTri_pos n) (coprime_aTri_bTri n) m

private lemma d2_add_mul_eq_zero_iff (n s : ℕ) (j : ℤ) :
    d2 n (g2 n s + j * triNum n) = 0 ↔ g2 n s + j * triNum n ≤ g2 n 0 :=
  denumerant_pair_add_mul_eq_zero_iff (aTri_pos n) (bTri_pos n) (coprime_aTri_bTri n)
    (Or.inl (aTri_dvd_triNum n)) s j

private lemma d2_add_mul_eq_of_lt_le {n r s : ℕ} (hr : 0 < r) (j : ℤ)
    (hlo : g2 n (r - 1) < g2 n s + j * triNum n)
    (hhi : g2 n s + j * triNum n ≤ g2 n r) :
    d2 n (g2 n s + j * triNum n) = r :=
  (denumerant_pair_add_mul_eq_of_pos_iff (aTri_pos n) (bTri_pos n) (coprime_aTri_bTri n)
    (Or.inl (aTri_dvd_triNum n)) hr s j).mpr ⟨hlo, hhi⟩

private lemma d2_add_mul_eq_zero_of_le (n q : ℕ) {y y' : ℤ}
    (hle : g2 n q + y * triNum n ≤ g2 n 0) (hy : y' ≤ y) :
    d2 n (g2 n q + y' * triNum n) = 0 := by
  rw [d2_add_mul_eq_zero_iff]
  have ht : (0 : ℤ) ≤ triNum n := Nat.cast_nonneg _
  nlinarith

private lemma d3_eq_sum {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : 0 ≤ m) :
    d3 n m = ∑ j ∈ Finset.Iic (m.toNat / triNum n), d2 n (m - (j : ℤ) * triNum n) :=
  denumerant_vecThree_eq_sum (triNum_pos hn) (aTri_pos n) (bTri_pos n) hm

private lemma d3_step {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : 0 ≤ m) :
    d3 n m = d2 n m + d3 n (m - triNum n) :=
  denumerant_vecThree_step_eq (triNum_pos hn) (aTri_pos n) (bTri_pos n) hm

private lemma d3_add_mul_step {n : ℕ} (hn : 0 < n) (x : ℕ) (hx : 0 ≤ g2 n x)
    {y : ℕ} (hy : 1 ≤ y) :
    d3 n (g2 n x + (y : ℤ) * triNum n) =
      d2 n (g2 n x + (y : ℤ) * triNum n) +
        d3 n (g2 n x + ((y - 1 : ℕ) : ℤ) * triNum n) := by
  have hm : 0 ≤ g2 n x + (y : ℤ) * triNum n := by
    have ht : (0 : ℤ) ≤ (y : ℤ) * triNum n := by positivity
    linarith
  have hrew : g2 n x + (y : ℤ) * triNum n - triNum n =
      g2 n x + ((y - 1 : ℕ) : ℤ) * triNum n := by
    have hcast : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
    rw [hcast]
    ring
  rw [d3_step hn hm, hrew]

private lemma d3_add_mul_step_two {n : ℕ} (hn : 0 < n) (x : ℕ) (hx : 0 ≤ g2 n x)
    {y : ℕ} (hy : 2 ≤ y) :
    d3 n (g2 n x + (y : ℤ) * triNum n) =
      d2 n (g2 n x + (y : ℤ) * triNum n) +
        d2 n (g2 n x + ((y - 1 : ℕ) : ℤ) * triNum n) +
        d3 n (g2 n x + ((y - 2 : ℕ) : ℤ) * triNum n) := by
  have h1 := d3_add_mul_step hn x hx (by omega : 1 ≤ y)
  have h2 := d3_add_mul_step hn x hx (by omega : 1 ≤ y - 1)
  have hsub : y - 1 - 1 = y - 2 := by omega
  rw [hsub] at h2
  rw [h1, h2]
  ring

private lemma aTri_two_mul (u : ℕ) : aTri (2 * u) = 2 * u + 1 := by
  have hev : Even (2 * u) := ⟨u, by omega⟩
  rw [aTri, triNum_succ_div_triGcd_eq, ite_eq_left hev]

private lemma bTri_two_mul (u : ℕ) : bTri (2 * u) = 2 * u + 3 := by
  have hev : Even (2 * u) := ⟨u, by omega⟩
  rw [bTri, triNum_succ_succ_div_triGcd_eq, ite_eq_left hev]

private lemma g2_two_mul_nonneg {u : ℕ} (hu : 1 ≤ u) (m : ℕ) : 0 ≤ g2 (2 * u) m := by
  rw [g2_eq, aTri_two_mul, bTri_two_mul]
  have hm0 : (0 : ℤ) ≤ (m : ℤ) * (2 * (u : ℤ) + 1) * (2 * (u : ℤ) + 3) := by positivity
  have hu1 : (1 : ℤ) ≤ u := mod_cast hu
  push_cast
  nlinarith

private lemma aTri_two_mul_add_one (u : ℕ) : aTri (2 * u + 1) = u + 1 := by
  have hodd : ¬ Even (2 * u + 1) := fun ⟨m, hm⟩ ↦ by omega
  rw [aTri, triNum_succ_div_triGcd_eq, ite_eq_right hodd]
  omega

private lemma bTri_two_mul_add_one (u : ℕ) : bTri (2 * u + 1) = u + 2 := by
  have hodd : ¬ Even (2 * u + 1) := fun ⟨m, hm⟩ ↦ by omega
  rw [bTri, triNum_succ_succ_div_triGcd_eq, ite_eq_right hodd]
  omega

private lemma g2_two_mul_add_one_nonneg {u : ℕ} (hu : 1 ≤ u) (m : ℕ) :
    0 ≤ g2 (2 * u + 1) m := by
  rw [g2_eq, aTri_two_mul_add_one, bTri_two_mul_add_one]
  have hm0 : (0 : ℤ) ≤ (m : ℤ) * ((u : ℤ) + 1) * ((u : ℤ) + 2) := by positivity
  have hu1 : (1 : ℤ) ≤ u := mod_cast hu
  push_cast
  nlinarith

private lemma two_mul_even_diff_eq (u p q : ℕ) (y : ℤ) :
    2 * (g2 (2 * u) q + y * triNum (2 * u) - g2 (2 * u) p) =
      (2 * (u : ℤ) + 1) *
        ((2 * ((q : ℤ) - p) + y) * (2 * (u : ℤ)) + 6 * ((q : ℤ) - p)) := by
  rw [g2_eq, g2_eq, aTri_two_mul, bTri_two_mul, triNum_two_mul]
  push_cast
  ring

private lemma two_mul_odd_diff_eq (u p q : ℕ) (y : ℤ) :
    2 * (g2 (2 * u + 1) q + y * triNum (2 * u + 1) - g2 (2 * u + 1) p) =
      ((u : ℤ) + 1) *
        (((q : ℤ) - p + 2 * y) * (2 * (u : ℤ) + 1) + 3 * ((q : ℤ) - p)) := by
  rw [g2_eq, g2_eq, aTri_two_mul_add_one, bTri_two_mul_add_one, triNum_two_mul_add_one]
  push_cast
  ring

private lemma even_lt_iff (u p q : ℕ) (y : ℤ) :
    g2 (2 * u) p < g2 (2 * u) q + y * triNum (2 * u) ↔
      0 < (2 * ((q : ℤ) - p) + y) * (2 * (u : ℤ)) + 6 * ((q : ℤ) - p) := by
  have hpos : (0 : ℤ) < 2 * (u : ℤ) + 1 := by omega
  have hdiff := two_mul_even_diff_eq u p q y
  constructor <;> intro h
  · have hmul : 0 < 2 * (g2 (2 * u) q + y * triNum (2 * u) - g2 (2 * u) p) := by omega
    rw [hdiff] at hmul
    exact (mul_pos_iff_of_pos_left hpos).mp hmul
  · have hmul : 0 < 2 * (g2 (2 * u) q + y * triNum (2 * u) - g2 (2 * u) p) := by
      rw [hdiff]; exact mul_pos hpos h
    omega

private lemma even_le_iff (u q r : ℕ) (y : ℤ) :
    g2 (2 * u) q + y * triNum (2 * u) ≤ g2 (2 * u) r ↔
      0 ≤ (2 * ((r : ℤ) - q) - y) * (2 * (u : ℤ)) + 6 * ((r : ℤ) - q) := by
  have hpos : (0 : ℤ) < 2 * (u : ℤ) + 1 := by omega
  have hdiff := two_mul_even_diff_eq u q r (-y)
  have hrew : g2 (2 * u) r + -y * triNum (2 * u) - g2 (2 * u) q =
      g2 (2 * u) r - (g2 (2 * u) q + y * triNum (2 * u)) := by ring
  rw [hrew] at hdiff
  constructor <;> intro h
  · have hmul : 0 ≤ 2 * (g2 (2 * u) r - (g2 (2 * u) q + y * triNum (2 * u))) := by omega
    rw [hdiff] at hmul
    have hres := (mul_nonneg_iff_of_pos_left hpos).mp hmul
    linarith
  · have hmul : 0 ≤ 2 * (g2 (2 * u) r - (g2 (2 * u) q + y * triNum (2 * u))) := by
      rw [hdiff]; exact mul_nonneg hpos.le (by linarith)
    omega

private lemma odd_lt_iff (u p q : ℕ) (y : ℤ) :
    g2 (2 * u + 1) p < g2 (2 * u + 1) q + y * triNum (2 * u + 1) ↔
      0 < ((q : ℤ) - p + 2 * y) * (2 * (u : ℤ) + 1) + 3 * ((q : ℤ) - p) := by
  have hpos : (0 : ℤ) < (u : ℤ) + 1 := by omega
  have hdiff := two_mul_odd_diff_eq u p q y
  constructor <;> intro h
  · have hmul : 0 < 2 * (g2 (2 * u + 1) q + y * triNum (2 * u + 1) - g2 (2 * u + 1) p) := by
      omega
    rw [hdiff] at hmul
    exact (mul_pos_iff_of_pos_left hpos).mp hmul
  · have hmul : 0 < 2 * (g2 (2 * u + 1) q + y * triNum (2 * u + 1) - g2 (2 * u + 1) p) := by
      rw [hdiff]; exact mul_pos hpos h
    omega

private lemma odd_le_iff (u q r : ℕ) (y : ℤ) :
    g2 (2 * u + 1) q + y * triNum (2 * u + 1) ≤ g2 (2 * u + 1) r ↔
      0 ≤ ((r : ℤ) - q - 2 * y) * (2 * (u : ℤ) + 1) + 3 * ((r : ℤ) - q) := by
  have hpos : (0 : ℤ) < (u : ℤ) + 1 := by omega
  have hdiff := two_mul_odd_diff_eq u q r (-y)
  have hrew : g2 (2 * u + 1) r + -y * triNum (2 * u + 1) - g2 (2 * u + 1) q =
      g2 (2 * u + 1) r - (g2 (2 * u + 1) q + y * triNum (2 * u + 1)) := by ring
  rw [hrew] at hdiff
  constructor <;> intro h
  · have hmul : 0 ≤ 2 * (g2 (2 * u + 1) r - (g2 (2 * u + 1) q + y * triNum (2 * u + 1))) := by
      omega
    rw [hdiff] at hmul
    have hres := (mul_nonneg_iff_of_pos_left hpos).mp hmul
    linarith
  · have hmul : 0 ≤ 2 * (g2 (2 * u + 1) r - (g2 (2 * u + 1) q + y * triNum (2 * u + 1))) := by
      rw [hdiff]; exact mul_nonneg hpos.le (by linarith)
    omega

private lemma d2_even_eq_of_bounds (u : ℕ) {p q : ℕ} (hp : 0 < p) (y : ℤ)
    (hlo : 0 < (2 * ((q : ℤ) - (p - 1 : ℕ)) + y) * (2 * (u : ℤ)) +
      6 * ((q : ℤ) - (p - 1 : ℕ)))
    (hhi : 0 ≤ (2 * ((p : ℤ) - q) - y) * (2 * (u : ℤ)) + 6 * ((p : ℤ) - q)) :
    d2 (2 * u) (g2 (2 * u) q + y * triNum (2 * u)) = p :=
  d2_add_mul_eq_of_lt_le hp y ((even_lt_iff u (p - 1) q y).mpr hlo)
    ((even_le_iff u q p y).mpr hhi)

private lemma d2_odd_eq_of_bounds (u : ℕ) {p q : ℕ} (hp : 0 < p) (y : ℤ)
    (hlo : 0 < ((q : ℤ) - (p - 1 : ℕ) + 2 * y) * (2 * (u : ℤ) + 1) +
      3 * ((q : ℤ) - (p - 1 : ℕ)))
    (hhi : 0 ≤ ((p : ℤ) - q - 2 * y) * (2 * (u : ℤ) + 1) + 3 * ((p : ℤ) - q)) :
    d2 (2 * u + 1) (g2 (2 * u + 1) q + y * triNum (2 * u + 1)) = p :=
  d2_add_mul_eq_of_lt_le hp y ((odd_lt_iff u (p - 1) q y).mpr hlo)
    ((odd_le_iff u q p y).mpr hhi)

private lemma d3_g2_eq_sum_Iic {n : ℕ} (hn : 0 < n) (q J : ℕ) (hq0 : 0 ≤ g2 n q)
    (hJ : (J : ℤ) * triNum n ≤ g2 n q)
    (htail : g2 n q - ((J + 1 : ℕ) : ℤ) * triNum n ≤ g2 n 0) :
    d3 n (g2 n q) = q + ∑ j ∈ Finset.Icc 1 J, d2 n (g2 n q - (j : ℤ) * triNum n) := by
  have ht_pos : 0 < triNum n := triNum_pos hn
  have hJ_le : J ≤ (g2 n q).toNat / triNum n := by
    refine (Nat.le_div_iff_mul_le ht_pos).mpr ?_
    exact_mod_cast (by rw [Int.toNat_of_nonneg hq0]; exact hJ :
      ((J * triNum n : ℕ) : ℤ) ≤ (g2 n q).toNat)
  have hsub : Finset.Iic J ⊆ Finset.Iic ((g2 n q).toNat / triNum n) := by
    intro j hj
    rw [Finset.mem_Iic] at hj ⊢
    exact hj.trans hJ_le
  have hzero : ∀ j ∈ Finset.Iic ((g2 n q).toNat / triNum n), j ∉ Finset.Iic J →
      d2 n (g2 n q - (j : ℤ) * triNum n) = 0 := by
    intro j _ hj_not
    rw [Finset.mem_Iic] at hj_not
    have hj_ge : J + 1 ≤ j := Nat.lt_of_not_ge hj_not
    have hrew : g2 n q - (j : ℤ) * triNum n = g2 n q + (-(j : ℤ)) * triNum n := by ring
    have htail' : g2 n q + (-((J + 1 : ℕ) : ℤ)) * triNum n ≤ g2 n 0 := by
      linarith
    rw [hrew]
    exact d2_add_mul_eq_zero_of_le n q htail' (by omega)
  have hIic : Finset.Iic J = insert 0 (Finset.Icc 1 J) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [d3_eq_sum hn hq0, ← Finset.sum_subset hsub hzero, hIic,
    Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, sub_zero, d2_g2]

private lemma sum_Icc_two_mul (k : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * k), f j =
      ∑ l ∈ Finset.range k, (f (2 * l + 1) + f (2 * l + 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * k + 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * k + 1), ih, Finset.sum_range_succ]
    ring

private lemma sum_range_two_mul_sub (k : ℕ) :
    k + ∑ l ∈ Finset.range k, (k - l + (k - l)) = k * (k + 1) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcongr : ∑ l ∈ Finset.range k, ((k + 1 - l) + (k + 1 - l)) =
        ∑ l ∈ Finset.range k, (k - l + (k - l) + 2) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      omega
    have h1 : k + 1 - k = 1 := by omega
    rw [Finset.sum_range_succ, h1, hcongr, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    nlinarith

private lemma sum_Icc_odd_desc (k : ℕ) :
    2 * k + ∑ l ∈ Finset.Icc 1 k, (2 * k - 2 * l + 1) = k * (k + 1) + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcongr : ∑ l ∈ Finset.Icc 1 k, (2 * (k + 1) - 2 * l + 1) =
        ∑ l ∈ Finset.Icc 1 k, (2 * k - 2 * l + 1 + 2) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      omega
    have hcard : (Finset.Icc 1 k).card = k := by simp
    have hsub : 2 * (k + 1) - 2 * (k + 1) + 1 = 1 := by omega
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), hcongr, Finset.sum_add_distrib,
      Finset.sum_const, hcard, smul_eq_mul, hsub]
    nlinarith

private lemma sum_Icc_even_desc (k : ℕ) :
    2 * k + 1 + ∑ l ∈ Finset.Icc 1 k, (2 * k - 2 * l + 2) = k * (k + 1) + (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcongr : ∑ l ∈ Finset.Icc 1 k, (2 * (k + 1) - 2 * l + 2) =
        ∑ l ∈ Finset.Icc 1 k, (2 * k - 2 * l + 2 + 2) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      omega
    have hcard : (Finset.Icc 1 k).card = k := by simp
    have hsub : 2 * (k + 1) - 2 * (k + 1) + 2 = 2 := by omega
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), hcongr, Finset.sum_add_distrib,
      Finset.sum_const, hcard, smul_eq_mul, hsub]
    nlinarith

private def boundOK (n s : ℕ) : Prop :=
  (Even n → (specialB s → evenBound s < (n : ℤ)) ∧ evenBound s ≤ (n : ℤ)) ∧
    (Odd n → (specialB s → oddBound s < (n : ℤ)) ∧ oddBound s ≤ (n : ℤ))

private lemma boundOK_even_le {n s : ℕ} (h : boundOK n s) (hn : Even n) :
    evenBound s ≤ (n : ℤ) :=
  (h.1 hn).2

private lemma boundOK_odd_le {n s : ℕ} (h : boundOK n s) (hn : Odd n) :
    oddBound s ≤ (n : ℤ) :=
  (h.2 hn).2

private lemma boundOK_even_lt {n s : ℕ} (h : boundOK n s) (hn : Even n) (hs : specialB s) :
    evenBound s < (n : ℤ) :=
  (h.1 hn).1 hs

private lemma boundOK_odd_lt {n s : ℕ} (h : boundOK n s) (hn : Odd n) (hs : specialB s) :
    oddBound s < (n : ℤ) :=
  (h.2 hn).1 hs

private lemma not_specialB_of_rem_le_block {k i : ℕ} (hk : 1 ≤ k) (hi0 : 0 < i) (hik : i ≤ k) :
    ¬ specialB (k * (k + 1) + i) := by
  rw [specialB_iff_blockRem, blockIdx_add_eq (by omega : i ≤ 2 * k + 1),
    blockRem_add_eq (by omega : i ≤ 2 * k + 1)]
  omega

private lemma not_specialB_of_gt_succ {k i : ℕ} (hik : k + 2 ≤ i) (hi : i ≤ 2 * k + 1) :
    ¬ specialB (k * (k + 1) + i) := by
  rw [specialB_iff_blockRem, blockIdx_add_eq hi, blockRem_add_eq hi]
  omega

private lemma d3_even_mid_case {u : ℕ} (hu : 1 ≤ u) (K : ℕ) (hK : 1 ≤ K)
    (hbound : 6 * (K : ℤ) ≤ 2 * (u : ℤ)) :
    d3 (2 * u) (g2 (2 * u) K) = K * (K + 1) + K := by
  have hn : 0 < 2 * u := by omega
  have h0 : 0 ≤ g2 (2 * u) 0 := g2_two_mul_nonneg hu 0
  have hK0 : 0 ≤ g2 (2 * u) K := g2_two_mul_nonneg hu K
  have hJlt : g2 (2 * u) 0 < g2 (2 * u) K + (-2 * (K : ℤ)) * triNum (2 * u) := by
    rw [even_lt_iff]
    omega
  have hJ : ((2 * K : ℕ) : ℤ) * triNum (2 * u) ≤ g2 (2 * u) K := by
    push_cast at hJlt ⊢
    linarith
  have htail : g2 (2 * u) K - ((2 * K + 1 : ℕ) : ℤ) * triNum (2 * u) ≤ g2 (2 * u) 0 := by
    rw [show g2 (2 * u) K - ((2 * K + 1 : ℕ) : ℤ) * triNum (2 * u) =
        g2 (2 * u) K + (-((2 * K + 1 : ℕ) : ℤ)) * triNum (2 * u) from by ring, even_le_iff]
    push_cast
    nlinarith
  rw [d3_g2_eq_sum_Iic hn K (2 * K) hK0 hJ htail, sum_Icc_two_mul]
  have hcongr : ∑ l ∈ Finset.range K,
      (d2 (2 * u) (g2 (2 * u) K - ((2 * l + 1 : ℕ) : ℤ) * triNum (2 * u)) +
        d2 (2 * u) (g2 (2 * u) K - ((2 * l + 2 : ℕ) : ℤ) * triNum (2 * u))) =
      ∑ l ∈ Finset.range K, (K - l + (K - l)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    have hsub1 : g2 (2 * u) K - ((2 * l + 1 : ℕ) : ℤ) * triNum (2 * u) =
        g2 (2 * u) K + (-((2 * l + 1 : ℕ) : ℤ)) * triNum (2 * u) := by ring
    have hsub2 : g2 (2 * u) K - ((2 * l + 2 : ℕ) : ℤ) * triNum (2 * u) =
        g2 (2 * u) K + (-((2 * l + 2 : ℕ) : ℤ)) * triNum (2 * u) := by ring
    rw [hsub1, hsub2]
    have h1 := d2_even_eq_of_bounds u (p := K - l) (q := K) (by omega) (-((2 * l + 1 : ℕ) : ℤ))
      (by have hcast1 : ((K - l - 1 : ℕ) : ℤ) = (K : ℤ) - l - 1 := by omega
          rw [hcast1]; push_cast; nlinarith)
      (by have hcast1 : ((K - l : ℕ) : ℤ) = (K : ℤ) - l := by omega
          rw [hcast1]; push_cast; nlinarith)
    have h2 := d2_even_eq_of_bounds u (p := K - l) (q := K) (by omega) (-((2 * l + 2 : ℕ) : ℤ))
      (by have hcast1 : ((K - l - 1 : ℕ) : ℤ) = (K : ℤ) - l - 1 := by omega
          rw [hcast1]; push_cast; nlinarith)
      (by have hcast1 : ((K - l : ℕ) : ℤ) = (K : ℤ) - l := by omega
          rw [hcast1]; push_cast; nlinarith)
    rw [h1, h2]
  rw [hcongr, sum_range_two_mul_sub]

private lemma d3_block_base {i n : ℕ} (hi : i ≤ 1) (hn : 0 < n) (hok : boundOK n i) :
    d3 n (g2 n (if Even n then xEven i else xOdd i) +
        ((if Even n then yEven i else yOdd i : ℕ) : ℤ) * triNum n) = i := by
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · simp only [xEven_zero, xOdd_zero, yEven_zero, yOdd_zero, ite_self, Nat.cast_zero, zero_mul,
      add_zero]
    rcases lt_or_ge (g2 n 0) 0 with hneg | hnonneg
    · exact Nat.denumerant_of_neg _ hneg
    · rw [d3_eq_sum hn hnonneg]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hrew : g2 n 0 - (j : ℤ) * triNum n = g2 n 0 + (-(j : ℤ)) * triNum n := by ring
      rw [hrew]
      exact d2_add_mul_eq_zero_of_le n 0 (y := 0) (by simp) (by omega)
  · have hsB : specialB 1 := ⟨1, le_rfl, Or.inl (by decide)⟩
    have hxEven1 : xEven 1 = 0 := by
      simpa using xEven_add_block_eq (k := 0) (i := 1) (by decide)
    have hyEven1 : yEven 1 = 1 := by
      simpa using yEven_add_block_eq (k := 0) (i := 1) (by decide)
    have hxOdd1 : xOdd 1 = 1 := by
      simpa using xOdd_add_block_eq (k := 0) (i := 1) (by decide)
    have hyOdd1 : yOdd 1 = 0 := by
      simpa using yOdd_add_block_eq (k := 0) (i := 1) (by decide)
    rcases Nat.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have h2u : u + u = 2 * u := by omega
      rw [h2u] at hn ⊢
      have hu : 1 ≤ u := by omega
      have hev : Even (2 * u) := ⟨u, by omega⟩
      simp only [hev, ↓reduceIte, hxEven1, hyEven1]
      rw [d3_add_mul_step hn 0 (g2_two_mul_nonneg hu 0) le_rfl, Nat.sub_self, Nat.cast_zero,
        zero_mul, add_zero]
      have hbase0 : d3 (2 * u) (g2 (2 * u) 0) = 0 := by
        rw [d3_eq_sum hn (g2_two_mul_nonneg hu 0)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hrew : g2 (2 * u) 0 - (j : ℤ) * triNum (2 * u) =
            g2 (2 * u) 0 + (-(j : ℤ)) * triNum (2 * u) := by ring
        rw [hrew]
        exact d2_add_mul_eq_zero_of_le (2 * u) 0 (y := 0) (by simp) (by omega)
      have hd2 : d2 (2 * u) (g2 (2 * u) 0 + ((1 : ℕ) : ℤ) * triNum (2 * u)) = 1 :=
        d2_even_eq_of_bounds u (p := 1) (q := 0) (by decide) 1 (by omega) (by omega)
      rw [hd2, hbase0]
    · have hodd_s := boundOK_odd_lt hok ⟨u, rfl⟩ hsB
      rw [show oddBound 1 = 3 by
        simpa using oddBound_add_block_eq (k := 0) (i := 1) (by decide)] at hodd_s
      have hu : 2 ≤ u := by omega
      have hnot : ¬ Even (2 * u + 1) := fun ⟨m, hm⟩ ↦ by omega
      simp only [hnot, ↓reduceIte, hxOdd1, hyOdd1, Nat.cast_zero, zero_mul, add_zero]
      have h10 : 0 ≤ g2 (2 * u + 1) 1 := g2_two_mul_add_one_nonneg (by omega) 1
      have htail : g2 (2 * u + 1) 1 - ((0 + 1 : ℕ) : ℤ) * triNum (2 * u + 1) ≤
          g2 (2 * u + 1) 0 := by
        rw [show g2 (2 * u + 1) 1 - ((0 + 1 : ℕ) : ℤ) * triNum (2 * u + 1) =
            g2 (2 * u + 1) 1 + (-1 : ℤ) * triNum (2 * u + 1) from by push_cast; ring,
          odd_le_iff]
        omega
      rw [d3_g2_eq_sum_Iic hn 1 0 h10 (by simpa using h10) htail,
        Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty, add_zero]

private lemma d3_block_even_succ {k : ℕ}
    (ih : ∀ i ≤ 2 * k + 1, ∀ {n : ℕ}, 0 < n → boundOK n (k * (k + 1) + i) →
      d3 n (g2 n (if Even n then xEven (k * (k + 1) + i) else xOdd (k * (k + 1) + i)) +
          ((if Even n then yEven (k * (k + 1) + i) else yOdd (k * (k + 1) + i) : ℕ) : ℤ) *
            triNum n) = k * (k + 1) + i)
    {i u : ℕ} (hi : i ≤ 2 * (k + 1) + 1) (hu : 1 ≤ u)
    (hok : boundOK (2 * u) ((k + 1) * (k + 2) + i)) :
    d3 (2 * u)
        (g2 (2 * u) (xEven ((k + 1) * (k + 2) + i)) +
          (yEven ((k + 1) * (k + 2) + i) : ℤ) * triNum (2 * u)) =
      (k + 1) * (k + 2) + i := by
  have hkk : (k + 1) * (k + 2) = (k + 1) * ((k + 1) + 1) := rfl
  rw [hkk] at hok ⊢
  have hn : 0 < 2 * u := by omega
  have hev : Even (2 * u) := ⟨u, by omega⟩
  have hbound_le : evenBound ((k + 1) * ((k + 1) + 1) + i) ≤ 2 * (u : ℤ) := boundOK_even_le hok hev
  rw [evenBound_add_block_eq hi] at hbound_le
  rw [xEven_add_block_eq hi, yEven_add_block_eq hi]
  by_cases hik : i < k + 1
  · have hik_le : i ≤ k + 1 := hik.le
    rw [ite_eq_left hik_le, ite_eq_left hik_le]
    rw [ite_eq_left hik] at hbound_le
    have hlt_gt : 6 * ((k + 1 : ℤ) - i - 1) < 2 * (u : ℤ) := by
      by_cases hi0 : i = 0
      · subst hi0
        have hsB : specialB ((k + 1) * ((k + 1) + 1) + 0) :=
          ⟨k + 1, by omega, Or.inr (by ring)⟩
        have hstr := boundOK_even_lt hok hev hsB
        rw [evenBound_add_block_eq hi, ite_eq_left hik] at hstr
        omega
      · omega
    have hstep := d3_add_mul_step_two hn i (g2_two_mul_nonneg hu i) (by omega : 2 ≤ 2 * (k + 1 - i))
    have hrew1 : ((2 * (k + 1 - i) - 1 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) - 2 * i - 1 := by omega
    have hrew2 : 2 * (k + 1 - i) - 2 = 2 * (k - i) := by omega
    rw [hrew2] at hstep
    have h1 := d2_even_eq_of_bounds u (p := k + 1) (q := i) (by omega) (2 * (k + 1 - i) : ℕ)
      (by zify [show i ≤ k + 1 by omega, show 1 ≤ k + 1 by omega]; nlinarith)
      (by zify [show i ≤ k + 1 by omega]; nlinarith)
    have h2 := d2_even_eq_of_bounds u (p := k + 1) (q := i) (by omega)
      (2 * ((k + 1 : ℕ) : ℤ) - 2 * i - 1)
      (by have hcast1 : ((k + 1 - 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 := by omega
          rw [hcast1]; push_cast at hlt_gt ⊢; nlinarith)
      (by push_cast; nlinarith)
    have hv_ok : boundOK (2 * u) (k * (k + 1) + i) := by
      refine ⟨fun _ ↦ ⟨fun hsB ↦ ?_, ?_⟩, fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hev)⟩
      · rw [evenBound_add_block_eq (by omega : i ≤ 2 * k + 1)]
        split_ifs with hil
        · omega
        · exfalso
          by_cases hk0 : k = 0
          · have hi0 : i = 0 := by omega
            subst hk0
            subst hi0
            exact not_specialB_zero (by simpa using hsB)
          · exact not_specialB_of_rem_le_block (by omega) (by omega) (by omega) hsB
      · rw [evenBound_add_block_eq (by omega : i ≤ 2 * k + 1)]
        split_ifs <;> omega
    have hih := ih i (by omega) hn hv_ok
    simp only [hev, ↓reduceIte, xEven_add_block_eq (by omega : i ≤ 2 * k + 1),
      yEven_add_block_eq (by omega : i ≤ 2 * k + 1), show i ≤ k by omega] at hih
    rw [hstep, hrew1, h1, h2, hih]
    ring
  · have hge : k + 1 ≤ i := Nat.not_lt.mp hik
    rw [ite_eq_right hik] at hbound_le
    rcases eq_or_lt_of_le hge with rfl | hgt
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, mul_zero, Nat.cast_zero, zero_mul, add_zero]
      exact d3_even_mid_case hu (k + 1) (by omega) (by push_cast at hbound_le ⊢; exact hbound_le)
    · have hnot_le : ¬ (i ≤ k + 1) := by omega
      rw [ite_eq_right hnot_le, ite_eq_right hnot_le]
      rcases lt_or_eq_of_le hi with hlt_top | rfl
      · have hi2K : i ≤ 2 * (k + 1) := by omega
        have hlt_gt : 6 * (2 * ((k + 1 : ℕ) : ℤ) - i + 1) < 2 * (u : ℤ) := by
          by_cases hik1 : i = k + 2
          · subst hik1
            have hsB : specialB ((k + 1) * ((k + 1) + 1) + (k + 2)) :=
              ⟨k + 2, by omega, Or.inl (by ring)⟩
            have hstr := boundOK_even_lt hok hev hsB
            rw [evenBound_add_block_eq hi, ite_eq_right hik] at hstr
            push_cast at hstr ⊢
            omega
          · push_cast at hbound_le ⊢; omega
        have hstep := d3_add_mul_step_two hn (i - (k + 1) - 1)
          (g2_two_mul_nonneg hu _) (by omega : 2 ≤ 4 * (k + 1) + 3 - 2 * i)
        have hrew1 : ((4 * (k + 1) + 3 - 2 * i - 1 : ℕ) : ℤ) =
            4 * ((k + 1 : ℕ) : ℤ) - 2 * i + 2 := by omega
        have hrew2 : 4 * (k + 1) + 3 - 2 * i - 2 = 4 * k + 3 - 2 * (i - 1) := by omega
        rw [hrew2] at hstep
        have h1 := d2_even_eq_of_bounds u (p := k + 2) (q := i - (k + 1) - 1) (by omega)
          (4 * (k + 1) + 3 - 2 * i : ℕ)
          (by have hcast1 : ((i - (k + 1) - 1 : ℕ) : ℤ) = (i : ℤ) - k - 2 := by omega
              have hcast2 : ((k + 2 - 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
              have hcast3 : ((4 * (k + 1) + 3 - 2 * i : ℕ) : ℤ) =
                4 * (k : ℤ) + 7 - 2 * i := by omega
              rw [hcast1, hcast2, hcast3]; push_cast at hlt_gt ⊢; nlinarith)
          (by have hcast1 : ((i - (k + 1) - 1 : ℕ) : ℤ) = (i : ℤ) - k - 2 := by omega
              have hcast3 : ((4 * (k + 1) + 3 - 2 * i : ℕ) : ℤ) =
                4 * (k : ℤ) + 7 - 2 * i := by omega
              rw [hcast1, hcast3]; push_cast; nlinarith)
        have h2 := d2_even_eq_of_bounds u (p := k + 1) (q := i - (k + 1) - 1) (by omega)
          (4 * ((k + 1 : ℕ) : ℤ) - 2 * i + 2)
          (by have hcast1 : ((i - (k + 1) - 1 : ℕ) : ℤ) = (i : ℤ) - k - 2 := by omega
              have hcast2 : ((k + 1 - 1 : ℕ) : ℤ) = k := by omega
              rw [hcast1, hcast2]; push_cast at hbound_le ⊢; nlinarith)
          (by have hcast1 : ((i - (k + 1) - 1 : ℕ) : ℤ) = (i : ℤ) - k - 2 := by omega
              rw [hcast1]; push_cast; nlinarith)
        have hv_ok : boundOK (2 * u) (k * (k + 1) + (i - 1)) := by
          refine ⟨fun _ ↦ ⟨fun _ ↦ ?_, ?_⟩, fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hev)⟩
          · rw [evenBound_add_block_eq (by omega : i - 1 ≤ 2 * k + 1)]
            split_ifs <;> push_cast at hbound_le ⊢ <;> omega
          · rw [evenBound_add_block_eq (by omega : i - 1 ≤ 2 * k + 1)]
            split_ifs <;> push_cast at hbound_le ⊢ <;> omega
        have hih := ih (i - 1) (by omega) hn hv_ok
        have hnot_le' : ¬ (i - 1 ≤ k) := by omega
        have hsub_eq : i - 1 - k - 1 = i - (k + 1) - 1 := by omega
        simp only [hev, ↓reduceIte, xEven_add_block_eq (by omega : i - 1 ≤ 2 * k + 1),
          yEven_add_block_eq (by omega : i - 1 ≤ 2 * k + 1), hnot_le', hsub_eq] at hih
        rw [hstep, hrew1, h1, h2, hih]
        zify [show 1 ≤ i by omega]
        ring
      · have hsub1 : 2 * (k + 1) + 1 - (k + 1) - 1 = k + 1 := by omega
        have hsub2 : 4 * (k + 1) + 3 - 2 * (2 * (k + 1) + 1) = 1 := by omega
        rw [hsub1, hsub2]
        rw [d3_add_mul_step hn (k + 1) (g2_two_mul_nonneg hu (k + 1)) le_rfl, Nat.sub_self,
          Nat.cast_zero, zero_mul, add_zero]
        have h1 : d2 (2 * u) (g2 (2 * u) (k + 1) + ((1 : ℕ) : ℤ) * triNum (2 * u)) = k + 2 :=
          d2_even_eq_of_bounds u (p := k + 2) (q := k + 1) (by omega) 1
            (by have hcast2 : ((k + 2 - 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
                rw [hcast2]; push_cast; omega)
            (by push_cast; omega)
        rw [h1, d3_even_mid_case hu (k + 1) (by omega)
          (by push_cast at hbound_le ⊢; exact hbound_le)]
        ring

private lemma d3_odd_mid_case {u : ℕ} (hu : 1 ≤ u) (K : ℕ) (hK : 1 ≤ K)
    (hbound : 6 * (K : ℤ) - 3 ≤ 2 * (u : ℤ) + 1) :
    d3 (2 * u + 1) (g2 (2 * u + 1) (2 * K)) = K * (K + 1) + K := by
  have hn : 0 < 2 * u + 1 := by omega
  have hK0 : 0 ≤ g2 (2 * u + 1) (2 * K) := g2_two_mul_add_one_nonneg hu (2 * K)
  have h0 : 0 ≤ g2 (2 * u + 1) 0 := g2_two_mul_add_one_nonneg hu 0
  have hJlt : g2 (2 * u + 1) 0 < g2 (2 * u + 1) (2 * K) + (-(K : ℤ)) * triNum (2 * u + 1) :=
    (odd_lt_iff u 0 (2 * K) (-K)).mpr (by push_cast; omega)
  have hJ : (K : ℤ) * triNum (2 * u + 1) ≤ g2 (2 * u + 1) (2 * K) := by linarith
  have htail : g2 (2 * u + 1) (2 * K) - ((K + 1 : ℕ) : ℤ) * triNum (2 * u + 1) ≤
      g2 (2 * u + 1) 0 := by
    rw [show g2 (2 * u + 1) (2 * K) - ((K + 1 : ℕ) : ℤ) * triNum (2 * u + 1) =
        g2 (2 * u + 1) (2 * K) + (-((K + 1 : ℕ) : ℤ)) * triNum (2 * u + 1) from by ring,
      odd_le_iff]
    push_cast
    nlinarith
  rw [d3_g2_eq_sum_Iic hn (2 * K) K hK0 hJ htail]
  have hcongr : ∑ l ∈ Finset.Icc 1 K,
      d2 (2 * u + 1) (g2 (2 * u + 1) (2 * K) - (l : ℤ) * triNum (2 * u + 1)) =
      ∑ l ∈ Finset.Icc 1 K, (2 * K - 2 * l + 1) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hsub : g2 (2 * u + 1) (2 * K) - (l : ℤ) * triNum (2 * u + 1) =
        g2 (2 * u + 1) (2 * K) + (-(l : ℤ)) * triNum (2 * u + 1) := by ring
    rw [hsub]
    exact d2_odd_eq_of_bounds u (p := 2 * K - 2 * l + 1) (q := 2 * K) (by omega) (-(l : ℤ))
      (by have hcast1 : ((2 * K - 2 * l + 1 - 1 : ℕ) : ℤ) = 2 * (K : ℤ) - 2 * l := by omega
          rw [hcast1]; push_cast; nlinarith)
      (by have hcast1 : ((2 * K - 2 * l + 1 : ℕ) : ℤ) = 2 * (K : ℤ) - 2 * l + 1 := by omega
          rw [hcast1]; push_cast; nlinarith)
  rw [hcongr, sum_Icc_odd_desc]

private lemma d3_odd_top_case {u : ℕ} (hu : 1 ≤ u) (K : ℕ) (hK : 1 ≤ K)
    (hbound : 6 * (K : ℤ) + 3 ≤ 2 * (u : ℤ) + 1) :
    d3 (2 * u + 1) (g2 (2 * u + 1) (2 * K + 1)) = K * (K + 1) + (2 * K + 1) := by
  have hn : 0 < 2 * u + 1 := by omega
  have hK0 : 0 ≤ g2 (2 * u + 1) (2 * K + 1) := g2_two_mul_add_one_nonneg hu (2 * K + 1)
  have h1pos : 0 ≤ g2 (2 * u + 1) 1 := g2_two_mul_add_one_nonneg hu 1
  have hJlt : g2 (2 * u + 1) 1 <
      g2 (2 * u + 1) (2 * K + 1) + (-(K : ℤ)) * triNum (2 * u + 1) := by
    rw [odd_lt_iff]
    push_cast
    ring_nf
    omega
  have hJ : (K : ℤ) * triNum (2 * u + 1) ≤ g2 (2 * u + 1) (2 * K + 1) := by linarith
  have htail : g2 (2 * u + 1) (2 * K + 1) - ((K + 1 : ℕ) : ℤ) * triNum (2 * u + 1) ≤
      g2 (2 * u + 1) 0 := by
    rw [show g2 (2 * u + 1) (2 * K + 1) - ((K + 1 : ℕ) : ℤ) * triNum (2 * u + 1) =
        g2 (2 * u + 1) (2 * K + 1) + (-((K + 1 : ℕ) : ℤ)) * triNum (2 * u + 1) from by ring,
      odd_le_iff]
    push_cast
    nlinarith
  rw [d3_g2_eq_sum_Iic hn (2 * K + 1) K hK0 hJ htail]
  have hcongr : ∑ l ∈ Finset.Icc 1 K,
      d2 (2 * u + 1) (g2 (2 * u + 1) (2 * K + 1) - (l : ℤ) * triNum (2 * u + 1)) =
      ∑ l ∈ Finset.Icc 1 K, (2 * K - 2 * l + 2) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hsub : g2 (2 * u + 1) (2 * K + 1) - (l : ℤ) * triNum (2 * u + 1) =
        g2 (2 * u + 1) (2 * K + 1) + (-(l : ℤ)) * triNum (2 * u + 1) := by ring
    rw [hsub]
    exact d2_odd_eq_of_bounds u (p := 2 * K - 2 * l + 2) (q := 2 * K + 1) (by omega) (-(l : ℤ))
      (by have hcast1 : ((2 * K - 2 * l + 2 - 1 : ℕ) : ℤ) = 2 * (K : ℤ) - 2 * l + 1 := by omega
          rw [hcast1]; push_cast; nlinarith)
      (by have hcast1 : ((2 * K - 2 * l + 2 : ℕ) : ℤ) = 2 * (K : ℤ) - 2 * l + 2 := by omega
          rw [hcast1]; push_cast; nlinarith)
  rw [hcongr, sum_Icc_even_desc]

private lemma d3_block_odd_succ {k : ℕ}
    (ih : ∀ i ≤ 2 * k + 1, ∀ {n : ℕ}, 0 < n → boundOK n (k * (k + 1) + i) →
      d3 n (g2 n (if Even n then xEven (k * (k + 1) + i) else xOdd (k * (k + 1) + i)) +
          ((if Even n then yEven (k * (k + 1) + i) else yOdd (k * (k + 1) + i) : ℕ) : ℤ) *
            triNum n) = k * (k + 1) + i)
    {i u : ℕ} (hi : i ≤ 2 * (k + 1) + 1)
    (hok : boundOK (2 * u + 1) ((k + 1) * (k + 2) + i)) :
    d3 (2 * u + 1)
        (g2 (2 * u + 1) (xOdd ((k + 1) * (k + 2) + i)) +
          (yOdd ((k + 1) * (k + 2) + i) : ℤ) * triNum (2 * u + 1)) =
      (k + 1) * (k + 2) + i := by
  have hkk : (k + 1) * (k + 2) = (k + 1) * ((k + 1) + 1) := rfl
  rw [hkk] at hok ⊢
  have hn : 0 < 2 * u + 1 := by omega
  have hodd : Odd (2 * u + 1) := ⟨u, rfl⟩
  have hnot : ¬ Even (2 * u + 1) := Nat.not_even_iff_odd.mpr hodd
  have hbound_le : oddBound ((k + 1) * ((k + 1) + 1) + i) ≤ 2 * (u : ℤ) + 1 :=
    boundOK_odd_le hok hodd
  rw [oddBound_add_block_eq hi] at hbound_le
  have hu : 1 ≤ u := by
    split_ifs at hbound_le <;> omega
  rw [xOdd_add_block_eq hi, yOdd_add_block_eq hi]
  by_cases hik : i < k + 1
  · have hik_le : i ≤ k + 1 := hik.le
    have hi2K : i ≤ 2 * (k + 1) := by omega
    rw [ite_eq_left hik_le, ite_eq_left hik_le]
    rw [ite_eq_left hi2K] at hbound_le
    have hlt_gt : 6 * ((k + 1 : ℕ) : ℤ) - 6 * i - 3 < 2 * (u : ℤ) + 1 := by
      by_cases hi0 : i = 0
      · subst hi0
        have hsB : specialB ((k + 1) * ((k + 1) + 1) + 0) :=
          ⟨k + 1, by omega, Or.inr (by ring)⟩
        have hstr := boundOK_odd_lt hok hodd hsB
        rw [oddBound_add_block_eq hi, ite_eq_left hi2K] at hstr
        push_cast at hstr ⊢
        omega
      · push_cast at hbound_le ⊢; omega
    rw [d3_add_mul_step hn (2 * i) (g2_two_mul_add_one_nonneg hu (2 * i))
      (by omega : 1 ≤ k + 1 - i)]
    have h1 := d2_odd_eq_of_bounds u (p := 2 * (k + 1)) (q := 2 * i) (by omega)
      ((k + 1 - i : ℕ) : ℤ)
      (by have hcast1 : ((2 * (k + 1) - 1 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) - 1 := by omega
          have hcast2 : ((k + 1 - i : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) - i := by omega
          rw [hcast1, hcast2]; push_cast at hlt_gt ⊢; nlinarith)
      (by have hcast2 : ((k + 1 - i : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) - i := by omega
          rw [hcast2]; push_cast; nlinarith)
    have hv_ok : boundOK (2 * u + 1) (k * (k + 1) + i) := by
      refine ⟨fun he ↦ absurd he hnot, fun _ ↦ ⟨fun _ ↦ ?_, ?_⟩⟩
      · rw [oddBound_add_block_eq (by omega : i ≤ 2 * k + 1)]
        split_ifs <;> push_cast at hbound_le ⊢ <;> omega
      · rw [oddBound_add_block_eq (by omega : i ≤ 2 * k + 1)]
        split_ifs <;> push_cast at hbound_le ⊢ <;> omega
    have hih := ih i (by omega) hn hv_ok
    have hsub : k + 1 - i - 1 = k - i := by omega
    simp only [hnot, ↓reduceIte, xOdd_add_block_eq (by omega : i ≤ 2 * k + 1),
      yOdd_add_block_eq (by omega : i ≤ 2 * k + 1), show i ≤ k by omega] at hih
    rw [h1, hsub, hih]
    ring
  · have hge : k + 1 ≤ i := Nat.not_lt.mp hik
    rcases eq_or_lt_of_le hge with rfl | hgt
    · have hi2K : k + 1 ≤ 2 * (k + 1) := by omega
      rw [ite_eq_left hi2K] at hbound_le
      simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      exact d3_odd_mid_case hu (k + 1) (by omega) (by push_cast at hbound_le ⊢; exact hbound_le)
    · have hnot_le : ¬ (i ≤ k + 1) := by omega
      rw [ite_eq_right hnot_le, ite_eq_right hnot_le]
      rcases lt_or_eq_of_le hi with hlt_top | rfl
      · have hi2K : i ≤ 2 * (k + 1) := by omega
        rw [ite_eq_left hi2K] at hbound_le
        have hlt_gt : 3 * (4 * ((k + 1 : ℕ) : ℤ) - 2 * i + 1) < 2 * (u : ℤ) + 1 := by
          by_cases hik1 : i = k + 2
          · subst hik1
            have hsB : specialB ((k + 1) * ((k + 1) + 1) + (k + 2)) :=
              ⟨k + 2, by omega, Or.inl (by ring)⟩
            have hstr := boundOK_odd_lt hok hodd hsB
            rw [oddBound_add_block_eq hi, ite_eq_left hi2K] at hstr
            push_cast at hstr ⊢
            omega
          · push_cast at hbound_le ⊢; omega
        rw [d3_add_mul_step hn (2 * (i - (k + 1)) - 1) (g2_two_mul_add_one_nonneg hu _)
          (by omega : 1 ≤ 2 * (k + 1) + 1 - i)]
        have h1 := d2_odd_eq_of_bounds u (p := 2 * (k + 1) + 1) (q := 2 * (i - (k + 1)) - 1)
          (by omega) ((2 * (k + 1) + 1 - i : ℕ) : ℤ)
          (by have hcast1 : ((2 * (i - (k + 1)) - 1 : ℕ) : ℤ) =
                2 * (i : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 1 := by omega
              have hcast2 : ((2 * (k + 1) + 1 - i : ℕ) : ℤ) =
                2 * ((k + 1 : ℕ) : ℤ) + 1 - i := by omega
              have hcast3 : ((2 * (k + 1) + 1 - 1 : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) := by omega
              rw [hcast1, hcast2, hcast3]; push_cast at hlt_gt ⊢; nlinarith)
          (by have hcast1 : ((2 * (i - (k + 1)) - 1 : ℕ) : ℤ) =
                2 * (i : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 1 := by omega
              have hcast2 : ((2 * (k + 1) + 1 - i : ℕ) : ℤ) =
                2 * ((k + 1 : ℕ) : ℤ) + 1 - i := by omega
              rw [hcast1, hcast2]; push_cast; nlinarith)
        have hv_ok : boundOK (2 * u + 1) (k * (k + 1) + (i - 1)) := by
          refine ⟨fun he ↦ absurd he hnot, fun _ ↦ ⟨fun hsB ↦ ?_, ?_⟩⟩
          · rw [oddBound_add_block_eq (by omega : i - 1 ≤ 2 * k + 1)]
            split_ifs with hil
            · push_cast at hbound_le ⊢; omega
            · by_cases hk0 : k = 0
              · have hi2 : i = 2 := by omega
                subst hk0
                subst hi2
                have hsB_top : specialB ((0 + 1) * ((0 + 1) + 1) + 2) :=
                  ⟨2, by omega, Or.inl (by decide)⟩
                have hstr := boundOK_odd_lt hok hodd hsB_top
                rw [oddBound_add_block_eq hi, ite_eq_left hi2K] at hstr
                omega
              · exfalso
                exact not_specialB_of_gt_succ (by omega) (by omega) hsB
          · rw [oddBound_add_block_eq (by omega : i - 1 ≤ 2 * k + 1)]
            split_ifs <;> push_cast at hbound_le ⊢ <;> omega
        have hih := ih (i - 1) (by omega) hn hv_ok
        have hnot_le' : ¬ (i - 1 ≤ k) := by omega
        have hx_eq : 2 * (i - 1 - k) - 1 = 2 * (i - (k + 1)) - 1 := by omega
        have hy_eq : 2 * (k + 1) + 1 - i - 1 = 2 * k + 1 - (i - 1) := by omega
        simp only [hnot, ↓reduceIte, xOdd_add_block_eq (by omega : i - 1 ≤ 2 * k + 1),
          yOdd_add_block_eq (by omega : i - 1 ≤ 2 * k + 1), hnot_le', hx_eq] at hih
        rw [h1, hy_eq, hih]
        zify [show 1 ≤ i by omega]
        ring
      · have hnot2K : ¬ (2 * (k + 1) + 1 ≤ 2 * (k + 1)) := by omega
        rw [ite_eq_right hnot2K] at hbound_le
        have hsub1 : 2 * (2 * (k + 1) + 1 - (k + 1)) - 1 = 2 * (k + 1) + 1 := by omega
        have hsub2 : 2 * (k + 1) + 1 - (2 * (k + 1) + 1) = 0 := by omega
        rw [hsub1, hsub2, Nat.cast_zero, zero_mul, add_zero]
        exact d3_odd_top_case hu (k + 1) (by omega) (by push_cast at hbound_le ⊢; exact hbound_le)

private lemma d3_block_eval (k : ℕ) :
    ∀ i ≤ 2 * k + 1, ∀ {n : ℕ}, 0 < n → boundOK n (k * (k + 1) + i) →
      d3 n (g2 n (if Even n then xEven (k * (k + 1) + i) else xOdd (k * (k + 1) + i)) +
          ((if Even n then yEven (k * (k + 1) + i) else yOdd (k * (k + 1) + i) : ℕ) : ℤ) *
            triNum n) = k * (k + 1) + i := by
  induction k with
  | zero =>
    intro i hi n hn hok
    rw [Nat.zero_mul, Nat.zero_add] at hok ⊢
    exact d3_block_base hi hn hok
  | succ k ih =>
    intro i hi n hn hok
    rcases Nat.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have h2u : u + u = 2 * u := by omega
      rw [h2u] at hn hok ⊢
      have hu : 1 ≤ u := by omega
      have hev : Even (2 * u) := ⟨u, by omega⟩
      simp only [hev, ↓reduceIte]
      exact d3_block_even_succ ih hi hu hok
    · have hnot : ¬ Even (2 * u + 1) := fun ⟨m, hm⟩ ↦ by omega
      simp only [hnot, ↓reduceIte]
      exact d3_block_odd_succ ih hi hok

private lemma denumerant_tri_reduced_eval_of_boundOK {n s : ℕ} (hn : 0 < n) (hok : boundOK n s) :
    Nat.denumerant ![triNum n, triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n]
        (Nat.genFrobenius ![triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n]
            (if Even n then xEven s else xOdd s) +
          ((if Even n then yEven s else yOdd s : ℕ) : ℤ) * triNum n) = s := by
  have h := d3_block_eval (blockIdx s) (blockRem s) (blockRem_le s) hn
    (by rwa [blockIdx_add_blockRem])
  rwa [blockIdx_add_blockRem] at h

/-- Exact three-variable denumerant evaluation for the reduced triangular triple
`(triNum n, triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n)` at the shifted two-variable
generalized Frobenius value `g(a_n, b_n; x_s) + y_s * triNum n` under the strict threshold
bounds `evenBound s < n` (even `n`) and `oddBound s < n` (odd `n`). -/
theorem denumerant_tri_reduced_eval {n s : ℕ} (hn : 0 < n)
    (heven : Even n → evenBound s < (n : ℤ))
    (hodd : Odd n → oddBound s < (n : ℤ)) :
    Nat.denumerant ![triNum n, triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n]
        (Nat.genFrobenius ![triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n]
            (if Even n then xEven s else xOdd s) +
          ((if Even n then yEven s else yOdd s : ℕ) : ℤ) * triNum n) = s :=
  denumerant_tri_reduced_eval_of_boundOK hn
    ⟨fun he ↦ ⟨fun _ ↦ heven he, (heven he).le⟩,
     fun ho ↦ ⟨fun _ ↦ hodd ho, (hodd ho).le⟩⟩

/-- Boundary extension of `denumerant_tri_reduced_eval` to the non-strict threshold bounds
`evenBound s ≤ n` (even `n`) and `oddBound s ≤ n` (odd `n`) when `¬ specialB s`. -/
theorem denumerant_tri_reduced_eval_of_not_specialB {n s : ℕ} (hs : ¬ specialB s) (hn : 0 < n)
    (heven : Even n → evenBound s ≤ (n : ℤ))
    (hodd : Odd n → oddBound s ≤ (n : ℤ)) :
    Nat.denumerant ![triNum n, triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n]
        (Nat.genFrobenius ![triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n]
            (if Even n then xEven s else xOdd s) +
          ((if Even n then yEven s else yOdd s : ℕ) : ℤ) * triNum n) = s :=
  denumerant_tri_reduced_eval_of_boundOK hn
    ⟨fun he ↦ ⟨fun hsB ↦ absurd hsB hs, heven he⟩,
     fun ho ↦ ⟨fun hsB ↦ absurd hsB hs, hodd ho⟩⟩

/-- Exact formula for the reduced three-variable generalized Frobenius number
`Nat.genFrobenius ![triNum n, triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n] s` in terms
of the two-variable generalized Frobenius number at `x_s` plus `y_s * triNum n`, under strict
threshold bounds `evenBound s < n` (even `n`) and `oddBound s < n` (odd `n`). -/
theorem genFrobenius_tri_reduced_eq {n s : ℕ} (hn : 0 < n)
    (heven : Even n → evenBound s < (n : ℤ))
    (hodd : Odd n → oddBound s < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n] s =
      Nat.genFrobenius ![triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n]
          (if Even n then xEven s else xOdd s) +
        ((if Even n then yEven s else yOdd s : ℕ) : ℤ) * triNum n :=
  genFrobenius_vecThree_eq_of_denumerant_eq (triNum_pos hn) (triNum_succ_div_triGcd_pos n)
    (triNum_succ_succ_div_triGcd_pos n) (coprime_triNum_div_triGcd n)
    (triNum_div_triGcd_dvd_triNum n) _ _ s (denumerant_tri_reduced_eval hn heven hodd)

/-- Boundary extension of `genFrobenius_tri_reduced_eq` to the non-strict threshold bounds
`evenBound s ≤ n` (even `n`) and `oddBound s ≤ n` (odd `n`) when `¬ specialB s`. -/
theorem genFrobenius_tri_reduced_eq_of_not_specialB {n s : ℕ} (hs : ¬ specialB s) (hn : 0 < n)
    (heven : Even n → evenBound s ≤ (n : ℤ))
    (hodd : Odd n → oddBound s ≤ (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n] s =
      Nat.genFrobenius ![triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n]
          (if Even n then xEven s else xOdd s) +
        ((if Even n then yEven s else yOdd s : ℕ) : ℤ) * triNum n :=
  genFrobenius_vecThree_eq_of_denumerant_eq (triNum_pos hn) (triNum_succ_div_triGcd_pos n)
    (triNum_succ_succ_div_triGcd_pos n) (coprime_triNum_div_triGcd n)
    (triNum_div_triGcd_dvd_triNum n) _ _ s
    (denumerant_tri_reduced_eval_of_not_specialB hs hn heven hodd)

end Papers.arxiv_2501_08602
