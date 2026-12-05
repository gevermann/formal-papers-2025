module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbora Batíková, Tomáš J. Kepka,
   Petr C. Němec, "Size-minimal combinatorial designs of staircase type", arXiv:2503.14373,
   https://arxiv.org/abs/2503.14373. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_14373/README.md.
-/

public import Papers.arxiv_2503_14373.Preliminaries

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Section 3 (Second Half): Tables, Prime Multiples, and `delta(n) < n / 4`

This module formalizes the second half of Section 3 (Example 3.6, Lemma 3.7, Lemma 3.8,
Observation 3.9, and Proposition 3.10) of Barbora Batíková, Tomáš J. Kepka, and Petr C. Němec,
*Size-minimal combinatorial designs of staircase type* (`arXiv:2503.14373`, Math. Slovaca 76
(2026), 291–301).

## Main declarations

- `Papers.arxiv_2503_14373.example3_6PrintedTable`,
  `Papers.arxiv_2503_14373.example3_6_table_verified`,
  `Papers.arxiv_2503_14373.delta_92_eq_27`,
  `Papers.arxiv_2503_14373.example3_6_counterexample`,
  `Papers.arxiv_2503_14373.example3_6_literal_false`: Example 3.6 table and `n = 92` typo.
- `Papers.arxiv_2503_14373.delta_lt_div_four_iff_of_le_111`,
  `Papers.arxiv_2503_14373.delta_eq_div_four_iff_of_le_111`: Lemma 3.7.
- `Papers.arxiv_2503_14373.le_64_and_delta_le_div_four_of_eps_ge_eight`,
  `Papers.arxiv_2503_14373.delta_lt_div_four_of_eps_ge_eight`: Lemma 3.8.
- `Papers.arxiv_2503_14373.obs3_9_i` through `Papers.arxiv_2503_14373.obs3_9_xv`:
  Observation 3.9 (all fifteen clauses).
- `Papers.arxiv_2503_14373.delta_lt_div_four_iff`,
  `Papers.arxiv_2503_14373.delta_eq_div_four_iff`: Proposition 3.10.

## Source correspondence

- `main.tex`, Section 3 (`main.tex:118-236`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14373

/-! ### 0. Fast Certified Pure-`Nat` Evaluation for Bounded `eps`, `delta`, and Primality -/

/-- Pure-`Nat` structural loop checking that no `d'` with `d ≤ d'` and `d' * d' ≤ n` divides `n`
(given `fuel ≥ n + 1 - d`). Avoids `Nat.sqrt` which is opaque across module boundaries. -/
def checkNoDivSq (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true
    else (n % d != 0) && checkNoDivSq n fuel (d + 1)

theorem checkNoDivSq_sound {n : ℕ} :
    ∀ (fuel start d : ℕ), checkNoDivSq n fuel start = true →
      start ≤ d → d * d ≤ n → d < start + fuel → n % d ≠ 0
  | 0, _, _, _, hle, _, hlt => by omega
  | fuel + 1, start, d, h, hle, hsq, hlt => by
    unfold checkNoDivSq at h
    split_ifs at h with hstop
    · have h1 : start * start ≤ d * d := Nat.mul_le_mul hle hle
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases eq_or_lt_of_le hle with rfl | hgt
      · exact h.1
      · exact checkNoDivSq_sound fuel (start + 1) d h.2 hgt hsq (by omega)

theorem checkNoDivSq_complete {n : ℕ} (hnd : ∀ d, 2 ≤ d → d * d ≤ n → n % d ≠ 0) :
    ∀ (fuel start : ℕ), 2 ≤ start → checkNoDivSq n fuel start = true
  | 0, _, _ => rfl
  | fuel + 1, start, h2 => by
    unfold checkNoDivSq
    split_ifs with hstop
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hnd start h2 (by omega), checkNoDivSq_complete hnd fuel (start + 1) (by omega)⟩

/-- Fast computable certificate that `e = eps n` for `n ≥ 1`. -/
def checkEpsCert (n e : ℕ) : Bool :=
  decide (0 < n) && decide (1 ≤ e) && (n % e == 0) && decide (e * e ≤ n) &&
    checkNoDivSq n n (e + 1)

/-- Soundness of `checkEpsCert`: if `checkEpsCert n e = true`, then `eps n = e` and
`delta n = e + n / e`. -/
theorem eps_and_delta_of_checkEpsCert {n e : ℕ} (h : checkEpsCert n e = true) :
    eps n = e ∧ delta n = e + n / e := by
  unfold checkEpsCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hn, he1⟩, hmod⟩, hsq⟩, hnodiv⟩
  have hdvd : e ∣ n := Nat.dvd_of_mod_eq_zero hmod
  have he_eq : eps n = e := by
    refine le_antisymm ?_ (le_eps hn hdvd (by simpa [sq] using hsq))
    rw [eps_le_iff hn]
    intro d hd_dvd hd_sq
    have hd_le_n : d ≤ n := Nat.le_of_dvd hn hd_dvd
    by_contra hgt
    have hne := checkNoDivSq_sound n (e + 1) d hnodiv (by omega)
      (by simpa [sq] using hd_sq) (by omega)
    exact hne (Nat.mod_eq_zero_of_dvd hd_dvd)
  exact ⟨he_eq, by rw [delta_eq_eps_add_div hn, he_eq]⟩

/-- Auxiliary structural loop for `epsFast`. -/
def epsFastAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, best => best
  | fuel + 1, d, best =>
    if n < d * d then best
    else epsFastAux n fuel (d + 1) (if n % d == 0 then d else best)

/-- Fast pure-`Nat` `eps` evaluator over `1 ≤ d` with `d * d ≤ n`. -/
def epsFast (n : ℕ) : ℕ :=
  epsFastAux n n 1 0

/-- Fast pure-`Nat` `delta` evaluator `e + n / e`. -/
def deltaFast (n : ℕ) : ℕ :=
  let e := epsFast n
  e + n / e

/-- Fast pure-`Nat` trial-division primality test (stops as soon as `n < d * d`). -/
def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && checkNoDivSq n n 2

theorem isPrimeFast_iff {n : ℕ} : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hn2, hnodiv⟩
    by_contra hnp
    set d := n.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd2 : 2 ≤ d := hd_prime.two_le
    have hd_sq : d ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)
    have hne := checkNoDivSq_sound n 2 d hnodiv hd2 (by simpa [sq] using hd_sq) (by omega)
    exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, checkNoDivSq_complete (fun d hd2 hsq hmod ↦ ?_) n 2 le_rfl⟩
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · nlinarith

private lemma checkEpsCert_1_64 :
    (List.range' 1 64).all (fun n ↦ checkEpsCert n (epsFast n)) = true := by
  decide

private lemma checkEpsCert_65_128 :
    (List.range' 65 64).all (fun n ↦ checkEpsCert n (epsFast n)) = true := by
  decide

private lemma checkEpsCert_129_192 :
    (List.range' 129 64).all (fun n ↦ checkEpsCert n (epsFast n)) = true := by
  decide

private lemma checkEpsCert_193_256 :
    (List.range' 193 64).all (fun n ↦ checkEpsCert n (epsFast n)) = true := by
  decide

lemma eps_eq_epsFast_of_le_256 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 256) :
    eps n = epsFast n ∧ delta n = deltaFast n := by
  have hall : checkEpsCert n (epsFast n) = true := by
    rcases le_or_gt n 64 with h64 | h64
    · exact List.all_eq_true.mp checkEpsCert_1_64 n
        (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
    · rcases le_or_gt n 128 with h128 | h128
      · exact List.all_eq_true.mp checkEpsCert_65_128 n
          (List.mem_range'.mpr ⟨n - 65, by omega, by omega⟩)
      · rcases le_or_gt n 192 with h192 | h192
        · exact List.all_eq_true.mp checkEpsCert_129_192 n
            (List.mem_range'.mpr ⟨n - 129, by omega, by omega⟩)
        · exact List.all_eq_true.mp checkEpsCert_193_256 n
            (List.mem_range'.mpr ⟨n - 193, by omega, by omega⟩)
  obtain ⟨he, hd⟩ := eps_and_delta_of_checkEpsCert hall
  exact ⟨he, hd⟩

/-! ### 1. Example 3.6 (`main.tex:118-184`): Explicit Table for `1 ≤ n ≤ 111` -/

/-- Exact 111-column table `(n, eps(n), n / eps(n), delta(n), ⌊n / 4⌋)` as printed in
Example 3.6 (`main.tex:122-183`). -/
def example3_6PrintedTable : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 2, 0), (2, 1, 2, 3, 0), (3, 1, 3, 4, 0), (4, 2, 2, 4, 1),
   (5, 1, 5, 6, 1), (6, 2, 3, 5, 1), (7, 1, 7, 8, 1), (8, 2, 4, 6, 2),
   (9, 3, 3, 6, 2), (10, 2, 5, 7, 2), (11, 1, 11, 12, 2), (12, 3, 4, 7, 3),
   (13, 1, 13, 14, 3), (14, 2, 7, 9, 3), (15, 3, 5, 8, 3), (16, 4, 4, 8, 4),
   (17, 1, 17, 18, 4), (18, 3, 6, 9, 4), (19, 1, 19, 20, 4), (20, 4, 5, 9, 5),
   (21, 3, 7, 10, 5), (22, 2, 11, 13, 5), (23, 1, 23, 24, 5), (24, 4, 6, 10, 6),
   (25, 5, 5, 10, 6), (26, 2, 13, 15, 6), (27, 3, 9, 12, 6), (28, 4, 7, 11, 7),
   (29, 1, 29, 30, 7), (30, 5, 6, 11, 7), (31, 1, 31, 32, 7), (32, 4, 8, 12, 8),
   (33, 3, 11, 14, 8), (34, 2, 17, 19, 8), (35, 5, 7, 12, 8), (36, 6, 6, 12, 9),
   (37, 1, 37, 38, 9), (38, 2, 19, 21, 9), (39, 3, 13, 16, 9), (40, 5, 8, 13, 10),
   (41, 1, 41, 42, 10), (42, 6, 7, 13, 10), (43, 1, 43, 44, 10), (44, 4, 11, 15, 11),
   (45, 5, 9, 14, 11), (46, 2, 23, 25, 11), (47, 1, 47, 48, 11), (48, 6, 8, 14, 12),
   (49, 7, 7, 14, 12), (50, 5, 10, 15, 12), (51, 3, 17, 20, 12), (52, 4, 13, 17, 13),
   (53, 1, 53, 54, 13), (54, 6, 9, 15, 13), (55, 5, 11, 16, 13), (56, 7, 8, 15, 14),
   (57, 3, 19, 22, 14), (58, 2, 29, 31, 14), (59, 1, 59, 60, 14), (60, 6, 10, 16, 15),
   (61, 1, 61, 62, 15), (62, 2, 31, 33, 15), (63, 7, 9, 16, 15), (64, 8, 8, 16, 16),
   (65, 5, 13, 18, 16), (66, 6, 11, 17, 16), (67, 1, 67, 68, 16), (68, 4, 17, 21, 17),
   (69, 3, 23, 26, 17), (70, 7, 10, 17, 17), (71, 1, 71, 72, 17), (72, 8, 9, 17, 18),
   (73, 1, 73, 74, 18), (74, 2, 37, 39, 18), (75, 5, 15, 20, 18), (76, 4, 19, 23, 19),
   (77, 7, 11, 18, 19), (78, 6, 13, 19, 19), (79, 1, 79, 80, 19), (80, 8, 10, 18, 20),
   (81, 9, 9, 18, 20), (82, 2, 41, 43, 20), (83, 1, 83, 84, 20), (84, 7, 12, 19, 21),
   (85, 5, 17, 22, 21), (86, 2, 43, 45, 21), (87, 3, 29, 32, 21), (88, 8, 11, 19, 22),
   (89, 1, 89, 90, 22), (90, 9, 10, 19, 22), (91, 7, 13, 20, 22), (92, 4, 23, 24, 23),
   (93, 3, 31, 34, 23), (94, 2, 47, 49, 23), (95, 5, 19, 24, 23), (96, 8, 12, 20, 24),
   (97, 1, 97, 98, 24), (98, 7, 14, 21, 24), (99, 9, 11, 20, 24), (100, 10, 10, 20, 25),
   (101, 1, 101, 102, 25), (102, 6, 17, 23, 25), (103, 1, 103, 104, 25), (104, 8, 13, 21, 26),
   (105, 7, 15, 22, 26), (106, 2, 53, 55, 26), (107, 1, 107, 108, 26), (108, 9, 12, 21, 27),
   (109, 1, 109, 110, 27), (110, 10, 11, 21, 27), (111, 3, 37, 40, 27)]

/-- Example 3.6 (`main.tex:122-183`): `example3_6PrintedTable` has `111` entries covering
`1 ≤ n ≤ 111`. -/
theorem example3_6PrintedTable_length :
    example3_6PrintedTable.length = 111 ∧
      example3_6PrintedTable.map Prod.fst = List.range' 1 111 := by
  decide

private lemma example3_6_fast_ok :
    example3_6PrintedTable.all (fun row ↦
      decide (1 ≤ row.1 ∧ row.1 ≤ 111) &&
      (epsFast row.1 == row.2.1) &&
      (row.1 / epsFast row.1 == row.2.2.1) &&
      (row.1 / 4 == row.2.2.2.2) &&
      (row.1 == 92 || deltaFast row.1 == row.2.2.2.1)) = true := by
  decide

/-- Example 3.6 (`main.tex:122-183`): every entry `(n, e, q, d, f)` in the table satisfies
`eps n = e`, `n / eps n = q`, `n / 4 = f`, and (for `n ≠ 92`) `delta n = d`. -/
theorem example3_6_table_verified :
    ∀ row ∈ example3_6PrintedTable,
      eps row.1 = row.2.1 ∧
        row.1 / eps row.1 = row.2.2.1 ∧
        row.1 / 4 = row.2.2.2.2 ∧
        (row.1 ≠ 92 → delta row.1 = row.2.2.2.1) := by
  intro row hmem
  have h := List.all_eq_true.mp example3_6_fast_ok row hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hn1, hn111⟩, he⟩, hq⟩, hf⟩, hd_or⟩
  obtain ⟨he_eq, hd_eq⟩ := eps_eq_epsFast_of_le_256 hn1 (by omega)
  refine ⟨by rw [he_eq, he], by rw [he_eq, hq], hf, fun hne ↦ ?_⟩
  rcases hd_or with h92 | hd
  · exact absurd h92 hne
  · rw [hd_eq, hd]

/-- Repaired cell in Example 3.6 (`main.tex:172`): `eps 92 = 4`, `92 / eps 92 = 23`, and
`delta 92 = 27` (rather than the printed `24`). -/
theorem delta_92_eq_27 : eps 92 = 4 ∧ 92 / eps 92 = 23 ∧ delta 92 = 27 := by
  obtain ⟨he, hd⟩ := eps_and_delta_of_checkEpsCert (n := 92) (e := 4) (by decide)
  refine ⟨he, ?_, ?_⟩
  · rw [he]
  · rw [hd]

/-- Explicit counterexample witness for the `n = 92` cell of Example 3.6 (`main.tex:172`). -/
theorem example3_6_counterexample :
    ∃ row ∈ example3_6PrintedTable, row.1 = 92 ∧ delta row.1 ≠ row.2.2.2.1 := by
  refine ⟨(92, 4, 23, 24, 23), by decide, rfl, ?_⟩
  rw [delta_92_eq_27.2.2]
  decide

/-- Disproof of the unedited `delta` row of Example 3.6 (`main.tex:172`) due to
`delta 92 = 27 ≠ 24`. -/
theorem example3_6_literal_false :
    ¬ (∀ row ∈ example3_6PrintedTable, delta row.1 = row.2.2.2.1) := by
  intro h
  obtain ⟨row, hmem, _, hne⟩ := example3_6_counterexample
  exact hne (h row hmem)

/-! ### 2. Lemma 3.7 (`main.tex:185-187`) and Lemma 3.8 (`main.tex:191-193`) -/

private lemma real_delta_lt_div_four_iff {n : ℕ} :
    ((delta n : ℝ) < (n : ℝ) / 4) ↔ 4 * delta n < n := by
  constructor
  · intro h
    have h4 : (4 * delta n : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h4
  · intro h
    have h4 : ((4 * delta n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast h
    push_cast at h4
    linarith

private lemma real_delta_eq_div_four_iff {n : ℕ} :
    ((delta n : ℝ) = (n : ℝ) / 4) ↔ 4 * delta n = n := by
  constructor
  · intro h
    have h4 : (4 * delta n : ℝ) = (n : ℝ) := by linarith
    exact_mod_cast h4
  · intro h
    have h4 : ((4 * delta n : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h
    push_cast at h4
    linarith

private lemma lemma3_7_i_fast :
    (List.range' 1 111).all (fun m ↦
      decide (4 * deltaFast m < m ↔
        m ∈ ({70, 72, 77, 78, 80, 81, 84, 88, 90, 91, 96, 98, 99, 100,
          102, 104, 105, 108, 110} : Finset ℕ))) = true := by
  decide

/-- Lemma 3.7(i) integer form (`main.tex:186`): for `1 ≤ n ≤ 111`, `4 * delta n < n` holds iff
`n` belongs to the 19-element set `{70, 72, ..., 110}`. -/
theorem four_mul_delta_lt_iff_of_le_111 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 111) :
    4 * delta n < n ↔
      n ∈ ({70, 72, 77, 78, 80, 81, 84, 88, 90, 91, 96, 98, 99, 100,
        102, 104, 105, 108, 110} : Finset ℕ) := by
  obtain ⟨_, hd⟩ := eps_eq_epsFast_of_le_256 hn1 (by omega)
  rw [hd]
  have hall := List.all_eq_true.mp lemma3_7_i_fast n
    (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  exact of_decide_eq_true hall

/-- Lemma 3.7(i) (`main.tex:186`): for `1 ≤ n ≤ 111`, `(delta n : ℝ) < (n : ℝ) / 4` holds iff
`n` belongs to the 19-element set `{70, 72, ..., 110}`. -/
theorem delta_lt_div_four_iff_of_le_111 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 111) :
    (delta n : ℝ) < (n : ℝ) / 4 ↔
      n ∈ ({70, 72, 77, 78, 80, 81, 84, 88, 90, 91, 96, 98, 99, 100,
        102, 104, 105, 108, 110} : Finset ℕ) := by
  rw [real_delta_lt_div_four_iff]
  exact four_mul_delta_lt_iff_of_le_111 hn1 hn2

private lemma lemma3_7_ii_fast :
    (List.range' 1 111).all (fun m ↦ decide (4 * deltaFast m = m ↔ m = 64)) = true := by
  decide

/-- Lemma 3.7(ii) integer form (`main.tex:187`): for `1 ≤ n ≤ 111`, `4 * delta n = n` iff
`n = 64`. -/
theorem four_mul_delta_eq_iff_of_le_111 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 111) :
    4 * delta n = n ↔ n = 64 := by
  obtain ⟨_, hd⟩ := eps_eq_epsFast_of_le_256 hn1 (by omega)
  rw [hd]
  have hall := List.all_eq_true.mp lemma3_7_ii_fast n
    (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  exact of_decide_eq_true hall

/-- Lemma 3.7(ii) (`main.tex:187`): for `1 ≤ n ≤ 111`, `(delta n : ℝ) = (n : ℝ) / 4` iff
`n = 64`. -/
theorem delta_eq_div_four_iff_of_le_111 {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 111) :
    (delta n : ℝ) = (n : ℝ) / 4 ↔ n = 64 := by
  rw [real_delta_eq_div_four_iff]
  exact four_mul_delta_eq_iff_of_le_111 hn1 hn2

/-- Lemma 3.8(i) integer form (`main.tex:192`): if `8 ≤ eps n`, then `64 ≤ n` and
`4 * delta n ≤ n`. -/
theorem le_64_and_four_mul_delta_le_of_eps_ge_eight {n : ℕ} (hn : 0 < n) (he : 8 ≤ eps n) :
    64 ≤ n ∧ 4 * delta n ≤ n := by
  have hsq : eps n ^ 2 ≤ n := eps_sq_le hn
  have h64 : 64 ≤ n := by nlinarith
  refine ⟨h64, ?_⟩
  rw [delta_eq_eps_add_div hn]
  have hrs : eps n ≤ n / eps n := eps_le_div_eps hn
  have hmul : eps n * (n / eps n) = n := Nat.mul_div_cancel' (eps_dvd hn)
  nlinarith

/-- Lemma 3.8(i) (`main.tex:192`): if `8 ≤ eps n`, then `64 ≤ n` and
`(delta n : ℝ) ≤ (n : ℝ) / 4`. -/
theorem le_64_and_delta_le_div_four_of_eps_ge_eight {n : ℕ} (hn : 0 < n) (he : 8 ≤ eps n) :
    64 ≤ n ∧ (delta n : ℝ) ≤ (n : ℝ) / 4 := by
  obtain ⟨h64, hle⟩ := le_64_and_four_mul_delta_le_of_eps_ge_eight hn he
  refine ⟨h64, ?_⟩
  have hR : ((4 * delta n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  push_cast at hR
  linarith

/-- Lemma 3.8(ii) integer form (`main.tex:193`): if `65 ≤ n` and `8 ≤ eps n`, then
`4 * delta n < n`. -/
theorem four_mul_delta_lt_of_eps_ge_eight {n : ℕ} (hn : 65 ≤ n) (he : 8 ≤ eps n) :
    4 * delta n < n := by
  have hn0 : 0 < n := by omega
  rw [delta_eq_eps_add_div hn0]
  have hrs : eps n ≤ n / eps n := eps_le_div_eps hn0
  have hmul : eps n * (n / eps n) = n := Nat.mul_div_cancel' (eps_dvd hn0)
  rcases eq_or_lt_of_le he with heq8 | hgt8
  · rw [← heq8] at hrs hmul ⊢
    omega
  · nlinarith

/-- Lemma 3.8(ii) (`main.tex:193`): if `65 ≤ n` and `8 ≤ eps n`, then
`(delta n : ℝ) < (n : ℝ) / 4`. -/
theorem delta_lt_div_four_of_eps_ge_eight {n : ℕ} (hn : 65 ≤ n) (he : 8 ≤ eps n) :
    (delta n : ℝ) < (n : ℝ) / 4 := by
  rw [real_delta_lt_div_four_iff]
  exact four_mul_delta_lt_of_eps_ge_eight hn he

/-! ### 3. Observation 3.9 (`main.tex:197-212`): Prime Multiples `k * p` -/

/-- Helper: for any prime `p` and `1 ≤ k ≤ p`, `eps (k * p) = k`. -/
theorem eps_mul_prime {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hkp : k ≤ p) :
    eps (k * p) = k := by
  have hn0 : 0 < k * p := Nat.mul_pos hk hp.pos
  refine le_antisymm ?_ ?_
  · rw [eps_le_iff hn0]
    intro d hdvd hsq
    by_cases hpd : p ∣ d
    · obtain ⟨m, rfl⟩ := hpd
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero, zero_dvd_iff] at hdvd
        omega
      have hp_le_pm : p ≤ p * m := Nat.le_mul_of_pos_right p hm_pos
      have hpp : p * p ≤ k * p := by
        calc p * p ≤ (p * m) * (p * m) := Nat.mul_le_mul hp_le_pm hp_le_pm
          _ = (p * m) ^ 2 := (sq _).symm
          _ ≤ k * p := hsq
      have hpk : p ≤ k := Nat.le_of_mul_le_mul_right hpp hp.pos
      have hkeq : k = p := le_antisymm hkp hpk
      have hpm_le_p : p * m ≤ p := by
        rw [hkeq] at hsq
        nlinarith
      exact hpm_le_p.trans (by rw [hkeq])
    · have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      exact Nat.le_of_dvd hk (hcop.dvd_of_dvd_mul_right hdvd)
  · refine le_eps hn0 ⟨p, rfl⟩ ?_
    nlinarith

/-- Helper: for any prime `p` and `1 ≤ k ≤ p`, `delta (k * p) = p + k`. -/
theorem delta_mul_prime {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hkp : k ≤ p) :
    delta (k * p) = p + k := by
  have hn0 : 0 < k * p := Nat.mul_pos hk hp.pos
  rw [delta_eq_eps_add_div hn0, eps_mul_prime hk hp hkp, Nat.mul_div_cancel_left p hk, add_comm]

private lemma prime_le_seven_cases {p : ℕ} (hp : p.Prime) (hle : p ≤ 7) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have hdec : ∀ q ∈ Finset.Icc 2 7, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by decide
  exact hdec p (Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩) hp

private lemma prime_le_eleven_cases {p : ℕ} (hp : p.Prime) (hle : p ≤ 11) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  have hdec : ∀ q ∈ Finset.Icc 2 11, q.Prime → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by
    decide
  exact hdec p (Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩) hp

private lemma delta_small_val {n e d : ℕ} (hcert : checkEpsCert n e = true)
    (hd : e + n / e = d) : delta n = d := by
  rw [(eps_and_delta_of_checkEpsCert hcert).2, hd]

/-- Observation 3.9(i) (`main.tex:198`): `delta p = p + 1 > p / 4` for every prime `p`. -/
theorem obs3_9_i {p : ℕ} (hp : p.Prime) :
    delta p = p + 1 ∧ (p : ℝ) / 4 < (delta p : ℝ) := by
  have hd : delta p = p + 1 := (delta_eq_add_one_iff hp.pos).mpr (Or.inr hp)
  refine ⟨hd, ?_⟩
  rw [hd]
  push_cast
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  linarith

/-- Observation 3.9(ii) (`main.tex:199`): `delta (2 * p) = p + 2 > 2 * p / 4` for every
prime `p`. -/
theorem obs3_9_ii {p : ℕ} (hp : p.Prime) :
    delta (2 * p) = p + 2 ∧ ((2 * p : ℕ) : ℝ) / 4 < (delta (2 * p) : ℝ) := by
  have hd : delta (2 * p) = p + 2 := delta_mul_prime (by norm_num) hp hp.two_le
  refine ⟨hd, ?_⟩
  rw [hd]
  push_cast
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  linarith

/-- Observation 3.9(iii) (`main.tex:200`): `delta (3 * p) = p + 3 > 3 * p / 4` for every
prime `p`. -/
theorem obs3_9_iii {p : ℕ} (hp : p.Prime) :
    delta (3 * p) = p + 3 ∧ ((3 * p : ℕ) : ℝ) / 4 < (delta (3 * p) : ℝ) := by
  have hd : delta (3 * p) = p + 3 := by
    rcases lt_or_ge p 3 with hlt | hge
    · have hp2 : p = 2 := by
        have h2 := hp.two_le
        omega
      subst hp2
      exact delta_small_val (e := 2) (by decide) (by decide)
    · exact delta_mul_prime (by norm_num) hp hge
  refine ⟨hd, ?_⟩
  rw [hd]
  push_cast
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  linarith

/-- Observation 3.9(iv) (`main.tex:201`): `delta (4 * p) = p + 4 > 4 * p / 4` for every
prime `p`. -/
theorem obs3_9_iv {p : ℕ} (hp : p.Prime) :
    delta (4 * p) = p + 4 ∧ ((4 * p : ℕ) : ℝ) / 4 < (delta (4 * p) : ℝ) := by
  have hd : delta (4 * p) = p + 4 := by
    rcases lt_or_ge p 4 with hlt | hge
    · have hp7 : p ≤ 7 := by omega
      rcases prime_le_seven_cases hp hp7 with rfl | rfl | rfl | rfl
      · exact delta_small_val (e := 2) (by decide) (by decide)
      · exact delta_small_val (e := 3) (by decide) (by decide)
      · omega
      · omega
    · exact delta_mul_prime (by norm_num) hp hge
  refine ⟨hd, ?_⟩
  rw [hd]
  push_cast
  linarith

/-- Observation 3.9(v) (`main.tex:202`): `delta (5 * p) = p + 5 > 5 * p / 4` for primes
`p ≤ 19`. -/
theorem obs3_9_v {p : ℕ} (hp : p.Prime) (hle : p ≤ 19) :
    delta (5 * p) = p + 5 ∧ ((5 * p : ℕ) : ℝ) / 4 < (delta (5 * p) : ℝ) := by
  have hd : delta (5 * p) = p + 5 := by
    rcases lt_or_ge p 5 with hlt | hge
    · have hp7 : p ≤ 7 := by omega
      rcases prime_le_seven_cases hp hp7 with rfl | rfl | rfl | rfl
      · exact delta_small_val (e := 2) (by decide) (by decide)
      · exact delta_small_val (e := 3) (by decide) (by decide)
      · omega
      · omega
    · exact delta_mul_prime (by norm_num) hp hge
  refine ⟨hd, ?_⟩
  rw [hd]
  have hpR : (p : ℝ) ≤ 19 := by exact_mod_cast hle
  push_cast
  linarith

/-- Observation 3.9(vi) (`main.tex:203`): `delta (5 * p) = p + 5 < 5 * p / 4` for primes
`p ≥ 23`. -/
theorem obs3_9_vi {p : ℕ} (hp : p.Prime) (hge : 23 ≤ p) :
    delta (5 * p) = p + 5 ∧ (delta (5 * p) : ℝ) < ((5 * p : ℕ) : ℝ) / 4 := by
  have hd : delta (5 * p) = p + 5 := delta_mul_prime (by norm_num) hp (by omega)
  refine ⟨hd, ?_⟩
  rw [hd]
  have hpR : (23 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
  push_cast
  linarith

/-- Observation 3.9(vii) (`main.tex:204`): `delta 12 = 7 > 3 = 12 / 4`. -/
theorem obs3_9_vii : delta 12 = 7 ∧ (12 : ℝ) / 4 < (delta 12 : ℝ) := by
  have hd : delta 12 = 7 := delta_small_val (e := 3) (by decide) (by decide)
  refine ⟨hd, ?_⟩
  rw [hd]
  norm_num

/-- Observation 3.9(viii) (`main.tex:205`): `delta (6 * p) = p + 6 > 6 * p / 4` for primes
`3 ≤ p ≤ 11`. -/
theorem obs3_9_viii {p : ℕ} (hp : p.Prime) (hlo : 3 ≤ p) (hhi : p ≤ 11) :
    delta (6 * p) = p + 6 ∧ ((6 * p : ℕ) : ℝ) / 4 < (delta (6 * p) : ℝ) := by
  have hd : delta (6 * p) = p + 6 := by
    rcases prime_le_eleven_cases hp hhi with rfl | rfl | rfl | rfl | rfl
    · omega
    · exact delta_small_val (e := 3) (by decide) (by decide)
    · exact delta_small_val (e := 5) (by decide) (by decide)
    · exact delta_small_val (e := 6) (by decide) (by decide)
    · exact delta_small_val (e := 6) (by decide) (by decide)
  refine ⟨hd, ?_⟩
  rw [hd]
  have hpR : (p : ℝ) ≤ 11 := by exact_mod_cast hhi
  push_cast
  linarith

/-- Observation 3.9(ix) (`main.tex:206`): `delta (6 * p) = p + 6 < 6 * p / 4` for primes
`p ≥ 13`. -/
theorem obs3_9_ix {p : ℕ} (hp : p.Prime) (hge : 13 ≤ p) :
    delta (6 * p) = p + 6 ∧ (delta (6 * p) : ℝ) < ((6 * p : ℕ) : ℝ) / 4 := by
  have hd : delta (6 * p) = p + 6 := delta_mul_prime (by norm_num) hp (by omega)
  refine ⟨hd, ?_⟩
  rw [hd]
  have hpR : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
  push_cast
  linarith

/-- Observation 3.9(x) (`main.tex:207`): `delta (7 * p) = p + 7 > 7 * p / 4` for primes
`p ≤ 7`. -/
theorem obs3_9_x {p : ℕ} (hp : p.Prime) (hle : p ≤ 7) :
    delta (7 * p) = p + 7 ∧ ((7 * p : ℕ) : ℝ) / 4 < (delta (7 * p) : ℝ) := by
  have hd : delta (7 * p) = p + 7 := by
    rcases prime_le_seven_cases hp hle with rfl | rfl | rfl | rfl
    · exact delta_small_val (e := 2) (by decide) (by decide)
    · exact delta_small_val (e := 3) (by decide) (by decide)
    · exact delta_small_val (e := 5) (by decide) (by decide)
    · exact delta_small_val (e := 7) (by decide) (by decide)
  refine ⟨hd, ?_⟩
  rw [hd]
  have hpR : (p : ℝ) ≤ 7 := by exact_mod_cast hle
  push_cast
  linarith

/-- Observation 3.9(xi) (`main.tex:208`): `delta (7 * p) = p + 7 < 7 * p / 4` for primes
`p ≥ 11`. -/
theorem obs3_9_xi {p : ℕ} (hp : p.Prime) (hge : 11 ≤ p) :
    delta (7 * p) = p + 7 ∧ (delta (7 * p) : ℝ) < ((7 * p : ℕ) : ℝ) / 4 := by
  have hd : delta (7 * p) = p + 7 := delta_mul_prime (by norm_num) hp (by omega)
  refine ⟨hd, ?_⟩
  rw [hd]
  have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
  push_cast
  linarith

/-- Observation 3.9(xii) (`main.tex:209`): `delta 16 = 8 > 4 = 16 / 4`. -/
theorem obs3_9_xii : delta 16 = 8 ∧ (16 : ℝ) / 4 < (delta 16 : ℝ) := by
  have hd : delta 16 = 8 := delta_small_val (e := 4) (by decide) (by decide)
  refine ⟨hd, ?_⟩
  rw [hd]
  norm_num

/-- Observation 3.9(xiii) (`main.tex:210`): `delta 24 = 10 > 6 = 24 / 4`. -/
theorem obs3_9_xiii : delta 24 = 10 ∧ (24 : ℝ) / 4 < (delta 24 : ℝ) := by
  have hd : delta 24 = 10 := delta_small_val (e := 4) (by decide) (by decide)
  refine ⟨hd, ?_⟩
  rw [hd]
  norm_num

/-- Observation 3.9(xiv) (`main.tex:211`): `delta (8 * p) = p + 8 > 8 * p / 4` for `p = 5, 7`. -/
theorem obs3_9_xiv {p : ℕ} (hp : p = 5 ∨ p = 7) :
    delta (8 * p) = p + 8 ∧ ((8 * p : ℕ) : ℝ) / 4 < (delta (8 * p) : ℝ) := by
  rcases hp with rfl | rfl
  · have hd : delta 40 = 13 := delta_small_val (e := 5) (by decide) (by decide)
    refine ⟨hd, ?_⟩
    norm_num [hd]
  · have hd : delta 56 = 15 := delta_small_val (e := 7) (by decide) (by decide)
    refine ⟨hd, ?_⟩
    norm_num [hd]

/-- Observation 3.9(xv) (`main.tex:212`): `delta (8 * p) = p + 8 < 8 * p / 4` for primes
`p ≥ 11`. -/
theorem obs3_9_xv {p : ℕ} (hp : p.Prime) (hge : 11 ≤ p) :
    delta (8 * p) = p + 8 ∧ (delta (8 * p) : ℝ) < ((8 * p : ℕ) : ℝ) / 4 := by
  have hd : delta (8 * p) = p + 8 := delta_mul_prime (by norm_num) hp (by omega)
  refine ⟨hd, ?_⟩
  rw [hd]
  have hpR : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge
  push_cast
  linarith

/-! ### 4. Proposition 3.10 (`main.tex:L215-219`): Characterization of `delta(n) < n / 4` -/

private def prop3_10_exList : List ℕ :=
  [1, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50,
   54, 55, 56, 60, 63, 64, 65, 66, 75, 85, 95]

private lemma mem_prop3_10_exList_iff {n : ℕ} :
    n ∈ prop3_10_exList ↔
      n ∈ ({1, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50,
        54, 55, 56, 60, 63, 64, 65, 66, 75, 85, 95} : Finset ℕ) := by
  simp [prop3_10_exList]

private def primesUpTo256 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private lemma primesUpTo256_eq_filter :
    (List.range' 2 255).filter isPrimeFast = primesUpTo256 := by
  decide

private lemma mem_primesUpTo256_iff {p : ℕ} (hp256 : p ≤ 256) :
    p ∈ primesUpTo256 ↔ p.Prime := by
  rw [← primesUpTo256_eq_filter, List.mem_filter, List.mem_range', isPrimeFast_iff]
  constructor
  · exact fun ⟨_, hp⟩ ↦ hp
  · intro hp
    have hp2 := hp.two_le
    exact ⟨⟨p - 2, by omega, by omega⟩, hp⟩

private def checkProp3_10Small (m : ℕ) : Bool :=
  let lhs := decide (4 * deltaFast m < m)
  let rhs :=
    (primesUpTo256.all (fun p ↦
      (m != p) && (m != 2 * p) && (m != 3 * p) && (m != 4 * p))) &&
    decide (m ∉ prop3_10_exList)
  lhs == rhs

private lemma checkProp3_10Small_1_64 :
    (List.range' 1 64).all checkProp3_10Small = true := by
  decide

private lemma checkProp3_10Small_65_128 :
    (List.range' 65 64).all checkProp3_10Small = true := by
  decide

private lemma checkProp3_10Small_129_192 :
    (List.range' 129 64).all checkProp3_10Small = true := by
  decide

private lemma checkProp3_10Small_193_256 :
    (List.range' 193 64).all checkProp3_10Small = true := by
  decide

private lemma prop3_10_small_dec {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 256) :
    4 * delta n < n ↔
      (∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p) ∧
      n ∉ ({1, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50,
        54, 55, 56, 60, 63, 64, 65, 66, 75, 85, 95} : Finset ℕ) := by
  obtain ⟨_, hd⟩ := eps_eq_epsFast_of_le_256 hn1 hn2
  rw [hd, ← mem_prop3_10_exList_iff]
  have hall : checkProp3_10Small n = true := by
    rcases le_or_gt n 64 with h64 | h64
    · exact List.all_eq_true.mp checkProp3_10Small_1_64 n
        (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
    · rcases le_or_gt n 128 with h128 | h128
      · exact List.all_eq_true.mp checkProp3_10Small_65_128 n
          (List.mem_range'.mpr ⟨n - 65, by omega, by omega⟩)
      · rcases le_or_gt n 192 with h192 | h192
        · exact List.all_eq_true.mp checkProp3_10Small_129_192 n
            (List.mem_range'.mpr ⟨n - 129, by omega, by omega⟩)
        · exact List.all_eq_true.mp checkProp3_10Small_193_256 n
            (List.mem_range'.mpr ⟨n - 193, by omega, by omega⟩)
  unfold checkProp3_10Small at hall
  have hbeq := beq_iff_eq.mp hall
  have hiff : (decide (4 * deltaFast n < n) = true) ↔
      ((primesUpTo256.all (fun p ↦
          (n != p) && (n != 2 * p) && (n != 3 * p) && (n != 4 * p)) &&
        decide (n ∉ prop3_10_exList)) = true) := by
    rw [hbeq]
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hiff
  rw [hiff]
  refine and_congr_left fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p hp_mem ↦ ?_⟩
  · rcases le_or_gt p 256 with hp_le | hp_gt
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h p ((mem_primesUpTo256_iff hp_le).mpr hp)
      exact ⟨h1, h2, h3, h4⟩
    · omega
  · have hp_le : p ≤ 256 := by
      have hmax : ∀ q ∈ primesUpTo256, q ≤ 256 := by decide
      exact hmax p hp_mem
    obtain ⟨h1, h2, h3, h4⟩ := h p ((mem_primesUpTo256_iff hp_le).mp hp_mem)
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Proposition 3.10(i) integer form (`main.tex:L215-219`): for `n ≥ 1`, `4 * delta n < n` iff
`n ≠ p, 2p, 3p, 4p` for every prime `p` and `n` is outside the 27-element exception set. -/
theorem four_mul_delta_lt_iff {n : ℕ} (hn : 0 < n) :
    4 * delta n < n ↔
      (∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p) ∧
      n ∉ ({1, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50,
        54, 55, 56, 60, 63, 64, 65, 66, 75, 85, 95} : Finset ℕ) := by
  rcases le_or_gt n 256 with hle256 | hgt256
  · exact prop3_10_small_dec hn hle256
  · set r := eps n
    set s := n / r
    have hr_pos : 0 < r := eps_pos hn
    have hmul : r * s = n := Nat.mul_div_cancel' (eps_dvd hn)
    have hnotin_b :
        n ∉ ({1, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50,
          54, 55, 56, 60, 63, 64, 65, 66, 75, 85, 95} : Finset ℕ) := by
      rw [← mem_prop3_10_exList_iff]
      intro hmem
      have hmax : ∀ m ∈ prop3_10_exList, m ≤ 95 := by decide
      have hle95 := hmax n hmem
      omega
    rcases le_or_gt 5 r with hr5 | hr4
    · have hlt : 4 * delta n < n := by
        rcases le_or_gt 8 r with hr8 | hr7
        · exact four_mul_delta_lt_of_eps_ge_eight (by omega) hr8
        · rw [delta_eq_eps_add_div hn]
          change 4 * (r + s) < n
          have hs37 : 37 ≤ s := by nlinarith
          nlinarith
      have hnot_kp : ∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p := by
        intro p hp
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro rfl
          have he1 : eps n = 1 := by
            have h1 := eps_mul_prime (k := 1) (p := n) le_rfl hp (by omega)
            simpa using h1
          omega
        · rintro rfl
          have he2 : eps (2 * p) = 2 := eps_mul_prime (by norm_num) hp (by omega)
          omega
        · rintro rfl
          have he3 : eps (3 * p) = 3 := eps_mul_prime (by norm_num) hp (by omega)
          omega
        · rintro rfl
          have he4 : eps (4 * p) = 4 := eps_mul_prime (by norm_num) hp (by omega)
          omega
      exact ⟨fun _ ↦ ⟨hnot_kp, hnotin_b⟩, fun _ ↦ hlt⟩
    · have hs_gt1 : 1 < s := by nlinarith
      have hs_prime : s.Prime := by
        by_contra hs_np
        set q := s.minFac
        have hq_prime : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd_s : q ∣ s := Nat.minFac_dvd s
        have hq_sq : q ^ 2 ≤ s := Nat.minFac_sq_le_self (by omega) hs_np
        rcases le_or_gt 5 q with hq5 | hq4
        · have hq_dvd_n : q ∣ n := dvd_trans hq_dvd_s ⟨r, by rw [mul_comm, hmul]⟩
          have hq_sq_n : q ^ 2 ≤ n := hq_sq.trans (by nlinarith)
          have hq_le_r : q ≤ r := le_eps hn hq_dvd_n hq_sq_n
          omega
        · have hrq_dvd_n : r * q ∣ n := by
            rw [← hmul]
            exact mul_dvd_mul_left r hq_dvd_s
          have hrq16 : r * q ≤ 16 := by nlinarith
          have hrq_sq_le : (r * q) ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left hrq16 2
          have hrq_sq_n : (r * q) ^ 2 ≤ n := by omega
          have hrq_le_r : r * q ≤ r := le_eps hn hrq_dvd_n hrq_sq_n
          have hq2 : 2 ≤ q := hq_prime.two_le
          nlinarith
      have hn_not_lt : ¬ (4 * delta n < n) := by
        rw [delta_eq_eps_add_div hn]
        change ¬ (4 * (r + s) < n)
        nlinarith
      have hviol_a : ¬ (∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p) := by
        intro ha
        have hs_ne := ha s hs_prime
        have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases hr_cases with hr1 | hr2 | hr3 | hr4_eq
        · apply hs_ne.1
          rw [← hmul, hr1, one_mul]
        · apply hs_ne.2.1
          rw [← hmul, hr2]
        · apply hs_ne.2.2.1
          rw [← hmul, hr3]
        · apply hs_ne.2.2.2
          rw [← hmul, hr4_eq]
      exact ⟨fun h ↦ absurd h hn_not_lt, fun h ↦ absurd h.1 hviol_a⟩

/-- Proposition 3.10(i) (`main.tex:L215-219`): for `n ≥ 1`, `(delta n : ℝ) < (n : ℝ) / 4` iff
`n ≠ p, 2p, 3p, 4p` for every prime `p` and `n` is outside the 27-element exception set. -/
theorem delta_lt_div_four_iff {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) < (n : ℝ) / 4 ↔
      (∀ p : ℕ, p.Prime → n ≠ p ∧ n ≠ 2 * p ∧ n ≠ 3 * p ∧ n ≠ 4 * p) ∧
      n ∉ ({1, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40, 42, 45, 48, 49, 50,
        54, 55, 56, 60, 63, 64, 65, 66, 75, 85, 95} : Finset ℕ) := by
  rw [real_delta_lt_div_four_iff]
  exact four_mul_delta_lt_iff hn

/-- Proposition 3.10(ii) integer form (`main.tex:L215-219`): for `n ≥ 1`,
`4 * delta n = n ↔ n = 64`. -/
theorem four_mul_delta_eq_iff {n : ℕ} (hn : 0 < n) : 4 * delta n = n ↔ n = 64 := by
  rcases le_or_gt n 111 with hle | hgt
  · exact four_mul_delta_eq_iff_of_le_111 hn hle
  · constructor
    · intro heq
      set r := eps n
      set s := n / r
      have hr_pos : 0 < r := eps_pos hn
      have hmul : r * s = n := Nat.mul_div_cancel' (eps_dvd hn)
      rcases le_or_gt 8 r with hr8 | hr7
      · have hlt := four_mul_delta_lt_of_eps_ge_eight (by omega) hr8
        omega
      · rw [delta_eq_eps_add_div hn] at heq
        change 4 * (r + s) = n at heq
        rcases le_or_gt 5 r with hr5 | hr4
        · have hr_cases : r = 5 ∨ r = 6 ∨ r = 7 := by omega
          rcases hr_cases with hr_eq | hr_eq | hr_eq
          · rw [hr_eq] at hmul heq
            omega
          · rw [hr_eq] at hmul heq
            omega
          · rw [hr_eq] at hmul heq
            omega
        · nlinarith
    · rintro rfl
      omega

/-- Proposition 3.10(ii) (`main.tex:L215-219`): for `n ≥ 1`, `(delta n : ℝ) = (n : ℝ) / 4` iff
`n = 64`. -/
theorem delta_eq_div_four_iff {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = (n : ℝ) / 4 ↔ n = 64 := by
  rw [real_delta_eq_div_four_iff]
  exact four_mul_delta_eq_iff hn

end Papers.arxiv_2503_14373
