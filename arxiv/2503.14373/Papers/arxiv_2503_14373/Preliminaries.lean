module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbora Batíková, Tomáš J. Kepka,
   Petr C. Němec, "Size-minimal combinatorial designs of staircase type", arXiv:2503.14373,
   https://arxiv.org/abs/2503.14373. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2503_14373.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Preliminaries and First Observations on `delta(n)`

This module formalizes Section 2 and the first half of Section 3 (through Proposition 3.5) of
Barbora Batíková, Tomáš J. Kepka, and Petr C. Němec, *Size-minimal combinatorial designs of
staircase type* (`arXiv:2503.14373`, Math. Slovaca 76 (2026), 291–301).

## Main declarations

- Explicit values and intersections for `A n`, `BSet n`, `B n`.
- `Papers.arxiv_2503_14373.alpha_eq_div_four_of_even`,
  `Papers.arxiv_2503_14373.alpha_eq_sub_one_div_four_of_odd`: Proposition 2.1.
- `Papers.arxiv_2503_14373.prop2_2_literal_false`,
  `Papers.arxiv_2503_14373.betaPos_eq`: disproof and repaired form of Proposition 2.2.
- `Papers.arxiv_2503_14373.gamma_eq_add_one`: Proposition 2.3.
- `Papers.arxiv_2503_14373.le_mul_of_mem_A`,
  `Papers.arxiv_2503_14373.add_le_of_mem_BSet`: Remark 2.4.
- `Papers.arxiv_2503_14373.real_add_div_ge_two_sqrt`,
  `Papers.arxiv_2503_14373.real_add_div_eq_two_sqrt_iff`: Lemma 3.1.
- `Papers.arxiv_2503_14373.eq_or_eq_div_of_add_div_eq`,
  `Papers.arxiv_2503_14373.add_div_lt_add_div_of_lt`,
  `Papers.arxiv_2503_14373.div_sq_lt_of_sq_gt`: Lemma 3.2.
- `Papers.arxiv_2503_14373.delta_eq_eps_add_div`,
  `Papers.arxiv_2503_14373.delta_eq_eps_sq_add_div`,
  `Papers.arxiv_2503_14373.prop3_3_parenthetical_false`,
  `Papers.arxiv_2503_14373.delta_lt_add_div_of_ne`: Proposition 3.3 and repaired parenthetical.
- `Papers.arxiv_2503_14373.two_sqrt_le_delta`,
  `Papers.arxiv_2503_14373.delta_eq_two_sqrt_iff`,
  `Papers.arxiv_2503_14373.delta_sq`: Proposition 3.4.
- `Papers.arxiv_2503_14373.two_le_delta`,
  `Papers.arxiv_2503_14373.delta_le_add_one`,
  `Papers.arxiv_2503_14373.delta_eq_add_one_iff`: Proposition 3.5.

## Source correspondence

- `main.tex`, Section 2 (`main.tex:60-79`).
- `main.tex`, Section 3 (`main.tex:83-116`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14373

/-! ### 1. Section 2: Explicit Sets and Extremal Values `alpha`, `beta`, `gamma` -/

/-- `A 0 = {(0, 0)}`. -/
theorem A_zero : A 0 = {(0, 0)} := by
  ext ⟨r, s⟩
  simp only [mem_A_iff, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- `A 1 = {(0, 1)}`. -/
theorem A_one : A 1 = {(0, 1)} := by
  ext ⟨r, s⟩
  simp only [mem_A_iff, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- `A 2 = {(0, 2), (1, 1)}`. -/
theorem A_two : A 2 = {(0, 2), (1, 1)} := by
  ext ⟨r, s⟩
  simp only [mem_A_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- `BSet 0 = {(0, s) | s : ℕ}`. -/
theorem BSet_zero : BSet 0 = Set.range (fun s : ℕ ↦ (0, s)) := by
  ext ⟨r, s⟩
  simp only [mem_BSet_iff, Set.mem_range, Prod.mk.injEq, mul_eq_zero]
  constructor
  · rintro ⟨hle, hr0 | hs0⟩
    · exact ⟨s, hr0.symm, rfl⟩
    · have : r = 0 := by omega
      exact ⟨0, this.symm, hs0.symm⟩
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨Nat.zero_le t, Or.inl rfl⟩

/-- `B 1 = {(1, 1)}`. -/
theorem B_one : B 1 = {(1, 1)} := by
  ext ⟨r, s⟩
  simp only [mem_B_iff, ne_eq, one_ne_zero, not_false_eq_true, and_true,
    Finset.mem_singleton, Prod.mk.injEq, mul_eq_one]
  omega

/-- `B 2 = {(1, 2)}`. -/
theorem B_two : B 2 = {(1, 2)} := by
  ext ⟨r, s⟩
  simp only [mem_B_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_true,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hle, hmul⟩
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmul
    have hr1 : r = 1 := by nlinarith
    subst hr1
    omega
  · rintro ⟨rfl, rfl⟩
    omega

/-- Every `(r, s) ∈ BSet n` for `n ≥ 1` has positive coordinates (`1 ≤ r` and `1 ≤ s`). -/
theorem pos_of_mem_BSet {n r s : ℕ} (hn : 0 < n) (h : (r, s) ∈ BSet n) : 1 ≤ r ∧ 1 ≤ s := by
  rw [mem_BSet_iff] at h
  have hr : r ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have hs : s ≠ 0 := by
    rintro rfl
    simp at h
    omega
  omega

/-- Every `(r, s) ∈ B n` has positive coordinates (`1 ≤ r` and `1 ≤ s`). -/
theorem pos_of_mem_B {n r s : ℕ} (h : (r, s) ∈ B n) : 1 ≤ r ∧ 1 ≤ s := by
  rw [mem_B_iff] at h
  exact pos_of_mem_BSet (Nat.pos_of_ne_zero h.2.2) (mem_BSet_iff.mpr ⟨h.1, h.2.1⟩)

/-- `A 0 ∩ BSet 0 = {(0, 0)}`. -/
theorem coe_A_inter_BSet_zero : (A 0 : Set (ℕ × ℕ)) ∩ BSet 0 = {(0, 0)} := by
  rw [A_zero]
  ext ⟨r, s⟩
  simp [mem_BSet_iff]

/-- `A 4 ∩ BSet 4 = {(2, 2)}`. -/
theorem coe_A_inter_BSet_four : (A 4 : Set (ℕ × ℕ)) ∩ BSet 4 = {(2, 2)} := by
  ext ⟨r, s⟩
  simp only [Set.mem_inter_iff, Finset.mem_coe, mem_A_iff, mem_BSet_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hle, hsum⟩, ⟨_, hmul⟩⟩
    have : (s - r) ^ 2 + 4 * (r * s) = (r + s) ^ 2 := by
      zify [hle]
      ring
    rw [hmul, hsum] at this
    have hs_eq : s - r = 0 := by nlinarith
    omega
  · rintro ⟨rfl, rfl⟩
    omega

/-- `A n ∩ BSet n = ∅` for every `n ≠ 0, 4`. -/
theorem coe_A_inter_BSet_eq_empty {n : ℕ} (hn0 : n ≠ 0) (hn4 : n ≠ 4) :
    (A n : Set (ℕ × ℕ)) ∩ BSet n = ∅ := by
  ext ⟨r, s⟩
  simp only [Set.mem_inter_iff, Finset.mem_coe, mem_A_iff, mem_BSet_iff,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hle, hsum⟩, ⟨_, hmul⟩⟩
  have hpos := pos_of_mem_BSet (Nat.pos_of_ne_zero hn0) (mem_BSet_iff.mpr ⟨hle, hmul⟩)
  rcases eq_or_lt_of_le hpos.1 with rfl | hr2
  · omega
  · have hmul_eq : (r - 1) * (s - 1) = 1 := by
      have hge1 : 1 ≤ r := hpos.1
      have hge2 : 1 ≤ s := hpos.2
      have h1 : (r - 1) * (s - 1) + (r + s) = r * s + 1 := by
        zify [hge1, hge2]
        ring
      omega
    have hr1 : r - 1 = 1 := Nat.eq_one_of_mul_eq_one_right hmul_eq
    have hs1 : s - 1 = 1 := Nat.eq_one_of_mul_eq_one_left hmul_eq
    omega

/-- Proposition 2.1(i): `alpha n = n ^ 2 / 4` for every even `n ≥ 2`. -/
theorem alpha_eq_div_four_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) : alpha n = n ^ 2 / 4 := by
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have heq : (k + k) ^ 2 / 4 = k * k := by
    rw [show (k + k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [heq]
  refine le_antisymm ?_ ?_
  · rw [alpha_le_iff]
    intro r s hrs
    rw [mem_A_iff] at hrs
    have hrs_sq : 4 * (r * s) ≤ (r + s) ^ 2 := by
      have : (s - r) ^ 2 + 4 * (r * s) = (r + s) ^ 2 := by
        zify [hrs.1]
        ring
      nlinarith
    rw [hrs.2] at hrs_sq
    nlinarith
  · exact mul_le_alpha (mem_A_iff.mpr ⟨le_rfl, rfl⟩)

/-- Proposition 2.1(i) exact product form: `4 * alpha n = n ^ 2` for every even `n ≥ 2`. -/
theorem four_mul_alpha_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) : 4 * alpha n = n ^ 2 := by
  rw [alpha_eq_div_four_of_even hn heven]
  rcases heven with ⟨k, rfl⟩
  rw [show (k + k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]

/-- Proposition 2.1(i) real division form (`main.tex:66`): `(alpha n : ℝ) = (n : ℝ) ^ 2 / 4`
for every even `n ≥ 2`. -/
theorem real_alpha_eq_div_four_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (alpha n : ℝ) = (n : ℝ) ^ 2 / 4 := by
  have h4 : (4 : ℝ) * (alpha n : ℝ) = (n : ℝ) ^ 2 := by
    exact_mod_cast four_mul_alpha_of_even hn heven
  linarith

/-- Proposition 2.1(ii): `alpha n = (n ^ 2 - 1) / 4` for every odd `n ≥ 3`. -/
theorem alpha_eq_sub_one_div_four_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    alpha n = (n ^ 2 - 1) / 4 := by
  rcases hodd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hsq : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
    rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, Nat.add_sub_cancel]
  rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]
  refine le_antisymm ?_ ?_
  · rw [alpha_le_iff]
    intro r s hrs
    rw [mem_A_iff] at hrs
    have hdiff : r < s := by omega
    have h1 : r + 1 ≤ s := hdiff
    have hrs_sq : 4 * (r * s) + 1 ≤ (r + s) ^ 2 := by
      have : (s - r) ^ 2 + 4 * (r * s) = (r + s) ^ 2 := by
        zify [hrs.1]
        ring
      have hge1 : 1 ≤ (s - r) ^ 2 := by nlinarith
      linarith
    rw [hrs.2] at hrs_sq
    nlinarith
  · exact mul_le_alpha (mem_A_iff.mpr ⟨by omega, by omega⟩)

/-- Proposition 2.1(ii) exact product form: `4 * alpha n = n ^ 2 - 1` for odd `n ≥ 3`. -/
theorem four_mul_alpha_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    4 * alpha n = n ^ 2 - 1 := by
  rw [alpha_eq_sub_one_div_four_of_odd hn hodd]
  rcases hodd with ⟨k, rfl⟩
  have hsq : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
    rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, Nat.add_sub_cancel]
  rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]

/-- Proposition 2.1(ii) real division form (`main.tex:67`):
`(alpha n : ℝ) = ((n : ℝ) ^ 2 - 1) / 4` for every odd `n ≥ 3`. -/
theorem real_alpha_eq_sub_one_div_four_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (alpha n : ℝ) = ((n : ℝ) ^ 2 - 1) / 4 := by
  have hn1 : 1 ≤ n ^ 2 := by nlinarith
  have h4 : (4 : ℝ) * (alpha n : ℝ) = (n : ℝ) ^ 2 - 1 := by
    have hnat := four_mul_alpha_of_odd hn hodd
    have hcast : ((4 * alpha n : ℕ) : ℝ) = ((n ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hn1] at hcast
    simpa using hcast
  linarith

/-- For all `n`, `beta n = 0` because `(0, n) ∈ A n`. -/
theorem beta_eq_zero (n : ℕ) : beta n = 0 :=
  Nat.eq_zero_of_le_zero <|
    (beta_le_mul (mem_A_iff.mpr ⟨Nat.zero_le n, Nat.zero_add n⟩)).trans (by simp)

/-- Explicit counterexample witness for Proposition 2.2 (`main.tex:71`) at `n = 2`. -/
theorem prop2_2_counterexample : ∃ n : ℕ, 2 ≤ n ∧ beta n ≠ n - 1 := by
  refine ⟨2, le_rfl, ?_⟩
  rw [beta_eq_zero 2]
  omega

/-- Disproof of the literal statement of Proposition 2.2 (`main.tex:71`): `beta n = n - 1` fails
because `(0, n) ∈ A n` gives `beta n = 0`. -/
theorem prop2_2_literal_false : ¬ (∀ n : ℕ, 2 ≤ n → beta n = n - 1) := by
  intro h
  have h2 := h 2 le_rfl
  rw [beta_eq_zero 2] at h2
  omega

/-- Repaired Proposition 2.2 (`main.tex:71`): `betaPos n = n - 1` for every `n ≥ 2`. -/
theorem betaPos_eq {n : ℕ} (hn : 2 ≤ n) : betaPos n = n - 1 := by
  refine le_antisymm ?_ ?_
  · have h := betaPos_le_mul
      (mem_A_iff.mpr ⟨show (1 : ℕ) ≤ n - 1 by omega, show 1 + (n - 1) = n by omega⟩) le_rfl
    simpa using h
  · refine le_betaPos hn fun r s hrs hr1 ↦ ?_
    rw [mem_A_iff] at hrs
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · omega
    · have hs : r ≤ s := hrs.1
      have hsum : r + s = n := hrs.2
      have hmul : n ≤ r * s := by nlinarith
      omega

/-- Proposition 2.3 (`main.tex:75`): `gamma n = n + 1` for every `n ≥ 1`. -/
theorem gamma_eq_add_one {n : ℕ} (hn : 1 ≤ n) : gamma n = n + 1 := by
  refine le_antisymm ?_ ?_
  · rw [gamma_le_iff]
    intro r s hrs
    rw [mem_B_iff] at hrs
    rcases hrs with ⟨hle, hmul, _⟩
    have hpos := pos_of_mem_BSet hn (mem_BSet_iff.mpr ⟨hle, hmul⟩)
    rcases eq_or_lt_of_le hpos.1 with rfl | hr2
    · omega
    · nlinarith
  · simpa [add_comm] using add_le_gamma (mem_B_iff.mpr ⟨hn, one_mul n, by omega⟩)

/-- Remark 2.4(a) (`main.tex:79`): if `(r, s) ∈ A n` and `2 ≤ r`, then `n ≤ r * s`. -/
theorem le_mul_of_mem_A {n r s : ℕ} (h : (r, s) ∈ A n) (hr : 2 ≤ r) : n ≤ r * s := by
  rw [mem_A_iff] at h
  nlinarith

/-- Remark 2.4(b) (`main.tex:79`) for `BSet`: if `(r, s) ∈ BSet n` and `2 ≤ r`, then `r + s ≤ n`. -/
theorem add_le_of_mem_BSet {n r s : ℕ} (h : (r, s) ∈ BSet n) (hr : 2 ≤ r) : r + s ≤ n := by
  rw [mem_BSet_iff] at h
  nlinarith

/-- Remark 2.4(b) (`main.tex:79`) for `B`: if `(r, s) ∈ B n` and `2 ≤ r`, then `r + s ≤ n`. -/
theorem add_le_of_mem_B {n r s : ℕ} (h : (r, s) ∈ B n) (hr : 2 ≤ r) : r + s ≤ n := by
  rw [mem_B_iff] at h
  exact add_le_of_mem_BSet (mem_BSet_iff.mpr ⟨h.1, h.2.1⟩) hr

/-! ### 2. Section 3 (First Half): Lemmas 3.1–3.2 and Propositions 3.3–3.5 -/

/-- Lemma 3.1(i) (`main.tex:84`): `2 * sqrt r₂ ≤ r₁ + r₂ / r₁` for `r₁ > 0`, `r₂ ≥ 0`. -/
theorem real_add_div_ge_two_sqrt {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂) :
    2 * Real.sqrt r₂ ≤ r₁ + r₂ / r₁ := by
  have hsq : (2 * Real.sqrt r₂) ^ 2 ≤ (r₁ + r₂ / r₁) ^ 2 := by
    have h1 : (r₁ + r₂ / r₁) ^ 2 = (r₁ - r₂ / r₁) ^ 2 + 4 * r₂ := by
      field_simp
      ring
    have h2 : (2 * Real.sqrt r₂) ^ 2 = 4 * r₂ := by
      rw [mul_pow, Real.sq_sqrt hr₂]
      ring
    nlinarith [sq_nonneg (r₁ - r₂ / r₁)]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- Lemma 3.1(ii) (`main.tex:85`): equality `r₁ + r₂ / r₁ = 2 * sqrt r₂` holds iff
`r₁ = r₂ / r₁`. -/
theorem real_add_div_eq_two_sqrt_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂) :
    r₁ + r₂ / r₁ = 2 * Real.sqrt r₂ ↔ r₁ = r₂ / r₁ := by
  constructor
  · intro h
    have hsq : (r₁ - r₂ / r₁) ^ 2 = 0 := by
      have h1 : (r₁ + r₂ / r₁) ^ 2 = (r₁ - r₂ / r₁) ^ 2 + 4 * r₂ := by
        field_simp
        ring
      have h2 : (2 * Real.sqrt r₂) ^ 2 = 4 * r₂ := by
        rw [mul_pow, Real.sq_sqrt hr₂]
        ring
      nlinarith [congrArg (· ^ 2) h]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [← h]
    have hsq : r₂ = r₁ ^ 2 := by
      calc r₂ = r₁ * (r₂ / r₁) := (mul_div_cancel₀ r₂ hr₁.ne').symm
        _ = r₁ * r₁ := by rw [← h]
        _ = r₁ ^ 2 := (sq r₁).symm
    rw [hsq, Real.sqrt_sq hr₁.le]
    ring

/-- Lemma 3.1(ii) parenthetical form: `r₁ + r₂ / r₁ = 2 * sqrt r₂ ↔ r₂ = r₁ ^ 2`. -/
theorem real_add_div_eq_two_sqrt_iff_sq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂) :
    r₁ + r₂ / r₁ = 2 * Real.sqrt r₂ ↔ r₂ = r₁ ^ 2 := by
  rw [real_add_div_eq_two_sqrt_iff hr₁ hr₂]
  constructor
  · intro h
    calc r₂ = r₁ * (r₂ / r₁) := (mul_div_cancel₀ r₂ hr₁.ne').symm
      _ = r₁ * r₁ := by rw [← h]
      _ = r₁ ^ 2 := (sq r₁).symm
  · intro h
    rw [h, sq, mul_div_cancel_left₀ _ hr₁.ne']

/-- Lemma 3.2(i) (`main.tex:90`): if `r₁, r₂ ∣ n` and `r₁ + n / r₁ = r₂ + n / r₂`, then
`r₁ = r₂` or `r₁ = n / r₂ ∧ r₂ = n / r₁ ∧ n = r₁ * r₂`. -/
theorem eq_or_eq_div_of_add_div_eq {n r₁ r₂ : ℕ} (hn : 0 < n) (hr₁ : r₁ ∣ n) (hr₂ : r₂ ∣ n)
    (h : r₁ + n / r₁ = r₂ + n / r₂) :
    r₁ = r₂ ∨ (r₁ = n / r₂ ∧ r₂ = n / r₁ ∧ n = r₁ * r₂) := by
  have hm₁ : r₁ * (n / r₁) = n := Nat.mul_div_cancel' hr₁
  have hm₂ : r₂ * (n / r₂) = n := Nat.mul_div_cancel' hr₂
  have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hm₁
    omega
  have hr₂_pos : 0 < r₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hm₂
    omega
  have hZ : (n : ℤ) * ((r₂ : ℤ) - r₁) = (r₁ : ℤ) * r₂ * ((r₂ : ℤ) - r₁) := by
    have h1 : (r₁ : ℤ) * r₂ * (r₁ + (n / r₁ : ℕ)) = (r₁ : ℤ) * r₂ * (r₂ + (n / r₂ : ℕ)) := by
      exact_mod_cast congrArg (r₁ * r₂ * ·) h
    have hm₁Z : (r₁ : ℤ) * (n / r₁ : ℕ) = n := by exact_mod_cast hm₁
    have hm₂Z : (r₂ : ℤ) * (n / r₂ : ℕ) = n := by exact_mod_cast hm₂
    nlinarith
  rcases eq_or_ne r₁ r₂ with rfl | hne
  · exact Or.inl rfl
  · have hdiff : (r₂ : ℤ) - r₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
    have hmulZ : (n : ℤ) = (r₁ : ℤ) * r₂ := mul_right_cancel₀ hdiff hZ
    have hmul : n = r₁ * r₂ := by exact_mod_cast hmulZ
    refine Or.inr ⟨?_, ?_, hmul⟩
    · rw [hmul, Nat.mul_div_cancel _ hr₂_pos]
    · rw [hmul, Nat.mul_div_cancel_left _ hr₁_pos]

/-- Lemma 3.2(ii) (`main.tex:91`): if `r₁, r₂ ∣ n`, `r₁ < r₂`, and `r₂ ^ 2 ≤ n`, then
`r₂ + n / r₂ < r₁ + n / r₁`. -/
theorem add_div_lt_add_div_of_lt {n r₁ r₂ : ℕ} (hn : 0 < n) (hr₁ : r₁ ∣ n) (hr₂ : r₂ ∣ n)
    (hlt : r₁ < r₂) (hsq : r₂ ^ 2 ≤ n) : r₂ + n / r₂ < r₁ + n / r₁ := by
  have hm₁ : r₁ * (n / r₁) = n := Nat.mul_div_cancel' hr₁
  have hm₂ : r₂ * (n / r₂) = n := Nat.mul_div_cancel' hr₂
  have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hm₁
    omega
  have h1 : r₁ * r₂ * (r₂ + n / r₂) = r₁ * r₂ ^ 2 + r₁ * n := by
    calc r₁ * r₂ * (r₂ + n / r₂) = r₁ * r₂ ^ 2 + r₁ * (r₂ * (n / r₂)) := by ring
      _ = r₁ * r₂ ^ 2 + r₁ * n := by rw [hm₂]
  have h2 : r₁ * r₂ * (r₁ + n / r₁) = r₁ ^ 2 * r₂ + r₂ * n := by
    calc r₁ * r₂ * (r₁ + n / r₁) = r₁ ^ 2 * r₂ + r₂ * (r₁ * (n / r₁)) := by ring
      _ = r₁ ^ 2 * r₂ + r₂ * n := by rw [hm₁]
  have hstrict : r₁ * r₂ ^ 2 + r₁ * n < r₁ ^ 2 * r₂ + r₂ * n := by
    have hmul_lt : r₁ * r₂ < n := by nlinarith
    nlinarith
  have hr₁r₂_pos : 0 < r₁ * r₂ := Nat.mul_pos hr₁_pos (by omega)
  have hmul_strict : r₁ * r₂ * (r₂ + n / r₂) < r₁ * r₂ * (r₁ + n / r₁) := by
    rw [h1, h2]
    exact hstrict
  exact Nat.lt_of_mul_lt_mul_left hmul_strict

/-- Lemma 3.2(iii) (`main.tex:92`): if `r₁ ∣ n` and `n < r₁ ^ 2`, then `(n / r₁) ^ 2 < n`. -/
theorem div_sq_lt_of_sq_gt {n r₁ : ℕ} (hn : 0 < n) (hr₁ : r₁ ∣ n) (hsq : n < r₁ ^ 2) :
    (n / r₁) ^ 2 < n := by
  have hm : r₁ * (n / r₁) = n := Nat.mul_div_cancel' hr₁
  have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hm
    omega
  have hmul : (n / r₁) ^ 2 * r₁ ^ 2 < n * r₁ ^ 2 := by
    calc (n / r₁) ^ 2 * r₁ ^ 2 = (r₁ * (n / r₁)) ^ 2 := by ring
      _ = n ^ 2 := by rw [hm]
      _ = n * n := sq n
      _ < n * r₁ ^ 2 := Nat.mul_lt_mul_of_pos_left hsq hn
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- Proposition 3.3(i) (`main.tex:101`): `delta n = eps n + n / eps n` for `n ≥ 1`. -/
theorem delta_eq_eps_add_div {n : ℕ} (hn : 0 < n) : delta n = eps n + n / eps n := by
  refine le_antisymm ?_ ?_
  · exact delta_le_of_mem_B (eps_mem_B hn)
  · refine le_delta hn fun r s hrs ↦ ?_
    rw [mem_B_iff] at hrs
    rcases hrs with ⟨hle, hmul, _⟩
    have hr_dvd : r ∣ n := ⟨s, hmul.symm⟩
    have hs_eq : s = n / r := by
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_mul] at hmul
        omega
      rw [← hmul, Nat.mul_div_cancel_left _ hr_pos]
    have hsq : r ^ 2 ≤ n := by
      calc r ^ 2 = r * r := sq r
        _ ≤ r * s := Nat.mul_le_mul_left r hle
        _ = n := hmul
    have hr_le_eps : r ≤ eps n := le_eps hn hr_dvd hsq
    rcases eq_or_lt_of_le hr_le_eps with rfl | hlt
    · rw [hs_eq]
    · rw [hs_eq]
      exact (add_div_lt_add_div_of_lt hn hr_dvd (eps_dvd hn) hlt (eps_sq_le hn)).le

/-- Corrected parenthetical in Proposition 3.3(i) (`main.tex:101`):
`delta n = (eps n ^ 2 + n) / eps n`. -/
theorem delta_eq_eps_sq_add_div {n : ℕ} (hn : 0 < n) :
    delta n = (eps n ^ 2 + n) / eps n := by
  rw [delta_eq_eps_add_div hn]
  have he : 0 < eps n := eps_pos hn
  have h1 : eps n * (eps n + n / eps n) = eps n ^ 2 + n := by
    calc eps n * (eps n + n / eps n) = eps n ^ 2 + eps n * (n / eps n) := by ring
      _ = eps n ^ 2 + n := by rw [Nat.mul_div_cancel' (eps_dvd hn)]
  rw [← h1, Nat.mul_div_cancel_left _ he]

/-- Explicit counterexample witness for the parenthetical in Proposition 3.3(i) (`main.tex:101`)
at `n = 6`. -/
theorem prop3_3_parenthetical_counterexample :
    ∃ n : ℕ, 0 < n ∧ delta n ≠ (eps n + n) / eps n :=
  ⟨6, by norm_num, by decide⟩

/-- Disproof of the literal parenthetical in Proposition 3.3(i) (`main.tex:101`), which omits
the square on `eps n` and writes `(eps n + n) / eps n`. -/
theorem prop3_3_parenthetical_false :
    ¬ (∀ n : ℕ, 0 < n → delta n = (eps n + n) / eps n) := by
  intro h
  have h6 := h 6 (by norm_num)
  have hd6 : delta 6 = 5 := by decide
  have he6 : eps 6 = 2 := by decide
  rw [hd6, he6] at h6
  norm_num at h6

/-- Proposition 3.3(ii) (`main.tex:102`): if `r ∣ n`, `r ≠ eps n`, and `r ≠ n / eps n`, then
`delta n < r + n / r`. -/
theorem delta_lt_add_div_of_ne {n r : ℕ} (hn : 0 < n) (hr : r ∣ n) (hne₁ : r ≠ eps n)
    (hne₂ : r ≠ n / eps n) : delta n < r + n / r := by
  have hm : r * (n / r) = n := Nat.mul_div_cancel' hr
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hm
    omega
  rw [delta_eq_eps_add_div hn]
  rcases le_or_gt (r ^ 2) n with hsq | hsq
  · have hle : r ≤ eps n := le_eps hn hr hsq
    have hlt : r < eps n := lt_of_le_of_ne hle hne₁
    exact add_div_lt_add_div_of_lt hn hr (eps_dvd hn) hlt (eps_sq_le hn)
  · have hq_dvd : n / r ∣ n := ⟨r, by rw [mul_comm, hm]⟩
    have hq_sq : (n / r) ^ 2 < n := div_sq_lt_of_sq_gt hn hr hsq
    have hq_le : n / r ≤ eps n := le_eps hn hq_dvd hq_sq.le
    have hq_pos : 0 < n / r := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hm
      omega
    have hswap : n / (n / r) = r := by
      calc n / (n / r) = (r * (n / r)) / (n / r) := by rw [hm]
        _ = r := Nat.mul_div_cancel r hq_pos
    have hq_ne : n / r ≠ eps n := by
      intro heq
      apply hne₂
      rw [← hswap, heq]
    have hq_lt : n / r < eps n := lt_of_le_of_ne hq_le hq_ne
    have hadd := add_div_lt_add_div_of_lt hn hq_dvd (eps_dvd hn) hq_lt (eps_sq_le hn)
    rw [hswap, add_comm (n / r) r] at hadd
    exact hadd

/-- Proposition 3.4(i) (`main.tex:107`): `2 * sqrt n ≤ delta n` for `n ≥ 1`. -/
theorem two_sqrt_le_delta {n : ℕ} (hn : 0 < n) : 2 * Real.sqrt n ≤ delta n := by
  rw [delta_eq_eps_add_div hn]
  have he : 0 < eps n := eps_pos hn
  have hcast : ((eps n + n / eps n : ℕ) : ℝ) = (eps n : ℝ) + (n : ℝ) / (eps n : ℝ) := by
    have hmul : (eps n : ℝ) * ((n / eps n : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (eps_dvd hn)
    have heR : (eps n : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    push_cast
    congr 1
    rw [eq_div_iff heR, mul_comm, hmul]
  rw [hcast]
  exact real_add_div_ge_two_sqrt (by exact_mod_cast he) (Nat.cast_nonneg n)

/-- Proposition 3.4(ii) (`main.tex:108`): `delta n = 2 * sqrt n` iff `n = k ^ 2` for some
`k ≥ 1`. -/
theorem delta_eq_two_sqrt_iff {n : ℕ} (hn : 0 < n) :
    (delta n : ℝ) = 2 * Real.sqrt n ↔ ∃ k : ℕ, 1 ≤ k ∧ n = k ^ 2 := by
  have he : 0 < eps n := eps_pos hn
  have heR : (0 : ℝ) < (eps n : ℝ) := by exact_mod_cast he
  have hcast : (delta n : ℝ) = (eps n : ℝ) + (n : ℝ) / (eps n : ℝ) := by
    rw [delta_eq_eps_add_div hn]
    have hmul : (eps n : ℝ) * ((n / eps n : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (eps_dvd hn)
    push_cast
    congr 1
    rw [eq_div_iff heR.ne', mul_comm, hmul]
  rw [hcast, real_add_div_eq_two_sqrt_iff_sq heR (Nat.cast_nonneg n)]
  constructor
  · intro h
    refine ⟨eps n, he, ?_⟩
    exact_mod_cast h
  · rintro ⟨k, hk, rfl⟩
    have he_eq : eps (k ^ 2) = k := by
      refine le_antisymm ?_ (le_eps (by positivity) (dvd_pow_self k (by norm_num)) le_rfl)
      have hsq : eps (k ^ 2) ^ 2 ≤ k ^ 2 := eps_sq_le (by positivity)
      nlinarith
    rw [he_eq]
    push_cast
    rfl

/-- Explicit value in Proposition 3.4(ii) (`main.tex:108`): `delta (k ^ 2) = 2 * k` for
`k ≥ 1`. -/
theorem delta_sq {k : ℕ} (hk : 1 ≤ k) : delta (k ^ 2) = 2 * k := by
  have hk2 : 0 < k ^ 2 := by positivity
  have he_eq : eps (k ^ 2) = k := by
    refine le_antisymm ?_ (le_eps hk2 (dvd_pow_self k (by norm_num)) le_rfl)
    have hsq : eps (k ^ 2) ^ 2 ≤ k ^ 2 := eps_sq_le hk2
    nlinarith
  rw [delta_eq_eps_add_div hk2, he_eq, sq, Nat.mul_div_cancel_left _ hk]
  ring

/-- Proposition 3.5(i) lower bound (`main.tex:113`): `2 ≤ delta n` for `n ≥ 1`. -/
theorem two_le_delta {n : ℕ} (hn : 0 < n) : 2 ≤ delta n := by
  obtain ⟨⟨r, s⟩, hB, hsum⟩ := exists_mem_B_delta hn
  have hpos := pos_of_mem_B hB
  omega

/-- Proposition 3.5(i) upper bound (`main.tex:113`): `delta n ≤ n + 1` for `n ≥ 1`. -/
theorem delta_le_add_one {n : ℕ} (hn : 0 < n) : delta n ≤ n + 1 := by
  simpa [add_comm] using delta_le_of_mem_B (mem_B_iff.mpr ⟨hn, one_mul n, hn.ne'⟩)

/-- Proposition 3.5(ii) (`main.tex:114`): `delta n = n + 1` iff `n = 1` or `n` is prime. -/
theorem delta_eq_add_one_iff {n : ℕ} (hn : 0 < n) : delta n = n + 1 ↔ n = 1 ∨ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hgt1 : 1 < n := by omega
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hnot.1
    have hr_gt1 : 1 < r := hr_prime.one_lt
    have hr_lt : r < n := lt_of_le_of_ne (Nat.le_of_dvd hn hr_dvd) (by
      rintro rfl
      exact hnot.2 hr_prime)
    have hq_pos : 0 < n / r := Nat.div_pos (Nat.le_of_dvd hn hr_dvd) hr_prime.pos
    have hq_gt1 : 1 < n / r := by
      by_contra hle
      have hq1 : n / r = 1 := by omega
      have hmul : r * (n / r) = n := Nat.mul_div_cancel' hr_dvd
      rw [hq1, mul_one] at hmul
      omega
    have hle_sum : delta n ≤ r + n / r := delta_le_add_div hn hr_dvd
    have hsum_le : r + n / r ≤ n := by
      have hmul : r * (n / r) = n := Nat.mul_div_cancel' hr_dvd
      nlinarith
    omega
  · rintro (rfl | hp)
    · decide
    · refine le_antisymm (delta_le_add_one hn) (le_delta hn fun r s hrs ↦ ?_)
      rw [mem_B_iff] at hrs
      rcases hrs with ⟨hle, hmul, _⟩
      have hpos := pos_of_mem_BSet hn (mem_BSet_iff.mpr ⟨hle, hmul⟩)
      have hdvd : r ∣ n := ⟨s, hmul.symm⟩
      rcases hp.eq_one_or_self_of_dvd r hdvd with rfl | hr_eq
      · omega
      · subst hr_eq
        have hs1 : s = 1 := by
          have : r * s = r * 1 := by simpa [mul_one] using hmul
          exact Nat.eq_of_mul_eq_mul_left hn this
        omega

end Papers.arxiv_2503_14373
