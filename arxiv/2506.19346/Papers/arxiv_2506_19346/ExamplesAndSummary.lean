module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Two classes
   of NMDS codes from Roth-Lempel codes", arXiv:2506.19346 (v1),
   https://arxiv.org/abs/2506.19346v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19346.UnitsRL
public import Papers.arxiv_2506_19346.FieldRL
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.CharP.Two

/-!
# Worked Examples and Classification Summary Table for Roth-Lempel NMDS/MDS Codes

This module formalizes the worked examples from Sections 3–4 and the summary classification
table of Section 5 of Zhonghao Liang and Qunying Liao, *"Two classes of NMDS codes from
Roth-Lempel codes"* (`arXiv:2506.19346v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2506_19346.example_3_1_weightDistribution`,
  `Papers.arxiv_2506_19346.example_3_1_q9`:
  polynomial weight distribution in characteristic `3` and `[10, 5, 5]_9` specialization over
  `GaloisField 3 2`.
* `Papers.arxiv_2506_19346.example_4_1_weightDistribution`,
  `Papers.arxiv_2506_19346.example_4_1_q9`,
  `Papers.arxiv_2506_19346.example_4_2_weightDistribution`,
  `Papers.arxiv_2506_19346.example_4_2_q9`:
  polynomial weight distributions in characteristic `3` and `[11, 4, 7]_9`, `[11, 6, 5]_9`
  specializations over `GaloisField 3 2`.
* `Papers.arxiv_2506_19346.example_4_3_k3_M0`,
  `Papers.arxiv_2506_19346.example_4_4_k7_M0`,
  `Papers.arxiv_2506_19346.example_4_5_k3_MDS`,
  `Papers.arxiv_2506_19346.example_4_6_k3_NMDS`,
  `Papers.arxiv_2506_19346.example_4_7_k7_MDS`,
  `Papers.arxiv_2506_19346.example_4_8_k7_NMDS`:
  MDS and NMDS examples over `GaloisField 2 3` at `k = 3` and `k = 7` (`\label{k3Fqexample1}`–
  `\label{RL2Fqq-1example2}`).
* `Papers.arxiv_2506_19346.classification_summary_table1`,
  `Papers.arxiv_2506_19346.errata_table1_counterexample`:
  bundled classification summary of MDS and NMDS regimes and counterexample to misplaced MDS
  checkmarks in Table 1.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2506_19346

section BinomialHelpers

private lemma choose_two_int {n : ℕ} (hn : 2 ≤ n) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h_eq | hm
    · rw [← h_eq]
      norm_num [Nat.choose_self]
    · rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      linear_combination ih (by omega)

private lemma choose_three_int {n : ℕ} (hn : 3 ≤ n) :
    6 * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h_eq | hm
    · rw [← h_eq]
      norm_num [Nat.choose_self]
    · rw [Nat.choose_succ_succ]
      have h2 := choose_two_int (by omega : 2 ≤ m)
      push_cast
      linear_combination 3 * h2 + ih (by omega)

private lemma choose_four_int {n : ℕ} (hn : 4 ≤ n) :
    24 * (n.choose 4 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h_eq | hm
    · rw [← h_eq]
      norm_num [Nat.choose_self]
    · rw [Nat.choose_succ_succ]
      have h3 := choose_three_int (by omega : 3 ≤ m)
      push_cast
      linear_combination 4 * h3 + ih (by omega)

private lemma choose_five_int {n : ℕ} (hn : 5 ≤ n) :
    120 * (n.choose 5 : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h_eq | hm
    · rw [← h_eq]
      norm_num [Nat.choose_self]
    · rw [Nat.choose_succ_succ]
      have h4 := choose_four_int (by omega : 4 ≤ m)
      push_cast
      linear_combination 5 * h4 + ih (by omega)

private lemma choose_six_int {n : ℕ} (hn : 6 ≤ n) :
    720 * (n.choose 6 : ℤ) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4) * ((n : ℤ) - 5) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h_eq | hm
    · rw [← h_eq]
      norm_num [Nat.choose_self]
    · rw [Nat.choose_succ_succ]
      have h5 := choose_five_int (by omega : 5 ≤ m)
      push_cast
      linear_combination 6 * h5 + ih (by omega)

private lemma example_mat_det_ne_zero {F : Type*} [Field F] (hp : ringChar F = 3) :
    (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (2 : F) else 1).det ≠ 0 := by
  have hchar : CharP F 3 := hp ▸ ringChar.charP F
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, zero_ne_one, false_and, ↓reduceIte,
    one_ne_zero, and_false, and_self, mul_one, mul_two]
  intro h
  have h1 : (1 : F) = 0 := by linear_combination -h
  exact one_ne_zero h1

private lemma example_mat_entries_ne_zero {F : Type*} [Field F] (hp : ringChar F = 3) :
    let M : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (2 : F) else 1
    M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0 := by
  intro M
  have hchar : CharP F 3 := hp ▸ ringChar.charP F
  refine ⟨by simp [M], by simp [M], ?_, by simp [M]⟩
  simp only [M, Matrix.of_apply, and_self, ↓reduceIte]
  intro h2
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h1 : (1 : F) = 0 := by linear_combination h3 - h2
  exact one_ne_zero h1

private lemma galoisField_card_and_char {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    [Fintype (GaloisField p n)] :
    Fintype.card (GaloisField p n) = p ^ n ∧ ringChar (GaloisField p n) = p :=
  ⟨Fintype.card_eq_nat_card.trans (GaloisField.card p n hn.ne'), ringChar.eq (GaloisField p n) p⟩

private lemma weight_eq_of_mul_cast {m i : ℕ} (j c : ℕ) {f : ℕ → ℕ} (hm : 0 < m) (hij : i = j)
    {rhs : ℤ} (h : (m : ℤ) * (f i : ℤ) = rhs) (hr : rhs = ((m * c : ℕ) : ℤ)) :
    f j = c := by
  subst hij
  have : (m : ℤ) * (f i : ℤ) = (m : ℤ) * (c : ℤ) := h.trans (by simpa using hr)
  exact_mod_cast mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) this

private lemma weight3_eq_of_mul_cast {f : ℕ → ℕ} {m₀ m₁ m₂ i₀ i₁ i₂ : ℕ}
    (j₀ c₀ j₁ c₁ j₂ c₂ : ℕ) {r₀ r₁ r₂ : ℤ}
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (e₀ : i₀ = j₀) (e₁ : i₁ = j₁) (e₂ : i₂ = j₂)
    (h₀ : (m₀ : ℤ) * (f i₀ : ℤ) = r₀) (hr₀ : r₀ = ((m₀ * c₀ : ℕ) : ℤ))
    (h₁ : (m₁ : ℤ) * (f i₁ : ℤ) = r₁) (hr₁ : r₁ = ((m₁ * c₁ : ℕ) : ℤ))
    (h₂ : (m₂ : ℤ) * (f i₂ : ℤ) = r₂) (hr₂ : r₂ = ((m₂ * c₂ : ℕ) : ℤ)) :
    f j₀ = c₀ ∧ f j₁ = c₁ ∧ f j₂ = c₂ :=
  ⟨weight_eq_of_mul_cast j₀ c₀ hm₀ e₀ h₀ hr₀, weight_eq_of_mul_cast j₁ c₁ hm₁ e₁ h₁ hr₁,
    weight_eq_of_mul_cast j₂ c₂ hm₂ e₂ h₂ hr₂⟩

end BinomialHelpers

/-! ### Characteristic `3` Examples -/

section CharacteristicThreeExamples

/-- **Characteristic `3` unit-set example (`\label{RL1example}`, general `q = 3^m ≥ 9`)**:
For `char(𝔽_q) = 3`, `9 ≤ q`, `k = 5`, and `M = [[1, 1], [2, 1]]`, `RL_5(𝔽_q^*, M)` is a
`[q + 1, 5, q - 4]_q` NMDS code whose weight enumerator coefficients satisfy the exact polynomial
identities in `q`. -/
theorem example_3_1_weightDistribution {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hp : ringChar F = 3) (hq : 9 ≤ Fintype.card F) :
    let M : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (2 : F) else 1
    let C := rothLempelCode (Units.val : Fˣ → F) 5 M
    let q : ℤ := Fintype.card F
    TauCeti.IsNMDS C ∧
      12 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 4) : ℤ) =
        (q - 1) * (q - 3) * (q ^ 2 - 7 * q + 14) ∧
      24 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 3) : ℤ) =
        (q - 1) * (q ^ 4 - 12 * q ^ 3 + 99 * q ^ 2 - 348 * q + 420) ∧
      12 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 2) : ℤ) =
        (q - 1) * (16 * q ^ 3 - 100 * q ^ 2 + 344 * q - 420) ∧
      12 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 1) : ℤ) =
        (q - 1) * (3 * q ^ 4 - 10 * q ^ 3 + 115 * q ^ 2 - 332 * q + 420) ∧
      12 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F) : ℤ) =
        (q - 1) * (4 * q ^ 4 + 15 * q ^ 3 - 54 * q ^ 2 + 177 * q - 198) ∧
      24 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 1) : ℤ) =
        (q - 1) * (9 * q ^ 4 - 8 * q ^ 3 + 23 * q ^ 2 - 76 * q + 84) := by
  intro M C q
  have hM : M.det ≠ 0 := example_mat_det_ne_zero hp
  have hk_range : (4 ≤ 5 ∧ 5 ≤ Fintype.card F - 3 ∧ ringChar F = 2) ∨
      (3 ≤ 5 ∧ 5 ≤ Fintype.card F - 2 ∧ ringChar F ≠ 2) :=
    Or.inr ⟨by norm_num, by omega, by omega⟩
  have hnmds : TauCeti.IsNMDS C := isNMDS_rothLempelCode_units hk_range hM
  have hlen : Fintype.card (Fˣ ⊕ Fin 2) = Fintype.card F + 1 := by
    rw [Fintype.card_sum, Fintype.card_units, Fintype.card_fin]
    omega
  have hdim : Module.finrank F C = 5 := by
    refine finrank_rothLempelCode Units.val_injective ?_ M
    rw [Fintype.card_units]
    omega
  have hd : (C : Set (Fˣ ⊕ Fin 2 → F)).hammingMinDist = Fintype.card (Fˣ ⊕ Fin 2) - 5 := by
    rw [hnmds.hammingMinDist_eq, hdim]
  have hd_dual : (C.euclideanDual : Set (Fˣ ⊕ Fin 2 → F)).hammingMinDist = 5 := by
    rw [hnmds.hammingMinDist_euclideanDual_eq, hdim]
  have hmin := weightDistribution_min_rothLempelCode_units_eq hk_range hM
  obtain ⟨hM00, hM01, hM10, hM11⟩ := example_mat_entries_ne_zero (F := F) hp
  have hprod_ne : M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hM00 hM10) hM01) hM11
  rw [ite_eq_left hprod_ne, hp] at hmin
  have hdiv : (5 - 1) / 3 = 1 := by norm_num
  rw [hdiv] at hmin
  have hsign : (-1 : ℤ) ^ (5 + 1) = 1 := by norm_num
  rw [hsign, Nat.choose_one_right] at hmin
  have hq_div : (Fintype.card F / 3 : ℤ) * 3 = q := by
    have hdvd : 3 ∣ Fintype.card F := hp ▸ ringChar_dvd_card
    have hnat : (Fintype.card F / 3 : ℤ) * 3 = (Fintype.card F : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    exact hnat
  have hch4 := choose_four_int (by omega : 4 ≤ Fintype.card F - 1)
  push_cast [show 1 ≤ Fintype.card F by omega] at hch4
  have hA0 : 12 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 4) : ℤ) =
      (q - 1) * (q - 3) * (q ^ 2 - 7 * q + 14) := by
    have hmul :
        q * (12 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 4) : ℤ)) =
          q * ((q - 1) * (q - 3) * (q ^ 2 - 7 * q + 14)) := by
      have hmin' : q * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 4) : ℤ) =
          2 * (q - 1) * ((Fintype.card F - 1).choose 4 : ℤ) +
            2 * (q - 1) * ((Fintype.card F / 3 - 1 : ℕ) : ℤ) := by
        simpa [C, q] using hmin
      have hsub1 : ((Fintype.card F / 3 - 1 : ℕ) : ℤ) = (Fintype.card F / 3 : ℤ) - 1 := by
        have hdvd : 3 ∣ Fintype.card F := hp ▸ ringChar_dvd_card
        have hpos : 1 ≤ Fintype.card F / 3 := Nat.div_pos (by omega) (by norm_num)
        exact Nat.cast_sub hpos
      rw [hsub1] at hmin'
      linear_combination 12 * hmin' + (q - 1) * hch4 + 8 * (q - 1) * hq_div
    exact mul_left_cancel₀ (by positivity : q ≠ 0) hmul
  have hw := fun ℓ hℓ1 hℓ5 ↦
    weightDistribution_eq_of_isNMDS (C := C) (k := 5) (ℓ := ℓ) hdim hd hd_dual hℓ1 hℓ5
  have hch_n1 := Nat.choose_one_right (Fintype.card (Fˣ ⊕ Fin 2))
  have hch_n2 := choose_two_int (by omega : 2 ≤ Fintype.card (Fˣ ⊕ Fin 2))
  have hch_n3 := choose_three_int (by omega : 3 ≤ Fintype.card (Fˣ ⊕ Fin 2))
  have hch_n4 := choose_four_int (by omega : 4 ≤ Fintype.card (Fˣ ⊕ Fin 2))
  rw [hlen] at hch_n1 hch_n2 hch_n3 hch_n4
  push_cast at hch_n2 hch_n3 hch_n4
  have hA1 : 24 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 3) : ℤ) =
      (q - 1) * (q ^ 4 - 12 * q ^ 3 + 99 * q ^ 2 - 348 * q + 420) := by
    have h1 := hw 1 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 1 - 5 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 1 = Fintype.card F - 3 by omega,
      show 5 - 1 = 4 by norm_num] at h1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right] at h1
    linear_combination 24 * h1 + (q - 1) * hch_n4 - 10 * hA0
  have hA2 : 12 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 2) : ℤ) =
      (q - 1) * (16 * q ^ 3 - 100 * q ^ 2 + 344 * q - 420) := by
    have h2 := hw 2 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 1 - 5 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 2 = Fintype.card F - 2 by omega,
      show 5 - 2 = 3 by norm_num] at h2
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h2
    have hch_w1 : ((Fintype.card F - 2 : ℕ) : ℤ) = q - 2 := Nat.cast_sub (by omega)
    have hch52 : (5 : ℕ).choose 2 = 10 := by decide
    rw [hch_w1, hch52] at h2
    linear_combination 12 * h2 + 6 * (q - 1) * hch_n3 + 10 * hA0
  have hA3 : 12 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 1) : ℤ) =
      (q - 1) * (3 * q ^ 4 - 10 * q ^ 3 + 115 * q ^ 2 - 332 * q + 420) := by
    have h3 := hw 3 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 1 - 5 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 3 = Fintype.card F - 1 by omega,
      show 5 - 3 = 2 by norm_num] at h3
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h3
    have hch_w1 : ((Fintype.card F - 1 : ℕ) : ℤ) = q - 1 := Nat.cast_sub (by omega)
    have hch_w2 := choose_two_int (by omega : 2 ≤ Fintype.card F - 1)
    push_cast [show 1 ≤ Fintype.card F by omega] at hch_w2
    have hch53 : (5 : ℕ).choose 3 = 10 := by decide
    rw [hch_w1, hch53] at h3
    linear_combination 12 * h3 + 3 * (q ^ 3 - 2 * q ^ 2 + 7 * q - 6) * hch_n2 +
      6 * (q - 1) * ((Fintype.card F + 1).choose 2 : ℤ) * hch_w2 - 10 * hA0
  have hA4 : 12 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F) : ℤ) =
      (q - 1) * (4 * q ^ 4 + 15 * q ^ 3 - 54 * q ^ 2 + 177 * q - 198) := by
    have h4 := hw 4 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 1 - 5 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 4 = Fintype.card F by omega,
      show 5 - 4 = 1 by norm_num, hch_n1] at h4
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h4
    have hch_w2 := choose_two_int (by omega : 2 ≤ Fintype.card F)
    have hch_w3 := choose_three_int (by omega : 3 ≤ Fintype.card F)
    have hch54 : (5 : ℕ).choose 4 = 5 := by decide
    rw [hch54] at h4
    push_cast at h4
    linear_combination 12 * h4 + 6 * (q + 1) * (q ^ 2 - 1) * hch_w2 -
      2 * (q + 1) * (q - 1) * hch_w3 + 5 * hA0
  have hA5 : 24 * ((C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 1) : ℤ) =
      (q - 1) * (9 * q ^ 4 - 8 * q ^ 3 + 23 * q ^ 2 - 76 * q + 84) := by
    have h5 := hw 5 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 1 - 5 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 5 = Fintype.card F + 1 by omega,
      show 5 - 5 = 0 by norm_num, Nat.choose_zero_right, Nat.choose_self] at h5
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h5
    have hch_w2 := choose_two_int (by omega : 2 ≤ Fintype.card F + 1)
    have hch_w3 := choose_three_int (by omega : 3 ≤ Fintype.card F + 1)
    have hch_w4 := choose_four_int (by omega : 4 ≤ Fintype.card F + 1)
    push_cast at h5 hch_w2 hch_w3 hch_w4
    linear_combination 24 * h5 + 12 * (q ^ 3 - 1) * hch_w2 - 4 * (q ^ 2 - 1) * hch_w3 +
      (q - 1) * hch_w4 - 2 * hA0
  exact ⟨hnmds, hA0, hA1, hA2, hA3, hA4, hA5⟩

/-- **Characteristic `3` unit-set example over `𝔽_9` (`\label{RL1example}`, `m = 2`)**:
Over `F = GaloisField 3 2` (`q = 9`), `RL_5(𝔽_9^*, [[1, 1], [2, 1]])` is a `[10, 5, 5]_9` NMDS code
with weight enumerator
`1 + 128 x^5 + 1040 x^6 + 4160 x^7 + 12760 x^8 + 22800 x^9 + 18160 x^{10}`. -/
theorem example_3_1_q9 :
    let F := GaloisField 3 2; let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
      if i = 1 ∧ j = 0 then (2 : F) else 1
    let C := rothLempelCode (Units.val : Fˣ → F) 5 M
    TauCeti.IsNMDS C ∧ Module.finrank F C = 5 ∧
      (C : Set (Fˣ ⊕ Fin 2 → F)).hammingMinDist = 5 ∧
      (C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution 5 = 128 ∧
      (C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution 6 = 1040 ∧
      (C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution 7 = 4160 ∧
      (C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution 8 = 12760 ∧
      (C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution 9 = 22800 ∧
      (C : Set (Fˣ ⊕ Fin 2 → F)).weightDistribution 10 = 18160 := by
  intro F _ _ M C
  obtain ⟨hcard, hchar⟩ := galoisField_card_and_char (p := 3) (n := 2) (by norm_num)
  obtain ⟨hnmds, h0, h1, h2, h3, h4, h5⟩ :=
    example_3_1_weightDistribution (F := F) hchar (by rw [hcard]; norm_num)
  have hdim : Module.finrank F C = 5 := by
    refine finrank_rothLempelCode Units.val_injective ?_ M
    rw [Fintype.card_units, hcard]
    norm_num
  have hd : (C : Set (Fˣ ⊕ Fin 2 → F)).hammingMinDist = 5 := by
    rw [hnmds.hammingMinDist_eq, hdim, Fintype.card_sum, Fintype.card_units,
      Fintype.card_fin, hcard]
    norm_num
  dsimp only [M, C] at *
  rw [hcard] at h0 h1 h2 h3 h4 h5
  have w02 := weight3_eq_of_mul_cast 5 128 6 1040 7 4160 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h0 (by norm_num) h1 (by norm_num) h2 (by norm_num)
  have w35 := weight3_eq_of_mul_cast 8 12760 9 22800 10 18160 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
    (by norm_num)
  exact ⟨hnmds, hdim, hd, w02.1, w02.2.1, w02.2.2, w35.1, w35.2.1, w35.2.2⟩

/-- **Characteristic `3` field example for `k = 4` (`\label{RL2example3}`, `q = 3^m ≥ 9`)**:
For `char(𝔽_q) = 3`, `9 ≤ q`, `k = 4`, and `M = [[1, 1], [2, 1]]`, `RL_4(𝔽_q, M)` is a
`[q + 2, 4, q - 2]_q` NMDS code with exact polynomial weight distribution. -/
theorem example_4_1_weightDistribution {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hp : ringChar F = 3) (hq : 9 ≤ Fintype.card F) :
    let M : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (2 : F) else 1
    let C := rothLempelCode (id : F → F) 4 M
    let q : ℤ := Fintype.card F
    TauCeti.IsNMDS C ∧
      3 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 2) : ℤ) =
        q * (q - 1) * (q - 3) ∧
      6 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 1) : ℤ) =
        q * (q - 1) * (q ^ 2 - 5 * q + 26) ∧
      2 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F) : ℤ) =
        (q - 1) * (5 * q ^ 2 - 9 * q + 2) ∧
      6 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 1) : ℤ) =
        q * (q - 1) * (3 * q ^ 2 - 5 * q + 18) ∧
      6 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 2) : ℤ) =
        q * (q - 1) * (2 * q ^ 2 - q - 5) := by
  intro M C q
  have hM : M.det ≠ 0 := example_mat_det_ne_zero hp
  have hk_range : (4 ≤ 4 ∧ 4 ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ 4 ∧ 4 ≤ Fintype.card F ∧ ringChar F ≠ 2) :=
    Or.inr ⟨by norm_num, by omega, by omega⟩
  have hnmds : TauCeti.IsNMDS C := isNMDS_rothLempelCode_field hk_range hM
  have hlen : Fintype.card (F ⊕ Fin 2) = Fintype.card F + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hdim : Module.finrank F C = 4 :=
    finrank_rothLempelCode Function.injective_id (by omega) M
  have hd : (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = Fintype.card (F ⊕ Fin 2) - 4 := by
    rw [hnmds.hammingMinDist_eq, hdim]
  have hd_dual : (C.euclideanDual : Set (F ⊕ Fin 2 → F)).hammingMinDist = 4 := by
    rw [hnmds.hammingMinDist_euclideanDual_eq, hdim]
  have hmin := weightDistribution_min_rothLempelCode_field_eq_of_dvd hk_range hM
    (by rw [hp])
  obtain ⟨hM00, hM01, hM10, hM11⟩ := example_mat_entries_ne_zero (F := F) hp
  have hprod_ne : M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hM00 hM10) hM01) hM11
  rw [ite_eq_left hprod_ne, hp] at hmin
  have hdiv : (4 - 1) / 3 = 1 := by norm_num
  rw [hdiv] at hmin
  have hsign : (-1 : ℤ) ^ (4 + 1) = -1 := by norm_num
  rw [hsign, Nat.choose_one_right] at hmin
  have hq_div : (Fintype.card F / 3 : ℤ) * 3 = q := by
    have hdvd : 3 ∣ Fintype.card F := hp ▸ ringChar_dvd_card
    have hnat : (Fintype.card F / 3 : ℤ) * 3 = (Fintype.card F : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    exact hnat
  have hch3 := choose_three_int (by omega : 3 ≤ Fintype.card F)
  have hA0 : 3 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 2) : ℤ) =
      q * (q - 1) * (q - 3) := by
    have hmul : q * (3 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 2) : ℤ)) =
        q * (q * (q - 1) * (q - 3)) := by
      have hmin' : q * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 2) : ℤ) =
          2 * (q - 1) * ((Fintype.card F).choose 3 : ℤ) +
            (-1) * (2 * (q - 1)) * (Fintype.card F / 3 : ℤ) := by
        simpa [C, q] using hmin
      linear_combination 3 * hmin' + (q - 1) * hch3 - 2 * (q - 1) * hq_div
    exact mul_left_cancel₀ (by positivity : q ≠ 0) hmul
  have hw := fun ℓ hℓ1 hℓ4 ↦
    weightDistribution_eq_of_isNMDS (C := C) (k := 4) (ℓ := ℓ) hdim hd hd_dual hℓ1 hℓ4
  have hch_n1 := Nat.choose_one_right (Fintype.card (F ⊕ Fin 2))
  have hch_n2 := choose_two_int (by omega : 2 ≤ Fintype.card (F ⊕ Fin 2))
  have hch_n3 := choose_three_int (by omega : 3 ≤ Fintype.card (F ⊕ Fin 2))
  rw [hlen] at hch_n1 hch_n2 hch_n3
  push_cast at hch_n2 hch_n3
  have hA1 : 6 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 1) : ℤ) =
      q * (q - 1) * (q ^ 2 - 5 * q + 26) := by
    have h1 := hw 1 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 2 - 4 = Fintype.card F - 2 by omega,
      show Fintype.card F - 2 + 1 = Fintype.card F - 1 by omega,
      show 4 - 1 = 3 by norm_num] at h1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right] at h1
    linear_combination 6 * h1 + (q - 1) * hch_n3 - 8 * hA0
  have hA2 : 2 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F) : ℤ) =
      (q - 1) * (5 * q ^ 2 - 9 * q + 2) := by
    have h2 := hw 2 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 2 - 4 = Fintype.card F - 2 by omega,
      show Fintype.card F - 2 + 2 = Fintype.card F by omega,
      show 4 - 2 = 2 by norm_num] at h2
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h2
    have hch42 : (4 : ℕ).choose 2 = 6 := by decide
    rw [hch42] at h2
    linear_combination 2 * h2 + (q - 1) * hch_n2 + 4 * hA0
  have hA3 : 6 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 1) : ℤ) =
      q * (q - 1) * (3 * q ^ 2 - 5 * q + 18) := by
    have h3 := hw 3 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 2 - 4 = Fintype.card F - 2 by omega,
      show Fintype.card F - 2 + 3 = Fintype.card F + 1 by omega,
      show 4 - 3 = 1 by norm_num, hch_n1] at h3
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h3
    have hch_w2 := choose_two_int (by omega : 2 ≤ Fintype.card F + 1)
    push_cast at h3 hch_w2
    have hch43 : (4 : ℕ).choose 3 = 4 := by decide
    rw [hch43] at h3
    linear_combination 6 * h3 + 3 * (q + 2) * (q - 1) * hch_w2 - 8 * hA0
  have hA4 : 6 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 2) : ℤ) =
      q * (q - 1) * (2 * q ^ 2 - q - 5) := by
    have h4 := hw 4 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 2 - 4 = Fintype.card F - 2 by omega,
      show Fintype.card F - 2 + 4 = Fintype.card F + 2 by omega,
      show 4 - 4 = 0 by norm_num, Nat.choose_zero_right, Nat.choose_self] at h4
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h4
    have hch_w2 := choose_two_int (by omega : 2 ≤ Fintype.card F + 2)
    have hch_w3 := choose_three_int (by omega : 3 ≤ Fintype.card F + 2)
    push_cast at h4 hch_w2 hch_w3
    linear_combination 6 * h4 + 3 * (q ^ 2 - 1) * hch_w2 - (q - 1) * hch_w3 + 2 * hA0
  exact ⟨hnmds, hA0, hA1, hA2, hA3, hA4⟩

/-- **Characteristic `3` field example over `𝔽_9` for `k = 4` (`\label{RL2example3}`, `m = 2`)**:
Over `F = GaloisField 3 2` (`q = 9`), `RL_4(𝔽_9, [[1, 1], [2, 1]])` is an `[11, 4, 7]_9` NMDS code
with weight enumerator `1 + 144 x^7 + 744 x^8 + 1304 x^9 + 2592 x^{10} + 1776 x^{11}`. -/
theorem example_4_1_q9 :
    let F := GaloisField 3 2; let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
      if i = 1 ∧ j = 0 then (2 : F) else 1
    let C := rothLempelCode (id : F → F) 4 M
    TauCeti.IsNMDS C ∧ Module.finrank F C = 4 ∧
      (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 7 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 7 = 144 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 8 = 744 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 9 = 1304 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 10 = 2592 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 11 = 1776 := by
  intro F _ _ M C
  obtain ⟨hcard, hchar⟩ := galoisField_card_and_char (p := 3) (n := 2) (by norm_num)
  obtain ⟨hnmds, h0, h1, h2, h3, h4⟩ :=
    example_4_1_weightDistribution (F := F) hchar (by rw [hcard]; norm_num)
  have hdim : Module.finrank F C = 4 :=
    finrank_rothLempelCode Function.injective_id (by rw [hcard]; norm_num) M
  have hd : (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 7 := by
    rw [hnmds.hammingMinDist_eq, hdim, Fintype.card_sum, Fintype.card_fin, hcard]
    norm_num
  dsimp only [M, C] at *
  rw [hcard] at h0 h1 h2 h3 h4
  have w02 := weight3_eq_of_mul_cast 7 144 8 744 9 1304 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h0 (by norm_num) h1 (by norm_num) h2 (by norm_num)
  have w3 := weight_eq_of_mul_cast 10 2592 (by norm_num) (by norm_num) h3 (by norm_num)
  have w4 := weight_eq_of_mul_cast 11 1776 (by norm_num) (by norm_num) h4 (by norm_num)
  exact ⟨hnmds, hdim, hd, w02.1, w02.2.1, w02.2.2, w3, w4⟩

/-- **Characteristic `3` field example for `k = 6` (`\label{RL2example4}`, `q = 3^m ≥ 9`)**:
For `char(𝔽_q) = 3`, `9 ≤ q`, `k = 6`, and `M = [[1, 1], [2, 1]]`, `RL_6(𝔽_q, M)` is a
`[q + 2, 6, q - 4]_q` NMDS code with exact polynomial weight distribution. -/
theorem example_4_2_weightDistribution {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hp : ringChar F = 3) (hq : 9 ≤ Fintype.card F) :
    let M : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (2 : F) else 1
    let C := rothLempelCode (id : F → F) 6 M
    let q : ℤ := Fintype.card F
    TauCeti.IsNMDS C ∧
      60 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 4) : ℤ) =
        (q - 1) ^ 2 * (q - 2) * (q - 3) * (q - 4) ∧
      120 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 3) : ℤ) =
        (q - 1) ^ 2 * (q - 2) * (q ^ 3 - 9 * q ^ 2 + 86 * q - 144) ∧
      8 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 2) : ℤ) =
        (q - 1) ^ 2 * (3 * q ^ 3 - 15 * q ^ 2 + 54 * q - 48) ∧
      12 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 1) : ℤ) =
        (q - 1) * (q ^ 5 - 2 * q ^ 4 + 45 * q ^ 3 - 124 * q ^ 2 + 212 * q - 96) ∧
      6 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F) : ℤ) =
        (q - 1) * (q ^ 5 + 6 * q ^ 4 - 11 * q ^ 3 + 51 * q ^ 2 - 71 * q + 42) ∧
      40 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 1) : ℤ) =
        (q - 1) * (15 * q ^ 5 + 16 * q ^ 4 + 25 * q ^ 3 - 140 * q ^ 2 + 180 * q - 96) ∧
      120 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 2) : ℤ) =
        (q - 1) * (44 * q ^ 5 - 63 * q ^ 4 - 10 * q ^ 3 + 75 * q ^ 2 - 94 * q + 48) := by
  intro M C q
  have hM : M.det ≠ 0 := example_mat_det_ne_zero hp
  have hk_range : (4 ≤ 6 ∧ 6 ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ 6 ∧ 6 ≤ Fintype.card F ∧ ringChar F ≠ 2) :=
    Or.inr ⟨by norm_num, by omega, by omega⟩
  have hnmds : TauCeti.IsNMDS C := isNMDS_rothLempelCode_field hk_range hM
  have hlen : Fintype.card (F ⊕ Fin 2) = Fintype.card F + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hdim : Module.finrank F C = 6 :=
    finrank_rothLempelCode Function.injective_id (by omega) M
  have hd : (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = Fintype.card (F ⊕ Fin 2) - 6 := by
    rw [hnmds.hammingMinDist_eq, hdim]
  have hd_dual : (C.euclideanDual : Set (F ⊕ Fin 2 → F)).hammingMinDist = 6 := by
    rw [hnmds.hammingMinDist_euclideanDual_eq, hdim]
  have hmin := weightDistribution_min_rothLempelCode_field_eq_of_not_dvd hk_range hM
    (by rw [hp]; norm_num)
  obtain ⟨hM00, hM01, hM10, hM11⟩ := example_mat_entries_ne_zero (F := F) hp
  have hprod_ne : M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hM00 hM01) hM10) hM11
  have hcond : (M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0) ∨
      (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
      (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) := Or.inl hprod_ne
  rw [ite_eq_left hcond] at hmin
  have hch5 := choose_five_int (by omega : 5 ≤ Fintype.card F)
  have hA0 : 60 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 4) : ℤ) =
      (q - 1) ^ 2 * (q - 2) * (q - 3) * (q - 4) := by
    have hmul : q * (60 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 4) : ℤ)) =
        q * ((q - 1) ^ 2 * (q - 2) * (q - 3) * (q - 4)) := by
      have hmin' : q * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 4) : ℤ) =
          2 * (q - 1) * ((Fintype.card F).choose 5 : ℤ) := by
        simpa [C, q] using hmin
      linear_combination 60 * hmin' + (q - 1) * hch5
    exact mul_left_cancel₀ (by positivity : q ≠ 0) hmul
  have hw := fun ℓ hℓ1 hℓ6 ↦
    weightDistribution_eq_of_isNMDS (C := C) (k := 6) (ℓ := ℓ) hdim hd hd_dual hℓ1 hℓ6
  have hch_n1 := Nat.choose_one_right (Fintype.card (F ⊕ Fin 2))
  have hch_n2 := choose_two_int (by omega : 2 ≤ Fintype.card (F ⊕ Fin 2))
  have hch_n3 := choose_three_int (by omega : 3 ≤ Fintype.card (F ⊕ Fin 2))
  have hch_n4 := choose_four_int (by omega : 4 ≤ Fintype.card (F ⊕ Fin 2))
  have hch_n5 := choose_five_int (by omega : 5 ≤ Fintype.card (F ⊕ Fin 2))
  rw [hlen] at hch_n1 hch_n2 hch_n3 hch_n4 hch_n5
  push_cast at hch_n2 hch_n3 hch_n4 hch_n5
  have hA1 : 120 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 3) : ℤ) =
      (q - 1) ^ 2 * (q - 2) * (q ^ 3 - 9 * q ^ 2 + 86 * q - 144) := by
    have h1 := hw 1 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 2 - 6 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 1 = Fintype.card F - 3 by omega,
      show 6 - 1 = 5 by norm_num] at h1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right] at h1
    linear_combination 120 * h1 + (q - 1) * hch_n5 - 12 * hA0
  have hA2 : 8 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 2) : ℤ) =
      (q - 1) ^ 2 * (3 * q ^ 3 - 15 * q ^ 2 + 54 * q - 48) := by
    have h2 := hw 2 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 2 - 6 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 2 = Fintype.card F - 2 by omega,
      show 6 - 2 = 4 by norm_num] at h2
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h2
    have hch_w1 : ((Fintype.card F - 2 : ℕ) : ℤ) = q - 2 := Nat.cast_sub (by omega)
    have hch62 : (6 : ℕ).choose 2 = 15 := by decide
    rw [hch_w1, hch62] at h2
    have h3 : 3 * (8 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 2) : ℤ)) =
        3 * ((q - 1) ^ 2 * (3 * q ^ 3 - 15 * q ^ 2 + 54 * q - 48)) := by
      linear_combination 24 * h2 + 3 * (q - 1) * hch_n4 + 6 * hA0
    exact mul_left_cancel₀ (by norm_num) h3
  have hA3 : 12 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F - 1) : ℤ) =
      (q - 1) * (q ^ 5 - 2 * q ^ 4 + 45 * q ^ 3 - 124 * q ^ 2 + 212 * q - 96) := by
    have h3 := hw 3 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 2 - 6 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 3 = Fintype.card F - 1 by omega,
      show 6 - 3 = 3 by norm_num] at h3
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h3
    have hch_w1 : ((Fintype.card F - 1 : ℕ) : ℤ) = q - 1 := Nat.cast_sub (by omega)
    have hch_w2 := choose_two_int (by omega : 2 ≤ Fintype.card F - 1)
    push_cast [show 1 ≤ Fintype.card F by omega] at hch_w2
    have hch63 : (6 : ℕ).choose 3 = 20 := by decide
    rw [hch_w1, hch63] at h3
    linear_combination 12 * h3 + (q ^ 3 - 2 * q ^ 2 + 7 * q - 6) * hch_n3 +
      6 * (q - 1) * ((Fintype.card F + 2).choose 3 : ℤ) * hch_w2 - 4 * hA0
  have hA4 : 6 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F) : ℤ) =
      (q - 1) * (q ^ 5 + 6 * q ^ 4 - 11 * q ^ 3 + 51 * q ^ 2 - 71 * q + 42) := by
    have h4 := hw 4 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 2 - 6 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 4 = Fintype.card F by omega,
      show 6 - 4 = 2 by norm_num] at h4
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h4
    have hch_w2 := choose_two_int (by omega : 2 ≤ Fintype.card F)
    have hch_w3 := choose_three_int (by omega : 3 ≤ Fintype.card F)
    have hch64 : (6 : ℕ).choose 4 = 15 := by decide
    rw [hch64] at h4
    push_cast at h4
    have h2 : 2 * (6 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F) : ℤ)) =
        2 * ((q - 1) * (q ^ 5 + 6 * q ^ 4 - 11 * q ^ 3 + 51 * q ^ 2 - 71 * q + 42)) := by
      linear_combination 12 * h4 + (2 * q ^ 4 + q ^ 3 - 8 * q ^ 2 + 11 * q - 6) * hch_n2 +
        6 * (q ^ 2 - 1) * ((Fintype.card F + 2).choose 2 : ℤ) * hch_w2 -
        2 * (q - 1) * ((Fintype.card F + 2).choose 2 : ℤ) * hch_w3 + 3 * hA0
    exact mul_left_cancel₀ (by norm_num) h2
  have hA5 : 40 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 1) : ℤ) =
      (q - 1) * (15 * q ^ 5 + 16 * q ^ 4 + 25 * q ^ 3 - 140 * q ^ 2 + 180 * q - 96) := by
    have h5 := hw 5 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 2 - 6 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 5 = Fintype.card F + 1 by omega,
      show 6 - 5 = 1 by norm_num, hch_n1] at h5
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h5
    have hch_w2 := choose_two_int (by omega : 2 ≤ Fintype.card F + 1)
    have hch_w3 := choose_three_int (by omega : 3 ≤ Fintype.card F + 1)
    have hch_w4 := choose_four_int (by omega : 4 ≤ Fintype.card F + 1)
    push_cast at h5 hch_w2 hch_w3 hch_w4
    have hch65 : (6 : ℕ).choose 5 = 6 := by decide
    rw [hch65] at h5
    have h3 : 3 * (40 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 1) : ℤ)) =
        3 * ((q - 1) * (15 * q ^ 5 + 16 * q ^ 4 + 25 * q ^ 3 - 140 * q ^ 2 + 180 * q - 96)) := by
      linear_combination 120 * h5 + 60 * (q + 2) * (q ^ 3 - 1) * hch_w2 -
        20 * (q + 2) * (q ^ 2 - 1) * hch_w3 + 5 * (q + 2) * (q - 1) * hch_w4 - 12 * hA0
    exact mul_left_cancel₀ (by norm_num) h3
  have hA6 : 120 * ((C : Set (F ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 2) : ℤ) =
      (q - 1) * (44 * q ^ 5 - 63 * q ^ 4 - 10 * q ^ 3 + 75 * q ^ 2 - 94 * q + 48) := by
    have h6 := hw 6 (by norm_num) (by norm_num)
    rw [hlen, show Fintype.card F + 2 - 6 = Fintype.card F - 4 by omega,
      show Fintype.card F - 4 + 6 = Fintype.card F + 2 by omega,
      show 6 - 6 = 0 by norm_num, Nat.choose_zero_right, Nat.choose_self] at h6
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, tsub_zero, pow_one, Nat.choose_one_right,
      Nat.reduceSubDiff] at h6
    have hch_w2 := choose_two_int (by omega : 2 ≤ Fintype.card F + 2)
    have hch_w3 := choose_three_int (by omega : 3 ≤ Fintype.card F + 2)
    have hch_w4 := choose_four_int (by omega : 4 ≤ Fintype.card F + 2)
    have hch_w5 := choose_five_int (by omega : 5 ≤ Fintype.card F + 2)
    push_cast at h6 hch_w2 hch_w3 hch_w4 hch_w5
    linear_combination 120 * h6 + 60 * (q ^ 4 - 1) * hch_w2 - 20 * (q ^ 3 - 1) * hch_w3 +
      5 * (q ^ 2 - 1) * hch_w4 - (q - 1) * hch_w5 + 2 * hA0
  exact ⟨hnmds, hA0, hA1, hA2, hA3, hA4, hA5, hA6⟩

/-- **Characteristic `3` field example over `𝔽_9` for `k = 6` (`\label{RL2example4}`, `m = 2`)**:
Over `F = GaloisField 3 2` (`q = 9`), `RL_6(𝔽_9, [[1, 1], [2, 1]])` is an `[11, 6, 5]_9` NMDS code
with weight enumerator
`1 + 224 x^5 + 2352 x^6 + 11280 x^7 + 47000 x^8 + 125240 x^9 + 199824 x^{10} + 145520 x^{11}`. -/
theorem example_4_2_q9 :
    let F := GaloisField 3 2; let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
      if i = 1 ∧ j = 0 then (2 : F) else 1
    let C := rothLempelCode (id : F → F) 6 M
    TauCeti.IsNMDS C ∧ Module.finrank F C = 6 ∧
      (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 5 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 5 = 224 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 6 = 2352 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 7 = 11280 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 8 = 47000 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 9 = 125240 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 10 = 199824 ∧
      (C : Set (F ⊕ Fin 2 → F)).weightDistribution 11 = 145520 := by
  intro F _ _ M C
  obtain ⟨hcard, hchar⟩ := galoisField_card_and_char (p := 3) (n := 2) (by norm_num)
  obtain ⟨hnmds, h0, h1, h2, h3, h4, h5, h6⟩ :=
    example_4_2_weightDistribution (F := F) hchar (by rw [hcard]; norm_num)
  have hdim : Module.finrank F C = 6 :=
    finrank_rothLempelCode Function.injective_id (by rw [hcard]; norm_num) M
  have hd : (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 5 := by
    rw [hnmds.hammingMinDist_eq, hdim, Fintype.card_sum, Fintype.card_fin, hcard]
    norm_num
  dsimp only [M, C] at *
  rw [hcard] at h0 h1 h2 h3 h4 h5 h6
  have w02 := weight3_eq_of_mul_cast 5 224 6 2352 7 11280 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h0 (by norm_num) h1 (by norm_num) h2 (by norm_num)
  have w35 := weight3_eq_of_mul_cast 8 47000 9 125240 10 199824 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3 (by norm_num) h4 (by norm_num) h5
    (by norm_num)
  have w6 := weight_eq_of_mul_cast 11 145520 (by norm_num) (by norm_num) h6 (by norm_num)
  exact ⟨hnmds, hdim, hd, w02.1, w02.2.1, w02.2.2, w35.1, w35.2.1, w35.2.2, w6⟩

end CharacteristicThreeExamples

/-! ### Worked Examples over `𝔽_8` (`\label{k3Fqexample1}`–`\label{RL2Fqq-1example2}`) -/

section GaloisFieldEightExamples

private lemma gf8_generator_props (ω : (GaloisField 2 3)ˣ)
    (hω : Subgroup.zpowers ω = ⊤) :
    (ω : GaloisField 2 3) ≠ 0 ∧
      (ω : GaloisField 2 3) ≠ 1 ∧
      (ω : GaloisField 2 3) ^ 2 ≠ 0 ∧
      (ω : GaloisField 2 3) ^ 2 + 1 ≠ 0 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  let _ : DecidableEq (GaloisField 2 3) := Classical.decEq (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 8 :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 3 (by norm_num))
  have htop : Nat.card (⊤ : Subgroup (GaloisField 2 3)ˣ) = Nat.card (GaloisField 2 3)ˣ :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  have hord : orderOf ω = 7 := by
    rw [← Nat.card_zpowers, hω, htop, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hne1 : ω ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    norm_num at hord
  have hval_ne1 : (ω : GaloisField 2 3) ≠ 1 := fun h ↦ hne1 (Units.ext h)
  refine ⟨ω.ne_zero, hval_ne1, pow_ne_zero 2 ω.ne_zero, ?_⟩
  intro hsq
  have hsq1 : (ω : GaloisField 2 3) ^ 2 = 1 := by
    have : (ω : GaloisField 2 3) ^ 2 + 1 + 1 = 0 + 1 := congrArg (· + 1) hsq
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
  have hsq_u : ω ^ 2 = 1 := Units.ext (by simpa using hsq1)
  have hdvd : orderOf ω ∣ 2 := orderOf_dvd_of_pow_eq_one hsq_u
  rw [hord] at hdvd
  norm_num at hdvd

/-- **Boundary MDS example over `𝔽_8` (`\label{k3Fqexample1}`, `k = 3`, `M_0`)**:
Over `F = GaloisField 2 3`, `RL_3(𝔽_8, M_0)` is a `[10, 3, 8]_8` MDS code. -/
theorem example_4_3_k3_M0 :
    let F := GaloisField 2 3
    let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let C := rothLempelCode (id : F → F) 3 (rothLempelZeroMat F)
    TauCeti.IsMDS C ∧ Module.finrank F C = 3 ∧
      (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 8 := by
  intro F _ _ C
  obtain ⟨hcard, hchar⟩ := galoisField_card_and_char (p := 2) (n := 3) (by norm_num)
  have hmds : TauCeti.IsMDS C :=
    isMDS_rothLempelCode_field_three_of_char_two hchar (by rw [hcard]; norm_num)
  have hdim : Module.finrank F C = 3 :=
    finrank_rothLempelCode Function.injective_id (by rw [hcard]; norm_num) _
  have hd : (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 8 := by
    rw [hmds.hammingMinDist_eq, hdim, Fintype.card_sum, Fintype.card_fin, hcard]
    norm_num
  exact ⟨hmds, hdim, hd⟩

/-- **Boundary MDS example over `𝔽_8` (`\label{RL2Fqq-1example}`, `k = 7 = q - 1`, `M_0`)**:
Over `F = GaloisField 2 3`, `RL_7(𝔽_8, M_0)` is a `[10, 7, 4]_8` MDS code. -/
theorem example_4_4_k7_M0 :
    let F := GaloisField 2 3
    let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let C := rothLempelCode (id : F → F) 7 (rothLempelZeroMat F)
    TauCeti.IsMDS C ∧ Module.finrank F C = 7 ∧
      (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 4 := by
  intro F _ _ C
  obtain ⟨hcard, hchar⟩ := galoisField_card_and_char (p := 2) (n := 3) (by norm_num)
  have hmds_pred := isMDS_rothLempelCode_field_pred_of_char_two hchar (by rw [hcard]; norm_num)
  rw [hcard, show 2 ^ 3 - 1 = 7 by norm_num] at hmds_pred
  have hdim : Module.finrank F C = 7 :=
    finrank_rothLempelCode Function.injective_id (by rw [hcard]; norm_num) _
  have hd : (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 4 := by
    rw [hmds_pred.hammingMinDist_eq, hdim, Fintype.card_sum, Fintype.card_fin, hcard]
    norm_num
  exact ⟨hmds_pred, hdim, hd⟩

private lemma field8_antiDiag_mds_bundle {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = 8) (hchar : ringChar F = 2) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {k d : ℕ} (hk : k = 3 ∨ k = 7) (hd_eq : d = 11 - k) :
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else a) else (if j = 0 then b else 0)
    let C := rothLempelCode (id : F → F) k M
    TauCeti.IsMDS C ∧ Module.finrank F C = k ∧
      (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = d := by
  intro M C
  have hk' : k = 3 ∨ k = Fintype.card F - 1 := by
    rcases hk with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  have hk_le : k ≤ Fintype.card F := by rcases hk with rfl | rfl <;> omega
  have hmds : TauCeti.IsMDS C := by
    dsimp only [C, M]
    exact isMDS_rothLempelCode_field_of_antiDiag hchar (by omega) hk' ha hb
  have hdim : Module.finrank F C = k := finrank_rothLempelCode Function.injective_id hk_le M
  have hd : (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = d := by
    rw [hmds.hammingMinDist_eq, hdim, Fintype.card_sum, Fintype.card_fin, hcard, hd_eq]
    rcases hk with rfl | rfl <;> norm_num
  exact ⟨hmds, hdim, hd⟩

private lemma field8_upperLeftZero_nmds_bundle {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = 8) (M : Matrix (Fin 2) (Fin 2) F)
    (hM00 : M 0 0 = 0) (hM01 : M 0 1 ≠ 0) (hM10 : M 1 0 ≠ 0) (hM11 : M 1 1 ≠ 0)
    {k d : ℕ} (hk3 : 3 ≤ k) (hk7 : k ≤ 7) (hd_eq : d = 10 - k) :
    let C := rothLempelCode (id : F → F) k M
    TauCeti.IsNMDS C ∧ Module.finrank F C = k ∧
      (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = d := by
  intro C
  have hkq : k ≤ Fintype.card F := by omega
  have hM : M.det ≠ 0 := by
    rw [Matrix.det_fin_two, hM00, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero hM01 hM10
  have hpos : 0 < ((C.euclideanDual : Set (F ⊕ Fin 2 → F)).weightDistribution k) := by
    rw [weightDistribution_rothLempelCode_euclideanDual_k_eq Function.injective_id hk3 hM]
    simp only [Finset.image_id, hM00, ↓reduceIte, hM01]
    refine Nat.mul_pos (by omega)
      (Nat.add_pos_right _ (Nat.pos_of_ne_zero fun h0 ↦ ?_))
    have hiff := (subsetSumCount_field_eq_zero_iff (by omega : 2 ≤ k - 1)
      (by omega : k - 1 ≤ Fintype.card F - 2) (M 1 1 / M 0 1)).mp h0
    rcases hiff with ⟨_, ⟨_, hb⟩ | ⟨_, hb⟩⟩ <;> exact div_ne_zero hM11 hM01 hb
  have hnmds : TauCeti.IsNMDS C :=
    isNMDS_rothLempelCode_of_weight_k_dual_pos Function.injective_id hk3 hkq hM hpos
  have hdim : Module.finrank F C = k := finrank_rothLempelCode Function.injective_id hkq M
  have hd : (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = d := by
    rw [hnmds.hammingMinDist_eq, hdim, Fintype.card_sum, Fintype.card_fin, hcard, hd_eq]
  exact ⟨hnmds, hdim, hd⟩

/-- **Non-`M_0` MDS example over `𝔽_8` at `k = 3`**:
Over `F = GaloisField 2 3` with generator `ω : Fˣ`, `RL_3(𝔽_8, [[0, ω^2], [ω, 0]])` is a
`[10, 3, 8]_8` MDS code. -/
theorem example_4_5_k3_MDS (ω : (GaloisField 2 3)ˣ) (hω : Subgroup.zpowers ω = ⊤) :
    let F := GaloisField 2 3; let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else (ω : F) ^ 2) else (if j = 0 then (ω : F) else 0)
    let C := rothLempelCode (id : F → F) 3 M
    TauCeti.IsMDS C ∧ Module.finrank F C = 3 ∧
      (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 8 := by
  intro F _ _ M C
  obtain ⟨hcard, hchar⟩ := galoisField_card_and_char (p := 2) (n := 3) (by norm_num)
  obtain ⟨hω_ne, _, hω2_ne, _⟩ := gf8_generator_props ω hω
  dsimp only [M, C]
  exact field8_antiDiag_mds_bundle (by rw [hcard]; norm_num) hchar hω2_ne hω_ne (Or.inl rfl) rfl

/-- **Non-`M_0` NMDS example over `𝔽_8` at `k = 3`**:
Over `F = GaloisField 2 3` with generator `ω : Fˣ`, `RL_3(𝔽_8, [[0, ω^2 + 1], [1, ω]])` is a
`[10, 3, 7]_8` NMDS code. -/
theorem example_4_6_k3_NMDS (ω : (GaloisField 2 3)ˣ) (hω : Subgroup.zpowers ω = ⊤) :
    let F := GaloisField 2 3; let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else (ω : F) ^ 2 + 1) else (if j = 0 then 1 else (ω : F))
    let C := rothLempelCode (id : F → F) 3 M
    TauCeti.IsNMDS C ∧ Module.finrank F C = 3 ∧
      (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 7 := by
  intro F _ _ M C
  obtain ⟨hcard, _⟩ := galoisField_card_and_char (p := 2) (n := 3) (by norm_num)
  obtain ⟨hω_ne, _, _, hω21_ne⟩ := gf8_generator_props ω hω
  exact field8_upperLeftZero_nmds_bundle (by rw [hcard]; norm_num) M (by simp [M])
    (by simp [M, hω21_ne]) (by simp [M]) (by simp [M, hω_ne]) (by norm_num) (by norm_num) rfl

/-- **Non-`M_0` MDS example over `𝔽_8` at `k = 7 = q - 1`**:
Over `F = GaloisField 2 3` with generator `ω : Fˣ`, `RL_7(𝔽_8, [[0, ω^2], [ω, 0]])` is a
`[10, 7, 4]_8` MDS code. -/
theorem example_4_7_k7_MDS (ω : (GaloisField 2 3)ˣ) (hω : Subgroup.zpowers ω = ⊤) :
    let F := GaloisField 2 3; let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else (ω : F) ^ 2) else (if j = 0 then (ω : F) else 0)
    let C := rothLempelCode (id : F → F) 7 M
    TauCeti.IsMDS C ∧ Module.finrank F C = 7 ∧
      (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 4 := by
  intro F _ _ M C
  obtain ⟨hcard, hchar⟩ := galoisField_card_and_char (p := 2) (n := 3) (by norm_num)
  obtain ⟨hω_ne, _, hω2_ne, _⟩ := gf8_generator_props ω hω
  dsimp only [M, C]
  exact field8_antiDiag_mds_bundle (by rw [hcard]; norm_num) hchar hω2_ne hω_ne (Or.inr rfl) rfl

/-- **Non-`M_0` NMDS example over `𝔽_8` at `k = 7 = q - 1`**:
Over `F = GaloisField 2 3` with generator `ω : Fˣ`, `RL_7(𝔽_8, [[0, ω^2], [ω, ω]])` is a
`[10, 7, 3]_8` NMDS code. -/
theorem example_4_8_k7_NMDS (ω : (GaloisField 2 3)ˣ) (hω : Subgroup.zpowers ω = ⊤) :
    let F := GaloisField 2 3; let _ : Fintype F := Fintype.ofFinite F
    let _ : DecidableEq F := Classical.decEq F
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else (ω : F) ^ 2) else (ω : F)
    let C := rothLempelCode (id : F → F) 7 M
    TauCeti.IsNMDS C ∧ Module.finrank F C = 7 ∧
      (C : Set (F ⊕ Fin 2 → F)).hammingMinDist = 3 := by
  intro F _ _ M C
  obtain ⟨hcard, _⟩ := galoisField_card_and_char (p := 2) (n := 3) (by norm_num)
  obtain ⟨hω_ne, _, hω2_ne, _⟩ := gf8_generator_props ω hω
  exact field8_upperLeftZero_nmds_bundle (by rw [hcard]; norm_num) M (by simp [M])
    (by simp [M, hω2_ne]) (by simp [M, hω_ne]) (by simp [M, hω_ne]) (by norm_num) (by norm_num) rfl

end GaloisFieldEightExamples

/-! ### Section 5 Classification Summary Table -/

section ClassificationSummary

universe u

/-- **Complete MDS/NMDS classification summary**:
Summarizes all rows of Table 1 across `α = 𝔽_q^*` and `α = 𝔽_q`, even and odd characteristic,
and `M ∈ GL_2(𝔽_q)`, including sharp boundary MDS characterizations for `𝔽_q^*`, `M_0` boundary MDS
theorems for `𝔽_q` in characteristic `2`, the true `TauCeti.IsNMDS` classification for Theorem 4.1
rows (corrected from the misplaced `MDS` checkmarks in Table 1), and explicit non-`M_0` MDS and
NMDS witnesses over `GaloisField 2 3`. -/
theorem classification_summary_table1 :
    (∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
      {M : Matrix (Fin 2) (Fin 2) F},
      3 ≤ k → k ≤ Fintype.card F - 1 →
      ((ringChar F = 2 ∧ (k = 3 ∨ k = Fintype.card F - 2 ∨ k = Fintype.card F - 1)) ∨
        (ringChar F ≠ 2 ∧ k = Fintype.card F - 1)) →
      M.det ≠ 0 →
      (TauCeti.IsMDS (rothLempelCode (Units.val : Fˣ → F) k M) ↔
        (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0))) ∧
    (∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
      {M : Matrix (Fin 2) (Fin 2) F},
      ((4 ≤ k ∧ k ≤ Fintype.card F - 3 ∧ ringChar F = 2) ∨
        (3 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F ≠ 2)) →
      M.det ≠ 0 →
      TauCeti.IsNMDS (rothLempelCode (Units.val : Fˣ → F) k M)) ∧
    (∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F] {k : ℕ},
      ringChar F = 2 → 4 ≤ Fintype.card F → (k = 3 ∨ k = Fintype.card F - 1) →
      TauCeti.IsMDS (rothLempelCode (id : F → F) k (rothLempelZeroMat F))) ∧
    (∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
      {M : Matrix (Fin 2) (Fin 2) F},
      ((4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
        (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2)) →
      M.det ≠ 0 →
      TauCeti.IsNMDS (rothLempelCode (id : F → F) k M)) ∧
    (let F := GaloisField 2 3
     let _ : Fintype F := Fintype.ofFinite F
     let _ : DecidableEq F := Classical.decEq F
     ∀ ω : Fˣ, Subgroup.zpowers ω = ⊤ →
      ∃ M₁ M₂ M₃ : Matrix (Fin 2) (Fin 2) F,
        M₁.det ≠ 0 ∧ M₁ ≠ rothLempelZeroMat F ∧
        M₂.det ≠ 0 ∧ M₂ ≠ rothLempelZeroMat F ∧
        M₃.det ≠ 0 ∧ M₃ ≠ rothLempelZeroMat F ∧
        TauCeti.IsMDS (rothLempelCode (id : F → F) 3 M₁) ∧
        TauCeti.IsNMDS (rothLempelCode (id : F → F) 3 M₂) ∧
        TauCeti.IsMDS (rothLempelCode (id : F → F) 7 M₁) ∧
        TauCeti.IsNMDS (rothLempelCode (id : F → F) 7 M₃)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ k M hk3 hkq hk hM
    exact isMDS_rothLempelCode_units_iff_diag_or_antiDiag_of_boundary hk3 hkq hk hM
  · intro F _ _ _ k M hk hM
    exact isNMDS_rothLempelCode_units hk hM
  · intro F _ _ _ k hp hq hk
    exact isMDS_rothLempelCode_field_rothLempelZeroMat hp hq hk
  · intro F _ _ _ k M hk hM
    exact isNMDS_rothLempelCode_field hk hM
  · intro F _ _ ω hω
    obtain ⟨hω_ne, _, hω2_ne, hω21_ne⟩ := gf8_generator_props ω hω
    let M₁ : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else (ω : F) ^ 2) else (if j = 0 then (ω : F) else 0)
    let M₂ : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else (ω : F) ^ 2 + 1) else (if j = 0 then 1 else (ω : F))
    let M₃ : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else (ω : F) ^ 2) else (ω : F)
    refine ⟨M₁, M₂, M₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simp only [M₁, Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero hω2_ne hω_ne
    · intro h
      have h10 : M₁ 1 0 = rothLempelZeroMat F 1 0 := congrFun (congrFun h 1) 0
      simp only [M₁, Matrix.of_apply, one_ne_zero, ↓reduceIte,
        rothLempelZeroMat_def, rothLempelMat_apply_one_zero] at h10
      exact (gf8_generator_props ω hω).2.1 h10
    · rw [Matrix.det_fin_two]
      simp only [M₂, Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_mul, zero_sub,
        neg_ne_zero, mul_one]
      exact hω21_ne
    · intro h
      have h11 : M₂ 1 1 = rothLempelZeroMat F 1 1 := congrFun (congrFun h 1) 1
      simp only [M₂, Matrix.of_apply, one_ne_zero, ↓reduceIte,
        rothLempelZeroMat_def, rothLempelMat_apply_one_one] at h11
      exact hω_ne h11
    · rw [Matrix.det_fin_two]
      simp only [M₃, Matrix.of_apply, ↓reduceIte, one_ne_zero, zero_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero hω2_ne hω_ne
    · intro h
      have h11 : M₃ 1 1 = rothLempelZeroMat F 1 1 := congrFun (congrFun h 1) 1
      simp only [M₃, Matrix.of_apply, one_ne_zero, ↓reduceIte,
        rothLempelZeroMat_def, rothLempelMat_apply_one_one] at h11
      exact hω_ne h11
    · convert (example_4_5_k3_MDS ω hω).1
    · convert (example_4_6_k3_NMDS ω hω).1
    · convert (example_4_7_k7_MDS ω hω).1
    · convert (example_4_8_k7_NMDS ω hω).1

/-- **Counterexample to misplaced MDS checkmarks in Table 1**:
In `Two.tex:1240–1252`, Table 1 places checkmarks in the `MDS` column rather than `NMDS` for
`RL_k(𝔽_q, M)` when `4 ≤ k ≤ q - 2` (`p` even) and `3 ≤ k ≤ q` (`p` odd). These codes are
NMDS and hence strictly non-MDS, witnessed over `𝔽_8` (`k = 4`, for `M_0` and `M_1`) and
`𝔽_9` (`k = 4`, for `M_0`). -/
theorem errata_table1_counterexample :
    (let F := GaloisField 2 3
     let _ : Fintype F := Fintype.ofFinite F
     let _ : DecidableEq F := Classical.decEq F
     let M₀ := rothLempelZeroMat F
     let M₁ := rothLempelMat (1 : F)
     M₀.det ≠ 0 ∧ M₁.det ≠ 0 ∧ M₁ ≠ M₀ ∧
       ¬ TauCeti.IsMDS (rothLempelCode (id : F → F) 4 M₀) ∧
       TauCeti.IsNMDS (rothLempelCode (id : F → F) 4 M₀) ∧
       ¬ TauCeti.IsMDS (rothLempelCode (id : F → F) 4 M₁) ∧
       TauCeti.IsNMDS (rothLempelCode (id : F → F) 4 M₁)) ∧
    (let F := GaloisField 3 2
     let _ : Fintype F := Fintype.ofFinite F
     let _ : DecidableEq F := Classical.decEq F
     let M₀ := rothLempelZeroMat F
     M₀.det ≠ 0 ∧
       ¬ TauCeti.IsMDS (rothLempelCode (id : F → F) 4 M₀) ∧
       TauCeti.IsNMDS (rothLempelCode (id : F → F) 4 M₀)) := by
  constructor
  · intro F _ _ M₀ M₁
    obtain ⟨hcard, hchar⟩ := galoisField_card_and_char (p := 2) (n := 3) (by norm_num)
    have hM₀ : M₀.det ≠ 0 := by
      dsimp only [M₀]
      rw [rothLempelZeroMat_def]
      exact (isUnit_det_rothLempelMat 0).ne_zero
    have hM₁ : M₁.det ≠ 0 := (isUnit_det_rothLempelMat (1 : F)).ne_zero
    have hne : M₁ ≠ M₀ := by
      intro h
      have h11 : M₁ 1 1 = M₀ 1 1 := congrFun (congrFun h 1) 1
      simp only [M₁, M₀, rothLempelZeroMat_def, rothLempelMat_apply_one_one] at h11
      exact one_ne_zero h11
    have hnmds₀ : TauCeti.IsNMDS (rothLempelCode (id : F → F) 4 M₀) :=
      isNMDS_rothLempelCode_field (Or.inl ⟨le_rfl, by rw [hcard]; norm_num, hchar⟩) hM₀
    have hnmds₁ : TauCeti.IsNMDS (rothLempelCode (id : F → F) 4 M₁) :=
      isNMDS_rothLempelCode_field (Or.inl ⟨le_rfl, by rw [hcard]; norm_num, hchar⟩) hM₁
    exact ⟨hM₀, hM₁, hne, hnmds₀.not_isMDS, hnmds₀, hnmds₁.not_isMDS, hnmds₁⟩
  · intro F _ _ M₀
    obtain ⟨hcard, hchar⟩ := galoisField_card_and_char (p := 3) (n := 2) (by norm_num)
    have hM₀ : M₀.det ≠ 0 := by
      dsimp only [M₀]
      rw [rothLempelZeroMat_def]
      exact (isUnit_det_rothLempelMat 0).ne_zero
    have hnmds₀ : TauCeti.IsNMDS (rothLempelCode (id : F → F) 4 M₀) :=
      isNMDS_rothLempelCode_field
        (Or.inr ⟨by norm_num, by rw [hcard]; norm_num, by rw [hchar]; norm_num⟩) hM₀
    exact ⟨hM₀, hnmds₀.not_isMDS, hnmds₀⟩

end ClassificationSummary

end Papers.arxiv_2506_19346
