module

/- Source paper attribution (adapted work):
Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan,
"An Erdős–Szekeres type result for words with repeats", arXiv:2510.23573,
https://arxiv.org/abs/2510.23573 (Discrete Mathematics & Theoretical Computer Science,
vol. 28:1, Permutation Patterns 2025, DOI: 10.46298/dmtcs.16801, 2026).
Copyright © 2026 Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
source paper; no endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2510_23573.ExtremalQ
public import Papers.arxiv_2510_23573.Unavoidable

/-!
# Extremal Word Construction `s` and Tightness Theorems (`arXiv:2510.23573`)

Formalization of the extremal word `s` (`symExtremalS`), its six-parameter asymmetric
generalization (`asymS`), Proposition `\label{prop: bound is tight}`, the combined upper and
`k = 1` lower bound of Theorem `\label{thm:asym}`, and `k = 1` sharpness of the uniform
multiplicity-`(k + 1)` pattern proposition from Celano, Ollson, Velankar, and Yan,
*An Erdős–Szekeres type result for words with repeats* (`arXiv:2510.23573`), proved completely
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_23573.asymS`, `Papers.arxiv_2510_23573.symExtremalS`,
  `Papers.arxiv_2510_23573.symExtremalS_eq_symExtremalQ`:
  six-parameter asymmetric extremal word `((asymQ y₁ y₂ z₁ z₂).wordDirectSumPow x₁)`
  skew-summed `x₂` times, symmetric specialization `symExtremalS n`, and structural invariants
  (`length_*`, `wordMax_*`, `pos_of_mem_*`, `count_*`, `toFinset_*`, `repeatCount_*`).
- `Papers.arxiv_2510_23573.asymS_avoids_const_three`,
  `Papers.arxiv_2510_23573.asymS_avoids_doublePattern_id`,
  `Papers.arxiv_2510_23573.asymS_avoids_doublePattern_rev`,
  `Papers.arxiv_2510_23573.asymS_avoids_biMonotonePattern_id_id`,
  `Papers.arxiv_2510_23573.asymS_avoids_biMonotonePattern_id_rev`,
  `Papers.arxiv_2510_23573.asymS_avoids_biMonotonePattern_rev_id`,
  `Papers.arxiv_2510_23573.asymS_avoids_biMonotonePattern_rev_rev`,
  `Papers.arxiv_2510_23573.asymS_avoids`:
  componentwise and combined avoidance of `ContainsAsymmetricRepeatPattern 1 x₁ x₂ y₁ y₂ z₁ z₂`
  by `asymS x₁ x₂ y₁ y₂ z₁ z₂` for all `ℕ` parameters (including `0`).
- `Papers.arxiv_2510_23573.exists_word_avoids_asymmetricRepeatPattern`,
  `Papers.arxiv_2510_23573.asymmetric_repeat_pattern_theorem`:
  asymmetric `k = 1` tightness witness and full two-part Theorem `\label{thm:asym}`.
- `Papers.arxiv_2510_23573.symExtremalS_avoids`,
  `Papers.arxiv_2510_23573.exists_word_avoids_unavoidableRepeatPattern`:
  symmetric `k = 1` avoidance and Proposition `\label{prop: bound is tight}`.
- `Papers.arxiv_2510_23573.sharp_uniformRepeatPattern_at_k_one`:
  `k = 1` sharpness of the uniform multiplicity-`(k + 1)` proposition on `[n ^ 6]`.

## Source correspondence

- `final.tex` (lines 175–186, 418–460, 474–493):
  - Proposition `\label{prop: bound is tight}` statement (lines 175–186) and construction and
    avoidance proof for `s = (q^{\oplus n})^{\ominus n}` (lines 418–460):
    `symExtremalS`, `symExtremalS_eq_symExtremalQ`, `symExtremalS_avoids`,
    `exists_word_avoids_unavoidableRepeatPattern`.
  - Theorem `\label{thm:asym}` combined upper bound and `k = 1` sharpness (lines 474–483):
    `asymS`, `asymS_avoids`, `exists_word_avoids_asymmetricRepeatPattern`,
    `asymmetric_repeat_pattern_theorem`.
  - Uniform `(k + 1)`-occurrence proposition `k = 1` optimality on `[n ^ 6]` (lines 485–493):
    `sharp_uniformRepeatPattern_at_k_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_23573

open List

section ExtremalWordS

private lemma count_wordDirectSumPow_of_Icc_two {w : List ℕ} {L : ℕ}
    (hw_pos : ∀ y ∈ w, 0 < y) (hw_max : w.wordMax = L)
    (hw_cnt : ∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 L then 2 else 0) (m x : ℕ) :
    (w.wordDirectSumPow m).count x = if x ∈ Finset.Icc 1 (m * L) then 2 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordDirectSumPow_succ, count_wordDirectSum_of_pos hw_pos, wordMax_wordDirectSumPow,
      hw_max, ih, hw_cnt]
    simp only [Finset.mem_Icc, Nat.add_mul, Nat.one_mul]; split_ifs <;> omega

private lemma count_wordSkewSumPow_of_Icc_two {w : List ℕ} {L : ℕ}
    (hw_pos : ∀ y ∈ w, 0 < y) (hw_max : w.wordMax = L)
    (hw_cnt : ∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 L then 2 else 0) (m x : ℕ) :
    (w.wordSkewSumPow m).count x = if x ∈ Finset.Icc 1 (m * L) then 2 else 0 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hpos_m : ∀ y ∈ w.wordSkewSumPow m, 0 < y := fun _ hy ↦
      pos_of_mem_wordSkewSumPow hw_pos m hy
    rw [wordSkewSumPow_succ, count_wordSkewSum_of_pos hpos_m, hw_max, hw_cnt, ih]
    simp only [Finset.mem_Icc, Nat.add_mul, Nat.one_mul]; split_ifs <;> omega

/-- Six-parameter asymmetric extremal word `((asymQ y₁ y₂ z₁ z₂)^{\oplus x₁})^{\ominus x₂}`
of length `2 * x₁ * x₂ * y₁ * y₂ * z₁ * z₂` in which each letter in
`[1, x₁ * x₂ * y₁ * y₂ * z₁ * z₂]` occurs exactly twice. -/
def asymS (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) : List ℕ :=
  ((asymQ y₁ y₂ z₁ z₂).wordDirectSumPow x₁).wordSkewSumPow x₂

/-- Definitional equation for `asymS`. -/
theorem asymS_def (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    asymS x₁ x₂ y₁ y₂ z₁ z₂ =
      ((asymQ y₁ y₂ z₁ z₂).wordDirectSumPow x₁).wordSkewSumPow x₂ := by rfl

/-- Symmetric extremal word `s = (q^{\oplus n})^{\ominus n}` at uniform parameter `n`. -/
def symExtremalS (n : ℕ) : List ℕ := asymS n n n n n n

/-- Definitional equation for `symExtremalS`. -/
theorem symExtremalS_def (n : ℕ) : symExtremalS n = asymS n n n n n n := by rfl

/-- Representation of `symExtremalS n` as
`((symExtremalQ n).wordDirectSumPow n).wordSkewSumPow n`. -/
theorem symExtremalS_eq_symExtremalQ (n : ℕ) :
    symExtremalS n = ((symExtremalQ n).wordDirectSumPow n).wordSkewSumPow n := by
  rw [symExtremalS_def, asymS_def, symExtremalQ_def]

/-- Length of `asymS x₁ x₂ y₁ y₂ z₁ z₂`. -/
@[simp, grind =] theorem length_asymS (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    (asymS x₁ x₂ y₁ y₂ z₁ z₂).length = 2 * (x₁ * x₂ * y₁ * y₂ * z₁ * z₂) := by
  rw [asymS_def, length_wordSkewSumPow, length_wordDirectSumPow, length_asymQ]; ring

/-- Length of `symExtremalS n`. -/
@[simp, grind =] theorem length_symExtremalS (n : ℕ) :
    (symExtremalS n).length = 2 * n ^ 6 := by
  rw [symExtremalS_def, length_asymS]; ring

/-- Maximum letter of `asymS x₁ x₂ y₁ y₂ z₁ z₂`. -/
@[simp, grind =] theorem wordMax_asymS (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    (asymS x₁ x₂ y₁ y₂ z₁ z₂).wordMax = x₁ * x₂ * y₁ * y₂ * z₁ * z₂ := by
  rw [asymS_def, wordMax_wordSkewSumPow, wordMax_wordDirectSumPow, wordMax_asymQ]; ring

/-- Maximum letter of `symExtremalS n`. -/
@[simp, grind =] theorem wordMax_symExtremalS (n : ℕ) :
    (symExtremalS n).wordMax = n ^ 6 := by
  rw [symExtremalS_def, wordMax_asymS]; ring

/-- Every letter of `asymS x₁ x₂ y₁ y₂ z₁ z₂` is strictly positive. -/
theorem pos_of_mem_asymS {x₁ x₂ y₁ y₂ z₁ z₂ x : ℕ}
    (hx : x ∈ asymS x₁ x₂ y₁ y₂ z₁ z₂) : 0 < x :=
  pos_of_mem_wordSkewSumPow
    (fun _ h ↦ pos_of_mem_wordDirectSumPow (fun _ h' ↦ pos_of_mem_asymQ h') x₁ h)
    x₂ (asymS_def x₁ x₂ y₁ y₂ z₁ z₂ ▸ hx)

/-- Every letter of `symExtremalS n` is strictly positive. -/
theorem pos_of_mem_symExtremalS {n x : ℕ} (hx : x ∈ symExtremalS n) : 0 < x :=
  pos_of_mem_asymS (symExtremalS_def n ▸ hx)

/-- Exact letter multiplicity in `asymS x₁ x₂ y₁ y₂ z₁ z₂`: each integer in
`Finset.Icc 1 (x₁ * x₂ * y₁ * y₂ * z₁ * z₂)` appears twice and all other integers appear zero
times. -/
@[simp, grind =] theorem count_asymS (x₁ x₂ y₁ y₂ z₁ z₂ x : ℕ) :
    (asymS x₁ x₂ y₁ y₂ z₁ z₂).count x =
      if x ∈ Finset.Icc 1 (x₁ * x₂ * y₁ * y₂ * z₁ * z₂) then 2 else 0 := by
  rw [asymS_def, count_wordSkewSumPow_of_Icc_two
    (fun _ h ↦ pos_of_mem_wordDirectSumPow (fun _ h' ↦ pos_of_mem_asymQ h') x₁ h)
    (by rw [wordMax_wordDirectSumPow, wordMax_asymQ])
    (count_wordDirectSumPow_of_Icc_two (fun _ h ↦ pos_of_mem_asymQ h)
      (wordMax_asymQ y₁ y₂ z₁ z₂) (count_asymQ y₁ y₂ z₁ z₂) x₁) x₂ x,
    show x₂ * (x₁ * (y₁ * y₂ * z₁ * z₂)) = x₁ * x₂ * y₁ * y₂ * z₁ * z₂ by ring]

/-- Exact letter multiplicity in `symExtremalS n`. -/
@[simp, grind =] theorem count_symExtremalS (n x : ℕ) :
    (symExtremalS n).count x = if x ∈ Finset.Icc 1 (n ^ 6) then 2 else 0 := by
  rw [symExtremalS_def, count_asymS, show n * n * n * n * n * n = n ^ 6 by ring]

/-- Distinct letter set of `asymS x₁ x₂ y₁ y₂ z₁ z₂`. -/
@[simp, grind =] theorem toFinset_asymS (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    (asymS x₁ x₂ y₁ y₂ z₁ z₂).toFinset = Finset.Icc 1 (x₁ * x₂ * y₁ * y₂ * z₁ * z₂) := by
  ext x; rw [mem_toFinset, ← count_pos_iff, count_asymS]; split_ifs with hx <;> simp [hx]

/-- Distinct letter set of `symExtremalS n`. -/
@[simp, grind =] theorem toFinset_symExtremalS (n : ℕ) :
    (symExtremalS n).toFinset = Finset.Icc 1 (n ^ 6) := by
  rw [symExtremalS_def, toFinset_asymS, show n * n * n * n * n * n = n ^ 6 by ring]

/-- Repeat count of `asymS x₁ x₂ y₁ y₂ z₁ z₂` equals `x₁ * x₂ * y₁ * y₂ * z₁ * z₂`. -/
@[simp, grind =] theorem repeatCount_asymS (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    (asymS x₁ x₂ y₁ y₂ z₁ z₂).repeatCount = x₁ * x₂ * y₁ * y₂ * z₁ * z₂ := by
  rw [repeatCount_eq_length_sub_card_toFinset, length_asymS, toFinset_asymS, Nat.card_Icc]; omega

/-- Repeat count of `symExtremalS n` equals `n ^ 6`. -/
@[simp, grind =] theorem repeatCount_symExtremalS (n : ℕ) :
    (symExtremalS n).repeatCount = n ^ 6 := by
  rw [symExtremalS_def, repeatCount_asymS]; ring

end ExtremalWordS

section AsymSAvoidance

private lemma exists_lt_map_eq_fin_succ {m : ℕ} (g : Fin (m + 1) → Fin m) :
    ∃ a₁ a₂ : Fin (m + 1), a₁ < a₂ ∧ g a₁ = g a₂ := by
  by_contra h
  push Not at h
  have hinj : Function.Injective g := fun a₁ a₂ heq ↦ by
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact absurd heq (h a₁ a₂ hlt)
    · rfl
    · exact absurd heq.symm (h a₂ a₁ hgt)
  have hle := Fintype.card_le_of_injective g hinj
  simp at hle

private lemma asymS_get_decomp {x₁ x₂ y₁ y₂ z₁ z₂ : ℕ}
    (idx : Fin (asymS x₁ x₂ y₁ y₂ z₁ z₂).length) :
    let M := y₁ * y₂ * z₁ * z₂
    let L := 2 * M
    0 < x₁ ∧ 0 < x₂ ∧ 0 < M ∧
    (idx.val / L) / x₁ < x₂ ∧
    (idx.val / L) % x₁ < x₁ ∧
    (((asymS x₁ x₂ y₁ y₂ z₁ z₂).get idx - 1) / M) / x₁ = x₂ - 1 - (idx.val / L) / x₁ ∧
    (((asymS x₁ x₂ y₁ y₂ z₁ z₂).get idx - 1) / M) % x₁ = (idx.val / L) % x₁ ∧
    ∀ hloc : idx.val % L < (asymQ y₁ y₂ z₁ z₂).length,
      (asymS x₁ x₂ y₁ y₂ z₁ z₂).get idx =
        (asymQ y₁ y₂ z₁ z₂).get ⟨idx.val % L, hloc⟩ +
          ((x₂ - 1 - (idx.val / L) / x₁) * x₁ + (idx.val / L) % x₁) * M := by
  intro M L
  have hlt : idx.val < x₂ * (x₁ * L) := by
    have h := Nat.lt_of_lt_of_eq idx.isLt (length_asymS x₁ x₂ y₁ y₂ z₁ z₂)
    rw [show 2 * (x₁ * x₂ * y₁ * y₂ * z₁ * z₂) = x₂ * (x₁ * L) by dsimp only [L, M]; ring] at h
    exact h
  have hx₂ : 0 < x₂ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
  have hx₁ : 0 < x₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
  have hM : 0 < M := by dsimp only [L] at hL; omega
  have hx₁L : 0 < x₁ * L := Nat.mul_pos hx₁ hL
  have hdiv_outer : idx.val / (x₁ * L) = (idx.val / L) / x₁ := by
    rw [Nat.mul_comm x₁ L, ← Nat.div_div_eq_div_mul]
  have hb_lt : (idx.val / L) / x₁ < x₂ := by
    rw [← hdiv_outer, Nat.div_lt_iff_lt_mul hx₁L]; exact hlt
  have hu_lt : (idx.val / L) % x₁ < x₁ := Nat.mod_lt _ hx₁
  let r := idx.val % (x₁ * L)
  have hr_div_lt : r / L < x₁ := (Nat.div_lt_iff_lt_mul hL).mpr (Nat.mod_lt idx.val hx₁L)
  have hidx_eq : idx.val = r + (idx.val / (x₁ * L) * x₁) * L := by
    calc idx.val = (x₁ * L) * (idx.val / (x₁ * L)) + r := (Nat.div_add_mod idx.val (x₁ * L)).symm
      _ = r + (idx.val / (x₁ * L) * x₁) * L := by ring
  have hq_decomp : idx.val / L = r / L + (idx.val / (x₁ * L) * x₁) := by
    conv_lhs => rw [hidx_eq]
    exact Nat.add_mul_div_right _ _ hL
  have hmod_inner : r / L = (idx.val / L) % x₁ := by
    rw [hq_decomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_div_lt]
  let inner := (asymQ y₁ y₂ z₁ z₂).wordDirectSumPow x₁
  have hinner_len : inner.length = x₁ * L := by
    dsimp only [inner, L, M]; rw [length_wordDirectSumPow, length_asymQ]
  have hinner_pos : 0 < inner.length := by rw [hinner_len]; exact hx₁L
  have hQ_pos : 0 < (asymQ y₁ y₂ z₁ z₂).length := by rw [length_asymQ]; exact hL
  have hr_lt_inner : r < inner.length := by rw [hinner_len]; exact Nat.mod_lt idx.val hx₁L
  have hget₁ := get_wordSkewSumPow hinner_pos x₂
    ⟨idx.val, asymS_def x₁ x₂ y₁ y₂ z₁ z₂ ▸ idx.isLt⟩
  simp only [inner, get_eq_getElem, hinner_len, wordMax_wordDirectSumPow, wordMax_asymQ] at hget₁
  have hget₂ := get_wordDirectSumPow hQ_pos x₁ ⟨r, hr_lt_inner⟩
  simp only [get_eq_getElem, length_asymQ, wordMax_asymQ] at hget₂
  have hr_mod : r % (2 * (y₁ * y₂ * z₁ * z₂)) = idx.val % L :=
    Nat.mod_mod_of_dvd idx.val (dvd_mul_left L x₁)
  simp only [hr_mod] at hget₂
  have hval_eq : ∀ hloc : idx.val % L < (asymQ y₁ y₂ z₁ z₂).length,
      (asymS x₁ x₂ y₁ y₂ z₁ z₂).get idx =
        (asymQ y₁ y₂ z₁ z₂).get ⟨idx.val % L, hloc⟩ +
          ((x₂ - 1 - (idx.val / L) / x₁) * x₁ + (idx.val / L) % x₁) * M := fun hloc ↦ by
    simp only [get_eq_getElem, asymS_def]
    change ((inner.wordSkewSumPow x₂)[idx.val]'(asymS_def x₁ x₂ y₁ y₂ z₁ z₂ ▸ idx.isLt)) = _
    rw [hget₁]
    change ((asymQ y₁ y₂ z₁ z₂).wordDirectSumPow x₁)[r]'hr_lt_inner +
      (x₂ - 1 - idx.val / (x₁ * L)) * (x₁ * M) = _
    rw [hget₂]
    dsimp only [L, M] at hmod_inner hdiv_outer ⊢
    rw [hmod_inner, hdiv_outer]; ring
  have hloc₀ : idx.val % L < (asymQ y₁ y₂ z₁ z₂).length := by
    rw [length_asymQ]; exact Nat.mod_lt idx.val hL
  let qVal := (asymQ y₁ y₂ z₁ z₂).get ⟨idx.val % L, hloc₀⟩
  have hq_pos : 0 < qVal := pos_of_mem_asymQ (List.get_mem _ _)
  have hq_le : qVal ≤ M := (le_wordMax (List.get_mem _ _)).trans_eq (wordMax_asymQ y₁ y₂ z₁ z₂)
  have hq_sub_lt : qVal - 1 < M := by omega
  have hsub : (asymS x₁ x₂ y₁ y₂ z₁ z₂).get idx - 1 =
      (qVal - 1) + ((x₂ - 1 - (idx.val / L) / x₁) * x₁ + (idx.val / L) % x₁) * M := by
    have hv := hval_eq hloc₀; dsimp only [qVal]; omega
  have hV : ((asymS x₁ x₂ y₁ y₂ z₁ z₂).get idx - 1) / M =
      (x₂ - 1 - (idx.val / L) / x₁) * x₁ + (idx.val / L) % x₁ := by
    rw [hsub, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hq_sub_lt, Nat.zero_add]
  refine ⟨hx₁, hx₂, hM, hb_lt, hu_lt, ?_, ?_, hval_eq⟩
  · rw [hV, Nat.mul_comm _ x₁, Nat.mul_add_div hx₁, Nat.div_eq_of_lt hu_lt, Nat.add_zero]
  · rw [hV, Nat.mul_comm _ x₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]

private lemma asymS_div_eq_of_get_eq {x₁ x₂ y₁ y₂ z₁ z₂ : ℕ}
    {i j : Fin (asymS x₁ x₂ y₁ y₂ z₁ z₂).length}
    (heq : (asymS x₁ x₂ y₁ y₂ z₁ z₂).get i = (asymS x₁ x₂ y₁ y₂ z₁ z₂).get j) :
    i.val / (2 * (y₁ * y₂ * z₁ * z₂)) = j.val / (2 * (y₁ * y₂ * z₁ * z₂)) := by
  obtain ⟨-, -, -, hbi, -, hdi, hmi, -⟩ := asymS_get_decomp i
  obtain ⟨-, -, -, hbj, -, hdj, hmj, -⟩ := asymS_get_decomp j
  rw [heq] at hdi hmi
  have hdiv_eq : (i.val / (2 * (y₁ * y₂ * z₁ * z₂))) / x₁ =
      (j.val / (2 * (y₁ * y₂ * z₁ * z₂))) / x₁ := by omega
  have hmod_eq : (i.val / (2 * (y₁ * y₂ * z₁ * z₂))) % x₁ =
      (j.val / (2 * (y₁ * y₂ * z₁ * z₂))) % x₁ := hmi.symm.trans hmj
  have hdmi := Nat.div_add_mod (i.val / (2 * (y₁ * y₂ * z₁ * z₂))) x₁
  have hdmj := Nat.div_add_mod (j.val / (2 * (y₁ * y₂ * z₁ * z₂))) x₁
  rw [hdiv_eq, hmod_eq] at hdmi; omega

private lemma asymS_mod_lt_of_div_eq {L a b C : ℕ} (hab : a < b)
    (ha : a / L = C) (hb : b / L = C) : a % L < b % L := by
  have hdma := Nat.div_add_mod a L
  have hdmb := Nat.div_add_mod b L
  rw [ha] at hdma; rw [hb] at hdmb; omega

private lemma asymQ_contains_biMonotone_of_asymS {x₁ x₂ y₁ y₂ z₁ z₂ m : ℕ} {e₁ e₂ : WordDir}
    (h : (asymS x₁ x₂ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern m e₁ e₂)) :
    (asymQ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern m e₁ e₂) := by
  rcases containsPattern_biMonotonePattern_iff.mp h with ⟨u, p₁, p₂, hu, hsep, hp₁, hp₂⟩
  let M := y₁ * y₂ * z₁ * z₂
  let L := 2 * M
  obtain ⟨-, -, hM, -⟩ := asymS_get_decomp (p₁ 0)
  have hL : 0 < L := by dsimp only [L]; omega
  let C := (p₁ 0).val / L
  let c₀ : Fin (m + 1) := e₂.applyFin (e₁.applyFin 0)
  have hc₀_div : (p₂ c₀).val / L = C := (asymS_div_eq_of_get_eq
    (by rw [hp₂, hp₁, WordDir.applyFin_applyFin])).symm
  have hp₁_div : ∀ a : Fin (m + 1), (p₁ a).val / L = C := fun a ↦
    le_antisymm ((Nat.div_le_div_right (hsep a c₀).le).trans_eq hc₀_div)
      (Nat.div_le_div_right (p₁.monotone (Fin.zero_le a)))
  have hp₂_div : ∀ b : Fin (m + 1), (p₂ b).val / L = C := fun b ↦ by
    have heq := asymS_div_eq_of_get_eq (i := p₂ b) (j := p₁ (e₁.applyFin (e₂.applyFin b)))
      (by rw [hp₂, hp₁, WordDir.applyFin_applyFin])
    exact heq.trans (hp₁_div _)
  let D := ((x₂ - 1 - C / x₁) * x₁ + C % x₁) * M
  let q₁ : Fin (m + 1) ↪o Fin (asymQ y₁ y₂ z₁ z₂).length := OrderEmbedding.ofStrictMono
    (fun a ↦ ⟨(p₁ a).val % L, by rw [length_asymQ]; exact Nat.mod_lt _ hL⟩)
    fun a₁ a₂ ha ↦ asymS_mod_lt_of_div_eq (p₁.strictMono ha) (hp₁_div a₁) (hp₁_div a₂)
  let q₂ : Fin (m + 1) ↪o Fin (asymQ y₁ y₂ z₁ z₂).length := OrderEmbedding.ofStrictMono
    (fun b ↦ ⟨(p₂ b).val % L, by rw [length_asymQ]; exact Nat.mod_lt _ hL⟩)
    fun b₁ b₂ hb ↦ asymS_mod_lt_of_div_eq (p₂.strictMono hb) (hp₂_div b₁) (hp₂_div b₂)
  have hq₁_eq : ∀ a : Fin (m + 1), u (e₁.applyFin a) = (asymQ y₁ y₂ z₁ z₂).get (q₁ a) + D :=
    fun a ↦ by
      have hv := (asymS_get_decomp (p₁ a)).2.2.2.2.2.2.2 (q₁ a).isLt
      rw [hp₁ a, hp₁_div a] at hv; exact hv
  have hq₂_eq : ∀ b : Fin (m + 1), u (e₂.applyFin b) = (asymQ y₁ y₂ z₁ z₂).get (q₂ b) + D :=
    fun b ↦ by
      have hv := (asymS_get_decomp (p₂ b)).2.2.2.2.2.2.2 (q₂ b).isLt
      rw [hp₂ b, hp₂_div b] at hv; exact hv
  have hu_ge : ∀ k : Fin (m + 1), D ≤ u k := fun k ↦ by
    have hk := hq₁_eq (e₁.applyFin k); rw [WordDir.applyFin_applyFin] at hk; omega
  refine containsPattern_biMonotonePattern_iff.mpr
    ⟨fun k ↦ u k - D, q₁, q₂, fun k₁ k₂ hk ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · have := hu hk; have := hu_ge k₁; have := hu_ge k₂; dsimp only; omega
  · exact asymS_mod_lt_of_div_eq (hsep a b) (hp₁_div a) (hp₂_div b)
  · have := hq₁_eq a; dsimp only; omega
  · have := hq₂_eq b; dsimp only; omega

private lemma asymS_double_same_block_false {x₁ x₂ y₁ y₂ z₁ z₂ n : ℕ} (e : WordDir)
    (v : Fin (n + 1) → ℕ)
    (p₀ p₁ : Fin (n + 1) → Fin (asymS x₁ x₂ y₁ y₂ z₁ z₂).length)
    (h01 : ∀ a : Fin (n + 1), p₀ a < p₁ a)
    (hsep : ∀ a b : Fin (n + 1), a < b → p₁ a < p₀ b)
    (hval : ∀ a : Fin (n + 1),
      (asymS x₁ x₂ y₁ y₂ z₁ z₂).get (p₀ a) = v a ∧
        (asymS x₁ x₂ y₁ y₂ z₁ z₂).get (p₁ a) = v a)
    (hv : match e with | .id => StrictMono v | .rev => StrictAnti v)
    {a₁ a₂ : Fin (n + 1)} (ha₁₂ : a₁ < a₂)
    (hdiv : (p₀ a₁).val / (2 * (y₁ * y₂ * z₁ * z₂)) =
      (p₀ a₂).val / (2 * (y₁ * y₂ * z₁ * z₂))) : False := by
  let M := y₁ * y₂ * z₁ * z₂
  let L := 2 * M
  obtain ⟨-, -, hM, -⟩ := asymS_get_decomp (p₀ a₁)
  have hL : 0 < L := by dsimp only [L]; omega
  let C := (p₀ a₁).val / L
  have hd01 : (p₀ a₁).val / L = C := rfl
  have hd02 : (p₀ a₂).val / L = C := hdiv.symm
  have hd11 : (p₁ a₁).val / L = C :=
    (asymS_div_eq_of_get_eq ((hval a₁).2.trans (hval a₁).1.symm)).trans hd01
  have hd12 : (p₁ a₂).val / L = C :=
    (asymS_div_eq_of_get_eq ((hval a₂).2.trans (hval a₂).1.symm)).trans hd02
  let D := ((x₂ - 1 - C / x₁) * x₁ + C % x₁) * M
  let mkLoc (idx : Fin (asymS x₁ x₂ y₁ y₂ z₁ z₂).length) : Fin (asymQ y₁ y₂ z₁ z₂).length :=
    ⟨idx.val % L, by rw [length_asymQ]; exact Nat.mod_lt _ hL⟩
  have hloc_val : ∀ (idx : Fin (asymS x₁ x₂ y₁ y₂ z₁ z₂).length), idx.val / L = C →
      (asymS x₁ x₂ y₁ y₂ z₁ z₂).get idx = (asymQ y₁ y₂ z₁ z₂).get (mkLoc idx) + D :=
    fun idx hc ↦ by
      have hdec := (asymS_get_decomp idx).2.2.2.2.2.2.2 (mkLoc idx).isLt
      rw [hc] at hdec; exact hdec
  let q₀ : Fin 2 → Fin (asymQ y₁ y₂ z₁ z₂).length
    | ⟨0, _⟩ => mkLoc (p₀ a₁)
    | ⟨_ + 1, _⟩ => mkLoc (p₀ a₂)
  let q₁ : Fin 2 → Fin (asymQ y₁ y₂ z₁ z₂).length
    | ⟨0, _⟩ => mkLoc (p₁ a₁)
    | ⟨_ + 1, _⟩ => mkLoc (p₁ a₂)
  let wVal : Fin 2 → ℕ
    | ⟨0, _⟩ => v a₁ - D
    | ⟨_ + 1, _⟩ => v a₂ - D
  have hv₁_ge : D ≤ v a₁ := by have := (hval a₁).1.symm.trans (hloc_val (p₀ a₁) hd01); omega
  have hv₂_ge : D ≤ v a₂ := by have := (hval a₂).1.symm.trans (hloc_val (p₀ a₂) hd02); omega
  refine asymQ_avoids_doublePattern_one y₁ y₂ z₁ z₂ e
    (containsPattern_doublePattern_of_adj wVal q₀ q₁ ?_ ?_ ?_ ?_)
  · intro i; fin_cases i
    · exact Fin.lt_def.mpr (asymS_mod_lt_of_div_eq (h01 a₁) hd01 hd11)
    · exact Fin.lt_def.mpr (asymS_mod_lt_of_div_eq (h01 a₂) hd02 hd12)
  · intro i; fin_cases i
    exact Fin.lt_def.mpr (asymS_mod_lt_of_div_eq (hsep a₁ a₂ ha₁₂) hd11 hd02)
  · intro i; fin_cases i
    · dsimp only [q₀, q₁, wVal]
      have h1 := (hval a₁).1.symm.trans (hloc_val (p₀ a₁) hd01)
      have h2 := (hval a₁).2.symm.trans (hloc_val (p₁ a₁) hd11)
      omega
    · dsimp only [q₀, q₁, wVal]
      have h1 := (hval a₂).1.symm.trans (hloc_val (p₀ a₂) hd02)
      have h2 := (hval a₂).2.symm.trans (hloc_val (p₁ a₂) hd12)
      omega
  · cases e with
    | id =>
      intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · have hlt := hv ha₁₂; dsimp only [wVal] at *; omega
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
    | rev =>
      intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · have hlt := hv ha₁₂; dsimp only [wVal] at *; omega
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)

/-- `asymS x₁ x₂ y₁ y₂ z₁ z₂` avoids `0³`. -/
theorem asymS_avoids_const_three (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymS x₁ x₂ y₁ y₂ z₁ z₂).ContainsPattern (constPattern 3) := by
  rw [containsPattern_constPattern_succ_iff]
  rintro ⟨x, -, hcnt⟩; rw [count_asymS] at hcnt; split_ifs at hcnt <;> omega

/-- `asymS x₁ x₂ y₁ y₂ z₁ z₂` avoids `0011⋯x₁x₁` (`doublePattern x₁ .id`). -/
theorem asymS_avoids_doublePattern_id (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymS x₁ x₂ y₁ y₂ z₁ z₂).ContainsPattern (doublePattern x₁ .id) := by
  rw [containsPattern_doublePattern_iff]
  rintro ⟨v, p₀, p₁, h01, hsep, hval, hv⟩
  let M := y₁ * y₂ * z₁ * z₂
  let L := 2 * M
  have hp₀_mono : StrictMono p₀ := fun a₁ a₂ ha ↦ lt_trans (h01 a₁) (hsep a₁ a₂ ha)
  obtain ⟨hx₁, -, -, hb₀, -, hd₀, -⟩ := asymS_get_decomp (p₀ 0)
  have hb_eq : ∀ a : Fin (x₁ + 1), ((p₀ a).val / L) / x₁ = ((p₀ 0).val / L) / x₁ := fun a ↦ by
    obtain ⟨-, -, -, hba, -, hda, -⟩ := asymS_get_decomp (p₀ a)
    have hpos_le : ((p₀ 0).val / L) / x₁ ≤ ((p₀ a).val / L) / x₁ :=
      Nat.div_le_div_right (Nat.div_le_div_right (hp₀_mono.monotone (Fin.zero_le a)))
    have hv_le : v 0 ≤ v a := hv.monotone (Fin.zero_le a)
    have hval_div : (((asymS x₁ x₂ y₁ y₂ z₁ z₂).get (p₀ 0) - 1) / M) / x₁ ≤
        (((asymS x₁ x₂ y₁ y₂ z₁ z₂).get (p₀ a) - 1) / M) / x₁ :=
      Nat.div_le_div_right (Nat.div_le_div_right
        (Nat.sub_le_sub_right (by rw [(hval 0).1, (hval a).1]; exact hv_le) 1))
    dsimp only [L, M] at hpos_le hval_div ⊢
    rw [hd₀, hda] at hval_div; omega
  obtain ⟨a₁, a₂, ha₁₂, hmod_eq⟩ := exists_lt_map_eq_fin_succ
    (fun a : Fin (x₁ + 1) ↦ ⟨((p₀ a).val / L) % x₁, Nat.mod_lt _ hx₁⟩)
  have hmod : ((p₀ a₁).val / L) % x₁ = ((p₀ a₂).val / L) % x₁ := congrArg Fin.val hmod_eq
  have hdiv : (p₀ a₁).val / L = (p₀ a₂).val / L := by
    have hdm₁ := Nat.div_add_mod ((p₀ a₁).val / L) x₁
    have hdm₂ := Nat.div_add_mod ((p₀ a₂).val / L) x₁
    rw [hb_eq a₁, hmod] at hdm₁; rw [hb_eq a₂] at hdm₂; omega
  exact asymS_double_same_block_false .id v p₀ p₁ h01 hsep hval hv ha₁₂ hdiv

/-- `asymS x₁ x₂ y₁ y₂ z₁ z₂` avoids `x₂x₂⋯1100` (`doublePattern x₂ .rev`). -/
theorem asymS_avoids_doublePattern_rev (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymS x₁ x₂ y₁ y₂ z₁ z₂).ContainsPattern (doublePattern x₂ .rev) := by
  rw [containsPattern_doublePattern_iff]
  rintro ⟨v, p₀, p₁, h01, hsep, hval, hv⟩
  let M := y₁ * y₂ * z₁ * z₂
  let L := 2 * M
  obtain ⟨a₁, a₂, ha₁₂, hb_fin⟩ := exists_lt_map_eq_fin_succ
    (fun a : Fin (x₂ + 1) ↦ ⟨((p₀ a).val / L) / x₁, (asymS_get_decomp (p₀ a)).2.2.2.1⟩)
  have hb_eq : ((p₀ a₁).val / L) / x₁ = ((p₀ a₂).val / L) / x₁ := congrArg Fin.val hb_fin
  have hq_le : (p₀ a₁).val / L ≤ (p₀ a₂).val / L :=
    Nat.div_le_div_right (lt_trans (h01 a₁) (hsep a₁ a₂ ha₁₂)).le
  have hdm₁ := Nat.div_add_mod ((p₀ a₁).val / L) x₁
  have hdm₂ := Nat.div_add_mod ((p₀ a₂).val / L) x₁
  obtain ⟨-, -, -, -, -, hd₁, hm₁, -⟩ := asymS_get_decomp (p₀ a₁)
  obtain ⟨-, -, -, -, -, hd₂, hm₂, -⟩ := asymS_get_decomp (p₀ a₂)
  have hv_lt : v a₂ < v a₁ := hv ha₁₂
  have hV_le : ((asymS x₁ x₂ y₁ y₂ z₁ z₂).get (p₀ a₂) - 1) / M ≤
      ((asymS x₁ x₂ y₁ y₂ z₁ z₂).get (p₀ a₁) - 1) / M :=
    Nat.div_le_div_right
      (Nat.sub_le_sub_right (by rw [(hval a₂).1, (hval a₁).1]; exact hv_lt.le) 1)
  have hdmV₁ := Nat.div_add_mod (((asymS x₁ x₂ y₁ y₂ z₁ z₂).get (p₀ a₁) - 1) / M) x₁
  have hdmV₂ := Nat.div_add_mod (((asymS x₁ x₂ y₁ y₂ z₁ z₂).get (p₀ a₂) - 1) / M) x₁
  dsimp only [L, M] at hb_eq hq_le hdm₁ hdm₂ hV_le hdmV₁ hdmV₂ ⊢
  rw [hd₁, hm₁, hb_eq] at hdmV₁; rw [hd₂, hm₂] at hdmV₂
  rw [hb_eq] at hdm₁
  have hdiv : (p₀ a₁).val / (2 * (y₁ * y₂ * z₁ * z₂)) =
      (p₀ a₂).val / (2 * (y₁ * y₂ * z₁ * z₂)) := by omega
  exact asymS_double_same_block_false .rev v p₀ p₁ h01 hsep hval hv ha₁₂ hdiv

/-- `asymS x₁ x₂ y₁ y₂ z₁ z₂` avoids `(01⋯y₁)(01⋯y₁)` (`biMonotonePattern y₁ .id .id`). -/
theorem asymS_avoids_biMonotonePattern_id_id (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymS x₁ x₂ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern y₁ .id .id) := fun h ↦
  asymQ_avoids_biMonotonePattern_id_id y₁ y₂ z₁ z₂ (asymQ_contains_biMonotone_of_asymS h)

/-- `asymS x₁ x₂ y₁ y₂ z₁ z₂` avoids `(01⋯y₂)(y₂⋯10)` (`biMonotonePattern y₂ .id .rev`). -/
theorem asymS_avoids_biMonotonePattern_id_rev (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymS x₁ x₂ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern y₂ .id .rev) := fun h ↦
  asymQ_avoids_biMonotonePattern_id_rev y₁ y₂ z₁ z₂ (asymQ_contains_biMonotone_of_asymS h)

/-- `asymS x₁ x₂ y₁ y₂ z₁ z₂` avoids `(z₁⋯10)(01⋯z₁)` (`biMonotonePattern z₁ .rev .id`). -/
theorem asymS_avoids_biMonotonePattern_rev_id (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymS x₁ x₂ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern z₁ .rev .id) := fun h ↦
  asymQ_avoids_biMonotonePattern_rev_id y₁ y₂ z₁ z₂ (asymQ_contains_biMonotone_of_asymS h)

/-- `asymS x₁ x₂ y₁ y₂ z₁ z₂` avoids `(z₂⋯10)(z₂⋯10)` (`biMonotonePattern z₂ .rev .rev`). -/
theorem asymS_avoids_biMonotonePattern_rev_rev (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    ¬ (asymS x₁ x₂ y₁ y₂ z₁ z₂).ContainsPattern (biMonotonePattern z₂ .rev .rev) := fun h ↦
  asymQ_avoids_biMonotonePattern_rev_rev y₁ y₂ z₁ z₂ (asymQ_contains_biMonotone_of_asymS h)

/-- `asymS x₁ x₂ y₁ y₂ z₁ z₂` avoids all seven asymmetric unavoidable repeat patterns at `k = 1`
for all `x₁, x₂, y₁, y₂, z₁, z₂ : ℕ`. -/
theorem asymS_avoids (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    ¬ ContainsAsymmetricRepeatPattern 1 x₁ x₂ y₁ y₂ z₁ z₂ (asymS x₁ x₂ y₁ y₂ z₁ z₂) := by
  rw [containsAsymmetricRepeatPattern_iff]
  rintro (h | h | h | h | h | h | h)
  · exact asymS_avoids_const_three x₁ x₂ y₁ y₂ z₁ z₂ h
  · exact asymS_avoids_doublePattern_id x₁ x₂ y₁ y₂ z₁ z₂ h
  · exact asymS_avoids_doublePattern_rev x₁ x₂ y₁ y₂ z₁ z₂ h
  · exact asymS_avoids_biMonotonePattern_id_id x₁ x₂ y₁ y₂ z₁ z₂ h
  · exact asymS_avoids_biMonotonePattern_id_rev x₁ x₂ y₁ y₂ z₁ z₂ h
  · exact asymS_avoids_biMonotonePattern_rev_id x₁ x₂ y₁ y₂ z₁ z₂ h
  · exact asymS_avoids_biMonotonePattern_rev_rev x₁ x₂ y₁ y₂ z₁ z₂ h

end AsymSAvoidance

section TightnessTheorems

/-- Existence of a word with `x₁ * x₂ * y₁ * y₂ * z₁ * z₂` repeats avoiding all seven asymmetric
repeat patterns at `k = 1`. -/
theorem exists_word_avoids_asymmetricRepeatPattern (x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    ∃ w : List ℕ, w.repeatCount = x₁ * x₂ * y₁ * y₂ * z₁ * z₂ ∧
      ¬ ContainsAsymmetricRepeatPattern 1 x₁ x₂ y₁ y₂ z₁ z₂ w :=
  ⟨asymS x₁ x₂ y₁ y₂ z₁ z₂, repeatCount_asymS x₁ x₂ y₁ y₂ z₁ z₂,
    asymS_avoids x₁ x₂ y₁ y₂ z₁ z₂⟩

/-- **Asymmetric unavoidable repeat pattern theorem**: every word over `ℕ` with
`k * x₁ * x₂ * y₁ * y₂ * z₁ * z₂ + 1` repeats contains one of the seven asymmetric repeat
patterns, and when `k = 1` this threshold is best possible since there exists a word with
`x₁ * x₂ * y₁ * y₂ * z₁ * z₂` repeats avoiding all seven patterns. -/
theorem asymmetric_repeat_pattern_theorem (k x₁ x₂ y₁ y₂ z₁ z₂ : ℕ) :
    (∀ w : List ℕ, w.repeatCount = k * x₁ * x₂ * y₁ * y₂ * z₁ * z₂ + 1 →
      ContainsAsymmetricRepeatPattern k x₁ x₂ y₁ y₂ z₁ z₂ w) ∧
    (∃ w : List ℕ, w.repeatCount = x₁ * x₂ * y₁ * y₂ * z₁ * z₂ ∧
      ¬ ContainsAsymmetricRepeatPattern 1 x₁ x₂ y₁ y₂ z₁ z₂ w) :=
  ⟨fun _ hw ↦ containsAsymmetricRepeatPattern_of_repeatCount_eq hw,
    exists_word_avoids_asymmetricRepeatPattern x₁ x₂ y₁ y₂ z₁ z₂⟩

/-- The symmetric extremal word `symExtremalS n` avoids all seven unavoidable repeat patterns at
`k = 1`. -/
theorem symExtremalS_avoids (n : ℕ) :
    ¬ ContainsUnavoidableRepeatPattern 1 n (symExtremalS n) := by
  rw [← containsAsymmetricRepeatPattern_diag_iff, symExtremalS_def]
  exact asymS_avoids n n n n n n

/-- **Tightness of the `n ^ 6 + 1` repeat threshold at `k = 1`**: for every `n : ℕ`, there exists
a word with `n ^ 6` repeats avoiding `0³`, `(0011⋯nn)^e`, and `(012⋯n)^{e₁}(012⋯n)^{e₂}` for all
`e, e₁, e₂ : WordDir`. -/
theorem exists_word_avoids_unavoidableRepeatPattern (n : ℕ) :
    ∃ w : List ℕ, w.repeatCount = n ^ 6 ∧ ¬ ContainsUnavoidableRepeatPattern 1 n w :=
  ⟨symExtremalS n, repeatCount_symExtremalS n, symExtremalS_avoids n⟩

/-- **Sharpness at `k = 1` for uniform `2`-occurrence words**: for every `n : ℕ`, there exists a
word containing each integer in `Finset.Icc 1 (n ^ 6)` with multiplicity `2` (and all other
integers with multiplicity `0`) that avoids all uniform repeat patterns of parameter `(1, n)`. -/
theorem sharp_uniformRepeatPattern_at_k_one (n : ℕ) :
    ∃ w : List ℕ,
      (∀ x : ℕ, w.count x = if x ∈ Finset.Icc 1 (n ^ 6) then 2 else 0) ∧
      ¬ ContainsUniformRepeatPattern 1 n w := by
  refine ⟨symExtremalS n, count_symExtremalS n, fun h ↦ symExtremalS_avoids n ?_⟩
  exact containsUnavoidableRepeatPattern_iff.mpr
    (Or.inr ((containsUniformRepeatPattern_one_iff n (symExtremalS n)).mp h))

end TightnessTheorems

end Papers.arxiv_2510_23573

end
