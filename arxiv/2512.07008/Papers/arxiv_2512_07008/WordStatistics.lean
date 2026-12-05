module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Combinatorial proofs of
   totals of some statistics on Catalan words", arXiv:2512.07008,
   https://arxiv.org/abs/2512.07008v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck,
"Combinatorial proofs of totals of some statistics on Catalan words",
arXiv:2512.07008 (v1), https://arxiv.org/abs/2512.07008v1.
Original paper copyright (c) 2025 Mark Shattuck, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2512_07008/README.md.
-/

public import Papers.arxiv_2512_07008.CatalanWord

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Catalan-Word Statistics, Stuttering Reductions, and the `ι`-Dictionary

Combinatorial parameters on `CatalanWord n` and their exact translations under Shattuck's
bijection `ι : C_n ≃ D_n` (`catalanWordEquivDyck`) from Mark Shattuck, *"Combinatorial proofs of
totals of some statistics on Catalan words"* (`arXiv:2512.07008v1`, Section 2):

- **Maximal word runs (`IsMaximalWordRun`, `card_isMaximalWordRun`)**: characterization of
  maximal contiguous runs with respect to any binary relation `R : ℕ → ℕ → Prop` and identities
  relating runs of descents, weak ascents, ascents, and weak descents to adjacent steps.
- **Valleys and peaks (`symmetricLValleys`, `lValleys`, `symmetricLPeaks`, `lPeaks`)**: symmetric
  and general `ℓ`-valleys and `ℓ`-peaks on `CatalanWord n` and stuttering bijections reducing
  general `ℓ ≥ 1` counts on `C_n` to `ℓ = 1` counts on `C_{n - (ℓ - 1)}`.
- **Exact `ι`-dictionary**: translation of ascents (`uu`), levels (`udu`), descents (`ddu`),
  symmetric `ℓ`-valleys (`ud(du)^ℓ u`), `1`-valleys (`ud^j u^2`), symmetric `1`-peaks (`u^2 d^2 u`),
  and `1`-peaks (non-terminal `u^2 d^2`) to Dyck-path factor occurrences.

## Main declarations

- `Papers.arxiv_2512_07008.IsMaximalWordRun`, `card_isMaximalWordRun`,
  `CatalanWord.ascents`, `CatalanWord.descents`, `CatalanWord.levels`,
  `CatalanWord.ascents_add_descents_add_levels`, `CatalanWord.runsOfDescents`,
  `CatalanWord.runsOfWeakAscents`, `CatalanWord.runsOfAscents`, `CatalanWord.runsOfWeakDescents`,
  `CatalanWord.runsOfDescents_eq`, `CatalanWord.runsOfWeakAscents_eq`,
  `CatalanWord.runsOfAscents_eq`, `CatalanWord.runsOfWeakDescents_eq`.
- `Papers.arxiv_2512_07008.CatalanWord.symmetricLValleys`, `CatalanWord.symmetricValleys`,
  `CatalanWord.lValleys`, `CatalanWord.valleys`, `CatalanWord.symmetricLPeaks`,
  `CatalanWord.symmetricPeaks`, `CatalanWord.lPeaks`, `CatalanWord.peaks`,
  `sum_lValleys_eq_card_oneValleys`, `sum_symmetricLPeaks_eq`, `sum_lPeaks_eq`.
- `Papers.arxiv_2512_07008.CatalanWord.ascents_eq_factorCount_UU`,
  `CatalanWord.levels_eq_factorCount_UDU`, `CatalanWord.descents_eq_factorCount_DDU`,
  `CatalanWord.symmetricLValleys_eq_factorCount`, `CatalanWord.oneValleys_eq_sum_factorCount`,
  `CatalanWord.symmetricOnePeaks_eq_factorCount`, `onePeaks_eq_nonterminal_UUDD`.

## Source correspondence (`arXiv:2512.07008v1`, `Comb_proofs.tex`)

- Section 2.1 (lines 127–151): `CatalanWord.symmetricLValleys`, `CatalanWord.symmetricValleys`,
  `CatalanWord.lValleys`, `CatalanWord.valleys`, `CatalanWord.symmetricLValleys_eq_factorCount`,
  `sum_lValleys_eq_card_oneValleys`, `CatalanWord.oneValleys_eq_sum_factorCount`.
- Section 2.2 (lines 161–170): `CatalanWord.symmetricLPeaks`, `CatalanWord.symmetricPeaks`,
  `CatalanWord.lPeaks`, `CatalanWord.peaks`, `sum_symmetricLPeaks_eq`,
  `CatalanWord.symmetricOnePeaks_eq_factorCount`, `sum_lPeaks_eq`, `onePeaks_eq_nonterminal_UUDD`.
- Section 2.3 (lines 178–198): `IsMaximalWordRun`, `card_isMaximalWordRun`,
  `CatalanWord.runsOfDescents_eq`, `CatalanWord.runsOfWeakAscents_eq`,
  `CatalanWord.runsOfAscents_eq`, `CatalanWord.runsOfWeakDescents_eq`,
  `CatalanWord.ascents_eq_factorCount_UU`, `CatalanWord.levels_eq_factorCount_UDU`,
  `CatalanWord.descents_eq_factorCount_DDU`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset
open Combinatorics
open DyckStep (U D)

namespace Papers.arxiv_2512_07008

/-! ### Maximal Word Runs and Adjacent-Step Statistics -/

/-- Predicate asserting that `p = (start, len)` encodes a maximal contiguous run
`w[start], …, w[start + len]` in `w : Fin n → ℕ` whose consecutive steps satisfy `R`. -/
def IsMaximalWordRun {n : ℕ} (R : ℕ → ℕ → Prop) (w : Fin n → ℕ) (p : Fin n × Fin n) : Prop :=
  p.1.1 + p.2.1 < n ∧
  (∀ k : Fin n, k.1 < p.2.1 → ∀ hk : p.1.1 + k.1 + 1 < n,
    R (w ⟨p.1.1 + k.1, Nat.lt_of_succ_lt hk⟩) (w ⟨p.1.1 + k.1 + 1, hk⟩)) ∧
  (∀ h0 : 0 < p.1.1, ¬ R (w ⟨p.1.1 - 1, by omega⟩) (w p.1)) ∧
  (∀ h1 : p.1.1 + p.2.1 + 1 < n,
    ¬ R (w ⟨p.1.1 + p.2.1, Nat.lt_of_succ_lt h1⟩) (w ⟨p.1.1 + p.2.1 + 1, h1⟩))

/-- Definitional characterization of `IsMaximalWordRun`. -/
theorem isMaximalWordRun_def {n : ℕ} (R : ℕ → ℕ → Prop) (w : Fin n → ℕ) (p : Fin n × Fin n) :
    IsMaximalWordRun R w p ↔ p.1.1 + p.2.1 < n ∧
      (∀ k : Fin n, k.1 < p.2.1 → ∀ hk : p.1.1 + k.1 + 1 < n,
        R (w ⟨p.1.1 + k.1, Nat.lt_of_succ_lt hk⟩) (w ⟨p.1.1 + k.1 + 1, hk⟩)) ∧
      (∀ h0 : 0 < p.1.1, ¬ R (w ⟨p.1.1 - 1, by omega⟩) (w p.1)) ∧
      (∀ h1 : p.1.1 + p.2.1 + 1 < n,
        ¬ R (w ⟨p.1.1 + p.2.1, Nat.lt_of_succ_lt h1⟩) (w ⟨p.1.1 + p.2.1 + 1, h1⟩)) := Iff.rfl

/-- Decidability of `IsMaximalWordRun R w` whenever `R` is decidable. -/
instance instDecidablePredIsMaximalWordRun {n : ℕ} (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : Fin n → ℕ) : DecidablePred (IsMaximalWordRun R w) :=
  fun p ↦ by rw [isMaximalWordRun_def]; infer_instance

private theorem sum_isMaximalWordRun_fiber {n : ℕ} (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : Fin n → ℕ) (s : Fin n) :
    (∑ d : Fin n, if IsMaximalWordRun R w (s, d) then 1 else 0) =
      if ∀ h0 : 0 < s.1, ¬ R (w ⟨s.1 - 1, by omega⟩) (w s) then 1 else 0 := by
  by_cases hs : ∀ h0 : 0 < s.1, ¬ R (w ⟨s.1 - 1, by omega⟩) (w s)
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)]
    let S : Finset (Fin n) := {d : Fin n | s.1 + d.1 < n ∧
      ∀ k : Fin n, k.1 < d.1 → ∀ hk : s.1 + k.1 + 1 < n,
        R (w ⟨s.1 + k.1, Nat.lt_of_succ_lt hk⟩) (w ⟨s.1 + k.1 + 1, hk⟩)}
    have h0mem : (⟨0, Nat.zero_lt_of_lt s.isLt⟩ : Fin n) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    let d₀ : Fin n := S.max' ⟨_, h0mem⟩
    obtain ⟨hd₀_lt, hd₀_step⟩ := (Finset.mem_filter.mp (S.max'_mem ⟨_, h0mem⟩)).2
    have hd₀_max : IsMaximalWordRun R w (s, d₀) := ⟨hd₀_lt, hd₀_step, hs, fun h1 hR ↦ by
      dsimp only at h1 hR
      let d₁ : Fin n := ⟨d₀.1 + 1, by omega⟩
      have hd₁_mem : d₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun k hk hsk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact hd₀_step k hlt hsk
        · convert hR using 2 <;> ext <;> dsimp <;> omega⟩
      exact absurd (Fin.le_def.mp (S.le_max' d₁ hd₁_mem)) (by dsimp [d₁]; omega)⟩
    have huniq : ∀ d : Fin n, IsMaximalWordRun R w (s, d) ↔ d = d₀ := fun d ↦ ⟨fun hd ↦ by
      rcases hd with ⟨hd_lt, hd_step, _, hd_right⟩; dsimp only at hd_lt hd_step hd_right
      rcases lt_trichotomy d.1 d₀.1 with hlt | heq | hgt
      · exact False.elim (hd_right (by omega) (hd₀_step d hlt (by omega)))
      · exact Fin.ext heq
      · have hm := hd₀_max.2.2.2; dsimp only at hm
        exact False.elim (hm (by omega) (hd_step d₀ hgt (by omega))),
      fun h ↦ h ▸ hd₀_max⟩
    simp_rw [huniq]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)]
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hs h.2.2.1)

/-- In any sequence `w : Fin n → ℕ` of positive length `1 ≤ n`, the number of maximal runs with
respect to `R` equals `1` plus the number of adjacent indices where `R` fails. -/
theorem card_isMaximalWordRun {n : ℕ} (hn : 1 ≤ n) (R : ℕ → ℕ → Prop) [DecidableRel R]
    (w : Fin n → ℕ) :
    #{p : Fin n × Fin n | IsMaximalWordRun R w p} =
      1 + #{i : Fin (n - 1) | ¬ R (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩)} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [sum_isMaximalWordRun_fiber]; rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, lt_self_iff_false, IsEmpty.forall_iff, ↓reduceIte, Fin.val_succ,
    Nat.succ_pos', forall_true_left, Nat.add_sub_cancel]
  exact congrArg (1 + ·) (Fintype.sum_equiv (finCongr rfl) _ _ fun _ ↦ rfl)

namespace CatalanWord

/-- Number of ascents `w i < w (i + 1)` in `w : CatalanWord n`. -/
def ascents {n : ℕ} (w : CatalanWord n) : ℕ :=
  #{i : Fin (n - 1) | w ⟨i.1, by omega⟩ < w ⟨i.1 + 1, by omega⟩}

/-- Definitional characterization of `CatalanWord.ascents`. -/
theorem ascents_def {n : ℕ} (w : CatalanWord n) :
    w.ascents = #{i : Fin (n - 1) | w ⟨i.1, by omega⟩ < w ⟨i.1 + 1, by omega⟩} := rfl

/-- Number of descents `w (i + 1) < w i` in `w : CatalanWord n`. -/
def descents {n : ℕ} (w : CatalanWord n) : ℕ :=
  #{i : Fin (n - 1) | w ⟨i.1 + 1, by omega⟩ < w ⟨i.1, by omega⟩}

/-- Definitional characterization of `CatalanWord.descents`. -/
theorem descents_def {n : ℕ} (w : CatalanWord n) :
    w.descents = #{i : Fin (n - 1) | w ⟨i.1 + 1, by omega⟩ < w ⟨i.1, by omega⟩} := rfl

/-- Number of levels `w i = w (i + 1)` in `w : CatalanWord n`. -/
def levels {n : ℕ} (w : CatalanWord n) : ℕ :=
  #{i : Fin (n - 1) | w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩}

/-- Definitional characterization of `CatalanWord.levels`. -/
theorem levels_def {n : ℕ} (w : CatalanWord n) :
    w.levels = #{i : Fin (n - 1) | w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩} := rfl

/-- Every adjacent pair in `w : CatalanWord n` (`1 ≤ n`) is an ascent, descent, or level. -/
theorem ascents_add_descents_add_levels {n : ℕ} (hn : 1 ≤ n) (w : CatalanWord n) :
    w.ascents + w.descents + w.levels = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [ascents_def, descents_def, levels_def, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin (m + 1 - 1),
      ((if w ⟨i.1, by omega⟩ < w ⟨i.1 + 1, by omega⟩ then 1 else 0) +
        (if w ⟨i.1 + 1, by omega⟩ < w ⟨i.1, by omega⟩ then 1 else 0)) +
        (if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then 1 else 0) = 1 :=
    fun _ ↦ by split_ifs <;> omega
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Number of maximal runs of descents (`>`) in `w : CatalanWord n`. -/
def runsOfDescents {n : ℕ} (w : CatalanWord n) : ℕ :=
  #{p : Fin n × Fin n | IsMaximalWordRun (· > ·) w p}

/-- Definitional characterization of `CatalanWord.runsOfDescents`. -/
theorem runsOfDescents_def {n : ℕ} (w : CatalanWord n) :
    w.runsOfDescents = #{p : Fin n × Fin n | IsMaximalWordRun (· > ·) w p} := rfl

/-- Number of maximal runs of weak ascents (`≤`) in `w : CatalanWord n`. -/
def runsOfWeakAscents {n : ℕ} (w : CatalanWord n) : ℕ :=
  #{p : Fin n × Fin n | IsMaximalWordRun (· ≤ ·) w p}

/-- Definitional characterization of `CatalanWord.runsOfWeakAscents`. -/
theorem runsOfWeakAscents_def {n : ℕ} (w : CatalanWord n) :
    w.runsOfWeakAscents = #{p : Fin n × Fin n | IsMaximalWordRun (· ≤ ·) w p} := rfl

/-- Number of maximal runs of strict ascents (`<`) in `w : CatalanWord n`. -/
def runsOfAscents {n : ℕ} (w : CatalanWord n) : ℕ :=
  #{p : Fin n × Fin n | IsMaximalWordRun (· < ·) w p}

/-- Definitional characterization of `CatalanWord.runsOfAscents`. -/
theorem runsOfAscents_def {n : ℕ} (w : CatalanWord n) :
    w.runsOfAscents = #{p : Fin n × Fin n | IsMaximalWordRun (· < ·) w p} := rfl

/-- Number of maximal runs of weak descents (`≥`) in `w : CatalanWord n`. -/
def runsOfWeakDescents {n : ℕ} (w : CatalanWord n) : ℕ :=
  #{p : Fin n × Fin n | IsMaximalWordRun (· ≥ ·) w p}

/-- Definitional characterization of `CatalanWord.runsOfWeakDescents`. -/
theorem runsOfWeakDescents_def {n : ℕ} (w : CatalanWord n) :
    w.runsOfWeakDescents = #{p : Fin n × Fin n | IsMaximalWordRun (· ≥ ·) w p} := rfl

/-- For `1 ≤ n`, `w.runsOfDescents = 1 + w.ascents + w.levels`. -/
theorem runsOfDescents_eq {n : ℕ} (hn : 1 ≤ n) (w : CatalanWord n) :
    w.runsOfDescents = 1 + w.ascents + w.levels := by
  rw [runsOfDescents_def, card_isMaximalWordRun hn, ascents_def, levels_def, Nat.add_assoc]
  congr 1; simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega

/-- For `1 ≤ n`, `w.runsOfWeakAscents = 1 + w.descents`. -/
theorem runsOfWeakAscents_eq {n : ℕ} (hn : 1 ≤ n) (w : CatalanWord n) :
    w.runsOfWeakAscents = 1 + w.descents := by
  rw [runsOfWeakAscents_def, card_isMaximalWordRun hn, descents_def]
  congr 1; simp only [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega

/-- For `1 ≤ n`, `w.runsOfAscents = 1 + w.descents + w.levels`. -/
theorem runsOfAscents_eq {n : ℕ} (hn : 1 ≤ n) (w : CatalanWord n) :
    w.runsOfAscents = 1 + w.descents + w.levels := by
  rw [runsOfAscents_def, card_isMaximalWordRun hn, descents_def, levels_def, Nat.add_assoc]
  congr 1; simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega

/-- For `1 ≤ n`, `w.runsOfWeakDescents = 1 + w.ascents`. -/
theorem runsOfWeakDescents_eq {n : ℕ} (hn : 1 ≤ n) (w : CatalanWord n) :
    w.runsOfWeakDescents = 1 + w.ascents := by
  rw [runsOfWeakDescents_def, card_isMaximalWordRun hn, ascents_def]
  congr 1; simp only [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega

/-! ### Valleys and Peaks on Catalan Words -/

/-- Number of symmetric `ℓ`-valleys (`a (a - 1)^ℓ a` with `a > 1` and `1 ≤ ℓ`, `0` if `ℓ = 0`)
in `w : CatalanWord n`. -/
def symmetricLValleys {n : ℕ} (ℓ : ℕ) (w : CatalanWord n) : ℕ :=
  #{i : Fin n | 1 ≤ ℓ ∧ ∃ hi : i.1 + ℓ + 1 < n,
    (∀ k : Fin ℓ, w ⟨i.1 + 1 + k.1, by omega⟩ + 1 = w i) ∧ w ⟨i.1 + ℓ + 1, hi⟩ = w i}

/-- Definitional characterization of `CatalanWord.symmetricLValleys`. -/
theorem symmetricLValleys_def {n : ℕ} (ℓ : ℕ) (w : CatalanWord n) :
    w.symmetricLValleys ℓ = #{i : Fin n | 1 ≤ ℓ ∧ ∃ hi : i.1 + ℓ + 1 < n,
      (∀ k : Fin ℓ, w ⟨i.1 + 1 + k.1, by omega⟩ + 1 = w i) ∧ w ⟨i.1 + ℓ + 1, hi⟩ = w i} := rfl

@[simp, grind =] theorem symmetricLValleys_zero {n : ℕ} (w : CatalanWord n) :
    w.symmetricLValleys 0 = 0 := by simp [symmetricLValleys_def]

/-- Total number of symmetric valleys of all positive widths `ℓ ≥ 1` in `w : CatalanWord n`. -/
def symmetricValleys {n : ℕ} (w : CatalanWord n) : ℕ := ∑ ℓ ∈ Finset.Icc 1 n, w.symmetricLValleys ℓ

/-- Definitional characterization of `CatalanWord.symmetricValleys`. -/
theorem symmetricValleys_def {n : ℕ} (w : CatalanWord n) :
    w.symmetricValleys = ∑ ℓ ∈ Finset.Icc 1 n, w.symmetricLValleys ℓ := rfl

/-- Number of `ℓ`-valleys (`a b^ℓ (b + 1)` with `a > b ≥ 1` and `1 ≤ ℓ`, `0` if `ℓ = 0`)
in `w : CatalanWord n`. -/
def lValleys {n : ℕ} (ℓ : ℕ) (w : CatalanWord n) : ℕ :=
  #{i : Fin n | 1 ≤ ℓ ∧ ∃ hi : i.1 + ℓ + 1 < n, w ⟨i.1 + 1, by omega⟩ < w i ∧
    (∀ k : Fin ℓ, w ⟨i.1 + 1 + k.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩) ∧
    w ⟨i.1 + ℓ + 1, hi⟩ = w ⟨i.1 + 1, by omega⟩ + 1}

/-- Definitional characterization of `CatalanWord.lValleys`. -/
theorem lValleys_def {n : ℕ} (ℓ : ℕ) (w : CatalanWord n) :
    w.lValleys ℓ = #{i : Fin n | 1 ≤ ℓ ∧ ∃ hi : i.1 + ℓ + 1 < n, w ⟨i.1 + 1, by omega⟩ < w i ∧
      (∀ k : Fin ℓ, w ⟨i.1 + 1 + k.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩) ∧
      w ⟨i.1 + ℓ + 1, hi⟩ = w ⟨i.1 + 1, by omega⟩ + 1} := rfl

@[simp, grind =] theorem lValleys_zero {n : ℕ} (w : CatalanWord n) :
    w.lValleys 0 = 0 := by simp [lValleys_def]

/-- Total number of valleys of all positive widths `ℓ ≥ 1` in `w : CatalanWord n`. -/
def valleys {n : ℕ} (w : CatalanWord n) : ℕ := ∑ ℓ ∈ Finset.Icc 1 n, w.lValleys ℓ

/-- Definitional characterization of `CatalanWord.valleys`. -/
theorem valleys_def {n : ℕ} (w : CatalanWord n) :
    w.valleys = ∑ ℓ ∈ Finset.Icc 1 n, w.lValleys ℓ := rfl

/-- Number of symmetric `ℓ`-peaks (`a (a + 1)^ℓ a` with `a ≥ 1` and `1 ≤ ℓ`, `0` if `ℓ = 0`)
in `w : CatalanWord n`. -/
def symmetricLPeaks {n : ℕ} (ℓ : ℕ) (w : CatalanWord n) : ℕ :=
  #{i : Fin n | 1 ≤ ℓ ∧ ∃ hi : i.1 + ℓ + 1 < n,
    (∀ k : Fin ℓ, w ⟨i.1 + 1 + k.1, by omega⟩ = w i + 1) ∧ w ⟨i.1 + ℓ + 1, hi⟩ = w i}

/-- Definitional characterization of `CatalanWord.symmetricLPeaks`. -/
theorem symmetricLPeaks_def {n : ℕ} (ℓ : ℕ) (w : CatalanWord n) :
    w.symmetricLPeaks ℓ = #{i : Fin n | 1 ≤ ℓ ∧ ∃ hi : i.1 + ℓ + 1 < n,
      (∀ k : Fin ℓ, w ⟨i.1 + 1 + k.1, by omega⟩ = w i + 1) ∧ w ⟨i.1 + ℓ + 1, hi⟩ = w i} := rfl

@[simp, grind =] theorem symmetricLPeaks_zero {n : ℕ} (w : CatalanWord n) :
    w.symmetricLPeaks 0 = 0 := by simp [symmetricLPeaks_def]

/-- Total number of symmetric peaks of all positive widths `ℓ ≥ 1` in `w : CatalanWord n`. -/
def symmetricPeaks {n : ℕ} (w : CatalanWord n) : ℕ := ∑ ℓ ∈ Finset.Icc 1 n, w.symmetricLPeaks ℓ

/-- Definitional characterization of `CatalanWord.symmetricPeaks`. -/
theorem symmetricPeaks_def {n : ℕ} (w : CatalanWord n) :
    w.symmetricPeaks = ∑ ℓ ∈ Finset.Icc 1 n, w.symmetricLPeaks ℓ := rfl

/-- Number of `ℓ`-peaks (`a (a + 1)^ℓ b` with `a ≥ b ≥ 1` and `1 ≤ ℓ`, `0` if `ℓ = 0`)
in `w : CatalanWord n`. -/
def lPeaks {n : ℕ} (ℓ : ℕ) (w : CatalanWord n) : ℕ :=
  #{i : Fin n | 1 ≤ ℓ ∧ ∃ hi : i.1 + ℓ + 1 < n,
    (∀ k : Fin ℓ, w ⟨i.1 + 1 + k.1, by omega⟩ = w i + 1) ∧ w ⟨i.1 + ℓ + 1, hi⟩ ≤ w i}

/-- Definitional characterization of `CatalanWord.lPeaks`. -/
theorem lPeaks_def {n : ℕ} (ℓ : ℕ) (w : CatalanWord n) :
    w.lPeaks ℓ = #{i : Fin n | 1 ≤ ℓ ∧ ∃ hi : i.1 + ℓ + 1 < n,
      (∀ k : Fin ℓ, w ⟨i.1 + 1 + k.1, by omega⟩ = w i + 1) ∧ w ⟨i.1 + ℓ + 1, hi⟩ ≤ w i} := rfl

@[simp, grind =] theorem lPeaks_zero {n : ℕ} (w : CatalanWord n) :
    w.lPeaks 0 = 0 := by simp [lPeaks_def]

/-- Total number of peaks of all positive widths `ℓ ≥ 1` in `w : CatalanWord n`. -/
def peaks {n : ℕ} (w : CatalanWord n) : ℕ := ∑ ℓ ∈ Finset.Icc 1 n, w.lPeaks ℓ

/-- Definitional characterization of `CatalanWord.peaks`. -/
theorem peaks_def {n : ℕ} (w : CatalanWord n) :
    w.peaks = ∑ ℓ ∈ Finset.Icc 1 n, w.lPeaks ℓ := rfl

/-- No symmetric `ℓ`-valley exists when `n < ℓ + 3` (`ℓ > n - 3`). -/
theorem symmetricLValleys_eq_zero_of_lt {n ℓ : ℕ} (h : n < ℓ + 3) (w : CatalanWord n) :
    w.symmetricLValleys ℓ = 0 := by
  rw [symmetricLValleys_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, hi⟩ _ ⟨hℓ, hlt, hmid, _⟩; dsimp only at hlt hmid; rcases i with _ | i
  · have h0 := hmid ⟨0, hℓ⟩; dsimp only at h0; have := w.one_le ⟨1, by omega⟩
    have := w.first_eq_one hi; have : w ⟨0 + 1 + 0, by omega⟩ = w ⟨1, by omega⟩ := rfl; omega
  · omega

/-- No `ℓ`-valley exists when `n < ℓ + 3` (`ℓ > n - 3`). -/
theorem lValleys_eq_zero_of_lt {n ℓ : ℕ} (h : n < ℓ + 3) (w : CatalanWord n) :
    w.lValleys ℓ = 0 := by
  rw [lValleys_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, hi⟩ _ ⟨_, hlt, hgt, _, _⟩; dsimp only at hlt hgt; rcases i with _ | i
  · have := w.one_le ⟨1, by omega⟩; have := w.first_eq_one hi
    have : w ⟨0 + 1, by omega⟩ = w ⟨1, by omega⟩ := rfl; omega
  · omega

/-- No symmetric `ℓ`-peak exists when `n < ℓ + 2` (`ℓ > n - 2`). -/
theorem symmetricLPeaks_eq_zero_of_lt {n ℓ : ℕ} (h : n < ℓ + 2) (w : CatalanWord n) :
    w.symmetricLPeaks ℓ = 0 := by
  rw [symmetricLPeaks_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨_, _⟩ _ ⟨_, hlt, _, _⟩; dsimp only at hlt; omega

/-- No `ℓ`-peak exists when `n < ℓ + 2` (`ℓ > n - 2`). -/
theorem lPeaks_eq_zero_of_lt {n ℓ : ℕ} (h : n < ℓ + 2) (w : CatalanWord n) :
    w.lPeaks ℓ = 0 := by
  rw [lPeaks_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨_, _⟩ _ ⟨_, hlt, _, _⟩; dsimp only at hlt; omega

end CatalanWord

/-! ### Stuttering Bijection for `ℓ`-Valleys and `ℓ`-Peaks -/

private def shrinkIdx (j d t : ℕ) : ℕ :=
  if t ≤ j + 1 then t else if t ≤ j + 1 + d then j + 1 else t - d

private def expandIdx (i d s : ℕ) : ℕ := if s ≤ i + 1 then s else s + d

private theorem shrinkIdx_lt {m d : ℕ} {j : Fin m} (hj : j.1 + 2 < m) {t : ℕ} (ht : t < m + d) :
    shrinkIdx j.1 d t < m := by dsimp [shrinkIdx]; split_ifs <;> omega

private theorem expandIdx_lt {m d : ℕ} (i : Fin (m + d)) {s : ℕ} (hs : s < m) :
    expandIdx i.1 d s < m + d := by dsimp [expandIdx]; split_ifs <;> omega

private def stutterCatalanWord {m : ℕ} (d : ℕ) (u : CatalanWord m) (j : Fin m)
    (hj : j.1 + 2 < m) : CatalanWord (m + d) where
  letter t := u ⟨shrinkIdx j.1 d t.1, shrinkIdx_lt hj t.isLt⟩
  one_le _ := u.one_le _
  first_eq_one _ := u.first_eq_one (by omega)
  step_le t ht := by
    have hA := shrinkIdx_lt hj ht; have hB := shrinkIdx_lt hj (Nat.lt_of_succ_lt ht)
    change u ⟨shrinkIdx j.1 d (t + 1), hA⟩ ≤ u ⟨shrinkIdx j.1 d t, hB⟩ + 1
    by_cases h1 : t + 1 ≤ j.1 + 1
    · rw [congrArg u (Fin.ext (by simp [shrinkIdx, h1]) : ⟨_, hA⟩ = ⟨t + 1, by omega⟩),
        congrArg u (Fin.ext (by simp [shrinkIdx, show t ≤ j.1 + 1 by omega]) :
          ⟨_, hB⟩ = ⟨t, by omega⟩)]; exact u.step_le t (by omega)
    · by_cases h2 : t + 1 ≤ j.1 + 1 + d
      · have heq : u ⟨shrinkIdx j.1 d (t + 1), hA⟩ = u ⟨shrinkIdx j.1 d t, hB⟩ :=
          congrArg u (Fin.ext (by dsimp [shrinkIdx]; split_ifs <;> omega))
        omega
      · by_cases h4 : t ≤ j.1 + 1 + d
        · have ha_val : shrinkIdx j.1 d (t + 1) = j.1 + 1 + 1 := by simp [shrinkIdx, h1, h2]; omega
          have hb_val : shrinkIdx j.1 d t = j.1 + 1 := by dsimp [shrinkIdx]; split_ifs <;> omega
          rw [congrArg u (Fin.ext ha_val : ⟨_, hA⟩ = ⟨j.1 + 1 + 1, hj⟩),
            congrArg u (Fin.ext hb_val : ⟨_, hB⟩ = ⟨j.1 + 1, Nat.lt_of_succ_lt hj⟩)]
          exact u.step_le (j.1 + 1) hj
        · rw [congrArg u (Fin.ext (by simp [shrinkIdx, h1, h2]; omega) :
              ⟨_, hA⟩ = ⟨(t - d) + 1, by omega⟩),
            congrArg u (Fin.ext (by simp [shrinkIdx, show ¬ (t ≤ j.1 + 1) by omega, h4]) :
              ⟨_, hB⟩ = ⟨t - d, by omega⟩)]; exact u.step_le (t - d) (by omega)

private def unstutterCatalanWord {m d : ℕ} (w : CatalanWord (m + d)) (i : Fin (m + d))
    (hi : i.1 + (d + 1) + 1 < m + d)
    (hrun : ∀ k : Fin (d + 1), w ⟨i.1 + 1 + k.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩) :
    CatalanWord m where
  letter s := w ⟨expandIdx i.1 d s.1, expandIdx_lt i s.isLt⟩
  one_le _ := w.one_le _
  first_eq_one _ := w.first_eq_one (by omega)
  step_le s hs := by
    have hA := expandIdx_lt i hs; have hB := expandIdx_lt i (Nat.lt_of_succ_lt hs)
    change w ⟨expandIdx i.1 d (s + 1), hA⟩ ≤ w ⟨expandIdx i.1 d s, hB⟩ + 1
    by_cases h1 : s + 1 ≤ i.1 + 1
    · rw [congrArg w (Fin.ext (by simp [expandIdx, h1]) : ⟨_, hA⟩ = ⟨s + 1, by omega⟩),
        congrArg w (Fin.ext (by simp [expandIdx, show s ≤ i.1 + 1 by omega]) :
          ⟨_, hB⟩ = ⟨s, by omega⟩)]; exact w.step_le s (by omega)
    · by_cases h2 : s ≤ i.1 + 1
      · have e1 : w ⟨expandIdx i.1 d (s + 1), hA⟩ = w ⟨(i.1 + 1 + d) + 1, by omega⟩ :=
          congrArg w (Fin.ext (by simp [expandIdx, h1]; omega))
        have e2 : w ⟨expandIdx i.1 d s, hB⟩ = w ⟨i.1 + 1 + d, by omega⟩ :=
          (congrArg w (Fin.ext (by simp [expandIdx, h2]; omega) :
            ⟨_, hB⟩ = ⟨i.1 + 1, by omega⟩)).trans (hrun ⟨d, Nat.lt_succ_self d⟩).symm
        rw [e1, e2]; exact w.step_le (i.1 + 1 + d) (by omega)
      · rw [congrArg w (Fin.ext (by simp [expandIdx, h1]; omega) :
              ⟨_, hA⟩ = ⟨(s + d) + 1, by omega⟩),
            congrArg w (Fin.ext (by simp [expandIdx, h2]) : ⟨_, hB⟩ = ⟨s + d, by omega⟩)]
        exact w.step_le (s + d) (by omega)

private theorem stutterSigma_ext {α : Type*} {m : ℕ} {Q : α → Fin m → Prop}
    {s₁ s₂ : Σ x : α, {j : Fin m // Q x j}} (h₁ : s₁.1 = s₂.1) (h₂ : s₁.2.1.1 = s₂.2.1.1) :
    s₁ = s₂ := by
  rcases s₁ with ⟨x₁, ⟨_, _⟩⟩; rcases s₂ with ⟨x₂, ⟨_, _⟩⟩
  dsimp only at h₁ h₂; subst h₁; exact congrArg (Sigma.mk x₁) (Subtype.ext (Fin.ext h₂))

private theorem card_stutter_sigma (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)]
    (m d : ℕ) :
    ∑ w : CatalanWord (m + d), #{i : Fin (m + d) | ∃ hi : i.1 + (d + 1) + 1 < m + d,
      (∀ k : Fin (d + 1), w ⟨i.1 + 1 + k.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩) ∧
      P (w i) (w ⟨i.1 + 1, by omega⟩) (w ⟨i.1 + (d + 1) + 1, hi⟩)} =
    ∑ u : CatalanWord m, #{j : Fin m | ∃ hj : j.1 + 2 < m,
      P (u j) (u ⟨j.1 + 1, by omega⟩) (u ⟨j.1 + 2, hj⟩)} := by
  simp_rw [← Fintype.card_subtype, ← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun s ↦
        let w := s.1; let i := s.2.1; let hi := s.2.2.1
        let hrun := s.2.2.2.1; let hP := s.2.2.2.2; let u := unstutterCatalanWord w i hi hrun
        ⟨u, ⟨⟨i.1, by omega⟩, by dsimp; omega, by
          have e0 : u ⟨i.1, by omega⟩ = w i :=
            congrArg w (Fin.ext (by dsimp [expandIdx]; split_ifs <;> omega))
          have e1 : u ⟨i.1 + 1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ :=
            congrArg w (Fin.ext (by dsimp [expandIdx]; split_ifs <;> omega))
          have e2 : u ⟨i.1 + 2, by omega⟩ = w ⟨i.1 + (d + 1) + 1, hi⟩ :=
            congrArg w (Fin.ext (by dsimp [expandIdx]; split_ifs <;> omega))
          dsimp only; rwa [e0, e1, e2]⟩⟩
      invFun := fun s ↦
        let u := s.1; let j := s.2.1; let hj := s.2.2.1; let hP := s.2.2.2
        let w := stutterCatalanWord d u j hj
        ⟨w, ⟨⟨j.1, by omega⟩, by dsimp; omega, fun k ↦ by
            have := k.isLt; dsimp only
            exact congrArg u (Fin.ext (by dsimp [shrinkIdx]; split_ifs <;> omega)),
          by
            have e0 : w ⟨j.1, by omega⟩ = u j :=
              congrArg u (Fin.ext (by dsimp [shrinkIdx]; split_ifs <;> omega))
            have e1 : w ⟨j.1 + 1, by omega⟩ = u ⟨j.1 + 1, by omega⟩ :=
              congrArg u (Fin.ext (by dsimp [shrinkIdx]; split_ifs <;> omega))
            have e2 : w ⟨j.1 + (d + 1) + 1, by omega⟩ = u ⟨j.1 + 2, hj⟩ :=
              congrArg u (Fin.ext (by dsimp [shrinkIdx]; split_ifs <;> omega))
            dsimp only; rwa [e0, e1, e2]⟩⟩
      left_inv := fun ⟨w, ⟨i, hi, hrun, _⟩⟩ ↦ stutterSigma_ext (by
        ext ⟨t, ht⟩; dsimp only [stutterCatalanWord, unstutterCatalanWord, shrinkIdx, expandIdx]
        by_cases h1 : t ≤ i.1 + 1
        · simp [h1]
        · by_cases h2 : t ≤ i.1 + 1 + d
          · simp only [h1, h2, ↓reduceIte, le_refl]
            exact (hrun ⟨t - (i.1 + 1), by omega⟩).symm.trans
              (congrArg w (Fin.ext (by dsimp; omega)))
          · simp only [h1, h2, ↓reduceIte, show ¬ (t - d ≤ i.1 + 1) by omega]
            exact congrArg w (Fin.ext (by dsimp; omega))) rfl
      right_inv := fun ⟨u, ⟨j, _, _⟩⟩ ↦ stutterSigma_ext (by
        ext ⟨t, _⟩; dsimp only [stutterCatalanWord, unstutterCatalanWord, shrinkIdx, expandIdx]
        by_cases h1 : t ≤ j.1 + 1
        · simp [h1]
        · simp only [h1, ↓reduceIte, show ¬ (t + d ≤ j.1 + 1) by omega,
            show ¬ (t + d ≤ j.1 + 1 + d) by omega]
          exact congrArg u (Fin.ext (by dsimp; omega))) rfl }

private theorem stutter_nat_decomp {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hle : ℓ ≤ n) :
    ∃ m d : ℕ, n = m + d ∧ ℓ = d + 1 ∧ m = n - (ℓ - 1) :=
  ⟨n - (ℓ - 1), ℓ - 1, by omega, by omega, rfl⟩

/-- Stuttering reduction for `ℓ`-valleys (`1 ≤ ℓ`): inserting/deleting `ℓ - 1` copies of the
middle letter identifies `ℓ`-valleys in `C_n` with `1`-valleys in `C_{n - (ℓ - 1)}`. -/
theorem sum_lValleys_eq_card_oneValleys {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ w : CatalanWord n, w.lValleys ℓ =
      if ℓ ≤ n then ∑ w : CatalanWord (n - (ℓ - 1)), w.lValleys 1 else 0 := by
  by_cases hle : ℓ ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)]
    obtain ⟨m, d, rfl, rfl, hm⟩ := stutter_nat_decomp hℓ hle; rw [← hm]
    have hL (w : CatalanWord (m + d)) : w.lValleys (d + 1) =
        #{i : Fin (m + d) | ∃ hi : i.1 + (d + 1) + 1 < m + d,
          (∀ k : Fin (d + 1), w ⟨i.1 + 1 + k.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩) ∧
          (w ⟨i.1 + 1, by omega⟩ < w i ∧
            w ⟨i.1 + (d + 1) + 1, hi⟩ = w ⟨i.1 + 1, by omega⟩ + 1)} := by
      rw [CatalanWord.lValleys_def]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_add_left]
      exact exists_congr fun _ ↦ ⟨fun ⟨a, b, c⟩ ↦ ⟨b, a, c⟩, fun ⟨b, a, c⟩ ↦ ⟨a, b, c⟩⟩
    have hR (u : CatalanWord m) : u.lValleys 1 =
        #{j : Fin m | ∃ hj : j.1 + 2 < m,
          u ⟨j.1 + 1, by omega⟩ < u j ∧ u ⟨j.1 + 2, hj⟩ = u ⟨j.1 + 1, by omega⟩ + 1} := by
      rw [CatalanWord.lValleys_def]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_refl]
      exact exists_congr fun _ ↦ ⟨fun ⟨a, _, c⟩ ↦ ⟨a, c⟩,
        fun ⟨a, c⟩ ↦ ⟨a, fun ⟨k, hk⟩ ↦ congrArg u (Fin.ext (by dsimp; omega)), c⟩⟩
    simp_rw [hL, hR]; exact card_stutter_sigma (fun a b c ↦ b < a ∧ c = b + 1) m d
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hle h)]
    exact Finset.sum_eq_zero fun w _ ↦ w.lValleys_eq_zero_of_lt (by omega)

private def peakLikeCount (Q : ℕ → ℕ → Prop) [DecidableRel Q] {n : ℕ} (ℓ : ℕ)
    (w : CatalanWord n) : ℕ :=
  #{i : Fin n | 1 ≤ ℓ ∧ ∃ hi : i.1 + ℓ + 1 < n,
    (∀ k : Fin ℓ, w ⟨i.1 + 1 + k.1, by omega⟩ = w i + 1) ∧ Q (w ⟨i.1 + ℓ + 1, hi⟩) (w i)}

private theorem sum_peakLikeCount_stutter (Q : ℕ → ℕ → Prop) [DecidableRel Q] {n ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    ∑ w : CatalanWord n, peakLikeCount Q ℓ w =
      if ℓ ≤ n then ∑ w : CatalanWord (n - (ℓ - 1)), peakLikeCount Q 1 w else 0 := by
  by_cases hle : ℓ ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)]
    obtain ⟨m, d, rfl, rfl, hm⟩ := stutter_nat_decomp hℓ hle; rw [← hm]
    have hL (w : CatalanWord (m + d)) : peakLikeCount Q (d + 1) w =
        #{i : Fin (m + d) | ∃ hi : i.1 + (d + 1) + 1 < m + d,
          (∀ k : Fin (d + 1), w ⟨i.1 + 1 + k.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩) ∧
          (w ⟨i.1 + 1, by omega⟩ = w i + 1 ∧ Q (w ⟨i.1 + (d + 1) + 1, hi⟩) (w i))} := by
      rw [peakLikeCount]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_add_left]
      exact exists_congr fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦
        ⟨fun k ↦ (h1 k).trans (h1 ⟨0, Nat.zero_lt_succ d⟩).symm, h1 ⟨0, Nat.zero_lt_succ d⟩, h2⟩,
        fun ⟨hrun, h0, h2⟩ ↦ ⟨fun k ↦ (hrun k).trans h0, h2⟩⟩
    have hR (u : CatalanWord m) : peakLikeCount Q 1 u =
        #{j : Fin m | ∃ hj : j.1 + 2 < m,
          u ⟨j.1 + 1, by omega⟩ = u j + 1 ∧ Q (u ⟨j.1 + 2, hj⟩) (u j)} := by
      rw [peakLikeCount]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_refl]
      exact exists_congr fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 ⟨0, Nat.zero_lt_one⟩, h2⟩,
        fun ⟨h0, h2⟩ ↦ ⟨fun ⟨k, hk⟩ ↦ (congrArg u (Fin.ext (by dsimp; omega))).trans h0, h2⟩⟩
    simp_rw [hL, hR]; exact card_stutter_sigma (fun a b c ↦ b = a + 1 ∧ Q c a) m d
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hle h)]
    refine Finset.sum_eq_zero fun w _ ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    rintro ⟨_, _⟩ _ ⟨_, hlt, _, _⟩; dsimp only at hlt; omega

/-- Stuttering reduction for symmetric `ℓ`-peaks (`1 ≤ ℓ`): inserting/deleting `ℓ - 1` copies of
`a + 1` identifies symmetric `ℓ`-peaks in `C_n` with symmetric `1`-peaks in `C_{n - (ℓ - 1)}`. -/
theorem sum_symmetricLPeaks_eq {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ w : CatalanWord n, w.symmetricLPeaks ℓ =
      if ℓ ≤ n then ∑ w : CatalanWord (n - (ℓ - 1)), w.symmetricLPeaks 1 else 0 :=
  sum_peakLikeCount_stutter (· = ·) hℓ

/-- Stuttering reduction for `ℓ`-peaks (`1 ≤ ℓ`): inserting/deleting `ℓ - 1` copies of `a + 1`
identifies `ℓ`-peaks in `C_n` with `1`-peaks in `C_{n - (ℓ - 1)}`. -/
theorem sum_lPeaks_eq {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ w : CatalanWord n, w.lPeaks ℓ =
      if ℓ ≤ n then ∑ w : CatalanWord (n - (ℓ - 1)), w.lPeaks 1 else 0 :=
  sum_peakLikeCount_stutter (· ≤ ·) hℓ

/-! ### Exact `ι`-Dictionary via Block Structure of `catalanWordToSteps` -/

private def blocksToStepsW (rs : List ℕ) : List DyckStep :=
  (rs.map fun r ↦ U :: List.replicate r D).flatten

private theorem blocksToStepsW_nil : blocksToStepsW [] = [] := rfl

private theorem blocksToStepsW_cons (r : ℕ) (rs : List ℕ) :
    blocksToStepsW (r :: rs) = U :: (List.replicate r D ++ blocksToStepsW rs) := rfl

private theorem catalanWordToSteps_eq_blocksToStepsW {n : ℕ} (w : CatalanWord n) :
    catalanWordToSteps w = blocksToStepsW (List.ofFn (downRunAfter w)) := by
  rw [catalanWordToSteps_def, blocksToStepsW, List.ofFn_eq_map, List.map_map]; rfl

private def chainTail : List ℕ → List DyckStep
  | [] => []
  | c :: cs => List.replicate c D ++ U :: chainTail cs

private theorem factorCount_U_cons_replicate_D (τ m : List DyckStep) (r : ℕ) :
    factorCount (U :: τ) (List.replicate r D ++ m) = factorCount (U :: τ) m := by
  induction r with | zero => rfl | succ _ ih =>
    rw [List.replicate_succ, List.cons_append, factorCount_cons, ih]; simp

private theorem replicate_D_append_U_cons_prefix_iff (c r : ℕ) (σ : List DyckStep) (rs : List ℕ) :
    List.replicate c D ++ U :: σ <+: List.replicate r D ++ blocksToStepsW rs ↔
      c = r ∧ ∃ r' rs', rs = r' :: rs' ∧ σ <+: List.replicate r' D ++ blocksToStepsW rs' := by
  induction c generalizing r with
  | zero =>
    cases r with
    | zero => cases rs <;> simp [blocksToStepsW_nil, blocksToStepsW_cons]
    | succ _ => simp [List.replicate_succ]
  | succ _ ih =>
    cases r with
    | zero => cases rs <;> simp [blocksToStepsW_nil, blocksToStepsW_cons, List.replicate_succ]
    | succ _ => simp [List.replicate_succ, ih]

private theorem chainTail_cons_prefix_iff (c : ℕ) (cs : List ℕ) (r : ℕ) (rs : List ℕ) :
    chainTail (c :: cs) <+: List.replicate r D ++ blocksToStepsW rs ↔
      c :: cs <+: r :: rs ∧ cs.length < rs.length := by
  induction cs generalizing c r rs with
  | nil => rw [chainTail, chainTail, replicate_D_append_U_cons_prefix_iff]; cases rs <;> simp
  | cons c₁ cs ih =>
    rw [chainTail, replicate_D_append_U_cons_prefix_iff]
    cases rs with | nil => simp | cons r₁ rs₁ =>
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl, r', rs', hcons, hpre⟩; injection hcons with hr' hrs'; subst hr' hrs'
        obtain ⟨hp, hlen⟩ := (ih c₁ r₁ rs₁).mp hpre
        exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, Nat.succ_lt_succ hlen⟩
      · rintro ⟨hp, hlen⟩; obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
        exact ⟨rfl, r₁, rs₁, rfl, (ih c₁ r₁ rs₁).mpr ⟨hp', Nat.lt_of_succ_lt_succ hlen⟩⟩

private theorem factorCount_chainTail_cons (c : ℕ) (cs rs : List ℕ) :
    factorCount (U :: chainTail (c :: cs)) (blocksToStepsW rs) =
      #{i : Fin rs.length | c :: cs <+: rs.drop i.1 ∧ i.1 + (cs.length + 1) < rs.length} := by
  induction rs with | nil => simp [blocksToStepsW_nil] | cons r rs ih =>
    rw [blocksToStepsW_cons, factorCount_cons, factorCount_U_cons_replicate_D, ih]
    simp only [List.cons_prefix_cons, true_and, chainTail_cons_prefix_iff]
    rw [Finset.card_filter, Finset.card_filter]
    change _ = ∑ i : Fin (rs.length + 1),
      if c :: cs <+: (r :: rs).drop i.1 ∧ i.1 + (cs.length + 1) < rs.length + 1 then (1 : ℕ) else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.drop_zero, zero_add, Nat.add_lt_add_iff_right, Fin.val_succ,
      List.drop_succ_cons]
    have hsum : (∑ i : Fin rs.length,
        if c :: cs <+: rs.drop i.1 ∧ i.1 + (cs.length + 1) < rs.length then 1 else 0) =
        ∑ i : Fin rs.length,
          if c :: cs <+: rs.drop i.1 ∧ i.1 + 1 + (cs.length + 1) < rs.length + 1 then 1 else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ if_congr (and_congr_right fun _ ↦ by omega) rfl rfl
    rw [hsum]; simp only [List.cons_prefix_cons]

private theorem factorCount_chainTail_cons_ofFn {n : ℕ} (c : ℕ) (cs : List ℕ) (w : CatalanWord n) :
    factorCount (U :: chainTail (c :: cs)) (catalanWordEquivDyck n w).1.toList =
      #{i : Fin n | ∃ hi : i.1 + (cs.length + 1) < n,
        ∀ t : Fin (cs.length + 1), (c :: cs)[t.1] = downRunAfter w ⟨i.1 + t.1, by omega⟩} := by
  rw [toList_catalanWordEquivDyck, catalanWordToSteps_eq_blocksToStepsW, factorCount_chainTail_cons]
  have hlen : (List.ofFn (downRunAfter w)).length = n := List.length_ofFn
  refine Finset.card_bij (fun k _ ↦ Fin.cast hlen k) ?_
    (fun _ _ _ _ h ↦ (Fin.cast_inj hlen).mp h) ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] at hk ⊢
    rcases hk with ⟨hp, hlt⟩; refine ⟨by omega, fun t ↦ ?_⟩; rw [List.prefix_iff_eq_take] at hp
    have ht_drop : t.1 < (((List.ofFn (downRunAfter w)).drop k.1).take (c :: cs).length).length :=
      hp ▸ t.isLt
    have heq : (c :: cs)[t.1] =
        (((List.ofFn (downRunAfter w)).drop k.1).take (c :: cs).length)[t.1]'ht_drop := by congr 1
    simpa [Nat.add_comm k.1 t.1] using heq
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨hlt, hp⟩
    refine ⟨Fin.cast hlen.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
    · rw [Fin.val_cast, List.prefix_iff_eq_take]
      exact List.ext_getElem (by simp; omega) fun t ht _ ↦ by
        rw [hp ⟨t, by simpa using ht⟩]; simp [Nat.add_comm i.1 t]
    · simpa [hlen] using hlt

private theorem factorCount_DDU_blocksToStepsW (rs : List ℕ) :
    factorCount [D, D, U] (blocksToStepsW rs) =
      #{i : Fin rs.length | 2 ≤ rs[i.1] ∧ i.1 + 1 < rs.length} := by
  induction rs with | nil => simp [blocksToStepsW_nil] | cons r rs ih =>
    have hstep (t : ℕ) : factorCount [D, D, U] (List.replicate t D ++ blocksToStepsW rs) =
        (if 2 ≤ t ∧ rs ≠ [] then 1 else 0) + factorCount [D, D, U] (blocksToStepsW rs) := by
      induction t with
      | zero => cases rs with | nil => simp [blocksToStepsW_nil] | cons _ _ =>
        rw [List.replicate_zero, List.nil_append, blocksToStepsW_cons, factorCount_cons]
        simp [← blocksToStepsW_cons]
      | succ t iht =>
        rw [List.replicate_succ, List.cons_append, factorCount_cons, iht]
        have hp : ([D, D, U] <+: D :: (List.replicate t D ++ blocksToStepsW rs)) ↔
            t = 1 ∧ rs ≠ [] := by
          have h := replicate_D_append_U_cons_prefix_iff 2 (t + 1) [] rs
          rcases rs with _ | ⟨_, _⟩ <;> simpa [List.replicate_succ, eq_comm] using h
        rw [if_congr hp rfl rfl]; by_cases hne : rs = []
        · simp [hne]
        · by_cases ht1 : t = 1
          · subst ht1; simp [hne]
          · have : (2 ≤ t + 1) ↔ (2 ≤ t) := by omega
            simp [hne, ht1, this]
    rw [blocksToStepsW_cons, factorCount_cons, hstep, ih]
    simp only [List.cons_prefix_cons, reduceCtorEq, false_and, ↓reduceIte, zero_add]
    rw [Finset.card_filter, Finset.card_filter]
    change _ = ∑ i : Fin (rs.length + 1),
      if 2 ≤ (r :: rs)[i.1] ∧ i.1 + 1 < rs.length + 1 then 1 else 0
    rw [Fin.sum_univ_succ]; simp [Fin.val_succ, List.length_pos_iff_ne_nil]

private theorem card_fin_sub_one_eq {n : ℕ} (P : ∀ k : ℕ, k + 1 < n → Prop)
    [∀ k h, Decidable (P k h)] :
    #{i : Fin (n - 1) | P i.1 (by omega)} = #{j : Fin n | ∃ h : j.1 + 1 < n, P j.1 h} := by
  refine Finset.card_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨by omega, hi⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; rcases hj with ⟨_, hP⟩
  exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, Fin.ext rfl⟩

private theorem downRunAfter_mk_eq_zero {n : ℕ} (w : CatalanWord n) {k : ℕ} (hk : k + 1 < n) :
    downRunAfter w ⟨k, by omega⟩ = 0 ↔ w ⟨k, by omega⟩ < w ⟨k + 1, hk⟩ := by
  simp only [downRunAfter_def, hk, ↓reduceDIte]; have := w.step_le k hk; omega

private theorem downRunAfter_mk_eq_one {n : ℕ} (w : CatalanWord n) {k : ℕ} (hk : k + 1 < n) :
    downRunAfter w ⟨k, by omega⟩ = 1 ↔ w ⟨k, by omega⟩ = w ⟨k + 1, hk⟩ := by
  simp only [downRunAfter_def, hk, ↓reduceDIte]; have := w.step_le k hk
  have := w.one_le ⟨k + 1, hk⟩; omega

private theorem two_le_downRunAfter_mk {n : ℕ} (w : CatalanWord n) {k : ℕ} (hk : k + 1 < n) :
    2 ≤ downRunAfter w ⟨k, by omega⟩ ↔ w ⟨k + 1, hk⟩ < w ⟨k, by omega⟩ := by
  simp only [downRunAfter_def, hk, ↓reduceDIte]; omega

private theorem downRunAfter_mk_eq_two {n : ℕ} (w : CatalanWord n) {k : ℕ} (hk : k + 1 < n) :
    downRunAfter w ⟨k, by omega⟩ = 2 ↔ w ⟨k + 1, hk⟩ + 1 = w ⟨k, by omega⟩ := by
  simp only [downRunAfter_def, hk, ↓reduceDIte]; have := w.one_le ⟨k + 1, hk⟩; omega

private theorem replicate_DU_flatten_append_U :
    ∀ m : ℕ, (List.replicate (m + 1) [D, U]).flatten ++ [U] =
      D :: U :: chainTail (List.replicate m 1 ++ [0])
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc,
      replicate_DU_flatten_append_U k]; rfl

namespace CatalanWord

/-- Ascents of `w : CatalanWord n` equal occurrences of `uu` in `catalanWordEquivDyck n w`. -/
theorem ascents_eq_factorCount_UU {n : ℕ} (w : CatalanWord n) :
    w.ascents = factorCount [U, U] (catalanWordEquivDyck n w).1.toList := by
  rw [show ([U, U] : List DyckStep) = U :: chainTail [0] from rfl, factorCount_chainTail_cons_ofFn,
    ascents_def, card_fin_sub_one_eq (fun k hk ↦ w ⟨k, Nat.lt_of_succ_lt hk⟩ < w ⟨k + 1, hk⟩)]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_nil, zero_add]
  exact exists_congr fun h ↦ ⟨fun hlt ⟨t, ht⟩ ↦ by
      have : t = 0 := by omega
      subst t; exact ((downRunAfter_mk_eq_zero w h).mpr hlt).symm,
    fun hp ↦ (downRunAfter_mk_eq_zero w h).mp (by simpa using (hp ⟨0, Nat.zero_lt_one⟩).symm)⟩

/-- Levels of `w : CatalanWord n` equal occurrences of `udu` in `catalanWordEquivDyck n w`. -/
theorem levels_eq_factorCount_UDU {n : ℕ} (w : CatalanWord n) :
    w.levels = factorCount [U, D, U] (catalanWordEquivDyck n w).1.toList := by
  rw [show ([U, D, U] : List DyckStep) = U :: chainTail [1] from rfl,
    factorCount_chainTail_cons_ofFn, levels_def,
    card_fin_sub_one_eq (fun k hk ↦ w ⟨k, Nat.lt_of_succ_lt hk⟩ = w ⟨k + 1, hk⟩)]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_nil, zero_add]
  exact exists_congr fun h ↦ ⟨fun heq ⟨t, ht⟩ ↦ by
      have : t = 0 := by omega
      subst t; exact ((downRunAfter_mk_eq_one w h).mpr heq).symm,
    fun hp ↦ (downRunAfter_mk_eq_one w h).mp (by simpa using (hp ⟨0, Nat.zero_lt_one⟩).symm)⟩

/-- Descents of `w : CatalanWord n` equal occurrences of `ddu` in `catalanWordEquivDyck n w`. -/
theorem descents_eq_factorCount_DDU {n : ℕ} (w : CatalanWord n) :
    w.descents = factorCount [D, D, U] (catalanWordEquivDyck n w).1.toList := by
  rw [toList_catalanWordEquivDyck, catalanWordToSteps_eq_blocksToStepsW,
    factorCount_DDU_blocksToStepsW, descents_def,
    card_fin_sub_one_eq (fun k hk ↦ w ⟨k + 1, hk⟩ < w ⟨k, Nat.lt_of_succ_lt hk⟩)]
  have hlen : (List.ofFn (downRunAfter w)).length = n := List.length_ofFn
  refine Finset.card_bij (fun j _ ↦ Fin.cast hlen.symm j) ?_
    (fun _ _ _ _ h ↦ (Fin.cast_inj hlen.symm).mp h) ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast,
      List.getElem_ofFn, hlen] at hj ⊢
    rcases hj with ⟨h, hlt⟩; exact ⟨(two_le_downRunAfter_mk w h).mpr hlt, h⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn, hlen] at hj
    rcases hj with ⟨hle, h⟩
    exact ⟨Fin.cast hlen j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, (two_le_downRunAfter_mk w h).mp hle⟩, by simp⟩

/-- Symmetric `ℓ`-valleys (`1 ≤ ℓ`) in `w : CatalanWord n` equal occurrences of `ud (du)^ℓ u` in
`catalanWordEquivDyck n w`. -/
theorem symmetricLValleys_eq_factorCount {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w : CatalanWord n) :
    w.symmetricLValleys ℓ =
      factorCount ([U, D] ++ (List.replicate ℓ [D, U]).flatten ++ [U])
        (catalanWordEquivDyck n w).1.toList := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hpat : [U, D] ++ (List.replicate (m + 1) [D, U]).flatten ++ [U] =
      U :: chainTail (2 :: (List.replicate m 1 ++ [0])) := by
    rw [List.append_assoc, replicate_DU_flatten_append_U m, chainTail]; rfl
  rw [hpat, factorCount_chainTail_cons_ofFn, symmetricLValleys_def]; congr 1; ext i
  have hcs_len : (List.replicate m 1 ++ [0]).length = m + 1 := by simp
  have hget1 (t : ℕ) (htm : t < m) :
      (2 :: (List.replicate m 1 ++ [0]))[t + 1]'(by simp; omega) = 1 := by
    rw [List.getElem_cons_succ, List.getElem_append_left (by simp [htm]), List.getElem_replicate]
  have hgetM : (2 :: (List.replicate m 1 ++ [0]))[m + 1]'(by simp) = 0 := by simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_add_left]; constructor
  · rintro ⟨hlt, hmid, hend⟩; refine ⟨by omega, fun ⟨t, ht⟩ ↦ ?_⟩
    rw [hcs_len] at ht; cases t with
    | zero => exact ((downRunAfter_mk_eq_two w (k := i.1) (by omega)).mpr (hmid ⟨0, by omega⟩)).symm
    | succ t =>
      by_cases htm : t < m
      · rw [hget1 t htm]; symm
        refine (downRunAfter_mk_eq_one w (k := i.1 + (t + 1)) (by omega)).mpr ?_
        have ha := hmid ⟨t, by omega⟩; have hb := hmid ⟨t + 1, by omega⟩
        have e0 : w ⟨i.1 + (t + 1), by omega⟩ = w ⟨i.1 + 1 + t, by omega⟩ :=
          congrArg w (Fin.ext (by dsimp; omega))
        have e1 : w ⟨i.1 + (t + 1) + 1, by omega⟩ = w ⟨i.1 + 1 + (t + 1), by omega⟩ :=
          congrArg w (Fin.ext (by dsimp; omega))
        dsimp at ha hb; omega
      · have hteq : t = m := by omega
        subst hteq; rw [hgetM]; symm
        refine (downRunAfter_mk_eq_zero w (k := i.1 + (t + 1)) hlt).mpr ?_
        have ha := hmid ⟨t, by omega⟩
        have e0 : w ⟨i.1 + (t + 1), by omega⟩ = w ⟨i.1 + 1 + t, by omega⟩ :=
          congrArg w (Fin.ext (by dsimp; omega))
        dsimp at ha; omega
  · rintro ⟨hlt', hp⟩; have hlt : i.1 + (m + 1) + 1 < n := by omega
    have hmid : ∀ k : Fin (m + 1), w ⟨i.1 + 1 + k.1, by omega⟩ + 1 = w i := by
      rintro ⟨k, hk⟩; induction k with
      | zero =>
        exact (downRunAfter_mk_eq_two w (k := i.1) (by omega)).mp
          (by simpa [Fin.eta] using (hp ⟨0, by omega⟩).symm)
      | succ k ih =>
        have hprev := ih (by omega); have hpk := hp ⟨k + 1, by omega⟩
        rw [hget1 k (by omega)] at hpk
        have heq := (downRunAfter_mk_eq_one w (k := i.1 + (k + 1)) (by omega)).mp hpk.symm
        have e0 : w ⟨i.1 + (k + 1), by omega⟩ = w ⟨i.1 + 1 + k, by omega⟩ :=
          congrArg w (Fin.ext (by dsimp; omega))
        have e1 : w ⟨i.1 + (k + 1) + 1, by omega⟩ = w ⟨i.1 + 1 + (k + 1), by omega⟩ :=
          congrArg w (Fin.ext (by dsimp; omega))
        dsimp at hprev ⊢; omega
    refine ⟨hlt, hmid, ?_⟩; have hpm := hp ⟨m + 1, by omega⟩; rw [hgetM] at hpm
    have hlt_end := (downRunAfter_mk_eq_zero w (k := i.1 + (m + 1)) hlt).mp hpm.symm
    have hstep_end := w.step_le (i.1 + (m + 1)) hlt; have hm := hmid ⟨m, by omega⟩
    have e0 : w ⟨i.1 + (m + 1), by omega⟩ = w ⟨i.1 + 1 + m, by omega⟩ :=
      congrArg w (Fin.ext (by dsimp; omega))
    dsimp at hm; omega

/-- `1`-valleys of `w : CatalanWord n` equal the total occurrences of `u d^j u^2` (`2 ≤ j ≤ n`) in
`catalanWordEquivDyck n w`. -/
theorem oneValleys_eq_sum_factorCount {n : ℕ} (w : CatalanWord n) :
    w.lValleys 1 =
      ∑ j ∈ Finset.Icc 2 n,
        factorCount ([U] ++ List.replicate j D ++ [U, U])
          (catalanWordEquivDyck n w).1.toList := by
  have hterm (j : ℕ) :
      factorCount ([U] ++ List.replicate j D ++ [U, U]) (catalanWordEquivDyck n w).1.toList =
        #{i : Fin n | ∃ hi : i.1 + 2 < n,
          downRunAfter w i = j ∧ downRunAfter w ⟨i.1 + 1, by omega⟩ = 0} := by
    rw [show [U] ++ List.replicate j D ++ [U, U] = U :: chainTail [j, 0] by simp [chainTail],
      factorCount_chainTail_cons_ofFn]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_singleton]
    exact exists_congr fun _ ↦ ⟨fun hp ↦ ⟨by simpa [Fin.eta] using (hp ⟨0, by omega⟩).symm,
        by simpa using (hp ⟨1, by omega⟩).symm⟩, fun ⟨hj, h0⟩ ⟨t, ht⟩ ↦ by
        match t with | 0 => simpa [Fin.eta] using hj.symm | 1 => exact h0.symm⟩
  simp_rw [hterm, Finset.card_filter]; rw [Finset.sum_comm, lValleys_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hlt : i.1 + 2 < n
  · have hbound : downRunAfter w i ≤ n := by
      simp only [downRunAfter_def, show i.1 + 1 < n by omega, ↓reduceDIte]
      have := w.one_le ⟨i.1 + 1, by omega⟩; have := w.le_length i; omega
    have hsum : (∑ x ∈ Finset.Icc 2 n,
        if ∃ hi : i.1 + 2 < n, downRunAfter w i = x ∧
          downRunAfter w ⟨i.1 + 1, by omega⟩ = 0 then 1 else 0) =
        if 2 ≤ downRunAfter w i ∧ downRunAfter w ⟨i.1 + 1, by omega⟩ = 0 then 1 else 0 := by
      by_cases hc : 2 ≤ downRunAfter w i ∧ downRunAfter w ⟨i.1 + 1, by omega⟩ = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hc), Finset.sum_eq_single (downRunAfter w i)]
        · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hlt, rfl, hc.2⟩)
        · intro b _ hb; exact ite_eq_right_iff.mpr fun ⟨_, heq, _⟩ ↦ False.elim (hb heq.symm)
        · intro hmem; exact False.elim (hmem (Finset.mem_Icc.mpr ⟨hc.1, hbound⟩))
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hc h)]
        refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun ⟨_, heq, h0⟩ ↦
          False.elim (hc ⟨heq ▸ (Finset.mem_Icc.mp hb).1, h0⟩)
    rw [hsum]; have hiff1 := two_le_downRunAfter_mk w (k := i.1) (by omega)
    have hiff2 := downRunAfter_mk_eq_zero w (k := i.1 + 1) hlt
    have hstep2 := w.step_le (i.1 + 1) hlt; simp only [Fin.eta] at hiff1
    refine if_congr ⟨fun ⟨_, _, hgt, _, hlast⟩ ↦ ⟨hiff1.mpr hgt, hiff2.mpr (by omega)⟩,
      fun ⟨h2, h0⟩ ↦ ⟨le_rfl, hlt, hiff1.mp h2, fun ⟨k, hk⟩ ↦ ?_, ?_⟩⟩ rfl rfl
    · have : k = 0 := by omega
      subst k; rfl
    · have := hiff2.mp h0; omega
  · have hno : ¬ (1 ≤ 1 ∧ ∃ hi : i.1 + 1 + 1 < n, w ⟨i.1 + 1, by omega⟩ < w i ∧
        (∀ k : Fin 1, w ⟨i.1 + 1 + k.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩) ∧
        w ⟨i.1 + 1 + 1, hi⟩ = w ⟨i.1 + 1, by omega⟩ + 1) := fun ⟨_, hi, _⟩ ↦ hlt hi
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hno h)]; symm
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun ⟨hi, _⟩ ↦ False.elim (hlt hi)

/-- Symmetric `1`-peaks of `w : CatalanWord n` equal occurrences of `u^2 d^2 u` in
`catalanWordEquivDyck n w`. -/
theorem symmetricOnePeaks_eq_factorCount {n : ℕ} (w : CatalanWord n) :
    w.symmetricLPeaks 1 = factorCount [U, U, D, D, U] (catalanWordEquivDyck n w).1.toList := by
  rw [show ([U, U, D, D, U] : List DyckStep) = U :: chainTail [0, 2] from rfl,
    factorCount_chainTail_cons_ofFn, symmetricLPeaks_def]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_refl,
    List.length_singleton]
  refine exists_congr fun hlt ↦ ⟨fun ⟨hmid, hend⟩ ⟨t, ht⟩ ↦ ?_, fun hp ↦ ?_⟩
  · have h0 : w ⟨i.1 + 1, by omega⟩ = w i + 1 := by
      have := hmid ⟨0, Nat.zero_lt_one⟩; simpa using this
    rcases t with _ | t
    · exact ((downRunAfter_mk_eq_zero w (k := i.1) (by omega)).mpr
        (by simpa [Fin.eta] using Nat.lt_succ_self (w i) |>.trans_eq h0.symm)).symm
    · have : t = 0 := by omega
      subst t; exact ((downRunAfter_mk_eq_two w (k := i.1 + 1) hlt).mpr (by omega)).symm
  · have hp0 := (downRunAfter_mk_eq_zero w (k := i.1) (by omega)).mp
      (by simpa using (hp ⟨0, by omega⟩).symm)
    have hp1 := (downRunAfter_mk_eq_two w (k := i.1 + 1) hlt).mp
      (by simpa using (hp ⟨1, by omega⟩).symm)
    have hs := w.step_le i.1 (by omega); simp only [Fin.eta] at hp0 hs
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, by omega⟩
    have : k = 0 := by omega
    subst k; dsimp only; change w ⟨i.1 + 1, _⟩ = w i + 1; omega

end CatalanWord

private def nontermUUDDCount (l : List DyckStep) : ℕ :=
  #{i : Fin (l.length + 1) | [U, U, D, D] <+: l.drop i.1 ∧ U ∈ l.drop (i.1 + 4)}

private theorem nontermUUDDCount_cons (s : DyckStep) (l : List DyckStep) :
    nontermUUDDCount (s :: l) =
      (if [U, U, D, D] <+: s :: l ∧ U ∈ (s :: l).drop 4 then 1 else 0) + nontermUUDDCount l := by
  rw [nontermUUDDCount, nontermUUDDCount, Finset.card_filter, Finset.card_filter]
  change (∑ i : Fin (l.length + 1 + 1),
    if [U, U, D, D] <+: (s :: l).drop i.1 ∧ U ∈ (s :: l).drop (i.1 + 4) then (1 : ℕ) else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, List.drop_zero, Fin.val_succ, List.drop_succ_cons]

private theorem nontermUUDDCount_replicate_D (m : List DyckStep) (r : ℕ) :
    nontermUUDDCount (List.replicate r D ++ m) = nontermUUDDCount m := by
  induction r with | zero => rfl | succ _ ih =>
    rw [List.replicate_succ, List.cons_append, nontermUUDDCount_cons, ih]; simp

private theorem mem_U_blocksToStepsW_iff (rs : List ℕ) : U ∈ blocksToStepsW rs ↔ rs ≠ [] := by
  cases rs <;> simp [blocksToStepsW_nil, blocksToStepsW_cons]

private theorem nontermUUDDCount_blocksToStepsW (rs : List ℕ) :
    nontermUUDDCount (blocksToStepsW rs) =
      #{i : Fin rs.length | ∃ hi : i.1 + 2 < rs.length, rs[i.1] = 0 ∧ 2 ≤ rs[i.1 + 1]} := by
  induction rs with
  | nil =>
    rw [blocksToStepsW_nil, nontermUUDDCount, Finset.card_filter, Finset.card_filter]
    change (∑ i : Fin 1, if [U, U, D, D] <+: ([] : List DyckStep).drop i.1 ∧
      U ∈ ([] : List DyckStep).drop (i.1 + 4) then (1 : ℕ) else 0) = _
    rw [Fin.sum_univ_one]; simp
  | cons r rs ih =>
    rw [blocksToStepsW_cons, nontermUUDDCount_cons, nontermUUDDCount_replicate_D, ih]
    have hhead : ([U, U, D, D] <+: U :: (List.replicate r D ++ blocksToStepsW rs) ∧
        U ∈ (U :: (List.replicate r D ++ blocksToStepsW rs)).drop 4) ↔
        ∃ hlen : 2 < (r :: rs).length, r = 0 ∧ 2 ≤ (r :: rs)[1] := by
      cases r with | succ _ => simp [List.replicate_succ] | zero => cases rs with
        | nil => simp [blocksToStepsW_nil] | cons r₁ rs₁ => cases r₁ with
          | zero => cases rs₁ <;> simp [blocksToStepsW_cons, blocksToStepsW_nil]
          | succ r₁ => cases r₁ with
            | zero =>
              cases rs₁ <;> simp [blocksToStepsW_cons, blocksToStepsW_nil, List.replicate_succ]
            | succ r₁ =>
              simp only [List.replicate_zero, List.nil_append, blocksToStepsW_cons,
                List.replicate_succ, List.cons_append, List.cons_prefix_cons, List.nil_prefix,
                and_self, true_and, List.drop_succ_cons, List.drop_zero, List.mem_append,
                List.mem_replicate, reduceCtorEq, and_false, false_or, mem_U_blocksToStepsW_iff,
                List.getElem_cons_succ, List.getElem_cons_zero]
              exact ⟨fun hne ↦ by cases rs₁ <;> [exact absurd rfl hne; exact ⟨by simp, by omega⟩],
                fun ⟨hlen, _⟩ ↦ by cases rs₁ <;> [simp at hlen; exact List.cons_ne_nil _ _]⟩
    rw [if_congr hhead rfl rfl, Finset.card_filter, Finset.card_filter]
    change _ = ∑ i : Fin (rs.length + 1),
      if ∃ hi : i.1 + 2 < (r :: rs).length, (r :: rs)[i.1] = 0 ∧ 2 ≤ (r :: rs)[i.1 + 1]
      then 1 else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, zero_add, Fin.val_succ,
      List.getElem_cons_succ, List.length_cons]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ if_congr ?_ rfl rfl
    exact ⟨fun ⟨hi, h0, h2⟩ ↦ ⟨by omega, h0, by simpa [Nat.add_right_comm] using h2⟩,
      fun ⟨hi, h0, h2⟩ ↦ ⟨by omega, h0, by simpa [Nat.add_right_comm] using h2⟩⟩

/-- Total number of `1`-peaks across `CatalanWord n` equals the cardinality of non-terminal marked
`u^2 d^2` paths `{x : MarkedDyckPath n [U, U, D, D] // U ∈ x.right}`. -/
theorem onePeaks_eq_nonterminal_UUDD (n : ℕ) :
    ∑ w : CatalanWord n, w.lPeaks 1 =
      Fintype.card {x : MarkedDyckPath n [U, U, D, D] // U ∈ x.right} := by
  have hperWord (w : CatalanWord n) :
      w.lPeaks 1 = nontermUUDDCount (catalanWordEquivDyck n w).1.toList := by
    rw [toList_catalanWordEquivDyck, catalanWordToSteps_eq_blocksToStepsW,
      nontermUUDDCount_blocksToStepsW, CatalanWord.lPeaks_def]
    have hlen : (List.ofFn (downRunAfter w)).length = n := List.length_ofFn
    refine Finset.card_bij (fun i _ ↦ Fin.cast hlen.symm i) ?_
      (fun _ _ _ _ h ↦ (Fin.cast_inj hlen.symm).mp h) ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_refl, Fin.val_cast,
        List.getElem_ofFn, hlen] at hi ⊢
      rcases hi with ⟨hlt, hmid, hend⟩
      have h0 : w ⟨i.1 + 1, by omega⟩ = w i + 1 := by
        have := hmid ⟨0, Nat.zero_lt_one⟩; simpa using this
      exact ⟨hlt, (downRunAfter_mk_eq_zero w (k := i.1) (by omega)).mpr
          (by simpa [Fin.eta] using Nat.lt_succ_self (w i) |>.trans_eq h0.symm),
        (two_le_downRunAfter_mk w (k := i.1 + 1) hlt).mpr (by omega)⟩
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn,
        hlen] at hj
      rcases hj with ⟨hlt, h0, h2⟩
      have ha := (downRunAfter_mk_eq_zero w (k := j.1) (by omega)).mp h0
      have hb := (two_le_downRunAfter_mk w (k := j.1 + 1) hlt).mp h2
      have hs := w.step_le j.1 (by omega)
      have ecast : w (Fin.cast hlen j) = w ⟨j.1, by omega⟩ := congrArg w (Fin.ext rfl)
      have ecast2 : w ⟨(Fin.cast hlen j).1 + 1 + 1, hlt⟩ = w ⟨j.1 + 1 + 1, hlt⟩ := rfl
      refine ⟨Fin.cast hlen j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt,
        fun ⟨k, hk⟩ ↦ ?_, by rw [ecast2, ecast]; omega⟩, by simp⟩
      have : k = 0 := by omega
      subst k; simp only [Fin.val_cast, add_zero]; rw [ecast]; omega
  simp_rw [hperWord]
  rw [Equiv.sum_comp (catalanWordEquivDyck n)
    (fun p : {p : DyckWord // p.semilength = n} ↦ nontermUUDDCount p.1.toList)]
  let e₁ : {x : MarkedDyckPath n [U, U, D, D] // U ∈ x.right} ≃
      {s : Σ p : {p : DyckWord // p.semilength = n},
        {i : Fin (p.1.toList.length + 1) // [U, U, D, D] <+: p.1.toList.drop i.1} //
        U ∈ s.1.1.toList.drop (s.2.1.1 + 4)} :=
    (markedDyckPathEquivSigma n [U, U, D, D]).subtypeEquiv fun x ↦ by
      have hr : x.right = x.toDyckWord.1.toList.drop
          (((markedDyckPathEquivSigma n [U, U, D, D] x).2.1 : ℕ) + 4) :=
        (congrArg MarkedDyckPath.right ((markedDyckPathEquivSigma n [U, U, D, D]).left_inv x)).symm
      exact ⟨fun hx ↦ hr ▸ hx, fun hx ↦ hr.symm ▸ hx⟩
  let e₂ : {s : Σ p : {p : DyckWord // p.semilength = n},
        {i : Fin (p.1.toList.length + 1) // [U, U, D, D] <+: p.1.toList.drop i.1} //
        U ∈ s.1.1.toList.drop (s.2.1.1 + 4)} ≃
      Σ p : {p : DyckWord // p.semilength = n},
        {i : Fin (p.1.toList.length + 1) //
          [U, U, D, D] <+: p.1.toList.drop i.1 ∧ U ∈ p.1.toList.drop (i.1 + 4)} :=
    ⟨fun ⟨⟨p, ⟨i, hi⟩⟩, hU⟩ ↦ ⟨p, ⟨i, hi, hU⟩⟩, fun ⟨p, ⟨i, hi, hU⟩⟩ ↦ ⟨⟨p, ⟨i, hi⟩⟩, hU⟩,
      fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl⟩
  rw [Fintype.card_congr (e₁.trans e₂), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun p _ ↦ (Fintype.card_subtype _).symm

end Papers.arxiv_2512_07008
