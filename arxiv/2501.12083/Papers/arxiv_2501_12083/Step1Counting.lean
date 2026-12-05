module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Sherry H. F. Yan, "Further
   results on $r$-Euler-Mahonian statistics", arXiv:2501.12083,
   https://arxiv.org/abs/2501.12083v1, DOI: https://doi.org/10.1016/j.aam.2025.102882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.EulerMahonian.LiuDenert

/-!
# Common Step-1 Value Shift and Non-Excedance Counting Lemma for `arxiv-2501.12083`

This module defines the common Step-1 cyclic value shift `shiftAddLevelCycle` /
`shiftAddLevelVal` on `π.gGapLevelExcl g (g + ℓ)` (together with `minAddLevelLetter`) and
proves the two non-excedance counting identities (`card_nexc_gt_lt_eq_zero`,
`card_nexc_lt_gt_eq_add`) alongside a genuine-carrier counterexample to the unguarded statement
without the level bound `ℓ ≤ (τ k).val + 2`.

## Main declarations

* `shiftAddLevelCycle`, `shiftAddLevelVal`, `minAddLevelLetter`,
  `shiftAddLevelVal_of_not_excp`, `castSucc_lt_shiftAddLevelCycle_of_mem`,
  `shiftAddLevelCycle_strictMonoOn_excl`, `minAddLevelLetter_eq_last_of_empty`,
  `minAddLevelLetter_eq_min'`, `add_le_minAddLevelLetter_val_succ`,
  `shiftAddLevelVal_ne_minAddLevelLetter`, `shiftAddLevelVal_injective`,
  `minAddLevelLetter_lt_shiftAddLevelCycle_of_mem`: Step-1 cyclic shift API.
* `card_nexc_gt_lt_eq_zero`, `card_nexc_lt_gt_eq_add`: sharp repaired non-excedance counting
  identities.
* `exists_counterexample_nexc_count_without_level_bound`: genuine-carrier counterexample on
  `Perm (Fin 5)` without `ℓ ≤ (τ k).val + 2`.

## Source correspondence

- `main.tex` (`arXiv:2501.12083v1`):
  - L514, L704, L913, L1571: common Step-1 cyclic shift on $g\mathrm{Excl}_{g+\ell}(\pi)$.
  - L980--1010: non-excedance
    counting lemma.

## Formalization Notes

In `main.tex` L980--1010, the proof asserts that any letter $y > x$
occurring at position $z < x - (g - 1)$ is a $g$-gap $\ell$-level excedance letter because
$y > z + (g - 1)$. That deduction also requires $y \ge \ell$, i.e., $x + 1 \ge \ell$ in
1-indexed coordinates (`ℓ ≤ (τ k).val + 2` in 0-indexed coordinates). Without this level bound,
the conclusion fails on $\mathfrak{S}_5$ with $g = 1, \ell = 4, \tau = 32145, k = 2, x = 2$,
as verified in `exists_counterexample_nexc_count_without_level_bound`. At every application
of the lemma in the paper, $x + 1 \ge \ell$ holds, so the rest of the paper is unaffected.
-/

public section

open Equiv

namespace Papers.arxiv_2501_12083

/-! ### Section 1: Common Step-1 Shift on `gGapLevelExcl g (g + ℓ)` -/

section Step1Shift

variable {m : ℕ}

/-- The Step-1 cyclic value-shift permutation on `Fin (m + 1)` shifting
`e_t ↦ e_{t+1} ↦ ... ↦ e_s ↦ Fin.last m ↦ e_t` for `gGapLevelExcl g (g + ℓ)`. -/
def shiftAddLevelCycle (π : Perm (Fin m)) (g ℓ : ℕ) : Perm (Fin (m + 1)) :=
  (π.gapLevelLiuCycleList g (g + ℓ) 0).formPerm

/-- Definitional expansion of `shiftAddLevelCycle`. -/
theorem shiftAddLevelCycle_def (π : Perm (Fin m)) (g ℓ : ℕ) :
    shiftAddLevelCycle π g ℓ = (π.gapLevelLiuCycleList g (g + ℓ) 0).formPerm := by rfl

/-- The Step-1 shifted letter $\sigma_i \in \mathrm{Fin}(m+1)$ at position `i : Fin m`. -/
def shiftAddLevelVal (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) : Fin (m + 1) :=
  shiftAddLevelCycle π g ℓ (π i).castSucc

/-- Definitional expansion of `shiftAddLevelVal`. -/
theorem shiftAddLevelVal_def (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    shiftAddLevelVal π g ℓ i = shiftAddLevelCycle π g ℓ (π i).castSucc := by rfl

/-- The minimum $(g, g + \ell)$-excedance letter $e_t$ (or `Fin.last m` when
`π.gGapLevelExcl g (g + ℓ) = ∅`), equal to `shiftAddLevelCycle π g ℓ (Fin.last m)`. -/
def minAddLevelLetter (π : Perm (Fin m)) (g ℓ : ℕ) : Fin (m + 1) :=
  shiftAddLevelCycle π g ℓ (Fin.last m)

/-- Definitional expansion of `minAddLevelLetter`. -/
theorem minAddLevelLetter_def (π : Perm (Fin m)) (g ℓ : ℕ) :
    minAddLevelLetter π g ℓ = shiftAddLevelCycle π g ℓ (Fin.last m) := by rfl

private lemma mem_gapLevelLiuTail_zero_iff (π : Perm (Fin m)) (g ℓ : ℕ) (v : Fin m) :
    v ∈ π.gapLevelLiuTail g (g + ℓ) 0 ↔ v ∈ π.gGapLevelExcl g (g + ℓ) := by
  rw [Perm.mem_gapLevelLiuTail_iff]; simp

/-- `shiftAddLevelCycle` fixes `v.castSucc` whenever `v ∉ π.gGapLevelExcl g (g + ℓ)`. -/
theorem shiftAddLevelCycle_apply_of_notMem (π : Perm (Fin m)) (g ℓ : ℕ) {v : Fin m}
    (hv : v ∉ π.gGapLevelExcl g (g + ℓ)) :
    shiftAddLevelCycle π g ℓ v.castSucc = v.castSucc := by
  rw [shiftAddLevelCycle_def]
  exact Perm.formPerm_gapLevelLiuCycleList_notMem π g (g + ℓ) 0
    fun hm ↦ hv ((mem_gapLevelLiuTail_zero_iff π g ℓ v).mp hm)

/-- `shiftAddLevelVal` fixes every entry `π i` with
`i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ)`. -/
theorem shiftAddLevelVal_of_not_excp (π : Perm (Fin m)) (g ℓ : ℕ) {i : Fin m}
    (hi : i ∉ π.gGapLevelExcedanceLetterPos g (g + ℓ)) :
    shiftAddLevelVal π g ℓ i = (π i).castSucc := by
  rw [shiftAddLevelVal_def]
  refine shiftAddLevelCycle_apply_of_notMem π g ℓ fun hm ↦ ?_
  rcases (Perm.mem_gGapLevelExcl_iff π g (g + ℓ) (π i)).mp hm with ⟨j, hj, hji⟩
  exact hi (π.injective hji ▸ hj)

/-- On any `v ∈ π.gGapLevelExcl g (g + ℓ)`, `shiftAddLevelCycle` strictly increases
`v.castSucc`. -/
theorem castSucc_lt_shiftAddLevelCycle_of_mem (π : Perm (Fin m)) (g ℓ : ℕ) {v : Fin m}
    (hv : v ∈ π.gGapLevelExcl g (g + ℓ)) :
    v.castSucc < shiftAddLevelCycle π g ℓ v.castSucc := by
  rw [shiftAddLevelCycle_def]
  exact Perm.formPerm_gapLevelLiuCycleList_mem_gt π g (g + ℓ) 0
    ((mem_gapLevelLiuTail_zero_iff π g ℓ v).mpr hv)

/-- `shiftAddLevelCycle` is strictly increasing on `π.gGapLevelExcl g ℓ` (hence also on
`π.gGapLevelExcl g (g + ℓ)`). -/
theorem shiftAddLevelCycle_strictMonoOn_excl (π : Perm (Fin m)) (g ℓ : ℕ) :
    ∀ a ∈ π.gGapLevelExcl g ℓ, ∀ b ∈ π.gGapLevelExcl g ℓ, a < b →
      shiftAddLevelCycle π g ℓ a.castSucc < shiftAddLevelCycle π g ℓ b.castSucc := by
  intro a ha b hb hab
  by_cases hbt : b ∈ π.gGapLevelExcl g (g + ℓ)
  · by_cases hat : a ∈ π.gGapLevelExcl g (g + ℓ)
    · rw [shiftAddLevelCycle_def]
      exact Perm.formPerm_gapLevelLiuCycleList_strictMonoOn π g (g + ℓ) 0 a hat b hbt hab
    · rw [shiftAddLevelCycle_apply_of_notMem π g ℓ hat]
      exact lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hab)
        (castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hbt)
  · have hat : a ∉ π.gGapLevelExcl g (g + ℓ) := fun hm ↦ by
      rw [Perm.mem_gGapLevelExcl_iff_symm] at hm hbt
      exact hbt ⟨((Perm.mem_gGapLevelExcl_iff_symm π g ℓ b).mp hb).1,
        le_trans hm.2 (by have : a.val < b.val := hab; omega)⟩
    rw [shiftAddLevelCycle_apply_of_notMem π g ℓ hat,
      shiftAddLevelCycle_apply_of_notMem π g ℓ hbt, Fin.castSucc_lt_castSucc_iff]
    exact hab

/-- `minAddLevelLetter` equals `Fin.last m` when `π.gGapLevelExcl g (g + ℓ) = ∅`. -/
theorem minAddLevelLetter_eq_last_of_empty (π : Perm (Fin m)) {g ℓ : ℕ}
    (h : π.gGapLevelExcl g (g + ℓ) = ∅) :
    minAddLevelLetter π g ℓ = Fin.last m := by
  rw [minAddLevelLetter_def, shiftAddLevelCycle_def, Perm.formPerm_gapLevelLiuCycleList_last]
  have hnil : π.gapLevelLiuTail g (g + ℓ) 0 = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    have := (mem_gapLevelLiuTail_zero_iff π g ℓ v).mp hv
    simp [h] at this
  simp [hnil]

/-- When `π.gGapLevelExcl g (g + ℓ)` is nonempty, `minAddLevelLetter` equals its minimum cast
to `Fin (m + 1)`. -/
theorem minAddLevelLetter_eq_min' (π : Perm (Fin m)) {g ℓ : ℕ}
    (hne : (π.gGapLevelExcl g (g + ℓ)).Nonempty) :
    minAddLevelLetter π g ℓ = ((π.gGapLevelExcl g (g + ℓ)).min' hne).castSucc := by
  rw [minAddLevelLetter_def, shiftAddLevelCycle_def, Perm.formPerm_gapLevelLiuCycleList_last]
  have hneL : π.gapLevelLiuTail g (g + ℓ) 0 ≠ [] := by
    rcases hne with ⟨v, hv⟩
    exact List.ne_nil_of_mem ((mem_gapLevelLiuTail_zero_iff π g ℓ v).mpr hv)
  have hhead : (π.gapLevelLiuTail g (g + ℓ) 0).head hneL =
      (π.gGapLevelExcl g (g + ℓ)).min' hne := by
    apply le_antisymm
    · obtain ⟨k, _, hkeq⟩ := List.getElem_of_mem
        ((mem_gapLevelLiuTail_zero_iff π g ℓ _).mpr (Finset.min'_mem _ hne))
      rw [List.head_eq_getElem_zero hneL]
      exact ((π.sortedLT_gapLevelLiuTail g (g + ℓ) 0).strictMono_get.monotone
        (Fin.le_def.mpr (Nat.zero_le k))).trans_eq hkeq
    · exact Finset.min'_le _ _ ((mem_gapLevelLiuTail_zero_iff π g ℓ _).mp (List.head_mem hneL))
  split_ifs with hnil
  · exact absurd hnil hneL
  · rw [hhead]

/-- `g + ℓ ≤ (minAddLevelLetter π g ℓ).val + 1` whenever `g + ℓ ≤ m + 1`. -/
theorem add_le_minAddLevelLetter_val_succ (π : Perm (Fin m)) {g ℓ : ℕ} (hn : g + ℓ ≤ m + 1) :
    g + ℓ ≤ (minAddLevelLetter π g ℓ).val + 1 := by
  by_cases hne : (π.gGapLevelExcl g (g + ℓ)).Nonempty
  · rw [minAddLevelLetter_eq_min' π hne]
    have := (Perm.mem_gGapLevelExcl_iff_symm π g (g + ℓ) _).mp (Finset.min'_mem _ hne)
    simpa only [Fin.val_castSucc] using this.2
  · rw [minAddLevelLetter_eq_last_of_empty π (Finset.not_nonempty_iff_eq_empty.mp hne),
      Fin.val_last]
    omega

/-- Every shifted value `shiftAddLevelVal π g ℓ i` is distinct from `minAddLevelLetter π g ℓ`. -/
theorem shiftAddLevelVal_ne_minAddLevelLetter (π : Perm (Fin m)) (g ℓ : ℕ) (i : Fin m) :
    shiftAddLevelVal π g ℓ i ≠ minAddLevelLetter π g ℓ := by
  rw [shiftAddLevelVal_def, minAddLevelLetter_def]; intro h
  exact Fin.castSucc_ne_last (π i) ((shiftAddLevelCycle π g ℓ).injective h)

/-- `shiftAddLevelVal π g ℓ` is injective on `Fin m`. -/
theorem shiftAddLevelVal_injective (π : Perm (Fin m)) (g ℓ : ℕ) :
    Function.Injective (shiftAddLevelVal π g ℓ) := fun _ _ h ↦
  π.injective (Fin.castSucc_inj.mp ((shiftAddLevelCycle π g ℓ).injective h))

/-- Every `v ∈ π.gGapLevelExcl g (g + ℓ)` satisfies
`minAddLevelLetter π g ℓ < shiftAddLevelCycle π g ℓ v.castSucc`. -/
theorem minAddLevelLetter_lt_shiftAddLevelCycle_of_mem (π : Perm (Fin m)) (g ℓ : ℕ) {v : Fin m}
    (hv : v ∈ π.gGapLevelExcl g (g + ℓ)) :
    minAddLevelLetter π g ℓ < shiftAddLevelCycle π g ℓ v.castSucc := by
  have hne : (π.gGapLevelExcl g (g + ℓ)).Nonempty := ⟨v, hv⟩
  rw [minAddLevelLetter_eq_min' π hne]
  exact lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr (Finset.min'_le _ v hv))
    (castSucc_lt_shiftAddLevelCycle_of_mem π g ℓ hv)

end Step1Shift

/-! ### Section 2: Non-Excedance Counting Lemma and Counterexample -/

section NexcCounting

/-- First non-excedance counting identity: under the hypotheses of the counting lemma together
with the sharp level bound `ℓ ≤ (τ k).val + 2`, no non-`g`-gap-`ℓ`-level excedance letter
strictly greater than `τ k` occurs to the left of `k`. -/
theorem card_nexc_gt_lt_eq_zero {n g ℓ : ℕ} (τ : Perm (Fin n)) (k : Fin n)
    (hx_ge : g ≤ (τ k).val + 1)
    (hlevel : ℓ ≤ (τ k).val + 2)
    (hinterval : ∀ i : Fin n, (τ k).val + 1 - g ≤ i.val → i.val < k.val →
      i ∈ τ.gGapLevelExcedanceLetterPos g ℓ) :
    (Finset.univ.filter fun i : Fin n ↦
      τ k < τ i ∧ i ∉ τ.gGapLevelExcedanceLetterPos g ℓ ∧ i < k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; simp only [not_and]; intro hgt hnot hlt
  have hilt : i.val < (τ k).val + 1 - g := by
    by_contra hge; exact hnot (hinterval i (Nat.le_of_not_lt hge) hlt)
  have hmem : i ∈ τ.gGapLevelExcedanceLetterPos g ℓ := by
    rw [Perm.mem_gGapLevelExcedanceLetterPos_iff]
    have hgt' : (τ k).val < (τ i).val := hgt
    omega
  exact hnot hmem

/-- Second non-excedance counting identity: under the hypotheses of the counting lemma together
with the sharp level bound `ℓ ≤ (τ k).val + 2`, the number of non-`g`-gap-`ℓ`-level excedance
letters strictly less than `τ k` to the right of `k` equals `p + (g - 1)`, where `p` counts
`g`-gap `ℓ`-level excedance letters greater than `τ k` strictly to the left of
`(τ k).val + 1 - g`. -/
theorem card_nexc_lt_gt_eq_add {n g ℓ : ℕ} (hg : 1 ≤ g) (τ : Perm (Fin n)) (k : Fin n)
    (hx_ge : g ≤ (τ k).val + 1)
    (hkx : k.val ≤ (τ k).val)
    (hx_le : (τ k).val ≤ k.val + (g - 1))
    (hlevel : ℓ ≤ (τ k).val + 2)
    (hinterval : ∀ i : Fin n, (τ k).val + 1 - g ≤ i.val → i.val < k.val →
      i ∈ τ.gGapLevelExcedanceLetterPos g ℓ) :
    (Finset.univ.filter fun i : Fin n ↦
      τ i < τ k ∧ i ∉ τ.gGapLevelExcedanceLetterPos g ℓ ∧ k < i).card =
    (Finset.univ.filter fun i : Fin n ↦
      i.val < (τ k).val + 1 - g ∧
        i ∈ τ.gGapLevelExcedanceLetterPos g ℓ ∧ τ k < τ i).card + (g - 1) := by
  have h1 := card_nexc_gt_lt_eq_zero τ k hx_ge hlevel hinterval
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
  have hint_gt : ∀ i : Fin n, (τ k).val + 1 - g ≤ i.val → i.val < k.val → τ k < τ i := by
    intro i hi1 hi2
    have hm := (Perm.mem_gGapLevelExcedanceLetterPos_iff τ g ℓ i).mp (hinterval i hi1 hi2)
    have hne : τ i ≠ τ k := fun heq ↦ ne_of_lt hi2 (congrArg Fin.val (τ.injective heq))
    exact lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hne.symm
  have hcard_gt_lt :
      (Finset.univ.filter fun i : Fin n ↦ τ k < τ i ∧ i < k).card =
        (Finset.univ.filter fun i : Fin n ↦
          i.val < (τ k).val + 1 - g ∧ i ∈ τ.gGapLevelExcedanceLetterPos g ℓ ∧ τ k < τ i).card +
          (k.val - ((τ k).val + 1 - g)) := by
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      i.val < (τ k).val + 1 - g ∧ i ∈ τ.gGapLevelExcedanceLetterPos g ℓ ∧ τ k < τ i
    let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      (τ k).val + 1 - g ≤ i.val ∧ i.val < k.val
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
      have := (Finset.mem_filter.mp hiA).2.1; have := (Finset.mem_filter.mp hiB).2.1; omega
    have hunion : (Finset.univ.filter fun i : Fin n ↦ τ k < τ i ∧ i < k) = A ∪ B := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, A, B]
      constructor
      · rintro ⟨hgt, hlt⟩
        by_cases hi : i.val < (τ k).val + 1 - g
        · refine Or.inl ⟨hi, ?_, hgt⟩
          by_contra hnot; exact h1 (Finset.mem_univ i) ⟨hgt, hnot, hlt⟩
        · exact Or.inr ⟨Nat.le_of_not_lt hi, hlt⟩
      · rintro (⟨hi, _, hgt⟩ | ⟨hi1, hi2⟩)
        · exact ⟨hgt, Fin.lt_def.mpr (by omega)⟩
        · exact ⟨hint_gt i hi1 hi2, hi2⟩
    have hBcard : B.card = k.val - ((τ k).val + 1 - g) :=
      (Finset.card_bij
        (fun i hi ↦ (⟨i.val - ((τ k).val + 1 - g), by
          have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (k.val - ((τ k).val + 1 - g))))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
        (fun b _ ↦ ⟨⟨b.val + ((τ k).val + 1 - g), by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)).trans (by simp)
    rw [hunion, Finset.card_union_of_disjoint hd, hBcard]
  have hLHS_eq :
      (Finset.univ.filter fun i : Fin n ↦
        τ i < τ k ∧ i ∉ τ.gGapLevelExcedanceLetterPos g ℓ ∧ k < i).card =
        (Finset.univ.filter fun i : Fin n ↦ τ i < τ k ∧ k < i).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, fun hm ↦ ?_, h3⟩⟩
    have := (Perm.mem_gGapLevelExcedanceLetterPos_iff τ g ℓ i).mp hm
    have : (τ i).val < (τ k).val := h1; have : k.val < i.val := h3; omega
  have hsum_val :
      (Finset.univ.filter fun i : Fin n ↦ τ i < τ k ∧ i < k).card +
        (Finset.univ.filter fun i : Fin n ↦ τ i < τ k ∧ k < i).card = (τ k).val := by
    have hd : Disjoint (Finset.univ.filter fun i : Fin n ↦ τ i < τ k ∧ i < k)
        (Finset.univ.filter fun i : Fin n ↦ τ i < τ k ∧ k < i) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        lt_asymm (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
    rw [← Finset.card_union_of_disjoint hd]
    have hun : (Finset.univ.filter fun i : Fin n ↦ τ i < τ k ∧ i < k) ∪
        (Finset.univ.filter fun i : Fin n ↦ τ i < τ k ∧ k < i) =
        Finset.univ.filter fun i : Fin n ↦ τ i < τ k := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
      rcases lt_trichotomy i k with hlt | rfl | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact absurd h (lt_irrefl _)
      · exact Or.inr ⟨h, hgt⟩
    rw [hun]
    refine (Finset.card_bij
      (fun i hi ↦ (⟨(τ i).val, (Finset.mem_filter.mp hi).2⟩ : Fin (τ k).val))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ τ.injective (Fin.ext (by have := congrArg Fin.val h; exact this)))
      (fun b _ ↦ ⟨τ.symm ⟨b.val, lt_trans b.isLt (τ k).isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simp)⟩,
        Fin.ext (by simp)⟩)).trans (by simp)
  have hsum_pos :
      (Finset.univ.filter fun i : Fin n ↦ τ i < τ k ∧ i < k).card +
        (Finset.univ.filter fun i : Fin n ↦ τ k < τ i ∧ i < k).card = k.val := by
    have hd : Disjoint (Finset.univ.filter fun i : Fin n ↦ τ i < τ k ∧ i < k)
        (Finset.univ.filter fun i : Fin n ↦ τ k < τ i ∧ i < k) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        lt_asymm (Finset.mem_filter.mp hi1).2.1 (Finset.mem_filter.mp hi2).2.1
    rw [← Finset.card_union_of_disjoint hd]
    have hun : (Finset.univ.filter fun i : Fin n ↦ τ i < τ k ∧ i < k) ∪
        (Finset.univ.filter fun i : Fin n ↦ τ k < τ i ∧ i < k) =
        Finset.univ.filter fun i : Fin n ↦ i < k := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim And.right And.right, fun h ↦ ?_⟩
      rcases lt_trichotomy (τ i) (τ k) with hlt | heq | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact absurd (τ.injective heq) (ne_of_lt h)
      · exact Or.inr ⟨hgt, h⟩
    rw [hun]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ i < k).card =
        (Finset.univ : Finset (Fin k.val)).card :=
      Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k.val))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k.val → ℕ) h))
        (fun b _ ↦ ⟨⟨b.val, lt_trans b.isLt k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr b.isLt⟩,
          Fin.ext rfl⟩)
    simpa using hcard
  rw [hLHS_eq]; omega

/-- Genuine-carrier counterexample to the unguarded statement of the non-excedance counting lemma
without the level bound `ℓ ≤ (τ k).val + 2`: on `Perm (Fin 5)` with `g = 1, ℓ = 4`,
`τ = 32145` (swapping `0` and `2`), and `k = 1` (`τ k = 1`), all literal hypotheses hold
(`g = 1`, `ℓ = 4`, `g + ℓ ≤ 5`, `g ≤ (τ k).val + 1`, `k.val ≤ (τ k).val ≤ k.val + (g - 1)`,
and the interval condition is vacuous), yet the first count equals `1 ≠ 0` and the second count
equals `1 ≠ 0 + 0`. -/
theorem exists_counterexample_nexc_count_without_level_bound :
    ∃ (n g ℓ : ℕ) (τ : Perm (Fin n)) (k : Fin n),
      1 ≤ g ∧ 1 ≤ ℓ ∧ g + ℓ ≤ n ∧
      g ≤ (τ k).val + 1 ∧ k.val ≤ (τ k).val ∧ (τ k).val ≤ k.val + (g - 1) ∧
      (∀ i : Fin n, (τ k).val + 1 - g ≤ i.val → i.val < k.val →
        i ∈ τ.gGapLevelExcedanceLetterPos g ℓ) ∧
      (Finset.univ.filter fun i : Fin n ↦
        τ k < τ i ∧ i ∉ τ.gGapLevelExcedanceLetterPos g ℓ ∧ i < k).card ≠ 0 ∧
      (Finset.univ.filter fun i : Fin n ↦
        τ i < τ k ∧ i ∉ τ.gGapLevelExcedanceLetterPos g ℓ ∧ k < i).card ≠
        (Finset.univ.filter fun i : Fin n ↦
          i.val < (τ k).val + 1 - g ∧
            i ∈ τ.gGapLevelExcedanceLetterPos g ℓ ∧ τ k < τ i).card + (g - 1) := by
  refine ⟨5, 1, 4, Equiv.swap (0 : Fin 5) (2 : Fin 5), (1 : Fin 5), ?_⟩
  decide

end NexcCounting

end Papers.arxiv_2501_12083
