module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Bartłomiej Pawlik,
   Andrzej Ruciński, "Shuffle squares and ordered nest-free graphs", arXiv:2503.22043,
   https://arxiv.org/abs/2503.22043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2503_22043.GraphicCharacterization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate

/-!
# Three Easy Pieces: Shuffle Squares with Few Runs

This module formalizes Section 3.1 ("Words with few runs") of
`Shuffle_Squares_final.tex` under standard Lean axioms, proving the
characterizations of shuffle squares with at most three runs, four runs, and five runs, together
with the run-preserving cyclic rotation theorem for four-run even binary words and concrete
benchmarks. Section 3.2 ("Words with separated ones") is formalized in the companion modules
`Papers/arxiv-2503.22043/WordsWithSeparatedOnes.lean` and
`Papers/arxiv-2503.22043/SeparatedOnesCorollaries.lean`.

## Main declarations

- `isShuffleSquare_iff_isDullWord_of_length_runs_le_three`, `isShuffleSquare_three_runs_iff`:
  every word with at most three runs is a shuffle square if and only if it is dull.
- `isShuffleSquare_four_runs_general_iff`, `isShuffleSquare_four_runs_iff`,
  `exists_perfectTwins_four_runs_subword`, `exists_runRotation_isShuffleSquare_four_runs`:
  characterization of four-run binary shuffle squares
  $\mathtt{1}^a\mathtt{0}^b\mathtt{1}^c\mathtt{0}^d$, explicit twin subword shape, and existence of
  a run-preserving cyclic rotation that is a shuffle square.
- `not_isShuffleSquare_7_6_9_8`, `isShuffleSquare_8_7_6_9`,
  `isShuffleSquare_four_runs_all_even_witness`: four-run benchmark and hypothesis-sharpness
  examples.
- `isShuffleSquare_five_runs_general_iff`, `isShuffleSquare_five_runs_iff`,
  `isShuffleSquare_five_runs_all_even_witness`: characterization of five-run binary shuffle squares
  $\mathtt{1}^a\mathtt{0}^b\mathtt{1}^c\mathtt{0}^d\mathtt{1}^e$ and sharpness witness.

## Source correspondence

- `Shuffle_Squares_final.tex`:
  - Section 3.1, lines 645–667 (up to three runs, Fig. 8):
    `isShuffleSquare_iff_isDullWord_of_length_runs_le_three`, `isShuffleSquare_three_runs_iff`.
  - Section 3.1, lines 671–715 (Proposition 2 `\label{abcd}`, Fig. 9, Remark 1 `\label{cyclic}`):
    `isShuffleSquare_four_runs_general_iff`, `isShuffleSquare_four_runs_iff`,
    `exists_perfectTwins_four_runs_subword`, `exists_runRotation_isShuffleSquare_four_runs`,
    `not_isShuffleSquare_7_6_9_8`, `isShuffleSquare_8_7_6_9`,
    `isShuffleSquare_four_runs_all_even_witness`.
  - Section 3.1, lines 719–803 (Proposition 3 `\label{abcde}`, Fig. 10):
    `isShuffleSquare_five_runs_general_iff`, `isShuffleSquare_five_runs_iff`,
    `isShuffleSquare_five_runs_all_even_witness`.

## Formalization notes

Section 3.1 is formalized directly; see `Papers/arxiv_2503_22043/SeparatedOnesCorollaries.lean` and
`README.md#formalization-notes` for Section 3.2, Corollary 1.
-/

public section

open scoped Graph Sym2

namespace Papers.arxiv_2503_22043

open Combinatorics

/-! ### Helper lemmas on `wordPow`, `subword`, block decompositions, and `Fin` sums -/

/-- Repeating a singleton word `[x]` $n$ times via `wordPow` yields `List.replicate n x`. -/
theorem wordPow_singleton {α : Type*} (x : α) (n : ℕ) :
    wordPow [x] n = List.replicate n x := by
  induction n with
  | zero => simp
  | succ k ih => rw [wordPow_succ, ih, List.replicate_succ, List.singleton_append]

private def leftSlice {α : Type*} (u v : List α) (S : Finset (Fin (u ++ v).length)) :
    Finset (Fin u.length) :=
  Finset.univ.filter fun i ↦ (⟨i.1, by simp; omega⟩ : Fin (u ++ v).length) ∈ S

private def rightSlice {α : Type*} (u v : List α) (S : Finset (Fin (u ++ v).length)) :
    Finset (Fin v.length) :=
  Finset.univ.filter fun i ↦ (⟨u.length + i.1, by simp⟩ : Fin (u ++ v).length) ∈ S

private theorem mem_leftSlice {α : Type*} {u v : List α} {S : Finset (Fin (u ++ v).length)}
    {i : Fin u.length} :
    i ∈ leftSlice u v S ↔ (⟨i.1, by simp; omega⟩ : Fin (u ++ v).length) ∈ S := by
  simp [leftSlice]

private theorem mem_rightSlice {α : Type*} {u v : List α} {S : Finset (Fin (u ++ v).length)}
    {i : Fin v.length} :
    i ∈ rightSlice u v S ↔ (⟨u.length + i.1, by simp⟩ : Fin (u ++ v).length) ∈ S := by
  simp [rightSlice]

private theorem subword_append_split {α : Type*} (u v : List α)
    (S : Finset (Fin (u ++ v).length)) :
    subword (u ++ v) S = subword u (leftSlice u v S) ++ subword v (rightSlice u v S) := by
  rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange,
    subword_eq_map_filter_finRange]
  let eL : Fin u.length ↪ Fin (u ++ v).length :=
    ⟨fun i ↦ ⟨i.1, by simp; omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eR : Fin v.length ↪ Fin (u ++ v).length :=
    ⟨fun i ↦ ⟨u.length + i.1, by simp⟩,
      fun _ _ h ↦ Fin.ext (by have hv : u.length + _ = u.length + _ := congrArg Fin.val h; omega)⟩
  have hfr : List.finRange (u ++ v).length =
      (List.finRange u.length).map eL ++ (List.finRange v.length).map eR := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    rw [List.getElem_finRange]
    by_cases hku : k < u.length
    · rw [List.getElem_append_left (by simp [hku])]
      ext
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
    · rw [List.getElem_append_right (by simp; omega)]; ext
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, eR]
      change k = u.length + (k - u.length); omega
  rw [hfr, List.filter_append, List.map_append, List.filter_map, List.filter_map]
  congr 1
  · rw [List.map_map]
    have hflt : List.filter ((fun x ↦ decide (x ∈ S)) ∘ eL) (List.finRange u.length) =
        List.filter (fun x ↦ decide (x ∈ leftSlice u v S)) (List.finRange u.length) :=
      List.filter_congr fun i _ ↦ by
        simp only [Function.comp_apply, decide_eq_decide]
        exact mem_leftSlice.symm
    rw [hflt]
    exact List.map_congr_left fun i _ ↦ List.getElem_append_left i.2
  · rw [List.map_map]
    have hflt : List.filter ((fun x ↦ decide (x ∈ S)) ∘ eR) (List.finRange v.length) =
        List.filter (fun x ↦ decide (x ∈ rightSlice u v S)) (List.finRange v.length) :=
      List.filter_congr fun i _ ↦ by
        simp only [Function.comp_apply, decide_eq_decide]
        exact mem_rightSlice.symm
    rw [hflt]
    refine List.map_congr_left fun i _ ↦ ?_
    change (u ++ v)[u.length + i.1] = v[i.1]
    rw [List.getElem_append_right (by omega)]; congr 1; omega

private theorem subword_replicate {α : Type*} (n : ℕ) (x : α)
    (A : Finset (Fin (List.replicate n x).length)) :
    subword (List.replicate n x) A = List.replicate A.card x := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_subword, List.getElem_replicate, List.getElem_replicate]

private theorem subword_cast {α : Type*} {w₁ w₂ : List α} (hw : w₁ = w₂)
    (S : Finset (Fin w₁.length)) :
    subword w₁ S =
      subword w₂ (S.map (Fin.castOrderIso (congrArg List.length hw)).toEquiv.toEmbedding) := by
  subst hw
  have hid : S.map (Fin.castOrderIso rfl).toEquiv.toEmbedding = S := by ext x; simp
  rw [hid]

private def blockPreLen {α : Type*} (us : List (List α)) (idx : Fin us.length) : ℕ :=
  ((us.take idx.1).map List.length).sum

private theorem blockPreLen_zero {α : Type*} (u : List α) (rest : List (List α)) :
    blockPreLen (u :: rest) ⟨0, Nat.succ_pos _⟩ = 0 := by
  simp [blockPreLen]

private theorem blockPreLen_succ {α : Type*} (u : List α) (rest : List (List α))
    (idx : Fin rest.length) :
    blockPreLen (u :: rest) idx.succ = u.length + blockPreLen rest idx := by
  simp [blockPreLen, List.take_succ_cons]

private theorem blockPreLen_add_le_length {α : Type*} (us : List (List α))
    (idx : Fin us.length) :
    blockPreLen us idx + us[idx.1].length ≤ us.flatten.length := by
  have hsum : ((us.take (idx.1 + 1)).map List.length).sum ≤ (us.map List.length).sum := by
    conv_rhs => rw [← List.take_append_drop (idx.1 + 1) us, List.map_append, List.sum_append]
    omega
  rw [List.take_succ_eq_append_getElem idx.2, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton] at hsum
  simpa [blockPreLen, List.length_flatten] using hsum

private theorem blockPreLen_add_le_of_lt {α : Type*} (us : List (List α))
    {a b : Fin us.length} (hab : a < b) :
    blockPreLen us a + us[a.1].length ≤ blockPreLen us b := by
  induction us with
  | nil => exact Fin.elim0 a
  | cons u rest ih =>
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hab.ne'
      change blockPreLen (u :: rest) ⟨0, Nat.succ_pos _⟩ + u.length ≤
        blockPreLen (u :: rest) b'.succ
      rw [blockPreLen_zero, blockPreLen_succ]
      omega
    · have hb0 : b ≠ 0 := by
        intro h0
        rw [h0] at hab
        exact absurd hab (Nat.not_lt_zero _)
      obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb0
      have ih' := ih (Fin.succ_lt_succ_iff.mp hab)
      rw [blockPreLen_succ, blockPreLen_succ]
      simp only [Fin.val_succ, List.getElem_cons_succ]
      omega

private def blockPos {α : Type*} (us : List (List α)) (idx : Fin us.length)
    (t : Fin us[idx.1].length) : Fin us.flatten.length :=
  ⟨blockPreLen us idx + t.1, by have := blockPreLen_add_le_length us idx; omega⟩

private def blockSlice {α : Type*} (us : List (List α)) (S : Finset (Fin us.flatten.length))
    (idx : Fin us.length) : Finset (Fin us[idx.1].length) :=
  Finset.univ.filter fun t ↦ blockPos us idx t ∈ S

private theorem blockSlice_zero {α : Type*} (u : List α) (rest : List (List α))
    (S : Finset (Fin (u :: rest).flatten.length)) :
    blockSlice (u :: rest) S 0 = leftSlice u rest.flatten S := by
  change (Finset.univ.filter fun t : Fin u.length ↦
      blockPos (u :: rest) ⟨0, Nat.succ_pos _⟩ t ∈ S) =
    leftSlice u rest.flatten S
  ext t
  simp only [leftSlice, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : t.1 < (u :: rest).flatten.length := by
    have ht : t.1 < u.length := t.2
    rw [List.flatten_cons, List.length_append]; omega
  have heq : blockPos (u :: rest) ⟨0, Nat.succ_pos _⟩ t = ⟨t.1, hlt⟩ := by
    ext; change blockPreLen (u :: rest) ⟨0, Nat.succ_pos _⟩ + t.1 = t.1
    rw [blockPreLen_zero, zero_add]
  rw [heq]

private theorem blockSlice_succ {α : Type*} (u : List α) (rest : List (List α))
    (S : Finset (Fin (u :: rest).flatten.length)) (idx : Fin rest.length) :
    blockSlice (u :: rest) S idx.succ = blockSlice rest (rightSlice u rest.flatten S) idx := by
  ext t
  simp only [blockSlice, mem_rightSlice, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : u.length + (blockPos rest idx t).1 < (u :: rest).flatten.length := by
    have ht := (blockPos rest idx t).2
    rw [List.flatten_cons, List.length_append]; omega
  have heq : blockPos (u :: rest) idx.succ t = ⟨u.length + (blockPos rest idx t).1, hlt⟩ := by
    ext; simp [blockPos, blockPreLen_succ, Nat.add_assoc]
  rw [heq]

private theorem subword_flatten_eq_ofFn {α : Type*} (us : List (List α))
    (S : Finset (Fin us.flatten.length)) :
    subword us.flatten S =
      (List.ofFn fun idx : Fin us.length ↦ subword us[idx.1] (blockSlice us S idx)).flatten := by
  induction us with
  | nil =>
    have hempty : S = ∅ := Finset.ext fun i ↦ (by have hi := i.2; simp at hi : False).elim
    subst hempty
    rw [subword_eq_map_filter_finRange]
    simp
  | cons u rest ih =>
    change subword (u ++ rest.flatten) S = _
    rw [subword_append_split u rest.flatten S, List.ofFn_succ, List.flatten_cons]
    congr 1
    · rw [blockSlice_zero]; rfl
    · rw [ih (rightSlice u rest.flatten S)]
      refine congrArg List.flatten (congrArg List.ofFn (funext fun idx ↦ ?_))
      simp only [Fin.val_succ, List.getElem_cons_succ]
      rw [blockSlice_succ]

private theorem exists_blockPos_eq {α : Type*} (us : List (List α))
    (j : Fin us.flatten.length) :
    ∃ (idx : Fin us.length) (t : Fin us[idx.1].length), blockPos us idx t = j := by
  induction us with
  | nil => have hj := j.2; simp at hj
  | cons u rest ih =>
    by_cases hju : j.1 < u.length
    · refine ⟨⟨0, Nat.succ_pos _⟩, ⟨j.1, hju⟩, Fin.ext ?_⟩
      change blockPreLen (u :: rest) ⟨0, Nat.succ_pos _⟩ + j.1 = j.1
      rw [blockPreLen_zero, zero_add]
    · have hj_sub : j.1 - u.length < rest.flatten.length := by
        have hj : j.1 < u.length + rest.flatten.length := by
          simpa [List.flatten_cons, List.length_append] using j.2
        omega
      obtain ⟨idx, t, ht⟩ := ih ⟨j.1 - u.length, hj_sub⟩
      refine ⟨idx.succ, t, Fin.ext ?_⟩
      have htv : blockPreLen rest idx + t.1 = j.1 - u.length := congrArg Fin.val ht
      change blockPreLen (u :: rest) idx.succ + t.1 = j.1
      rw [blockPreLen_succ]
      omega

private theorem blockPos_inj {α : Type*} (us : List (List α)) {i₁ i₂ : Fin us.length}
    {t₁ : Fin us[i₁.1].length} {t₂ : Fin us[i₂.1].length}
    (h : blockPos us i₁ t₁ = blockPos us i₂ t₂) :
    i₁ = i₂ ∧ t₁.1 = t₂.1 := by
  have hv : blockPreLen us i₁ + t₁.1 = blockPreLen us i₂ + t₂.1 := congrArg Fin.val h
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := blockPreLen_add_le_of_lt us hlt; have := t₁.2; omega
  · exact ⟨rfl, by omega⟩
  · have := blockPreLen_add_le_of_lt us hgt; have := t₂.2; omega

private theorem disjoint_iff_blockSlice {α : Type*} (us : List (List α))
    (S T : Finset (Fin us.flatten.length)) :
    Disjoint S T ↔ ∀ idx : Fin us.length, Disjoint (blockSlice us S idx) (blockSlice us T idx) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h idx
    rw [Finset.disjoint_left]
    intro t htS htT
    simp only [blockSlice, Finset.mem_filter, Finset.mem_univ, true_and] at htS htT
    exact h htS htT
  · intro h j hjS hjT
    obtain ⟨idx, t, rfl⟩ := exists_blockPos_eq us j
    have htS : t ∈ blockSlice us S idx := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hjS⟩
    have htT : t ∈ blockSlice us T idx := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hjT⟩
    exact Finset.disjoint_left.mp (h idx) htS htT

private theorem union_eq_univ_iff_blockSlice {α : Type*} (us : List (List α))
    (S T : Finset (Fin us.flatten.length)) :
    S ∪ T = Finset.univ ↔
      ∀ idx : Fin us.length, blockSlice us S idx ∪ blockSlice us T idx = Finset.univ := by
  constructor
  · intro huniv idx
    ext t
    simp only [Finset.mem_union, blockSlice, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have hmem : blockPos us idx t ∈ S ∪ T := by rw [huniv]; exact Finset.mem_univ _
    exact Finset.mem_union.mp hmem
  · intro huniv
    ext j
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨idx, t, rfl⟩ := exists_blockPos_eq us j
    have hmem : t ∈ blockSlice us S idx ∪ blockSlice us T idx := by
      rw [huniv idx]; exact Finset.mem_univ _
    simpa [blockSlice] using hmem

private theorem subword_eq_flatten_ofFn_runs {α : Type*} [DecidableEq α] (w : List α)
    (S : Finset (Fin w.length)) :
    subword w S = (List.ofFn fun u : Fin (runs w).length ↦
      List.replicate (S ∩ runSupport w u).card (runLetter w u)).flatten := by
  let e : Fin w.length ≃o Fin (runs w).flatten.length :=
    Fin.castOrderIso (congrArg List.length (flatten_runs w).symm)
  rw [subword_cast (flatten_runs w).symm S, subword_flatten_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun u ↦ ?_))
  have hr := getElem_runs_eq_replicate w u
  have hs_sub : subword (runs w)[u.1] (blockSlice (runs w) (S.map e.toEquiv.toEmbedding) u) =
      List.replicate (blockSlice (runs w) (S.map e.toEquiv.toEmbedding) u).card
        (runLetter w u) := by
    rw [subword_cast hr (blockSlice (runs w) (S.map e.toEquiv.toEmbedding) u),
      subword_replicate, Finset.card_map]
  rw [hs_sub]
  congr 1
  have hs : runStart w u = blockPreLen (runs w) u := by rw [runStart_def]; rfl
  have hl : runLen w u = (runs w)[u.1].length := by rw [runLen_def]
  refine Finset.card_bij (fun t _ ↦ e.symm (blockPos (runs w) u t))
    (fun t ht ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (blockPos_inj (runs w) (e.symm.injective h)).2)
    (fun i hi ↦ ?_)
  · simp only [blockSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply] at ht
    obtain ⟨i, hiS, hi_eq⟩ := ht
    have hsymm : e.symm (blockPos (runs w) u t) = i := by rw [← hi_eq]; exact e.symm_apply_apply i
    rw [hsymm]
    refine Finset.mem_inter.mpr ⟨hiS, mem_runSupport_iff.mpr ?_⟩
    have hv : i.1 = blockPreLen (runs w) u + t.1 := by
      have := congrArg Fin.val hi_eq
      simpa [e, blockPos] using this
    have ht_lt : t.1 < runLen w u := by rw [hl]; exact t.2
    rw [hv, hs]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ht_lt _⟩
  · obtain ⟨hiS, hiU⟩ := Finset.mem_inter.mp hi
    rw [mem_runSupport_iff, hs, hl] at hiU
    refine ⟨⟨i.1 - blockPreLen (runs w) u, Nat.sub_lt_left_of_lt_add hiU.1 hiU.2⟩, ?_, ?_⟩
    · simp only [blockSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      refine ⟨i, hiS, Fin.ext ?_⟩
      change i.1 = blockPreLen (runs w) u + (i.1 - blockPreLen (runs w) u)
      omega
    · apply e.injective
      rw [e.apply_symm_apply]
      ext
      simp only [e, blockPos]
      change blockPreLen (runs w) u + (i.1 - blockPreLen (runs w) u) = i.1
      omega

private theorem isShuffleSquare_wordOfRuns_iff_of_length_eq {α : Type*} {us : List (α × ℕ)}
    (hus : IsRunSpec us) {n : ℕ} (hlen : us.length = n) :
    IsShuffleSquare (wordOfRuns us) ↔
      ∃ μ : Fin n → Fin n → ℕ,
        (∀ i j : Fin n, i ≤ j → 0 < μ i j →
          (us[i.1]'(hlen ▸ i.2)).1 = (us[j.1]'(hlen ▸ j.2)).1) ∧
        (∀ i : Fin n,
          (∑ j : Fin n, if i ≤ j then μ i j else 0) +
            (∑ j : Fin n, if j ≤ i then μ j i else 0) = (us[i.1]'(hlen ▸ i.2)).2) ∧
        (∀ i₁ j₁ i₂ j₂ : Fin n, i₁ ≤ j₁ → i₂ ≤ j₂ → 0 < μ i₁ j₁ → 0 < μ i₂ j₂ →
          ¬ (i₁ < i₂ ∧ j₂ < j₁)) := by
  let iso : Fin us.length ≃o Fin n := Fin.castOrderIso hlen
  rw [isShuffleSquare_wordOfRuns_iff_exists_multigraphOfWeight hus]
  constructor
  · rintro ⟨μ', hlet', hdeg', hnf'⟩
    rw [isNestFree_multigraphOfWeight_iff] at hnf'
    refine ⟨fun i j ↦ μ' (iso.symm i) (iso.symm j), ?_, ?_, ?_⟩
    · intro i j hij hp
      simpa [iso] using hlet' (iso.symm i) (iso.symm j) (iso.symm.monotone hij) hp
    · intro i
      have hd := (degree_multigraphOfWeight us.length μ' (iso.symm i)).symm.trans
        (hdeg' (iso.symm i))
      have h1 : (∑ j : Fin n, if i ≤ j then μ' (iso.symm i) (iso.symm j) else 0) =
          ∑ v : Fin us.length, if iso.symm i ≤ v then μ' (iso.symm i) v else 0 :=
        Fintype.sum_equiv iso.symm _ _ fun j ↦ by simp [iso.symm.le_iff_le]
      have h2 : (∑ j : Fin n, if j ≤ i then μ' (iso.symm j) (iso.symm i) else 0) =
          ∑ v : Fin us.length, if v ≤ iso.symm i then μ' v (iso.symm i) else 0 :=
        Fintype.sum_equiv iso.symm _ _ fun j ↦ by simp [iso.symm.le_iff_le]
      rw [h1, h2, hd]
      rfl
    · intro i₁ j₁ i₂ j₂ h₁ h₂ hp₁ hp₂
      simpa [iso.symm.lt_iff_lt] using hnf' (iso.symm i₁) (iso.symm j₁) (iso.symm i₂) (iso.symm j₂)
        (iso.symm.monotone h₁) (iso.symm.monotone h₂) hp₁ hp₂
  · rintro ⟨μ, hlet, hdeg, hnf⟩
    refine ⟨fun u v ↦ μ (iso u) (iso v), ?_, ?_, ?_⟩
    · intro u v huv hp
      simpa [iso] using hlet (iso u) (iso v) (iso.monotone huv) hp
    · intro u
      rw [degree_multigraphOfWeight]
      have h1 : (∑ v : Fin us.length, if u ≤ v then μ (iso u) (iso v) else 0) =
          ∑ j : Fin n, if iso u ≤ j then μ (iso u) j else 0 :=
        Fintype.sum_equiv iso _ _ fun v ↦ by simp [iso.le_iff_le]
      have h2 : (∑ v : Fin us.length, if v ≤ u then μ (iso v) (iso u) else 0) =
          ∑ j : Fin n, if j ≤ iso u then μ j (iso u) else 0 :=
        Fintype.sum_equiv iso _ _ fun v ↦ by simp [iso.le_iff_le]
      rw [h1, h2, hdeg (iso u)]
      rfl
    · rw [isNestFree_multigraphOfWeight_iff]
      intro u₁ v₁ u₂ v₂ h₁ h₂ hp₁ hp₂
      simpa [iso.lt_iff_lt] using hnf (iso u₁) (iso v₁) (iso u₂) (iso v₂)
        (iso.monotone h₁) (iso.monotone h₂) hp₁ hp₂

/-! ### Section 3.1: Words with up to three runs -/

private theorem even_degree_of_nestFree_le_three {m : ℕ} (hm : m ≤ 3) (μ : Fin m → Fin m → ℕ)
    (hadj : ∀ k : ℕ, (hk : k + 1 < m) → μ ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 0)
    (hpos : ∀ i : Fin m, 1 ≤ (multigraphOfWeight m μ).degree i)
    (hnf : IsNestFree (multigraphOfWeight m μ)) (i : Fin m) :
    Even ((multigraphOfWeight m μ).degree i) := by
  have ite_t : ∀ {a b : ℕ} {P : Prop} [Decidable P], P → (if P then a else b) = a :=
    fun h ↦ by simp [h]
  have ite_f : ∀ {a b : ℕ} {P : Prop} [Decidable P], ¬ P → (if P then a else b) = b :=
    fun h ↦ by simp [h]
  rw [isNestFree_multigraphOfWeight_iff] at hnf
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · exact Fin.elim0 i
  · have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    rw [degree_multigraphOfWeight, Fin.sum_univ_one, Fin.sum_univ_one, ite_t (le_refl (0 : Fin 1))]
    exact ⟨μ 0 0, rfl⟩
  · have hμ01 : μ 0 1 = 0 := hadj 0 (by omega)
    have hi : i = 0 ∨ i = 1 := by
      rcases i with ⟨k, hk⟩
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [degree_multigraphOfWeight, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases hi with rfl | rfl
    · rw [ite_t (by decide : (0 : Fin 2) ≤ 0), ite_t (by decide : (0 : Fin 2) ≤ 1),
        ite_f (by decide : ¬ ((1 : Fin 2) ≤ 0)), hμ01]
      exact ⟨μ 0 0, by omega⟩
    · rw [ite_f (by decide : ¬ ((1 : Fin 2) ≤ 0)), ite_t (by decide : (1 : Fin 2) ≤ 1),
        ite_t (by decide : (0 : Fin 2) ≤ 1), hμ01]
      exact ⟨μ 1 1, by omega⟩
  · have hμ01 : μ 0 1 = 0 := hadj 0 (by omega)
    have hμ12 : μ 1 2 = 0 := hadj 1 (by omega)
    have hp1 : 1 ≤ (multigraphOfWeight 3 μ).degree 1 := hpos 1
    rw [degree_multigraphOfWeight, Fin.sum_univ_three, Fin.sum_univ_three] at hp1 ⊢
    rw [ite_f (by decide : ¬ ((1 : Fin 3) ≤ 0)), ite_t (by decide : (1 : Fin 3) ≤ 1),
      ite_t (by decide : (1 : Fin 3) ≤ 2), ite_t (by decide : (0 : Fin 3) ≤ 1),
      ite_f (by decide : ¬ ((2 : Fin 3) ≤ 1)), hμ01, hμ12] at hp1
    have h11_pos : 0 < μ 1 1 := by omega
    have hμ02 : μ 0 2 = 0 := by
      by_contra h02nz
      exact hnf 0 2 1 1 (by decide) (by decide) (Nat.pos_of_ne_zero h02nz) h11_pos (by decide)
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨k, hk⟩
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hi with rfl | rfl | rfl
    · rw [ite_t (by decide : (0 : Fin 3) ≤ 0), ite_t (by decide : (0 : Fin 3) ≤ 1),
        ite_t (by decide : (0 : Fin 3) ≤ 2), ite_f (by decide : ¬ ((1 : Fin 3) ≤ 0)),
        ite_f (by decide : ¬ ((2 : Fin 3) ≤ 0)), hμ01, hμ02]
      exact ⟨μ 0 0, by omega⟩
    · rw [ite_f (by decide : ¬ ((1 : Fin 3) ≤ 0)), ite_t (by decide : (1 : Fin 3) ≤ 1),
        ite_t (by decide : (1 : Fin 3) ≤ 2), ite_t (by decide : (0 : Fin 3) ≤ 1),
        ite_f (by decide : ¬ ((2 : Fin 3) ≤ 1)), hμ01, hμ12]
      exact ⟨μ 1 1, by omega⟩
    · rw [ite_f (by decide : ¬ ((2 : Fin 3) ≤ 0)), ite_f (by decide : ¬ ((2 : Fin 3) ≤ 1)),
        ite_t (by decide : (2 : Fin 3) ≤ 2), ite_t (by decide : (0 : Fin 3) ≤ 2),
        ite_t (by decide : (1 : Fin 3) ≤ 2), hμ02, hμ12]
      exact ⟨μ 2 2, by omega⟩

/-- A word with at most three runs is a shuffle square if and only if it is dull (every run has
even length). -/
theorem isShuffleSquare_iff_isDullWord_of_length_runs_le_three {α : Type*} [DecidableEq α]
    {w : List α} (hr : (runs w).length ≤ 3) :
    IsShuffleSquare w ↔ IsDullWord w := by
  refine ⟨fun hss ↦ ?_, IsDullWord.isShuffleSquare⟩
  obtain ⟨μ, hG⟩ := (isShuffleSquare_iff_exists_multigraphOfWeight w).mp hss
  obtain ⟨hlet, hdeg, hnf⟩ := (isShuffleSquareGraph_iff w _).mp hG
  rw [isDullWord_iff]
  intro u hu
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
  rw [← runLen_def w ⟨idx, hidx⟩, ← hdeg ⟨idx, hidx⟩]
  refine even_degree_of_nestFree_le_three hr μ (fun k hk ↦ ?_) (fun v ↦ ?_) hnf ⟨idx, hidx⟩
  · by_contra hpos
    exact runLetter_ne_succ w k hk (hlet (multigraphOfWeight_isLink.mpr
      ⟨by change k ≤ k + 1; omega, Nat.pos_of_ne_zero hpos, rfl⟩))
  · rw [hdeg v]
    exact one_le_runLen w v

/-- A three-run binary word $\mathtt{1}^a\mathtt{0}^b\mathtt{1}^c$ with $a, b, c > 0$ is a shuffle
square if and only if $a$, $b$, and $c$ are all even. -/
theorem isShuffleSquare_three_runs_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsShuffleSquare (wordOfRuns [(true, a), (false, b), (true, c)]) ↔
      Even a ∧ Even b ∧ Even c := by
  have hus : IsRunSpec [(true, a), (false, b), (true, c)] := by
    rw [isRunSpec_iff]
    refine ⟨?_, by simp⟩
    rintro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp <;> omega
  rw [isShuffleSquare_iff_isDullWord_of_length_runs_le_three
    (by rw [length_runs_wordOfRuns hus]; simp), isDullWord_iff, runs_wordOfRuns hus]
  simp

/-! ### Section 3.1: Four-run words and run-preserving cyclic rotations -/

/-- Explicit concatenation form of $\mathtt{1}^a\mathtt{0}^b\mathtt{1}^c\mathtt{0}^d$. -/
theorem wordOfRuns_four_eq_wordPow (a b c d : ℕ) :
    wordOfRuns [(true, a), (false, b), (true, c), (false, d)] =
      wordPow [true] a ++ wordPow [false] b ++ wordPow [true] c ++ wordPow [false] d := by
  rw [wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_nil]
  simp [wordPow_singleton, List.append_assoc]

private theorem isRunSpec_four {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : IsRunSpec [(true, a), (false, b), (true, c), (false, d)] := by
  rw [isRunSpec_iff]
  refine ⟨?_, by simp⟩
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp <;> omega

private theorem count_wordOfRuns_four (a b c d : ℕ) :
    (wordOfRuns [(true, a), (false, b), (true, c), (false, d)]).count true = a + c ∧
      (wordOfRuns [(true, a), (false, b), (true, c), (false, d)]).count false = b + d := by
  rw [wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_nil]
  simp [List.count_append, List.count_replicate]

/-- Full characterization of four-run binary shuffle squares
$\mathtt{1}^a\mathtt{0}^b\mathtt{1}^c\mathtt{0}^d$ for all positive $a, b, c, d$: the word is a
shuffle square if and only if either all four run lengths are even or $a + c$ and $b + d$ are even
with $c \le a$ and $b \le d$. -/
theorem isShuffleSquare_four_runs_general_iff {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    IsShuffleSquare (wordOfRuns [(true, a), (false, b), (true, c), (false, d)]) ↔
      (Even a ∧ Even b ∧ Even c ∧ Even d) ∨
        (Even (a + c) ∧ Even (b + d) ∧ c ≤ a ∧ b ≤ d) := by
  have hus := isRunSpec_four ha hb hc hd
  constructor
  · intro hss
    have hev := (isEvenWord_bool_iff _).mp hss.isEvenWord
    rw [(count_wordOfRuns_four a b c d).1, (count_wordOfRuns_four a b c d).2] at hev
    by_cases hall : Even a ∧ Even b ∧ Even c ∧ Even d
    · exact Or.inl hall
    · refine Or.inr ⟨hev.1, hev.2, ?_⟩
      obtain ⟨μ, hlet, hdeg, hnf⟩ :=
        (isShuffleSquare_wordOfRuns_iff_of_length_eq hus (n := 4) rfl).mp hss
      have h01 : μ 0 1 = 0 := by
        by_contra hp; exact absurd (hlet 0 1 (by decide) (Nat.pos_of_ne_zero hp)) (by simp)
      have h03 : μ 0 3 = 0 := by
        by_contra hp; exact absurd (hlet 0 3 (by decide) (Nat.pos_of_ne_zero hp)) (by simp)
      have h12 : μ 1 2 = 0 := by
        by_contra hp; exact absurd (hlet 1 2 (by decide) (Nat.pos_of_ne_zero hp)) (by simp)
      have h23 : μ 2 3 = 0 := by
        by_contra hp; exact absurd (hlet 2 3 (by decide) (Nat.pos_of_ne_zero hp)) (by simp)
      have hd0 := hdeg 0
      have hd1 := hdeg 1
      have hd2 := hdeg 2
      have hd3 := hdeg 3
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hd0 hd1 hd2 hd3
      simp only [Fin.isValue, le_refl, ↓reduceIte,
        show (0 : Fin 4) ≤ 1 by decide, show (0 : Fin 4) ≤ 2 by decide,
        show (0 : Fin 4) ≤ 3 by decide, show (1 : Fin 4) ≤ 2 by decide,
        show (1 : Fin 4) ≤ 3 by decide, show (2 : Fin 4) ≤ 3 by decide,
        show ¬ ((1 : Fin 4) ≤ 0) by decide, show ¬ ((2 : Fin 4) ≤ 0) by decide,
        show ¬ ((3 : Fin 4) ≤ 0) by decide, show ¬ ((2 : Fin 4) ≤ 1) by decide,
        show ¬ ((3 : Fin 4) ≤ 1) by decide, show ¬ ((3 : Fin 4) ≤ 2) by decide,
        h01, h03, h12, h23] at hd0 hd1 hd2 hd3
      dsimp at hd0 hd1 hd2 hd3
      have h02_pos : 0 < μ 0 2 := by
        by_contra h02_z
        have h22_pos : 0 < μ 2 2 := by omega
        have h13_z : μ 1 3 = 0 := by
          by_contra h13_p
          exact hnf 1 3 2 2 (by decide) (by decide) (Nat.pos_of_ne_zero h13_p) h22_pos (by decide)
        exact hall ⟨⟨μ 0 0, by omega⟩, ⟨μ 1 1, by omega⟩, ⟨μ 2 2, by omega⟩, ⟨μ 3 3, by omega⟩⟩
      have h13_pos : 0 < μ 1 3 := by
        by_contra h13_z
        have h11_pos : 0 < μ 1 1 := by omega
        have h02_z : μ 0 2 = 0 := by
          by_contra h02_p
          exact hnf 0 2 1 1 (by decide) (by decide) (Nat.pos_of_ne_zero h02_p) h11_pos (by decide)
        omega
      have h11_z : μ 1 1 = 0 := by
        by_contra h11_p
        exact hnf 0 2 1 1 (by decide) (by decide) h02_pos (Nat.pos_of_ne_zero h11_p) (by decide)
      have h22_z : μ 2 2 = 0 := by
        by_contra h22_p
        exact hnf 1 3 2 2 (by decide) (by decide) h13_pos (Nat.pos_of_ne_zero h22_p) (by decide)
      omega
  · rintro (⟨ea, eb, ec, ed⟩ | ⟨hac, hbd, hca, hbd_le⟩)
    · refine IsDullWord.isShuffleSquare ?_
      rw [isDullWord_iff, runs_wordOfRuns hus]
      simp [ea, eb, ec, ed]
    · obtain ⟨ka, hka⟩ := hac
      obtain ⟨kb, hkb⟩ := hbd
      let μ : Fin 4 → Fin 4 → ℕ := fun i j ↦
        if i = 0 ∧ j = 0 then (a - c) / 2
        else if i = 0 ∧ j = 2 then c
        else if i = 1 ∧ j = 3 then b
        else if i = 3 ∧ j = 3 then (d - b) / 2
        else 0
      refine (isShuffleSquare_wordOfRuns_iff_of_length_eq hus (n := 4) rfl).mpr ⟨μ, ?_, ?_, ?_⟩
      · intro i j hij hpos
        fin_cases i <;> fin_cases j <;> simp [μ] at hij hpos ⊢
      · intro i
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        fin_cases i <;> simp [μ] <;> omega
      · intro i₁ j₁ i₂ j₂ h₁ h₂ hp₁ hp₂
        fin_cases i₁ <;> fin_cases j₁ <;> simp [μ] at h₁ hp₁
        all_goals fin_cases i₂ <;> fin_cases j₂ <;> simp [μ] at h₂ hp₂ ⊢

/-- **Four-Run Shuffle Square Characterization**: for positive integers $a, b, c, d$, not all even,
with $a + c$ and $b + d$ both even, $\mathtt{1}^a\mathtt{0}^b\mathtt{1}^c\mathtt{0}^d$ is a shuffle
square if and only if $c \le a$ and $b \le d$. -/
theorem isShuffleSquare_four_runs_iff {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hnot_even : ¬ (Even a ∧ Even b ∧ Even c ∧ Even d))
    (hac : Even (a + c)) (hbd : Even (b + d)) :
    IsShuffleSquare (wordOfRuns [(true, a), (false, b), (true, c), (false, d)]) ↔
      c ≤ a ∧ b ≤ d := by
  rw [isShuffleSquare_four_runs_general_iff ha hb hc hd]
  exact ⟨fun h ↦ (h.resolve_left hnot_even).2.2, fun ⟨hca, hbd_le⟩ ↦ Or.inr ⟨hac, hbd, hca, hbd_le⟩⟩

/-- Explicit twin-word shape for $\mathtt{1}^a\mathtt{0}^b\mathtt{1}^c\mathtt{0}^d$ when $c \le a$,
$b \le d$, and $a + c$, $b + d$ are even: there exist canonical perfect twins whose common subword
is $\mathtt{1}^{(a+c)/2}\mathtt{0}^{(b+d)/2}$. -/
theorem exists_perfectTwins_four_runs_subword {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hac : Even (a + c)) (hbd : Even (b + d))
    (hca : c ≤ a) (hbd_le : b ≤ d) :
    let w := wordOfRuns [(true, a), (false, b), (true, c), (false, d)]
    ∃ I J : Finset (Fin w.length), IsCanonicalTwins w I J ∧ IsPerfectTwins w I J ∧
      subword w I = List.replicate ((a + c) / 2) true ++ List.replicate ((b + d) / 2) false := by
  let us := [(true, a), (false, b), (true, c), (false, d)]
  let w := wordOfRuns us
  have hus : IsRunSpec us := isRunSpec_four ha hb hc hd
  obtain ⟨ka, hka⟩ := hac
  obtain ⟨kb, hkb⟩ := hbd
  let μ : Fin 4 → Fin 4 → ℕ := fun i j ↦
    if i = 0 ∧ j = 0 then (a - c) / 2
    else if i = 0 ∧ j = 2 then c
    else if i = 1 ∧ j = 3 then b
    else if i = 3 ∧ j = 3 then (d - b) / 2
    else 0
  let iso : Fin 4 ≃o Fin (runs w).length := Fin.castOrderIso (length_runs_wordOfRuns hus).symm
  let μ' : Fin (runs w).length → Fin (runs w).length → ℕ := fun u v ↦ μ (iso.symm u) (iso.symm v)
  let G := multigraphOfWeight (runs w).length μ'
  have hG : IsShuffleSquareGraph w G := by
    rw [isShuffleSquareGraph_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u₀, v₀, k⟩ u v hlink
      obtain ⟨huv, hk, hsym⟩ := multigraphOfWeight_isLink.mp hlink
      have hlet : (us[(iso.symm u₀).1]).1 = (us[(iso.symm v₀).1]).1 := by
        have hi : iso.symm u₀ ≤ iso.symm v₀ := iso.symm.monotone huv
        have hp : 0 < μ (iso.symm u₀) (iso.symm v₀) := Nat.zero_lt_of_lt hk
        revert hi hp
        generalize iso.symm u₀ = i₀, iso.symm v₀ = j₀
        intro hi hp
        fin_cases i₀ <;> fin_cases j₀ <;> simp [μ] at hi hp <;> simp [us]
      have hlet' : runLetter w u₀ = runLetter w v₀ := by
        have hu : runLetter w u₀ = (us[(iso.symm u₀).1]).1 := by
          rw [runLetter_wordOfRuns hus]; rfl
        have hv : runLetter w v₀ = (us[(iso.symm v₀).1]).1 := by
          rw [runLetter_wordOfRuns hus]; rfl
        exact hu.trans (hlet.trans hv.symm)
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hlet'
      · exact hlet'.symm
    · intro u
      rw [degree_multigraphOfWeight]
      have h1 : (∑ v, if u ≤ v then μ' u v else 0) =
          ∑ j : Fin 4, if iso.symm u ≤ j then μ (iso.symm u) j else 0 :=
        Fintype.sum_equiv iso.symm _ _ fun v ↦ by simp [μ', iso.symm.le_iff_le]
      have h2 : (∑ v, if v ≤ u then μ' v u else 0) =
          ∑ j : Fin 4, if j ≤ iso.symm u then μ j (iso.symm u) else 0 :=
        Fintype.sum_equiv iso.symm _ _ fun v ↦ by simp [μ', iso.symm.le_iff_le]
      have hlen_u : runLen w u = (us[(iso.symm u).1]).2 := by
        rw [runLen_wordOfRuns hus]; rfl
      rw [h1, h2, hlen_u, Fin.sum_univ_four, Fin.sum_univ_four]
      generalize iso.symm u = i₀
      fin_cases i₀ <;> simp [μ, us] <;> omega
    · rw [isNestFree_multigraphOfWeight_iff]
      intro u₁ v₁ u₂ v₂ h₁ h₂ hp₁ hp₂ ⟨hlt1, hlt2⟩
      have hlt1' : iso.symm u₁ < iso.symm u₂ := iso.symm.strictMono hlt1
      have hlt2' : iso.symm v₂ < iso.symm v₁ := iso.symm.strictMono hlt2
      have hsupp : ∀ x y : Fin 4, 0 < μ x y →
          (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 3) := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp [μ] at hxy ⊢
      rcases hsupp _ _ hp₁ with ⟨ha₁, hb₁⟩ | ⟨ha₁, hb₁⟩ | ⟨ha₁, hb₁⟩ | ⟨ha₁, hb₁⟩ <;>
        rcases hsupp _ _ hp₂ with ⟨ha₂, hb₂⟩ | ⟨ha₂, hb₂⟩ | ⟨ha₂, hb₂⟩ | ⟨ha₂, hb₂⟩ <;>
        simp [ha₁, hb₁, ha₂, hb₂] at hlt1' hlt2'
  obtain ⟨hletG, hdegG, hnfG⟩ := (isShuffleSquareGraph_iff w G).mp hG
  obtain ⟨hcan, hperf⟩ := hG.canonicalPerfectTwins
  have hcards := (isCanonicalTwins_graphSupports w G hG.finite_edgeSet hletG
    (fun u ↦ (hdegG u).le) hnfG).2.2.2
  refine ⟨graphLeftSupport w G, graphRightSupport w G, hcan, hperf, ?_⟩
  rw [subword_eq_flatten_ofFn_runs]
  have hlen4 : (runs w).length = 4 := length_runs_wordOfRuns hus
  have hofFn : (List.ofFn fun u : Fin (runs w).length ↦
      List.replicate (graphLeftSupport w G ∩ runSupport w u).card (runLetter w u)) =
      (List.ofFn fun i : Fin 4 ↦
        List.replicate (rightDegree G (iso i)) (runLetter w (iso i))) := by
    refine List.ext_getElem (by simp [hlen4]) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_ofFn, (hcards ⟨k, by simpa using hk₁⟩).1]
    rfl
  rw [hofFn]
  have hrdeg : ∀ i : Fin 4, rightDegree G (iso i) = ∑ j : Fin 4, if i ≤ j then μ i j else 0 := by
    intro i
    rw [rightDegree_multigraphOfWeight]
    refine Fintype.sum_equiv iso.symm _ _ fun v ↦ ?_
    by_cases h : iso i ≤ v
    · have h' : i ≤ iso.symm v := by simpa using iso.symm.monotone h
      simp [μ', h, h']
    · have h' : ¬ (i ≤ iso.symm v) := fun hv ↦ h (by simpa using iso.monotone hv)
      simp [h, h']
  have hl0 : runLetter w (iso 0) = true := by rw [runLetter_wordOfRuns hus]; rfl
  have hl1 : runLetter w (iso 1) = false := by rw [runLetter_wordOfRuns hus]; rfl
  have hl2 : runLetter w (iso 2) = true := by rw [runLetter_wordOfRuns hus]; rfl
  have hl3 : runLetter w (iso 3) = false := by rw [runLetter_wordOfRuns hus]; rfl
  have hr0 : rightDegree G (iso 0) = (a + c) / 2 := by
    rw [hrdeg, Fin.sum_univ_four]; simp [μ]; omega
  have hr1 : rightDegree G (iso 1) = b := by
    rw [hrdeg, Fin.sum_univ_four]
    have h10 : ¬ ((1 : Fin 4) ≤ 0) := by decide
    simp [μ, h10]
  have hr2 : rightDegree G (iso 2) = 0 := by
    rw [hrdeg, Fin.sum_univ_four]
    have h20 : ¬ ((2 : Fin 4) ≤ 0) := by decide
    have h21 : ¬ ((2 : Fin 4) ≤ 1) := by decide
    simp [μ, h20, h21]
  have hr3 : rightDegree G (iso 3) = (d - b) / 2 := by
    rw [hrdeg, Fin.sum_univ_four]
    have h30 : ¬ ((3 : Fin 4) ≤ 0) := by decide
    have h31 : ¬ ((3 : Fin 4) ≤ 1) := by decide
    have h32 : ¬ ((3 : Fin 4) ≤ 2) := by decide
    simp [μ, h30, h31, h32]
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  change (List.replicate (rightDegree G (iso 0)) (runLetter w (iso 0)) ::
      List.replicate (rightDegree G (iso 1)) (runLetter w (iso 1)) ::
      List.replicate (rightDegree G (iso 2)) (runLetter w (iso 2)) ::
      List.replicate (rightDegree G (iso 3)) (runLetter w (iso 3)) :: []).flatten = _
  rw [hl0, hl1, hl2, hl3, hr0, hr1, hr2, hr3]
  simp only [List.flatten_cons, List.flatten_nil, List.replicate_zero, List.nil_append,
    List.append_nil]
  rw [← List.replicate_add, show b + (d - b) / 2 = (b + d) / 2 by omega]

/-- Sharpness witness for the "not all even" hypothesis on four-run words:
$\mathtt{1}^2\mathtt{0}^4\mathtt{1}^4\mathtt{0}^2$ has $a < c$ and $d < b$, yet is dull and hence a
shuffle square. -/
theorem isShuffleSquare_four_runs_all_even_witness :
    IsShuffleSquare (wordOfRuns [(true, 2), (false, 4), (true, 4), (false, 2)]) := by
  rw [isShuffleSquare_four_runs_general_iff (by decide) (by decide) (by decide) (by decide)]
  exact Or.inl ⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩⟩

private theorem wordOfRuns_map_not (us : List (Bool × ℕ)) :
    (wordOfRuns us).map Bool.not = wordOfRuns (us.map fun p ↦ (!p.1, p.2)) := by
  induction us with
  | nil => rw [wordOfRuns_nil, List.map_nil, List.map_nil, wordOfRuns_nil]
  | cons p rest ih =>
    rw [wordOfRuns_cons, List.map_cons, wordOfRuns_cons, List.map_append, List.map_replicate, ih]

private theorem rotate_append_left {α : Type*} (u v : List α) :
    (u ++ v).rotate u.length = v ++ u := by
  rw [List.rotate_eq_drop_append_take (by simp)]
  simp

private theorem not_injective_bool : Function.Injective Bool.not :=
  fun b₁ b₂ h ↦ by cases b₁ <;> cases b₂ <;> simp_all

/-- **Cyclic Rotation Theorem for Four-Run Even Words**: for every positive $a, b, c, d$ with
$a + c$ and $b + d$ even, at least one of the four run-preserving cyclic rotations of
$\mathtt{1}^a\mathtt{0}^b\mathtt{1}^c\mathtt{0}^d$ is a shuffle square (and hence some cyclic
rotation of the word itself is a shuffle square). -/
theorem exists_runRotation_isShuffleSquare_four_runs {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hac : Even (a + c)) (hbd : Even (b + d)) :
    (∃ k : Fin 4,
      IsShuffleSquare (wordOfRuns ([(true, a), (false, b), (true, c), (false, d)].rotate k.1))) ∧
    (∃ n : ℕ,
      IsShuffleSquare ((wordOfRuns [(true, a), (false, b), (true, c), (false, d)]).rotate n)) := by
  let us := [(true, a), (false, b), (true, c), (false, d)]
  have hnot_inj : Function.Injective Bool.not := not_injective_bool
  have hk_ex : ∃ k : Fin 4, IsShuffleSquare (wordOfRuns (us.rotate k.1)) := by
    rcases le_total c a with hca | hac_le <;> rcases le_total b d with hbd_le | hdb_le
    · refine ⟨0, ?_⟩
      change IsShuffleSquare (wordOfRuns [(true, a), (false, b), (true, c), (false, d)])
      rw [isShuffleSquare_four_runs_general_iff ha hb hc hd]
      exact Or.inr ⟨hac, hbd, hca, hbd_le⟩
    · refine ⟨1, ?_⟩
      change IsShuffleSquare (wordOfRuns [(false, b), (true, c), (false, d), (true, a)])
      rw [← isShuffleSquare_map_iff_of_injective hnot_inj, wordOfRuns_map_not]
      change IsShuffleSquare (wordOfRuns [(true, b), (false, c), (true, d), (false, a)])
      rw [isShuffleSquare_four_runs_general_iff hb hc hd ha]
      exact Or.inr ⟨hbd, by rwa [Nat.add_comm], hdb_le, hca⟩
    · refine ⟨3, ?_⟩
      change IsShuffleSquare (wordOfRuns [(false, d), (true, a), (false, b), (true, c)])
      rw [← isShuffleSquare_map_iff_of_injective hnot_inj, wordOfRuns_map_not]
      change IsShuffleSquare (wordOfRuns [(true, d), (false, a), (true, b), (false, c)])
      rw [isShuffleSquare_four_runs_general_iff hd ha hb hc]
      exact Or.inr ⟨by rwa [Nat.add_comm], hac, hbd_le, hac_le⟩
    · refine ⟨2, ?_⟩
      change IsShuffleSquare (wordOfRuns [(true, c), (false, d), (true, a), (false, b)])
      rw [isShuffleSquare_four_runs_general_iff hc hd ha hb]
      exact Or.inr ⟨by rwa [Nat.add_comm], by rwa [Nat.add_comm], hac_le, hdb_le⟩
  refine ⟨hk_ex, ?_⟩
  obtain ⟨k, hk⟩ := hk_ex
  fin_cases k
  · refine ⟨0, ?_⟩
    rw [List.rotate_zero]
    exact hk
  · refine ⟨a, ?_⟩
    have h1 : wordOfRuns us =
        wordOfRuns [(true, a)] ++ wordOfRuns [(false, b), (true, c), (false, d)] := by
      simp [us]
    have h2 : wordOfRuns [(false, b), (true, c), (false, d), (true, a)] =
        wordOfRuns [(false, b), (true, c), (false, d)] ++ wordOfRuns [(true, a)] := by
      simp
    have hl : (wordOfRuns [(true, a)]).length = a := by
      rw [wordOfRuns_cons, wordOfRuns_nil]; simp
    have hrot := rotate_append_left (wordOfRuns [(true, a)])
      (wordOfRuns [(false, b), (true, c), (false, d)])
    rw [hl, ← h1, ← h2] at hrot
    rw [show wordOfRuns [(true, a), (false, b), (true, c), (false, d)] = wordOfRuns us from rfl,
      hrot]
    exact hk
  · refine ⟨a + b, ?_⟩
    have h1 : wordOfRuns us =
        wordOfRuns [(true, a), (false, b)] ++ wordOfRuns [(true, c), (false, d)] := by
      simp [us]
    have h2 : wordOfRuns [(true, c), (false, d), (true, a), (false, b)] =
        wordOfRuns [(true, c), (false, d)] ++ wordOfRuns [(true, a), (false, b)] := by
      simp
    have hl : (wordOfRuns [(true, a), (false, b)]).length = a + b := by
      rw [wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_nil]; simp
    have hrot := rotate_append_left (wordOfRuns [(true, a), (false, b)])
      (wordOfRuns [(true, c), (false, d)])
    rw [hl, ← h1, ← h2] at hrot
    rw [show wordOfRuns [(true, a), (false, b), (true, c), (false, d)] = wordOfRuns us from rfl,
      hrot]
    exact hk
  · refine ⟨a + b + c, ?_⟩
    have h1 : wordOfRuns us =
        wordOfRuns [(true, a), (false, b), (true, c)] ++ wordOfRuns [(false, d)] := by
      simp [us]
    have h2 : wordOfRuns [(false, d), (true, a), (false, b), (true, c)] =
        wordOfRuns [(false, d)] ++ wordOfRuns [(true, a), (false, b), (true, c)] := by
      simp
    have hl : (wordOfRuns [(true, a), (false, b), (true, c)]).length = a + b + c := by
      rw [wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_nil]
      simp [Nat.add_assoc]
    have hrot := rotate_append_left (wordOfRuns [(true, a), (false, b), (true, c)])
      (wordOfRuns [(false, d)])
    rw [hl, ← h1, ← h2] at hrot
    rw [show wordOfRuns [(true, a), (false, b), (true, c), (false, d)] = wordOfRuns us from rfl,
      hrot]
    exact hk

/-- Concrete benchmark: $\mathtt{1}^7\mathtt{0}^6\mathtt{1}^9\mathtt{0}^8$ is not a shuffle
square. -/
theorem not_isShuffleSquare_7_6_9_8 :
    ¬ IsShuffleSquare (wordOfRuns [(true, 7), (false, 6), (true, 9), (false, 8)]) := by
  rw [isShuffleSquare_four_runs_iff (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨8, by decide⟩ ⟨7, by decide⟩]
  decide

/-- Concrete benchmark: the run-rotation $\mathtt{0}^8\mathtt{1}^7\mathtt{0}^6\mathtt{1}^9$ of
$\mathtt{1}^7\mathtt{0}^6\mathtt{1}^9\mathtt{0}^8$ is a shuffle square. -/
theorem isShuffleSquare_8_7_6_9 :
    IsShuffleSquare (wordOfRuns [(false, 8), (true, 7), (false, 6), (true, 9)]) := by
  rw [← isShuffleSquare_map_iff_of_injective not_injective_bool, wordOfRuns_map_not]
  change IsShuffleSquare (wordOfRuns [(true, 8), (false, 7), (true, 6), (false, 9)])
  rw [isShuffleSquare_four_runs_iff (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨7, by decide⟩ ⟨8, by decide⟩]
  decide

/-! ### Section 3.1: Five-run words -/

private theorem isRunSpec_five {a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) :
    IsRunSpec [(true, a), (false, b), (true, c), (false, d), (true, e)] := by
  rw [isRunSpec_iff]
  refine ⟨?_, by simp⟩
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega

private theorem count_wordOfRuns_five (a b c d e : ℕ) :
    (wordOfRuns [(true, a), (false, b), (true, c), (false, d), (true, e)]).count true =
      a + c + e ∧
    (wordOfRuns [(true, a), (false, b), (true, c), (false, d), (true, e)]).count false =
      b + d := by
  rw [wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_cons,
    wordOfRuns_nil]
  simp [List.count_append, List.count_replicate, Nat.add_comm, Nat.add_left_comm]

private theorem exists_split_five_runs_case_one {a c e : ℕ} (hc : 0 < c) (he : 0 < e)
    (hle : c ≤ a + e) (hpar : Even (a + c + e)) :
    ∃ c₁ c₂ : ℕ, c₁ + c₂ = c ∧ c₁ ≤ a ∧ c₂ ≤ e ∧ Even (a - c₁) ∧ Even (e - c₂) := by
  obtain ⟨k, hk⟩ := hpar
  rcases le_or_gt a c with hac | hca
  · refine ⟨a, c - a, by omega, le_rfl, by omega, ⟨0, by omega⟩, ⟨k - c, by omega⟩⟩
  · by_cases hev : Even (a - c)
    · obtain ⟨m, hm⟩ := hev
      refine ⟨c, 0, by omega, hca.le, by omega, ⟨m, hm⟩, ⟨k - m - c, by omega⟩⟩
    · rw [Nat.not_even_iff_odd] at hev
      obtain ⟨m, hm⟩ := hev
      refine ⟨c - 1, 1, by omega, by omega, by omega, ⟨m + 1, by omega⟩, ⟨k - m - c - 1, by omega⟩⟩

/-- Full characterization of five-run binary shuffle squares
$\mathtt{1}^a\mathtt{0}^b\mathtt{1}^c\mathtt{0}^d\mathtt{1}^e$ for all positive $a, b, c, d, e$. -/
theorem isShuffleSquare_five_runs_general_iff {a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    IsShuffleSquare (wordOfRuns [(true, a), (false, b), (true, c), (false, d), (true, e)]) ↔
      (Even a ∧ Even b ∧ Even c ∧ Even d ∧ Even e) ∨
        (Even (a + c + e) ∧ Even (b + d) ∧
          ((b = d ∧ c ≤ a + e) ∨ (b ≤ d ∧ c ≤ a ∧ Even e) ∨ (d ≤ b ∧ c ≤ e ∧ Even a))) := by
  have hus := isRunSpec_five ha hb hc hd he
  constructor
  · intro hss
    have hev := (isEvenWord_bool_iff _).mp hss.isEvenWord
    rw [(count_wordOfRuns_five a b c d e).1, (count_wordOfRuns_five a b c d e).2] at hev
    by_cases hall : Even a ∧ Even b ∧ Even c ∧ Even d ∧ Even e
    · exact Or.inl hall
    · refine Or.inr ⟨hev.1, hev.2, ?_⟩
      obtain ⟨μ, hlet, hdeg, hnf⟩ :=
        (isShuffleSquare_wordOfRuns_iff_of_length_eq hus (n := 5) rfl).mp hss
      have h01 : μ 0 1 = 0 := by
        by_contra hp; exact absurd (hlet 0 1 (by decide) (Nat.pos_of_ne_zero hp)) (by simp)
      have h03 : μ 0 3 = 0 := by
        by_contra hp; exact absurd (hlet 0 3 (by decide) (Nat.pos_of_ne_zero hp)) (by simp)
      have h12 : μ 1 2 = 0 := by
        by_contra hp; exact absurd (hlet 1 2 (by decide) (Nat.pos_of_ne_zero hp)) (by simp)
      have h14 : μ 1 4 = 0 := by
        by_contra hp; exact absurd (hlet 1 4 (by decide) (Nat.pos_of_ne_zero hp)) (by simp)
      have h23 : μ 2 3 = 0 := by
        by_contra hp; exact absurd (hlet 2 3 (by decide) (Nat.pos_of_ne_zero hp)) (by simp)
      have h34 : μ 3 4 = 0 := by
        by_contra hp; exact absurd (hlet 3 4 (by decide) (Nat.pos_of_ne_zero hp)) (by simp)
      have hd0 := hdeg 0
      have hd1 := hdeg 1
      have hd2 := hdeg 2
      have hd3 := hdeg 3
      have hd4 := hdeg 4
      rw [Fin.sum_univ_five, Fin.sum_univ_five] at hd0 hd1 hd2 hd3 hd4
      simp only [Fin.isValue, le_refl, ↓reduceIte,
        show (0 : Fin 5) ≤ 1 by decide, show (0 : Fin 5) ≤ 2 by decide,
        show (0 : Fin 5) ≤ 3 by decide, show (0 : Fin 5) ≤ 4 by decide,
        show (1 : Fin 5) ≤ 2 by decide, show (1 : Fin 5) ≤ 3 by decide,
        show (1 : Fin 5) ≤ 4 by decide, show (2 : Fin 5) ≤ 3 by decide,
        show (2 : Fin 5) ≤ 4 by decide, show (3 : Fin 5) ≤ 4 by decide,
        show ¬ ((1 : Fin 5) ≤ 0) by decide, show ¬ ((2 : Fin 5) ≤ 0) by decide,
        show ¬ ((3 : Fin 5) ≤ 0) by decide, show ¬ ((4 : Fin 5) ≤ 0) by decide,
        show ¬ ((2 : Fin 5) ≤ 1) by decide, show ¬ ((3 : Fin 5) ≤ 1) by decide,
        show ¬ ((4 : Fin 5) ≤ 1) by decide, show ¬ ((3 : Fin 5) ≤ 2) by decide,
        show ¬ ((4 : Fin 5) ≤ 2) by decide, show ¬ ((4 : Fin 5) ≤ 3) by decide,
        h01, h03, h12, h14, h23, h34] at hd0 hd1 hd2 hd3 hd4
      dsimp at hd0 hd1 hd2 hd3 hd4
      have h04 : μ 0 4 = 0 := by
        by_contra h04_p
        have hp04 := Nat.pos_of_ne_zero h04_p
        have h11_z : μ 1 1 = 0 := by
          by_contra hp; exact hnf 0 4 1 1 (by decide) (by decide) hp04 (Nat.pos_of_ne_zero hp)
            (by decide)
        have h13_z : μ 1 3 = 0 := by
          by_contra hp; exact hnf 0 4 1 3 (by decide) (by decide) hp04 (Nat.pos_of_ne_zero hp)
            (by decide)
        omega
      rw [h04] at hd0 hd4
      have h22 : μ 2 2 = 0 := by
        by_contra h22_p
        have hp22 := Nat.pos_of_ne_zero h22_p
        have h13_z : μ 1 3 = 0 := by
          by_contra hp; exact hnf 1 3 2 2 (by decide) (by decide) (Nat.pos_of_ne_zero hp) hp22
            (by decide)
        have h11_p : 0 < μ 1 1 := by omega
        have h33_p : 0 < μ 3 3 := by omega
        have h02_z : μ 0 2 = 0 := by
          by_contra hp; exact hnf 0 2 1 1 (by decide) (by decide) (Nat.pos_of_ne_zero hp) h11_p
            (by decide)
        have h24_z : μ 2 4 = 0 := by
          by_contra hp; exact hnf 2 4 3 3 (by decide) (by decide) (Nat.pos_of_ne_zero hp) h33_p
            (by decide)
        exact hall ⟨⟨μ 0 0, by omega⟩, ⟨μ 1 1, by omega⟩, ⟨μ 2 2, by omega⟩,
          ⟨μ 3 3, by omega⟩, ⟨μ 4 4, by omega⟩⟩
      rw [h22] at hd2
      by_cases h02_p : 0 < μ 0 2 <;> by_cases h24_p : 0 < μ 2 4
      · have h11_z : μ 1 1 = 0 := by
          by_contra hp; exact hnf 0 2 1 1 (by decide) (by decide) h02_p (Nat.pos_of_ne_zero hp)
            (by decide)
        have h33_z : μ 3 3 = 0 := by
          by_contra hp; exact hnf 2 4 3 3 (by decide) (by decide) h24_p (Nat.pos_of_ne_zero hp)
            (by decide)
        exact Or.inl ⟨by omega, by omega⟩
      · have h11_z : μ 1 1 = 0 := by
          by_contra hp; exact hnf 0 2 1 1 (by decide) (by decide) h02_p (Nat.pos_of_ne_zero hp)
            (by decide)
        exact Or.inr (Or.inl ⟨by omega, by omega, ⟨μ 4 4, by omega⟩⟩)
      · have h33_z : μ 3 3 = 0 := by
          by_contra hp; exact hnf 2 4 3 3 (by decide) (by decide) h24_p (Nat.pos_of_ne_zero hp)
            (by decide)
        exact Or.inr (Or.inr ⟨by omega, by omega, ⟨μ 0 0, by omega⟩⟩)
      · omega
  · rintro (⟨ea, eb, ec, ed, ee⟩ | ⟨hace, hbd, hcases⟩)
    · refine IsDullWord.isShuffleSquare ?_
      rw [isDullWord_iff, runs_wordOfRuns hus]
      simp [ea, eb, ec, ed, ee]
    · rcases hcases with ⟨rfl, hcae⟩ | ⟨hbd_le, hca, hee⟩ | ⟨hdb_le, hce, hea⟩
      · obtain ⟨c₁, c₂, hc12, hc1a, hc2e, ⟨ka, hka⟩, ⟨ke, hke⟩⟩ :=
          exists_split_five_runs_case_one hc he hcae hace
        let μ : Fin 5 → Fin 5 → ℕ := fun i j ↦
          if i = 0 ∧ j = 0 then ka
          else if i = 0 ∧ j = 2 then c₁
          else if i = 1 ∧ j = 3 then b
          else if i = 2 ∧ j = 4 then c₂
          else if i = 4 ∧ j = 4 then ke
          else 0
        refine (isShuffleSquare_wordOfRuns_iff_of_length_eq hus (n := 5) rfl).mpr ⟨μ, ?_, ?_, ?_⟩
        · intro i j hij hp; fin_cases i <;> fin_cases j <;> simp [μ] at hij hp ⊢
        · intro i; rw [Fin.sum_univ_five, Fin.sum_univ_five]; fin_cases i <;> simp [μ] <;> omega
        · intro i₁ j₁ i₂ j₂ h₁ h₂ hp₁ hp₂
          fin_cases i₁ <;> fin_cases j₁ <;> simp [μ] at h₁ hp₁
          all_goals fin_cases i₂ <;> fin_cases j₂ <;> simp [μ] at h₂ hp₂ ⊢
      · obtain ⟨kace, hkace⟩ := hace
        obtain ⟨kbd, hkbd⟩ := hbd
        obtain ⟨ke, hke⟩ := hee
        let μ : Fin 5 → Fin 5 → ℕ := fun i j ↦
          if i = 0 ∧ j = 0 then (a - c) / 2
          else if i = 0 ∧ j = 2 then c
          else if i = 1 ∧ j = 3 then b
          else if i = 3 ∧ j = 3 then (d - b) / 2
          else if i = 4 ∧ j = 4 then ke
          else 0
        refine (isShuffleSquare_wordOfRuns_iff_of_length_eq hus (n := 5) rfl).mpr ⟨μ, ?_, ?_, ?_⟩
        · intro i j hij hp; fin_cases i <;> fin_cases j <;> simp [μ] at hij hp ⊢
        · intro i; rw [Fin.sum_univ_five, Fin.sum_univ_five]; fin_cases i <;> simp [μ] <;> omega
        · intro i₁ j₁ i₂ j₂ h₁ h₂ hp₁ hp₂
          fin_cases i₁ <;> fin_cases j₁ <;> simp [μ] at h₁ hp₁
          all_goals fin_cases i₂ <;> fin_cases j₂ <;> simp [μ] at h₂ hp₂ ⊢
      · obtain ⟨kace, hkace⟩ := hace
        obtain ⟨kbd, hkbd⟩ := hbd
        obtain ⟨ka, hka⟩ := hea
        let μ : Fin 5 → Fin 5 → ℕ := fun i j ↦
          if i = 0 ∧ j = 0 then ka
          else if i = 1 ∧ j = 1 then (b - d) / 2
          else if i = 1 ∧ j = 3 then d
          else if i = 2 ∧ j = 4 then c
          else if i = 4 ∧ j = 4 then (e - c) / 2
          else 0
        refine (isShuffleSquare_wordOfRuns_iff_of_length_eq hus (n := 5) rfl).mpr ⟨μ, ?_, ?_, ?_⟩
        · intro i j hij hp; fin_cases i <;> fin_cases j <;> simp [μ] at hij hp ⊢
        · intro i; rw [Fin.sum_univ_five, Fin.sum_univ_five]; fin_cases i <;> simp [μ] <;> omega
        · intro i₁ j₁ i₂ j₂ h₁ h₂ hp₁ hp₂
          fin_cases i₁ <;> fin_cases j₁ <;> simp [μ] at h₁ hp₁
          all_goals fin_cases i₂ <;> fin_cases j₂ <;> simp [μ] at h₂ hp₂ ⊢

/-- **Five-Run Shuffle Square Characterization**: for positive integers $a, b, c, d, e$, not all
even, with $a + c + e$ and $b + d$ both even,
$\mathtt{1}^a\mathtt{0}^b\mathtt{1}^c\mathtt{0}^d\mathtt{1}^e$ is a shuffle square if and only if
(i) $b = d$ and $c \le a + e$, or (ii) $b \le d$, $c \le a$, and $e$ is even, or
(iii) $d \le b$, $c \le e$, and $a$ is even. -/
theorem isShuffleSquare_five_runs_iff {a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hnot_even : ¬ (Even a ∧ Even b ∧ Even c ∧ Even d ∧ Even e))
    (hace : Even (a + c + e)) (hbd : Even (b + d)) :
    IsShuffleSquare (wordOfRuns [(true, a), (false, b), (true, c), (false, d), (true, e)]) ↔
      (b = d ∧ c ≤ a + e) ∨ (b ≤ d ∧ c ≤ a ∧ Even e) ∨ (d ≤ b ∧ c ≤ e ∧ Even a) := by
  rw [isShuffleSquare_five_runs_general_iff ha hb hc hd he]
  exact ⟨fun h ↦ (h.resolve_left hnot_even).2.2, fun h ↦ Or.inr ⟨hace, hbd, h⟩⟩

/-- Sharpness witness for the "not all even" hypothesis on five-run words:
$\mathtt{1}^2\mathtt{0}^2\mathtt{1}^6\mathtt{0}^4\mathtt{1}^2$ violates conditions (i), (ii), and
(iii) ($2 \ne 4$, $6 > 2 + 2$, $6 > 2$), yet is dull and hence a shuffle square. -/
theorem isShuffleSquare_five_runs_all_even_witness :
    IsShuffleSquare (wordOfRuns [(true, 2), (false, 2), (true, 6), (false, 4), (true, 2)]) := by
  rw [isShuffleSquare_five_runs_general_iff (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  exact Or.inl ⟨⟨1, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩⟩

end Papers.arxiv_2503_22043
