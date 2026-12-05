module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Upper Bounds for Sequence
   Saturation", arXiv:2512.17683, https://arxiv.org/abs/2512.17683. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SequenceSaturation.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Greedy Sequence Saturation Algorithm and Linear Upper Bound for `abcacbc`

Formalization of the greedy saturation algorithm, the linear algorithm length conjecture, the
prefix-subsequence monotonicity observation, and the linear upper bound $\mathrm{Sat}(n, abcacbc)
= O(n)$ from Section 3.1 of Shihan Kanungo, *Upper Bounds for Sequence Saturation*
(`arXiv:2512.17683`).

## Main declarations

* `Papers.arxiv_2512_17683.IsProperInsertion`,
  `Papers.arxiv_2512_17683.seqSatAlgStep`,
  `Papers.arxiv_2512_17683.seqSatAlgInit`,
  `Papers.arxiv_2512_17683.seqSatAlgFrom`,
  `Papers.arxiv_2512_17683.seqSatAlg`:
  greedy single-letter insertion step and full saturation algorithm.
* `Papers.arxiv_2512_17683.isSeqSaturated_seqSatAlg`,
  `Papers.arxiv_2512_17683.seqSat_le_length_seqSatAlg`:
  correctness of the greedy algorithm and upper bound on $\mathrm{Sat}(n, u)$.
* `Papers.arxiv_2512_17683.SeqAlgLinearConjecture`,
  `Papers.arxiv_2512_17683.seqSatAlg_map_castSucc_sublist`,
  `Papers.arxiv_2512_17683.seqAlgLinearConjecture_of_bounded_increment`,
  `Papers.arxiv_2512_17683.seqAlgLinearConjecture_iff_amortized_bounded_increment`:
  greedy algorithm linear length conjecture and subsequence
  embedding $s(n, u) \prec s(n + 1, u)$.
* `Papers.arxiv_2512_17683.patternAbcacbc`,
  `Papers.arxiv_2512_17683.seqAbcacbc`,
  `Papers.arxiv_2512_17683.isSeqSaturated_seqAbcacbc`,
  `Papers.arxiv_2512_17683.seqSat_patternAbcacbc_le`,
  `Papers.arxiv_2512_17683.seqSat_patternAbcacbc_isBigO`:
  explicit $(5n - 9)$-length $abcacbc$-saturated sequence for $n \ge 6$
  and proof that $\mathrm{Sat}(n, abcacbc) = O(n)$.
-/

public section

namespace Papers.arxiv_2512_17683

open Combinatorics.SequenceSaturation
open scoped List

/-! ### 1. Greedy Saturation Algorithm -/

section Algorithm

/-- Letter `x : Fin n` can be properly inserted at position `i : Fin (s.length + 1)` into `s`
relative to pattern `u` if the resulting sequence is `r`-sparse (`r = distinctLetterCount u`) and
avoids `u`. -/
@[expose] def IsProperInsertion {n : ℕ} {β : Type*} (u : List β) (s : List (Fin n))
    (i : Fin (s.length + 1)) (x : Fin n) : Prop :=
  IsRSparse (distinctLetterCount u) (insertAt s i x) ∧ AvoidsSeq (insertAt s i x) u

theorem isProperInsertion_def {n : ℕ} {β : Type*} (u : List β) (s : List (Fin n))
    (i : Fin (s.length + 1)) (x : Fin n) :
    IsProperInsertion u s i x =
      (IsRSparse (distinctLetterCount u) (insertAt s i x) ∧ AvoidsSeq (insertAt s i x) u) :=
  rfl

@[simp, grind =]
theorem isProperInsertion_iff {n : ℕ} {β : Type*} {u : List β} {s : List (Fin n)}
    {i : Fin (s.length + 1)} {x : Fin n} :
    IsProperInsertion u s i x ↔
      IsRSparse (distinctLetterCount u) (insertAt s i x) ∧ AvoidsSeq (insertAt s i x) u :=
  Iff.rfl

/-- One greedy insertion step: choose the smallest letter `x : Fin n` and leftmost insertion
index `i : Fin (s.length + 1)` admitting a proper insertion into `s`, or return `none` if none
exists. -/
noncomputable def seqSatAlgStep (n : ℕ) {β : Type*} (u : List β) (s : List (Fin n)) :
    Option (List (Fin n)) := by
  classical
  exact (List.finRange n).findSome? fun x ↦
    ((List.finRange (s.length + 1)).find? fun i ↦ IsProperInsertion u s i x).map fun i ↦
      insertAt s i x

private lemma finRange_lt_of_append {n : ℕ} {l₁ l₂ : List (Fin n)} {x : Fin n}
    (hsplit : List.finRange n = l₁ ++ x :: l₂) :
    (∀ z ∈ l₁, z < x) ∧ (∀ z ∈ l₂, x < z) := by
  have hsorted : (l₁ ++ x :: l₂).Pairwise (· < ·) := hsplit ▸ List.pairwise_lt_finRange n
  rw [List.pairwise_append] at hsorted
  refine ⟨fun z hz ↦ hsorted.2.2 z hz x List.mem_cons_self, fun z hz ↦ ?_⟩
  exact (List.pairwise_cons.mp hsorted.2.1).1 z hz

theorem seqSatAlgStep_eq_none_iff {n : ℕ} {β : Type*} {u : List β} {s : List (Fin n)} :
    seqSatAlgStep n u s = none ↔
      ∀ (x : Fin n) (i : Fin (s.length + 1)), ¬ IsProperInsertion u s i x := by
  classical
  simp only [seqSatAlgStep, List.findSome?_eq_none_iff, List.mem_finRange, forall_true_left,
    Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]

theorem seqSatAlgStep_eq_some_iff {n : ℕ} {β : Type*} {u : List β} {s s' : List (Fin n)} :
    seqSatAlgStep n u s = some s' ↔
      ∃ (x : Fin n) (i : Fin (s.length + 1)),
        IsProperInsertion u s i x ∧
        (∀ y : Fin n, y < x → ∀ j : Fin (s.length + 1), ¬ IsProperInsertion u s j y) ∧
        (∀ j : Fin (s.length + 1), j < i → ¬ IsProperInsertion u s j x) ∧
        s' = insertAt s i x := by
  classical
  simp only [seqSatAlgStep, List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨l₁, x, l₂, hsplit, hfind, hprev⟩
    simp only [Option.map_eq_some_iff, List.find?_eq_some_iff_append, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hfind
    obtain ⟨i, ⟨hi_prop, as, bs, hsplit_i, hi_min⟩, rfl⟩ := hfind
    obtain ⟨hlt_l₁, hgt_l₂⟩ := finRange_lt_of_append hsplit
    obtain ⟨hlt_as, _⟩ := finRange_lt_of_append hsplit_i
    refine ⟨x, i, hi_prop, fun y hy j hj ↦ ?_, fun j hj hprop ↦ ?_, rfl⟩
    · have hy_mem : y ∈ l₁ := by
        have hmem : y ∈ l₁ ++ x :: l₂ := hsplit ▸ List.mem_finRange y
        rcases List.mem_append.mp hmem with h1 | h2
        · exact h1
        · exfalso
          rcases List.mem_cons.mp h2 with rfl | h2'
          · exact lt_irrefl _ hy
          · exact Nat.lt_asymm hy (hgt_l₂ y h2')
      have hnone := hprev y hy_mem
      simp only [Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq] at hnone
      exact hnone j (List.mem_finRange j) hj
    · have hj_mem : j ∈ as := by
        have hmem : j ∈ as ++ i :: bs := hsplit_i ▸ List.mem_finRange j
        rcases List.mem_append.mp hmem with h1 | h2
        · exact h1
        · exfalso
          rcases List.mem_cons.mp h2 with rfl | h2'
          · exact lt_irrefl _ hj
          · obtain ⟨_, hgt_bs⟩ := finRange_lt_of_append hsplit_i
            exact Nat.lt_asymm hj (hgt_bs j h2')
      exact hi_min j hj_mem hprop
  · rintro ⟨x, i, hi_prop, hx_min, hi_min, rfl⟩
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem (List.mem_finRange x)
    obtain ⟨as, bs, hsplit_i⟩ := List.append_of_mem (List.mem_finRange i)
    obtain ⟨hlt_l₁, _⟩ := finRange_lt_of_append hsplit
    obtain ⟨hlt_as, _⟩ := finRange_lt_of_append hsplit_i
    refine ⟨l₁, x, l₂, hsplit, ?_, fun y hy ↦ ?_⟩
    · simp only [Option.map_eq_some_iff, List.find?_eq_some_iff_append, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨i, ⟨hi_prop, as, bs, hsplit_i, fun j hj ↦ hi_min j (hlt_as j hj)⟩, rfl⟩
    · simp only [Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
      exact fun j _ ↦ hx_min y (hlt_l₁ y hy) j

/-- Initial sequence `0, 1, ..., min n (r - 1) - 1` of the greedy saturation algorithm. -/
@[expose] noncomputable def seqSatAlgInit (n : ℕ) {β : Type*} (u : List β) : List (Fin n) :=
  List.ofFn fun i : Fin (min n (distinctLetterCount u - 1)) ↦
    ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)⟩

theorem seqSatAlgInit_def (n : ℕ) {β : Type*} (u : List β) :
    seqSatAlgInit n u =
      List.ofFn fun i : Fin (min n (distinctLetterCount u - 1)) ↦
        ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)⟩ :=
  rfl

@[simp, grind =]
theorem length_seqSatAlgInit (n : ℕ) {β : Type*} (u : List β) :
    (seqSatAlgInit n u).length = min n (distinctLetterCount u - 1) := by
  simp [seqSatAlgInit]

theorem nodup_seqSatAlgInit (n : ℕ) {β : Type*} (u : List β) :
    (seqSatAlgInit n u).Nodup := by
  rw [seqSatAlgInit, List.nodup_ofFn]
  intro i j hij
  exact Fin.ext (by simpa using congrArg Fin.val hij)

theorem isRSparse_seqSatAlgInit (n : ℕ) {β : Type*} (u : List β) :
    IsRSparse (distinctLetterCount u) (seqSatAlgInit n u) :=
  fun _ ↦ ((nodup_seqSatAlgInit n u).drop).take

theorem avoidsSeq_seqSatAlgInit (n : ℕ) {β : Type*} {u : List β} (hu : u ≠ []) :
    AvoidsSeq (seqSatAlgInit n u) u := by
  apply avoidsSeq_of_length_lt
  rw [length_seqSatAlgInit]
  have hpos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu
  have hlen_u : distinctLetterCount u ≤ u.length := distinctLetterCount_le_length u
  have hle : min n (distinctLetterCount u - 1) ≤ distinctLetterCount u - 1 := Nat.min_le_right _ _
  omega

/-- Iterate `seqSatAlgStep` for at most `fuel` steps starting from `s`. -/
@[expose] noncomputable def seqSatAlgFrom (n : ℕ) {β : Type*} (u : List β) :
    ℕ → List (Fin n) → List (Fin n)
  | 0, s => s
  | fuel + 1, s =>
    match seqSatAlgStep n u s with
    | none => s
    | some s' => seqSatAlgFrom n u fuel s'

@[simp]
theorem seqSatAlgFrom_zero (n : ℕ) {β : Type*} (u : List β) (s : List (Fin n)) :
    seqSatAlgFrom n u 0 s = s := rfl

theorem seqSatAlgFrom_succ (n : ℕ) {β : Type*} (u : List β) (fuel : ℕ) (s : List (Fin n)) :
    seqSatAlgFrom n u (fuel + 1) s =
      match seqSatAlgStep n u s with
      | none => s
      | some s' => seqSatAlgFrom n u fuel s' := rfl

theorem seqSatAlgFrom_of_step_eq_none {n : ℕ} {β : Type*} {u : List β} {s : List (Fin n)}
    (hnone : seqSatAlgStep n u s = none) (fuel : ℕ) :
    seqSatAlgFrom n u fuel s = s := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [seqSatAlgFrom_succ, hnone]

theorem sublist_seqSatAlgFrom (n : ℕ) {β : Type*} (u : List β) :
    ∀ (fuel : ℕ) (s : List (Fin n)), s <+ seqSatAlgFrom n u fuel s
  | 0, s => List.Sublist.refl s
  | fuel + 1, s => by
    rw [seqSatAlgFrom_succ]
    cases hstep : seqSatAlgStep n u s with
    | none => exact List.Sublist.refl s
    | some s' =>
      obtain ⟨x, i, _, _, _, rfl⟩ := seqSatAlgStep_eq_some_iff.mp hstep
      exact (sublist_insertAt s i x).trans (sublist_seqSatAlgFrom n u fuel _)

private theorem valid_seqSatAlgFrom {n : ℕ} {β : Type*} {u : List β} :
    ∀ (fuel : ℕ) {s : List (Fin n)},
      IsRSparse (distinctLetterCount u) s → AvoidsSeq s u →
      IsRSparse (distinctLetterCount u) (seqSatAlgFrom n u fuel s) ∧
        AvoidsSeq (seqSatAlgFrom n u fuel s) u
  | 0, _, hsp, hav => ⟨hsp, hav⟩
  | fuel + 1, s, hsp, hav => by
    rw [seqSatAlgFrom_succ]
    cases hstep : seqSatAlgStep n u s with
    | none => exact ⟨hsp, hav⟩
    | some s' =>
      obtain ⟨x, i, hprop, _, _, rfl⟩ := seqSatAlgStep_eq_some_iff.mp hstep
      exact valid_seqSatAlgFrom fuel hprop.1 hprop.2

private theorem step_seqSatAlgFrom_eq_none {n : ℕ} {β : Type*} {u : List β} (hu : u ≠ []) :
    ∀ (fuel : ℕ) {s : List (Fin n)},
      IsRSparse (distinctLetterCount u) s → AvoidsSeq s u →
      seqEx n u + 1 ≤ s.length + fuel →
      seqSatAlgStep n u (seqSatAlgFrom n u fuel s) = none
  | 0, s, hsp, hav, hfuel => by
    exfalso
    have hle := length_le_seqEx hu hsp hav
    omega
  | fuel + 1, s, hsp, hav, hfuel => by
    rw [seqSatAlgFrom_succ]
    cases hstep : seqSatAlgStep n u s with
    | none => exact hstep
    | some s' =>
      obtain ⟨x, i, hprop, _, _, rfl⟩ := seqSatAlgStep_eq_some_iff.mp hstep
      apply step_seqSatAlgFrom_eq_none hu fuel hprop.1 hprop.2
      rw [length_insertAt]
      omega

theorem seqSatAlgStep_eq_none_iff_isSeqSaturated {n : ℕ} {β : Type*} {u : List β}
    {s : List (Fin n)} (hsp : IsRSparse (distinctLetterCount u) s) (hav : AvoidsSeq s u) :
    seqSatAlgStep n u s = none ↔ IsSeqSaturated Set.univ u s := by
  rw [seqSatAlgStep_eq_none_iff, isSeqSaturated_iff, isSeqSemisaturated_iff]
  refine ⟨fun h ↦ ⟨⟨hsp, fun _ _ ↦ trivial, fun i x _ ↦ ?_⟩, hav⟩,
    fun ⟨⟨_, _, hsat⟩, _⟩ x i hprop ↦ ?_⟩
  · have hnot := h x i
    rw [isProperInsertion_iff, not_and_or, avoidsSeq_iff_not_containsSeqCopy, not_not] at hnot
    exact hnot
  · rcases hsat i x trivial with hnotsp | hcont
    · exact hnotsp hprop.1
    · exact hprop.2 hcont

/-- Output `s(n, u)` of the greedy sequence saturation algorithm. -/
@[expose] noncomputable def seqSatAlg (n : ℕ) {β : Type*} (u : List β) : List (Fin n) :=
  seqSatAlgFrom n u (seqEx n u + 1) (seqSatAlgInit n u)

theorem seqSatAlg_def (n : ℕ) {β : Type*} (u : List β) :
    seqSatAlg n u = seqSatAlgFrom n u (seqEx n u + 1) (seqSatAlgInit n u) :=
  rfl

/-- For every `n` and nonempty pattern `u`, `seqSatAlg n u` is `u`-saturated over `Fin n`. -/
theorem isSeqSaturated_seqSatAlg (n : ℕ) {β : Type*} {u : List β} (hu : u ≠ []) :
    IsSeqSaturated Set.univ u (seqSatAlg n u) := by
  have hsp0 := isRSparse_seqSatAlgInit n u
  have hav0 := avoidsSeq_seqSatAlgInit n hu
  have hvalid := valid_seqSatAlgFrom (seqEx n u + 1) hsp0 hav0
  have hnone := step_seqSatAlgFrom_eq_none hu (seqEx n u + 1) hsp0 hav0 (by omega)
  exact (seqSatAlgStep_eq_none_iff_isSeqSaturated hvalid.1 hvalid.2).mp hnone

/-- Upper bound `Sat(n, u) ≤ |s(n, u)|` from the greedy saturation algorithm. -/
theorem seqSat_le_length_seqSatAlg (n : ℕ) {β : Type*} {u : List β} (hu : u ≠ []) :
    seqSat n u ≤ (seqSatAlg n u).length :=
  seqSat_le_length_of_isSeqSaturated (isSeqSaturated_seqSatAlg n hu)

@[simp]
theorem seqSatAlg_zero {β : Type*} (u : List β) : seqSatAlg 0 u = [] := by
  have hinit : seqSatAlgInit 0 u = [] := List.eq_nil_of_length_eq_zero (by simp)
  have hstep : seqSatAlgStep 0 u [] = none :=
    seqSatAlgStep_eq_none_iff.mpr fun x _ ↦ Fin.elim0 x
  rw [seqSatAlg_def, hinit, seqSatAlgFrom_of_step_eq_none hstep]

@[simp]
theorem seqSatAlg_nil (n : ℕ) {β : Type*} : seqSatAlg n ([] : List β) = [] := by
  have hinit : seqSatAlgInit n ([] : List β) = [] := List.eq_nil_of_length_eq_zero (by simp)
  have hstep : seqSatAlgStep n ([] : List β) [] = none :=
    seqSatAlgStep_eq_none_iff.mpr fun x i hprop ↦
      not_avoidsSeq_nil_right (insertAt [] i x) hprop.2
  rw [seqSatAlg_def, hinit, seqSatAlgFrom_of_step_eq_none hstep]

end Algorithm

/-! ### 2. Linear Algorithm Length Conjecture and Prefix Subsequence Monotonicity -/

section ConjectureAndSubsequence

/-- **Algorithm Linear Length Conjecture**: for every sequence `u`,
the length of the greedy saturated sequence `s(n, u)` grows at most linearly in `n`. -/
@[expose] def SeqAlgLinearConjecture : Prop :=
  ∀ u : List ℕ,
    (fun n : ℕ ↦ ((seqSatAlg n u).length : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))

theorem seqAlgLinearConjecture_def :
    SeqAlgLinearConjecture =
      ∀ u : List ℕ,
        (fun n : ℕ ↦ ((seqSatAlg n u).length : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  rfl

@[simp, grind =]
theorem seqAlgLinearConjecture_iff :
    SeqAlgLinearConjecture ↔
      ∀ u : List ℕ,
        (fun n : ℕ ↦ ((seqSatAlg n u).length : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  Iff.rfl

private theorem seqEx_le_seqEx_succ {n : ℕ} {β : Type*} {u : List β} (hu : u ≠ []) :
    seqEx n u ≤ seqEx (n + 1) u := by
  obtain ⟨s, hlen, hsp, hav⟩ := exists_isRSparse_avoidsSeq_length_eq_seqEx (n := n) hu
  have hinj : Set.InjOn (Fin.castSucc : Fin n → Fin (n + 1)) {x | x ∈ s} :=
    fun _ _ _ _ h ↦ Fin.castSucc_injective n h
  have hsp' : IsRSparse (distinctLetterCount u) (s.map Fin.castSucc) := hsp.map_of_injOn hinj
  have hav' : AvoidsSeq (s.map Fin.castSucc) u := (avoidsSeq_map_of_injOn hinj).mpr hav
  rw [← hlen, ← List.length_map (f := Fin.castSucc)]
  exact length_le_seqEx hu hsp' hav'

private theorem isProperInsertion_map_castSucc_iff {n : ℕ} {β : Type*} {u : List β}
    {s : List (Fin n)} {i : Fin (s.length + 1)} {x : Fin n} :
    IsProperInsertion u (s.map Fin.castSucc) (i.cast (by simp)) (Fin.castSucc x) ↔
      IsProperInsertion u s i x := by
  have hins :
      insertAt (s.map Fin.castSucc) (i.cast (by simp)) (Fin.castSucc x) =
        (insertAt s i x).map Fin.castSucc := by
    rw [insertAt_map]
    rfl
  have hinj : Set.InjOn (Fin.castSucc : Fin n → Fin (n + 1)) {y | y ∈ insertAt s i x} :=
    fun _ _ _ _ h ↦ Fin.castSucc_injective n h
  rw [isProperInsertion_iff, isProperInsertion_iff, hins, avoidsSeq_map_of_injOn hinj]
  refine and_congr_left' ⟨fun h ↦ h.of_isSeqIso
      (isSeqIso_map_of_injective (Fin.castSucc_injective n) _).symm,
    fun h ↦ h.map_of_injOn hinj⟩

private theorem seqSatAlgStep_map_castSucc_of_eq_some {n : ℕ} {β : Type*} {u : List β}
    {s s' : List (Fin n)} (hstep : seqSatAlgStep n u s = some s') :
    seqSatAlgStep (n + 1) u (s.map Fin.castSucc) = some (s'.map Fin.castSucc) := by
  obtain ⟨x, i, hi_prop, hx_min, hi_min, rfl⟩ := seqSatAlgStep_eq_some_iff.mp hstep
  rw [seqSatAlgStep_eq_some_iff]
  refine ⟨Fin.castSucc x, i.cast (by simp),
    isProperInsertion_map_castSucc_iff.mpr hi_prop, fun y hy j hprop ↦ ?_,
    fun j hj hprop ↦ ?_, by rw [insertAt_map]; rfl⟩
  · have hylt : y.1 < n := lt_trans hy x.isLt
    have hjlt : j.1 < s.length + 1 := by simpa using j.isLt
    let y₀ : Fin n := ⟨y.1, hylt⟩
    let j₀ : Fin (s.length + 1) := ⟨j.1, hjlt⟩
    have hy_eq : Fin.castSucc y₀ = y := Fin.ext rfl
    have hj_eq : j₀.cast (by simp) = j := Fin.ext rfl
    rw [← hy_eq, ← hj_eq, isProperInsertion_map_castSucc_iff] at hprop
    exact hx_min y₀ hy j₀ hprop
  · have hjlt : j.1 < s.length + 1 := by simpa using j.isLt
    let j₀ : Fin (s.length + 1) := ⟨j.1, hjlt⟩
    have hj_eq : j₀.cast (by simp) = j := Fin.ext rfl
    rw [← hj_eq, isProperInsertion_map_castSucc_iff] at hprop
    exact hi_min j₀ hj hprop

private theorem seqSatAlgFrom_map_castSucc_sublist {n : ℕ} {β : Type*} {u : List β} :
    ∀ (fuel₁ fuel₂ : ℕ) (s : List (Fin n)), fuel₁ ≤ fuel₂ →
      (seqSatAlgFrom n u fuel₁ s).map Fin.castSucc <+
        seqSatAlgFrom (n + 1) u fuel₂ (s.map Fin.castSucc)
  | 0, fuel₂, s, _ => by
    simpa using sublist_seqSatAlgFrom (n + 1) u fuel₂ (s.map Fin.castSucc)
  | fuel₁ + 1, 0, _, hle => by omega
  | fuel₁ + 1, fuel₂ + 1, s, hle => by
    rw [seqSatAlgFrom_succ]
    cases hstep : seqSatAlgStep n u s with
    | none =>
      simpa using sublist_seqSatAlgFrom (n + 1) u (fuel₂ + 1) (s.map Fin.castSucc)
    | some s' =>
      rw [seqSatAlgFrom_succ, seqSatAlgStep_map_castSucc_of_eq_some hstep]
      exact seqSatAlgFrom_map_castSucc_sublist fuel₁ fuel₂ s' (by omega)

/-- **Prefix Subsequence Observation (L373)**: in generating `s(n + 1, u)`, right before the new
letter `n` (`Fin.last n`) is first inserted, the sequence coincides with `s(n, u)`; consequently
`s(n, u)` embeds as a scattered subsequence of `s(n + 1, u)`. -/
theorem seqSatAlg_map_castSucc_sublist (n : ℕ) {β : Type*} {u : List β} (hu : u ≠ []) :
    (seqSatAlg n u).map Fin.castSucc <+ seqSatAlg (n + 1) u := by
  by_cases hnr : distinctLetterCount u - 1 ≤ n
  · have hinit : seqSatAlgInit (n + 1) u = (seqSatAlgInit n u).map Fin.castSucc := by
      refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
      simp [seqSatAlgInit]
    rw [seqSatAlg_def, seqSatAlg_def, hinit]
    exact seqSatAlgFrom_map_castSucc_sublist _ _ _
      (Nat.add_le_add_right (seqEx_le_seqEx_succ hu) 1)
  · have hstep : seqSatAlgStep n u (seqSatAlgInit n u) = none := by
      rw [seqSatAlgStep_eq_none_iff]
      intro x i hprop
      have hlen_le : (insertAt (seqSatAlgInit n u) i x).length ≤ distinctLetterCount u := by
        rw [length_insertAt, length_seqSatAlgInit]
        omega
      have hnd := (isRSparse_iff_nodup_of_length_le hlen_le).mp hprop.1
      have hx_mem : x ∈ seqSatAlgInit n u := by
        rw [List.mem_iff_getElem]
        refine ⟨x.1, ?_, by simp [seqSatAlgInit]⟩
        rw [length_seqSatAlgInit]
        have := x.isLt
        omega
      rw [insertAt_def, List.nodup_append, List.nodup_cons] at hnd
      rcases hnd with ⟨_, ⟨hx_not_drop, _⟩, hdisj⟩
      rw [← List.take_append_drop i.1 (seqSatAlgInit n u), List.mem_append] at hx_mem
      rcases hx_mem with hx_take | hx_drop
      · exact hdisj x hx_take x List.mem_cons_self rfl
      · exact hx_not_drop hx_drop
    have hinit_sub : (seqSatAlgInit n u).map Fin.castSucc <+ seqSatAlgInit (n + 1) u := by
      have htake : (seqSatAlgInit (n + 1) u).take n = (seqSatAlgInit n u).map Fin.castSucc := by
        refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
        simp [seqSatAlgInit]
      rw [← htake]
      exact List.take_sublist n _
    rw [seqSatAlg_def, seqSatAlgFrom_of_step_eq_none hstep, seqSatAlg_def]
    exact hinit_sub.trans (sublist_seqSatAlgFrom (n + 1) u _ _)

/-- Uniformly bounded single-step increments `|s(n + 1, u)| - |s(n, u)| ≤ C` imply
`SeqAlgLinearConjecture`. -/
theorem seqAlgLinearConjecture_of_bounded_increment
    (h : ∀ u : List ℕ, ∃ C : ℕ, ∀ n : ℕ,
      (seqSatAlg (n + 1) u).length - (seqSatAlg n u).length ≤ C) :
    SeqAlgLinearConjecture := by
  intro u
  obtain ⟨C, hC⟩ := h u
  rw [isBigO_nat_iff_exists_linear_bound (by simp)]
  refine ⟨C, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := hC n
    have hmul : C * (n + 1) = C * n + C := by ring
    omega

/-- Because `|s(n, u)| ≤ |s(n + 1, u)|` and `|s(0, u)| = 0`, `SeqAlgLinearConjecture` is
equivalent to amortized `O(1)` letter insertions per alphabet increment (`∑_{n < N} (|s(n+1,u)| -
|s(n,u)|) ≤ C * N`). -/
theorem seqAlgLinearConjecture_iff_amortized_bounded_increment :
    SeqAlgLinearConjecture ↔
      ∀ u : List ℕ, ∃ C : ℕ, ∀ N : ℕ,
        (∑ n ∈ Finset.range N, ((seqSatAlg (n + 1) u).length - (seqSatAlg n u).length)) ≤
          C * N := by
  refine forall_congr' fun u ↦ ?_
  rw [isBigO_nat_iff_exists_linear_bound (by simp)]
  refine exists_congr fun C ↦ forall_congr' fun N ↦ ?_
  have htel :
      (∑ n ∈ Finset.range N, ((seqSatAlg (n + 1) u).length - (seqSatAlg n u).length)) =
        (seqSatAlg N u).length := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hle : (seqSatAlg N u).length ≤ (seqSatAlg (N + 1) u).length := by
        by_cases hu : u = []
        · subst hu; simp
        · simpa using (seqSatAlg_map_castSucc_sublist N hu).length_le
      omega
  rw [htel]

end ConjectureAndSubsequence

/-! ### 3. Linear Upper Bound $\mathrm{Sat}(n, abcacbc) = O(n)$ -/

section AbcacbcSaturation

/-- The minimally nonlinear 3-letter pattern `abcacbc` encoded over `Fin 3` (`a=0, b=1, c=2`). -/
@[expose] def patternAbcacbc : List (Fin 3) := [0, 1, 2, 0, 2, 1, 2]

theorem patternAbcacbc_def : patternAbcacbc = [0, 1, 2, 0, 2, 1, 2] := rfl

@[simp]
theorem patternAbcacbc_ne_nil : patternAbcacbc ≠ [] := by decide

@[simp]
theorem length_patternAbcacbc : patternAbcacbc.length = 7 := rfl

@[simp]
theorem distinctLetterCount_patternAbcacbc : distinctLetterCount patternAbcacbc = 3 := by
  rw [distinctLetterCount_eq_toFinset_card]
  decide

/-- Explicit `abcacbc`-saturated sequence of length `5 * n - 9` over `Fin n` for `n ≥ 6`
(`\label{fig: abcacbc}`, L248):
`(0, 1, n - 1) ... (0, 1, 2) (0, 1, 2) (0, 1) ++ [n - 1, ..., 3] ++ [5, ..., n - 1]`. -/
@[expose] def seqAbcacbc (n : ℕ) : List (Fin n) :=
  if hn : 6 ≤ n then
    List.ofFn fun idx : Fin (5 * n - 9) ↦
      if idx.1 < 3 * n - 6 then
        if idx.1 % 3 = 0 then ⟨0, by omega⟩
        else if idx.1 % 3 = 1 then ⟨1, by omega⟩
        else ⟨n - 1 - idx.1 / 3, by omega⟩
      else if idx.1 < 3 * n - 3 then
        if idx.1 % 3 = 0 then ⟨0, by omega⟩
        else if idx.1 % 3 = 1 then ⟨1, by omega⟩
        else ⟨2, by omega⟩
      else if idx.1 < 3 * n - 1 then
        if idx.1 = 3 * n - 3 then ⟨0, by omega⟩
        else ⟨1, by omega⟩
      else if idx.1 < 4 * n - 4 then
        ⟨n - 1 - (idx.1 - (3 * n - 1)), by omega⟩
      else
        ⟨5 + (idx.1 - (4 * n - 4)), by omega⟩
  else
    []

theorem seqAbcacbc_def (n : ℕ) :
    seqAbcacbc n =
      if hn : 6 ≤ n then
        List.ofFn fun idx : Fin (5 * n - 9) ↦
          if idx.1 < 3 * n - 6 then
            if idx.1 % 3 = 0 then ⟨0, by omega⟩
            else if idx.1 % 3 = 1 then ⟨1, by omega⟩
            else ⟨n - 1 - idx.1 / 3, by omega⟩
          else if idx.1 < 3 * n - 3 then
            if idx.1 % 3 = 0 then ⟨0, by omega⟩
            else if idx.1 % 3 = 1 then ⟨1, by omega⟩
            else ⟨2, by omega⟩
          else if idx.1 < 3 * n - 1 then
            if idx.1 = 3 * n - 3 then ⟨0, by omega⟩
            else ⟨1, by omega⟩
          else if idx.1 < 4 * n - 4 then
            ⟨n - 1 - (idx.1 - (3 * n - 1)), by omega⟩
          else
            ⟨5 + (idx.1 - (4 * n - 4)), by omega⟩
      else
        [] :=
  rfl

@[simp]
theorem length_seqAbcacbc {n : ℕ} (hn : 6 ≤ n) : (seqAbcacbc n).length = 5 * n - 9 := by
  simp [seqAbcacbc, hn]

private lemma getElem_seqAbcacbc_region1_mod0 {n idx : ℕ} (hn : 6 ≤ n) (h1 : idx < 3 * n - 6)
    (hm : idx % 3 = 0) (hi : idx < (seqAbcacbc n).length := by rw [length_seqAbcacbc hn]; omega) :
    ((seqAbcacbc n)[idx]'hi).1 = 0 := by
  simp [seqAbcacbc, hn, h1, hm]

private lemma getElem_seqAbcacbc_region1_mod1 {n idx : ℕ} (hn : 6 ≤ n) (h1 : idx < 3 * n - 6)
    (hm : idx % 3 = 1) (hi : idx < (seqAbcacbc n).length := by rw [length_seqAbcacbc hn]; omega) :
    ((seqAbcacbc n)[idx]'hi).1 = 1 := by
  simp [seqAbcacbc, hn, h1, hm]

private lemma getElem_seqAbcacbc_region1_mod2 {n idx : ℕ} (hn : 6 ≤ n) (h1 : idx < 3 * n - 6)
    (hm : idx % 3 = 2) (hi : idx < (seqAbcacbc n).length := by rw [length_seqAbcacbc hn]; omega) :
    ((seqAbcacbc n)[idx]'hi).1 = n - 1 - idx / 3 := by
  simp [seqAbcacbc, hn, h1, hm]

private lemma getElem_seqAbcacbc_region2 {n idx : ℕ} (hn : 6 ≤ n)
    (hlo : 3 * n - 6 ≤ idx) (hhi : idx < 3 * n - 3)
    (hi : idx < (seqAbcacbc n).length := by rw [length_seqAbcacbc hn]; omega) :
    ((seqAbcacbc n)[idx]'hi).1 = idx - (3 * n - 6) := by
  rcases (by omega : idx = 3 * n - 6 ∨ idx = 3 * n - 5 ∨ idx = 3 * n - 4) with rfl | rfl | rfl <;>
    (simp only [seqAbcacbc, hn, ↓reduceDIte, List.getElem_ofFn]; split_ifs <;> dsimp only <;> omega)

private lemma getElem_seqAbcacbc_region3 {n idx : ℕ} (hn : 6 ≤ n)
    (hlo : 3 * n - 3 ≤ idx) (hhi : idx < 3 * n - 1)
    (hi : idx < (seqAbcacbc n).length := by rw [length_seqAbcacbc hn]; omega) :
    ((seqAbcacbc n)[idx]'hi).1 = idx - (3 * n - 3) := by
  have h1 : ¬ idx < 3 * n - 6 := by omega
  have h2 : ¬ idx < 3 * n - 3 := by omega
  simp only [seqAbcacbc, hn, ↓reduceDIte, List.getElem_ofFn, h1, h2, hhi]
  split_ifs <;> dsimp only <;> omega

private lemma getElem_seqAbcacbc_region4 {n idx : ℕ} (hn : 6 ≤ n)
    (hlo : 3 * n - 1 ≤ idx) (hhi : idx < 4 * n - 4)
    (hi : idx < (seqAbcacbc n).length := by rw [length_seqAbcacbc hn]; omega) :
    ((seqAbcacbc n)[idx]'hi).1 = n - 1 - (idx - (3 * n - 1)) := by
  have h1 : ¬ idx < 3 * n - 6 := by omega
  have h2 : ¬ idx < 3 * n - 3 := by omega
  have h3 : ¬ idx < 3 * n - 1 := by omega
  simp [seqAbcacbc, hn, h1, h2, h3, hhi]

private lemma getElem_seqAbcacbc_region5 {n idx : ℕ} (hn : 6 ≤ n)
    (hlo : 4 * n - 4 ≤ idx) (hhi : idx < 5 * n - 9)
    (hi : idx < (seqAbcacbc n).length := by rw [length_seqAbcacbc hn]; omega) :
    ((seqAbcacbc n)[idx]'hi).1 = 5 + (idx - (4 * n - 4)) := by
  have h1 : ¬ idx < 3 * n - 6 := by omega
  have h2 : ¬ idx < 3 * n - 3 := by omega
  have h3 : ¬ idx < 3 * n - 1 := by omega
  have h4 : ¬ idx < 4 * n - 4 := by omega
  simp [seqAbcacbc, hn, h1, h2, h3, h4]

private lemma seqAbcacbc_prefix_mod {n idx : ℕ} (hn : 6 ≤ n) (hpre : idx < 3 * n - 1)
    (hi : idx < (seqAbcacbc n).length) :
    (idx % 3 = 0 ∧ ((seqAbcacbc n)[idx]'hi).1 = 0) ∨
    (idx % 3 = 1 ∧ ((seqAbcacbc n)[idx]'hi).1 = 1) ∨
    (idx % 3 = 2 ∧ 2 ≤ ((seqAbcacbc n)[idx]'hi).1) := by
  by_cases h1 : idx < 3 * n - 6
  · rcases (by omega : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2) with h0 | h1m | h2m
    · exact Or.inl ⟨h0, getElem_seqAbcacbc_region1_mod0 hn h1 h0 hi⟩
    · exact Or.inr (Or.inl ⟨h1m, getElem_seqAbcacbc_region1_mod1 hn h1 h1m hi⟩)
    · refine Or.inr (Or.inr ⟨h2m, ?_⟩)
      rw [getElem_seqAbcacbc_region1_mod2 hn h1 h2m hi]
      omega
  · by_cases h2 : idx < 3 * n - 3
    · have hv := getElem_seqAbcacbc_region2 hn (by omega) h2 hi
      rcases (by omega : idx = 3 * n - 6 ∨ idx = 3 * n - 5 ∨ idx = 3 * n - 4) with rfl | rfl | rfl
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · have hv := getElem_seqAbcacbc_region3 hn (by omega) hpre hi
      rcases (by omega : idx = 3 * n - 3 ∨ idx = 3 * n - 2) with rfl | rfl
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

private lemma isRSparse_seqAbcacbc {n : ℕ} (hn : 6 ≤ n) : IsRSparse 3 (seqAbcacbc n) := by
  rw [isRSparse_iff_forall_lt]
  intro i j hij hdiff heq
  have hi_lt : i.1 < 5 * n - 9 := by simpa [length_seqAbcacbc hn] using i.isLt
  have hj_lt : j.1 < 5 * n - 9 := by simpa [length_seqAbcacbc hn] using j.isLt
  have hval : ((seqAbcacbc n)[i.1]'i.isLt).1 = ((seqAbcacbc n)[j.1]'j.isLt).1 :=
    congrArg Fin.val heq
  have hij' : i.1 < j.1 := hij
  have hdiff' : j.1 - i.1 < 3 := hdiff
  by_cases hj_pre : j.1 < 3 * n - 1
  · have hmi := seqAbcacbc_prefix_mod hn (by omega) i.isLt
    have hmj := seqAbcacbc_prefix_mod hn hj_pre j.isLt
    rcases hmi with ⟨_, hvi⟩ | ⟨_, hvi⟩ | ⟨_, hvi⟩ <;>
      rcases hmj with ⟨_, hvj⟩ | ⟨_, hvj⟩ | ⟨_, hvj⟩ <;> omega
  · by_cases hi_pre : i.1 < 3 * n - 1
    · have hmi := seqAbcacbc_prefix_mod hn hi_pre i.isLt
      have hvj := getElem_seqAbcacbc_region4 hn (by omega) (by omega) j.isLt
      rcases hmi with ⟨_, hvi⟩ | ⟨_, hvi⟩ | ⟨_, hvi⟩ <;> omega
    · by_cases hj_r4 : j.1 < 4 * n - 4
      · have hvi := getElem_seqAbcacbc_region4 hn (by omega) (by omega) i.isLt
        have hvj := getElem_seqAbcacbc_region4 hn (by omega) hj_r4 j.isLt
        omega
      · by_cases hi_r4 : i.1 < 4 * n - 4
        · have hvi := getElem_seqAbcacbc_region4 hn (by omega) hi_r4 i.isLt
          have hvj := getElem_seqAbcacbc_region5 hn (by omega) hj_lt j.isLt
          omega
        · have hvi := getElem_seqAbcacbc_region5 hn (by omega) hi_lt i.isLt
          have hvj := getElem_seqAbcacbc_region5 hn (by omega) hj_lt j.isLt
          omega

private lemma seqAbcacbc_ge_three_of_ge_prefix {n idx : ℕ} (hn : 6 ≤ n)
    (hlo : 3 * n - 1 ≤ idx) (hi : idx < (seqAbcacbc n).length) :
    3 ≤ ((seqAbcacbc n)[idx]'hi).1 := by
  have hlt : idx < 5 * n - 9 := by simpa [length_seqAbcacbc hn] using hi
  by_cases h4 : idx < 4 * n - 4
  · rw [getElem_seqAbcacbc_region4 hn hlo h4 hi]; omega
  · rw [getElem_seqAbcacbc_region5 hn (by omega) hlt hi]; omega

private lemma seqAbcacbc_two_pos {n idx : ℕ} (hn : 6 ≤ n) (hi : idx < (seqAbcacbc n).length)
    (hv : ((seqAbcacbc n)[idx]'hi).1 = 2) :
    idx = 3 * n - 7 ∨ idx = 3 * n - 4 := by
  have hlt : idx < 5 * n - 9 := by simpa [length_seqAbcacbc hn] using hi
  by_cases hpre : idx < 3 * n - 1
  · by_cases h1 : idx < 3 * n - 6
    · have hmi := seqAbcacbc_prefix_mod hn hpre hi
      rcases hmi with ⟨_, h0⟩ | ⟨_, h1'⟩ | ⟨hm2, _⟩
      · omega
      · omega
      · rw [getElem_seqAbcacbc_region1_mod2 hn h1 hm2 hi] at hv
        omega
    · by_cases h2 : idx < 3 * n - 3
      · rw [getElem_seqAbcacbc_region2 hn (by omega) h2 hi] at hv
        omega
      · rw [getElem_seqAbcacbc_region3 hn (by omega) hpre hi] at hv
        omega
  · have hge := seqAbcacbc_ge_three_of_ge_prefix hn (by omega) hi
    omega

private lemma seqAbcacbc_ge_three_cases {n idx : ℕ} (hn : 6 ≤ n) (hi : idx < (seqAbcacbc n).length)
    (hge : 3 ≤ ((seqAbcacbc n)[idx]'hi).1) :
    idx = 3 * (n - 1 - ((seqAbcacbc n)[idx]'hi).1) + 2 ∨
    idx = 4 * n - 2 - ((seqAbcacbc n)[idx]'hi).1 ∨
    (5 ≤ ((seqAbcacbc n)[idx]'hi).1 ∧ idx = 4 * n + ((seqAbcacbc n)[idx]'hi).1 - 9) := by
  have hlt : idx < 5 * n - 9 := by simpa [length_seqAbcacbc hn] using hi
  by_cases h1 : idx < 3 * n - 6
  · have hmi := seqAbcacbc_prefix_mod hn (by omega) hi
    rcases hmi with ⟨_, h0⟩ | ⟨_, h1'⟩ | ⟨hm2, _⟩
    · omega
    · omega
    · left
      rw [getElem_seqAbcacbc_region1_mod2 hn h1 hm2 hi]
      omega
  · by_cases h2 : idx < 3 * n - 3
    · rw [getElem_seqAbcacbc_region2 hn (by omega) h2 hi] at hge
      omega
    · by_cases h3 : idx < 3 * n - 1
      · rw [getElem_seqAbcacbc_region3 hn (by omega) h3 hi] at hge
        omega
      · by_cases h4 : idx < 4 * n - 4
        · right; left
          rw [getElem_seqAbcacbc_region4 hn (by omega) h4 hi]
          omega
        · right; right
          rw [getElem_seqAbcacbc_region5 hn (by omega) hlt hi]
          omega

private lemma avoidsSeq_seqAbcacbc {n : ℕ} (hn : 6 ≤ n) :
    AvoidsSeq (seqAbcacbc n) patternAbcacbc := by
  intro hcont
  rw [containsSeqCopy_iff_exists_sublist_map_of_ne_nil patternAbcacbc_ne_nil] at hcont
  obtain ⟨f, hf, hsub⟩ := hcont
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq] at hsub
  obtain ⟨e, he⟩ := hsub
  have hmlen : (patternAbcacbc.map f).length = 7 := rfl
  let e' : Fin 7 ↪o Fin (seqAbcacbc n).length :=
    (Fin.castOrderIso hmlen.symm).toOrderEmbedding.trans e
  have he' : ∀ k : Fin 7, (seqAbcacbc n)[e' k] = f (patternAbcacbc[k]) := by
    intro k
    simpa [e', List.getElem_map] using (he (Fin.cast hmlen.symm k)).symm
  have hlen : (seqAbcacbc n).length = 5 * n - 9 := length_seqAbcacbc hn
  obtain ⟨p0, hp0⟩ : ∃ p, p = (e' 0).1 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p, p = (e' 1).1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p, p = (e' 2).1 := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p, p = (e' 3).1 := ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ p, p = (e' 4).1 := ⟨_, rfl⟩
  obtain ⟨p5, hp5⟩ : ∃ p, p = (e' 5).1 := ⟨_, rfl⟩
  obtain ⟨p6, hp6⟩ : ∃ p, p = (e' 6).1 := ⟨_, rfl⟩
  have hp01 : p0 < p1 := hp0 ▸ hp1 ▸ e'.strictMono (by decide : (0 : Fin 7) < 1)
  have hp12 : p1 < p2 := hp1 ▸ hp2 ▸ e'.strictMono (by decide : (1 : Fin 7) < 2)
  have hp23 : p2 < p3 := hp2 ▸ hp3 ▸ e'.strictMono (by decide : (2 : Fin 7) < 3)
  have hp34 : p3 < p4 := hp3 ▸ hp4 ▸ e'.strictMono (by decide : (3 : Fin 7) < 4)
  have hp45 : p4 < p5 := hp4 ▸ hp5 ▸ e'.strictMono (by decide : (4 : Fin 7) < 5)
  have hp56 : p5 < p6 := hp5 ▸ hp6 ▸ e'.strictMono (by decide : (5 : Fin 7) < 6)
  have hp6_lt : p6 < 5 * n - 9 := by rw [hp6, ← hlen]; exact (e' 6).isLt
  have hab : f 0 ≠ f 1 := fun h ↦ absurd (hf (by decide) (by decide) h) (by decide)
  have hac : f 0 ≠ f 2 := fun h ↦ absurd (hf (by decide) (by decide) h) (by decide)
  have hbc : f 1 ≠ f 2 := fun h ↦ absurd (hf (by decide) (by decide) h) (by decide)
  obtain ⟨a, ha⟩ : ∃ v, v = (f 0).1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ v, v = (f 1).1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ v, v = (f 2).1 := ⟨_, rfl⟩
  have hab_v : a ≠ b := fun h ↦ hab (Fin.ext (ha.symm.trans (h.trans hb)))
  have hac_v : a ≠ c := fun h ↦ hac (Fin.ext (ha.symm.trans (h.trans hc)))
  have hbc_v : b ≠ c := fun h ↦ hbc (Fin.ext (hb.symm.trans (h.trans hc)))
  have hv0 : ((seqAbcacbc n)[(e' 0).1]).1 = a := (congrArg Fin.val (he' 0)).trans ha.symm
  have hv1 : ((seqAbcacbc n)[(e' 1).1]).1 = b := (congrArg Fin.val (he' 1)).trans hb.symm
  have hv2 : ((seqAbcacbc n)[(e' 2).1]).1 = c := (congrArg Fin.val (he' 2)).trans hc.symm
  have hv3 : ((seqAbcacbc n)[(e' 3).1]).1 = a := (congrArg Fin.val (he' 3)).trans ha.symm
  have hv4 : ((seqAbcacbc n)[(e' 4).1]).1 = c := (congrArg Fin.val (he' 4)).trans hc.symm
  have hv5 : ((seqAbcacbc n)[(e' 5).1]).1 = b := (congrArg Fin.val (he' 5)).trans hb.symm
  have hv6 : ((seqAbcacbc n)[(e' 6).1]).1 = c := (congrArg Fin.val (he' 6)).trans hc.symm
  have hc_lt : c < n := hc ▸ (f 2).isLt
  have hc_ne2 : c ≠ 2 := by
    intro hc2_eq
    have h2' := seqAbcacbc_two_pos hn (e' 2).isLt (hv2.trans hc2_eq)
    have h4' := seqAbcacbc_two_pos hn (e' 4).isLt (hv4.trans hc2_eq)
    have h6' := seqAbcacbc_two_pos hn (e' 6).isLt (hv6.trans hc2_eq)
    omega
  have hc_ge3 : 3 ≤ c := by
    by_contra hlt3
    have hp6_pre : p6 < 3 * n - 1 := by
      by_contra hge_pre
      have hge3 := seqAbcacbc_ge_three_of_ge_prefix hn (by omega) (e' 6).isLt
      omega
    have ha_lt3 : a < 3 := by
      by_contra ha3_ge
      have h0' := seqAbcacbc_ge_three_cases hn (e' 0).isLt (by omega)
      have h3' := seqAbcacbc_ge_three_cases hn (e' 3).isLt (by omega)
      omega
    have hb_lt3 : b < 3 := by
      by_contra hb3_ge
      have h1' := seqAbcacbc_ge_three_cases hn (e' 1).isLt (by omega)
      have h5' := seqAbcacbc_ge_three_cases hn (e' 5).isLt (by omega)
      omega
    rcases (by omega : a = 2 ∨ b = 2) with ha2 | hb2
    · have h0' := seqAbcacbc_two_pos hn (e' 0).isLt (hv0.trans ha2)
      have h3' := seqAbcacbc_two_pos hn (e' 3).isLt (hv3.trans ha2)
      omega
    · have h1' := seqAbcacbc_two_pos hn (e' 1).isLt (hv1.trans hb2)
      have h5' := seqAbcacbc_two_pos hn (e' 5).isLt (hv5.trans hb2)
      omega
  have hc_cases2 := seqAbcacbc_ge_three_cases hn (e' 2).isLt (by omega)
  have hc_cases4 := seqAbcacbc_ge_three_cases hn (e' 4).isLt (by omega)
  have hc_cases6 := seqAbcacbc_ge_three_cases hn (e' 6).isLt (by omega)
  have hp2_eq : p2 = 3 * (n - 1 - c) + 2 := by omega
  have hp4_eq : p4 = 4 * n - 2 - c := by omega
  have hp6_eq : p6 = 4 * n + c - 9 := by omega
  have hb_ge3 : 3 ≤ b := by
    have hge := seqAbcacbc_ge_three_of_ge_prefix hn (by omega) (e' 5).isLt
    omega
  have hb_cases1 := seqAbcacbc_ge_three_cases hn (e' 1).isLt (by omega)
  have hb_cases5 := seqAbcacbc_ge_three_cases hn (e' 5).isLt (by omega)
  omega

private lemma getElem_insertAt_of_lt {α : Type*} {s : List α} (i : Fin (s.length + 1)) (x : α)
    {k : ℕ} (hk : k < i.1) (hk' : k < (insertAt s i x).length := by rw [length_insertAt]; omega) :
    (insertAt s i x)[k]'hk' = s[k]'(by omega) := by
  have hlt : k < (s.take i.1).length := by simp; omega
  simp only [insertAt_def, List.getElem_append_left hlt, List.getElem_take]

private lemma getElem_insertAt_self {α : Type*} {s : List α} (i : Fin (s.length + 1)) (x : α)
    (hk' : i.1 < (insertAt s i x).length := by rw [length_insertAt]; omega) :
    (insertAt s i x)[i.1]'hk' = x := by
  have hge : (s.take i.1).length ≤ i.1 := by simp
  have hsub : i.1 - (s.take i.1).length = 0 := by simp; omega
  simp only [insertAt_def, List.getElem_append_right hge, hsub, List.getElem_cons_zero]

private lemma getElem_insertAt_of_gt {α : Type*} {s : List α} (i : Fin (s.length + 1)) (x : α)
    {k : ℕ} (hk : i.1 < k) (hk' : k < (insertAt s i x).length) :
    (insertAt s i x)[k]'hk' = s[k - 1]'(by rw [length_insertAt] at hk'; omega) := by
  have hge : (s.take i.1).length ≤ k := by simp; omega
  have hsub : k - (s.take i.1).length = (k - 1 - i.1) + 1 := by simp; omega
  simp only [insertAt_def, List.getElem_append_right hge, hsub, List.getElem_cons_succ,
    List.getElem_drop]
  congr 1; omega

private lemma getElem_val_insertAt_of_lt {n : ℕ} {s : List (Fin n)} (i : Fin (s.length + 1))
    (x : Fin n) {k : ℕ} (hk : k < i.1)
    (hk' : k < (insertAt s i x).length := by rw [length_insertAt]; omega) :
    ((insertAt s i x)[k]'hk').1 = (s[k]'(by omega)).1 :=
  congrArg Fin.val (getElem_insertAt_of_lt i x hk hk')

private lemma getElem_val_insertAt_self {n : ℕ} {s : List (Fin n)} (i : Fin (s.length + 1))
    (x : Fin n) {k : ℕ} (hk : k = i.1)
    (hk' : k < (insertAt s i x).length := by rw [length_insertAt]; omega) :
    ((insertAt s i x)[k]'hk').1 = x.1 := by
  have h1 : (insertAt s i x)[k]'hk' = (insertAt s i x)[i.1]'(by rw [length_insertAt]; omega) := by
    congr 1
  exact (congrArg Fin.val h1).trans (congrArg Fin.val (getElem_insertAt_self i x _))

private lemma getElem_val_insertAt_of_gt {n : ℕ} {s : List (Fin n)} (i : Fin (s.length + 1))
    (x : Fin n) {k : ℕ} (hk : i.1 < k) (hk' : k < (insertAt s i x).length) :
    ((insertAt s i x)[k]'hk').1 = (s[k - 1]'(by rw [length_insertAt] at hk'; omega)).1 :=
  congrArg Fin.val (getElem_insertAt_of_gt i x hk hk')

private lemma seqAbcacbc_val_eq_of_val {n idx p v : ℕ}
    {hp : p < (seqAbcacbc n).length} (hv : ((seqAbcacbc n)[p]'hp).1 = v)
    (hidx : idx = p) (hi : idx < (seqAbcacbc n).length := by omega) :
    ((seqAbcacbc n)[idx]'hi).1 = v := by
  subst hidx; exact hv

private lemma not_isRSparse_three_insertAt_of_val_eq {n : ℕ} {s : List (Fin n)}
    (i : Fin (s.length + 1)) (x : Fin n)
    (hnear :
      (∃ (h : 1 ≤ i.1), (s[i.1 - 1]'(by omega)).1 = x.1) ∨
      (∃ (h : i.1 < s.length), (s[i.1]'h).1 = x.1) ∨
      (∃ (h : 2 ≤ i.1), (s[i.1 - 2]'(by omega)).1 = x.1) ∨
      (∃ (h : i.1 + 1 < s.length), (s[i.1 + 1]'h).1 = x.1)) :
    ¬ IsRSparse 3 (insertAt s i x) := by
  rw [isRSparse_iff_forall_lt]
  intro hsp
  have hlen : (insertAt s i x).length = s.length + 1 := length_insertAt s i x
  have hself : (insertAt s i x)[i.1]'(by omega) = x := getElem_insertAt_self i x
  rcases hnear with ⟨h1, heq⟩ | ⟨h1, heq⟩ | ⟨h1, heq⟩ | ⟨h1, heq⟩
  · have hleft : (insertAt s i x)[i.1 - 1]'(by omega) = x :=
      (getElem_insertAt_of_lt i x (by omega)).trans (Fin.ext heq)
    exact hsp ⟨i.1 - 1, by omega⟩ ⟨i.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      (by dsimp only; omega) (hleft.trans hself.symm)
  · have hright : (insertAt s i x)[i.1 + 1]'(by omega) = x :=
      (getElem_insertAt_of_gt i x (by omega) (by omega)).trans (Fin.ext heq)
    exact hsp ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      (by dsimp only; omega) (hself.trans hright.symm)
  · have hleft : (insertAt s i x)[i.1 - 2]'(by omega) = x :=
      (getElem_insertAt_of_lt i x (by omega)).trans (Fin.ext heq)
    exact hsp ⟨i.1 - 2, by omega⟩ ⟨i.1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      (by dsimp only; omega) (hleft.trans hself.symm)
  · have hright : (insertAt s i x)[i.1 + 2]'(by omega) = x := by
      have hgt := getElem_insertAt_of_gt i x (k := i.1 + 2) (by omega) (by omega)
      have hidx : i.1 + 2 - 1 = i.1 + 1 := by omega
      exact hgt.trans (Fin.ext (by simpa only [hidx] using heq))
    exact hsp ⟨i.1, by omega⟩ ⟨i.1 + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      (by dsimp only; omega) (hself.trans hright.symm)

private lemma containsSeqCopy_abcacbc_of_vals {n : ℕ} {t : List (Fin n)}
    (va vb vc : ℕ) (hab : va ≠ vb) (hac : va ≠ vc) (hbc : vb ≠ vc)
    (i0 i1 i2 i3 i4 i5 i6 : ℕ)
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3)
    (h34 : i3 < i4) (h45 : i4 < i5) (h56 : i5 < i6) (h6 : i6 < t.length)
    (ht0 : (t[i0]'(by omega)).1 = va) (ht1 : (t[i1]'(by omega)).1 = vb)
    (ht2 : (t[i2]'(by omega)).1 = vc) (ht3 : (t[i3]'(by omega)).1 = va)
    (ht4 : (t[i4]'(by omega)).1 = vc) (ht5 : (t[i5]'(by omega)).1 = vb)
    (ht6 : (t[i6]'h6).1 = vc) :
    ContainsSeqCopy t patternAbcacbc := by
  rw [containsSeqCopy_iff_exists_sublist_map_of_ne_nil patternAbcacbc_ne_nil]
  let f : Fin 3 → Fin n := fun k ↦
    match k with
    | ⟨0, _⟩ => t[i0]'(by omega)
    | ⟨1, _⟩ => t[i1]'(by omega)
    | ⟨2, _⟩ => t[i2]'(by omega)
  have hinj : Set.InjOn f {x | x ∈ patternAbcacbc} := by
    intro u _ v _ huv
    have hv := congrArg Fin.val huv
    fin_cases u <;> fin_cases v <;>
      simp only [f, ht0, ht1, ht2, hab, hab.symm, hac, hac.symm, hbc, hbc.symm] at hv ⊢
  refine ⟨f, hinj, ?_⟩
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let idx : Fin 7 → Fin t.length := fun k ↦
    match k with
    | ⟨0, _⟩ => ⟨i0, by omega⟩
    | ⟨1, _⟩ => ⟨i1, by omega⟩
    | ⟨2, _⟩ => ⟨i2, by omega⟩
    | ⟨3, _⟩ => ⟨i3, by omega⟩
    | ⟨4, _⟩ => ⟨i4, by omega⟩
    | ⟨5, _⟩ => ⟨i5, by omega⟩
    | ⟨6, _⟩ => ⟨i6, h6⟩
  have hmono : StrictMono idx := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [Fin.lt_def, idx] <;> omega
  refine ⟨OrderEmbedding.ofStrictMono idx hmono, fun k ↦ ?_⟩
  fin_cases k
  · rfl
  · rfl
  · rfl
  · exact Fin.ext (ht0.trans ht3.symm)
  · exact Fin.ext (ht2.trans ht4.symm)
  · exact Fin.ext (ht1.trans ht5.symm)
  · exact Fin.ext (ht2.trans ht6.symm)

private lemma sat_seqAbcacbc_zero {n : ℕ} (hn : 6 ≤ n)
    (i : Fin ((seqAbcacbc n).length + 1)) (x : Fin n) (hx0 : x.1 = 0) :
    ¬ IsRSparse 3 (insertAt (seqAbcacbc n) i x) ∨
      ContainsSeqCopy (insertAt (seqAbcacbc n) i x) patternAbcacbc := by
  have hlen : (seqAbcacbc n).length = 5 * n - 9 := length_seqAbcacbc hn
  have hi_le : i.1 ≤ 5 * n - 9 := by have := i.isLt; omega
  by_cases hi_pre : i.1 ≤ 3 * n - 1
  · left
    apply not_isRSparse_three_insertAt_of_val_eq
    rcases (by omega : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hm0 | hm1 | hm2
    · by_cases hi_end : i.1 = 3 * n - 1
      · refine Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩))
        have hmi := seqAbcacbc_prefix_mod (idx := i.1 - 2) hn (by omega) (by omega)
        rcases hmi with ⟨_, h0⟩ | _ | _ <;> omega
      · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
        have hmi := seqAbcacbc_prefix_mod (idx := i.1) hn (by omega) (by omega)
        rcases hmi with ⟨_, h0⟩ | _ | _ <;> omega
    · refine Or.inl ⟨by omega, ?_⟩
      have hmi := seqAbcacbc_prefix_mod (idx := i.1 - 1) hn (by omega) (by omega)
      rcases hmi with ⟨_, h0⟩ | _ | _ <;> omega
    · refine Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩))
      have hmi := seqAbcacbc_prefix_mod (idx := i.1 - 2) hn (by omega) (by omega)
      rcases hmi with ⟨_, h0⟩ | _ | _ <;> omega
  · right
    refine containsSeqCopy_abcacbc_of_vals 1 (n - 1) x.1 (by omega) (by omega) (by omega)
      1 2 3 4 6 (3 * n - 1) i.1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
      exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by decide)
    · rw [getElem_val_insertAt_of_lt _ _ (by omega),
        getElem_seqAbcacbc_region1_mod2 hn (by omega) (by decide)]
      change n - 1 - 0 = n - 1; omega
    · rw [getElem_val_insertAt_of_lt _ _ (by omega),
        getElem_seqAbcacbc_region1_mod0 hn (by omega) (by decide), hx0]
    · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
      exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by decide)
    · rw [getElem_val_insertAt_of_lt _ _ (by omega),
        getElem_seqAbcacbc_region1_mod0 hn (by omega) (by decide), hx0]
    · rw [getElem_val_insertAt_of_lt _ _ (by omega),
        getElem_seqAbcacbc_region4 hn (by omega) (by omega)]
      omega
    · exact getElem_val_insertAt_self i x rfl

private lemma sat_seqAbcacbc_one {n : ℕ} (hn : 6 ≤ n)
    (i : Fin ((seqAbcacbc n).length + 1)) (x : Fin n) (hx1 : x.1 = 1) :
    ¬ IsRSparse 3 (insertAt (seqAbcacbc n) i x) ∨
      ContainsSeqCopy (insertAt (seqAbcacbc n) i x) patternAbcacbc := by
  have hlen : (seqAbcacbc n).length = 5 * n - 9 := length_seqAbcacbc hn
  have hi_le : i.1 ≤ 5 * n - 9 := by have := i.isLt; omega
  by_cases hi_pre : i.1 ≤ 3 * n - 1
  · left
    apply not_isRSparse_three_insertAt_of_val_eq
    rcases (by omega : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hm0 | hm1 | hm2
    · by_cases hi_end : i.1 = 3 * n - 1
      · refine Or.inl ⟨by omega, ?_⟩
        have hmi := seqAbcacbc_prefix_mod (idx := i.1 - 1) hn (by omega) (by omega)
        rcases hmi with _ | ⟨_, h1'⟩ | _ <;> omega
      · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
        have hmi := seqAbcacbc_prefix_mod (idx := i.1 + 1) hn (by omega) (by omega)
        rcases hmi with _ | ⟨_, h1'⟩ | _ <;> omega
    · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      have hmi := seqAbcacbc_prefix_mod (idx := i.1) hn (by omega) (by omega)
      rcases hmi with _ | ⟨_, h1'⟩ | _ <;> omega
    · refine Or.inl ⟨by omega, ?_⟩
      have hmi := seqAbcacbc_prefix_mod (idx := i.1 - 1) hn (by omega) (by omega)
      rcases hmi with _ | ⟨_, h1'⟩ | _ <;> omega
  · right
    refine containsSeqCopy_abcacbc_of_vals 0 (n - 1) x.1 (by omega) (by omega) (by omega)
      0 2 4 6 7 (3 * n - 1) i.1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
      exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by decide)
    · rw [getElem_val_insertAt_of_lt _ _ (by omega),
        getElem_seqAbcacbc_region1_mod2 hn (by omega) (by decide)]
      change n - 1 - 0 = n - 1; omega
    · rw [getElem_val_insertAt_of_lt _ _ (by omega),
        getElem_seqAbcacbc_region1_mod1 hn (by omega) (by decide), hx1]
    · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
      exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by decide)
    · rw [getElem_val_insertAt_of_lt _ _ (by omega),
        getElem_seqAbcacbc_region1_mod1 hn (by omega) (by decide), hx1]
    · rw [getElem_val_insertAt_of_lt _ _ (by omega),
        getElem_seqAbcacbc_region4 hn (by omega) (by omega)]
      omega
    · exact getElem_val_insertAt_self i x rfl

private lemma sat_seqAbcacbc_two {n : ℕ} (hn : 6 ≤ n)
    (i : Fin ((seqAbcacbc n).length + 1)) (x : Fin n) (hx2 : x.1 = 2) :
    ¬ IsRSparse 3 (insertAt (seqAbcacbc n) i x) ∨
      ContainsSeqCopy (insertAt (seqAbcacbc n) i x) patternAbcacbc := by
  have hlen : (seqAbcacbc n).length = 5 * n - 9 := length_seqAbcacbc hn
  have hi_le : i.1 ≤ 5 * n - 9 := by have := i.isLt; omega
  by_cases hnear : 3 * n - 8 ≤ i.1 ∧ i.1 ≤ 3 * n - 2
  · left
    apply not_isRSparse_three_insertAt_of_val_eq
    have h37 : 3 * n - 7 = 3 * (n - 3) + 2 := by omega
    have h37_len : 3 * n - 7 < (seqAbcacbc n).length := by rw [hlen]; omega
    have h34_len : 3 * n - 4 < (seqAbcacbc n).length := by rw [hlen]; omega
    have hv7 : ((seqAbcacbc n)[3 * n - 7]'h37_len).1 = x.1 := by
      rw [getElem_seqAbcacbc_region1_mod2 hn (by omega)
        (by rw [h37, Nat.mul_add_mod_self_left]), h37, Nat.mul_add_div (by omega : 0 < 3)]
      norm_num
      omega
    have hv4 : ((seqAbcacbc n)[3 * n - 4]'h34_len).1 = x.1 := by
      rw [getElem_seqAbcacbc_region2 hn (by omega) (by omega)]; omega
    rcases (by omega :
        i.1 = 3 * n - 8 ∨ i.1 = 3 * n - 7 ∨ i.1 = 3 * n - 6 ∨ i.1 = 3 * n - 5 ∨
        i.1 = 3 * n - 4 ∨ i.1 = 3 * n - 3 ∨ i.1 = 3 * n - 2) with
      h | h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, seqAbcacbc_val_eq_of_val hv7 (by omega)⟩))
    · exact Or.inr (Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hv7 (by omega)⟩)
    · exact Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hv7 (by omega)⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, seqAbcacbc_val_eq_of_val hv4 (by omega)⟩))
    · exact Or.inr (Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hv4 (by omega)⟩)
    · exact Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hv4 (by omega)⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hv4 (by omega)⟩))
  · right
    by_cases hi0 : i.1 = 0
    · refine containsSeqCopy_abcacbc_of_vals x.1 0 1 (by omega) (by omega) (by omega)
        0 1 2 (3 * n - 6) (3 * n - 4) (3 * n - 2) (3 * n - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact getElem_val_insertAt_self i x (by omega)
      · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
        exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by decide)
      · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
        exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by decide)
      · rw [getElem_val_insertAt_of_gt _ _ (by omega),
          getElem_seqAbcacbc_region1_mod2 hn (by omega) (by omega)]
        omega
      · rw [getElem_val_insertAt_of_gt _ _ (by omega),
          getElem_seqAbcacbc_region2 hn (by omega) (by omega)]
        omega
      · rw [getElem_val_insertAt_of_gt _ _ (by omega),
          getElem_seqAbcacbc_region3 hn (by omega) (by omega)]
        omega
      · rw [getElem_val_insertAt_of_gt _ _ (by omega),
          getElem_seqAbcacbc_region3 hn (by omega) (by omega)]
        omega
    · by_cases hi1 : i.1 = 1
      · refine containsSeqCopy_abcacbc_of_vals x.1 1 0 (by omega) (by omega) (by omega)
          1 2 4 (3 * n - 6) (3 * n - 5) (3 * n - 4) (3 * n - 2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact getElem_val_insertAt_self i x (by omega)
        · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
          exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by decide)
        · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
          exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by decide)
        · rw [getElem_val_insertAt_of_gt _ _ (by omega),
            getElem_seqAbcacbc_region1_mod2 hn (by omega) (by omega)]
          omega
        · rw [getElem_val_insertAt_of_gt _ _ (by omega),
            getElem_seqAbcacbc_region2 hn (by omega) (by omega)]
          omega
        · rw [getElem_val_insertAt_of_gt _ _ (by omega),
            getElem_seqAbcacbc_region2 hn (by omega) (by omega)]
          omega
        · rw [getElem_val_insertAt_of_gt _ _ (by omega),
            getElem_seqAbcacbc_region3 hn (by omega) (by omega)]
          omega
      · by_cases hi_lt2 : i.1 < 3 * n - 8
        · refine containsSeqCopy_abcacbc_of_vals 0 1 x.1 (by omega) (by omega) (by omega)
            0 1 i.1 (3 * n - 8) (3 * n - 6) (3 * n - 4) (3 * n - 3)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
            exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by decide)
          · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
            exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by decide)
          · exact getElem_val_insertAt_self i x rfl
          · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
            exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
          · rw [getElem_val_insertAt_of_gt _ _ (by omega),
              getElem_seqAbcacbc_region1_mod2 hn (by omega) (by omega)]
            omega
          · rw [getElem_val_insertAt_of_gt _ _ (by omega),
              getElem_seqAbcacbc_region2 hn (by omega) (by omega)]
            omega
          · rw [getElem_val_insertAt_of_gt _ _ (by omega),
              getElem_seqAbcacbc_region2 hn (by omega) (by omega)]
            omega
        · refine containsSeqCopy_abcacbc_of_vals 0 1 x.1 (by omega) (by omega) (by omega)
            (3 * n - 9) (3 * n - 8) (3 * n - 7) (3 * n - 6) (3 * n - 4) (3 * n - 2) i.1
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
            exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
          · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
            exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by omega)
          · rw [getElem_val_insertAt_of_lt _ _ (by omega),
              getElem_seqAbcacbc_region1_mod2 hn (by omega) (by omega)]
            omega
          · rw [getElem_val_insertAt_of_lt _ _ (by omega),
              getElem_seqAbcacbc_region2 hn (by omega) (by omega)]
            omega
          · rw [getElem_val_insertAt_of_lt _ _ (by omega),
              getElem_seqAbcacbc_region2 hn (by omega) (by omega)]
            omega
          · rw [getElem_val_insertAt_of_lt _ _ (by omega),
              getElem_seqAbcacbc_region3 hn (by omega) (by omega)]
            omega
          · exact getElem_val_insertAt_self i x rfl

private lemma sat_seqAbcacbc_ge_three {n : ℕ} (hn : 6 ≤ n)
    (i : Fin ((seqAbcacbc n).length + 1)) (x : Fin n) (hx3 : 3 ≤ x.1) :
    ¬ IsRSparse 3 (insertAt (seqAbcacbc n) i x) ∨
      ContainsSeqCopy (insertAt (seqAbcacbc n) i x) patternAbcacbc := by
  have hlen : (seqAbcacbc n).length = 5 * n - 9 := length_seqAbcacbc hn
  have hi_le : i.1 ≤ 5 * n - 9 := by have := i.isLt; omega
  obtain ⟨xv, hxv⟩ : ∃ v, v = x.1 := ⟨_, rfl⟩
  have hxv3 : 3 ≤ xv := by omega
  have hxv_lt : xv < n := hxv ▸ x.isLt
  obtain ⟨pP, hpP⟩ : ∃ p, p = 3 * n - 3 * xv - 1 := ⟨_, rfl⟩
  obtain ⟨pD, hpD⟩ : ∃ p, p = 4 * n - xv - 2 := ⟨_, rfl⟩
  have hpP_val : ((seqAbcacbc n)[pP]'(by omega)).1 = x.1 := by
    rw [getElem_seqAbcacbc_region1_mod2 hn (by omega) (by omega)]; omega
  have hpD_val : ((seqAbcacbc n)[pD]'(by omega)).1 = x.1 := by
    rw [getElem_seqAbcacbc_region4 hn (by omega) (by omega)]; omega
  by_cases hnearP : pP ≤ i.1 + 1 ∧ i.1 ≤ pP + 2
  · left
    apply not_isRSparse_three_insertAt_of_val_eq
    rcases (by omega : i.1 = pP ∨ i.1 = pP + 1 ∨ i.1 = pP + 2 ∨ i.1 + 1 = pP) with
      h | h | h | h
    · exact Or.inr (Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hpP_val (by omega)⟩)
    · exact Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hpP_val (by omega)⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hpP_val (by omega)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Nat.lt_of_lt_of_eq (by omega) hlen.symm,
        seqAbcacbc_val_eq_of_val hpP_val (by omega)⟩))
  · by_cases hnearD : pD ≤ i.1 + 1 ∧ i.1 ≤ pD + 2
    · left
      apply not_isRSparse_three_insertAt_of_val_eq
      rcases (by omega : i.1 = pD ∨ i.1 = pD + 1 ∨ i.1 = pD + 2 ∨ i.1 + 1 = pD) with
        h | h | h | h
      · exact Or.inr (Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hpD_val (by omega)⟩)
      · exact Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hpD_val (by omega)⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hpD_val (by omega)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Nat.lt_of_lt_of_eq (by omega) hlen.symm,
          seqAbcacbc_val_eq_of_val hpD_val (by omega)⟩))
    · by_cases hi_ltP : i.1 + 2 ≤ pP
      · right
        by_cases hi0 : i.1 = 0
        · refine containsSeqCopy_abcacbc_of_vals x.1 0 1 (by omega) (by omega) (by omega)
            0 1 2 (pP + 1) (pP + 3) (3 * n - 2) (3 * n - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · exact getElem_val_insertAt_self i x (by omega)
          · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
            exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by decide)
          · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
            exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by decide)
          · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
            exact seqAbcacbc_val_eq_of_val hpP_val (by omega)
          · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
            exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by omega)
          · rw [getElem_val_insertAt_of_gt _ _ (by omega),
              getElem_seqAbcacbc_region3 hn (by omega) (by omega)]
            omega
          · rw [getElem_val_insertAt_of_gt _ _ (by omega),
              getElem_seqAbcacbc_region3 hn (by omega) (by omega)]
            omega
        · by_cases hi1 : i.1 = 1
          · refine containsSeqCopy_abcacbc_of_vals x.1 1 0 (by omega) (by omega) (by omega)
              1 2 4 (pP + 1) (pP + 2) (pP + 3) (3 * n - 2)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · exact getElem_val_insertAt_self i x (by omega)
            · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by decide)
            · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by decide)
            · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
              exact seqAbcacbc_val_eq_of_val hpP_val (by omega)
            · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
            · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by omega)
            · rw [getElem_val_insertAt_of_gt _ _ (by omega),
                getElem_seqAbcacbc_region3 hn (by omega) (by omega)]
              omega
          · refine containsSeqCopy_abcacbc_of_vals 0 1 x.1 (by omega) (by omega) (by omega)
              0 1 i.1 (pP - 1) (pP + 1) (3 * n - 1) (pD + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by decide)
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by decide)
            · exact getElem_val_insertAt_self i x rfl
            · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
            · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
              exact seqAbcacbc_val_eq_of_val hpP_val (by omega)
            · rw [getElem_val_insertAt_of_gt _ _ (by omega),
                getElem_seqAbcacbc_region3 hn (by omega) (by omega)]
              omega
            · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
              exact seqAbcacbc_val_eq_of_val hpD_val (by omega)
      · by_cases hi_ltD : i.1 + 2 ≤ pD
        · right
          by_cases hi_inP : i.1 ≤ 3 * n - 2
          · refine containsSeqCopy_abcacbc_of_vals 0 1 x.1 (by omega) (by omega) (by omega)
              (pP - 2) (pP - 1) pP (pP + 1) i.1 (3 * n - 1) (pD + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod1 hn (by omega) (by omega)
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact hpP_val
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
            · exact getElem_val_insertAt_self i x rfl
            · rw [getElem_val_insertAt_of_gt _ _ (by omega),
                getElem_seqAbcacbc_region3 hn (by omega) (by omega)]
              omega
            · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
              exact seqAbcacbc_val_eq_of_val hpD_val (by omega)
          · refine containsSeqCopy_abcacbc_of_vals 0 (xv + 1) x.1 (by omega) (by omega) (by omega)
              (pP - 5) (pP - 3) pP (pP + 1) i.1 pD (pD + 1)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
            · rw [getElem_val_insertAt_of_lt _ _ (by omega),
                getElem_seqAbcacbc_region1_mod2 hn (by omega) (by omega)]
              omega
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact hpP_val
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
            · exact getElem_val_insertAt_self i x rfl
            · rw [getElem_val_insertAt_of_gt _ _ (by omega),
                getElem_seqAbcacbc_region4 hn (by omega) (by omega)]
              omega
            · rw [getElem_val_insertAt_of_gt _ _ (by omega)]
              exact seqAbcacbc_val_eq_of_val hpD_val (by omega)
        · by_cases hx34 : xv ≤ 4
          · right
            refine containsSeqCopy_abcacbc_of_vals 0 5 x.1 (by omega) (by omega) (by omega)
              (3 * n - 18) (3 * n - 16) pP (pP + 1) pD (4 * n - 4) i.1
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
            · rw [getElem_val_insertAt_of_lt _ _ (by omega),
                getElem_seqAbcacbc_region1_mod2 hn (by omega) (by omega)]
              omega
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact hpP_val
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
            · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
              exact hpD_val
            · rw [getElem_val_insertAt_of_lt _ _ (by omega),
                getElem_seqAbcacbc_region5 hn (by omega) (by omega)]
              omega
            · exact getElem_val_insertAt_self i x rfl
          · obtain ⟨pA, hpA⟩ : ∃ p, p = 4 * n + xv - 9 := ⟨_, rfl⟩
            have hpA_val : ((seqAbcacbc n)[pA]'(by omega)).1 = x.1 := by
              rw [getElem_seqAbcacbc_region5 hn (by omega) (by omega)]; omega
            by_cases hnearA : pA ≤ i.1 + 1 ∧ i.1 ≤ pA + 2
            · left
              apply not_isRSparse_three_insertAt_of_val_eq
              rcases (by omega : i.1 = pA ∨ i.1 = pA + 1 ∨ i.1 = pA + 2 ∨ i.1 + 1 = pA) with
                h | h | h | h
              · exact Or.inr (Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hpA_val (by omega)⟩)
              · exact Or.inl ⟨by omega, seqAbcacbc_val_eq_of_val hpA_val (by omega)⟩
              · exact Or.inr (Or.inr (Or.inl ⟨by omega,
                  seqAbcacbc_val_eq_of_val hpA_val (by omega)⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨Nat.lt_of_lt_of_eq (by omega) hlen.symm,
                  seqAbcacbc_val_eq_of_val hpA_val (by omega)⟩))
            · right
              by_cases hi_ltA : i.1 + 2 ≤ pA
              · refine containsSeqCopy_abcacbc_of_vals 0 x.1 (xv - 1)
                  (by omega) (by omega) (by omega)
                  (pP - 2) pP (pP + 3) (pP + 4) (pD + 1) i.1 pA
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
                  exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
                · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
                  exact hpP_val
                · rw [getElem_val_insertAt_of_lt _ _ (by omega),
                    getElem_seqAbcacbc_region1_mod2 hn (by omega) (by omega)]
                  omega
                · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
                  exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
                · rw [getElem_val_insertAt_of_lt _ _ (by omega),
                    getElem_seqAbcacbc_region4 hn (by omega) (by omega)]
                  omega
                · exact getElem_val_insertAt_self i x rfl
                · rw [getElem_val_insertAt_of_gt _ _ (by omega),
                    getElem_seqAbcacbc_region5 hn (by omega) (by omega)]
                  omega
              · refine containsSeqCopy_abcacbc_of_vals 0 (xv + 1) x.1
                  (by omega) (by omega) (by omega)
                  (pP - 5) (pP - 3) pP (pP + 1) pA (pA + 1) i.1
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  (by rw [length_insertAt]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
                · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
                  exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
                · rw [getElem_val_insertAt_of_lt _ _ (by omega),
                    getElem_seqAbcacbc_region1_mod2 hn (by omega) (by omega)]
                  omega
                · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
                  exact hpP_val
                · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
                  exact getElem_seqAbcacbc_region1_mod0 hn (by omega) (by omega)
                · rw [getElem_val_insertAt_of_lt _ _ (by omega)]
                  exact hpA_val
                · rw [getElem_val_insertAt_of_lt _ _ (by omega),
                    getElem_seqAbcacbc_region5 hn (by omega) (by omega)]
                  omega
                · exact getElem_val_insertAt_self i x rfl

/-- For every `n ≥ 6`, `seqAbcacbc n` is `abcacbc`-saturated over `Fin n`. -/
theorem isSeqSaturated_seqAbcacbc {n : ℕ} (hn : 6 ≤ n) :
    IsSeqSaturated Set.univ patternAbcacbc (seqAbcacbc n) := by
  rw [isSeqSaturated_iff, isSeqSemisaturated_iff, distinctLetterCount_patternAbcacbc]
  refine ⟨⟨isRSparse_seqAbcacbc hn, fun _ _ ↦ trivial, fun i x _ ↦ ?_⟩, avoidsSeq_seqAbcacbc hn⟩
  by_cases hx0 : x.1 = 0
  · exact sat_seqAbcacbc_zero hn i x hx0
  · by_cases hx1 : x.1 = 1
    · exact sat_seqAbcacbc_one hn i x hx1
    · by_cases hx2 : x.1 = 2
      · exact sat_seqAbcacbc_two hn i x hx2
      · exact sat_seqAbcacbc_ge_three hn i x (by omega)

/-- Explicit linear upper bound `Sat(n, abcacbc) ≤ 5 * n - 9` for all `n ≥ 6`. -/
theorem seqSat_patternAbcacbc_le {n : ℕ} (hn : 6 ≤ n) :
    seqSat n patternAbcacbc ≤ 5 * n - 9 := by
  simpa [length_seqAbcacbc hn] using
    seqSat_le_length_of_isSeqSaturated (isSeqSaturated_seqAbcacbc hn)

/-- Proposition (`\label{fig: abcacbc}`, L250–252): `Sat(n, abcacbc) = O(n)`. -/
theorem seqSat_patternAbcacbc_isBigO :
    (fun n : ℕ ↦ (seqSat n patternAbcacbc : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [Filter.eventually_ge_atTop 6] with n hn
  rw [Real.norm_natCast, Real.norm_natCast]
  have hle : (seqSat n patternAbcacbc : ℝ) ≤ ((5 * n - 9 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (seqSat_patternAbcacbc_le hn)
  have hlin : ((5 * n - 9 : ℕ) : ℝ) ≤ 5 * (n : ℝ) := by
    exact_mod_cast (by omega : 5 * n - 9 ≤ 5 * n)
  exact hle.trans hlin

end AbcacbcSaturation

end Papers.arxiv_2512_17683
