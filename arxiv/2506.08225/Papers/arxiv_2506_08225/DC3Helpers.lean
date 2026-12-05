module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Francisco Olivares, Nicola
   Prezza, "Testing Suffixient Sets", arXiv:2506.08225, https://arxiv.org/abs/2506.08225.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08225.LinearPreproc

/-!
# DC3 / Skew Suffix Array Construction: Core Subroutines

This module provides the verified `O(n)` subroutines used by `dc3M` in `LinearSA.lean`:
shifted character access and triple ordering (`charAt`, `tripleEq`, `tripleLt`),
base-case insertion sort (`smallSortM` for `n ≤ 4`), mod-1/2 index bijections (`idx12`, `pos12`),
lexicographic triple naming (`assignNamesGoM`), rank scattering (`fillRank12GoM`), and
`O(1)`-comparator merging (`mergeM`).
-/

public section

namespace Papers.arxiv_2506_08225.DC3

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

/-! ## Shifted Character Access and Triple Comparisons -/

/-- Shifted character access on `s : Array ℕ`: returns `s[i] + 1` for `i < s.size`, and `0` as a
strictly smaller end-of-string sentinel for `i ≥ s.size`. -/
def charAt (s : Array ℕ) (i : ℕ) : ℕ :=
  if hi : i < s.size then s[i] + 1 else 0

private theorem cons_lt_cons_iff {a b : ℕ} {u v : List ℕ} :
    a :: u < b :: v ↔ a < b ∨ (a = b ∧ u < v) := by
  constructor
  · intro h; cases h with
    | rel hlt => exact Or.inl hlt
    | cons hlt => exact Or.inr ⟨rfl, hlt⟩
  · rintro (hlt | ⟨rfl, hlt⟩)
    · exact List.Lex.rel hlt
    · exact List.Lex.cons hlt

theorem charAt_lt (s : Array ℕ) {K : ℕ} (hK : ∀ c ∈ s.toList, c < K) (i : ℕ) :
    charAt s i < K + 1 := by
  unfold charAt
  split_ifs with hi
  · have hmem : s[i] ∈ s.toList := by
      have : i < s.toList.length := by simpa using hi
      exact Array.getElem_toList (xs := s) (i := i) (h := this) ▸ List.getElem_mem this
    have := hK _ hmem
    omega
  · omega

theorem charAt_eq_zero_iff (s : Array ℕ) (i : ℕ) :
    charAt s i = 0 ↔ s.size ≤ i := by
  by_cases hi : i < s.size
  · simp only [charAt, dite_eq_left hi]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · simp only [charAt, dite_eq_right hi]
    exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩

theorem drop_lt_drop_iff_charAt (s : Array ℕ) (i j : ℕ) :
    s.toList.drop i < s.toList.drop j ↔
      charAt s i < charAt s j ∨
        (charAt s i = charAt s j ∧ i < s.size ∧
          s.toList.drop (i + 1) < s.toList.drop (j + 1)) := by
  by_cases hi : i < s.size <;> by_cases hj : j < s.size
  · have hi' : i < s.toList.length := by simpa using hi
    have hj' : j < s.toList.length := by simpa using hj
    rw [List.drop_eq_getElem_cons hi', List.drop_eq_getElem_cons hj', cons_lt_cons_iff]
    simp only [Array.getElem_toList, charAt, dite_eq_left hi, dite_eq_left hj]
    constructor
    · rintro (h | ⟨heq, hlt⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, hi, hlt⟩
    · rintro (h | ⟨heq, _, hlt⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, hlt⟩
  · have hi' : i < s.toList.length := by simpa using hi
    have hj' : s.toList.length ≤ j := by simp; omega
    rw [List.drop_eq_getElem_cons hi', List.drop_of_length_le hj']
    simp only [charAt, hi, hj, ↓reduceDIte]
    constructor
    · intro h; cases h
    · rintro (h | ⟨h, _⟩) <;> omega
  · have hi' : s.toList.length ≤ i := by simp; omega
    have hj' : j < s.toList.length := by simpa using hj
    rw [List.drop_of_length_le hi', List.drop_eq_getElem_cons hj']
    simp only [charAt, hi, hj, ↓reduceDIte]
    exact ⟨fun _ ↦ Or.inl (by omega), fun _ ↦ List.Lex.nil⟩
  · have hi' : s.toList.length ≤ i := by simp; omega
    have hj' : s.toList.length ≤ j := by simp; omega
    rw [List.drop_of_length_le hi', List.drop_of_length_le hj']
    simp only [charAt, hi, hj, ↓reduceDIte, false_and, and_false, or_false, lt_self_iff_false]

/-- Equality of the 3-character DC3 triples starting at positions `i` and `j` (with zero-padded
`charAt`). -/
@[expose] def tripleEq (s : Array ℕ) (i j : ℕ) : Prop :=
  charAt s i = charAt s j ∧ charAt s (i + 1) = charAt s (j + 1) ∧
    charAt s (i + 2) = charAt s (j + 2)

/-- Strict lexicographic comparison of the 3-character DC3 triples starting at `i` and `j`. -/
@[expose] def tripleLt (s : Array ℕ) (i j : ℕ) : Prop :=
  charAt s i < charAt s j ∨
    (charAt s i = charAt s j ∧
      (charAt s (i + 1) < charAt s (j + 1) ∨
        (charAt s (i + 1) = charAt s (j + 1) ∧ charAt s (i + 2) < charAt s (j + 2))))

/-- Computable Boolean equality test for `tripleEq`. -/
def tripleEqBool (s : Array ℕ) (i j : ℕ) : Bool :=
  charAt s i == charAt s j && charAt s (i + 1) == charAt s (j + 1) &&
    charAt s (i + 2) == charAt s (j + 2)

theorem tripleEqBool_eq_true (s : Array ℕ) (i j : ℕ) :
    tripleEqBool s i j = true ↔ tripleEq s i j := by
  simp [tripleEqBool, tripleEq, and_assoc]

theorem drop_lt_of_tripleLt (s : Array ℕ) {i j : ℕ} (h : tripleLt s i j) :
    s.toList.drop i < s.toList.drop j := by
  rcases h with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩
  · exact (drop_lt_drop_iff_charAt s i j).mpr (Or.inl h0)
  · have hi : i < s.size := by
      by_contra hge
      have : charAt s (i + 1) = 0 := (charAt_eq_zero_iff s _).mpr (by omega)
      have : charAt s i = 0 := (charAt_eq_zero_iff s _).mpr (by omega)
      have : s.size ≤ j := (charAt_eq_zero_iff s _).mp (h0.symm.trans this)
      have : charAt s (j + 1) = 0 := (charAt_eq_zero_iff s _).mpr (by omega)
      omega
    rw [drop_lt_drop_iff_charAt]
    exact Or.inr ⟨h0, hi, (drop_lt_drop_iff_charAt s (i + 1) (j + 1)).mpr (Or.inl h1)⟩
  · have hi1 : i + 1 < s.size := by
      by_contra hge
      have : charAt s (i + 1) = 0 := (charAt_eq_zero_iff s _).mpr (by omega)
      have : s.size ≤ j + 1 := (charAt_eq_zero_iff s _).mp (h1.symm.trans this)
      have : charAt s (j + 2) = 0 := (charAt_eq_zero_iff s _).mpr (by omega)
      omega
    rw [drop_lt_drop_iff_charAt]
    refine Or.inr ⟨h0, by omega, (drop_lt_drop_iff_charAt s (i + 1) (j + 1)).mpr ?_⟩
    exact Or.inr ⟨h1, hi1, (drop_lt_drop_iff_charAt s (i + 2) (j + 2)).mpr (Or.inl h2)⟩

theorem drop_lt_iff_drop_add_three_of_tripleEq (s : Array ℕ) {i j : ℕ}
    (h : tripleEq s i j) :
    s.toList.drop i < s.toList.drop j ↔ s.toList.drop (i + 3) < s.toList.drop (j + 3) := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [drop_lt_drop_iff_charAt s i j]
  simp only [h0, lt_self_iff_false, false_or, true_and]
  by_cases hi0 : i < s.size
  · simp only [hi0, true_and]
    rw [drop_lt_drop_iff_charAt s (i + 1) (j + 1)]
    simp only [h1, lt_self_iff_false, false_or, true_and]
    by_cases hi1 : i + 1 < s.size
    · simp only [hi1, true_and]
      rw [drop_lt_drop_iff_charAt s (i + 2) (j + 2)]
      simp only [h2, lt_self_iff_false, false_or, true_and]
      by_cases hi2 : i + 2 < s.size
      · simp only [hi2, true_and]
      · have hj2 : s.size ≤ j + 2 :=
          (charAt_eq_zero_iff s _).mp (h2.symm.trans ((charAt_eq_zero_iff s _).mpr (by omega)))
        have hdi : s.toList.drop (i + 3) = [] := List.drop_of_length_le (by simp; omega)
        have hdj : s.toList.drop (j + 3) = [] := List.drop_of_length_le (by simp; omega)
        simp [hi2, hdi, hdj]
    · have hj1 : s.size ≤ j + 1 :=
        (charAt_eq_zero_iff s _).mp (h1.symm.trans ((charAt_eq_zero_iff s _).mpr (by omega)))
      have hdi : s.toList.drop (i + 3) = [] := List.drop_of_length_le (by simp; omega)
      have hdj : s.toList.drop (j + 3) = [] := List.drop_of_length_le (by simp; omega)
      simp [hi1, hdi, hdj]
  · have hj0 : s.size ≤ j :=
      (charAt_eq_zero_iff s _).mp (h0.symm.trans ((charAt_eq_zero_iff s _).mpr (by omega)))
    have hdi : s.toList.drop (i + 3) = [] := List.drop_of_length_le (by simp; omega)
    have hdj : s.toList.drop (j + 3) = [] := List.drop_of_length_le (by simp; omega)
    simp [hi0, hdi, hdj]

theorem add_two_lt_of_tripleEq_ne (s : Array ℕ) {i j : ℕ}
    (hi : i ≤ s.size) (hj : j ≤ s.size) (hne : i ≠ j) (heq : tripleEq s i j) :
    i + 2 < s.size ∧ j + 2 < s.size := by
  obtain ⟨h0, h1, h2⟩ := heq
  have hlt0 : i < s.size ∧ j < s.size := by
    by_contra hnot
    by_cases h1' : i < s.size
    · have hj' : s.size ≤ j := by omega
      have := (charAt_eq_zero_iff s j).mpr hj'
      have := (charAt_eq_zero_iff s i).mp (h0.trans this)
      omega
    · have hi' : s.size ≤ i := by omega
      have := (charAt_eq_zero_iff s i).mpr hi'
      have := (charAt_eq_zero_iff s j).mp (h0.symm.trans this)
      omega
  have hlt1 : i + 1 < s.size ∧ j + 1 < s.size := by
    by_contra hnot
    by_cases h1' : i + 1 < s.size
    · have hj' : s.size ≤ j + 1 := by omega
      have := (charAt_eq_zero_iff s (j + 1)).mpr hj'
      have := (charAt_eq_zero_iff s (i + 1)).mp (h1.trans this)
      omega
    · have hi' : s.size ≤ i + 1 := by omega
      have := (charAt_eq_zero_iff s (i + 1)).mpr hi'
      have := (charAt_eq_zero_iff s (j + 1)).mp (h1.symm.trans this)
      omega
  by_contra hnot
  by_cases h1' : i + 2 < s.size
  · have hj' : s.size ≤ j + 2 := by omega
    have := (charAt_eq_zero_iff s (j + 2)).mpr hj'
    have := (charAt_eq_zero_iff s (i + 2)).mp (h2.trans this)
    omega
  · have hi' : s.size ≤ i + 2 := by omega
    have := (charAt_eq_zero_iff s (i + 2)).mpr hi'
    have := (charAt_eq_zero_iff s (j + 2)).mp (h2.symm.trans this)
    omega

/-! ## Base-Case Insertion Sort (`n ≤ 4`) -/

private def insertPosM (s : List ℕ) (x : ℕ) : List ℕ → TimeM ResourceCost (List ℕ)
  | [] => do
    tickCost 1 1
    pure [x]
  | y :: ys => do
    tickCost (s.length + 1) 1
    if s.drop x ≤ s.drop y then
      pure (x :: y :: ys)
    else do
      let rest ← insertPosM s x ys
      pure (y :: rest)

private theorem insertPosM_perm (s : List ℕ) (x : ℕ) (xs : List ℕ) :
    (insertPosM s x xs).ret.Perm (x :: xs) := by
  induction xs with
  | nil => simp [insertPosM]
  | cons y ys ih =>
    simp only [insertPosM, TimeM.ret_bind]
    split_ifs
    · exact List.Perm.refl _
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem insertPosM_pairwise (s : List ℕ) (x : ℕ) {xs : List ℕ}
    (hxs : xs.Pairwise (fun a b ↦ s.drop a ≤ s.drop b)) :
    (insertPosM s x xs).ret.Pairwise (fun a b ↦ s.drop a ≤ s.drop b) := by
  induction xs with
  | nil => simp [insertPosM]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hxs
    simp only [insertPosM, TimeM.ret_bind]
    split_ifs with hle
    · simp only [TimeM.ret_pure, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, hxs⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hle
      · exact le_trans hle (hxs.1 z hzy)
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, ih hxs.2⟩
      have hz' := (insertPosM_perm s x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hz' with rfl | hzy
      · exact le_of_lt (not_le.mp hle)
      · exact hxs.1 z hzy

private theorem time_insertPosM_le (s : List ℕ) (x : ℕ) (xs : List ℕ) :
    (insertPosM s x xs).time.time ≤ (s.length + 1) * (xs.length + 1) := by
  induction xs with
  | nil =>
    simp only [insertPosM, TimeM.time_bind, TimeM.time_pure, ResourceCost.add_time, time_tickCost,
      ResourceCost.zero_time, List.length_nil]
    omega
  | cons y ys ih =>
    simp only [insertPosM, TimeM.time_bind, ResourceCost.add_time, time_tickCost, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure, ResourceCost.zero_time]
      have : (s.length + 1) * (ys.length + 1 + 1) =
          (s.length + 1) * (ys.length + 1) + (s.length + 1) := Nat.mul_succ _ _
      omega
    · simp only [TimeM.time_bind, TimeM.time_pure, ResourceCost.add_time, ResourceCost.zero_time]
      have : (s.length + 1) * (ys.length + 1 + 1) =
          (s.length + 1) * (ys.length + 1) + (s.length + 1) := Nat.mul_succ _ _
      omega

private theorem words_insertPosM_le (s : List ℕ) (x : ℕ) (xs : List ℕ) :
    (insertPosM s x xs).time.words ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [insertPosM]
  | cons y ys ih =>
    simp only [insertPosM, TimeM.time_bind, ResourceCost.add_words, time_tickCost, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure, ResourceCost.zero_words]; omega
    · simp only [TimeM.time_bind, TimeM.time_pure, ResourceCost.add_words, ResourceCost.zero_words]
      omega

private def smallSortGoM (s : List ℕ) : List ℕ → TimeM ResourceCost (List ℕ)
  | [] => pure []
  | x :: xs => do
    let rest ← smallSortGoM s xs
    insertPosM s x rest

private theorem smallSortGoM_perm (s xs : List ℕ) :
    (smallSortGoM s xs).ret.Perm xs := by
  induction xs with
  | nil => simp [smallSortGoM]
  | cons x xs ih =>
    simp only [smallSortGoM, TimeM.ret_bind]
    exact (insertPosM_perm s x _).trans (List.Perm.cons x ih)

private theorem smallSortGoM_pairwise (s xs : List ℕ) :
    (smallSortGoM s xs).ret.Pairwise (fun a b ↦ s.drop a ≤ s.drop b) := by
  induction xs with
  | nil => simp [smallSortGoM]
  | cons x xs ih =>
    simp only [smallSortGoM, TimeM.ret_bind]
    exact insertPosM_pairwise s x ih

private theorem time_smallSortGoM_le (s xs : List ℕ) :
    (smallSortGoM s xs).time.time ≤ (s.length + 1) * xs.length * xs.length := by
  induction xs with
  | nil => simp [smallSortGoM]
  | cons x xs ih =>
    simp only [smallSortGoM, TimeM.time_bind, ResourceCost.add_time, List.length_cons]
    have h1 := time_insertPosM_le s x (smallSortGoM s xs).ret
    rw [(smallSortGoM_perm s xs).length_eq] at h1
    have hmul : (s.length + 1) * (xs.length + 1) * (xs.length + 1) =
        (s.length + 1) * xs.length * xs.length +
          (s.length + 1) * (xs.length + 1) + (s.length + 1) * xs.length := by
      calc (s.length + 1) * (xs.length + 1) * (xs.length + 1)
          = ((s.length + 1) * xs.length + (s.length + 1)) * (xs.length + 1) := by
              rw [Nat.mul_add (s.length + 1) xs.length 1, Nat.mul_one]
        _ = (s.length + 1) * xs.length * (xs.length + 1) + (s.length + 1) * (xs.length + 1) := by
              rw [Nat.add_mul]
        _ = (s.length + 1) * xs.length * xs.length + (s.length + 1) * xs.length +
              (s.length + 1) * (xs.length + 1) := by
              rw [Nat.mul_add ((s.length + 1) * xs.length) xs.length 1, Nat.mul_one]
        _ = _ := by omega
    omega

private theorem words_smallSortGoM_le (s xs : List ℕ) :
    (smallSortGoM s xs).time.words ≤ xs.length * xs.length := by
  induction xs with
  | nil => simp [smallSortGoM]
  | cons x xs ih =>
    simp only [smallSortGoM, TimeM.time_bind, ResourceCost.add_words, List.length_cons]
    have h1 := words_insertPosM_le s x (smallSortGoM s xs).ret
    rw [(smallSortGoM_perm s xs).length_eq] at h1
    have hsq : (xs.length + 1) * (xs.length + 1) = xs.length * xs.length + 2 * xs.length + 1 := by
      rw [Nat.succ_mul, Nat.mul_succ]; omega
    omega

/-- Direct suffix sorting for the DC3 base case (`s.length ≤ 4`), instrumented with `ResourceCost`.
-/
def smallSortM (s : List ℕ) : TimeM ResourceCost (List ℕ) := do
  tickCost (s.length + 1) (s.length + 1)
  smallSortGoM s (List.range s.length)

theorem isSuffixArray_smallSortM (s : List ℕ) :
    IsSuffixArray s (smallSortM s).ret := by
  have hperm : (smallSortM s).ret.Perm (List.range s.length) := by
    simpa only [smallSortM, TimeM.ret_bind] using smallSortGoM_perm s (List.range s.length)
  refine ⟨hperm, ?_⟩
  have hle : (smallSortM s).ret.Pairwise (fun a b ↦ s.drop a ≤ s.drop b) := by
    simpa only [smallSortM, TimeM.ret_bind] using smallSortGoM_pairwise s (List.range s.length)
  have hnd : (smallSortM s).ret.Nodup := hperm.nodup_iff.mpr List.nodup_range
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : (smallSortM s).ret[i] ≠ (smallSortM s).ret[j] :=
    fun heq ↦ absurd ((hnd.getElem_inj_iff).mp heq) (Nat.ne_of_lt hij)
  have hlt1 : (smallSortM s).ret[i] < s.length :=
    List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem hi))
  have hlt2 : (smallSortM s).ret[j] < s.length :=
    List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem hj))
  have hdne : s.drop (smallSortM s).ret[i] ≠ s.drop (smallSortM s).ret[j] := fun heq ↦ by
    have := congrArg List.length heq
    simp only [List.length_drop] at this
    omega
  exact lt_of_le_of_ne (hle i j hi hj hij) hdne

theorem time_smallSortM_le (s : List ℕ) (hn : s.length ≤ 4) :
    (smallSortM s).time.time ≤ 21 * s.length + 1 := by
  simp only [smallSortM, TimeM.time_bind, ResourceCost.add_time, time_tickCost]
  have h := time_smallSortGoM_le s (List.range s.length)
  rw [List.length_range] at h
  have hmul : (s.length + 1) * s.length * s.length ≤ 20 * s.length := by
    have h1 : (s.length + 1) * s.length ≤ 20 := by
      have : s.length = 0 ∨ s.length = 1 ∨ s.length = 2 ∨ s.length = 3 ∨ s.length = 4 := by omega
      rcases this with h0 | h0 | h0 | h0 | h0 <;> simp [h0]
    exact Nat.mul_le_mul_right s.length h1
  omega

theorem words_smallSortM_le (s : List ℕ) (hn : s.length ≤ 4) :
    (smallSortM s).time.words ≤ 5 * s.length + 1 := by
  simp only [smallSortM, TimeM.time_bind, ResourceCost.add_words, time_tickCost]
  have h := words_smallSortGoM_le s (List.range s.length)
  rw [List.length_range] at h
  have hmul : s.length * s.length ≤ 4 * s.length := Nat.mul_le_mul_right s.length hn
  omega

/-! ## DC3 Indexing Bijection, Naming, Rank Scatter, and Merge -/

/-- Maps a non-multiple-of-3 text position `p` into the compact DC3 recursive array index, placing
`p ≡ 1 (mod 3)` first and `p ≡ 2 (mod 3)` after offset `n0`. -/
@[expose] def idx12 (n0 p : ℕ) : ℕ :=
  if p % 3 = 1 then p / 3 else n0 + p / 3

/-- Inverse of `idx12`: maps a compact DC3 recursive array index `j` back to its text position
`p ≡ 1, 2 (mod 3)`. -/
@[expose] def pos12 (n0 j : ℕ) : ℕ :=
  if j < n0 then 3 * j + 1 else 3 * (j - n0) + 2

theorem pos12_idx12 {n0 n2 p : ℕ}
    (hp : (p % 3 = 1 ∧ p / 3 < n0) ∨ (p % 3 = 2 ∧ p / 3 < n2)) :
    pos12 n0 (idx12 n0 p) = p := by
  unfold idx12 pos12
  rcases hp with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
  · simp only [h1, ↓reduceIte, hlt]; omega
  · have hne : ¬ p % 3 = 1 := by omega
    have hge : ¬ n0 + p / 3 < n0 := by omega
    simp only [hne, ↓reduceIte, hge]; omega

theorem idx12_pos12 (n0 j : ℕ) :
    idx12 n0 (pos12 n0 j) = j := by
  unfold pos12 idx12
  split_ifs with h1 h2 h2 <;> omega

theorem idx12_lt {n0 n2 p : ℕ}
    (hp : (p % 3 = 1 ∧ p / 3 < n0) ∨ (p % 3 = 2 ∧ p / 3 < n2)) :
    idx12 n0 p < n0 + n2 := by
  unfold idx12
  rcases hp with ⟨h1, hlt⟩ | ⟨h2, hlt⟩ <;> split_ifs <;> omega

theorem pos12_le {n j : ℕ} (hj : j < (n + 2) / 3 + n / 3) :
    pos12 ((n + 2) / 3) j ≤ n := by
  unfold pos12
  split_ifs <;> omega

theorem pos12_mod_ne_zero (n0 j : ℕ) : pos12 n0 j % 3 ≠ 0 := by
  unfold pos12; split_ifs <;> omega

theorem pos12_succ {n j : ℕ} (hj : j < (n + 2) / 3 + n / 3)
    (h2 : pos12 ((n + 2) / 3) j + 2 < n) :
    (j + 1 < (n + 2) / 3 + n / 3 ∧
      pos12 ((n + 2) / 3) (j + 1) = pos12 ((n + 2) / 3) j + 3) ∨
    (j + 1 = (n + 2) / 3 + n / 3 ∧ pos12 ((n + 2) / 3) j + 3 = n) := by
  unfold pos12 at h2 ⊢
  by_cases h1 : j < (n + 2) / 3
  · simp only [h1, ↓reduceIte] at h2 ⊢
    left
    have hj1 : j + 1 < (n + 2) / 3 := by omega
    refine ⟨by omega, ?_⟩
    simp only [hj1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte] at h2 ⊢
    by_cases hlt : j + 1 < (n + 2) / 3 + n / 3
    · left
      have hj1 : ¬ j + 1 < (n + 2) / 3 := by omega
      refine ⟨hlt, ?_⟩
      simp only [hj1, ↓reduceIte]; omega
    · right
      omega

theorem pos12_injective (n0 : ℕ) : Function.Injective (pos12 n0) := by
  intro j₁ j₂ heq
  unfold pos12 at heq
  split_ifs at heq <;> omega

/-- Scans radix-sorted `i ≢ 0 (mod 3)` positions to assign dense lexicographic triple names into
`out` and count the number of distinct triples. -/
def assignNamesGoM (s : Array ℕ) (n0 : ℕ) :
    List ℕ → Option ℕ → ℕ → Array ℕ → TimeM ResourceCost (Array ℕ × ℕ)
  | [], _, cnt, out => pure (out, cnt)
  | p :: ps, none, _, out => do
    tickTime 1
    assignNamesGoM s n0 ps (some p) 1 (out.set! (idx12 n0 p) 0)
  | p :: ps, some q, cnt, out => do
    tickTime 1
    if tripleEqBool s q p then
      assignNamesGoM s n0 ps (some p) cnt (out.set! (idx12 n0 p) (cnt - 1))
    else
      assignNamesGoM s n0 ps (some p) (cnt + 1) (out.set! (idx12 n0 p) cnt)

theorem size_assignNamesGoM (s : Array ℕ) (n0 : ℕ) (ps : List ℕ) (prev : Option ℕ)
    (cnt : ℕ) (out : Array ℕ) :
    (assignNamesGoM s n0 ps prev cnt out).ret.1.size = out.size := by
  induction ps generalizing prev cnt out with
  | nil => rfl
  | cons p ps ih =>
    cases prev with
    | none =>
      simp only [assignNamesGoM, TimeM.ret_bind]
      rw [ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    | some q =>
      simp only [assignNamesGoM, TimeM.ret_bind]
      split_ifs <;> rw [ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem time_assignNamesGoM (s : Array ℕ) (n0 : ℕ) (ps : List ℕ) (prev : Option ℕ)
    (cnt : ℕ) (out : Array ℕ) :
    (assignNamesGoM s n0 ps prev cnt out).time.time = ps.length := by
  induction ps generalizing prev cnt out with
  | nil => simp [assignNamesGoM]
  | cons p ps ih =>
    cases prev with
    | none =>
      simp only [assignNamesGoM, TimeM.time_bind, ResourceCost.add_time, time_tickTime,
        List.length_cons, ih]
      omega
    | some q =>
      simp only [assignNamesGoM, TimeM.time_bind, ResourceCost.add_time, time_tickTime,
        List.length_cons]
      split_ifs <;> (rw [ih]; omega)

theorem words_assignNamesGoM (s : Array ℕ) (n0 : ℕ) (ps : List ℕ) (prev : Option ℕ)
    (cnt : ℕ) (out : Array ℕ) :
    (assignNamesGoM s n0 ps prev cnt out).time.words = 0 := by
  induction ps generalizing prev cnt out with
  | nil => simp [assignNamesGoM]
  | cons p ps ih =>
    cases prev with
    | none =>
      simp only [assignNamesGoM, TimeM.time_bind, ResourceCost.add_words, time_tickTime, ih]
    | some q =>
      simp only [assignNamesGoM, TimeM.time_bind, ResourceCost.add_words, time_tickTime]
      split_ifs <;> simp [ih]

theorem cnt_assignNamesGoM_le (s : Array ℕ) (n0 : ℕ) (ps : List ℕ) (prev : Option ℕ)
    (cnt : ℕ) (out : Array ℕ) :
    (assignNamesGoM s n0 ps prev cnt out).ret.2 ≤ cnt + ps.length := by
  induction ps generalizing prev cnt out with
  | nil => simp [assignNamesGoM]
  | cons p ps ih =>
    cases prev with
    | none =>
      simp only [assignNamesGoM, TimeM.ret_bind, List.length_cons]
      have := ih (some p) 1 (out.set! (idx12 n0 p) 0)
      omega
    | some q =>
      simp only [assignNamesGoM, TimeM.ret_bind, List.length_cons]
      split_ifs
      · have := ih (some p) cnt (out.set! (idx12 n0 p) (cnt - 1))
        omega
      · have := ih (some p) (cnt + 1) (out.set! (idx12 n0 p) cnt)
        omega

private theorem assignNamesGoM_getElem_of_not_mem (s : Array ℕ) (n0 : ℕ) (ps : List ℕ)
    (prev : Option ℕ) (cnt : ℕ) (out : Array ℕ) {k : ℕ} (hk : k < out.size)
    (hnot : ∀ p ∈ ps, idx12 n0 p ≠ k) :
    (assignNamesGoM s n0 ps prev cnt out).ret.1[k]'(by rw [size_assignNamesGoM]; exact hk) =
      out[k] := by
  induction ps generalizing prev cnt out with
  | nil => rfl
  | cons p ps ih =>
    have hne : idx12 n0 p ≠ k := hnot p List.mem_cons_self
    have hrest : ∀ q ∈ ps, idx12 n0 q ≠ k := fun q hq ↦ hnot q (List.mem_cons_of_mem p hq)
    have hsz : ∀ v, (out.set! (idx12 n0 p) v).size = out.size := fun v ↦ by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    have hget : ∀ v, (out.set! (idx12 n0 p) v)[k]'(by rw [hsz]; exact hk) = out[k] := fun v ↦ by
      simp only [Array.set!_eq_setIfInBounds]
      exact Array.getElem_setIfInBounds_ne (by omega) hne
    cases prev with
    | none =>
      have hret : (assignNamesGoM s n0 (p :: ps) none cnt out).ret =
          (assignNamesGoM s n0 ps (some p) 1 (out.set! (idx12 n0 p) 0)).ret := rfl
      simp only [hret]
      exact (ih _ _ _ (by rw [hsz]; exact hk) hrest).trans (hget 0)
    | some q =>
      by_cases hb : tripleEqBool s q p = true
      · have hret : (assignNamesGoM s n0 (p :: ps) (some q) cnt out).ret =
            (assignNamesGoM s n0 ps (some p) cnt (out.set! (idx12 n0 p) (cnt - 1))).ret := by
          simp [assignNamesGoM, hb]
        simp only [hret]
        exact (ih _ _ _ (by rw [hsz]; exact hk) hrest).trans (hget _)
      · have hbf : tripleEqBool s q p = false := Bool.eq_false_iff.mpr hb
        have hret : (assignNamesGoM s n0 (p :: ps) (some q) cnt out).ret =
            (assignNamesGoM s n0 ps (some p) (cnt + 1) (out.set! (idx12 n0 p) cnt)).ret := by
          simp [assignNamesGoM, hbf]
        simp only [hret]
        exact (ih _ _ _ (by rw [hsz]; exact hk) hrest).trans (hget _)

/-- Full invariant for `assignNamesGoM`: on a `Nodup` list `ps` sorted weakly by `triple` whose
`idx12` values are distinct and `< out.size`, every `p ∈ ps` receives a name `< finalCnt` such
that:
1. names strictly increase across adjacent distinct triples and stay equal on equal triples;
2. if `finalCnt = cnt + ps.length` (when `prev = none`, `finalCnt = ps.length`), then `ps` is
   strictly sorted by `tripleLt`. -/
theorem assignNamesGoM_spec (s : Array ℕ) (n0 : ℕ) (ps : List ℕ) (prev : Option ℕ)
    (cnt : ℕ) (out : Array ℕ)
    (hnd : (ps.map (idx12 n0)).Nodup)
    (hlt : ∀ p ∈ ps, idx12 n0 p < out.size)
    (hpw : ps.Pairwise (fun a b ↦ tripleLt s a b ∨ tripleEq s a b))
    (hprev : ∀ q, prev = some q → 0 < cnt ∧ ∀ p ∈ ps, tripleLt s q p ∨ tripleEq s q p) :
    let res := (assignNamesGoM s n0 ps prev cnt out).ret
    (∀ p (hp : p ∈ ps),
      (∀ q, prev = some q →
        (tripleEq s q p →
          res.1[idx12 n0 p]'(by rw [size_assignNamesGoM]; exact hlt p hp) = cnt - 1) ∧
        (tripleLt s q p →
          cnt ≤ res.1[idx12 n0 p]'(by rw [size_assignNamesGoM]; exact hlt p hp))) ∧
      res.1[idx12 n0 p]'(by rw [size_assignNamesGoM]; exact hlt p hp) < res.2) ∧
    (∀ a (ha : a ∈ ps) b (hb : b ∈ ps),
      (tripleLt s a b →
        res.1[idx12 n0 a]'(by rw [size_assignNamesGoM]; exact hlt a ha) <
          res.1[idx12 n0 b]'(by rw [size_assignNamesGoM]; exact hlt b hb)) ∧
      (tripleEq s a b →
        res.1[idx12 n0 a]'(by rw [size_assignNamesGoM]; exact hlt a ha) =
          res.1[idx12 n0 b]'(by rw [size_assignNamesGoM]; exact hlt b hb))) ∧
    (res.2 = cnt + ps.length → ps.Pairwise (tripleLt s)) := by
  induction ps generalizing prev cnt out with
  | nil =>
    dsimp only
    exact ⟨(fun _ h ↦ nomatch h), (fun _ h _ _ ↦ nomatch h), (fun _ ↦ List.Pairwise.nil)⟩
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hnot : ∀ q ∈ ps, idx12 n0 q ≠ idx12 n0 p := fun q hq heq ↦ hnd.1 ⟨q, hq, heq⟩
    rw [List.pairwise_cons] at hpw
    have hp_lt : idx12 n0 p < out.size := hlt p List.mem_cons_self
    have hps_lt : ∀ q ∈ ps, idx12 n0 q < out.size := fun q hq ↦ hlt q (List.mem_cons_of_mem p hq)
    set name : ℕ := prev.elim 0 (fun q ↦ if tripleEqBool s q p then cnt - 1 else cnt)
    set cnt' : ℕ := prev.elim 1 (fun q ↦ if tripleEqBool s q p then cnt else cnt + 1)
    set out' : Array ℕ := out.set! (idx12 n0 p) name
    have hcnt'_pos : 0 < cnt' := by
      cases prev with
      | none => dsimp only [cnt', Option.elim]; omega
      | some q =>
        have hpos := (hprev q rfl).1
        dsimp only [cnt', Option.elim]; split_ifs <;> omega
    have hname_eq : name = cnt' - 1 := by
      cases prev with
      | none => rfl
      | some q =>
        have hpos := (hprev q rfl).1
        dsimp only [name, cnt', Option.elim]; split_ifs <;> omega
    have hsz' : out'.size = out.size := by
      rw [show out' = out.set! (idx12 n0 p) name from rfl, Array.set!_eq_setIfInBounds,
        Array.size_setIfInBounds]
    have hps_lt' : ∀ q ∈ ps, idx12 n0 q < out'.size := fun q hq ↦ by rw [hsz']; exact hps_lt q hq
    have hres_eq : (assignNamesGoM s n0 (p :: ps) prev cnt out).ret =
        (assignNamesGoM s n0 ps (some p) cnt' out').ret := by
      cases prev with
      | none => rfl
      | some q =>
        dsimp only [cnt', out', name, Option.elim]
        by_cases hb : tripleEqBool s q p = true
        · simp [assignNamesGoM, hb]
        · have hbf : tripleEqBool s q p = false := Bool.eq_false_iff.mpr hb
          simp [assignNamesGoM, hbf]
    have hih := ih (some p) cnt' out' hnd.2 hps_lt' hpw.2
      (fun q hq ↦ by cases Option.some.inj hq; exact ⟨hcnt'_pos, hpw.1⟩)
    obtain ⟨hmem_ih, hord_ih, hstrict_ih⟩ := hih
    have hp_val : (assignNamesGoM s n0 ps (some p) cnt' out').ret.1[idx12 n0 p]'(by
        rw [size_assignNamesGoM, hsz']; exact hp_lt) = name := by
      rw [assignNamesGoM_getElem_of_not_mem s n0 ps (some p) cnt' out'
        (by rw [hsz']; exact hp_lt) hnot]
      simp only [out', Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self]
    have hcnt'_le : cnt' ≤ (assignNamesGoM s n0 ps (some p) cnt' out').ret.2 := by
      clear hmem_ih hord_ih hstrict_ih hp_val hres_eq
      suffices h : ∀ (l : List ℕ) (q c : ℕ) (o : Array ℕ),
          0 < c → c ≤ (assignNamesGoM s n0 l (some q) c o).ret.2 from
        h ps p cnt' out' hcnt'_pos
      intro l
      induction l with
      | nil => intro _ _ _ _; exact le_refl _
      | cons a as iha =>
        intro q c o hpos
        simp only [assignNamesGoM, TimeM.ret_bind]
        split_ifs
        · exact iha a c (o.set! (idx12 n0 a) (c - 1)) hpos
        · have := iha a (c + 1) (o.set! (idx12 n0 a) c) (by omega)
          omega
    dsimp only at hmem_ih hord_ih hstrict_ih ⊢
    simp only [hres_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · refine ⟨fun q hq ↦ ?_, by rw [hp_val]; omega⟩
        have hpos := (hprev q hq).1
        rw [hp_val]
        have hname_q : name = if tripleEqBool s q r then cnt - 1 else cnt := by
          simp only [name, hq, Option.elim_some]
        rw [hname_q]
        constructor
        · intro heq
          have hb : tripleEqBool s q r = true := (tripleEqBool_eq_true s q r).mpr heq
          simp [hb]
        · intro hlt'
          have hb : tripleEqBool s q r = false := by
            by_contra h
            have heq := (tripleEqBool_eq_true s q r).mp (Bool.eq_true_of_not_eq_false h)
            unfold tripleEq at heq; unfold tripleLt at hlt'; omega
          simp [hb]
      · obtain ⟨hpr_r, hlt_r⟩ := hmem_ih r hr'
        refine ⟨fun q hq ↦ ?_, hlt_r⟩
        have hqp := (hprev q hq).2 p List.mem_cons_self
        have hpr_eq := (hpr_r p rfl).1
        have hpr_lt := (hpr_r p rfl).2
        have hpos := (hprev q hq).1
        have hcnt'_q : cnt' = if tripleEqBool s q p then cnt else cnt + 1 := by
          simp only [cnt', hq, Option.elim_some]
        constructor
        · intro hqr
          have hqp_eq : tripleEq s q p := by
            have hpr_le := hpw.1 r hr'
            unfold tripleEq at hqr hqp hpr_le ⊢; unfold tripleLt at hqp hpr_le; omega
          have hpr_e : tripleEq s p r := by
            unfold tripleEq at hqr hqp_eq ⊢; omega
          have hb : tripleEqBool s q p = true := (tripleEqBool_eq_true s q p).mpr hqp_eq
          have hcnt'_eq : cnt' = cnt := by rw [hcnt'_q, hb]; simp
          rw [hpr_eq hpr_e, hcnt'_eq]
        · intro hqr
          by_cases hqp_e : tripleEq s q p
          · have hpr_l : tripleLt s p r := by
              unfold tripleEq at hqp_e; unfold tripleLt at hqr ⊢; omega
            have hb : tripleEqBool s q p = true := (tripleEqBool_eq_true s q p).mpr hqp_e
            have hcnt'_eq : cnt' = cnt := by rw [hcnt'_q, hb]; simp
            have := hpr_lt hpr_l
            omega
          · have hb : tripleEqBool s q p = false := by
              by_contra h
              exact hqp_e ((tripleEqBool_eq_true s q p).mp (Bool.eq_true_of_not_eq_false h))
            have hcnt'_eq : cnt' = cnt + 1 := by rw [hcnt'_q, hb]; simp
            rcases hpw.1 r hr' with hpr_l | hpr_e
            · have := hpr_lt hpr_l; omega
            · have := hpr_eq hpr_e; omega
    · intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨fun h ↦ by unfold tripleLt at h; omega, fun _ ↦ rfl⟩
      · rw [hp_val, hname_eq]
        obtain ⟨hpr_b, -⟩ := hmem_ih b hb'
        exact ⟨fun h ↦ by have := (hpr_b a rfl).2 h; omega,
               fun h ↦ ((hpr_b a rfl).1 h).symm⟩
      · rw [hp_val, hname_eq]
        obtain ⟨hpr_a, -⟩ := hmem_ih a ha'
        have hpa := hpw.1 a ha'
        exact ⟨fun h ↦ by unfold tripleLt at h hpa; unfold tripleEq at hpa; omega,
               fun h ↦ (hpr_a b rfl).1 (by unfold tripleEq at h ⊢; omega)⟩
      · exact hord_ih a ha' b hb'
    · intro hfull
      simp only [List.length_cons] at hfull
      have hmax := cnt_assignNamesGoM_le s n0 ps (some p) cnt' out'
      have hcnt'_le_succ : cnt' ≤ cnt + 1 := by
        cases prev with
        | none => simp only [cnt', Option.elim_none]; omega
        | some q => simp only [cnt', Option.elim_some]; split_ifs <;> omega
      have hcnt'_eq : cnt' = cnt + 1 := by omega
      have hstrict_ps : ps.Pairwise (tripleLt s) := hstrict_ih (by omega)
      rw [List.pairwise_cons]
      refine ⟨fun r hr ↦ ?_, hstrict_ps⟩
      by_cases hpeq : tripleEq s p r
      · exfalso
        cases ps with
        | nil => cases hr
        | cons q qs =>
          have hqp : tripleEq s p q := by
            rcases List.mem_cons.mp hr with rfl | hrq
            · exact hpeq
            · have hpq := hpw.1 q List.mem_cons_self
              have hqr := (List.pairwise_cons.mp hpw.2).1 r hrq
              unfold tripleEq at hpeq hpq hqr ⊢; unfold tripleLt at hpq hqr; omega
          have hbq : tripleEqBool s p q = true := (tripleEqBool_eq_true s p q).mpr hqp
          have hstep : (assignNamesGoM s n0 (q :: qs) (some p) cnt' out').ret.2 ≤
              cnt' + qs.length := by
            simp only [assignNamesGoM, TimeM.ret_bind, hbq, ↓reduceIte]
            exact cnt_assignNamesGoM_le s n0 qs (some q) cnt' _
          simp only [List.length_cons] at hfull
          omega
      · rcases hpw.1 r hr with hlt' | heq'
        · exact hlt'
        · exact absurd heq' hpeq

/-- Scatters 1-based inverse ranks for the sorted `i ≢ 0 (mod 3)` suffix list into `rk`. -/
def fillRank12GoM : List ℕ → ℕ → Array ℕ → TimeM ResourceCost (Array ℕ)
  | [], _, rk => pure rk
  | p :: ps, r, rk => do
    tickTime 1
    fillRank12GoM ps (r + 1) (rk.set! p r)

theorem size_fillRank12GoM (ps : List ℕ) (r : ℕ) (rk : Array ℕ) :
    (fillRank12GoM ps r rk).ret.size = rk.size := by
  induction ps generalizing r rk with
  | nil => rfl
  | cons p ps ih =>
    simp only [fillRank12GoM, TimeM.ret_bind]
    rw [ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem time_fillRank12GoM (ps : List ℕ) (r : ℕ) (rk : Array ℕ) :
    (fillRank12GoM ps r rk).time.time = ps.length := by
  induction ps generalizing r rk with
  | nil => simp [fillRank12GoM]
  | cons p ps ih =>
    simp only [fillRank12GoM, TimeM.time_bind, ResourceCost.add_time, time_tickTime,
      List.length_cons, ih]
    omega

theorem words_fillRank12GoM (ps : List ℕ) (r : ℕ) (rk : Array ℕ) :
    (fillRank12GoM ps r rk).time.words = 0 := by
  induction ps generalizing r rk with
  | nil => simp [fillRank12GoM]
  | cons p ps ih =>
    simp only [fillRank12GoM, TimeM.time_bind, ResourceCost.add_words, time_tickTime, ih]

theorem fillRank12GoM_getD_of_not_mem (ps : List ℕ) (r : ℕ) (rk : Array ℕ)
    {x : ℕ} (hx : x ∉ ps) :
    (fillRank12GoM ps r rk).ret.getD x 0 = rk.getD x 0 := by
  induction ps generalizing r rk with
  | nil => rfl
  | cons p ps ih =>
    rw [List.mem_cons, not_or] at hx
    simp only [fillRank12GoM, TimeM.ret_bind]
    rw [ih (r + 1) _ hx.2]
    by_cases hlt : x < rk.size
    · simp only [Array.getD, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hlt,
        ↓reduceDIte]
      exact Array.getElem_setIfInBounds_ne hlt (Ne.symm hx.1)
    · simp only [Array.getD, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hlt,
        ↓reduceDIte]

theorem fillRank12GoM_getD_mem {ps : List ℕ} (hnd : ps.Nodup) (r : ℕ) {rk : Array ℕ}
    (hlt : ∀ p ∈ ps, p < rk.size) {k : ℕ} (hk : k < ps.length) :
    (fillRank12GoM ps r rk).ret.getD ps[k] 0 = r + k := by
  induction ps generalizing r rk k with
  | nil => simp at hk
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp : p < rk.size := hlt p List.mem_cons_self
    simp only [fillRank12GoM, TimeM.ret_bind]
    cases k with
    | zero =>
      rw [List.getElem_cons_zero, fillRank12GoM_getD_of_not_mem ps (r + 1) _ hnd.1]
      have hsz : (rk.set! p r).size = rk.size := by
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      have hgd : (rk.set! p r).getD p 0 = (rk.set! p r)[p]'(by rw [hsz]; exact hp) := by
        simp [Array.getD, hp]
      rw [hgd]
      simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self, Nat.add_zero]
    | succ k' =>
      have hsz : (rk.set! p r).size = rk.size := by
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      rw [List.getElem_cons_succ, ih hnd.2 (r + 1) (fun q hq ↦ by
        rw [hsz]; exact hlt q (List.mem_cons_of_mem p hq)) (by simp at hk; omega)]
      omega

/-- Linear-time instrumented merge of two sorted lists under Boolean comparator `cmp`. -/
def mergeM (cmp : ℕ → ℕ → Bool) :
    List ℕ → List ℕ → TimeM ResourceCost (List ℕ)
  | [], ys => do
    tickCost (ys.length + 1) ys.length
    pure ys
  | xs, [] => do
    tickCost (xs.length + 1) xs.length
    pure xs
  | x :: xs, y :: ys =>
    if cmp x y then do
      tickCost 1 1
      let rest ← mergeM cmp xs (y :: ys)
      pure (x :: rest)
    else do
      tickCost 1 1
      let rest ← mergeM cmp (x :: xs) ys
      pure (y :: rest)

theorem mergeM_perm (cmp : ℕ → ℕ → Bool) (xs ys : List ℕ) :
    (mergeM cmp xs ys).ret.Perm (xs ++ ys) := by
  fun_induction mergeM cmp xs ys with
  | case1 ys => simp
  | case2 xs => simp
  | case3 x xs y ys h ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.cons_append]
    exact List.Perm.cons x ih
  | case4 x xs y ys h ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    exact (List.Perm.cons y ih).trans List.perm_middle.symm

theorem mergeM_pairwise {R : ℕ → ℕ → Prop} (cmp : ℕ → ℕ → Bool)
    {xs ys : List ℕ}
    (hxs : xs.Pairwise R) (hys : ys.Pairwise R)
    (hcmp : ∀ x ∈ xs, ∀ y ∈ ys, (cmp x y = true → R x y) ∧ (cmp x y = false → R y x))
    (htrans : ∀ a b c, R a b → R b c → R a c) :
    (mergeM cmp xs ys).ret.Pairwise R := by
  fun_induction mergeM cmp xs ys with
  | case1 ys => simpa using hys
  | case2 xs => simpa using hxs
  | case3 x xs y ys h ih =>
    rw [List.pairwise_cons] at hxs
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.pairwise_cons]
    refine ⟨fun z hz ↦ ?_, ih hxs.2 hys fun a ha b hb ↦
      hcmp a (List.mem_cons_of_mem x ha) b hb⟩
    have hz' := (mergeM_perm cmp xs (y :: ys)).mem_iff.mp hz
    rw [List.mem_append] at hz'
    rcases hz' with hzx | hzy
    · exact hxs.1 z hzx
    · rcases List.mem_cons.mp hzy with rfl | hzy'
      · exact (hcmp x List.mem_cons_self z List.mem_cons_self).1 h
      · exact htrans x y z ((hcmp x List.mem_cons_self y List.mem_cons_self).1 h)
          ((List.pairwise_cons.mp hys).1 z hzy')
  | case4 x xs y ys h ih =>
    rw [List.pairwise_cons] at hys
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.pairwise_cons]
    have hbf : cmp x y = false := Bool.eq_false_iff.mpr h
    refine ⟨fun z hz ↦ ?_, ih hxs hys.2 fun a ha b hb ↦
      hcmp a ha b (List.mem_cons_of_mem y hb)⟩
    have hz' := (mergeM_perm cmp (x :: xs) ys).mem_iff.mp hz
    rw [List.mem_append] at hz'
    rcases hz' with hzx | hzy
    · rcases List.mem_cons.mp hzx with rfl | hzx'
      · exact (hcmp z List.mem_cons_self y List.mem_cons_self).2 hbf
      · exact htrans y x z ((hcmp x List.mem_cons_self y List.mem_cons_self).2 hbf)
          ((List.pairwise_cons.mp hxs).1 z hzx')
    · exact hys.1 z hzy

theorem time_mergeM_le (cmp : ℕ → ℕ → Bool) (xs ys : List ℕ) :
    (mergeM cmp xs ys).time.time ≤ xs.length + ys.length + 1 := by
  fun_induction mergeM cmp xs ys with
  | case1 ys => simp
  | case2 xs => simp
  | case3 x xs y ys h ih =>
    simp only [TimeM.time_bind, TimeM.time_pure, ResourceCost.add_time, time_tickCost,
      ResourceCost.zero_time, List.length_cons] at ih ⊢
    omega
  | case4 x xs y ys h ih =>
    simp only [TimeM.time_bind, TimeM.time_pure, ResourceCost.add_time, time_tickCost,
      ResourceCost.zero_time, List.length_cons] at ih ⊢
    omega

theorem words_mergeM_le (cmp : ℕ → ℕ → Bool) (xs ys : List ℕ) :
    (mergeM cmp xs ys).time.words ≤ xs.length + ys.length := by
  fun_induction mergeM cmp xs ys with
  | case1 ys => simp
  | case2 xs => simp
  | case3 x xs y ys h ih =>
    simp only [TimeM.time_bind, TimeM.time_pure, ResourceCost.add_words, time_tickCost,
      ResourceCost.zero_words, List.length_cons] at ih ⊢
    omega
  | case4 x xs y ys h ih =>
    simp only [TimeM.time_bind, TimeM.time_pure, ResourceCost.add_words, time_tickCost,
      ResourceCost.zero_words, List.length_cons] at ih ⊢
    omega

theorem assignNamesGoM_all_lt (s : Array ℕ) (n0 : ℕ) (ps : List ℕ) (prev : Option ℕ)
    (cnt : ℕ) (out : Array ℕ)
    (hprev : (∀ q, prev = some q → 0 < cnt) ∧ (prev = none → cnt = 0))
    (hout : ∀ c ∈ out.toList, c < cnt ∨ (c = 0 ∧ ps ≠ [])) :
    ∀ c ∈ (assignNamesGoM s n0 ps prev cnt out).ret.1.toList,
      c < (assignNamesGoM s n0 ps prev cnt out).ret.2 := by
  induction ps generalizing prev cnt out with
  | nil =>
    intro c hc
    rcases hout c hc with h | ⟨_, hne⟩
    · exact h
    · exact absurd rfl hne
  | cons p ps ih =>
    have hset : ∀ (v b : ℕ), v < b → (∀ c ∈ out.toList, c < b) →
        ∀ c ∈ (out.set! (idx12 n0 p) v).toList, c < b := by
      intro v b hvb hall c hc
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      rw [Array.length_toList, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hk
      rw [Array.getElem_toList]
      simp only [Array.set!_eq_setIfInBounds]
      by_cases heq : idx12 n0 p = k
      · subst heq; rw [Array.getElem_setIfInBounds_self]; exact hvb
      · rw [Array.getElem_setIfInBounds_ne hk heq]
        have hk' : k < out.toList.length := by simpa using hk
        exact hall _ (Array.getElem_toList (xs := out) (i := k) (h := hk') ▸ List.getElem_mem hk')
    cases prev with
    | none =>
      have hc0 : cnt = 0 := hprev.2 rfl
      simp only [assignNamesGoM, TimeM.ret_bind]
      refine ih (some p) 1 (out.set! (idx12 n0 p) 0) ⟨fun _ _ ↦ by omega, fun h ↦ nomatch h⟩
        (fun c hc ↦ Or.inl ?_)
      exact hset 0 1 (by omega) (fun d hd ↦ by
        rcases hout d hd with h | ⟨rfl, _⟩ <;> omega) c hc
    | some q =>
      have hpos := hprev.1 q rfl
      simp only [assignNamesGoM, TimeM.ret_bind]
      split_ifs
      · refine ih (some p) cnt (out.set! (idx12 n0 p) (cnt - 1))
          ⟨fun _ _ ↦ hpos, fun h ↦ nomatch h⟩ (fun c hc ↦ Or.inl ?_)
        exact hset (cnt - 1) cnt (by omega) (fun d hd ↦ by
          rcases hout d hd with h | ⟨rfl, _⟩ <;> omega) c hc
      · refine ih (some p) (cnt + 1) (out.set! (idx12 n0 p) cnt)
          ⟨fun _ _ ↦ by omega, fun h ↦ nomatch h⟩ (fun c hc ↦ Or.inl ?_)
        exact hset cnt (cnt + 1) (by omega) (fun d hd ↦ by
          rcases hout d hd with h | ⟨rfl, _⟩ <;> omega) c hc


end Papers.arxiv_2506_08225.DC3
