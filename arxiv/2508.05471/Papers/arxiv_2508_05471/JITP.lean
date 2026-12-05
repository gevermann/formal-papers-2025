module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyang Zhao, Mingyu Xiao, "An Improved
   Approximation Algorithm for the Capacitated Arc Routing Problem", arXiv:2508.05471,
   https://arxiv.org/abs/2508.05471. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05471.Shortcutting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jansen's Iterated Tour Partitioning Algorithm (JITP, Lemma 1)

This module formalizes the JITP tour-partitioning algorithm from Section 3.1 of Jingyang Zhao and
Mingyu Xiao, *An Improved Approximation Algorithm for the Capacitated Arc Routing Problem*
(`arXiv:2508.05471`), and proves Lemma 1.

Given a canonical RPP tour `seq` of length `m` and vehicle capacity `k ≥ 1`, JITP evaluates the
shifted block partitions (at most `min k m` candidates, each partitioning `seq` into nonempty
fragments of size at most `k`) and returns a minimum-cost partition.

## Main definitions

* `Papers.arxiv_2508_05471.chunkFixed`: splits a list into consecutive blocks of size `k`.
* `Papers.arxiv_2508_05471.chunkByShift`: the `r`-th JITP shift partition (`0 ≤ r < k`).
* `Papers.arxiv_2508_05471.CARPInstance.jitpCanonical`: JITP on a canonical RPP tour.
* `Papers.arxiv_2508_05471.CARPInstance.jitp`: JITP on an arbitrary RPP tour `H`.

## Main results

* `CARPInstance.jitp_isValid`: for unit-demand CARP, `I.jitp H` is a valid CARP solution.
* `CARPInstance.solCost_jitp_le`: **Lemma 1**, showing
  `c(I.jitp H) ≤ (2 / k) δ(E*) + ((k - 1) / k) c(H)`.
-/

public section

namespace Papers.arxiv_2508_05471

open Finset

/-! ### Splitting canonical tours and exact cut-cost formula -/

/-- Split a list into consecutive nonempty chunks of length at most `k` (assuming `1 ≤ k`). -/
def chunkFixed {α : Type*} (k : ℕ) (hk : 1 ≤ k) : List α → List (List α)
  | [] => []
  | a :: rest =>
    let blk := (a :: rest).take k
    blk :: chunkFixed k hk ((a :: rest).drop k)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- The `r`-th shifted partition (`0 ≤ r < k`) of `seq`: the first block has length `r` (or `k`
when `r = 0`), and all subsequent blocks have length `k` (except possibly the last). -/
def chunkByShift {α : Type*} (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (seq : List α) : List (List α) :=
  if seq.isEmpty then []
  else if r = 0 then chunkFixed k hk seq
  else seq.take r :: chunkFixed k hk (seq.drop r)

private theorem chunkFixed_flatten {α : Type*} (k : ℕ) (hk : 1 ≤ k) (l : List α) :
    (chunkFixed k hk l).flatten = l := by
  fun_induction chunkFixed k hk l with
  | case1 => rfl
  | case2 a rest blk ih =>
    simp only [List.flatten_cons, ih, blk, List.take_append_drop]

private theorem chunkFixed_nonempty_and_length_le {α : Type*} (k : ℕ) (hk : 1 ≤ k) (l : List α) :
    ∀ b ∈ chunkFixed k hk l, b ≠ [] ∧ b.length ≤ k := by
  fun_induction chunkFixed k hk l with
  | case1 => intro b hb; simp at hb
  | case2 a rest blk ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hrest
    · refine ⟨?_, List.length_take_le k _⟩
      intro hnil
      have hlen : ((a :: rest).take k).length = 0 := congrArg List.length hnil
      simp only [List.length_take, List.length_cons] at hlen
      omega
    · exact ih b hrest

/-- Flattening `chunkByShift k hk r seq` recovers `seq`. -/
theorem chunkByShift_flatten {α : Type*} (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (seq : List α) :
    (chunkByShift k hk r seq).flatten = seq := by
  unfold chunkByShift
  split_ifs with h1 h2
  · cases seq with
    | nil => rfl
    | cons _ _ => simp at h1
  · exact chunkFixed_flatten k hk seq
  · simp only [List.flatten_cons, chunkFixed_flatten, List.take_append_drop]

/-- Every block of `chunkByShift k hk r seq` (for `r < k`) is nonempty and has length `≤ k`. -/
theorem chunkByShift_mem_spec {α : Type*} (k : ℕ) (hk : 1 ≤ k) {r : ℕ} (hr : r < k)
    (seq : List α) :
    ∀ b ∈ chunkByShift k hk r seq, b ≠ [] ∧ b.length ≤ k := by
  unfold chunkByShift
  split_ifs with h1 h2
  · intro b hb; simp at hb
  · exact chunkFixed_nonempty_and_length_le k hk seq
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hrest
    · refine ⟨?_, (List.length_take_le r seq).trans (le_of_lt hr)⟩
      intro hnil
      have hlen : (seq.take r).length = 0 := congrArg List.length hnil
      cases seq with
      | nil => simp at h1
      | cons _ _ =>
        simp only [List.length_take, List.length_cons] at hlen
        omega
    · exact chunkFixed_nonempty_and_length_le k hk (seq.drop r) b hrest

namespace CARPInstance

variable {V : Type*} [Fintype V] [DecidableEq V] (I : CARPInstance V)

/-- Extra cost incurred when cutting a canonical tour between consecutive customer pairs `a` and
`b`: replacing edge `(a.2, b.1)` with `(a.2, v₀)` and `(v₀, b.1)`. -/
def cutCost (a b : V × V) : ℝ :=
  I.cost none (some a.2) + I.cost none (some b.1) - I.cost (some a.2) (some b.1)

/-- By the triangle inequality, `cutCost` is always nonnegative. -/
theorem cutCost_nonneg (a b : V × V) : 0 ≤ I.cutCost a b := by
  unfold cutCost
  have h := I.cost_triangle (some a.2) none (some b.1)
  rw [I.cost_symm (some a.2) none] at h
  linarith

/-- Splitting a canonical tour into two nonempty pieces `A ++ B` increases cost by exactly
`I.cutCost (A.getLast hA) (B.head hB)`. -/
theorem walkCost_tourOfPairs_split {A B : List (V × V)} (hA : A ≠ []) (hB : B ≠ []) :
    walkCost I.cost (tourOfPairs A) + walkCost I.cost (tourOfPairs B) =
      walkCost I.cost (tourOfPairs (A ++ B)) + I.cutCost (A.getLast hA) (B.head hB) := by
  have hAeq : A.dropLast ++ [A.getLast hA] = A := List.dropLast_append_getLast hA
  set a := A.getLast hA
  set A' := A.dropLast
  rw [← hAeq]
  cases B with
  | nil => exact absurd rfl hB
  | cons b B' =>
    rw [List.head_cons]
    let fA := A'.flatMap fun p => [some p.1, some p.2]
    let fB := B'.flatMap fun p => [some p.1, some p.2]
    have hTA : tourOfPairs (A' ++ [a]) =
        (none :: fA ++ [some a.1]) ++ some a.2 :: [none] :=
      tourOfPairs_append_singleton A' a
    have hTB : tourOfPairs (b :: B') =
        [none] ++ some b.1 :: (some b.2 :: fB ++ [none]) := by
      simpa [fB] using tourOfPairs_cons b B'
    have hTAB : tourOfPairs ((A' ++ [a]) ++ b :: B') =
        (none :: fA ++ [some a.1]) ++ some a.2 :: some b.1 :: (some b.2 :: fB ++ [none]) :=
      tourOfPairs_append_singleton_cons A' a b B'
    rw [hTA, hTB, hTAB]
    rw [walkCost_append_cons I.cost (none :: fA ++ [some a.1]) (some a.2) [none]]
    rw [walkCost_append_cons I.cost [none] (some b.1) (some b.2 :: fB ++ [none])]
    rw [walkCost_append_cons I.cost (none :: fA ++ [some a.1]) (some a.2)
      (some b.1 :: (some b.2 :: fB ++ [none]))]
    simp only [List.singleton_append, walkCost_cons_cons, walkCost_singleton, add_zero, cutCost]
    rw [I.cost_symm (some a.2) none]
    ring

/-- Sum of `cutCost` over all adjacent customer pairs of `seq`. -/
def totalCutCost : List (V × V) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => I.cutCost a b + totalCutCost (b :: rest)

/-- Nonnegativity of `totalCutCost`. -/
theorem totalCutCost_nonneg (seq : List (V × V)) : 0 ≤ I.totalCutCost seq := by
  induction seq with
  | nil => exact le_rfl
  | cons a rest ih =>
    cases rest with
    | nil => exact le_rfl
    | cons b rest' =>
      change 0 ≤ I.cutCost a b + I.totalCutCost (b :: rest')
      linarith [I.cutCost_nonneg a b]

/-- Exact identity: `walkCost (tourOfPairs seq) + totalCutCost seq = 2 * ∑_{p ∈ seq} edgeDelta p`
for any nonempty canonical tour sequence `seq`. -/
theorem walkCost_add_totalCutCost_eq {seq : List (V × V)} (hseq : seq ≠ []) :
    walkCost I.cost (tourOfPairs seq) + I.totalCutCost seq =
      (seq.map fun p => 2 * I.edgeDelta s(p.1, p.2)).sum := by
  induction seq with
  | nil => exact absurd rfl hseq
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [tourOfPairs_singleton, walkCost_cons_cons, walkCost_singleton, add_zero,
        totalCutCost, List.map_singleton, List.sum_singleton, edgeDelta_mk]
      rw [I.cost_symm (some a.2) none]
      ring
    | cons b rest' =>
      have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
      have hsplit := I.walkCost_tourOfPairs_split (A := [a]) (B := b :: rest')
        (List.cons_ne_nil _ _) hne
      simp only [List.singleton_append, List.getLast_singleton, List.head_cons] at hsplit
      have hsingle : walkCost I.cost (tourOfPairs [a]) = 2 * I.edgeDelta s(a.1, a.2) := by
        simp only [tourOfPairs_singleton, walkCost_cons_cons, walkCost_singleton, add_zero,
          edgeDelta_mk]
        rw [I.cost_symm (some a.2) none]
        ring
      have hrec := ih hne
      have htot : I.totalCutCost (a :: b :: rest') =
          I.cutCost a b + I.totalCutCost (b :: rest') := rfl
      rw [htot, List.map_cons, List.sum_cons]
      linarith

/-- For a canonical tour `seq`, `∑_{p ∈ seq} 2 * edgeDelta s(p.1, p.2) = 2 * δ(tourEdgeSet seq)`. -/
theorem sum_two_edgeDelta_eq_two_delta {seq : List (V × V)} (hseq : I.IsCanonicalTour seq) :
    (seq.map fun p => 2 * I.edgeDelta s(p.1, p.2)).sum = 2 * I.delta (tourEdgeSet seq) := by
  rw [I.delta_eq_sum, Finset.mul_sum,
    sum_tourEdgeSet_of_nodup (fun e => 2 * I.edgeDelta e) hseq.nodup_edges]

/-- Metric upper bound on any canonical tour: `c(tourOfPairs seq) ≤ 2 δ(tourEdgeSet seq)`. -/
theorem walkCost_tourOfPairs_le_two_delta {seq : List (V × V)} (hseq : I.IsCanonicalTour seq) :
    walkCost I.cost (tourOfPairs seq) ≤ 2 * I.delta (tourEdgeSet seq) := by
  cases seq with
  | nil =>
    simp [tourOfPairs_nil, I.cost_self, tourEdgeSet_nil]
  | cons a rest =>
    have h := I.walkCost_add_totalCutCost_eq (List.cons_ne_nil a rest)
    rw [I.sum_two_edgeDelta_eq_two_delta hseq] at h
    linarith [I.totalCutCost_nonneg (a :: rest)]

/-! ### Exact cut-sum formula for `chunkByShift` -/

/-- Cut cost at 1-based boundary position `j` (`1 ≤ j < seq.length`), i.e., between `seq[j-1]` and
`seq[j]`, and `0` out of range. -/
def cutAt (seq : List (V × V)) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j < seq.length then
    I.cutCost seq[j - 1] seq[j]
  else
    0

/-- Sum of `cutAt seq j` over `j ∈ Finset.Ico 1 seq.length` equals `totalCutCost seq`. -/
theorem sum_cutAt_eq_totalCutCost (seq : List (V × V)) :
    ∑ j ∈ Finset.Ico 1 seq.length, I.cutAt seq j = I.totalCutCost seq := by
  induction seq with
  | nil => simp [totalCutCost]
  | cons a rest ih =>
    cases rest with
    | nil => simp [totalCutCost]
    | cons b rest' =>
      have hlen : (a :: b :: rest').length = (b :: rest').length + 1 := rfl
      have hpos_b : 1 ≤ (b :: rest').length := by simp
      rw [hlen]
      have hsplit : Finset.Ico 1 ((b :: rest').length + 1) =
          insert 1 (Finset.Ico 2 ((b :: rest').length + 1)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1 : I.cutAt (a :: b :: rest') 1 = I.cutCost a b := by
        simp [cutAt]
      have hshift : ∑ j ∈ Finset.Ico 2 ((b :: rest').length + 1), I.cutAt (a :: b :: rest') j =
          ∑ j ∈ Finset.Ico 1 (b :: rest').length, I.cutAt (b :: rest') j := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Ico] at hj ⊢
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_Ico] at hj₁ hj₂
          omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          have hc1 : 1 ≤ j ∧ j < (a :: b :: rest').length := ⟨by omega, by simpa using hj.2⟩
          have hc2 : 1 ≤ j - 1 ∧ j - 1 < (b :: rest').length := ⟨by omega, by omega⟩
          rw [cutAt, dite_eq_left hc1, cutAt, dite_eq_left hc2]
          have heq1 : (a :: b :: rest')[j - 1]'(by omega) = (b :: rest')[j - 1 - 1]'(by omega) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj.1
            have hm1 : 2 + m - 1 = m + 1 := by omega
            simp only [hm1, Nat.add_sub_cancel, List.getElem_cons_succ]
          have heq2 : (a :: b :: rest')[j]'(by simpa using hj.2) =
              (b :: rest')[j - 1]'(by omega) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj.1
            have hm1 : 2 + m = (m + 1) + 1 := by omega
            simp only [hm1, Nat.add_sub_cancel, List.getElem_cons_succ]
          rw [heq1, heq2]
      have htot : I.totalCutCost (a :: b :: rest') =
          I.cutCost a b + I.totalCutCost (b :: rest') := rfl
      rw [h1, hshift, ih, htot]

private theorem solCost_chunkFixed (k : ℕ) (hk : 1 ≤ k) (seq : List (V × V)) :
    I.solCost ((chunkFixed k hk seq).map tourOfPairs) =
      walkCost I.cost (tourOfPairs seq) +
        ∑ j ∈ (Finset.Ico 1 seq.length).filter (fun j => j % k = 0), I.cutAt seq j := by
  fun_induction chunkFixed k hk seq with
  | case1 =>
    simp [tourOfPairs_nil, I.cost_self]
  | case2 a rest blk ih =>
    by_cases hdrop : ((a :: rest).drop k) = []
    · have hlen : (a :: rest).length ≤ k := List.drop_eq_nil_iff.mp hdrop
      have htake : blk = a :: rest := List.take_of_length_le hlen
      rw [hdrop, chunkFixed]
      simp only [List.map_cons, List.map_nil, solCost_cons, solCost_nil, add_zero, htake]
      have hemp : (Finset.Ico 1 (a :: rest).length).filter (fun j => j % k = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj
        simp only [Finset.mem_Ico] at hj
        intro hmod
        have hpos : 0 < j := by omega
        have hle : k ≤ j := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)
        omega
      rw [hemp, Finset.sum_empty, add_zero]
    · have hklt : k < (a :: rest).length := by
        by_contra h
        push Not at h
        exact hdrop (List.drop_eq_nil_iff.mpr h)
      have hblk_ne : blk ≠ [] := by
        intro hnil
        have : blk.length = 0 := congrArg List.length hnil
        simp only [blk, List.length_take, List.length_cons] at this
        omega
      have hblk_len : blk.length = k := by
        simp only [blk, List.length_take]
        omega
      simp only [List.map_cons, solCost_cons]
      rw [ih]
      have hsplit := I.walkCost_tourOfPairs_split (A := blk) (B := (a :: rest).drop k) hblk_ne hdrop
      have happ : blk ++ (a :: rest).drop k = a :: rest := List.take_append_drop k (a :: rest)
      rw [happ] at hsplit
      have hcut_k : I.cutCost (blk.getLast hblk_ne) (((a :: rest).drop k).head hdrop) =
          I.cutAt (a :: rest) k := by
        have hcond : 1 ≤ k ∧ k < (a :: rest).length := ⟨hk, hklt⟩
        rw [cutAt, dite_eq_left hcond]
        have h1 : blk.getLast hblk_ne = (a :: rest)[k - 1]'(by omega) := by
          rw [List.getLast_eq_getElem]
          simp [blk, hblk_len]
        have h2 : ((a :: rest).drop k).head hdrop = (a :: rest)[k]'hklt := by
          rw [List.head_eq_getElem]
          simp
        rw [h1, h2]
      have hsum_eq :
          I.cutAt (a :: rest) k +
            ∑ j ∈ (Finset.Ico 1 ((a :: rest).drop k).length).filter (fun j => j % k = 0),
              I.cutAt ((a :: rest).drop k) j =
          ∑ j ∈ (Finset.Ico 1 (a :: rest).length).filter (fun j => j % k = 0),
            I.cutAt (a :: rest) j := by
        have hfilt_split :
            (Finset.Ico 1 (a :: rest).length).filter (fun j => j % k = 0) =
              insert k ((Finset.Ico (k + 1) (a :: rest).length).filter (fun j => j % k = 0)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hj1, hj2⟩, hmod⟩
            have hle : k ≤ j := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
            by_cases heq : j = k
            · exact Or.inl heq
            · exact Or.inr ⟨⟨by omega, hj2⟩, hmod⟩
          · rintro (hjk | ⟨⟨hj1, hj2⟩, hmod⟩)
            · rw [hjk]
              exact ⟨⟨hk, hklt⟩, Nat.mod_self k⟩
            · exact ⟨⟨by omega, hj2⟩, hmod⟩
        rw [hfilt_split, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun j _ => j + k) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico, List.length_drop] at hj ⊢
          exact ⟨⟨by omega, by omega⟩, by rw [Nat.add_mod_right]; exact hj.2⟩
        · intro j₁ _ j₂ _ heq; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj
          refine ⟨j - k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,
            by rw [List.length_drop]; omega⟩, ?_⟩, by omega⟩
          have hsub : j - k + k = j := by omega
          have hmod := hj.2
          rw [← hsub, Nat.add_mod_right] at hmod
          exact hmod
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico, List.length_drop] at hj
          have hc1 : 1 ≤ j ∧ j < ((a :: rest).drop k).length := by
            rw [List.length_drop]; omega
          have hc2 : 1 ≤ j + k ∧ j + k < (a :: rest).length := by omega
          rw [cutAt, dite_eq_left hc1, cutAt, dite_eq_left hc2]
          have he1 : ((a :: rest).drop k)[j - 1]'(by rw [List.length_drop]; omega) =
              (a :: rest)[j + k - 1]'(by omega) := by
            simp only [List.getElem_drop]
            congr 1; omega
          have he2 : ((a :: rest).drop k)[j]'(by rw [List.length_drop]; omega) =
              (a :: rest)[j + k]'(by omega) := by
            simp only [List.getElem_drop]
            congr 1; omega
          rw [he1, he2]
      linarith

/-- Exact cost of the `r`-th JITP shift partition (`0 ≤ r < k`): the base tour cost plus the sum
of `cutAt` over all indices `j ≡ r (mod k)` in `{1, …, seq.length - 1}`. -/
theorem solCost_chunkByShift (k : ℕ) (hk : 1 ≤ k) {r : ℕ} (hr : r < k) (seq : List (V × V)) :
    I.solCost ((chunkByShift k hk r seq).map tourOfPairs) =
      walkCost I.cost (tourOfPairs seq) +
        ∑ j ∈ (Finset.Ico 1 seq.length).filter (fun j => j % k = r), I.cutAt seq j := by
  unfold chunkByShift
  split_ifs with h1 h2
  · cases seq with
    | nil => simp [tourOfPairs_nil, I.cost_self]
    | cons _ _ => simp at h1
  · subst h2
    exact I.solCost_chunkFixed k hk seq
  · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero h2
    by_cases hdrop : seq.drop r = []
    · have hlen : seq.length ≤ r := List.drop_eq_nil_iff.mp hdrop
      have htake : seq.take r = seq := List.take_of_length_le hlen
      rw [hdrop, chunkFixed]
      simp only [List.map_cons, List.map_nil, solCost_cons, solCost_nil, add_zero, htake]
      have hemp : (Finset.Ico 1 seq.length).filter (fun j => j % k = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj
        simp only [Finset.mem_Ico] at hj
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hemp, Finset.sum_empty, add_zero]
    · have hrlt : r < seq.length := by
        by_contra h
        push Not at h
        exact hdrop (List.drop_eq_nil_iff.mpr h)
      have htake_ne : seq.take r ≠ [] := by
        intro hnil
        have : (seq.take r).length = 0 := congrArg List.length hnil
        simp only [List.length_take] at this
        omega
      have htake_len : (seq.take r).length = r := by
        simp only [List.length_take]
        omega
      simp only [List.map_cons, solCost_cons]
      rw [I.solCost_chunkFixed k hk (seq.drop r)]
      have hsplit := I.walkCost_tourOfPairs_split (A := seq.take r) (B := seq.drop r)
        htake_ne hdrop
      rw [List.take_append_drop] at hsplit
      have hcut_r : I.cutCost ((seq.take r).getLast htake_ne) ((seq.drop r).head hdrop) =
          I.cutAt seq r := by
        have hcond : 1 ≤ r ∧ r < seq.length := ⟨hr_pos, hrlt⟩
        rw [cutAt, dite_eq_left hcond]
        have h1 : (seq.take r).getLast htake_ne = seq[r - 1]'(by omega) := by
          rw [List.getLast_eq_getElem]
          simp [htake_len]
        have h2 : (seq.drop r).head hdrop = seq[r]'hrlt := by
          rw [List.head_eq_getElem]
          simp
        rw [h1, h2]
      have hsum_eq :
          I.cutAt seq r +
            ∑ j ∈ (Finset.Ico 1 (seq.drop r).length).filter (fun j => j % k = 0),
              I.cutAt (seq.drop r) j =
          ∑ j ∈ (Finset.Ico 1 seq.length).filter (fun j => j % k = r), I.cutAt seq j := by
        have hfilt_split :
            (Finset.Ico 1 seq.length).filter (fun j => j % k = r) =
              insert r ((Finset.Ico (r + 1) seq.length).filter (fun j => j % k = r)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hj1, hj2⟩, hmod⟩
            have hle : r ≤ j := by
              rw [← hmod]
              exact Nat.mod_le j k
            by_cases heq : j = r
            · exact Or.inl heq
            · exact Or.inr ⟨⟨by omega, hj2⟩, hmod⟩
          · rintro (rfl | ⟨⟨hj1, hj2⟩, hmod⟩)
            · exact ⟨⟨hr_pos, hrlt⟩, Nat.mod_eq_of_lt hr⟩
            · exact ⟨⟨by omega, hj2⟩, hmod⟩
        rw [hfilt_split, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun j _ => j + r) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico, List.length_drop] at hj ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_mod, hj.2, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
        · intro j₁ _ j₂ _ heq; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj
          refine ⟨j - r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,
            by rw [List.length_drop]; omega⟩, ?_⟩, by omega⟩
          have hdvd : k ∣ j - r := by
            have hdiv : j = k * (j / k) + j % k := (Nat.div_add_mod j k).symm
            rw [hj.2] at hdiv
            exact ⟨j / k, by omega⟩
          exact Nat.mod_eq_zero_of_dvd hdvd
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico, List.length_drop] at hj
          have hc1 : 1 ≤ j ∧ j < (seq.drop r).length := by
            rw [List.length_drop]; omega
          have hc2 : 1 ≤ j + r ∧ j + r < seq.length := by omega
          rw [cutAt, dite_eq_left hc1, cutAt, dite_eq_left hc2]
          have he1 : (seq.drop r)[j - 1]'(by rw [List.length_drop]; omega) =
              seq[j + r - 1]'(by omega) := by
            simp only [List.getElem_drop]
            congr 1; omega
          have he2 : (seq.drop r)[j]'(by rw [List.length_drop]; omega) =
              seq[j + r]'(by omega) := by
            simp only [List.getElem_drop]
            congr 1; omega
          rw [he1, he2]
      linarith

/-- Exact averaging identity across the `k` shift partitions of a nonempty canonical tour `seq`:
`∑_{r=0}^{k-1} c(𝒯_r) = (k - 1) c(H) + 2 δ(E*_H)`. -/
theorem sum_solCost_chunkByShift {seq : List (V × V)} (hcan : I.IsCanonicalTour seq)
    (hne : seq ≠ []) :
    ∑ r ∈ Finset.range I.capacity,
      I.solCost ((chunkByShift I.capacity I.capacity_pos r seq).map tourOfPairs) =
    ((I.capacity : ℝ) - 1) * walkCost I.cost (tourOfPairs seq) +
      2 * I.delta (tourEdgeSet seq) := by
  have hsum : ∀ r ∈ Finset.range I.capacity,
      I.solCost ((chunkByShift I.capacity I.capacity_pos r seq).map tourOfPairs) =
        walkCost I.cost (tourOfPairs seq) +
          ∑ j ∈ (Finset.Ico 1 seq.length).filter (fun j => j % I.capacity = r),
            I.cutAt seq j :=
    fun r hr => I.solCost_chunkByShift I.capacity I.capacity_pos (Finset.mem_range.mp hr) seq
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have hfiber :
      ∑ r ∈ Finset.range I.capacity,
        ∑ j ∈ (Finset.Ico 1 seq.length).filter (fun j => j % I.capacity = r), I.cutAt seq j =
      ∑ j ∈ Finset.Ico 1 seq.length, I.cutAt seq j :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.Ico 1 seq.length) (t := Finset.range I.capacity)
      (g := fun j => j % I.capacity) (f := fun j => I.cutAt seq j)
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j I.capacity_pos))
  rw [hfiber, I.sum_cutAt_eq_totalCutCost]
  have htot := I.walkCost_add_totalCutCost_eq hne
  rw [I.sum_two_edgeDelta_eq_two_delta hcan] at htot
  linarith

/-! ### The JITP algorithm and Lemma 1 -/

/-- Pick the minimum-cost solution from a nonempty list of candidate solutions. -/
noncomputable def bestSolution : List (List (List (Option V))) → List (List (Option V))
  | [] => []
  | [𝒯] => 𝒯
  | 𝒯 :: rest =>
    let best := bestSolution rest
    if Classical.propDecidable (I.solCost 𝒯 ≤ I.solCost best) |>.decide then 𝒯 else best

private theorem bestSolution_mem {cands : List (List (List (Option V)))} (h : cands ≠ []) :
    I.bestSolution cands ∈ cands := by
  induction cands with
  | nil => exact absurd rfl h
  | cons 𝒯 rest ih =>
    cases rest with
    | nil => simp [bestSolution]
    | cons 𝒯₂ rest' =>
      simp only [bestSolution]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (List.cons_ne_nil _ _))

private theorem solCost_bestSolution_le {cands : List (List (List (Option V)))}
    {𝒯 : List (List (Option V))} (h𝒯 : 𝒯 ∈ cands) :
    I.solCost (I.bestSolution cands) ≤ I.solCost 𝒯 := by
  induction cands with
  | nil => cases h𝒯
  | cons 𝒯₁ rest ih =>
    cases rest with
    | nil =>
      rw [List.mem_singleton.mp h𝒯]
      simp [bestSolution]
    | cons 𝒯₂ rest' =>
      simp only [bestSolution]
      split_ifs with hc
      · have hle : I.solCost 𝒯₁ ≤ I.solCost (I.bestSolution (𝒯₂ :: rest')) := of_decide_eq_true hc
        rcases List.mem_cons.mp h𝒯 with rfl | hrest
        · exact le_rfl
        · exact hle.trans (ih hrest)
      · have hgt : ¬ I.solCost 𝒯₁ ≤ I.solCost (I.bestSolution (𝒯₂ :: rest')) :=
          of_decide_eq_false (Bool.eq_false_iff.mpr hc)
        rcases List.mem_cons.mp h𝒯 with rfl | hrest
        · linarith
        · exact ih hrest

/-- Candidate solutions examined by JITP on a canonical RPP tour `seq`: at most `min k m`
partitions (a single tour when `seq.length ≤ k`, else all `k` shift partitions). -/
def jitpCandidates (seq : List (V × V)) : List (List (List (Option V))) :=
  if seq.isEmpty then [[]]
  else if seq.length ≤ I.capacity then [[tourOfPairs seq]]
  else (List.range I.capacity).map fun r =>
    (chunkByShift I.capacity I.capacity_pos r seq).map tourOfPairs

/-- Number of candidate partitions evaluated by JITP is at most `min k m` (when `m ≥ 1`), hence
polynomial in `n = 2m` regardless of how large `k` is. -/
theorem jitpCandidates_length_le (seq : List (V × V)) (hne : seq ≠ []) :
    (I.jitpCandidates seq).length ≤ min I.capacity seq.length := by
  unfold jitpCandidates
  have hne_b : seq.isEmpty = false := by
    cases seq with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hle
  · have h1 : 1 ≤ seq.length := by
      cases seq with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    have hk := I.capacity_pos
    simp only [List.length_singleton]
    omega
  · simp only [List.length_map, List.length_range]
    omega

/-- JITP applied to a canonical RPP tour `seq`. -/
noncomputable def jitpCanonical (seq : List (V × V)) : List (List (Option V)) :=
  I.bestSolution (I.jitpCandidates seq)

/-- JITP applied to an arbitrary RPP tour `H`: first shortcuts `H` to a canonical Hamiltonian RPP
tour, then runs `jitpCanonical`. -/
noncomputable def jitp (H : List (Option V)) : List (List (Option V)) :=
  I.jitpCanonical (shortcutTourPairs I.customers H)

private theorem chunkByShift_isValid (hunit : I.IsUnitDemand) {seq : List (V × V)}
    (hseq : I.IsCanonicalRPPTour seq) {r : ℕ} (hr : r < I.capacity) :
    I.IsValidCARPSolution ((chunkByShift I.capacity I.capacity_pos r seq).map tourOfPairs) := by
  have hflat := chunkByShift_flatten I.capacity I.capacity_pos r seq
  have hspec := chunkByShift_mem_spec I.capacity I.capacity_pos hr seq
  have hsub_can : ∀ b ∈ chunkByShift I.capacity I.capacity_pos r seq, I.IsCanonicalTour b := by
    intro b hb
    have hb_sub : ∀ p ∈ b, p ∈ seq := fun p hp => hflat ▸ List.mem_flatten.mpr ⟨b, hb, hp⟩
    refine ⟨fun p hp => hseq.canonical.mem_customers p (hb_sub p hp), ?_⟩
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hb
    have hnod : (seq.map fun p => s(p.1, p.2)).Nodup := hseq.canonical.nodup_edges
    rw [← hflat, hAB, List.flatten_append, List.flatten_cons, List.map_append,
      List.map_append] at hnod
    exact ((List.nodup_append.mp hnod).2.1 |> List.nodup_append.mp).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hT
    exact isTour_tourOfPairs b
  · intro T hT
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hT
    have hcb := hsub_can b hb
    rw [I.tourCustomers_tourOfPairs hcb]
    have hsum : ∑ e ∈ tourEdgeSet b, I.demand e = (tourEdgeSet b).card := by
      calc ∑ e ∈ tourEdgeSet b, I.demand e
          = ∑ _e ∈ tourEdgeSet b, 1 := Finset.sum_congr rfl fun e he =>
              hunit.demand_eq_one e (by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
                exact hcb.mem_customers p hp)
        _ = (tourEdgeSet b).card := by simp
    rw [hsum, card_tourEdgeSet_of_nodup hcb.nodup_edges]
    exact (hspec b hb).2
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hseq.covers e he)
    rw [← hflat] at hp
    obtain ⟨b, hb, hpb⟩ := List.mem_flatten.mp hp
    refine ⟨tourOfPairs b, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    rw [I.tourCustomers_tourOfPairs (hsub_can b hb), mem_tourEdgeSet_iff]
    exact List.mem_map.mpr ⟨p, hpb, rfl⟩
  · rw [List.pairwise_map]
    have hnod : ((chunkByShift I.capacity I.capacity_pos r seq).flatten.map
        fun p => s(p.1, p.2)).Nodup := by
      rw [hflat]
      exact hseq.canonical.nodup_edges
    have hcan_all := hsub_can
    generalize chunkByShift I.capacity I.capacity_pos r seq = bs at hnod hcan_all
    induction bs with
    | nil => simp
    | cons b rest ih =>
      rw [List.flatten_cons, List.map_append, List.nodup_append] at hnod
      rw [List.pairwise_cons]
      refine ⟨fun b' hb' => ?_, ih hnod.2.1 (fun c hc => hcan_all c (List.mem_cons_of_mem _ hc))⟩
      rw [I.tourCustomers_tourOfPairs (hcan_all b List.mem_cons_self),
        I.tourCustomers_tourOfPairs (hcan_all b' (List.mem_cons_of_mem _ hb')),
        Finset.disjoint_left]
      intro e he₁ he₂
      simp only [mem_tourEdgeSet_iff] at he₁ he₂
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he₂
      exact hnod.2.2 _ he₁ _ (List.mem_map.mpr ⟨p, List.mem_flatten.mpr ⟨b', hb', hp⟩, rfl⟩) rfl

/-- Feasibility of `jitpCanonical` for unit-demand CARP. -/
theorem jitpCanonical_isValid (hunit : I.IsUnitDemand) {seq : List (V × V)}
    (hseq : I.IsCanonicalRPPTour seq) :
    I.IsValidCARPSolution (I.jitpCanonical seq) := by
  have hne : I.jitpCandidates seq ≠ [] := by
    unfold jitpCandidates
    split_ifs <;> simp [List.range_eq_nil, Nat.ne_of_gt I.capacity_pos]
  have hmem := I.bestSolution_mem hne
  rw [jitpCanonical]
  unfold jitpCandidates at hmem ⊢
  split_ifs at hmem ⊢ with h1 h2
  · rw [List.mem_singleton.mp hmem]
    have hnil : seq = [] := by
      cases seq with
      | nil => rfl
      | cons _ _ => simp at h1
    refine ⟨by simp, by simp, fun e he => ?_, by simp⟩
    have := hseq.covers e he
    simp [hnil] at this
  · rw [List.mem_singleton.mp hmem]
    refine ⟨fun T hT => by rw [List.mem_singleton.mp hT]; exact isTour_tourOfPairs seq,
      fun T hT => ?_, fun e he => ?_, by simp⟩
    · rw [List.mem_singleton.mp hT, I.tourCustomers_tourOfPairs hseq.canonical]
      have hsum : ∑ e ∈ tourEdgeSet seq, I.demand e = (tourEdgeSet seq).card := by
        calc ∑ e ∈ tourEdgeSet seq, I.demand e
            = ∑ _e ∈ tourEdgeSet seq, 1 := Finset.sum_congr rfl fun e he =>
                hunit.demand_eq_one e (by
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
                  exact hseq.canonical.mem_customers p hp)
          _ = (tourEdgeSet seq).card := by simp
      rw [hsum, card_tourEdgeSet_of_nodup hseq.canonical.nodup_edges]
      exact h2
    · refine ⟨tourOfPairs seq, List.mem_singleton_self _, ?_⟩
      rw [I.tourCustomers_tourOfPairs hseq.canonical, mem_tourEdgeSet_iff]
      exact hseq.covers e he
  · obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
    rw [← heq]
    exact I.chunkByShift_isValid hunit hseq (List.mem_range.mp hr)

/-- Cost bound for `jitpCanonical` on a canonical RPP tour `seq`. -/
theorem solCost_jitpCanonical_le {seq : List (V × V)} (hseq : I.IsCanonicalRPPTour seq) :
    I.solCost (I.jitpCanonical seq) ≤
      (2 / (I.capacity : ℝ)) * I.delta I.customers +
        (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) * walkCost I.cost (tourOfPairs seq) := by
  have hk_pos : (0 : ℝ) < (I.capacity : ℝ) := by exact_mod_cast I.capacity_pos
  have hedge : tourEdgeSet seq = I.customers := by
    ext e
    simp only [mem_tourEdgeSet_iff]
    exact ⟨fun h => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact hseq.canonical.mem_customers p hp, hseq.covers e⟩
  cases hseq0 : seq with
  | nil =>
    have hcust_empty : I.customers = ∅ := by
      rw [← hedge, hseq0, tourEdgeSet_nil]
    have hcand : I.jitpCandidates [] = [[]] := by simp [jitpCandidates]
    rw [jitpCanonical, hcand, bestSolution, hcust_empty]
    simp [tourOfPairs_nil, I.cost_self]
  | cons a rest =>
    have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
    have hseq' : I.IsCanonicalRPPTour (a :: rest) := hseq0 ▸ hseq
    have hedge' : tourEdgeSet (a :: rest) = I.customers := hseq0 ▸ hedge
    by_cases hlen : (a :: rest).length ≤ I.capacity
    · have hcand : I.jitpCandidates (a :: rest) = [[tourOfPairs (a :: rest)]] := by
        rw [jitpCandidates, ite_eq_right (by simp), ite_eq_left hlen]
      rw [jitpCanonical, hcand, bestSolution, solCost_cons, solCost_nil, add_zero]
      have h2d := I.walkCost_tourOfPairs_le_two_delta hseq'.canonical
      rw [hedge'] at h2d
      have hmul : (I.capacity : ℝ) * walkCost I.cost (tourOfPairs (a :: rest)) ≤
          2 * I.delta I.customers +
            ((I.capacity : ℝ) - 1) * walkCost I.cost (tourOfPairs (a :: rest)) := by
        linarith
      have hdiv := (div_le_div_iff_of_pos_right hk_pos).mpr hmul
      have h1 : (I.capacity : ℝ) * walkCost I.cost (tourOfPairs (a :: rest)) / (I.capacity : ℝ) =
          walkCost I.cost (tourOfPairs (a :: rest)) :=
        mul_div_cancel_left₀ _ (ne_of_gt hk_pos)
      rw [h1] at hdiv
      refine hdiv.trans_eq ?_
      ring
    · have hcand : I.jitpCandidates (a :: rest) =
          (List.range I.capacity).map fun r =>
            (chunkByShift I.capacity I.capacity_pos r (a :: rest)).map tourOfPairs := by
        rw [jitpCandidates, ite_eq_right (by simp), ite_eq_right hlen]
      have hle_each : ∀ r ∈ Finset.range I.capacity,
          I.solCost (I.jitpCanonical (a :: rest)) ≤
            I.solCost ((chunkByShift I.capacity I.capacity_pos r (a :: rest)).map tourOfPairs) := by
        intro r hr
        rw [jitpCanonical]
        apply I.solCost_bestSolution_le
        rw [hcand]
        exact List.mem_map.mpr ⟨r, List.mem_range.mpr (Finset.mem_range.mp hr), rfl⟩
      have hsum_le : (I.capacity : ℝ) * I.solCost (I.jitpCanonical (a :: rest)) ≤
          ∑ r ∈ Finset.range I.capacity,
            I.solCost ((chunkByShift I.capacity I.capacity_pos r (a :: rest)).map tourOfPairs) := by
        calc (I.capacity : ℝ) * I.solCost (I.jitpCanonical (a :: rest))
            = ∑ _r ∈ Finset.range I.capacity, I.solCost (I.jitpCanonical (a :: rest)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum hle_each
      rw [I.sum_solCost_chunkByShift hseq'.canonical hne, hedge'] at hsum_le
      have hdiv := (div_le_div_iff_of_pos_right hk_pos).mpr hsum_le
      have h1 : (I.capacity : ℝ) * I.solCost (I.jitpCanonical (a :: rest)) / (I.capacity : ℝ) =
          I.solCost (I.jitpCanonical (a :: rest)) :=
        mul_div_cancel_left₀ _ (ne_of_gt hk_pos)
      rw [h1] at hdiv
      refine hdiv.trans_eq ?_
      ring

/-- Feasibility of `I.jitp H` for unit-demand CARP given any RPP tour `H`. -/
theorem jitp_isValid (hunit : I.IsUnitDemand) {H : List (Option V)} (hH : I.IsRPPTour H) :
    I.IsValidCARPSolution (I.jitp H) := by
  have hcan := I.shortcutTourPairs_isCanonicalTour (Finset.Subset.refl _) H
  have hrpp : I.IsCanonicalRPPTour (shortcutTourPairs I.customers H) := by
    refine ⟨hcan, fun e he => ?_⟩
    have hmem : e ∈ I.tourCustomers (tourOfPairs (shortcutTourPairs I.customers H)) := by
      rw [I.tourCustomers_shortcutTourPairs (Finset.Subset.refl _)]
      exact Finset.mem_inter.mpr ⟨he, hH.covers e he⟩
    rw [I.tourCustomers_tourOfPairs hcan, mem_tourEdgeSet_iff] at hmem
    exact hmem
  exact I.jitpCanonical_isValid hunit hrpp

/-- **Lemma 1** ([Jansen 1993; Wøhlk 2008; van Bevern et al. 2014]):
for equal-demand CARP, given any RPP tour `H` in `G` with `E* ⊆ E(H)`, `I.jitp H` computes a valid
CARP solution with cost at most `(2 / k) δ(E*) + ((k - 1) / k) c(H)`. -/
theorem solCost_jitp_le {H : List (Option V)} (hH : I.IsRPPTour H) :
    I.solCost (I.jitp H) ≤
      (2 / (I.capacity : ℝ)) * I.delta I.customers +
        (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) * walkCost I.cost H := by
  have hcan := I.shortcutTourPairs_isCanonicalTour (Finset.Subset.refl _) H
  have hrpp : I.IsCanonicalRPPTour (shortcutTourPairs I.customers H) := by
    refine ⟨hcan, fun e he => ?_⟩
    have hmem : e ∈ I.tourCustomers (tourOfPairs (shortcutTourPairs I.customers H)) := by
      rw [I.tourCustomers_shortcutTourPairs (Finset.Subset.refl _)]
      exact Finset.mem_inter.mpr ⟨he, hH.covers e he⟩
    rw [I.tourCustomers_tourOfPairs hcan, mem_tourEdgeSet_iff] at hmem
    exact hmem
  have h1 := I.solCost_jitpCanonical_le hrpp
  have h2 := I.walkCost_shortcutTourPairs_le (E' := I.customers) hH.isTour
  have hk_nonneg : 0 ≤ ((I.capacity : ℝ) - 1) / (I.capacity : ℝ) := by
    have h1' : (1 : ℝ) ≤ (I.capacity : ℝ) := by exact_mod_cast I.capacity_pos
    exact div_nonneg (by linarith) (by linarith)
  rw [jitp]
  linarith [mul_le_mul_of_nonneg_left h2 hk_nonneg]

end CARPInstance

end Papers.arxiv_2508_05471
