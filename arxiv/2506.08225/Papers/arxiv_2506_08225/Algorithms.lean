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

public import Papers.arxiv_2506_08225.AlgSlpr
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Algorithms for Suffixientness and Minimum Cardinality (`arXiv:2506.08225`, §4.3–§4.4)

This module implements and verifies the main linear-time algorithms of `arXiv:2506.08225`:

* **Bucket construction** (`buildBucketsM`, `main.tex:350–354, 418–421`): constructs `A`, `B`, and
  the per-character sorted `SLPR` lists `C[0..σ-1]` in `O(|xs| + n + σ)` time and words.
* **Algorithm 2 & Lemma 4** (`algLinearM`, `algLinearM_iff`, `time_algLinearM_le`,
  `words_algLinearM_le`, `main.tex:334–367`): decides `IsSuffixient T S`
  in `O(n)` time and `O(n)` words under `EffectiveAlphabet T`.
* **Algorithm 3 & Lemma 6** (`algCardinalityM`, `algCardinalityM_iff`, `time_algCardinalityM_le`,
  `words_algCardinalityM_le`, `main.tex:392–427`): given a suffixient
  set `S`, decides `IsMinSuffixient T S` in `O(n)` time and `O(n)` words under
  `EffectiveAlphabet T`.
* **Combined Problem 2 solver** (`algMinSufficiencyM`, `algMinSufficiencyM_iff`,
  `time_algMinSufficiencyM_le`, `words_algMinSufficiencyM_le`): composes Algorithms 2 and 3 to
  decide `IsMinSuffixient T S` for arbitrary `S ⊆ [n]` in `O(n)` time and `O(n)` words.
-/

public section

namespace Papers.arxiv_2506_08225

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray

/-! ## Bucket Potential and Shared Bucket Construction (`buildBucketsM`) -/

private theorem getD_eq_getElem_alg {α : Type*} (a : Array α) {i : ℕ} (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp only [Array.getD, hi, ↓reduceDIte]
  rfl

private theorem getElem_set!_self_alg {α : Type*} (a : Array α) {i : ℕ} (v : α) (hi : i < a.size) :
    (a.set! i v)[i]'(by rw [Array.size_set!]; exact hi) = v := by
  simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi]

private theorem getElem_set!_ne_alg {α : Type*} (a : Array α) {i k : ℕ} (v : α)
    (hk : k < a.size) (hne : k ≠ i) :
    (a.set! i v)[k]'(by rw [Array.size_set!]; exact hk) = a[k] := by
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds]
  split_ifs with h
  · exact Array.getElem_set_ne h hk (by omega)
  · rfl

private def totalBucketLen (C : Array (List ℕ)) : ℕ :=
  (C.toList.map List.length).sum

private theorem list_sum_set {l : List ℕ} {i : ℕ} (hi : i < l.length) (v : ℕ) :
    (l.set i v).sum + l[i] = l.sum + v := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp [List.sum_cons]; omega
    | succ i' =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have h := ih (by simp at hi; omega)
      omega

private theorem le_sum_of_mem_nat {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · omega
    · have := ih ht; omega

private theorem getElem_length_le_totalBucketLen (C : Array (List ℕ)) {c : ℕ} (hc : c < C.size) :
    C[c].length ≤ totalBucketLen C := by
  have hmem : C[c].length ∈ C.toList.map List.length :=
    List.mem_map.mpr ⟨C[c], by simp, rfl⟩
  exact le_sum_of_mem_nat hmem

private theorem totalBucketLen_set! (C : Array (List ℕ)) {c : ℕ} (hc : c < C.size)
    (l' : List ℕ) :
    totalBucketLen (C.set! c l') + C[c].length = totalBucketLen C + l'.length := by
  dsimp only [totalBucketLen]
  rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_left hc, Array.toList_set,
    List.map_set]
  have hc' : c < (C.toList.map List.length).length := by simp [hc]
  have h := list_sum_set hc' l'.length
  simpa only [List.getElem_map, Array.getElem_toList] using h

private theorem totalBucketLen_map (C : Array (List ℕ)) (f : ℕ → ℕ) :
    totalBucketLen (C.map (List.map f)) = totalBucketLen C := by
  dsimp only [totalBucketLen]
  rw [Array.toList_map, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ ↦ ?_
  simp

private theorem totalBucketLen_bucketGroupM_le {α : Type*} (xs : List α) (key : α → ℕ) (K : ℕ) :
    ((bucketGroupM xs key K).ret.toList.map List.length).sum ≤ xs.length := by
  have hmap : (bucketGroupM xs key K).ret.toList.map List.length =
      (List.range K).map (fun k ↦ (xs.filter (fun x ↦ key x == k)).length) := by
    refine List.ext_getElem (by simp [size_bucketGroupM]) fun k hk1 hk2 ↦ ?_
    have hk : k < K := by simpa using hk2
    simp only [List.getElem_map, Array.getElem_toList, List.getElem_range]
    rw [getElem_bucketGroupM xs key K hk]
  rw [hmap, ← List.length_flatMap, ← ret_countingSortM xs key K]
  exact countingSortM_length_le xs key K

/-- Shared bucket construction (`main.tex:350–354, 418–421`): maps `xs` to `bwtPos`, radix-sorts
into `B`, groups by `bwtRev`, and maps to `slpr` values per character `c < σ`. -/
def buildBucketsM {σ : ℕ} (d : PreprocData σ) (n : ℕ) (xs : List (Fin n)) :
    TimeM ResourceCost (Array (List ℕ)) := do
  tickCost (xs.length + 1) (xs.length + 1)
  let A := xs.map fun x ↦ d.rank.getD (if x.val = 0 then 0 else n - x.val) 0
  let B ← countingSortM A id n
  let grouped ← bucketGroupM B (fun b ↦ if hb : b < d.bwt.size then (d.bwt[b]'hb).val else 0) σ
  tickCost (B.length + σ + 1) (B.length + σ + 1)
  pure (grouped.map fun l ↦ l.map fun b ↦ d.slpr.getD b 0)

theorem size_buildBucketsM {σ : ℕ} (d : PreprocData σ) (n : ℕ) (xs : List (Fin n)) :
    (buildBucketsM d n xs).ret.size = σ := by
  simp [buildBucketsM, size_bucketGroupM]

private theorem totalBucketLen_buildBucketsM_le {σ : ℕ} (d : PreprocData σ) (n : ℕ)
    (xs : List (Fin n)) :
    totalBucketLen (buildBucketsM d n xs).ret ≤ xs.length := by
  simp only [buildBucketsM, TimeM.ret_bind, TimeM.ret_pure, totalBucketLen_map]
  have h1 := totalBucketLen_bucketGroupM_le
    (countingSortM (xs.map fun x ↦ d.rank.getD (if x.val = 0 then 0 else n - x.val) 0) id n).ret
    (fun b ↦ if hb : b < d.bwt.size then (d.bwt[b]'hb).val else 0) σ
  have h2 := countingSortM_length_le
    (xs.map fun x ↦ d.rank.getD (if x.val = 0 then 0 else n - x.val) 0) id n
  rw [List.length_map] at h2
  exact le_trans h1 h2

private theorem time_buildBucketsM_le {σ : ℕ} (d : PreprocData σ) (n : ℕ) (xs : List (Fin n)) :
    (buildBucketsM d n xs).time.time ≤ 5 * xs.length + 2 * n + 2 * σ + 4 := by
  simp only [buildBucketsM, TimeM.time_bind, TimeM.time_pure, ResourceCost.add_time,
    ResourceCost.zero_time, time_tickCost, time_bucketGroupM]
  set A := xs.map fun x ↦ d.rank.getD (if x.val = 0 then 0 else n - x.val) 0
  have hA : A.length = xs.length := List.length_map _
  have hcs := time_countingSortM_le A id n
  have hB : (countingSortM A id n).ret.length ≤ A.length := countingSortM_length_le A id n
  omega

private theorem words_buildBucketsM_le {σ : ℕ} (d : PreprocData σ) (n : ℕ) (xs : List (Fin n)) :
    (buildBucketsM d n xs).time.words ≤ 5 * xs.length + n + 2 * σ + 4 := by
  simp only [buildBucketsM, TimeM.time_bind, TimeM.time_pure, ResourceCost.add_words,
    ResourceCost.zero_words, time_tickCost, words_bucketGroupM]
  set A := xs.map fun x ↦ d.rank.getD (if x.val = 0 then 0 else n - x.val) 0
  have hA : A.length = xs.length := List.length_map _
  have hcs := words_countingSortM_le A id n
  have hB : (countingSortM A id n).ret.length ≤ A.length := countingSortM_length_le A id n
  omega

private theorem buildBucketsM_bucket_spec {σ : ℕ} {T : List (Fin σ)} (hT : IsValidText T)
    (xs : List (Fin T.length)) {c : ℕ} (hc : c < σ) :
    let C := (buildBucketsM (preprocM T).ret T.length xs).ret
    let l := C[c]'(by rw [size_buildBucketsM]; exact hc)
    l.Pairwise (· ≤ ·) ∧
    (∀ v ∈ l, v < T.length) ∧
    (∀ v, v ∈ l ↔
      ∃ x ∈ xs,
        ((bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt)).val = c ∧
        v = slpr T (bwtPos T x).val) := by
  set d := (preprocM T).ret
  set A := xs.map fun x ↦ d.rank.getD (if x.val = 0 then 0 else T.length - x.val) 0
  have hA_eq : A = xs.map fun x ↦ (bwtPos T x).val := by
    refine List.map_congr_left fun x _ ↦ ?_
    rw [preprocM_rank]; exact getD_rankArray_saRev T x
  have hA_lt : ∀ b ∈ A, b < T.length := by
    rw [hA_eq]; intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    exact (bwtPos T x).isLt
  set B := (countingSortM A id T.length).ret
  have hB_perm : B.Perm A := countingSortM_perm hA_lt
  have hB_pw : B.Pairwise (· ≤ ·) := countingSortM_pairwise_le A id T.length
  have hB_lt : ∀ b ∈ B, b < T.length := fun b hb ↦ hA_lt b (hB_perm.mem_iff.mp hb)
  set key : ℕ → ℕ := fun b ↦ if hb : b < d.bwt.size then (d.bwt[b]'hb).val else 0
  have hkey_eq : ∀ b (hb : b < T.length),
      key b = ((bwtRev T)[b]'(by rw [length_bwtRev]; exact hb)).val := by
    intro b hb
    have hb' : b < d.bwt.size := by rw [size_preprocM_bwt]; exact hb
    simp only [key, hb', ↓reduceDIte]
    exact congrArg Fin.val (getElem_preprocM_bwt T hb)
  set grp := (bucketGroupM B key σ).ret
  have hgrp_c : grp[c]'(by rw [size_bucketGroupM]; exact hc) = B.filter (fun b ↦ key b == c) :=
    getElem_bucketGroupM B key σ hc
  have hC_c : (buildBucketsM d T.length xs).ret[c]'(by rw [size_buildBucketsM]; exact hc) =
      (B.filter (fun b ↦ key b == c)).map (fun b ↦ d.slpr.getD b 0) := by
    simp only [buildBucketsM, TimeM.ret_bind, TimeM.ret_pure, Array.getElem_map]
    rw [← hgrp_c]
  dsimp only
  rw [hC_c]
  have hslpr_eq : ∀ b (hb : b < T.length), d.slpr.getD b 0 = slpr T b := fun b hb ↦ by
    rw [getD_eq_getElem_alg _ _ (by rw [size_preprocM_slpr]; exact hb)]
    exact getElem_preprocM_slpr T hb
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {b₁ b₂} hb₁ hb₂ hle ↦ ?_) (hB_pw.filter _)
    rw [List.mem_filter, beq_iff_eq] at hb₁ hb₂
    have hb₁_lt := hB_lt b₁ hb₁.1
    have hb₂_lt := hB_lt b₂ hb₂.1
    rw [hslpr_eq b₁ hb₁_lt, hslpr_eq b₂ hb₂_lt]
    have hch : (bwtRev T)[b₁]'(by rw [length_bwtRev]; exact hb₁_lt) =
        (bwtRev T)[b₂]'(by rw [length_bwtRev]; exact hb₂_lt) := by
      apply Fin.ext
      rw [← hkey_eq b₁ hb₁_lt, ← hkey_eq b₂ hb₂_lt, hb₁.2, hb₂.2]
    exact slpr_mono_same_char hT hle hb₂_lt hch
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    have hb_lt := hB_lt b (List.mem_filter.mp hb).1
    rw [hslpr_eq b hb_lt]
    exact slpr_lt_length hT hb_lt
  · intro v
    rw [List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [List.mem_filter, beq_iff_eq] at hb
      have hbA : b ∈ A := hB_perm.mem_iff.mp hb.1
      rw [hA_eq, List.mem_map] at hbA
      obtain ⟨x, hx, rfl⟩ := hbA
      refine ⟨x, hx, ?_, hslpr_eq _ (bwtPos T x).isLt⟩
      rw [← hkey_eq _ (bwtPos T x).isLt]
      exact hb.2
    · rintro ⟨x, hx, hch, rfl⟩
      have hbB : (bwtPos T x).val ∈ B := by
        rw [hB_perm.mem_iff, hA_eq]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
      refine ⟨(bwtPos T x).val, List.mem_filter.mpr ⟨hbB, ?_⟩, hslpr_eq _ (bwtPos T x).isLt⟩
      rw [beq_iff_eq, hkey_eq _ (bwtPos T x).isLt]
      exact hch

/-! ## Algorithm 2 and Lemma 4 (`main.tex:334–367`) -/

/-- **Key pointer-advance soundness lemma**: if `i < j < l.length`, `w ∈ box l i`,
`(v : ℤ) ≤ psv l i`, and `v ∈ box l j`, then `w ∈ box l j`. Thus advancing pointer `P[c]` past
entries `≤ psv l i` once a witness `w ∈ box l i` is found never loses coverage of any later
index `j > i`. -/
private theorem mem_box_of_le_psv_of_mem_box {l : List ℕ} {i j v w : ℕ}
    (hij : i < j) (hj : j < l.length)
    (hw_i : w ∈ box l i) (hv_le : (v : ℤ) ≤ psv l i) (hv_j : v ∈ box l j) :
    w ∈ box l j := by
  have hi : i < l.length := by omega
  have hpsv_nn : 0 ≤ psv l i := by omega
  lift psv l i to ℕ using hpsv_nn with p hp
  have ⟨hpi, hlp_lt⟩ := psv_spec_of_nonneg l hp.symm
  have hv_all := (mem_box_iff_forall_between l hj).mp hv_j
  have hlj_le_lp : l.getD j 0 ≤ l.getD p 0 := hv_all.2 p (by omega) (by omega)
  have hlj_lt_li : l.getD j 0 < l.getD i 0 := lt_of_le_of_lt hlj_le_lp hlp_lt
  have hnsv_le : nsv l i ≤ (j : ℤ) := nsv_le_of_lt l hij hlj_lt_li
  have hw_bounds := (mem_box_iff l i w).mp hw_i
  have hv_bounds := (mem_box_iff l j v).mp hv_j
  have hj_lt_nsv : (j : ℤ) < nsv l j := self_lt_nsv l hj
  exact (mem_box_iff l j w).mpr ⟨hw_bounds.1, by omega, by omega⟩

private def advanceBucketM (lo : ℤ) : List ℕ → TimeM ResourceCost (List ℕ)
  | [] => pure []
  | v :: rest => do
    tickTime 1
    if (v : ℤ) ≤ lo then advanceBucketM lo rest
    else pure (v :: rest)

private theorem advanceBucketM_spec (lo : ℤ) (l : List ℕ) :
    (∃ dropped, l = dropped ++ (advanceBucketM lo l).ret ∧
      ∀ v ∈ dropped, (v : ℤ) ≤ lo) ∧
    (∀ v rest, (advanceBucketM lo l).ret = v :: rest → lo < (v : ℤ)) ∧
    (advanceBucketM lo l).time.time + (advanceBucketM lo l).ret.length ≤ l.length + 1 ∧
    (advanceBucketM lo l).time.words = 0 := by
  induction l with
  | nil =>
    refine ⟨⟨[], rfl, fun _ h ↦ nomatch h⟩, fun _ _ h ↦ ?_,
      by simp [advanceBucketM, ResourceCost.zero_time],
      by simp [advanceBucketM, ResourceCost.zero_words]⟩
    simp [advanceBucketM] at h
  | cons v rest ih =>
    obtain ⟨⟨dropped, heq, hdrop⟩, hhead, htime, hwords⟩ := ih
    simp only [advanceBucketM]
    by_cases hle : (v : ℤ) ≤ lo
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, ResourceCost.add_time,
        ResourceCost.add_words, time_tickTime, List.length_cons]
      refine ⟨⟨v :: dropped, by simpa only [List.cons_append] using congrArg (v :: ·) heq, ?_⟩,
        hhead, by omega, by omega⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hle
      · exact hdrop u hu'
    · simp only [hle, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
        ResourceCost.add_time, ResourceCost.add_words, ResourceCost.zero_time,
        ResourceCost.zero_words, time_tickTime, List.length_cons]
      refine ⟨⟨[], rfl, fun _ h ↦ nomatch h⟩, fun w rs heq' ↦ ?_, by omega, trivial⟩
      injection heq' with hvw _
      subst hvw; omega

private def algLinearLoopM {σ : ℕ} (d : PreprocData σ) (n : ℕ) (i : ℕ)
    (rem : Array (List ℕ)) : TimeM ResourceCost Bool :=
  if hi : i < n then do
    tickTime 1
    if h1 : 1 ≤ i ∧ i < d.bwt.size ∧ i < d.psv.size ∧ i < d.nsv.size then
      if d.bwt[i - 1]'(by omega) ≠ d.bwt[i]'h1.2.1 then
        let c1 := (d.bwt[i - 1]'(by omega)).val
        let c2 := (d.bwt[i]'h1.2.1).val
        let psvI := d.psv[i]'h1.2.2.1
        let nsvI := d.nsv[i]'h1.2.2.2
        let r1 ← advanceBucketM psvI (rem.getD c1 [])
        match r1 with
        | [] => pure false
        | v1 :: _ =>
          if nsvI ≤ (v1 : ℤ) then pure false
          else
            let rem1 := rem.set! c1 r1
            let r2 ← advanceBucketM psvI (rem1.getD c2 [])
            match r2 with
            | [] => pure false
            | v2 :: _ =>
              if nsvI ≤ (v2 : ℤ) then pure false
              else algLinearLoopM d n (i + 1) (rem1.set! c2 r2)
      else algLinearLoopM d n (i + 1) rem
    else algLinearLoopM d n (i + 1) rem
  else pure true
termination_by n - i

private theorem time_algLinearLoopM_le {σ : ℕ} (d : PreprocData σ) (n : ℕ) (i : ℕ)
    (rem : Array (List ℕ)) (hsz : rem.size = σ) :
    (algLinearLoopM d n i rem).time.time ≤ 3 * (n - i) + totalBucketLen rem := by
  induction hd : n - i generalizing i rem with
  | zero =>
    rw [algLinearLoopM, dite_eq_right (by omega)]
    simp [ResourceCost.zero_time]
  | succ k ih =>
    have hi : i < n := by omega
    rw [algLinearLoopM, dite_eq_left hi]
    simp only [TimeM.time_bind, ResourceCost.add_time, time_tickTime]
    by_cases h1 : 1 ≤ i ∧ i < d.bwt.size ∧ i < d.psv.size ∧ i < d.nsv.size
    · rw [dite_eq_left h1]
      by_cases hne : d.bwt[i - 1]'(by omega) ≠ d.bwt[i]'h1.2.1
      · rw [ite_eq_left hne]
        simp only [TimeM.time_bind, ResourceCost.add_time]
        set c1 := (d.bwt[i - 1]'(by omega)).val
        set c2 := (d.bwt[i]'h1.2.1).val
        set psvI := d.psv[i]'h1.2.2.1
        set nsvI := d.nsv[i]'h1.2.2.2
        have hc1 : c1 < rem.size := by rw [hsz]; exact (d.bwt[i - 1]'(by omega)).isLt
        have hgd1 : rem.getD c1 [] = rem[c1]'hc1 := getD_eq_getElem_alg rem [] hc1
        have hsp1 := advanceBucketM_spec psvI (rem.getD c1 [])
        have ht1 : (advanceBucketM psvI (rem.getD c1 [])).time.time +
            (advanceBucketM psvI (rem.getD c1 [])).ret.length ≤ (rem[c1]'hc1).length + 1 := by
          rw [← hgd1]; exact hsp1.2.2.1
        have hle1 : (rem[c1]'hc1).length ≤ totalBucketLen rem :=
          getElem_length_le_totalBucketLen rem hc1
        cases hr1 : (advanceBucketM psvI (rem.getD c1 [])).ret with
        | nil =>
          simp only [TimeM.time_pure, ResourceCost.zero_time]
          omega
        | cons v1 rest1 =>
          simp only
          by_cases hbad1 : nsvI ≤ (v1 : ℤ)
          · rw [ite_eq_left hbad1]
            simp only [TimeM.time_pure, ResourceCost.zero_time]
            omega
          · rw [ite_eq_right hbad1]
            simp only [TimeM.time_bind, ResourceCost.add_time]
            set rem1 := rem.set! c1 (v1 :: rest1)
            have hsz1 : rem1.size = σ := by simp [rem1, hsz]
            have hphi1 : totalBucketLen rem1 + (rem[c1]'hc1).length =
                totalBucketLen rem + (v1 :: rest1).length :=
              totalBucketLen_set! rem hc1 (v1 :: rest1)
            have hc2 : c2 < rem1.size := by rw [hsz1]; exact (d.bwt[i]'h1.2.1).isLt
            have hgd2 : rem1.getD c2 [] = rem1[c2]'hc2 := getD_eq_getElem_alg rem1 [] hc2
            have hsp2 := advanceBucketM_spec psvI (rem1.getD c2 [])
            have ht2 : (advanceBucketM psvI (rem1.getD c2 [])).time.time +
                (advanceBucketM psvI (rem1.getD c2 [])).ret.length ≤ (rem1[c2]'hc2).length + 1 := by
              rw [← hgd2]; exact hsp2.2.2.1
            have hle2 : (rem1[c2]'hc2).length ≤ totalBucketLen rem1 :=
              getElem_length_le_totalBucketLen rem1 hc2
            cases hr2 : (advanceBucketM psvI (rem1.getD c2 [])).ret with
            | nil =>
              simp only [TimeM.time_pure, ResourceCost.zero_time]
              rw [hr1] at ht1
              omega
            | cons v2 rest2 =>
              simp only
              by_cases hbad2 : nsvI ≤ (v2 : ℤ)
              · rw [ite_eq_left hbad2]
                simp only [TimeM.time_pure, ResourceCost.zero_time]
                rw [hr1] at ht1
                omega
              · rw [ite_eq_right hbad2]
                set rem2 := rem1.set! c2 (v2 :: rest2)
                have hsz2 : rem2.size = σ := by simp [rem2, hsz1]
                have hphi2 : totalBucketLen rem2 + (rem1[c2]'hc2).length =
                    totalBucketLen rem1 + (v2 :: rest2).length :=
                  totalBucketLen_set! rem1 hc2 (v2 :: rest2)
                have hrec := ih (i + 1) rem2 hsz2 (by omega)
                rw [hr1] at ht1
                rw [hr2] at ht2
                omega
      · rw [ite_eq_right hne]
        have hrec := ih (i + 1) rem hsz (by omega)
        omega
    · rw [dite_eq_right h1]
      have hrec := ih (i + 1) rem hsz (by omega)
      omega

private theorem words_algLinearLoopM {σ : ℕ} (d : PreprocData σ) (n : ℕ) (i : ℕ)
    (rem : Array (List ℕ)) : (algLinearLoopM d n i rem).time.words = 0 := by
  induction hd : n - i generalizing i rem with
  | zero =>
    rw [algLinearLoopM, dite_eq_right (by omega)]
    simp [ResourceCost.zero_words]
  | succ k ih =>
    have hi : i < n := by omega
    rw [algLinearLoopM, dite_eq_left hi]
    simp only [TimeM.time_bind, ResourceCost.add_words, time_tickTime]
    by_cases h1 : 1 ≤ i ∧ i < d.bwt.size ∧ i < d.psv.size ∧ i < d.nsv.size
    · rw [dite_eq_left h1]
      by_cases hne : d.bwt[i - 1]'(by omega) ≠ d.bwt[i]'h1.2.1
      · rw [ite_eq_left hne]
        simp only [TimeM.time_bind, ResourceCost.add_words,
          (advanceBucketM_spec _ _).2.2.2]
        cases hr1 : (advanceBucketM (d.psv[i]'h1.2.2.1)
            (rem.getD (d.bwt[i - 1]'(by omega)).val [])).ret with
        | nil => simp [ResourceCost.zero_words]
        | cons v1 rest1 =>
          simp only
          split_ifs
          · simp [ResourceCost.zero_words]
          · simp only [TimeM.time_bind, ResourceCost.add_words,
              (advanceBucketM_spec _ _).2.2.2]
            cases hr2 : (advanceBucketM (d.psv[i]'h1.2.2.1)
                ((rem.set! (d.bwt[i - 1]'(by omega)).val (v1 :: rest1)).getD
                  (d.bwt[i]'h1.2.1).val [])).ret with
            | nil => simp [ResourceCost.zero_words]
            | cons v2 rest2 =>
              simp only
              split_ifs
              · simp [ResourceCost.zero_words]
              · have hrec := ih (i + 1)
                  ((rem.set! (d.bwt[i - 1]'(by omega)).val (v1 :: rest1)).set!
                    (d.bwt[i]'h1.2.1).val (v2 :: rest2))
                  (by omega)
                omega
      · rw [ite_eq_right hne]
        have hrec := ih (i + 1) rem (by omega); omega
    · rw [dite_eq_right h1]
      have hrec := ih (i + 1) rem (by omega); omega

private theorem ret_algLinearLoopM_iff {σ : ℕ} {T : List (Fin σ)}
    (C : Array (List ℕ)) (hC_sz : C.size = σ)
    (i : ℕ) (hi1 : 1 ≤ i) (rem : Array (List ℕ)) (hrem_sz : rem.size = σ)
    (hsorted : ∀ c (hc : c < σ), (rem[c]'(by rw [hrem_sz]; exact hc)).Pairwise (· ≤ ·))
    (hlt : ∀ c (hc : c < σ), ∀ v ∈ rem[c]'(by rw [hrem_sz]; exact hc), v < T.length)
    (hsub : ∀ c (hc : c < σ), ∀ v ∈ rem[c]'(by rw [hrem_sz]; exact hc),
      v ∈ C[c]'(by rw [hC_sz]; exact hc))
    (hcov : ∀ c (hc : c < σ), ∀ j, i ≤ j → j < T.length →
      (∃ v ∈ C[c]'(by rw [hC_sz]; exact hc), v ∈ boxRev T j) →
      ∃ w ∈ rem[c]'(by rw [hrem_sz]; exact hc), w ∈ boxRev T j) :
    (algLinearLoopM (preprocM T).ret T.length i rem).ret = true ↔
      ∀ j, i ≤ j → IsRunBreak T j → ∀ j' : Fin T.length, (j'.val = j - 1 ∨ j'.val = j) →
        ∃ v ∈ C[((bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt)).val]'(by
            rw [hC_sz]; exact ((bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt)).isLt),
          v ∈ boxRev T j := by
  set d := (preprocM T).ret
  have hbwt_sz : d.bwt.size = T.length := size_preprocM_bwt T
  have hpsv_sz : d.psv.size = T.length := size_preprocM_psv T
  have hnsv_sz : d.nsv.size = T.length := size_preprocM_nsv T
  induction hd : T.length - i generalizing i rem with
  | zero =>
    rw [algLinearLoopM, dite_eq_right (by omega)]
    simp only [TimeM.ret_pure, true_iff]
    intro j hj hbr
    have := hbr.lt_length; omega
  | succ k ih =>
    have hi : i < T.length := by omega
    have h1 : 1 ≤ i ∧ i < d.bwt.size ∧ i < d.psv.size ∧ i < d.nsv.size := by omega
    rw [algLinearLoopM, dite_eq_left hi]
    simp only [TimeM.ret_bind]
    rw [dite_eq_left h1]
    have hbw1 : d.bwt[i - 1]'(by omega) = (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) :=
      getElem_preprocM_bwt T (by omega)
    have hbw2 : d.bwt[i]'h1.2.1 = (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) :=
      getElem_preprocM_bwt T hi
    have hpsv_i : d.psv[i]'h1.2.2.1 = psvRev T i := getElem_preprocM_psv T hi
    have hnsv_i : d.nsv[i]'h1.2.2.2 = nsvRev T i := getElem_preprocM_nsv T hi
    by_cases hne : d.bwt[i - 1]'(by omega) ≠ d.bwt[i]'h1.2.1
    · rw [ite_eq_left hne]
      simp only [TimeM.ret_bind]
      have hne_bwt : (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) ≠
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) := by rwa [← hbw1, ← hbw2]
      have hbr_i : IsRunBreak T i := ⟨hi1, hi, hne_bwt⟩
      set c1 := (d.bwt[i - 1]'(by omega)).val
      set c2 := (d.bwt[i]'h1.2.1).val
      have hc1 : c1 < σ := (d.bwt[i - 1]'(by omega)).isLt
      have hc2 : c2 < σ := (d.bwt[i]'h1.2.1).isLt
      have hc12 : c1 ≠ c2 := fun h ↦ hne (Fin.ext h)
      have hgd1 : rem.getD c1 [] = rem[c1]'(by rw [hrem_sz]; exact hc1) :=
        getD_eq_getElem_alg rem [] (by rw [hrem_sz]; exact hc1)
      have ⟨⟨drop1, hdrop1_eq0, hdrop1_le⟩, hhead1, _, _⟩ :=
        advanceBucketM_spec (d.psv[i]'h1.2.2.1) (rem.getD c1 [])
      have hdrop1_eq : rem[c1]'(by rw [hrem_sz]; exact hc1) =
          drop1 ++ (advanceBucketM (d.psv[i]'h1.2.2.1) (rem.getD c1 [])).ret := by
        rwa [← hgd1]
      rw [hpsv_i] at hdrop1_le
      have hhead1' : ∀ v rest,
          (advanceBucketM (d.psv[i]'h1.2.2.1) (rem.getD c1 [])).ret = v :: rest →
          psvRev T i < (v : ℤ) := fun v rest hr ↦ by rw [← hpsv_i]; exact hhead1 v rest hr
      have hno_cov1 : ∀ (hfail : ∀ w ∈ (advanceBucketM (d.psv[i]'h1.2.2.1) (rem.getD c1 [])).ret,
            w ∉ boxRev T i),
          ¬ (∀ j, i ≤ j → IsRunBreak T j → ∀ j' : Fin T.length, (j'.val = j - 1 ∨ j'.val = j) →
            ∃ v ∈ C[((bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt)).val]'(by
                rw [hC_sz]; exact ((bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt)).isLt),
              v ∈ boxRev T j) := by
        intro hfail hall
        obtain ⟨v, hvC, hvbox⟩ := hall i (le_refl i) hbr_i ⟨i - 1, by omega⟩ (Or.inl rfl)
        have hc1_eq : ((bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega)).val = c1 := by
          simp only [c1, hbw1]
        have hvC' : v ∈ C[c1]'(by rw [hC_sz]; exact hc1) := by simpa only [hc1_eq] using hvC
        obtain ⟨w, hw_rem, hw_box⟩ := hcov c1 hc1 i (le_refl i) hi ⟨v, hvC', hvbox⟩
        rw [hdrop1_eq, List.mem_append] at hw_rem
        rcases hw_rem with hwd | hwr
        · have hle := hdrop1_le w hwd
          rw [boxRev_eq, mem_box_iff, ← psvRev_eq] at hw_box
          omega
        · exact hfail w hwr hw_box
      cases hr1 : (advanceBucketM (d.psv[i]'h1.2.2.1) (rem.getD c1 [])).ret with
      | nil =>
        simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
        exact hno_cov1 (fun _ h ↦ by rw [hr1] at h; cases h)
      | cons v1 rest1 =>
        simp only
        by_cases hbad1 : d.nsv[i]'h1.2.2.2 ≤ (v1 : ℤ)
        · rw [ite_eq_left hbad1]
          simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
          refine hno_cov1 fun w hw hbox ↦ ?_
          rw [hr1] at hw
          have hpw1 : (v1 :: rest1).Pairwise (· ≤ ·) := by
            have := hsorted c1 hc1
            rw [hdrop1_eq, hr1, List.pairwise_append] at this
            exact this.2.1
          have hv1_le_w : v1 ≤ w := by
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact le_refl _
            · exact (List.pairwise_cons.mp hpw1).1 w hw'
          rw [boxRev_eq, mem_box_iff, ← nsvRev_eq] at hbox
          rw [hnsv_i] at hbad1
          omega
        · rw [ite_eq_right hbad1]
          simp only [TimeM.ret_bind]
          have hv1_box : v1 ∈ boxRev T i := by
            have hv1_rem : v1 ∈ rem[c1]'(by rw [hrem_sz]; exact hc1) := by
              rw [hdrop1_eq, hr1]; exact List.mem_append_right _ List.mem_cons_self
            have hv1_lt : v1 < (lcpRev T).length := by
              rw [length_lcpRev]; exact hlt c1 hc1 v1 hv1_rem
            have hlt_lo : psvRev T i < (v1 : ℤ) := hhead1' v1 rest1 hr1
            rw [boxRev_eq, mem_box_iff, ← psvRev_eq, ← nsvRev_eq]
            rw [hnsv_i] at hbad1
            exact ⟨hv1_lt, hlt_lo, by omega⟩
          set rem1 := rem.set! c1 (v1 :: rest1)
          have hsz1 : rem1.size = σ := by simp [rem1, hrem_sz]
          have hgd2 : rem1.getD c2 [] = rem[c2]'(by rw [hrem_sz]; exact hc2) := by
            rw [getD_eq_getElem_alg rem1 [] (by rw [hsz1]; exact hc2)]
            exact getElem_set!_ne_alg rem (v1 :: rest1) (by rw [hrem_sz]; exact hc2) hc12.symm
          have ⟨⟨drop2, hdrop2_eq0, hdrop2_le⟩, hhead2, _, _⟩ :=
            advanceBucketM_spec (d.psv[i]'h1.2.2.1) (rem1.getD c2 [])
          have hdrop2_eq : rem[c2]'(by rw [hrem_sz]; exact hc2) =
              drop2 ++ (advanceBucketM (d.psv[i]'h1.2.2.1) (rem1.getD c2 [])).ret := by
            rwa [← hgd2]
          rw [hpsv_i] at hdrop2_le
          have hhead2' : ∀ v rest,
              (advanceBucketM (d.psv[i]'h1.2.2.1) (rem1.getD c2 [])).ret = v :: rest →
              psvRev T i < (v : ℤ) := fun v rest hr ↦ by rw [← hpsv_i]; exact hhead2 v rest hr
          have hno_cov2 : ∀ (hfail : ∀ w ∈ (advanceBucketM (d.psv[i]'h1.2.2.1)
                (rem1.getD c2 [])).ret, w ∉ boxRev T i),
              ¬ (∀ j, i ≤ j → IsRunBreak T j → ∀ j' : Fin T.length,
                (j'.val = j - 1 ∨ j'.val = j) →
                ∃ v ∈ C[((bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt)).val]'(by
                    rw [hC_sz]; exact ((bwtRev T)[j'.val]'(by
                      rw [length_bwtRev]; exact j'.isLt)).isLt),
                  v ∈ boxRev T j) := by
            intro hfail hall
            obtain ⟨v, hvC, hvbox⟩ := hall i (le_refl i) hbr_i ⟨i, hi⟩ (Or.inr rfl)
            have hc2_eq : ((bwtRev T)[i]'(by rw [length_bwtRev]; exact hi)).val = c2 := by
              simp only [c2, hbw2]
            have hvC' : v ∈ C[c2]'(by rw [hC_sz]; exact hc2) := by simpa only [hc2_eq] using hvC
            obtain ⟨w, hw_rem, hw_box⟩ := hcov c2 hc2 i (le_refl i) hi ⟨v, hvC', hvbox⟩
            rw [hdrop2_eq, List.mem_append] at hw_rem
            rcases hw_rem with hwd | hwr
            · have hle := hdrop2_le w hwd
              rw [boxRev_eq, mem_box_iff, ← psvRev_eq] at hw_box
              omega
            · exact hfail w hwr hw_box
          cases hr2 : (advanceBucketM (d.psv[i]'h1.2.2.1) (rem1.getD c2 [])).ret with
          | nil =>
            simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
            exact hno_cov2 (fun _ h ↦ by rw [hr2] at h; cases h)
          | cons v2 rest2 =>
            simp only
            by_cases hbad2 : d.nsv[i]'h1.2.2.2 ≤ (v2 : ℤ)
            · rw [ite_eq_left hbad2]
              simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
              refine hno_cov2 fun w hw hbox ↦ ?_
              rw [hr2] at hw
              have hpw2 : (v2 :: rest2).Pairwise (· ≤ ·) := by
                have := hsorted c2 hc2
                rw [hdrop2_eq, hr2, List.pairwise_append] at this
                exact this.2.1
              have hv2_le_w : v2 ≤ w := by
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact le_refl _
                · exact (List.pairwise_cons.mp hpw2).1 w hw'
              rw [boxRev_eq, mem_box_iff, ← nsvRev_eq] at hbox
              rw [hnsv_i] at hbad2
              omega
            · rw [ite_eq_right hbad2]
              have hv2_box : v2 ∈ boxRev T i := by
                have hv2_rem : v2 ∈ rem[c2]'(by rw [hrem_sz]; exact hc2) := by
                  rw [hdrop2_eq, hr2]; exact List.mem_append_right _ List.mem_cons_self
                have hv2_lt : v2 < (lcpRev T).length := by
                  rw [length_lcpRev]; exact hlt c2 hc2 v2 hv2_rem
                have hlt_lo : psvRev T i < (v2 : ℤ) := hhead2' v2 rest2 hr2
                rw [boxRev_eq, mem_box_iff, ← psvRev_eq, ← nsvRev_eq]
                rw [hnsv_i] at hbad2
                exact ⟨hv2_lt, hlt_lo, by omega⟩
              set rem2 := rem1.set! c2 (v2 :: rest2)
              have hsz2 : rem2.size = σ := by simp [rem2, hsz1]
              have hrem2_c1 : rem2[c1]'(by rw [hsz2]; exact hc1) = v1 :: rest1 := by
                rw [getElem_set!_ne_alg rem1 _ (by rw [hsz1]; exact hc1) hc12]
                exact getElem_set!_self_alg rem _ (by rw [hrem_sz]; exact hc1)
              have hrem2_c2 : rem2[c2]'(by rw [hsz2]; exact hc2) = v2 :: rest2 :=
                getElem_set!_self_alg rem1 _ (by rw [hsz1]; exact hc2)
              have hrem2_other : ∀ c (hc : c < σ), c ≠ c1 → c ≠ c2 →
                  rem2[c]'(by rw [hsz2]; exact hc) = rem[c]'(by rw [hrem_sz]; exact hc) := by
                intro c hc h1' h2'
                rw [getElem_set!_ne_alg rem1 _ (by rw [hsz1]; exact hc) h2']
                exact getElem_set!_ne_alg rem _ (by rw [hrem_sz]; exact hc) h1'
              have hnext := ih (i + 1) (by omega) rem2 hsz2
                (fun c hc ↦ by
                  by_cases hcc1 : c = c1
                  · subst hcc1; rw [hrem2_c1]
                    have := hsorted c1 hc; rw [hdrop1_eq, hr1, List.pairwise_append] at this
                    exact this.2.1
                  · by_cases hcc2 : c = c2
                    · subst hcc2; rw [hrem2_c2]
                      have := hsorted c2 hc; rw [hdrop2_eq, hr2, List.pairwise_append] at this
                      exact this.2.1
                    · rw [hrem2_other c hc hcc1 hcc2]; exact hsorted c hc)
                (fun c hc v hv ↦ by
                  by_cases hcc1 : c = c1
                  · subst hcc1; rw [hrem2_c1] at hv
                    exact hlt c1 hc v (by rw [hdrop1_eq, hr1]; exact List.mem_append_right _ hv)
                  · by_cases hcc2 : c = c2
                    · subst hcc2; rw [hrem2_c2] at hv
                      exact hlt c2 hc v (by rw [hdrop2_eq, hr2]; exact List.mem_append_right _ hv)
                    · rw [hrem2_other c hc hcc1 hcc2] at hv; exact hlt c hc v hv)
                (fun c hc v hv ↦ by
                  by_cases hcc1 : c = c1
                  · subst hcc1; rw [hrem2_c1] at hv
                    exact hsub c1 hc v (by rw [hdrop1_eq, hr1]; exact List.mem_append_right _ hv)
                  · by_cases hcc2 : c = c2
                    · subst hcc2; rw [hrem2_c2] at hv
                      exact hsub c2 hc v (by rw [hdrop2_eq, hr2]; exact List.mem_append_right _ hv)
                    · rw [hrem2_other c hc hcc1 hcc2] at hv; exact hsub c hc v hv)
                (fun c hc j hj1 hj2 hex ↦ by
                  obtain ⟨w, hw_rem, hw_box⟩ := hcov c hc j (by omega) hj2 hex
                  by_cases hcc1 : c = c1
                  · subst hcc1; rw [hrem2_c1]
                    rw [hdrop1_eq, hr1, List.mem_append] at hw_rem
                    rcases hw_rem with hwd | hwr
                    · refine ⟨v1, List.mem_cons_self, ?_⟩
                      rw [boxRev_eq] at hv1_box hw_box ⊢
                      exact mem_box_of_le_psv_of_mem_box (by omega)
                        (by rw [length_lcpRev]; exact hj2)
                        hv1_box (by rw [← psvRev_eq]; exact hdrop1_le w hwd) hw_box
                    · exact ⟨w, hwr, hw_box⟩
                  · by_cases hcc2 : c = c2
                    · subst hcc2; rw [hrem2_c2]
                      rw [hdrop2_eq, hr2, List.mem_append] at hw_rem
                      rcases hw_rem with hwd | hwr
                      · refine ⟨v2, List.mem_cons_self, ?_⟩
                        rw [boxRev_eq] at hv2_box hw_box ⊢
                        exact mem_box_of_le_psv_of_mem_box (by omega)
                          (by rw [length_lcpRev]; exact hj2)
                          hv2_box (by rw [← psvRev_eq]; exact hdrop2_le w hwd) hw_box
                      · exact ⟨w, hwr, hw_box⟩
                    · rw [hrem2_other c hc hcc1 hcc2]; exact ⟨w, hw_rem, hw_box⟩)
                (by omega)
              refine hnext.trans ⟨?_, ?_⟩
              · intro hall j hj hbr j' hside
                rcases eq_or_lt_of_le hj with rfl | hlt_j
                · rcases hside with hs | hs
                  · have hc1_eq : ((bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt)).val =
                        c1 := by simp only [hs, c1, hbw1]
                    have hv1_C : v1 ∈ C[c1]'(by rw [hC_sz]; exact hc1) :=
                      hsub c1 hc1 v1 (by
                        rw [hdrop1_eq, hr1]; exact List.mem_append_right _ List.mem_cons_self)
                    exact ⟨v1, by simpa only [hc1_eq] using hv1_C, hv1_box⟩
                  · have hc2_eq : ((bwtRev T)[j'.val]'(by rw [length_bwtRev]; exact j'.isLt)).val =
                        c2 := by simp only [hs, c2, hbw2]
                    have hv2_C : v2 ∈ C[c2]'(by rw [hC_sz]; exact hc2) :=
                      hsub c2 hc2 v2 (by
                        rw [hdrop2_eq, hr2]; exact List.mem_append_right _ List.mem_cons_self)
                    exact ⟨v2, by simpa only [hc2_eq] using hv2_C, hv2_box⟩
                · exact hall j (by omega) hbr j' hside
              · intro hall j hj hbr j' hside
                exact hall j (by omega) hbr j' hside
    · rw [ite_eq_right hne]
      push Not at hne
      have heq_bwt : (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) =
          (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) := by rwa [← hbw1, ← hbw2]
      have hnext := ih (i + 1) (by omega) rem hrem_sz hsorted hlt hsub
        (fun c hc j hj1 hj2 hex ↦ hcov c hc j (by omega) hj2 hex) (by omega)
      refine hnext.trans ⟨?_, ?_⟩
      · intro hall j hj hbr j' hside
        rcases eq_or_lt_of_le hj with rfl | hlt_j
        · exact absurd heq_bwt hbr.ne
        · exact hall j (by omega) hbr j' hside
      · intro hall j hj hbr j' hside
        exact hall j (by omega) hbr j' hside

/-- **Algorithm 2** (`\label{alg:linear}`, `main.tex:340–367`): determines in `O(n)` time and
`O(n)` words whether `xs` represents a suffixient set for `T`. -/
def algLinearM {σ : ℕ} (T : List (Fin σ)) (xs : List (Fin T.length)) :
    TimeM ResourceCost Bool := do
  let d ← preprocM T
  let C ← buildBucketsM d T.length xs
  algLinearLoopM d T.length 1 C

/-- **Lemma 4 (correctness)** (`main.tex:334–336`): for any valid text `T` and set representation
`xs : List (Fin T.length)`, `(algLinearM T xs).ret = true ↔ IsSuffixient T xs.toFinset`. -/
theorem algLinearM_iff {σ : ℕ} {T : List (Fin σ)} (hT : IsValidText T)
    (xs : List (Fin T.length)) :
    (algLinearM T xs).ret = true ↔ IsSuffixient T xs.toFinset := by
  simp only [algLinearM, TimeM.ret_bind]
  set d := (preprocM T).ret
  set C := (buildBucketsM d T.length xs).ret
  have hC_sz : C.size = σ := size_buildBucketsM d T.length xs
  have hloop := ret_algLinearLoopM_iff C hC_sz 1 (le_refl 1) C hC_sz
    (fun c hc ↦ (buildBucketsM_bucket_spec hT xs hc).1)
    (fun c hc ↦ (buildBucketsM_bucket_spec hT xs hc).2.1)
    (fun _ _ _ hv ↦ hv)
    (fun _ _ _ _ _ hex ↦ hex)
  rw [hloop, isSuffixient_iff_forall_run_break_box hT]
  constructor
  · intro hall i hbr i' hside
    obtain ⟨v, hvC, hvbox⟩ := hall i hbr.one_le hbr i' hside
    have hc_lt := ((bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt)).isLt
    obtain ⟨x, hx, hch, rfl⟩ := (buildBucketsM_bucket_spec hT xs hc_lt).2.2 v |>.mp hvC
    rw [boxRev_eq, mem_box_iff, ← psvRev_eq, ← nsvRev_eq] at hvbox
    exact ⟨x, List.mem_toFinset.mpr hx, Fin.ext hch, hvbox.2.1, hvbox.2.2⟩
  · intro hall i _ hbr i' hside
    obtain ⟨x, hxS, hch, hlo, hhi⟩ := hall i hbr i' hside
    have hx := List.mem_toFinset.mp hxS
    have hc_lt := ((bwtRev T)[i'.val]'(by rw [length_bwtRev]; exact i'.isLt)).isLt
    refine ⟨slpr T (bwtPos T x).val, ?_, ?_⟩
    · exact (buildBucketsM_bucket_spec hT xs hc_lt).2.2 _ |>.mpr
        ⟨x, hx, congrArg Fin.val hch, rfl⟩
    · rw [boxRev_eq, mem_box_iff, ← psvRev_eq, ← nsvRev_eq]
      exact ⟨by rw [length_lcpRev]; exact slpr_lt_length hT (bwtPos T x).isLt, hlo, hhi⟩

/-- **Lemma 4 (linear time)** (`main.tex:334–336`): under `EffectiveAlphabet T` and `xs.Nodup`,
Algorithm 2 runs in `O(n)` time (`≤ 167 * T.length + 20`). -/
theorem time_algLinearM_le {σ : ℕ} {T : List (Fin σ)} (heff : EffectiveAlphabet T)
    {xs : List (Fin T.length)} (hnd : xs.Nodup) :
    (algLinearM T xs).time.time ≤ 167 * T.length + 20 := by
  simp only [algLinearM, TimeM.time_bind, ResourceCost.add_time]
  have h1 := time_preprocM_le T
  have h2 := time_buildBucketsM_le (preprocM T).ret T.length xs
  have h3 := time_algLinearLoopM_le (preprocM T).ret T.length 1
    (buildBucketsM (preprocM T).ret T.length xs).ret (size_buildBucketsM _ _ _)
  have h4 := totalBucketLen_buildBucketsM_le (preprocM T).ret T.length xs
  have hσ := effectiveAlphabet_le_length heff
  have hxs : xs.length ≤ T.length := by
    have h := hnd.length_le_card; simpa only [Fintype.card_fin] using h
  omega

/-- **Lemma 4 (linear space)** (`main.tex:334–336`): under `EffectiveAlphabet T` and `xs.Nodup`,
Algorithm 2 uses `O(n)` words of space (`≤ 119 * T.length + 20`). -/
theorem words_algLinearM_le {σ : ℕ} {T : List (Fin σ)} (heff : EffectiveAlphabet T)
    {xs : List (Fin T.length)} (hnd : xs.Nodup) :
    (algLinearM T xs).time.words ≤ 119 * T.length + 20 := by
  simp only [algLinearM, TimeM.time_bind, ResourceCost.add_words, words_algLinearLoopM,
    Nat.add_zero]
  have h1 := words_preprocM_le T
  have h2 := words_buildBucketsM_le (preprocM T).ret T.length xs
  have hσ := effectiveAlphabet_le_length heff
  have hxs : xs.length ≤ T.length := by
    have h := hnd.length_le_card; simpa only [Fintype.card_fin] using h
  omega

/-! ## Algorithm 3, Lemma 6, and Problem 2 (`main.tex:392–427`) -/

/-- **Adjacent-pair box disjointness**: on a sorted list `vs` of indices in `[0, l.length)`,
all pairs have disjoint boxes iff every adjacent pair `(u, v)` satisfies `¬ psv l v < nsv l u`. -/
private theorem pairwise_disjoint_box_iff_adj (l : List ℕ) :
    ∀ vs : List ℕ, vs.Pairwise (· ≤ ·) → (∀ u ∈ vs, u < l.length) →
      (vs.Pairwise (fun u v ↦ Disjoint (box l u) (box l v)) ↔
        vs.IsChain (fun u v ↦ ¬ psv l v < nsv l u)) := by
  intro vs
  induction vs with
  | nil => simp
  | cons u rest ih =>
    intro hpw hlt
    cases rest with
    | nil => simp
    | cons v rest' =>
      rw [List.pairwise_cons] at hpw
      have hu_lt : u < l.length := hlt u List.mem_cons_self
      have hv_lt : v < l.length := hlt v (List.mem_cons_of_mem _ List.mem_cons_self)
      have huv : u ≤ v := hpw.1 v List.mem_cons_self
      have ih' := ih hpw.2 (fun w hw ↦ hlt w (List.mem_cons_of_mem _ hw))
      rw [List.pairwise_cons, List.isChain_cons_cons, ih']
      constructor
      · rintro ⟨hall, hchain⟩
        refine ⟨?_, hchain⟩
        have hdisj := hall v List.mem_cons_self
        intro hlt_pn
        have hne := (box_inter_nonempty_iff_psv_lt_nsv l huv hv_lt).mpr hlt_pn
        obtain ⟨m, hm⟩ := hne
        rw [Finset.mem_inter] at hm
        exact Finset.disjoint_left.mp hdisj hm.1 hm.2
      · rintro ⟨hnot_uv, hchain⟩
        refine ⟨fun w hw ↦ ?_, hchain⟩
        have hw_lt : w < l.length := hlt w (List.mem_cons_of_mem _ hw)
        have huw : u ≤ w := hpw.1 w hw
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty,
          box_inter_nonempty_iff_psv_lt_nsv l huw hw_lt]
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hnot_uv
        · intro hlt_uw
          have hpw_disj := ih'.mpr hchain
          have hdisj_vw : Disjoint (box l v) (box l w) :=
            (List.pairwise_cons.mp hpw_disj).1 w hw'
          have hvw : v ≤ w := (List.pairwise_cons.mp hpw.2).1 w hw'
          have hpv : psv l v < (v : ℤ) := psv_lt_self l v
          have hnw : (w : ℤ) < nsv l w := self_lt_nsv l hw_lt
          have hv_in_w : v ∈ box l w := (mem_box_iff l w v).mpr ⟨hv_lt, by omega, by omega⟩
          exact Finset.disjoint_left.mp hdisj_vw (self_mem_box l hv_lt) hv_in_w

private def checkAdjM (psv nsv : Array ℤ) : List ℕ → TimeM ResourceCost Bool
  | [] => pure true
  | [_] => pure true
  | u :: v :: rest => do
    tickTime 1
    if psv.getD v 0 < nsv.getD u 0 then pure false
    else checkAdjM psv nsv (v :: rest)

private theorem ret_checkAdjM_iff {σ : ℕ} (T : List (Fin σ)) (vs : List ℕ)
    (hlt : ∀ u ∈ vs, u < T.length) :
    (checkAdjM (preprocM T).ret.psv (preprocM T).ret.nsv vs).ret = true ↔
      vs.IsChain (fun u v ↦ ¬ psv (lcpRev T) v < nsv (lcpRev T) u) := by
  induction vs with
  | nil => simp [checkAdjM]
  | cons u rest ih =>
    cases rest with
    | nil => simp [checkAdjM]
    | cons v rest' =>
      have hu_lt : u < T.length := hlt u List.mem_cons_self
      have hv_lt : v < T.length := hlt v (List.mem_cons_of_mem _ List.mem_cons_self)
      have hpsv_v : (preprocM T).ret.psv.getD v 0 = psv (lcpRev T) v := by
        rw [getD_eq_getElem_alg _ _ (by rw [size_preprocM_psv]; exact hv_lt),
          getElem_preprocM_psv T hv_lt, psvRev_eq]
      have hnsv_u : (preprocM T).ret.nsv.getD u 0 = nsv (lcpRev T) u := by
        rw [getD_eq_getElem_alg _ _ (by rw [size_preprocM_nsv]; exact hu_lt),
          getElem_preprocM_nsv T hu_lt, nsvRev_eq]
      simp only [checkAdjM, TimeM.ret_bind, hpsv_v, hnsv_u, List.isChain_cons_cons]
      split_ifs with hbad
      · simp [hbad]
      · refine (ih fun w hw ↦ hlt w (List.mem_cons_of_mem _ hw)).trans ⟨fun h ↦ ⟨hbad, h⟩,
          fun h ↦ h.2⟩

private theorem time_checkAdjM_le (psv nsv : Array ℤ) (vs : List ℕ) :
    (checkAdjM psv nsv vs).time.time ≤ vs.length := by
  induction vs with
  | nil => simp [checkAdjM, ResourceCost.zero_time]
  | cons u rest ih =>
    cases rest with
    | nil => simp [checkAdjM, ResourceCost.zero_time]
    | cons v rest' =>
      simp only [checkAdjM, TimeM.time_bind, ResourceCost.add_time, time_tickTime,
        List.length_cons]
      simp only [List.length_cons] at ih
      split_ifs
      · simp [ResourceCost.zero_time]
      · omega

private theorem words_checkAdjM (psv nsv : Array ℤ) (vs : List ℕ) :
    (checkAdjM psv nsv vs).time.words = 0 := by
  induction vs with
  | nil => simp [checkAdjM, ResourceCost.zero_words]
  | cons u rest ih =>
    cases rest with
    | nil => simp [checkAdjM, ResourceCost.zero_words]
    | cons v rest' =>
      simp only [checkAdjM, TimeM.time_bind, ResourceCost.add_words, time_tickTime]
      split_ifs
      · simp [ResourceCost.zero_words]
      · simp [ih]

private def checkAllBucketsM (psv nsv : Array ℤ) (C : Array (List ℕ)) (c : ℕ) :
    TimeM ResourceCost Bool :=
  if hc : c < C.size then do
    tickTime 1
    let ok ← checkAdjM psv nsv (C[c]'hc)
    if ok then checkAllBucketsM psv nsv C (c + 1)
    else pure false
  else pure true
termination_by C.size - c

private theorem ret_checkAllBucketsM_iff {σ : ℕ} (T : List (Fin σ)) (C : Array (List ℕ))
    (c : ℕ) (hlt : ∀ k (hk : k < C.size), ∀ u ∈ C[k]'hk, u < T.length) :
    (checkAllBucketsM (preprocM T).ret.psv (preprocM T).ret.nsv C c).ret = true ↔
      ∀ k (hk : k < C.size), c ≤ k →
        (C[k]'hk).IsChain (fun u v ↦ ¬ psv (lcpRev T) v < nsv (lcpRev T) u) := by
  induction hd : C.size - c generalizing c with
  | zero =>
    rw [checkAllBucketsM, dite_eq_right (by omega)]
    simp only [TimeM.ret_pure, true_iff]
    intro k hk hck; omega
  | succ rem ih =>
    have hc : c < C.size := by omega
    rw [checkAllBucketsM, dite_eq_left hc]
    simp only [TimeM.ret_bind]
    have hchk := ret_checkAdjM_iff T (C[c]'hc) (hlt c hc)
    have hnext := ih (c + 1) (by omega)
    by_cases hok : (checkAdjM (preprocM T).ret.psv (preprocM T).ret.nsv (C[c]'hc)).ret = true
    · rw [ite_eq_left hok]
      refine hnext.trans ⟨?_, ?_⟩
      · intro hall k hk hck
        rcases eq_or_lt_of_le hck with rfl | hlt_k
        · exact hchk.mp hok
        · exact hall k hk (by omega)
      · intro hall k hk hck
        exact hall k hk (by omega)
    · rw [ite_eq_right hok]
      simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
      intro hall
      exact hok (hchk.mpr (hall c hc (le_refl c)))

private theorem suffix_bucketLen_sum (C : Array (List ℕ)) (c : ℕ) :
    ((C.toList.drop c).map List.length).sum ≤ totalBucketLen C := by
  dsimp only [totalBucketLen]
  conv_rhs => rw [← List.take_append_drop c C.toList]
  rw [List.map_append, List.sum_append]
  omega

private theorem time_checkAllBucketsM_le (psv nsv : Array ℤ) (C : Array (List ℕ)) (c : ℕ) :
    (checkAllBucketsM psv nsv C c).time.time ≤
      (C.size - c) + ((C.toList.drop c).map List.length).sum := by
  induction hd : C.size - c generalizing c with
  | zero =>
    rw [checkAllBucketsM, dite_eq_right (by omega)]
    simp [ResourceCost.zero_time]
  | succ rem ih =>
    have hc : c < C.size := by omega
    rw [checkAllBucketsM, dite_eq_left hc]
    simp only [TimeM.time_bind, ResourceCost.add_time, time_tickTime]
    have hdrop : C.toList.drop c = C[c]'hc :: C.toList.drop (c + 1) := by
      have hc' : c < C.toList.length := by simpa using hc
      simpa only [Array.getElem_toList] using List.drop_eq_getElem_cons hc'
    rw [hdrop, List.map_cons, List.sum_cons]
    have ht := time_checkAdjM_le psv nsv (C[c]'hc)
    split_ifs
    · have hrec := ih (c + 1) (by omega); omega
    · simp only [TimeM.time_pure, ResourceCost.zero_time]; omega

private theorem words_checkAllBucketsM (psv nsv : Array ℤ) (C : Array (List ℕ)) (c : ℕ) :
    (checkAllBucketsM psv nsv C c).time.words = 0 := by
  induction hd : C.size - c generalizing c with
  | zero =>
    rw [checkAllBucketsM, dite_eq_right (by omega)]
    simp [ResourceCost.zero_words]
  | succ rem ih =>
    have hc : c < C.size := by omega
    rw [checkAllBucketsM, dite_eq_left hc]
    simp only [TimeM.time_bind, ResourceCost.add_words, time_tickTime, words_checkAdjM]
    split_ifs
    · have hrec := ih (c + 1) (by omega); omega
    · simp [ResourceCost.zero_words]

/-- **Algorithm 3** (`\label{alg:cardinality}`, `main.tex:408–427`): given a suffixient set `xs`,
determines in `O(n)` time and `O(n)` words whether `xs.toFinset` has minimum cardinality among
all suffixient sets for `T`. -/
def algCardinalityM {σ : ℕ} (T : List (Fin σ)) (xs : List (Fin T.length)) :
    TimeM ResourceCost Bool := do
  let d ← preprocM T
  let C ← buildBucketsM d T.length xs
  checkAllBucketsM d.psv d.nsv C 0

/-- **Lemma 6 (correctness on suffixient inputs)** (`main.tex:392–394, 410`): for any valid text
`T` and duplicate-free list `xs` representing a suffixient set (`IsSuffixient T xs.toFinset`),
`(algCardinalityM T xs).ret = true ↔ IsMinSuffixient T xs.toFinset`. -/
theorem algCardinalityM_iff {σ : ℕ} {T : List (Fin σ)} (hT : IsValidText T)
    {xs : List (Fin T.length)} (hnd : xs.Nodup) (hS : IsSuffixient T xs.toFinset) :
    (algCardinalityM T xs).ret = true ↔ IsMinSuffixient T xs.toFinset := by
  simp only [algCardinalityM, TimeM.ret_bind]
  set d := (preprocM T).ret
  set C := (buildBucketsM d T.length xs).ret
  have hC_sz : C.size = σ := size_buildBucketsM d T.length xs
  rw [ret_checkAllBucketsM_iff T C 0 (fun k hk ↦
      (buildBucketsM_bucket_spec hT xs (by omega)).2.1),
    lem_def_smallest_suffixient hT hS]
  -- Relate the raw bucket lists `B_c` (of `bwtPos` values) to `C[c]` via `slpr`.
  set A := xs.map fun x ↦ d.rank.getD (if x.val = 0 then 0 else T.length - x.val) 0
  have hA_eq : A = xs.map fun x ↦ (bwtPos T x).val := by
    refine List.map_congr_left fun x _ ↦ ?_
    rw [preprocM_rank]; exact getD_rankArray_saRev T x
  have hA_lt : ∀ b ∈ A, b < T.length := by
    rw [hA_eq]; intro b hb; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb; exact (bwtPos T x).isLt
  have hA_nd : A.Nodup := by
    rw [hA_eq]
    refine hnd.map fun x y hxy ↦ ?_
    have := textPos_bwtPos T x
    have := textPos_bwtPos T y
    have hfin : bwtPos T x = bwtPos T y := Fin.ext hxy
    rw [← textPos_bwtPos T x, ← textPos_bwtPos T y, hfin]
  set B := (countingSortM A id T.length).ret
  have hB_perm : B.Perm A := countingSortM_perm hA_lt
  have hB_nd : B.Nodup := hB_perm.nodup_iff.mpr hA_nd
  have hB_lt : ∀ b ∈ B, b < T.length := fun b hb ↦ hA_lt b (hB_perm.mem_iff.mp hb)
  set key : ℕ → ℕ := fun b ↦ if hb : b < d.bwt.size then (d.bwt[b]'hb).val else 0
  have hkey_eq : ∀ b (hb : b < T.length),
      key b = ((bwtRev T)[b]'(by rw [length_bwtRev]; exact hb)).val := by
    intro b hb
    have hb' : b < d.bwt.size := by rw [size_preprocM_bwt]; exact hb
    simp only [key, hb', ↓reduceDIte]
    exact congrArg Fin.val (getElem_preprocM_bwt T hb)
  have hC_eq : ∀ c (hc : c < σ),
      C[c]'(by rw [hC_sz]; exact hc) =
        (B.filter (fun b ↦ key b == c)).map (fun b ↦ slpr T b) := by
    intro c hc
    have h1 : C[c]'(by rw [hC_sz]; exact hc) =
        (B.filter (fun b ↦ key b == c)).map (fun b ↦ d.slpr.getD b 0) := by
      simp only [C, buildBucketsM, TimeM.ret_bind, TimeM.ret_pure, Array.getElem_map]
      rw [getElem_bucketGroupM B key σ hc]
    rw [h1]
    refine List.map_congr_left fun b hb ↦ ?_
    have hb_lt := hB_lt b (List.mem_filter.mp hb).1
    rw [getD_eq_getElem_alg _ _ (by rw [size_preprocM_slpr]; exact hb_lt)]
    exact getElem_preprocM_slpr T hb_lt
  have hchain_iff_pw : ∀ c (hc : c < σ),
      (C[c]'(by rw [hC_sz]; exact hc)).IsChain (fun u v ↦ ¬ psv (lcpRev T) v < nsv (lcpRev T) u) ↔
        (B.filter (fun b ↦ key b == c)).Pairwise
          (fun b₁ b₂ ↦ Disjoint (boxRev T (slpr T b₁)) (boxRev T (slpr T b₂))) := by
    intro c hc
    have hspec := buildBucketsM_bucket_spec hT xs hc
    rw [← pairwise_disjoint_box_iff_adj (lcpRev T) (C[c]'(by rw [hC_sz]; exact hc)) hspec.1
      (fun u hu ↦ by rw [length_lcpRev]; exact hspec.2.1 u hu), hC_eq c hc, List.pairwise_map]
    simp only [boxRev_eq]
  constructor
  · intro hall x hxS y hyS hxy
    have hx := List.mem_toFinset.mp hxS
    have hy := List.mem_toFinset.mp hyS
    by_cases hch : (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) =
        (bwtRev T)[(bwtPos T y).val]'(by rw [length_bwtRev]; exact (bwtPos T y).isLt)
    · right
      set c := ((bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt)).val
      have hc : c < σ :=
        ((bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt)).isLt
      have hpw := (hchain_iff_pw c hc).mp (hall c (by rw [hC_sz]; exact hc) (Nat.zero_le _))
      have hbx_mem : (bwtPos T x).val ∈ B.filter (fun b ↦ key b == c) := by
        refine List.mem_filter.mpr ⟨hB_perm.mem_iff.mpr (by
          rw [hA_eq]; exact List.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
        rw [beq_iff_eq, hkey_eq _ (bwtPos T x).isLt]
      have hby_mem : (bwtPos T y).val ∈ B.filter (fun b ↦ key b == c) := by
        refine List.mem_filter.mpr ⟨hB_perm.mem_iff.mpr (by
          rw [hA_eq]; exact List.mem_map.mpr ⟨y, hy, rfl⟩), ?_⟩
        rw [beq_iff_eq, hkey_eq _ (bwtPos T y).isLt, ← hch]
      have hbne : (bwtPos T x).val ≠ (bwtPos T y).val := fun h ↦
        hxy (by rw [← textPos_bwtPos T x, ← textPos_bwtPos T y, Fin.ext h])
      have hpw_symm : ∀ {l : List ℕ} {R : ℕ → ℕ → Prop}, l.Pairwise R →
          (∀ a b, R a b → R b a) → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
        intro l R hR hsymm
        induction l with
        | nil => intro _ ha; cases ha
        | cons u t iht =>
          rw [List.pairwise_cons] at hR
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | hat <;>
            rcases List.mem_cons.mp hb with rfl | hbt
          · exact absurd rfl hab
          · exact hR.1 b hbt
          · exact hsymm _ _ (hR.1 a hat)
          · exact iht hR.2 a hat b hbt hab
      exact hpw_symm hpw (fun _ _ h ↦ h.symm) _ hbx_mem _ hby_mem hbne
    · exact Or.inl hch
  · intro hpair c hc _
    have hc' : c < σ := by rwa [hC_sz] at hc
    rw [hchain_iff_pw c hc']
    have hnd_c : (B.filter (fun b ↦ key b == c)).Nodup := hB_nd.filter _
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    set b₁ := (B.filter (fun b ↦ key b == c))[p]'hp
    set b₂ := (B.filter (fun b ↦ key b == c))[q]'hq
    have hb₁_mem : b₁ ∈ B.filter (fun b ↦ key b == c) := List.getElem_mem hp
    have hb₂_mem : b₂ ∈ B.filter (fun b ↦ key b == c) := List.getElem_mem hq
    have hb₁₂_ne : b₁ ≠ b₂ := fun heq ↦ by
      have hinj := (List.nodup_iff_injective_getElem.mp hnd_c) (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) heq
      have : p = q := congrArg Fin.val hinj
      omega
    have hb₁_A : b₁ ∈ A := hB_perm.mem_iff.mp (List.mem_filter.mp hb₁_mem).1
    have hb₂_A : b₂ ∈ A := hB_perm.mem_iff.mp (List.mem_filter.mp hb₂_mem).1
    rw [hA_eq, List.mem_map] at hb₁_A hb₂_A
    obtain ⟨x, hx, hbx⟩ := hb₁_A
    obtain ⟨y, hy, hby⟩ := hb₂_A
    have hxy : x ≠ y := fun h ↦ hb₁₂_ne (by rw [← hbx, ← hby, h])
    have hch_eq : (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) =
        (bwtRev T)[(bwtPos T y).val]'(by rw [length_bwtRev]; exact (bwtPos T y).isLt) := by
      have h1 := beq_iff_eq.mp (List.mem_filter.mp hb₁_mem).2
      have h2 := beq_iff_eq.mp (List.mem_filter.mp hb₂_mem).2
      rw [← hbx, hkey_eq _ (bwtPos T x).isLt] at h1
      rw [← hby, hkey_eq _ (bwtPos T y).isLt] at h2
      exact Fin.ext (h1.trans h2.symm)
    rcases hpair x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy with hne | hdisj
    · exact absurd hch_eq hne
    · simpa only [hbx, hby] using hdisj

/-- On the empty input list `[]`, Algorithm 3 vacuously checks zero adjacent bucket pairs and
returns `true` (regardless of whether `∅` is suffixient). -/
theorem algCardinalityM_nil {σ : ℕ} (T : List (Fin σ)) :
    (algCardinalityM T ([] : List (Fin T.length))).ret = true := by
  simp only [algCardinalityM, TimeM.ret_bind]
  set C := (buildBucketsM (preprocM T).ret T.length []).ret
  have hC_nil : ∀ k (hk : k < C.size), C[k]'hk = [] := by
    intro k hk
    have hk' : k < σ := by rwa [size_buildBucketsM] at hk
    have hcs : (countingSortM ([] : List ℕ) id T.length).ret = [] := by
      have h := countingSortM_length_le ([] : List ℕ) id T.length
      exact List.eq_nil_of_length_eq_zero (by simpa using h)
    simp only [C, buildBucketsM, TimeM.ret_bind, TimeM.ret_pure, List.map_nil, hcs,
      Array.getElem_map]
    rw [getElem_bucketGroupM [] _ σ hk']
    rfl
  suffices h : ∀ rem c, C.size - c = rem →
      (checkAllBucketsM (preprocM T).ret.psv (preprocM T).ret.nsv C c).ret = true from
    h C.size 0 (Nat.sub_zero _)
  intro rem
  induction rem with
  | zero =>
    intro c hc
    rw [checkAllBucketsM, dite_eq_right (by omega)]; rfl
  | succ rem ih =>
    intro c hc
    have hclt : c < C.size := by omega
    rw [checkAllBucketsM, dite_eq_left hclt]
    simp only [TimeM.ret_bind, hC_nil c hclt, checkAdjM, TimeM.ret_pure, ↓reduceIte]
    exact ih (c + 1) (by omega)

/-- **Lemma 6 (linear time)** (`main.tex:392–394`): under `EffectiveAlphabet T` and `xs.Nodup`,
Algorithm 3 runs in `O(n)` time (`≤ 165 * T.length + 20`). -/
theorem time_algCardinalityM_le {σ : ℕ} {T : List (Fin σ)} (heff : EffectiveAlphabet T)
    {xs : List (Fin T.length)} (hnd : xs.Nodup) :
    (algCardinalityM T xs).time.time ≤ 165 * T.length + 20 := by
  simp only [algCardinalityM, TimeM.time_bind, ResourceCost.add_time]
  have h1 := time_preprocM_le T
  have h2 := time_buildBucketsM_le (preprocM T).ret T.length xs
  have h3 := time_checkAllBucketsM_le (preprocM T).ret.psv (preprocM T).ret.nsv
    (buildBucketsM (preprocM T).ret T.length xs).ret 0
  have h4 := suffix_bucketLen_sum (buildBucketsM (preprocM T).ret T.length xs).ret 0
  have h5 := totalBucketLen_buildBucketsM_le (preprocM T).ret T.length xs
  have hsz := size_buildBucketsM (preprocM T).ret T.length xs
  have hσ := effectiveAlphabet_le_length heff
  have hxs : xs.length ≤ T.length := by
    have h := hnd.length_le_card; simpa only [Fintype.card_fin] using h
  omega

/-- **Lemma 6 (linear space)** (`main.tex:392–394`): under `EffectiveAlphabet T` and `xs.Nodup`,
Algorithm 3 uses `O(n)` words of space (`≤ 119 * T.length + 20`). -/
theorem words_algCardinalityM_le {σ : ℕ} {T : List (Fin σ)} (heff : EffectiveAlphabet T)
    {xs : List (Fin T.length)} (hnd : xs.Nodup) :
    (algCardinalityM T xs).time.words ≤ 119 * T.length + 20 := by
  simp only [algCardinalityM, TimeM.time_bind, ResourceCost.add_words, words_checkAllBucketsM,
    Nat.add_zero]
  have h1 := words_preprocM_le T
  have h2 := words_buildBucketsM_le (preprocM T).ret T.length xs
  have hσ := effectiveAlphabet_le_length heff
  have hxs : xs.length ≤ T.length := by
    have h := hnd.length_le_card; simpa only [Fintype.card_fin] using h
  omega

/-- **Complete Problem 2 Solver** (composing Algorithm 2 and Algorithm 3): tests whether an
*arbitrary* set `xs` (not assumed suffixient beforehand) is a minimum-cardinality suffixient set
for `T` in `O(n)` time and `O(n)` words. -/
def algMinSufficiencyM {σ : ℕ} (T : List (Fin σ)) (xs : List (Fin T.length)) :
    TimeM ResourceCost Bool := do
  let okSuf ← algLinearM T xs
  if okSuf then algCardinalityM T xs
  else pure false

/-- **Correctness of `algMinSufficiencyM` for Problem 2** (`main.tex:125–128, 392–394`):
for any valid text `T` and duplicate-free list `xs` (with no suffixientness precondition),
`(algMinSufficiencyM T xs).ret = true ↔ IsMinSuffixient T xs.toFinset`. -/
theorem algMinSufficiencyM_iff {σ : ℕ} {T : List (Fin σ)} (hT : IsValidText T)
    {xs : List (Fin T.length)} (hnd : xs.Nodup) :
    (algMinSufficiencyM T xs).ret = true ↔ IsMinSuffixient T xs.toFinset := by
  simp only [algMinSufficiencyM, TimeM.ret_bind]
  by_cases hsuf : (algLinearM T xs).ret = true
  · rw [ite_eq_left hsuf]
    exact algCardinalityM_iff hT hnd ((algLinearM_iff hT xs).mp hsuf)
  · rw [ite_eq_right hsuf]
    simp only [TimeM.ret_pure, Bool.false_eq_true, false_iff]
    intro hmin
    exact hsuf ((algLinearM_iff hT xs).mpr ((isMinSuffixient_iff T xs.toFinset).mp hmin).1)

/-- Linear time bound for `algMinSufficiencyM`: `O(n)` under `EffectiveAlphabet T` and
`xs.Nodup`. -/
theorem time_algMinSufficiencyM_le {σ : ℕ} {T : List (Fin σ)} (heff : EffectiveAlphabet T)
    {xs : List (Fin T.length)} (hnd : xs.Nodup) :
    (algMinSufficiencyM T xs).time.time ≤ 332 * T.length + 40 := by
  simp only [algMinSufficiencyM, TimeM.time_bind, ResourceCost.add_time]
  have h1 := time_algLinearM_le heff hnd
  have h2 := time_algCardinalityM_le heff hnd
  split_ifs
  · omega
  · simp only [TimeM.time_pure, ResourceCost.zero_time]; omega

/-- Linear space bound for `algMinSufficiencyM`: `O(n)` words under `EffectiveAlphabet T` and
`xs.Nodup`. -/
theorem words_algMinSufficiencyM_le {σ : ℕ} {T : List (Fin σ)} (heff : EffectiveAlphabet T)
    {xs : List (Fin T.length)} (hnd : xs.Nodup) :
    (algMinSufficiencyM T xs).time.words ≤ 238 * T.length + 40 := by
  simp only [algMinSufficiencyM, TimeM.time_bind, ResourceCost.add_words]
  have h1 := words_algLinearM_le heff hnd
  have h2 := words_algCardinalityM_le heff hnd
  split_ifs
  · omega
  · simp only [TimeM.time_pure, ResourceCost.zero_words]; omega

/-- Every `S : Finset (Fin T.length)` admits a duplicate-free list representation
`xs : List (Fin T.length)` with `xs.Nodup` and `xs.toFinset = S`. -/
theorem exists_nodup_repr {n : ℕ} (S : Finset (Fin n)) :
    ∃ xs : List (Fin n), xs.Nodup ∧ xs.toFinset = S := by
  refine ⟨(List.finRange n).filter (· ∈ S), (List.nodup_finRange n).filter _, ?_⟩
  ext x
  simp

end Papers.arxiv_2506_08225
