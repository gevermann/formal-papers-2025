module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Henrich Due, Martin Elsman, Troels
   Henriksen, "Towards Efficient Hash Maps in Functional Array Languages", arXiv:2508.11443,
   https://arxiv.org/abs/2508.11443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Zip

/-!
# Data-Parallel Vocabulary for Two-Level Hash Maps (`arXiv:2508.11443`, Section 2.1)

Formalizes the data-parallel array vocabulary of Figure 1 (`fig:vocabulary`, `main.tex:242-339`)
of Due, Elsman, and Henriksen (*Towards Efficient Hash Maps in Functional Array Languages*,
`arXiv:2508.11443`), together with the flattening, rank-compression, scatter, and permutation
invariance identities used in Sections 2.2--2.5.

## Main definitions

* `Papers.arxiv_2508_11443.presum`: exclusive prefix sum built directly on `TauCeti.prefixSum`.
* `Papers.arxiv_2508_11443.hist`: additive histogram over `n` zero-initialized bins.
* `Papers.arxiv_2508_11443.groupby`: grouping of elements into `m` buckets by bucket indices.
* `Papers.arxiv_2508_11443.dpSort`: stable sort of `(ℕ × α)` pairs by key, discarding keys.
* `Papers.arxiv_2508_11443.repiota`: replicated iota (`repiota [2, 3, 1] = [0, 0, 1, 1, 1, 2]`).
* `Papers.arxiv_2508_11443.segor`: segmented logical-OR reduction over a flat boolean array.
* `Papers.arxiv_2508_11443.scatter`: functional array scatter.

## Main results

* `Papers.arxiv_2508_11443.presum_getElem_eq_take_sum`: exclusive prefix sum equals sum of prefix.
* `Papers.arxiv_2508_11443.presum_indicator_filter_getElem`: exclusive prefix sum of a boolean
  mask maps every kept index `j` to its exact compressed position inside `filter`.
* `Papers.arxiv_2508_11443.dpSort_zip_eq_flatten_groupby`: stable sorting by bucket index equals
  flattening `groupby` (justifying Section 2.4).
* `Papers.arxiv_2508_11443.hist_count_eq_of_perm`: permutation invariance of unit histograms
  (justifying Section 2.5).
* `Papers.arxiv_2508_11443.repiota_getElem_segment`: exact segment index lookup for `repiota`.
* `Papers.arxiv_2508_11443.scatter_getElem_of_nodup`: exact write specification for `scatter` on
  duplicate-free in-bounds index arrays.

## Formalization notes

* `segor` is typed `[m]Int → [n]Bool → [n]Bool` in `fig:vocabulary` (`main.tex:261`), whereas
  `segcollisions` (`main.tex:509`) and `segresult` (`main.tex:537`) consume a per-segment boolean
  array `[m]Bool`; we formalize `segor` with the segmented-reduction signature `List ℕ → List Bool →
  List Bool` matching its actual usage and prose description (`main.tex:518`).
-/

public section

namespace Papers.arxiv_2508_11443

/-! ### Prefix sums (`presum`) -/

/-- Exclusive prefix sum (`presum` in `fig:vocabulary`, `main.tex:258`), defined directly via
`TauCeti.prefixSum`: entry `i` is the sum of all entries strictly before index `i`. -/
def presum (xs : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin xs.length ↦ TauCeti.prefixSum i.val (fun j : Fin xs.length ↦ xs[j])

@[simp]
theorem presum_length (xs : List ℕ) : (presum xs).length = xs.length := by
  simp [presum]

/-- Entry `i` of `presum xs` equals `TauCeti.prefixSum i` on the underlying `Fin`-indexed vector. -/
theorem presum_getElem (xs : List ℕ) (i : ℕ) (hi : i < (presum xs).length) :
    (presum xs)[i] =
      TauCeti.prefixSum i (fun j : Fin xs.length ↦ xs[j]) := by
  simp [presum]

/-- Entry `i` of `presum xs` equals `(xs.take i).sum`. -/
theorem presum_getElem_eq_take_sum (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (presum xs)[i]'(by simpa using hi) = (xs.take i).sum := by
  rw [presum_getElem, TauCeti.prefixSum_eq_sum_castLE hi.le]
  have htake : xs.take i = List.ofFn (fun j : Fin i ↦ xs[Fin.castLE hi.le j]) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hi.le]
    · intro k hk₁ hk₂
      simp
  conv_rhs => rw [htake]
  rw [List.sum_ofFn]

@[simp]
theorem presum_getElem_zero (xs : List ℕ) (h0 : 0 < xs.length) :
    (presum xs)[0]'(by simpa using h0) = 0 := by
  rw [presum_getElem_eq_take_sum xs 0 h0]
  simp

/-- Exclusive prefix sum recurrence: `(presum xs)[i + 1] = (presum xs)[i] + xs[i]`. -/
theorem presum_getElem_succ (xs : List ℕ) {i : ℕ} (hi : i + 1 < xs.length) :
    (presum xs)[i + 1]'(by simpa using hi) =
      (presum xs)[i]'(by simpa using Nat.lt_of_succ_lt hi) + xs[i]'(Nat.lt_of_succ_lt hi) := by
  rw [presum_getElem, presum_getElem, TauCeti.prefixSum_succ (Nat.lt_of_succ_lt hi)]
  rfl

/-- Monotonicity of `presum` for `i ≤ j`. -/
theorem presum_getElem_mono (xs : List ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < xs.length) :
    (presum xs)[i]'(by simpa using hij.trans_lt hj) ≤ (presum xs)[j]'(by simpa using hj) := by
  rw [presum_getElem, presum_getElem]
  exact TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hij

/-- Disjointness of consecutive prefix-sum intervals: for `i < j`,
`(presum xs)[i] + xs[i] ≤ (presum xs)[j]`. -/
theorem presum_getElem_add_le_of_lt (xs : List ℕ) {i j : ℕ} (hij : i < j) (hj : j < xs.length) :
    (presum xs)[i]'(by simpa using hij.trans hj) + xs[i]'(hij.trans hj) ≤
      (presum xs)[j]'(by simpa using hj) := by
  rw [← presum_getElem_succ xs (Nat.succ_le_of_lt hij |>.trans_lt hj)]
  exact presum_getElem_mono xs (Nat.succ_le_of_lt hij) hj

/-- Every segment `[presum[i], presum[i] + xs[i])` fits within `xs.sum`. -/
theorem presum_getElem_add_le_sum (xs : List ℕ) {i : ℕ} (hi : i < xs.length) :
    (presum xs)[i]'(by simpa using hi) + xs[i] ≤ xs.sum := by
  rw [presum_getElem]
  have hsucc : TauCeti.prefixSum i (fun j : Fin xs.length ↦ xs[j]) + xs[i] =
      TauCeti.prefixSum (i + 1) (fun j : Fin xs.length ↦ xs[j]) :=
    (TauCeti.prefixSum_succ hi (fun j : Fin xs.length ↦ xs[j])).symm
  rw [hsucc]
  have hle : TauCeti.prefixSum (i + 1) (fun j : Fin xs.length ↦ xs[j]) ≤
      TauCeti.prefixSum xs.length (fun j : Fin xs.length ↦ xs[j]) :=
    TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) hi
  rw [TauCeti.prefixSum_of_le le_rfl] at hle
  have hsum : (∑ j : Fin xs.length, xs[j]) = xs.sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rwa [hsum] at hle

/-- Helper: counting elements satisfying `p` in a prefix equals the sum of indicator values. -/
private theorem filter_length_take_eq_sum_indicator {α : Type*} (p : α → Bool) (xs : List α)
    (i : ℕ) :
    ((xs.take i).filter p).length =
      ((xs.map fun x ↦ if p x then 1 else 0).take i).sum := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.filter_cons, List.map_cons, List.sum_cons]
      cases hpx : p x <;> simp [ih, Nat.add_comm]

/-- Helper: if `p xs[j] = true`, the compressed position of `xs[j]` in `xs.filter p` is
`((xs.take j).filter p).length`. -/
private theorem filter_getElem_of_take_length {α : Type*} (p : α → Bool) (xs : List α)
    {j : ℕ} (hj : j < xs.length) (hp : p xs[j] = true) :
    ∃ hr : ((xs.take j).filter p).length < (xs.filter p).length,
      (xs.filter p)[((xs.take j).filter p).length]'hr = xs[j] := by
  induction xs generalizing j with
  | nil => cases hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hp
      refine ⟨by simp [hp], ?_⟩
      simp [hp]
    | succ j =>
      simp only [List.getElem_cons_succ] at hp
      obtain ⟨hr, hget⟩ := ih (Nat.lt_of_succ_lt_succ hj) hp
      cases hpx : p x with
      | false =>
        refine ⟨by simpa [List.take_succ_cons, List.filter_cons, hpx] using hr, ?_⟩
        simpa [List.take_succ_cons, List.filter_cons, hpx] using hget
      | true =>
        refine ⟨by simpa [List.take_succ_cons, List.filter_cons, hpx] using Nat.succ_lt_succ hr, ?_⟩
        simpa [List.take_succ_cons, List.filter_cons, hpx] using hget

/-- Rank-compression theorem for `presum` over a boolean indicator mask (used in Sortless
`segmake_2` at `main.tex:610-614` and `segmake'_2` at `main.tex:640-642`): if `p xs[j] = true`,
then `r = (presum (xs.map (fun x ↦ if p x then 1 else 0)))[j]` is strictly less than
`(xs.filter p).length` and `(xs.filter p)[r] = xs[j]`. -/
theorem presum_indicator_filter_getElem {α : Type*} (p : α → Bool) (xs : List α)
    {j : ℕ} (hj : j < xs.length) (hp : p xs[j] = true) :
    let r := (presum (xs.map fun x ↦ if p x then 1 else 0))[j]'(by simp [hj])
    ∃ hr : r < (xs.filter p).length, (xs.filter p)[r]'hr = xs[j] := by
  intro r
  have hr_eq : r = ((xs.take j).filter p).length := by
    dsimp only [r]
    rw [presum_getElem_eq_take_sum _ j (by simp [hj]), filter_length_take_eq_sum_indicator]
  obtain ⟨hr, hget⟩ := filter_getElem_of_take_length p xs hj hp
  exact ⟨hr_eq ▸ hr, by simp [hr_eq, hget]⟩

/-! ### Histograms (`hist`) -/

/-- Additive histogram (`hist` in `fig:vocabulary`, `main.tex:268, 330-333`): allocates `n`
zero-initialized bins and sums `vs[k]` into bin `is[k]`. -/
def hist (n : ℕ) (is vs : List ℕ) : List ℕ :=
  (List.range n).map fun j ↦ (((is.zip vs).filter fun p ↦ p.1 == j).map Prod.snd).sum

@[simp]
theorem hist_length (n : ℕ) (is vs : List ℕ) : (hist n is vs).length = n := by
  simp [hist]

theorem hist_getElem (n : ℕ) (is vs : List ℕ) {j : ℕ} (hj : j < n) :
    (hist n is vs)[j]'(by simpa using hj) =
      (((is.zip vs).filter fun p ↦ p.1 == j).map Prod.snd).sum := by
  simp [hist]

/-- Unit-weight histogram `hist n is (List.replicate is.length 1)` counts occurrences of each bin
index `j < n` in `is`. -/
theorem hist_rep_one_getElem (n : ℕ) (is : List ℕ) {j : ℕ} (hj : j < n) :
    (hist n is (List.replicate is.length 1))[j]'(by simpa using hj) = is.count j := by
  rw [hist_getElem n _ _ hj]
  have h1 : ∀ l : List ℕ,
      (((l.zip (List.replicate l.length 1)).filter fun p ↦ p.1 == j).map Prod.snd).sum =
        l.count j := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.filter_cons,
        List.count_cons]
      by_cases hxj : x = j
      · subst hxj
        simp [ih, Nat.add_comm]
      · simp [hxj, ih]
  exact h1 is

/-- Permutation invariance of unit-weight histograms (key to Section 2.5 sortless equivalence). -/
theorem hist_count_eq_of_perm (n : ℕ) {is₁ is₂ : List ℕ} (hperm : is₁.Perm is₂) :
    hist n is₁ (List.replicate is₁.length 1) = hist n is₂ (List.replicate is₂.length 1) := by
  apply List.ext_getElem (by simp)
  intro j hj₁ hj₂
  simp only [hist_length] at hj₁
  rw [hist_rep_one_getElem n is₁ hj₁, hist_rep_one_getElem n is₂ hj₁, hperm.count_eq]

private theorem sum_range_count_cons (x : ℕ) (xs : List ℕ) (k : ℕ) :
    ((List.range k).map (fun j ↦ (x :: xs).count j)).sum =
      ((List.range k).map (fun j ↦ xs.count j)).sum + (if x < k then 1 else 0) := by
  induction k with
  | zero => simp
  | succ k ihk =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append, ihk]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.count_cons]
    by_cases hxk : x = k
    · subst hxk
      simp only [beq_self_eq_true, ↓reduceIte, lt_self_iff_false, Nat.lt_succ_self]
      omega
    · have hne : (x == k) = false := beq_false_of_ne hxk
      have hlt_iff : x < k + 1 ↔ x < k := by omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, add_zero, hlt_iff]
      omega

private theorem sum_range_count_eq_length (m : ℕ) (is : List ℕ) (hm : ∀ x ∈ is, x < m) :
    ((List.range m).map (fun j ↦ is.count j)).sum = is.length := by
  induction is with
  | nil =>
    simp only [List.count_nil, List.length_nil]
    induction m with
    | zero => simp
    | succ m _ => simp [List.range_succ]
  | cons x xs ih =>
    have hx : x < m := hm x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y < m := fun y hy ↦ hm y (List.mem_cons_of_mem x hy)
    rw [sum_range_count_cons, ite_eq_left hx, ih hxs, List.length_cons]

/-- Total count across all `n` histogram bins equals `is.length` when every index is `< n`. -/
theorem sum_hist_rep_one (n : ℕ) (is : List ℕ) (hbound : ∀ x ∈ is, x < n) :
    (hist n is (List.replicate is.length 1)).sum = is.length := by
  have heq : hist n is (List.replicate is.length 1) = (List.range n).map (fun j ↦ is.count j) := by
    apply List.ext_getElem (by simp)
    intro j hj₁ hj₂
    simp only [hist_length] at hj₁
    rw [hist_rep_one_getElem n is hj₁, List.getElem_map, List.getElem_range]
  rw [heq]
  exact sum_range_count_eq_length n is hbound

/-! ### Grouping (`groupby`) and stable sorting (`dpSort`) -/

/-- Group elements of `ks` into `m` buckets indexed by `hs` (`groupby` in `fig:vocabulary`,
`main.tex:265, 318-320`). -/
def groupby {α : Type*} (m : ℕ) (hs : List ℕ) (ks : List α) : List (List α) :=
  (List.range m).map fun j ↦ ((hs.zip ks).filter fun p ↦ p.1 == j).map Prod.snd

@[simp]
theorem groupby_length {α : Type*} (m : ℕ) (hs : List ℕ) (ks : List α) :
    (groupby m hs ks).length = m := by
  simp [groupby]

theorem groupby_getElem {α : Type*} (m : ℕ) (hs : List ℕ) (ks : List α) {j : ℕ} (hj : j < m) :
    (groupby m hs ks)[j]'(by simpa using hj) =
      ((hs.zip ks).filter fun p ↦ p.1 == j).map Prod.snd := by
  simp [groupby]

/-- The lengths of the buckets produced by `groupby m hs ks` equal `hist m hs (rep n 1)`. -/
theorem groupby_map_length_eq_hist {α : Type*} (m : ℕ) (hs : List ℕ) (ks : List α)
    (hlen : hs.length = ks.length) :
    (groupby m hs ks).map List.length = hist m hs (List.replicate ks.length 1) := by
  have haux : ∀ (j : ℕ) (l₁ : List ℕ) (l₂ : List α), l₁.length = l₂.length →
      ((l₁.zip l₂).filter fun p ↦ p.1 == j).length = l₁.count j := by
    intro j l₁
    induction l₁ with
    | nil =>
      intro l₂ hl
      cases l₂ <;> simp_all
    | cons h t ih =>
      intro l₂ hl
      cases l₂ with
      | nil => simp at hl
      | cons k ks' =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        simp only [List.zip_cons_cons, List.filter_cons, List.count_cons]
        by_cases hhj : h = j
        · subst hhj
          simp [ih ks' hl]
        · simp [hhj, ih ks' hl]
  apply List.ext_getElem (by simp)
  intro j hj₁ hj₂
  have hjm : j < m := by simpa using hj₁
  rw [List.getElem_map, groupby_getElem m hs ks hjm]
  simp only [← hlen, hist_rep_one_getElem m hs hjm, List.length_map]
  exact haux j hs ks hlen

/-- Membership characterization for a bucket of `groupby`. -/
theorem mem_groupby_getElem {α : Type*} (m : ℕ) (hs : List ℕ) (ks : List α)
    (hlen : hs.length = ks.length) {j : ℕ} (hj : j < m) {k : α} :
    k ∈ (groupby m hs ks)[j]'(by simpa using hj) ↔
      ∃ (i : ℕ) (hi : i < ks.length), hs[i]'(hlen ▸ hi) = j ∧ ks[i]'hi = k := by
  rw [groupby_getElem m hs ks hj, List.mem_map]
  constructor
  · rintro ⟨⟨h, x⟩, hmem, rfl⟩
    rw [List.mem_filter] at hmem
    rcases hmem with ⟨hzip, heq⟩
    rw [List.mem_iff_getElem] at hzip
    obtain ⟨i, hi, hget⟩ := hzip
    have hi_k : i < ks.length := by simpa [hlen] using hi
    refine ⟨i, hi_k, ?_, ?_⟩
    · have h1 : hs[i]'(hlen ▸ hi_k) = h := by
        simpa [List.getElem_zip] using congrArg Prod.fst hget
      rw [h1]
      exact beq_iff_eq.mp heq
    · simpa [List.getElem_zip] using congrArg Prod.snd hget
  · rintro ⟨i, hi, hhi, hki⟩
    refine ⟨(j, k), List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hlen, hi], by simp [List.getElem_zip, hhi, hki]⟩

private theorem map_snd_zip_sublist {α β : Type*} (xs : List α) (ys : List β) :
    ((xs.zip ys).map Prod.snd).Sublist ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simpa [List.zip_cons_cons] using (ih ys).cons_cons y

/-- Every bucket produced by `groupby` is a sublist of `ks`. -/
theorem groupby_getElem_sublist {α : Type*} (m : ℕ) (hs : List ℕ) (ks : List α)
    {j : ℕ} (hj : j < m) :
    ((groupby m hs ks)[j]'(by simpa using hj)).Sublist ks := by
  rw [groupby_getElem m hs ks hj]
  have h1 : (((hs.zip ks).filter fun p ↦ p.1 == j).map Prod.snd).Sublist
      ((hs.zip ks).map Prod.snd) :=
    (List.filter_sublist).map Prod.snd
  exact h1.trans (map_snd_zip_sublist hs ks)

/-- Stable sort of `(ℕ × α)` pairs by their first component, discarding keys (`sort` in
`fig:vocabulary`, `main.tex:264, 315-316, 457-458`). -/
def dpSort {α : Type*} (xs : List (ℕ × α)) : List α :=
  (xs.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))).map Prod.snd

/-- Equation lemma for `dpSort`. -/
theorem dpSort_eq_map_mergeSort {α : Type*} (xs : List (ℕ × α)) :
    dpSort xs = (xs.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))).map Prod.snd := by
  rfl

@[simp]
theorem dpSort_length {α : Type*} (xs : List (ℕ × α)) : (dpSort xs).length = xs.length := by
  simp [dpSort]

/-- A list of `(ℕ × α)` pairs sorted by `.1` with all keys `< m` decomposes into the
concatenation of its per-key filtered buckets `0, ..., m - 1`. -/
theorem sorted_eq_flatten_filter {α : Type*} (m : ℕ) (L : List (ℕ × α))
    (hsorted : L.Pairwise (fun a b ↦ a.1 ≤ b.1)) (hbound : ∀ p ∈ L, p.1 < m) :
    L = ((List.range m).map fun j ↦ L.filter fun p ↦ p.1 == j).flatten := by
  induction m generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons p ps => exact absurd (hbound p List.mem_cons_self) (Nat.not_lt_zero _)
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hsplit : L = L.filter (fun p ↦ decide (p.1 < m)) ++ L.filter (fun p ↦ p.1 == m) := by
      induction L with
      | nil => simp
      | cons p ps ihL =>
        have hp : p.1 < m + 1 := hbound p List.mem_cons_self
        have hps_bound : ∀ q ∈ ps, q.1 < m + 1 := fun q hq ↦ hbound q (List.mem_cons_of_mem p hq)
        have hps_sorted : ps.Pairwise (fun a b ↦ a.1 ≤ b.1) := (List.pairwise_cons.mp hsorted).2
        have hhead_le : ∀ q ∈ ps, p.1 ≤ q.1 := (List.pairwise_cons.mp hsorted).1
        by_cases hpm : p.1 < m
        · have hne : (p.1 == m) = false := beq_false_of_ne (Nat.ne_of_lt hpm)
          simp only [List.filter_cons, decide_eq_true hpm, hne, Bool.false_eq_true, ↓reduceIte,
            List.cons_append]
          exact congrArg (p :: ·) (ihL hps_sorted hps_bound)
        · have hpeq : p.1 = m := by omega
          have hall_eq : ∀ q ∈ ps, q.1 = m := fun q hq ↦ by
            have h1 := hhead_le q hq
            have h2 := hps_bound q hq
            omega
          have hlt_empty : ps.filter (fun q ↦ decide (q.1 < m)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro q hq
            simp [hall_eq q hq]
          have heq_all : ps.filter (fun q ↦ q.1 == m) = ps := by
            rw [List.filter_eq_self]
            intro q hq
            simp [hall_eq q hq]
          simp [hpeq, hlt_empty, heq_all]
    have hlt_sorted : (L.filter fun p ↦ decide (p.1 < m)).Pairwise (fun a b ↦ a.1 ≤ b.1) :=
      hsorted.filter _
    have hlt_bound : ∀ p ∈ L.filter (fun p ↦ decide (p.1 < m)), p.1 < m := by
      intro p hp
      exact decide_eq_true_eq.mp (List.mem_filter.mp hp).2
    have hfilter_eq : ∀ j ∈ List.range m,
        (L.filter fun p ↦ decide (p.1 < m)).filter (fun p ↦ p.1 == j) =
          L.filter (fun p ↦ p.1 == j) := by
      intro j hj
      rw [List.mem_range] at hj
      rw [List.filter_filter]
      congr 1
      ext p
      by_cases h : p.1 = j
      · simp [h, hj]
      · simp [h]
    have hmap_eq : (List.range m).map (fun j ↦
          (L.filter fun p ↦ decide (p.1 < m)).filter (fun p ↦ p.1 == j)) =
        (List.range m).map (fun j ↦ L.filter fun p ↦ p.1 == j) :=
      List.map_congr_left hfilter_eq
    conv_lhs => rw [hsplit]
    rw [ih _ hlt_sorted hlt_bound, hmap_eq]

/-- Stability of `List.mergeSort` on `(ℕ × α)` by first coordinate: filtering for key `j` commutes
with `mergeSort`. -/
theorem filter_mergeSort_fst {α : Type*} (j : ℕ) (xs : List (ℕ × α)) :
    (xs.mergeSort (fun a b ↦ decide (a.1 ≤ b.1))).filter (fun p ↦ p.1 == j) =
      xs.filter (fun p ↦ p.1 == j) := by
  let le : (ℕ × α) → (ℕ × α) → Bool := fun a b ↦ decide (a.1 ≤ b.1)
  have htrans : ∀ a b c : ℕ × α, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    exact Nat.le_trans hab hbc
  have htotal : ∀ a b : ℕ × α, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact Nat.le_total a.1 b.1
  have hsub : (xs.filter fun p ↦ p.1 == j).Sublist (xs.mergeSort le) := by
    refine List.sublist_mergeSort htrans htotal ?_ List.filter_sublist
    rw [List.pairwise_iff_forall_sublist]
    intro a b hab
    have ha : a.1 = j := beq_iff_eq.mp (List.mem_filter.mp (hab.subset List.mem_cons_self)).2
    have hb : b.1 = j := beq_iff_eq.mp
      (List.mem_filter.mp (hab.subset (List.mem_cons_of_mem a List.mem_cons_self))).2
    simp [le, ha, hb]
  have hsub' : (xs.filter fun p ↦ p.1 == j).Sublist
      ((xs.mergeSort le).filter fun p ↦ p.1 == j) := by
    have h1 := hsub.filter (fun p ↦ p.1 == j)
    have h2 : (xs.filter (fun p ↦ p.1 == j)).filter (fun p ↦ p.1 == j) =
        xs.filter (fun p ↦ p.1 == j) := by
      rw [List.filter_filter]
      simp
    rwa [h2] at h1
  have hperm : ((xs.mergeSort le).filter fun p ↦ p.1 == j).Perm
      (xs.filter fun p ↦ p.1 == j) :=
    (List.mergeSort_perm xs le).filter _
  exact (hsub'.eq_of_length hperm.length_eq.symm).symm

/-- **Flattening identity (`main.tex:457-458`)**: stable sorting `(hashes.zip keys)` by hash and
discarding the hash produces the exact concatenation of the buckets of `groupby m hashes keys`. -/
theorem dpSort_zip_eq_flatten_groupby {α : Type*} (m : ℕ) (hs : List ℕ) (ks : List α)
    (hbound : ∀ h ∈ hs, h < m) :
    dpSort (hs.zip ks) = (groupby m hs ks).flatten := by
  let le : (ℕ × α) → (ℕ × α) → Bool := fun a b ↦ decide (a.1 ≤ b.1)
  have htrans : ∀ a b c : ℕ × α, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    exact Nat.le_trans hab hbc
  have htotal : ∀ a b : ℕ × α, (le a b || le b a) = true := by
    intro a b
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact Nat.le_total a.1 b.1
  have hsorted : ((hs.zip ks).mergeSort le).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
    simpa [le] using List.pairwise_mergeSort htrans htotal (hs.zip ks)
  have hbound' : ∀ p ∈ (hs.zip ks).mergeSort le, p.1 < m := by
    intro p hp
    have hmem : p ∈ hs.zip ks := (List.mergeSort_perm (hs.zip ks) le).subset hp
    exact hbound p.1 (List.of_mem_zip hmem).1
  unfold dpSort
  conv_lhs => rw [sorted_eq_flatten_filter m _ hsorted hbound']
  rw [List.map_flatten, List.map_map]
  unfold groupby
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  rw [filter_mergeSort_fst]

/-! ### Replicated iota (`repiota`) -/

/-- Replicated iota (`repiota` in `fig:vocabulary`, `main.tex:269, 335-338`): repeats each index
`j` exactly `shape[j]` times. -/
def repiota (shape : List ℕ) : List ℕ :=
  ((List.range shape.length).zip shape).flatMap fun p ↦ List.replicate p.2 p.1

/-- `flatMap` characterization of `repiota`. -/
theorem repiota_eq_flatMap (shape : List ℕ) :
    repiota shape =
      ((List.range shape.length).zip shape).flatMap fun p ↦ List.replicate p.2 p.1 := by
  rfl

private theorem repiota_aux_length (k : ℕ) (shape : List ℕ) :
    (((List.range' k shape.length).zip shape).flatMap fun p ↦ List.replicate p.2 p.1).length =
      shape.sum := by
  induction shape generalizing k with
  | nil => simp
  | cons s ss ih =>
    simp [List.range'_succ, ih (k + 1)]

@[simp]
theorem repiota_length (shape : List ℕ) : (repiota shape).length = shape.sum := by
  simpa [repiota, List.range_eq_range'] using repiota_aux_length 0 shape

private theorem repiota_aux_getElem (k : ℕ) (shape : List ℕ) {j r : ℕ}
    (hj : j < shape.length) (hr : r < shape[j]) :
    (((List.range' k shape.length).zip shape).flatMap fun p ↦ List.replicate p.2 p.1)[
      (shape.take j).sum + r]'(by
        rw [repiota_aux_length]
        have := presum_getElem_add_le_sum shape hj
        rw [presum_getElem_eq_take_sum shape j hj] at this
        omega) = k + j := by
  induction shape generalizing k j with
  | nil => cases hj
  | cons s ss ih =>
    have hflat : ((List.range' k (s :: ss).length).zip (s :: ss)).flatMap
        (fun p ↦ List.replicate p.2 p.1) =
        List.replicate s k ++
          ((List.range' (k + 1) ss.length).zip ss).flatMap (fun p ↦ List.replicate p.2 p.1) := by
      simp [List.length_cons, List.range'_succ]
    cases j with
    | zero =>
      simp only [hflat, List.take_zero, List.sum_nil, Nat.zero_add, Nat.add_zero]
      rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hr)]
      simp
    | succ j =>
      simp only [hflat, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_replicate, Nat.add_sub_cancel_left]
      have h := ih (k + 1) (Nat.lt_of_succ_lt_succ hj) (by simpa using hr)
      rw [h]
      omega

/-- Exact segment-index lookup for `repiota`: for any segment `j < shape.length` and offset
`r < shape[j]`, `(repiota shape)[(presum shape)[j] + r] = j`. -/
theorem repiota_getElem_segment (shape : List ℕ) {j r : ℕ} (hj : j < shape.length)
    (hr : r < shape[j]) :
    (repiota shape)[(presum shape)[j]'(by simpa using hj) + r]'(by
      rw [repiota_length]
      have := presum_getElem_add_le_sum shape hj
      omega) = j := by
  have htake := presum_getElem_eq_take_sum shape j hj
  simp only [repiota, List.range_eq_range', htake]
  simpa using repiota_aux_getElem 0 shape hj hr

private theorem flatten_getElem_take_sum {α : Type*} (bks : List (List α)) {j r : ℕ}
    (hj : j < bks.length) (hr : r < bks[j].length) :
    bks.flatten[((bks.map List.length).take j).sum + r]'(by
      rw [List.length_flatten]
      have := presum_getElem_add_le_sum (bks.map List.length) (by simpa using hj)
      rw [presum_getElem_eq_take_sum (bks.map List.length) j (by simpa using hj)] at this
      simp only [List.getElem_map] at this
      omega) = bks[j][r] := by
  induction bks generalizing j with
  | nil => cases hj
  | cons bk bks ih =>
    cases j with
    | zero =>
      simp only [List.flatten_cons, List.map_cons, List.take_zero, List.sum_nil, Nat.zero_add,
        List.getElem_cons_zero] at hr ⊢
      rw [List.getElem_append_left hr]
    | succ j =>
      simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons,
        Nat.add_assoc, List.getElem_cons_succ] at hr ⊢
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact ih (Nat.lt_of_succ_lt_succ hj) hr

/-- Indexing into a flattened list of segments `bks.flatten` at `(presum (bks.map length))[j] + r`
retrieves `bks[j][r]`. -/
theorem flatten_getElem_segment {α : Type*} (bks : List (List α)) {j r : ℕ}
    (hj : j < bks.length) (hr : r < bks[j].length) :
    bks.flatten[(presum (bks.map List.length))[j]'(by simp [hj]) + r]'(by
      rw [List.length_flatten]
      have := presum_getElem_add_le_sum (bks.map List.length) (by simpa using hj)
      simp only [List.getElem_map] at this
      omega) = bks[j][r] := by
  simp only [presum_getElem_eq_take_sum (bks.map List.length) j (by simpa using hj)]
  exact flatten_getElem_take_sum bks hj hr

/-- Every index `i < shape.sum` decomposes uniquely as `(presum shape)[j] + r` with
`j < shape.length` and `r < shape[j]`. -/
theorem exists_segment_of_lt_sum (shape : List ℕ) {i : ℕ} (hi : i < shape.sum) :
    ∃ (j : ℕ) (hj : j < shape.length) (r : ℕ) (_ : r < shape[j]),
      i = (presum shape)[j]'(by simpa using hj) + r := by
  induction shape generalizing i with
  | nil => simp at hi
  | cons s ss ih =>
    simp only [List.sum_cons] at hi
    by_cases his : i < s
    · refine ⟨0, Nat.zero_lt_succ _, i, his, ?_⟩
      simp
    · obtain ⟨j, hj, r, hr, heq⟩ := ih (show i - s < ss.sum by omega)
      refine ⟨j + 1, Nat.succ_lt_succ hj, r, hr, ?_⟩
      rw [presum_getElem_eq_take_sum (s :: ss) (j + 1) (Nat.succ_lt_succ hj),
        List.take_succ_cons, List.sum_cons, Nat.add_assoc]
      rw [presum_getElem_eq_take_sum ss j hj] at heq
      omega

/-! ### Segmented logical OR (`segor`) -/

/-- Segmented logical OR reduction (`segor` as used in `segcollisions`, `main.tex:509, 518`):
for each segment `j` of length `shape[j]` starting at `(presum shape)[j]`, returns `true` iff
some boolean in that slice of `bs` is `true`. -/
def segor (shape : List ℕ) (bs : List Bool) : List Bool :=
  (List.range shape.length).map fun j ↦
    ((bs.drop ((presum shape).getD j 0)).take (shape.getD j 0)).any id

@[simp]
theorem segor_length (shape : List ℕ) (bs : List Bool) :
    (segor shape bs).length = shape.length := by
  simp [segor]

/-- Exact elementwise characterization of `segor`: entry `j` is `true` iff there exists an offset
`r < shape[j]` whose flat position `(presum shape)[j] + r` has `bs` equal to `true`. -/
theorem segor_getElem_eq_true_iff (shape : List ℕ) (bs : List Bool) {j : ℕ}
    (hj : j < shape.length) :
    (segor shape bs)[j]'(by simpa using hj) = true ↔
      ∃ (r : ℕ) (_ : r < shape[j]) (hflat : (presum shape)[j]'(by simpa using hj) + r < bs.length),
        bs[(presum shape)[j]'(by simpa using hj) + r]'hflat = true := by
  have hj' : j < (presum shape).length := by simpa using hj
  simp only [segor, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj, Option.getD_some,
    List.any_eq_true, id_eq]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [List.mem_iff_getElem] at hb
    obtain ⟨r, hr, hget⟩ := hb
    simp only [List.length_take, List.length_drop, lt_min_iff] at hr
    have hflat : (presum shape)[j]'hj' + r < bs.length := by omega
    refine ⟨r, hr.1, hflat, ?_⟩
    simpa [List.getElem_take, List.getElem_drop] using hget
  · rintro ⟨r, hr, hflat, hbs⟩
    refine ⟨true, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨r, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, lt_min_iff]
      exact ⟨hr, by omega⟩
    · simpa [List.getElem_take, List.getElem_drop] using hbs

/-! ### Functional scatter (`scatter`) -/

/-- Functional array scatter (`scatter` in `fig:vocabulary`, `main.tex:263, 312-313`): writes
`vs[k]` to index `is[k]` of `dest` for each pair `(is[k], vs[k])`. -/
def scatter {α : Type*} (dest : List α) (is : List ℕ) (vs : List α) : List α :=
  (is.zip vs).foldl (fun acc p ↦ acc.set p.1 p.2) dest

private theorem foldl_set_length {α : Type*} (dest : List α) (ps : List (ℕ × α)) :
    (ps.foldl (fun acc p ↦ acc.set p.1 p.2) dest).length = dest.length := by
  induction ps generalizing dest with
  | nil => rfl
  | cons p ps ih => simpa using ih (dest.set p.1 p.2)

@[simp]
theorem scatter_length {α : Type*} (dest : List α) (is : List ℕ) (vs : List α) :
    (scatter dest is vs).length = dest.length :=
  foldl_set_length dest (is.zip vs)

private theorem foldl_set_getElem_of_not_mem {α : Type*} (dest : List α) (ps : List (ℕ × α))
    {j : ℕ} (hj : j < dest.length) (hnot : ∀ p ∈ ps, p.1 ≠ j) :
    (ps.foldl (fun acc p ↦ acc.set p.1 p.2) dest)[j]'(by rw [foldl_set_length]; exact hj) =
      dest[j] := by
  induction ps generalizing dest with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih (dest.set p.1 p.2) (by simpa using hj)
      (fun q hq ↦ hnot q (List.mem_cons_of_mem p hq))]
    exact List.getElem_set_ne (hnot p List.mem_cons_self) _

private theorem foldl_set_getElem_of_nodup {α : Type*} (dest : List α) (ps : List (ℕ × α))
    (hnodup : (ps.map Prod.fst).Nodup) {k : ℕ} (hk : k < ps.length)
    (hidx : ps[k].1 < dest.length) :
    (ps.foldl (fun acc p ↦ acc.set p.1 p.2) dest)[ps[k].1]'(by
      rw [foldl_set_length]; exact hidx) = ps[k].2 := by
  induction ps generalizing dest k with
  | nil => cases hk
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    cases k with
    | zero =>
      simp only [List.foldl_cons, List.getElem_cons_zero]
      rw [foldl_set_getElem_of_not_mem (dest.set p.1 p.2) ps (by simpa using hidx)]
      · exact List.getElem_set_self (by simpa using hidx)
      · intro q hq heq
        exact hnodup.1 (List.mem_map.mpr ⟨q, hq, heq⟩)
    | succ k =>
      simp only [List.foldl_cons, List.getElem_cons_succ]
      exact ih (dest.set p.1 p.2) hnodup.2 (Nat.lt_of_succ_lt_succ hk) (by simpa using hidx)

/-- Exact read-after-write specification for `scatter` on duplicate-free in-bounds indices. -/
theorem scatter_getElem_of_nodup {α : Type*} (dest : List α) (is : List ℕ) (vs : List α)
    (hlen : is.length = vs.length) (hnodup : is.Nodup) {k : ℕ} (hk : k < is.length)
    (hidx : is[k] < dest.length) :
    (scatter dest is vs)[is[k]]'(by rw [scatter_length]; exact hidx) = vs[k]'(hlen ▸ hk) := by
  have hzip_len : (is.zip vs).length = is.length := by simp [hlen]
  have hmap_fst : (is.zip vs).map Prod.fst = is := List.map_fst_zip (by omega)
  have hnodup' : ((is.zip vs).map Prod.fst).Nodup := by rwa [hmap_fst]
  have hget : (is.zip vs)[k]'(hzip_len.symm ▸ hk) = (is[k], vs[k]'(hlen ▸ hk)) := by simp
  have := foldl_set_getElem_of_nodup dest (is.zip vs) hnodup'
    (hzip_len.symm ▸ hk) (by simpa [hget] using hidx)
  simpa [scatter, hget] using this

/-- Unwritten indices retain their original value under `scatter`. -/
theorem scatter_getElem_of_not_mem {α : Type*} (dest : List α) (is : List ℕ) (vs : List α)
    {j : ℕ} (hj : j < dest.length) (hnot : j ∉ is) :
    (scatter dest is vs)[j]'(by rw [scatter_length]; exact hj) = dest[j] := by
  apply foldl_set_getElem_of_not_mem dest (is.zip vs) hj
  intro p hp heq
  exact hnot (heq ▸ (List.of_mem_zip hp).1)

/-- Every element of `scatter dest is vs` came from either `dest` or `vs`. -/
theorem mem_scatter {α : Type*} {dest : List α} {is : List ℕ} {vs : List α} {x : α}
    (hx : x ∈ scatter dest is vs) : x ∈ dest ∨ x ∈ vs := by
  have hfold : ∀ (d : List α) (ps : List (ℕ × α)),
      x ∈ ps.foldl (fun acc p ↦ acc.set p.1 p.2) d → x ∈ d ∨ ∃ p ∈ ps, p.2 = x := by
    intro d ps
    induction ps generalizing d with
    | nil =>
      intro h
      exact Or.inl h
    | cons p ps ih =>
      intro h
      rcases ih (d.set p.1 p.2) h with hset | ⟨q, hq, rfl⟩
      · rcases List.mem_or_eq_of_mem_set hset with hd | rfl
        · exact Or.inl hd
        · exact Or.inr ⟨p, List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, rfl⟩
  rcases hfold dest (is.zip vs) hx with hd | ⟨p, hp, rfl⟩
  · exact Or.inl hd
  · exact Or.inr (List.of_mem_zip hp).2

/-! ### Paper Examples (`main.tex:316, 319-320, 338`) -/

/-- Exact example from `main.tex:316`: `sort [(2, x), (1, y)] = [y, x]`. -/
example (x y : ℕ) : dpSort [(2, x), (1, y)] = [y, x] := by
  simp [dpSort]

/-- Exact example from `main.tex:319-320`:
`groupby 4 [2, 0, 2] [x, y, z] = [[y], [], [x, z], []]`. -/
example (x y z : ℕ) : groupby 4 [2, 0, 2] [x, y, z] = [[y], [], [x, z], []] := by
  rfl

/-- Exact example from `main.tex:338`: `repiota [2, 3, 1] = [0, 0, 1, 1, 1, 2]`. -/
example : repiota [2, 3, 1] = [0, 0, 1, 1, 1, 2] := by
  rfl

end Papers.arxiv_2508_11443
