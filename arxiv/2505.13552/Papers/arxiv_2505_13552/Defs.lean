module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Xu Wei, "New Sorting Algorithm Wave
   Sort (W-Sort)", arXiv:2505.13552, https://arxiv.org/abs/2505.13552. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases

/-!
# Core Definitions and Array Range Helpers for Wave Sort

This module provides the shared instrumentation record `WaveStats` and array-slice specification
predicates (`EqOutside`, `PermRange`, `SortedRange`, `AllRelLeft`, `AllRelRight`) used across
the formalization of Jia Xu Wei's *New Sorting Algorithm Wave Sort (W-Sort)* (`arXiv:2505.13552`).

## Main definitions

* `Papers.arxiv_2505_13552.WaveStats`: Tracks comparison counts, element swaps, block-swap
  element moves, total call-stack depth, and `downwave` call-stack depth.
* `Papers.arxiv_2505_13552.EqOutside`: Two arrays of equal size agree outside `[l, u]`.
* `Papers.arxiv_2505_13552.PermRange`: Two arrays are permutations of each other and agree
  outside `[l, u]`.
* `Papers.arxiv_2505_13552.SortedRange`: Elements in closed index range `[l, u]` are pairwise
  ordered by a binary relation `r`.
* `Papers.arxiv_2505_13552.AllRelRight` / `Papers.arxiv_2505_13552.AllRelLeft`: Range-wise
  upper and lower bound predicates relative to a pivot element.

## Main results

* `Papers.arxiv_2505_13552.perm_of_bijection`: An array whose entries arise by permuting
  indices via an `Equiv.Perm (Fin s.size)` is a `List.Perm` of the original array.
* `Papers.arxiv_2505_13552.sortedRange_full_iff_pairwise`: Full-range `SortedRange` is
  equivalent to `List.Pairwise r s.toList`.
-/

public section

namespace Papers.arxiv_2505_13552

universe u

/-! ### Cost and stack-depth instrumentation -/

/-- Operational cost counters and recursion stack-depth metrics for Wave Sort runs. -/
@[ext]
structure WaveStats where
  /-- Number of element-to-element comparisons (`s.less`). -/
  comparisons : ℕ := 0
  /-- Number of element swaps (`s.swap`). -/
  swaps : ℕ := 0
  /-- Number of element assignments in block swaps / insertion shifts (`blockSwap`). -/
  blockSwaps : ℕ := 0
  /-- Maximum nesting depth across `upwave` and `downwave` call frames. -/
  maxDepth : ℕ := 0
  /-- Maximum nesting depth counting `downwave` call frames only. -/
  maxDownwaveDepth : ℕ := 0
  deriving DecidableEq, Repr

/-- Zero cost record. -/
@[expose] def WaveStats.zero : WaveStats := {}

/-- Sequential composition of two cost records: additive on operation counts, `max` on depths. -/
@[expose] def WaveStats.seq (a b : WaveStats) : WaveStats where
  comparisons := a.comparisons + b.comparisons
  swaps := a.swaps + b.swaps
  blockSwaps := a.blockSwaps + b.blockSwaps
  maxDepth := max a.maxDepth b.maxDepth
  maxDownwaveDepth := max a.maxDownwaveDepth b.maxDownwaveDepth

/-- Increment the total call-stack depth by `1` (entering an `upwave` frame). -/
@[expose] def WaveStats.enterUpwave (a : WaveStats) : WaveStats where
  comparisons := a.comparisons
  swaps := a.swaps
  blockSwaps := a.blockSwaps
  maxDepth := a.maxDepth + 1
  maxDownwaveDepth := a.maxDownwaveDepth

/-- Increment both total and `downwave` call-stack depths by `1` (entering a `downwave` frame). -/
@[expose] def WaveStats.enterDownwave (a : WaveStats) : WaveStats where
  comparisons := a.comparisons
  swaps := a.swaps
  blockSwaps := a.blockSwaps
  maxDepth := a.maxDepth + 1
  maxDownwaveDepth := a.maxDownwaveDepth + 1

@[simp] theorem WaveStats.zero_comparisons : WaveStats.zero.comparisons = 0 := rfl
@[simp] theorem WaveStats.zero_swaps : WaveStats.zero.swaps = 0 := rfl
@[simp] theorem WaveStats.zero_blockSwaps : WaveStats.zero.blockSwaps = 0 := rfl
@[simp] theorem WaveStats.zero_maxDepth : WaveStats.zero.maxDepth = 0 := rfl
@[simp] theorem WaveStats.zero_maxDownwaveDepth : WaveStats.zero.maxDownwaveDepth = 0 := rfl

@[simp] theorem WaveStats.seq_comparisons (a b : WaveStats) :
    (a.seq b).comparisons = a.comparisons + b.comparisons := rfl
@[simp] theorem WaveStats.seq_swaps (a b : WaveStats) :
    (a.seq b).swaps = a.swaps + b.swaps := rfl
@[simp] theorem WaveStats.seq_blockSwaps (a b : WaveStats) :
    (a.seq b).blockSwaps = a.blockSwaps + b.blockSwaps := rfl
@[simp] theorem WaveStats.seq_maxDepth (a b : WaveStats) :
    (a.seq b).maxDepth = max a.maxDepth b.maxDepth := rfl
@[simp] theorem WaveStats.seq_maxDownwaveDepth (a b : WaveStats) :
    (a.seq b).maxDownwaveDepth = max a.maxDownwaveDepth b.maxDownwaveDepth := rfl

@[simp] theorem WaveStats.enterUpwave_comparisons (a : WaveStats) :
    a.enterUpwave.comparisons = a.comparisons := rfl
@[simp] theorem WaveStats.enterUpwave_swaps (a : WaveStats) :
    a.enterUpwave.swaps = a.swaps := rfl
@[simp] theorem WaveStats.enterUpwave_blockSwaps (a : WaveStats) :
    a.enterUpwave.blockSwaps = a.blockSwaps := rfl
@[simp] theorem WaveStats.enterUpwave_maxDepth (a : WaveStats) :
    a.enterUpwave.maxDepth = a.maxDepth + 1 := rfl
@[simp] theorem WaveStats.enterUpwave_maxDownwaveDepth (a : WaveStats) :
    a.enterUpwave.maxDownwaveDepth = a.maxDownwaveDepth := rfl

@[simp] theorem WaveStats.enterDownwave_comparisons (a : WaveStats) :
    a.enterDownwave.comparisons = a.comparisons := rfl
@[simp] theorem WaveStats.enterDownwave_swaps (a : WaveStats) :
    a.enterDownwave.swaps = a.swaps := rfl
@[simp] theorem WaveStats.enterDownwave_blockSwaps (a : WaveStats) :
    a.enterDownwave.blockSwaps = a.blockSwaps := rfl
@[simp] theorem WaveStats.enterDownwave_maxDepth (a : WaveStats) :
    a.enterDownwave.maxDepth = a.maxDepth + 1 := rfl
@[simp] theorem WaveStats.enterDownwave_maxDownwaveDepth (a : WaveStats) :
    a.enterDownwave.maxDownwaveDepth = a.maxDownwaveDepth + 1 := rfl

/-! ### Comparison convention -/

/-- Strict comparison `a < b` derived from a total reflexive/transitive relation `r` (`≤`),
namely `¬ r b a`. For a `LinearOrder α`, this is literally `a < b`. -/
def StrictLtOf {α : Type u} (r : α → α → Prop) [DecidableRel r] (a b : α) : Bool :=
  !decide (r b a)

theorem strictLtOf_eq_true_iff {α : Type u} (r : α → α → Prop) [DecidableRel r] (a b : α) :
    StrictLtOf r a b = true ↔ ¬ r b a := by
  simp [StrictLtOf]

theorem strictLtOf_eq_false_iff {α : Type u} (r : α → α → Prop) [DecidableRel r] (a b : α) :
    StrictLtOf r a b = false ↔ r b a := by
  simp [StrictLtOf]

theorem rel_of_strictLtOf_true {α : Type u} (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    {a b : α} (h : StrictLtOf r a b = true) : r a b := by
  have hnb : ¬ r b a := (strictLtOf_eq_true_iff r a b).mp h
  rcases Std.Total.total (r := r) a b with hab | hba
  · exact hab
  · exact absurd hba hnb

theorem rel_of_strictLtOf_false {α : Type u} (r : α → α → Prop) [DecidableRel r]
    {a b : α} (h : StrictLtOf r a b = false) : r b a :=
  (strictLtOf_eq_false_iff r a b).mp h

theorem strictLtOf_linearOrder {α : Type u} [LinearOrder α] (a b : α) :
    StrictLtOf (· ≤ ·) a b = decide (a < b) := by
  by_cases h : a < b
  · have hnb : ¬ b ≤ a := not_le.mpr h
    simp [StrictLtOf, h, hnb]
  · have hba : b ≤ a := not_lt.mp h
    simp [StrictLtOf, h, hba]

/-! ### Array range predicates -/

/-- Two arrays have the same size and agree at every index strictly outside `[l, u]`. -/
@[expose] def EqOutside {α : Type u} (s s' : Array α) (l u : ℕ) : Prop :=
  s'.size = s.size ∧
    ∀ k (hk : k < s.size) (hk' : k < s'.size), (k < l ∨ u < k) → s'[k]'hk' = s[k]'hk

/-- `s'` is a permutation of `s` that leaves all indices strictly outside `[l, u]` unchanged. -/
@[expose] def PermRange {α : Type u} (s s' : Array α) (l u : ℕ) : Prop :=
  s'.toList.Perm s.toList ∧ EqOutside s s' l u

/-- Elements of `s` in the closed index interval `[l, u]` are pairwise ordered by `r`. -/
@[expose] def SortedRange {α : Type u} (r : α → α → Prop) (s : Array α) (l u : ℕ) : Prop :=
  ∀ i j, l ≤ i → i < j → j ≤ u → (hi : i < s.size) → (hj : j < s.size) → r s[i] s[j]

/-- Every element of `s` in `[l, u]` satisfies `r s[k] x`. -/
@[expose] def AllRelRight {α : Type u} (r : α → α → Prop) (s : Array α) (l u : ℕ) (x : α) : Prop :=
  ∀ k, l ≤ k → k ≤ u → (hk : k < s.size) → r s[k] x

/-- Every element of `s` in `[l, u]` satisfies `r x s[k]`. -/
@[expose] def AllRelLeft {α : Type u} (r : α → α → Prop) (s : Array α) (l u : ℕ) (x : α) : Prop :=
  ∀ k, l ≤ k → k ≤ u → (hk : k < s.size) → r x s[k]

/-- Every element of `s` in `[l₁, u₁]` stands in relation `r` to every element in `[l₂, u₂]`. -/
@[expose] def RangeRelRange {α : Type u} (r : α → α → Prop)
    (s : Array α) (l₁ u₁ l₂ u₂ : ℕ) : Prop :=
  ∀ i j, l₁ ≤ i → i ≤ u₁ → l₂ ≤ j → j ≤ u₂ →
    (hi : i < s.size) → (hj : j < s.size) → r s[i] s[j]

/-! ### Basic lemmas for `EqOutside` and `PermRange` -/

theorem eqOutside_refl {α : Type u} (s : Array α) (l u : ℕ) : EqOutside s s l u :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

theorem eqOutside_trans {α : Type u} {s₁ s₂ s₃ : Array α} {l u : ℕ}
    (h₁₂ : EqOutside s₁ s₂ l u) (h₂₃ : EqOutside s₂ s₃ l u) : EqOutside s₁ s₃ l u := by
  refine ⟨h₂₃.1.trans h₁₂.1, fun k hk hk₃ hout => ?_⟩
  have hk₂ : k < s₂.size := h₁₂.1.symm ▸ hk
  calc s₃[k]'hk₃ = s₂[k]'hk₂ := h₂₃.2 k hk₂ hk₃ hout
    _ = s₁[k]'hk := h₁₂.2 k hk hk₂ hout

theorem eqOutside_mono {α : Type u} {s s' : Array α} {l₁ u₁ l₂ u₂ : ℕ}
    (h : EqOutside s s' l₁ u₁) (hl : l₂ ≤ l₁) (hu : u₁ ≤ u₂) : EqOutside s s' l₂ u₂ :=
  ⟨h.1, fun k hk hk' hout => h.2 k hk hk' (by omega)⟩

theorem eqOutside_size {α : Type u} {s s' : Array α} {l u : ℕ} (h : EqOutside s s' l u) :
    s'.size = s.size := h.1

theorem eqOutside_get {α : Type u} {s s' : Array α} {l u : ℕ} (h : EqOutside s s' l u)
    {k : ℕ} (hk : k < s.size) (hk' : k < s'.size) (hout : k < l ∨ u < k) :
    s'[k]'hk' = s[k]'hk :=
  h.2 k hk hk' hout

theorem permRange_refl {α : Type u} (s : Array α) (l u : ℕ) : PermRange s s l u :=
  ⟨List.Perm.refl _, eqOutside_refl s l u⟩

theorem permRange_trans {α : Type u} {s₁ s₂ s₃ : Array α} {l u : ℕ}
    (h₁₂ : PermRange s₁ s₂ l u) (h₂₃ : PermRange s₂ s₃ l u) : PermRange s₁ s₃ l u :=
  ⟨h₂₃.1.trans h₁₂.1, eqOutside_trans h₁₂.2 h₂₃.2⟩

theorem permRange_mono {α : Type u} {s s' : Array α} {l₁ u₁ l₂ u₂ : ℕ}
    (h : PermRange s s' l₁ u₁) (hl : l₂ ≤ l₁) (hu : u₁ ≤ u₂) : PermRange s s' l₂ u₂ :=
  ⟨h.1, eqOutside_mono h.2 hl hu⟩

theorem permRange_size {α : Type u} {s s' : Array α} {l u : ℕ} (h : PermRange s s' l u) :
    s'.size = s.size := h.2.1

theorem permRange_swap {α : Type u} (s : Array α) {i j l u : ℕ}
    (hi : i < s.size) (hj : j < s.size)
    (hil : l ≤ i) (hiu : i ≤ u) (hjl : l ≤ j) (hju : j ≤ u) :
    PermRange s (s.swap i j hi hj) l u := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Array.swap_perm hi hj).toList
  · exact Array.size_swap
  · intro k hk hk' hout
    have hki : k ≠ i := by omega
    have hkj : k ≠ j := by omega
    rw [Array.getElem_swap]
    simp [hki, hkj]

/-- If `s'` has the same size as `s` and its entries arise by reindexing `s` via a permutation
`σ : Equiv.Perm (Fin s.size)`, then `s'.toList.Perm s.toList`. -/
theorem perm_of_bijection {α : Type u} {s s' : Array α}
    (hsize : s'.size = s.size) (σ : Equiv.Perm (Fin s.size))
    (hget : ∀ (k : Fin s.size), s'[k.val]'(by omega) = s[(σ k).val]) :
    s'.toList.Perm s.toList := by
  have h1 : s'.toList = List.ofFn (fun k : Fin s.size => s[(σ k).val]) := by
    apply List.ext_getElem
    · simp [hsize]
    · intro k hk₁ hk₂
      have hk : k < s.size := by simpa [hsize] using hk₁
      simpa using hget ⟨k, hk⟩
  have h2 : s.toList = List.ofFn (fun k : Fin s.size => s[k.val]) := by
    apply List.ext_getElem
    · simp
    · intro k hk₁ _
      simp
  rw [h1, h2]
  exact Equiv.Perm.ofFn_comp_perm σ (fun k : Fin s.size => s[k.val])

/-- If `s'` is a `PermRange` of `s` on `[l, u]`, then the multiset of elements in `[l, u]` is
preserved (expressed via membership: every element of `s'` in `[l, u]` came from some index
of `s` in `[l, u]`). -/
theorem mem_range_of_permRange {α : Type u} {s s' : Array α} {l u : ℕ}
    (h : PermRange s s' l u) (hu : u < s.size) {k : ℕ} (hkl : l ≤ k) (hku : k ≤ u) :
    ∃ k₀, l ≤ k₀ ∧ k₀ ≤ u ∧ ∃ hk₀ : k₀ < s.size, s'[k]'(by have := h.2.1; omega) = s[k₀]'hk₀ := by
  classical
  have hsize : s'.size = s.size := h.2.1
  -- Compare counts of `x := s'[k]` inside `[l, u]` via full-list `Perm.count_eq`.
  set x := s'[k]'(by omega)
  have hcnt : s'.toList.count x = s.toList.count x := h.1.count_eq x
  -- Split `Fin s.size` into `[l, u]` and its complement.
  have hcard : ∀ (a : Array α) (ha : a.size = s.size),
      a.toList.count x =
        (Finset.univ.filter (fun i : Fin s.size => a[i.val]'(by omega) = x)).card := by
    intro a ha
    have hlist : a.toList = List.ofFn (fun i : Fin s.size => a[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [ha]
      · intro i hi₁ _
        simp
    rw [hlist, List.count_eq_length_filter]
    have hof : (List.ofFn (fun i : Fin s.size => a[i.val]'(by omega))).filter (· == x) =
        ((List.finRange s.size).filter (fun i : Fin s.size => a[i.val]'(by omega) == x)).map
          (fun i : Fin s.size => a[i.val]'(by omega)) := by
      rw [List.ofFn_eq_map, List.filter_map]
      rfl
    rw [hof, List.length_map]
    have hnodup : ((List.finRange s.size).filter
        (fun i : Fin s.size => a[i.val]'(by omega) == x)).Nodup :=
      (List.nodup_finRange s.size).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp
  rw [hcard s' hsize, hcard s rfl] at hcnt
  -- Partition `Fin s.size` by `l ≤ i.val ∧ i.val ≤ u`.
  let inRange : Fin s.size → Prop := fun i => l ≤ i.val ∧ i.val ≤ u
  have hout_eq :
      (Finset.univ.filter (fun i : Fin s.size => s'[i.val]'(by omega) = x ∧ ¬ inRange i)) =
      (Finset.univ.filter (fun i : Fin s.size => s[i.val] = x ∧ ¬ inRange i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inRange]
    constructor <;> rintro ⟨heq, hnot⟩
    · have hout : i.val < l ∨ u < i.val := by omega
      have := h.2.2 i.val i.isLt (by omega) hout
      exact ⟨by rwa [← this], hnot⟩
    · have hout : i.val < l ∨ u < i.val := by omega
      have := h.2.2 i.val i.isLt (by omega) hout
      exact ⟨by rwa [this], hnot⟩
  have hsplit : ∀ (P : Fin s.size → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun i => P i ∧ inRange i)).card +
        (Finset.univ.filter (fun i => P i ∧ ¬ inRange i)).card := by
    intro P _
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter] at hi₁ hi₂
      exact hi₂.2.2 hi₁.2.2
  rw [hsplit (fun i : Fin s.size => s'[i.val]'(by omega) = x),
      hsplit (fun i : Fin s.size => s[i.val] = x), hout_eq] at hcnt
  have hin_eq :
      (Finset.univ.filter (fun i : Fin s.size => s'[i.val]'(by omega) = x ∧ inRange i)).card =
      (Finset.univ.filter (fun i : Fin s.size => s[i.val] = x ∧ inRange i)).card := by omega
  have hmem : (⟨k, by omega⟩ : Fin s.size) ∈
      Finset.univ.filter (fun i : Fin s.size => s'[i.val]'(by omega) = x ∧ inRange i) := by
    simp [inRange, x, hkl, hku]
  have hpos : 0 < (Finset.univ.filter (fun i : Fin s.size => s[i.val] = x ∧ inRange i)).card := by
    rw [← hin_eq]
    exact Finset.card_pos.mpr ⟨⟨k, by omega⟩, hmem⟩
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, inRange] at hk₀
  exact ⟨k₀.val, hk₀.2.1, hk₀.2.2, k₀.isLt, hk₀.1.symm⟩

/-! ### Preservation of bounds and sortedness under `PermRange` -/

theorem allRelRight_of_permRange {α : Type u} {r : α → α → Prop} {s s' : Array α}
    {l u : ℕ} {x : α} (hperm : PermRange s s' l u) (hu : u < s.size)
    (hall : AllRelRight r s l u x) : AllRelRight r s' l u x := by
  intro k hkl hku hk
  have hsize : s'.size = s.size := hperm.2.1
  obtain ⟨k₀, hk₀l, hk₀u, hk₀lt, heq⟩ := mem_range_of_permRange hperm hu hkl hku
  have heq' : s'[k]'hk = s[k₀]'hk₀lt := heq
  rw [heq']
  exact hall k₀ hk₀l hk₀u hk₀lt

theorem allRelLeft_of_permRange {α : Type u} {r : α → α → Prop} {s s' : Array α}
    {l u : ℕ} {x : α} (hperm : PermRange s s' l u) (hu : u < s.size)
    (hall : AllRelLeft r s l u x) : AllRelLeft r s' l u x := by
  intro k hkl hku hk
  have hsize : s'.size = s.size := hperm.2.1
  obtain ⟨k₀, hk₀l, hk₀u, hk₀lt, heq⟩ := mem_range_of_permRange hperm hu hkl hku
  have heq' : s'[k]'hk = s[k₀]'hk₀lt := heq
  rw [heq']
  exact hall k₀ hk₀l hk₀u hk₀lt

theorem sortedRange_of_eqOutside_left {α : Type u} {r : α → α → Prop} {s s' : Array α}
    {l₁ u₁ l₂ u₂ : ℕ} (hout : EqOutside s s' l₁ u₁) (hdisj : u₂ < l₁)
    (hsort : SortedRange r s l₂ u₂) : SortedRange r s' l₂ u₂ := by
  intro i j hi hij hj hi' hj'
  have hsize := hout.1
  have hsi := hout.2 i (by omega) hi' (Or.inl (by omega))
  have hsj := hout.2 j (by omega) hj' (Or.inl (by omega))
  rw [hsi, hsj]
  exact hsort i j hi hij hj (by omega) (by omega)

theorem sortedRange_of_eqOutside_right {α : Type u} {r : α → α → Prop} {s s' : Array α}
    {l₁ u₁ l₂ u₂ : ℕ} (hout : EqOutside s s' l₁ u₁) (hdisj : u₁ < l₂)
    (hsort : SortedRange r s l₂ u₂) : SortedRange r s' l₂ u₂ := by
  intro i j hi hij hj hi' hj'
  have hsize := hout.1
  have hsi := hout.2 i (by omega) hi' (Or.inr (by omega))
  have hsj := hout.2 j (by omega) hj' (Or.inr (by omega))
  rw [hsi, hsj]
  exact hsort i j hi hij hj (by omega) (by omega)

theorem sortedRange_singleton {α : Type u} {r : α → α → Prop} (s : Array α) (k : ℕ) :
    SortedRange r s k k := by
  intro i j hi hij hj _ _
  omega

theorem sortedRange_subrange {α : Type u} {r : α → α → Prop} {s : Array α}
    {l₁ u₁ l₂ u₂ : ℕ} (h : SortedRange r s l₁ u₁) (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) :
    SortedRange r s l₂ u₂ :=
  fun i j hi hij hj hi' hj' => h i j (by omega) hij (by omega) hi' hj'

/-- Combine two adjacent sorted ranges `[l, mid]` and `[mid + 1, u]` when every element in
`[l, mid]` relates by `r` to every element in `[mid + 1, u]`. -/
theorem sortedRange_append {α : Type u} {r : α → α → Prop} {s : Array α} {l mid u : ℕ}
    (hL : SortedRange r s l mid) (hR : SortedRange r s (mid + 1) u)
    (hcross : RangeRelRange r s l mid (mid + 1) u) :
    SortedRange r s l u := by
  intro i j hi hij hj hi' hj'
  by_cases hjmid : j ≤ mid
  · exact hL i j hi hij hjmid hi' hj'
  · by_cases himid : mid + 1 ≤ i
    · exact hR i j himid hij hj hi' hj'
    · exact hcross i j hi (by omega) (by omega) hj hi' hj'

/-- Combine sorted `[l, p - 1]`, pivot at `p`, and sorted `[p + 1, u]` under transitivity. -/
theorem sortedRange_pivot {α : Type u} {r : α → α → Prop} [IsTrans α r] {s : Array α}
    {l p u : ℕ} (hp : p < s.size)
    (hL : l < p → SortedRange r s l (p - 1))
    (hR : p < u → SortedRange r s (p + 1) u)
    (hle : l < p → AllRelRight r s l (p - 1) s[p])
    (hge : p < u → AllRelLeft r s (p + 1) u s[p]) :
    SortedRange r s l u := by
  intro i j hi hij hj hi' hj'
  by_cases hjp : j < p
  · exact hL (by omega) i j hi hij (by omega) hi' hj'
  · by_cases hjpeq : j = p
    · subst hjpeq
      exact hle (by omega) i hi (by omega) hi'
    · by_cases hip : i < p
      · exact IsTrans.trans _ s[p] _ (hle (by omega) i hi (by omega) hi')
          (hge (by omega) j (by omega) hj hj')
      · by_cases hipeq : i = p
        · subst hipeq
          exact hge (by omega) j (by omega) hj hj'
        · exact hR (by omega) i j (by omega) hij hj hi' hj'

/-- Full-range `SortedRange` on `[0, s.size - 1]` is equivalent to `List.Pairwise r s.toList`. -/
theorem sortedRange_full_iff_pairwise {α : Type u} {r : α → α → Prop} (s : Array α) :
    SortedRange r s 0 (s.size - 1) ↔ s.toList.Pairwise r := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    have hi' : i < s.size := by simpa using hi
    have hj' : j < s.size := by simpa using hj
    exact h i j (Nat.zero_le i) hij (by omega) hi' hj'
  · intro h i j _ hij _ hi hj
    exact h i j (by simpa using hi) (by simpa using hj) hij

/-- Unconditional non-vacuity witness for the core range predicates on a non-trivial array. -/
theorem core_predicates_nonvacuity :
    ∃ s s' : Array ℕ, s.size = 4 ∧
      PermRange s s' 1 3 ∧ SortedRange (· ≤ ·) s' 0 3 ∧
      AllRelRight (· ≤ ·) s' 0 1 2 ∧ AllRelLeft (· ≤ ·) s' 2 3 2 := by
  refine ⟨#[0, 3, 1, 2], #[0, 1, 2, 3], rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, rfl, ?_⟩
    intro k hk _ hout
    have hlt : k < 4 := hk
    have : k = 0 := by omega
    subst this
    rfl
  · intro i j _ hij hj _ _
    have hi3 : i ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> simp
  · intro k _ hku _
    interval_cases k <;> simp
  · intro k hkl hku _
    interval_cases k <;> simp

end Papers.arxiv_2505_13552
