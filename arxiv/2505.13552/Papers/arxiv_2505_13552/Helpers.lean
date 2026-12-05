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

public import Papers.arxiv_2505_13552.Defs

/-!
# Insertion Sort, Reversal, and `preSorted` Helpers (Sections 4–5, Appendices B–C)

This module formalizes the auxiliary routines used by Trade-off Wave Sort (Section 4, Listing 8;
Appendix B, `main.tex:441-465, 1001-1025`) and Adaptive Wave Sort (Section 5, Listing 9;
Appendix C, `main.tex:519-572, 1225-1285`) of Jia Xu Wei's
*New Sorting Algorithm Wave Sort (W-Sort)* (`arXiv:2505.13552`):

* `shiftInsert`: cyclic left shift placing `s[idx]` at `s[pos]`.
* `insertSortBinary`: binary-search insertion sort (Listing 8, Appendices B & C).
* `insertSortLinear`: linear-scan insertion sort (Listing 9) with exact `n - 1` comparison count
  on strictly ascending inputs.
* `reverseRange`: in-place slice reversal in exact `(end - start + 1) / 2` swaps.
* `preSorted`: longest monotone suffix detector (reversing antitone suffixes in place), with
  exact best-case `n - 1` comparison counts on sorted and reversed inputs.

## Main definitions

* `Papers.arxiv_2505_13552.InsertResult`, `Papers.arxiv_2505_13552.insertSortBinary`,
  `Papers.arxiv_2505_13552.insertSortLinear`
* `Papers.arxiv_2505_13552.ReverseResult`, `Papers.arxiv_2505_13552.reverseRange`
* `Papers.arxiv_2505_13552.PreSortedResult`, `Papers.arxiv_2505_13552.preSorted`
* `Papers.arxiv_2505_13552.VariantConfig`, `Papers.arxiv_2505_13552.runInsertSort`

## Main results

* `Papers.arxiv_2505_13552.insertSortBinary_permRange` and
  `Papers.arxiv_2505_13552.insertSortBinary_sorted`
* `Papers.arxiv_2505_13552.insertSortLinear_permRange`,
  `Papers.arxiv_2505_13552.insertSortLinear_sorted`, and
  `Papers.arxiv_2505_13552.insertSortLinear_strictMono`
* `Papers.arxiv_2505_13552.preSorted_permRange`,
  `Papers.arxiv_2505_13552.preSorted_sortedRange`,
  `Papers.arxiv_2505_13552.preSorted_sorted_lt_end`, and
  `Papers.arxiv_2505_13552.preSorted_antitone`
-/

public section

namespace Papers.arxiv_2505_13552

universe u

/-! ### Left-shift insertion primitive (`main.tex:456-463, 564-570, 1016-1023, 1276-1283`) -/

/-- Moves `s[idx]` to `s[pos]`, shifting `s[idx + 1 .. pos]` one position to the left. -/
@[expose] def shiftInsert {α : Type u} (s : Array α) (idx pos : ℕ)
    (hidx : idx ≤ pos) (hpos : pos < s.size) : Array α :=
  if pos = idx then s
  else
    Array.ofFn fun k : Fin s.size =>
      if h1 : idx ≤ k.val ∧ k.val < pos then s[k.val + 1]'(by omega)
      else if h2 : k.val = pos then s[idx]'(by omega)
      else s[k.val]'k.isLt

theorem shiftInsert_size {α : Type u} (s : Array α) (idx pos : ℕ)
    (hidx : idx ≤ pos) (hpos : pos < s.size) :
    (shiftInsert s idx pos hidx hpos).size = s.size := by
  unfold shiftInsert
  split_ifs <;> simp

theorem shiftInsert_get {α : Type u} (s : Array α) (idx pos : ℕ)
    (hidx : idx ≤ pos) (hpos : pos < s.size) (k : ℕ) (hk : k < s.size) :
    (shiftInsert s idx pos hidx hpos)[k]'(by rw [shiftInsert_size]; exact hk) =
      if h1 : idx ≤ k ∧ k < pos then s[k + 1]'(by omega)
      else if h2 : k = pos then s[idx]'(by omega)
      else s[k]'hk := by
  unfold shiftInsert
  by_cases heq : pos = idx
  · subst pos
    have hnot : ¬ (idx ≤ k ∧ k < idx) := by omega
    by_cases h2 : k = idx
    · subst h2; simp only [↓reduceIte, hnot, ↓reduceDIte]
    · simp only [↓reduceIte, hnot, h2, ↓reduceDIte]
  · simp only [heq, ↓reduceIte, Array.getElem_ofFn]

private def shiftInsertPerm (n idx pos : ℕ) (hidx : idx < pos) (hpos : pos < n) :
    Equiv.Perm (Fin n) where
  toFun k := ⟨if idx ≤ k.val ∧ k.val < pos then k.val + 1
    else if k.val = pos then idx else k.val, by
    have hk := k.isLt; split_ifs <;> omega⟩
  invFun k := ⟨if idx < k.val ∧ k.val ≤ pos then k.val - 1
    else if k.val = idx then pos else k.val, by
    have hk := k.isLt; split_ifs <;> omega⟩
  left_inv k := by
    ext; dsimp only; split_ifs <;> omega
  right_inv k := by
    ext; dsimp only; split_ifs <;> omega

theorem shiftInsert_permRange {α : Type u} (s : Array α) (idx pos : ℕ)
    (hidx : idx ≤ pos) (hpos : pos < s.size) :
    PermRange s (shiftInsert s idx pos hidx hpos) idx pos := by
  by_cases heq : pos = idx
  · have h : shiftInsert s idx pos hidx hpos = s := by unfold shiftInsert; simp [heq]
    rw [h]; exact permRange_refl s idx pos
  · have hlt : idx < pos := by omega
    refine ⟨?_, shiftInsert_size s idx pos hidx hpos, ?_⟩
    · refine perm_of_bijection (shiftInsert_size s idx pos hidx hpos)
        (shiftInsertPerm s.size idx pos hlt hpos) ?_
      intro i
      rw [shiftInsert_get s idx pos hidx hpos i.val i.isLt]
      dsimp only [shiftInsertPerm, Equiv.coe_fn_mk]
      split_ifs <;> rfl
    · intro k hk hk' hOut
      rw [shiftInsert_get s idx pos hidx hpos k hk]
      have h1 : ¬ (idx ≤ k ∧ k < pos) := by omega
      have h2 : k ≠ pos := by omega
      simp [h1, h2]

theorem shiftInsert_sorted {α : Type u} (rel : α → α → Prop)
    (s : Array α) (idx pos hi : ℕ)
    (hidx : idx ≤ pos) (hpos : pos ≤ hi) (hhi : hi < s.size)
    (hSorted : SortedRange rel s (idx + 1) hi)
    (hle : ∀ k, idx < k → (hk : k ≤ pos) → rel (s[k]'(by omega)) (s[idx]'(by omega)))
    (hge : ∀ k, pos < k → (hk : k ≤ hi) → rel (s[idx]'(by omega)) (s[k]'(by omega))) :
    SortedRange rel (shiftInsert s idx pos hidx (by omega)) idx hi := by
  intro i j h1 hij h2 hi' hj'
  rw [shiftInsert_size] at hi' hj'
  rw [shiftInsert_get s idx pos hidx (by omega) i hi',
      shiftInsert_get s idx pos hidx (by omega) j hj']
  split_ifs with h1i h1j h2j h2i h1j' h2j' h1j'' h2j''
  · exact hSorted (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hle (i + 1) (by omega) (by omega)
  · exact hSorted (i + 1) j (by omega) (by omega) h2 (by omega) hj'
  · omega
  · omega
  · exact hge j (by omega) h2
  · omega
  · omega
  · exact hSorted i j (by omega) hij h2 hi' hj'

/-! ### Binary and linear insertion sorts (`main.tex:441-465, 555-572, 1001-1025, 1261-1285`) -/

/-- Instrumented result of an insertion sort call. -/
@[ext]
structure InsertResult (α : Type u) where
  /-- Resulting array after insertion sort. -/
  arr : Array α
  /-- Number of element comparisons performed. -/
  comparisons : ℕ
  /-- Number of element moves (`blockSwap += m - sortedIndex + 1`). -/
  blockSwaps : ℕ
  deriving DecidableEq, Repr

/-- Binary search for the insertion target index of `s[idx]` in `(low, hi]`
(`main.tex:444-455, 1004-1015, 1264-1275`). Returns `(pos, comparisons)`. -/
def binaryInsertPos {α : Type u} (lt : α → α → Bool) (s : Array α)
    (idx low hi : ℕ) (hidx : idx ≤ low) (_hlo : low ≤ hi) (hhi : hi < s.size) : ℕ × ℕ :=
  if h : low < hi then
    let m := (low + hi + 1) / 2
    if lt (s[idx]'(by omega)) (s[m]'(by omega)) then
      let res := binaryInsertPos lt s idx low (m - 1) hidx (by omega) (by omega)
      (res.1, res.2 + 1)
    else
      let res := binaryInsertPos lt s idx m hi (by omega) (by omega) hhi
      (res.1, res.2 + 1)
  else
    (low, 0)
termination_by hi - low
decreasing_by all_goals omega

theorem binaryInsertPos_bounds {α : Type u} (lt : α → α → Bool) (s : Array α)
    (idx low hi : ℕ) (hidx : idx ≤ low) (hlo : low ≤ hi) (hhi : hi < s.size) :
    low ≤ (binaryInsertPos lt s idx low hi hidx hlo hhi).1 ∧
    (binaryInsertPos lt s idx low hi hidx hlo hhi).1 ≤ hi := by
  suffices h : ∀ d low hi (hidx : idx ≤ low) (hlo : low ≤ hi) (hhi : hi < s.size),
      hi - low = d →
      low ≤ (binaryInsertPos lt s idx low hi hidx hlo hhi).1 ∧
      (binaryInsertPos lt s idx low hi hidx hlo hhi).1 ≤ hi from
    h (hi - low) low hi hidx hlo hhi rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro low hi hidx hlo hhi hd
    by_cases hlt : low < hi
    · rw [binaryInsertPos]
      simp only [hlt, ↓reduceDIte]
      split_ifs
      · have hrec := ih ((low + hi + 1) / 2 - 1 - low) (by omega)
          low ((low + hi + 1) / 2 - 1) hidx (by omega) (by omega) rfl
        dsimp only; omega
      · have hrec := ih (hi - (low + hi + 1) / 2) (by omega)
          ((low + hi + 1) / 2) hi (by omega) (by omega) hhi rfl
        dsimp only; omega
    · rw [binaryInsertPos]
      simp only [hlt, ↓reduceDIte]
      omega

theorem binaryInsertPos_spec {α : Type u} (rel : α → α → Prop) [DecidableRel rel]
    [Std.Total rel] [IsTrans α rel]
    (s : Array α) (idx low hi upper : ℕ)
    (hidx : idx ≤ low) (hlo : low ≤ hi) (hhi : hi ≤ upper) (hup : upper < s.size)
    (hSorted : SortedRange rel s (idx + 1) upper)
    (hle : ∀ k, idx < k → k ≤ low → (hks : k < s.size) → rel (s[k]'hks) (s[idx]'(by omega)))
    (hge : ∀ k, hi < k → (hk : k ≤ upper) → rel (s[idx]'(by omega)) (s[k]'(by omega))) :
    let pos := (binaryInsertPos (StrictLtOf rel) s idx low hi hidx hlo (by omega)).1
    (∀ k, idx < k → k ≤ pos → (hks : k < s.size) → rel (s[k]'hks) (s[idx]'(by omega))) ∧
    (∀ k, pos < k → (hk : k ≤ upper) → rel (s[idx]'(by omega)) (s[k]'(by omega))) := by
  suffices h : ∀ d low hi (hidx : idx ≤ low) (hlo : low ≤ hi) (hhi : hi ≤ upper),
      hi - low = d →
      (∀ k, idx < k → k ≤ low → (hks : k < s.size) → rel (s[k]'hks) (s[idx]'(by omega))) →
      (∀ k, hi < k → (hk : k ≤ upper) → rel (s[idx]'(by omega)) (s[k]'(by omega))) →
      let pos := (binaryInsertPos (StrictLtOf rel) s idx low hi hidx hlo (by omega)).1
      (∀ k, idx < k → k ≤ pos → (hks : k < s.size) → rel (s[k]'hks) (s[idx]'(by omega))) ∧
      (∀ k, pos < k → (hk : k ≤ upper) → rel (s[idx]'(by omega)) (s[k]'(by omega))) from
    h (hi - low) low hi hidx hlo hhi rfl hle hge
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro low hi hidx hlo hhi hd hle hge
    dsimp only
    by_cases hlt : low < hi
    · rw [binaryInsertPos]
      simp only [hlt, ↓reduceDIte]
      split_ifs with hcmp
      · set m := (low + hi + 1) / 2
        have hrm : rel (s[idx]'(by omega)) (s[m]'(by omega)) := by
          have hnot : ¬ rel (s[m]'(by omega)) (s[idx]'(by omega)) :=
            (strictLtOf_eq_true_iff rel _ _).1 hcmp
          exact (Std.Total.total (r := rel) _ _).resolve_right hnot
        have hge' : ∀ k, m - 1 < k → (hk : k ≤ upper) →
            rel (s[idx]'(by omega)) (s[k]'(by omega)) := by
          intro k hk1 hk2
          by_cases hkm : k = m
          · subst hkm; exact hrm
          · exact IsTrans.trans _ _ _ hrm
              (hSorted m k (by omega) (by omega) hk2 (by omega) (by omega))
        exact ih (m - 1 - low) (by omega) low (m - 1) hidx (by omega) (by omega) rfl hle hge'
      · set m := (low + hi + 1) / 2
        have hrm : rel (s[m]'(by omega)) (s[idx]'(by omega)) := by
          have hfalse : StrictLtOf rel (s[idx]'(by omega)) (s[m]'(by omega)) = false :=
            Bool.eq_false_iff.2 hcmp
          have hnot := (strictLtOf_eq_true_iff rel (s[idx]'(by omega)) (s[m]'(by omega))).not.1
            (by rw [hfalse]; decide)
          exact not_not.1 hnot
        have hle' : ∀ k, idx < k → k ≤ m → (hks : k < s.size) →
            rel (s[k]'hks) (s[idx]'(by omega)) := by
          intro k hk1 hk2 hks
          by_cases hkm : k = m
          · subst hkm; exact hrm
          · exact IsTrans.trans _ _ _
              (hSorted k m (by omega) (by omega) (by omega) hks (by omega)) hrm
        exact ih (hi - m) (by omega) m hi (by omega) (by omega) hhi rfl hle' hge
    · have heq : low = hi := by omega
      subst hi
      rw [binaryInsertPos]
      simp only [lt_irrefl, ↓reduceDIte]
      exact ⟨hle, hge⟩

/-- Outer loop of binary insertion sort inserting indices `sortedStart - 1` down to `l` into
`[sortedStart, r]` (`main.tex:441-465, 1001-1025, 1261-1285`). -/
def insertSortBinaryLoop {α : Type u} (lt : α → α → Bool) (s : Array α)
    (l cur r : ℕ) (_hlc : l ≤ cur) (hcr : cur ≤ r) (hr : r < s.size) : InsertResult α :=
  if h : l < cur then
    let idx := cur - 1
    let bres := binaryInsertPos lt s idx idx r (le_refl idx) (by omega) hr
    let hb := binaryInsertPos_bounds lt s idx idx r (le_refl idx) (by omega) hr
    let s' := shiftInsert s idx bres.1 hb.1 (lt_of_le_of_lt hb.2 hr)
    let moves := if bres.1 = idx then 0 else bres.1 - idx + 1
    let res := insertSortBinaryLoop lt s' l idx r (by omega) (by omega)
      (by rw [shiftInsert_size]; exact hr)
    ⟨res.arr, bres.2 + res.comparisons, moves + res.blockSwaps⟩
  else
    ⟨s, 0, 0⟩
termination_by cur - l
decreasing_by omega

/-- Binary insertion sort (Listing 8, Appendices B & C): given a sorted suffix `[sortedStart, r]`,
sorts `[l, r]` in place. Setting `sortedStart = r` yields the 2-argument `insertSort(l, r)` of
Listing 8 and Appendix B. -/
@[expose] def insertSortBinary {α : Type u} (lt : α → α → Bool) (s : Array α)
    (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r)
    (hr : r < s.size) : InsertResult α :=
  insertSortBinaryLoop lt s l sortedStart r hls hsr hr

theorem insertSortBinaryLoop_permRange {α : Type u} (lt : α → α → Bool) (s : Array α)
    (l cur r : ℕ) (hlc : l ≤ cur) (hcr : cur ≤ r) (hr : r < s.size) :
    PermRange s (insertSortBinaryLoop lt s l cur r hlc hcr hr).arr l r := by
  induction d : cur - l generalizing s cur with
  | zero =>
    rw [insertSortBinaryLoop]
    have hnot : ¬ (l < cur) := by omega
    simp only [hnot, ↓reduceDIte]
    exact permRange_refl s l r
  | succ d ih =>
    have hlt : l < cur := by omega
    rw [insertSortBinaryLoop]
    simp only [hlt, ↓reduceDIte]
    let idx := cur - 1
    have hb := binaryInsertPos_bounds lt s idx idx r (le_refl idx) (by omega) hr
    have hp1 : PermRange s (shiftInsert s idx
        (binaryInsertPos lt s idx idx r (le_refl idx) (by omega) hr).1 hb.1 (by omega)) l r :=
      permRange_mono (shiftInsert_permRange s idx _ hb.1 (by omega)) (by omega) hb.2
    have hp2 := ih (shiftInsert s idx
        (binaryInsertPos lt s idx idx r (le_refl idx) (by omega) hr).1 hb.1 (by omega))
      idx (by omega) (by omega) (by rw [shiftInsert_size]; exact hr) (by omega)
    exact permRange_trans hp1 hp2

theorem insertSortBinary_permRange {α : Type u} (lt : α → α → Bool) (s : Array α)
    (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r) (hr : r < s.size) :
    PermRange s (insertSortBinary lt s l sortedStart r hls hsr hr).arr l r :=
  insertSortBinaryLoop_permRange lt s l sortedStart r hls hsr hr

theorem insertSortBinary_size {α : Type u} (lt : α → α → Bool) (s : Array α)
    (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r) (hr : r < s.size) :
    (insertSortBinary lt s l sortedStart r hls hsr hr).arr.size = s.size :=
  (insertSortBinary_permRange lt s l sortedStart r hls hsr hr).2.1

theorem insertSortBinary_sorted {α : Type u} (rel : α → α → Prop) [DecidableRel rel]
    [Std.Total rel] [IsTrans α rel]
    (s : Array α) (l sortedStart r : ℕ)
    (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r) (hr : r < s.size)
    (hSorted : SortedRange rel s sortedStart r) :
    SortedRange rel (insertSortBinary (StrictLtOf rel) s l sortedStart r hls hsr hr).arr l r := by
  unfold insertSortBinary
  induction d : sortedStart - l generalizing s sortedStart with
  | zero =>
    have heq : sortedStart = l := by omega
    subst heq
    rw [insertSortBinaryLoop]
    simp only [lt_irrefl, ↓reduceDIte]
    exact hSorted
  | succ d ih =>
    have hlt : l < sortedStart := by omega
    rw [insertSortBinaryLoop]
    simp only [hlt, ↓reduceDIte]
    let idx := sortedStart - 1
    have hb := binaryInsertPos_bounds (StrictLtOf rel) s idx idx r (le_refl idx) (by omega) hr
    have hSidx : SortedRange rel s (idx + 1) r := by
      have : idx + 1 = sortedStart := by omega
      rwa [this]
    have hspec := binaryInsertPos_spec rel s idx idx r r (le_refl idx) (by omega) (le_refl r) hr
      hSidx (fun k hk1 hk2 _ => by omega) (fun k hk1 hk2 => by omega)
    have hS' : SortedRange rel (shiftInsert s idx
        (binaryInsertPos (StrictLtOf rel) s idx idx r (le_refl idx) (by omega) hr).1
        hb.1 (by omega)) idx r :=
      shiftInsert_sorted rel s idx _ r hb.1 hb.2 hr hSidx
        (fun k hk1 hk2 => hspec.1 k hk1 hk2 (by omega)) hspec.2
    exact ih _ idx (by omega) (by omega) (by rw [shiftInsert_size]; exact hr) hS' (by omega)

/-- Linear scan for insertion target index in Listing 9 (`main.tex:558-563`). -/
def linearInsertPos {α : Type u} (lt : α → α → Bool) (s : Array α)
    (idx i r : ℕ) (hidx : idx ≤ i) (_hir : i ≤ r) (hr : r < s.size) : ℕ × ℕ :=
  if h : i < r then
    if lt (s[idx]'(by omega)) (s[i + 1]'(by omega)) then
      (i, 1)
    else
      let res := linearInsertPos lt s idx (i + 1) r (by omega) (by omega) hr
      (res.1, res.2 + 1)
  else
    (i, 0)
termination_by r - i
decreasing_by omega

theorem linearInsertPos_bounds {α : Type u} (lt : α → α → Bool) (s : Array α)
    (idx i r : ℕ) (hidx : idx ≤ i) (hir : i ≤ r) (hr : r < s.size) :
    i ≤ (linearInsertPos lt s idx i r hidx hir hr).1 ∧
    (linearInsertPos lt s idx i r hidx hir hr).1 ≤ r := by
  induction d : r - i generalizing i with
  | zero =>
    rw [linearInsertPos]
    have hnot : ¬ (i < r) := by omega
    simp only [hnot, ↓reduceDIte]
    omega
  | succ d ih =>
    have hlt : i < r := by omega
    rw [linearInsertPos]
    simp only [hlt, ↓reduceDIte]
    split_ifs
    · dsimp only; omega
    · have hrec := ih (i + 1) (by omega) (by omega) (by omega)
      dsimp only; omega

theorem linearInsertPos_spec {α : Type u} (rel : α → α → Prop) [DecidableRel rel]
    [Std.Total rel] [IsTrans α rel]
    (s : Array α) (idx i r : ℕ)
    (hidx : idx ≤ i) (hir : i ≤ r) (hr : r < s.size)
    (hSorted : SortedRange rel s (idx + 1) r)
    (hle : ∀ k, idx < k → k ≤ i → (hks : k < s.size) → rel (s[k]'hks) (s[idx]'(by omega))) :
    let pos := (linearInsertPos (StrictLtOf rel) s idx i r hidx hir hr).1
    (∀ k, idx < k → k ≤ pos → (hks : k < s.size) → rel (s[k]'hks) (s[idx]'(by omega))) ∧
    (∀ k, pos < k → (hk : k ≤ r) → rel (s[idx]'(by omega)) (s[k]'(by omega))) := by
  induction d : r - i generalizing i with
  | zero =>
    dsimp only
    have heq : i = r := by omega
    subst i
    rw [linearInsertPos]
    simp only [lt_irrefl, ↓reduceDIte]
    exact ⟨hle, fun k hk1 hk2 => by omega⟩
  | succ d ih =>
    dsimp only
    have hlt : i < r := by omega
    rw [linearInsertPos]
    simp only [hlt, ↓reduceDIte]
    by_cases hcmp : StrictLtOf rel (s[idx]'(by omega)) (s[i + 1]'(by omega)) = true
    · simp only [hcmp, ↓reduceIte]
      have hri : rel (s[idx]'(by omega)) (s[i + 1]'(by omega)) := by
        have hnot : ¬ rel (s[i + 1]'(by omega)) (s[idx]'(by omega)) :=
          (strictLtOf_eq_true_iff rel _ _).1 hcmp
        exact (Std.Total.total (r := rel) _ _).resolve_right hnot
      refine ⟨hle, fun k hk1 hk2 => ?_⟩
      by_cases hki : k = i + 1
      · subst hki; exact hri
      · exact IsTrans.trans _ _ _ hri
          (hSorted (i + 1) k (by omega) (by omega) hk2 (by omega) (by omega))
    · simp only [hcmp]
      have hri : rel (s[i + 1]'(by omega)) (s[idx]'(by omega)) := by
        have hfalse : StrictLtOf rel (s[idx]'(by omega)) (s[i + 1]'(by omega)) = false :=
          Bool.eq_false_iff.2 hcmp
        have hnot := (strictLtOf_eq_true_iff rel (s[idx]'(by omega)) (s[i + 1]'(by omega))).not.1
          (by rw [hfalse]; decide)
        exact not_not.1 hnot
      have hle' : ∀ k, idx < k → k ≤ i + 1 → (hks : k < s.size) →
          rel (s[k]'hks) (s[idx]'(by omega)) := by
        intro k hk1 hk2 hks
        by_cases hki : k = i + 1
        · subst hki; exact hri
        · exact hle k hk1 (by omega) hks
      exact ih (i + 1) (by omega) (by omega) hle' (by omega)

/-- Outer loop of linear insertion sort (Listing 9, `main.tex:555-572`). -/
def insertSortLinearLoop {α : Type u} (lt : α → α → Bool) (s : Array α)
    (l cur r : ℕ) (_hlc : l ≤ cur) (hcr : cur ≤ r) (hr : r < s.size) : InsertResult α :=
  if h : l < cur then
    let idx := cur - 1
    let bres := linearInsertPos lt s idx idx r (le_refl idx) (by omega) hr
    let hb := linearInsertPos_bounds lt s idx idx r (le_refl idx) (by omega) hr
    let s' := shiftInsert s idx bres.1 hb.1 (lt_of_le_of_lt hb.2 hr)
    let moves := if bres.1 = idx then 0 else bres.1 - idx + 1
    let res := insertSortLinearLoop lt s' l idx r (by omega) (by omega)
      (by rw [shiftInsert_size]; exact hr)
    ⟨res.arr, bres.2 + res.comparisons, moves + res.blockSwaps⟩
  else
    ⟨s, 0, 0⟩
termination_by cur - l
decreasing_by omega

/-- Linear insertion sort (Listing 9, `main.tex:555-572`). -/
@[expose] def insertSortLinear {α : Type u} (lt : α → α → Bool) (s : Array α)
    (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r)
    (hr : r < s.size) : InsertResult α :=
  insertSortLinearLoop lt s l sortedStart r hls hsr hr

theorem insertSortLinear_permRange {α : Type u} (lt : α → α → Bool) (s : Array α)
    (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r) (hr : r < s.size) :
    PermRange s (insertSortLinear lt s l sortedStart r hls hsr hr).arr l r := by
  unfold insertSortLinear
  induction d : sortedStart - l generalizing s sortedStart with
  | zero =>
    rw [insertSortLinearLoop]
    have hnot : ¬ (l < sortedStart) := by omega
    simp only [hnot, ↓reduceDIte]
    exact permRange_refl s l r
  | succ d ih =>
    have hlt : l < sortedStart := by omega
    rw [insertSortLinearLoop]
    simp only [hlt, ↓reduceDIte]
    let idx := sortedStart - 1
    have hb := linearInsertPos_bounds lt s idx idx r (le_refl idx) (by omega) hr
    have hp1 : PermRange s (shiftInsert s idx
        (linearInsertPos lt s idx idx r (le_refl idx) (by omega) hr).1 hb.1 (by omega)) l r :=
      permRange_mono (shiftInsert_permRange s idx _ hb.1 (by omega)) (by omega) hb.2
    have hp2 := ih (shiftInsert s idx
        (linearInsertPos lt s idx idx r (le_refl idx) (by omega) hr).1 hb.1 (by omega))
      idx (by omega) (by omega) (by rw [shiftInsert_size]; exact hr) (by omega)
    exact permRange_trans hp1 hp2

theorem insertSortLinear_size {α : Type u} (lt : α → α → Bool) (s : Array α)
    (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r) (hr : r < s.size) :
    (insertSortLinear lt s l sortedStart r hls hsr hr).arr.size = s.size :=
  (insertSortLinear_permRange lt s l sortedStart r hls hsr hr).2.1

theorem insertSortLinear_sorted {α : Type u} (rel : α → α → Prop) [DecidableRel rel]
    [Std.Total rel] [IsTrans α rel]
    (s : Array α) (l sortedStart r : ℕ)
    (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r) (hr : r < s.size)
    (hSorted : SortedRange rel s sortedStart r) :
    SortedRange rel (insertSortLinear (StrictLtOf rel) s l sortedStart r hls hsr hr).arr l r := by
  unfold insertSortLinear
  induction d : sortedStart - l generalizing s sortedStart with
  | zero =>
    have heq : sortedStart = l := by omega
    subst heq
    rw [insertSortLinearLoop]
    simp only [lt_irrefl, ↓reduceDIte]
    exact hSorted
  | succ d ih =>
    have hlt : l < sortedStart := by omega
    rw [insertSortLinearLoop]
    simp only [hlt, ↓reduceDIte]
    let idx := sortedStart - 1
    have hb := linearInsertPos_bounds (StrictLtOf rel) s idx idx r (le_refl idx) (by omega) hr
    have hSidx : SortedRange rel s (idx + 1) r := by
      have : idx + 1 = sortedStart := by omega
      rwa [this]
    have hspec := linearInsertPos_spec rel s idx idx r (le_refl idx) (by omega) hr
      hSidx (fun k hk1 hk2 _ => by omega)
    have hS' : SortedRange rel (shiftInsert s idx
        (linearInsertPos (StrictLtOf rel) s idx idx r (le_refl idx) (by omega) hr).1
        hb.1 (by omega)) idx r :=
      shiftInsert_sorted rel s idx _ r hb.1 hb.2 hr hSidx
        (fun k hk1 hk2 => hspec.1 k hk1 hk2 (by omega)) hspec.2
    exact ih _ idx (by omega) (by omega) (by rw [shiftInsert_size]; exact hr) hS' (by omega)

/-- On any strictly ascending slice (`lt s[k] s[k + 1] = true` for `l ≤ k < r`), linear insertion
sort leaves `s` unchanged, makes **exact** `sortedStart - l` comparisons, and performs `0`
element shifts. -/
theorem insertSortLinear_strictMono {α : Type u} (lt : α → α → Bool) (s : Array α)
    (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r) (hr : r < s.size)
    (hstrict : ∀ k, l ≤ k → (hk : k < r) → lt (s[k]'(by omega)) (s[k + 1]'(by omega)) = true) :
    insertSortLinear lt s l sortedStart r hls hsr hr = ⟨s, sortedStart - l, 0⟩ := by
  unfold insertSortLinear
  induction d : sortedStart - l generalizing sortedStart with
  | zero =>
    rw [insertSortLinearLoop]
    have hnot : ¬ (l < sortedStart) := by omega
    simp [hnot]
  | succ d ih =>
    have hlt : l < sortedStart := by omega
    rw [insertSortLinearLoop]
    simp only [hlt, ↓reduceDIte]
    have hpos : ∀ h1 h2, linearInsertPos lt s (sortedStart - 1) (sortedStart - 1) r h1 h2 hr =
        (sortedStart - 1, 1) := fun h1 h2 => by
      rw [linearInsertPos]
      have hlt' : sortedStart - 1 < r := by omega
      have hcmp := hstrict (sortedStart - 1) (by omega) hlt'
      simp only [hlt', ↓reduceDIte, hcmp, ↓reduceIte]
    have hsh : ∀ h1 h2, shiftInsert s (sortedStart - 1) (sortedStart - 1) h1 h2 = s :=
      fun _ _ => by unfold shiftInsert; simp
    have hrec := ih (sortedStart - 1) (by omega) (by omega) hstrict (by omega)
    simp only [hpos, hsh, ↓reduceIte, Nat.zero_add]
    rw [hrec]
    simp only [InsertResult.mk.injEq, true_and, and_true]
    omega

/-! ### In-place reversal and `preSorted` detection (`main.tex:519-553, 1225-1259`) -/

/-- Instrumented result of `reverseRange`. -/
@[ext]
structure ReverseResult (α : Type u) where
  /-- Reversed array. -/
  arr : Array α
  /-- Number of element swaps performed (`(endIdx - start + 1) / 2`). -/
  swaps : ℕ
  deriving DecidableEq, Repr

/-- In-place reversal of closed slice `[start, endIdx]` (`main.tex:545-553, 1251-1259`),
performing exact `(endIdx - start + 1) / 2` swaps. -/
@[expose] def reverseRange {α : Type u} (s : Array α) (start endIdx : ℕ)
    (_h1 : start ≤ endIdx) (h2 : endIdx < s.size) : ReverseResult α :=
  ⟨Array.ofFn fun k : Fin s.size =>
      if h : start ≤ k.val ∧ k.val ≤ endIdx then s[start + endIdx - k.val]'(by omega)
      else s[k.val]'k.isLt,
    (endIdx - start + 1) / 2⟩

theorem reverseRange_size {α : Type u} (s : Array α) (start endIdx : ℕ)
    (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    (reverseRange s start endIdx h1 h2).arr.size = s.size := by
  simp [reverseRange]

theorem reverseRange_get {α : Type u} (s : Array α) (start endIdx : ℕ)
    (h1 : start ≤ endIdx) (h2 : endIdx < s.size) (k : ℕ) (hk : k < s.size) :
    (reverseRange s start endIdx h1 h2).arr[k]'(by rw [reverseRange_size]; exact hk) =
      if h : start ≤ k ∧ k ≤ endIdx then s[start + endIdx - k]'(by omega) else s[k]'hk := by
  simp [reverseRange, Array.getElem_ofFn]

private def reversePerm (n start endIdx : ℕ) (_h1 : start ≤ endIdx) (h2 : endIdx < n) :
    Equiv.Perm (Fin n) where
  toFun k := ⟨if start ≤ k.val ∧ k.val ≤ endIdx then start + endIdx - k.val else k.val, by
    have := k.isLt; split_ifs <;> omega⟩
  invFun k := ⟨if start ≤ k.val ∧ k.val ≤ endIdx then start + endIdx - k.val else k.val, by
    have := k.isLt; split_ifs <;> omega⟩
  left_inv k := by ext; dsimp only; split_ifs <;> omega
  right_inv k := by ext; dsimp only; split_ifs <;> omega

theorem reverseRange_permRange {α : Type u} (s : Array α) (start endIdx : ℕ)
    (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    PermRange s (reverseRange s start endIdx h1 h2).arr start endIdx := by
  refine ⟨?_, reverseRange_size s start endIdx h1 h2, ?_⟩
  · refine perm_of_bijection (reverseRange_size s start endIdx h1 h2)
      (reversePerm s.size start endIdx h1 h2) ?_
    intro i
    rw [reverseRange_get s start endIdx h1 h2 i.val i.isLt]
    dsimp only [reversePerm, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  · intro k hk hk' hOut
    rw [reverseRange_get s start endIdx h1 h2 k hk]
    have hnot : ¬ (start ≤ k ∧ k ≤ endIdx) := by omega
    simp [hnot]

theorem reverseRange_sorted_of_antitone {α : Type u} (rel : α → α → Prop)
    (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size)
    (hanti : ∀ a b (ha : a < s.size) (hb : b < s.size),
      start ≤ a → a < b → b ≤ endIdx → rel (s[b]'hb) (s[a]'ha)) :
    SortedRange rel (reverseRange s start endIdx h1 h2).arr start endIdx := by
  intro i j hsi hij hje hi hj
  rw [reverseRange_size] at hi hj
  rw [reverseRange_get s start endIdx h1 h2 i hi, reverseRange_get s start endIdx h1 h2 j hj]
  have h1i : start ≤ i ∧ i ≤ endIdx := ⟨hsi, by omega⟩
  have h1j : start ≤ j ∧ j ≤ endIdx := ⟨by omega, hje⟩
  simp only [h1i, h1j, and_self, ↓reduceDIte]
  exact hanti (start + endIdx - j) (start + endIdx - i) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Instrumented result of `preSorted` (`main.tex:519-543, 1225-1249`). -/
@[ext]
structure PreSortedResult (α : Type u) where
  /-- Resulting array (possibly reversed on `[sortedStart, endIdx]`). -/
  arr : Array α
  /-- Start index of the detected sorted suffix `[sortedStart, endIdx]`. -/
  sortedStart : ℕ
  /-- Number of element comparisons performed. -/
  comparisons : ℕ
  /-- Number of element swaps performed by `reverse`. -/
  swaps : ℕ
  deriving DecidableEq, Repr

/-- Loop body of `preSorted` (`main.tex:519-543, 1225-1249`). -/
def preSortedAux {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx i : ℕ) (du : Bool)
    (hsi : start ≤ i) (hie : i ≤ endIdx) (he : endIdx < s.size) : PreSortedResult α :=
  if h : start < i then
    match du with
    | true =>
      if lt (s[i]'(by omega)) (s[i - 1]'(by omega)) then
        ⟨s, i, 1, 0⟩
      else
        let res := preSortedAux lt s start endIdx (i - 1) true (by omega) (by omega) he
        ⟨res.arr, res.sortedStart, res.comparisons + 1, res.swaps⟩
    | false =>
      if lt (s[i - 1]'(by omega)) (s[i]'(by omega)) then
        if i = endIdx then
          let res := preSortedAux lt s start endIdx (i - 1) true (by omega) (by omega) he
          ⟨res.arr, res.sortedStart, res.comparisons + 1, res.swaps⟩
        else
          let rev := reverseRange s i endIdx hie he
          ⟨rev.arr, i, 1, rev.swaps⟩
      else
        let res := preSortedAux lt s start endIdx (i - 1) false (by omega) (by omega) he
        ⟨res.arr, res.sortedStart, res.comparisons + 1, res.swaps⟩
  else
    if du then
      ⟨s, start, 0, 0⟩
    else
      let rev := reverseRange s start endIdx (by omega) he
      ⟨rev.arr, start, 0, rev.swaps⟩
termination_by i - start
decreasing_by all_goals omega

/-- Longest monotone suffix detector `preSorted(start, end)` (`main.tex:519-543, 1225-1249`). -/
@[expose] def preSorted {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) : PreSortedResult α :=
  preSortedAux lt s start endIdx endIdx false h1 (le_refl endIdx) h2

theorem preSortedAux_spec {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx i : ℕ) (du : Bool)
    (hsi : start ≤ i) (hie : i ≤ endIdx) (he : endIdx < s.size) :
    let res := preSortedAux lt s start endIdx i du hsi hie he
    start ≤ res.sortedStart ∧ res.sortedStart ≤ endIdx ∧
    PermRange s res.arr start endIdx := by
  induction d : i - start generalizing i du with
  | zero =>
    dsimp only
    rw [preSortedAux]
    have hnot : ¬ (start < i) := by omega
    simp only [hnot, ↓reduceDIte]
    cases du with
    | true =>
      simp only [↓reduceIte]
      exact ⟨le_refl start, by omega, permRange_refl s start endIdx⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨le_refl start, by omega, reverseRange_permRange s start endIdx (by omega) he⟩
  | succ d ih =>
    dsimp only
    have hlt : start < i := by omega
    rw [preSortedAux]
    simp only [hlt, ↓reduceDIte]
    cases du with
    | true =>
      dsimp only
      split_ifs
      · exact ⟨hsi, hie, permRange_refl s start endIdx⟩
      · exact ih (i - 1) true (by omega) (by omega) (by omega)
    | false =>
      dsimp only
      split_ifs
      · exact ih (i - 1) true (by omega) (by omega) (by omega)
      · exact ⟨hsi, hie,
          permRange_mono (reverseRange_permRange s i endIdx hie he) hsi (le_refl endIdx)⟩
      · exact ih (i - 1) false (by omega) (by omega) (by omega)

theorem preSorted_bounds {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    start ≤ (preSorted lt s start endIdx h1 h2).sortedStart ∧
    (preSorted lt s start endIdx h1 h2).sortedStart ≤ endIdx :=
  let h := preSortedAux_spec lt s start endIdx endIdx false h1 (le_refl endIdx) h2
  ⟨h.1, h.2.1⟩

theorem preSorted_permRange {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    PermRange s (preSorted lt s start endIdx h1 h2).arr start endIdx :=
  (preSortedAux_spec lt s start endIdx endIdx false h1 (le_refl endIdx) h2).2.2

theorem preSorted_size {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    (preSorted lt s start endIdx h1 h2).arr.size = s.size :=
  (preSorted_permRange lt s start endIdx h1 h2).2.1

theorem preSortedAux_sortedRange {α : Type u} (rel : α → α → Prop) [DecidableRel rel]
    [Std.Total rel] [IsTrans α rel]
    (s : Array α) (start endIdx i : ℕ) (du : Bool)
    (hsi : start ≤ i) (hie : i ≤ endIdx) (he : endIdx < s.size)
    (hinv : if du then SortedRange rel s i endIdx
      else ∀ a b (ha : a < s.size) (hb : b < s.size),
        i ≤ a → a < b → b ≤ endIdx → rel (s[b]'hb) (s[a]'ha)) :
    let res := preSortedAux (StrictLtOf rel) s start endIdx i du hsi hie he
    SortedRange rel res.arr res.sortedStart endIdx := by
  induction d : i - start generalizing i du with
  | zero =>
    dsimp only
    have heq : i = start := by omega
    subst i
    rw [preSortedAux]
    simp only [lt_irrefl, ↓reduceDIte]
    cases du with
    | true => simpa using hinv
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hinv ⊢
      exact reverseRange_sorted_of_antitone rel s start endIdx hie he hinv
  | succ d ih =>
    dsimp only
    have hlt : start < i := by omega
    rw [preSortedAux]
    simp only [hlt, ↓reduceDIte]
    cases du with
    | true =>
      dsimp only
      simp only [↓reduceIte] at hinv
      by_cases hcmp : StrictLtOf rel (s[i]'(by omega)) (s[i - 1]'(by omega)) = true
      · simp only [hcmp, ↓reduceIte]
        exact hinv
      · simp only [hcmp]
        have hstep : rel (s[i - 1]'(by omega)) (s[i]'(by omega)) := by
          have hfalse : StrictLtOf rel (s[i]'(by omega)) (s[i - 1]'(by omega)) = false :=
            Bool.eq_false_iff.2 hcmp
          have hnot := (strictLtOf_eq_true_iff rel (s[i]'(by omega)) (s[i - 1]'(by omega))).not.1
            (by rw [hfalse]; decide)
          exact not_not.1 hnot
        have hinv' : SortedRange rel s (i - 1) endIdx := by
          intro a b h1 hab h2 ha hb
          by_cases ha_eq : a = i - 1
          · subst ha_eq
            by_cases hb_eq : b = i
            · subst hb_eq; exact hstep
            · exact IsTrans.trans _ _ _ hstep
                (hinv i b (le_refl i) (by omega) h2 (by omega) hb)
          · exact hinv a b (by omega) hab h2 ha hb
        exact ih (i - 1) true (by omega) (by omega) (by simpa using hinv') (by omega)
    | false =>
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte] at hinv
      by_cases hcmp : StrictLtOf rel (s[i - 1]'(by omega)) (s[i]'(by omega)) = true
      · simp only [hcmp, ↓reduceIte]
        by_cases hEnd : i = endIdx
        · subst hEnd
          simp only [↓reduceIte]
          have hstep : rel (s[i - 1]'(by omega)) (s[i]'he) := by
            have hnot : ¬ rel (s[i]'he) (s[i - 1]'(by omega)) :=
              (strictLtOf_eq_true_iff rel _ _).1 hcmp
            exact (Std.Total.total (r := rel) _ _).resolve_right hnot
          have hinv' : SortedRange rel s (i - 1) i := by
            intro a b h1 hab h2 ha hb
            have ha' : a = i - 1 := by omega
            have hb' : b = i := by omega
            subst ha' hb'; exact hstep
          exact ih (i - 1) true (by omega) (by omega) (by simpa using hinv') (by omega)
        · simp only [hEnd, ↓reduceIte]
          exact reverseRange_sorted_of_antitone rel s i endIdx hie he hinv
      · simp only [hcmp]
        have hstep : rel (s[i]'(by omega)) (s[i - 1]'(by omega)) := by
          have hfalse : StrictLtOf rel (s[i - 1]'(by omega)) (s[i]'(by omega)) = false :=
            Bool.eq_false_iff.2 hcmp
          have hnot := (strictLtOf_eq_true_iff rel (s[i - 1]'(by omega)) (s[i]'(by omega))).not.1
            (by rw [hfalse]; decide)
          exact not_not.1 hnot
        have hinv' : ∀ a b (ha : a < s.size) (hb : b < s.size),
            i - 1 ≤ a → a < b → b ≤ endIdx → rel (s[b]'hb) (s[a]'ha) := by
          intro a b ha hb h1 hab h2
          by_cases ha_eq : a = i - 1
          · subst ha_eq
            by_cases hb_eq : b = i
            · subst hb_eq; exact hstep
            · exact IsTrans.trans _ _ _
                (hinv i b (by omega) hb (le_refl i) (by omega) h2) hstep
          · exact hinv a b ha hb (by omega) hab h2
        exact ih (i - 1) false (by omega) (by omega) (by simpa using hinv') (by omega)

theorem preSorted_sortedRange {α : Type u} (rel : α → α → Prop) [DecidableRel rel]
    [Std.Total rel] [IsTrans α rel]
    (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    let res := preSorted (StrictLtOf rel) s start endIdx h1 h2
    SortedRange rel res.arr res.sortedStart endIdx :=
  preSortedAux_sortedRange rel s start endIdx endIdx false h1 (le_refl endIdx) h2
    (by simp only [Bool.false_eq_true, ↓reduceIte]; intro a b _ _ h1' hab h2'; omega)

/-- Exact best-case behavior of `preSorted` on ascending sequences (`lt s[endIdx - 1] s[endIdx]`
and no adjacent inversion `lt s[i] s[i - 1]`): returns `start` with `s` unchanged, exact
`endIdx - start` comparisons, and `0` swaps. -/
theorem preSorted_sorted_lt_end {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start < endIdx) (h2 : endIdx < s.size)
    (hend : lt (s[endIdx - 1]'(by omega)) (s[endIdx]'h2) = true)
    (hord : ∀ i, start < i → (hi : i ≤ endIdx) →
      lt (s[i]'(by omega)) (s[i - 1]'(by omega)) = false) :
    preSorted lt s start endIdx (le_of_lt h1) h2 = ⟨s, start, endIdx - start, 0⟩ := by
  have aux : ∀ d i (hsi : start ≤ i) (hie : i ≤ endIdx), i - start = d →
      preSortedAux lt s start endIdx i true hsi hie h2 = ⟨s, start, d, 0⟩ := by
    intro d
    induction d with
    | zero =>
      intro i hsi hie hd
      rw [preSortedAux]
      have hnot : ¬ (start < i) := by omega
      simp [hnot]
    | succ d ih =>
      intro i hsi hie hd
      rw [preSortedAux]
      have hlt : start < i := by omega
      have hcmp := hord i hlt hie
      simp only [hlt, ↓reduceDIte, hcmp, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i - 1) (by omega) (by omega) (by omega)]
  rw [preSorted, preSortedAux]
  simp only [h1, ↓reduceDIte, hend, ↓reduceIte]
  rw [aux (endIdx - 1 - start) (endIdx - 1) (by omega) (by omega) rfl]
  simp only [PreSortedResult.mk.injEq, true_and, and_true]
  omega

/-- Exact best-case behavior of `preSorted` on non-increasing (antitone) sequences
(`lt s[i - 1] s[i] = false` for all `start < i ≤ endIdx`): reverses `[start, endIdx]` in exact
`endIdx - start` comparisons and `(endIdx - start + 1) / 2` swaps. -/
theorem preSorted_antitone {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size)
    (hanti : ∀ i, start < i → (hi : i ≤ endIdx) →
      lt (s[i - 1]'(by omega)) (s[i]'(by omega)) = false) :
    preSorted lt s start endIdx h1 h2 =
      ⟨(reverseRange s start endIdx h1 h2).arr, start,
        endIdx - start, (endIdx - start + 1) / 2⟩ := by
  have aux : ∀ d i (hsi : start ≤ i) (hie : i ≤ endIdx), i - start = d →
      preSortedAux lt s start endIdx i false hsi hie h2 =
        ⟨(reverseRange s start endIdx h1 h2).arr, start, d, (endIdx - start + 1) / 2⟩ := by
    intro d
    induction d with
    | zero =>
      intro i hsi hie hd
      rw [preSortedAux]
      have hnot : ¬ (start < i) := by omega
      simp [hnot, reverseRange]
    | succ d ih =>
      intro i hsi hie hd
      rw [preSortedAux]
      have hlt : start < i := by omega
      have hcmp := hanti i hlt hie
      simp only [hlt, ↓reduceDIte, hcmp, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i - 1) (by omega) (by omega) (by omega)]
  exact aux (endIdx - start) endIdx h1 (le_refl endIdx) rfl

/-! ### Variant configuration and insertion-sort dispatcher -/

/-- Configuration selecting between Trade-off (Listing 8 / Appendix B), Adaptive (Appendix C),
and Adaptive-Linear (Listing 9) Wave Sort variants. -/
@[ext]
structure VariantConfig where
  /-- Enable `preSorted` suffix detection in `upwave` (`false` = Trade-off, `true` = Adaptive). -/
  usePreSorted : Bool
  /-- Use binary (`true`, Appendices B & C) vs. linear (`false`, Listing 9) insertion sort. -/
  useBinaryInsert : Bool
  deriving DecidableEq, Repr

/-- Dispatches to binary (`Appendix B / C`) or linear (`Listing 9`) insertion sort. -/
@[expose] def runInsertSort {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool) (s : Array α)
    (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r)
    (hr : r < s.size) : InsertResult α :=
  if cfg.useBinaryInsert then
    insertSortBinary lt s l sortedStart r hls hsr hr
  else
    insertSortLinear lt s l sortedStart r hls hsr hr

/-- `runInsertSort` dispatches to `insertSortBinary` when `useBinaryInsert = true`. -/
theorem runInsertSort_binary {α : Type u} (usePre : Bool) (lt : α → α → Bool) (s : Array α)
    (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r) (hr : r < s.size) :
    runInsertSort ⟨usePre, true⟩ lt s l sortedStart r hls hsr hr =
      insertSortBinary lt s l sortedStart r hls hsr hr := rfl

/-- `runInsertSort` dispatches to `insertSortLinear` when `useBinaryInsert = false`. -/
theorem runInsertSort_linear {α : Type u} (usePre : Bool) (lt : α → α → Bool) (s : Array α)
    (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r) (hr : r < s.size) :
    runInsertSort ⟨usePre, false⟩ lt s l sortedStart r hls hsr hr =
      insertSortLinear lt s l sortedStart r hls hsr hr := rfl

theorem runInsertSort_permRange {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool)
    (s : Array α) (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r)
    (hr : r < s.size) :
    PermRange s (runInsertSort cfg lt s l sortedStart r hls hsr hr).arr l r := by
  unfold runInsertSort
  split_ifs
  · exact insertSortBinary_permRange ..
  · exact insertSortLinear_permRange ..

theorem runInsertSort_size {α : Type u} (cfg : VariantConfig) (lt : α → α → Bool)
    (s : Array α) (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r)
    (hr : r < s.size) :
    (runInsertSort cfg lt s l sortedStart r hls hsr hr).arr.size = s.size :=
  (runInsertSort_permRange cfg lt s l sortedStart r hls hsr hr).2.1

theorem runInsertSort_sorted {α : Type u} (cfg : VariantConfig) (rel : α → α → Prop)
    [DecidableRel rel] [Std.Total rel] [IsTrans α rel]
    (s : Array α) (l sortedStart r : ℕ) (hls : l ≤ sortedStart) (hsr : sortedStart ≤ r)
    (hr : r < s.size) (hSorted : SortedRange rel s sortedStart r) :
    SortedRange rel (runInsertSort cfg (StrictLtOf rel) s l sortedStart r hls hsr hr).arr l r := by
  unfold runInsertSort
  split_ifs
  · exact insertSortBinary_sorted rel s l sortedStart r hls hsr hr hSorted
  · exact insertSortLinear_sorted rel s l sortedStart r hls hsr hr hSorted

end Papers.arxiv_2505_13552
