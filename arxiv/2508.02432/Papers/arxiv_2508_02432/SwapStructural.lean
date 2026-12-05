module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_02432.InitialCycleProps

/-!
# Inner While-Loop Swap Chains and Structural Swap/Order Invariants

This module analyzes the inner `while` loop (`alg1While2WithPairs` / `alg1While2`) of Algorithm 1
from Section 3.2 of Kevin Liu, *Descent sets of cyclic permutations in types B and D*
(`arXiv:2508.02432`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.02432».UnchangedOutsideSwapped`,
  `Papers.«arxiv-2508.02432».unchangedOutsideSwapped_self`,
  `Papers.«arxiv-2508.02432».unchangedOutsideSwapped_alg1While2WithPairs`: invariance outside the
  cumulative swapped set.
- `Papers.«arxiv-2508.02432».evalSigned_cycleDecompToSignedPerm_swapEntries`: exact evaluation
  formula after `swapEntries`.
- `Papers.«arxiv-2508.02432».alg1While2WithPairs_chain`,
  `Papers.«arxiv-2508.02432».alg1While2_continued_swaps`: trajectory and termination criterion
  (`\label{lem:continued_swaps}`).
- `Papers.«arxiv-2508.02432».sp_right_and_op_relative_of_orderProperties` (`\label{lem:SPOP1}`),
  `Papers.«arxiv-2508.02432».no_swaps_with_succ_of_cycleHead_eq_add_one` (`\label{lem:plus1}`),
  `Papers.«arxiv-2508.02432».cycleHead_pos_and_partner_eq_of_mem_swaps` (`\label{cor:plus1}`),
  `Papers.«arxiv-2508.02432».sp_last_and_op_first_of_orderProperties` (`\label{lem:SPOP2}`),
  `Papers.«arxiv-2508.02432».sp_large_of_orderProperties` (`\label{lem:SP3}`),
  `Papers.«arxiv-2508.02432».op_large_of_orderProperties` (`\label{lem:OP3}`).

## Source correspondence

- `main.tex` (`arXiv:2508.02432`), Section 3.2, lines 537–618.
-/

public section

namespace Papers.arxiv_2508_02432

section SwapEntriesAndUnchanged

private lemma getD_map_eq {α β : Type*} (l : List α) (f : α → β) (i : ℕ) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

private lemma swapAbsVal_eq_self {ax ay : ℕ} {w : ℤ} (h1 : w.natAbs ≠ ax) (h2 : w.natAbs ≠ ay) :
    swapAbsVal ax ay w = w := by rw [swapAbsVal_def, ite_eq_right h1, ite_eq_right h2]

private lemma swapAbsVal_zero_of_pos {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) :
    swapAbsVal ax ay 0 = 0 := swapAbsVal_eq_self (by simp; omega) (by simp; omega)

private lemma allPositions_eq_of_lengths {cs₁ cs₂ : List (List ℤ)} (h1 : cs₁.length = cs₂.length)
    (h2 : ∀ i, (cs₁.getD i []).length = (cs₂.getD i []).length) :
    allPositions cs₁ = allPositions cs₂ := by
  simp only [allPositions, h1]; exact List.flatMap_congr fun i _ ↦ by rw [h2 i]

private lemma mk_mem_allPositions {cs : List (List ℤ)} {i r : ℕ} (hi : i < cs.length)
    (hr : r < (cs.getD i []).length) : (i, r) ∈ allPositions cs :=
  (mem_allPositions_iff cs (i, r)).mpr ⟨hi, hr⟩

private lemma cycle_len_pos {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {k : ℕ}
    (hk : k < cs.length) : 0 < (cs.getD k []).length := by
  rw [List.length_pos_iff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]
  exact hcd.1 cs[k] (List.getElem_mem hk)

private lemma isLastPos_last {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) : IsLastPos cs (i, (cs.getD i []).length - 1) :=
  ⟨mk_mem_allPositions hi (Nat.sub_lt (cycle_len_pos hcd hi) Nat.zero_lt_one),
    by dsimp; have := cycle_len_pos hcd hi; omega⟩

private lemma entryAt_last {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) : entryAt cs (i, (cs.getD i []).length - 1) = cycleLast cs i :=
  entryAt_of_isLastPos (isLastPos_last hcd hi)

private lemma entryAt_natAbs_bds {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    1 ≤ (entryAt cs p).natAbs ∧ (entryAt cs p).natAbs ≤ n :=
  hcd.2.2.2 _ (by rw [← map_entryAt_allPositions]; exact List.mem_map_of_mem hp)

private lemma evalSigned_entryAt_natAbs {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    evalSigned (cycleDecompToSignedPerm n cs) (entryAt cs p).natAbs = nextAtPos cs p := by
  have hb := entryAt_natAbs_bds hcd hp
  rw [evalSigned_cycleDecompToSignedPerm hcd hb.1 hb.2, cycleNextVal_entryAt hcd hp]

private lemma evalSigned_cycleLast {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {i : ℕ}
    (hi : i < cs.length) :
    evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs i).natAbs = cycleHead cs i := by
  have hp := isLastPos_last hcd hi
  rw [← entryAt_last hcd hi, evalSigned_entryAt_natAbs hcd hp.1, nextAtPos_of_isLastPos hp]

private lemma alg1While2WithPairs_succ (n : ℕ) (π : SignedPerm (n + 1)) (j fuel : ℕ)
    (cs : List (List ℤ)) (ax ay : ℕ) :
    alg1While2WithPairs n π j (fuel + 1) cs ax ay =
      if ax = ay then (cs, [])
      else if swapPred n π (cycleDecompToSignedPerm n cs) ax ay = true then
        let cs1 := swapEntries cs ax ay
        if ax = (cycleHead cs j).natAbs ∨ ay = (cycleHead cs j).natAbs then (cs1, [(ax, ay)])
        else match findPos? cs ax, findPos? cs ay with
          | some px, some py =>
            let sub := alg1While2WithPairs n π j fuel cs1
              (prevAtPos cs1 px).natAbs (prevAtPos cs1 py).natAbs
            (sub.1, (ax, ay) :: sub.2)
          | _, _ => (cs1, [(ax, ay)])
      else (cs, []) := by
  rw [alg1While2WithPairs]; by_cases hxy : ax = ay; · rw [ite_eq_left hxy, ite_eq_left hxy]
  rw [ite_eq_right hxy, ite_eq_right hxy]
  by_cases hsp : swapPred n π (cycleDecompToSignedPerm n cs) ax ay = true
  · rw [ite_eq_left hsp, ite_eq_left hsp]
    by_cases hf : ax = (cycleHead cs j).natAbs ∨ ay = (cycleHead cs j).natAbs
    · rw [ite_eq_left hf, ite_eq_left hf]
    · rw [ite_eq_right hf, ite_eq_right hf]; cases findPos? cs ax <;> cases findPos? cs ay <;> rfl
  · rw [ite_eq_right hsp, ite_eq_right hsp]

private lemma getD_swapEntries (cs : List (List ℤ)) (ax ay i : ℕ) :
    (swapEntries cs ax ay).getD i [] = (cs.getD i []).map (swapAbsVal ax ay) := by
  simpa [swapEntries_def] using getD_map_eq cs (List.map (swapAbsVal ax ay)) i []

private lemma length_getD_swapEntries (cs : List (List ℤ)) (ax ay i : ℕ) :
    ((swapEntries cs ax ay).getD i []).length = (cs.getD i []).length := by
  rw [getD_swapEntries, List.length_map]

@[simp] theorem allPositions_swapEntries (cs : List (List ℤ)) (ax ay : ℕ) :
    allPositions (swapEntries cs ax ay) = allPositions cs :=
  allPositions_eq_of_lengths (length_swapEntries cs ax ay) (length_getD_swapEntries cs ax ay)

@[simp] theorem isLastPos_swapEntries_iff (cs : List (List ℤ)) (ax ay : ℕ) (p : ℕ × ℕ) :
    IsLastPos (swapEntries cs ax ay) p ↔ IsLastPos cs p := by
  rw [IsLastPos, IsLastPos, allPositions_swapEntries, length_getD_swapEntries]

@[simp] theorem isNonLastPos_swapEntries_iff (cs : List (List ℤ)) (ax ay : ℕ) (p : ℕ × ℕ) :
    IsNonLastPos (swapEntries cs ax ay) p ↔ IsNonLastPos cs p := by
  rw [IsNonLastPos, IsNonLastPos, allPositions_swapEntries, length_getD_swapEntries]

/-- Entry at position `p` after `swapEntries cs ax ay` when `1 ≤ ax` and `1 ≤ ay`. -/
theorem entryAt_swapEntries {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) (cs : List (List ℤ))
    (p : ℕ × ℕ) : entryAt (swapEntries cs ax ay) p = swapAbsVal ax ay (entryAt cs p) := by
  simp only [entryAt, getD_swapEntries]
  rw [← swapAbsVal_zero_of_pos hax hay, getD_map_eq, swapAbsVal_zero_of_pos hax hay]

/-- Cycle head `i` after `swapEntries cs ax ay` when `1 ≤ ax` and `1 ≤ ay`. -/
theorem cycleHead_swapEntries {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) (cs : List (List ℤ))
    (i : ℕ) : cycleHead (swapEntries cs ax ay) i = swapAbsVal ax ay (cycleHead cs i) :=
  entryAt_swapEntries hax hay cs (i, 0)

/-- Cycle last entry `i` after `swapEntries cs ax ay` when `1 ≤ ax` and `1 ≤ ay`. -/
theorem cycleLast_swapEntries {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) (cs : List (List ℤ))
    (i : ℕ) : cycleLast (swapEntries cs ax ay) i = swapAbsVal ax ay (cycleLast cs i) := by
  simp only [cycleLast, getD_swapEntries, List.length_map]
  rw [← swapAbsVal_zero_of_pos hax hay, getD_map_eq, swapAbsVal_zero_of_pos hax hay]

/-- Element following position `p` after `swapEntries cs ax ay` when `1 ≤ ax` and `1 ≤ ay`. -/
theorem nextAtPos_swapEntries {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) (cs : List (List ℤ))
    (p : ℕ × ℕ) : nextAtPos (swapEntries cs ax ay) p = swapAbsVal ax ay (nextAtPos cs p) := by
  simp only [nextAtPos, getD_swapEntries]
  rw [← swapAbsVal_zero_of_pos hax hay, getD_map_eq, swapAbsVal_zero_of_pos hax hay, getD_map_eq]

/-- Element preceding position `p` after `swapEntries cs ax ay` when `1 ≤ ax` and `1 ≤ ay`. -/
theorem prevAtPos_swapEntries {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) (cs : List (List ℤ))
    (p : ℕ × ℕ) : prevAtPos (swapEntries cs ax ay) p = swapAbsVal ax ay (prevAtPos cs p) := by
  simp only [prevAtPos, getD_swapEntries, List.length_map]
  split_ifs <;> rw [← swapAbsVal_zero_of_pos hax hay, getD_map_eq, swapAbsVal_zero_of_pos hax hay]

/-- Exact one-line evaluation of `cycleDecompToSignedPerm n (swapEntries cs ax ay)` at every
`a ∈ {1, ..., n}` in terms of `cycleDecompToSignedPerm n cs`. -/
theorem evalSigned_cycleDecompToSignedPerm_swapEntries {n ax ay : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs) (hax : 1 ≤ ax ∧ ax ≤ n) (hay : 1 ≤ ay ∧ ay ≤ n) {a : ℕ}
    (ha1 : 1 ≤ a) (han : a ≤ n) :
    evalSigned (cycleDecompToSignedPerm n (swapEntries cs ax ay)) a =
      swapAbsVal ax ay (evalSigned (cycleDecompToSignedPerm n cs)
        (if a = ax then ay else if a = ay then ax else a)) := by
  set b := if a = ax then ay else if a = ay then ax else a
  have hb_bds : 1 ≤ b ∧ b ≤ n := by dsimp only [b]; split_ifs <;> omega
  obtain ⟨pb, hpb, hpb_abs⟩ := exists_mem_allPositions_of_mem_Icc hcd hb_bds.1 hb_bds.2
  have habs' : (entryAt (swapEntries cs ax ay) pb).natAbs = a := by
    rw [entryAt_swapEntries hax.1 hay.1, natAbs_swapAbsVal hax.1 hay.1, hpb_abs]
    dsimp only [b]; by_cases h1 : a = ax <;> by_cases h2 : a = ay <;> simp_all
  rw [← habs', evalSigned_entryAt_natAbs (hcd.swapEntries hax hay) (by simpa using hpb),
    nextAtPos_swapEntries hax.1 hay.1, ← hpb_abs, evalSigned_entryAt_natAbs hcd hpb]

/-- Invariant asserting that every position in `cs` whose current entry has absolute value outside
`swapped` still holds the same signed entry as in `initCs`. -/
def UnchangedOutsideSwapped (initCs cs : List (List ℤ)) (swapped : Finset ℕ) : Prop :=
  ∀ p ∈ allPositions cs, (entryAt cs p).natAbs ∉ swapped → entryAt cs p = entryAt initCs p

theorem unchangedOutsideSwapped_iff (initCs cs : List (List ℤ)) (swapped : Finset ℕ) :
    UnchangedOutsideSwapped initCs cs swapped ↔
      ∀ p ∈ allPositions cs, (entryAt cs p).natAbs ∉ swapped → entryAt cs p = entryAt initCs p :=
  Iff.rfl

/-- Base case: `initCs` is unchanged outside the empty swapped set relative to itself. -/
@[simp] theorem unchangedOutsideSwapped_self (initCs : List (List ℤ)) :
    UnchangedOutsideSwapped initCs initCs ∅ := fun _ _ _ ↦ rfl

/-- `UnchangedOutsideSwapped` is preserved under `swapEntries cs ax ay` upon adjoining `{ax, ay}`
to the swapped set. -/
theorem unchangedOutsideSwapped_swapEntries {initCs cs : List (List ℤ)} {swapped : Finset ℕ}
    {ax ay : ℕ} (hunc : UnchangedOutsideSwapped initCs cs swapped) (hax : 1 ≤ ax) (hay : 1 ≤ ay) :
    UnchangedOutsideSwapped initCs (swapEntries cs ax ay) (swapped ∪ {ax, ay}) := by
  intro p hp hnot; rw [allPositions_swapEntries] at hp
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  have h1 : (entryAt cs p).natAbs ≠ ax := fun h ↦ hnot.2.2 <| by
    rw [entryAt_swapEntries hax hay, natAbs_swapAbsVal hax hay, ite_eq_left h]
  have h2 : (entryAt cs p).natAbs ≠ ay := fun h ↦ hnot.2.1 <| by
    rw [entryAt_swapEntries hax hay, natAbs_swapAbsVal hax hay, ite_eq_right h1, ite_eq_left h]
  rw [entryAt_swapEntries hax hay, swapAbsVal_eq_self h1 h2] at hnot ⊢; exact hunc p hp hnot.1

/-- When `swapPred` is `false`, `alg1While2WithPairs` performs zero swaps and returns
`(cs, [])`. -/
theorem alg1While2WithPairs_of_swapPred_false {n : ℕ} {π : SignedPerm (n + 1)}
    {j fuel : ℕ} {cs : List (List ℤ)} {ax ay : ℕ}
    (hf : swapPred n π (cycleDecompToSignedPerm n cs) ax ay = false) :
    alg1While2WithPairs n π j fuel cs ax ay = (cs, []) := by
  rcases fuel with _ | fuel; · rfl
  rw [alg1While2WithPairs_succ]; by_cases hxy : ax = ay; · exact ite_eq_left hxy
  rw [ite_eq_right hxy, ite_eq_right (by simp [hf])]

/-- The resulting cycle decomposition of `alg1While2WithPairs` equals the left fold of
`swapEntries` along the recorded list of swapped pairs. -/
theorem fst_alg1While2WithPairs_eq_foldl (n : ℕ) (π : SignedPerm (n + 1)) (j fuel : ℕ)
    (cs : List (List ℤ)) (ax ay : ℕ) :
    (alg1While2WithPairs n π j fuel cs ax ay).1 =
      (alg1While2WithPairs n π j fuel cs ax ay).2.foldl
        (fun c q ↦ swapEntries c q.1 q.2) cs := by
  induction fuel generalizing cs ax ay with
  | zero => rfl
  | succ fuel ih =>
    rw [alg1While2WithPairs_succ]; split_ifs
    · rfl
    · rfl
    · cases findPos? cs ax <;> cases findPos? cs ay <;> dsimp only <;>
        first | rfl | exact ih (swapEntries cs ax ay) _ _
    · rfl

/-- Every pair `(qx, qy)` recorded by `alg1While2WithPairs` consists of consecutive integers in
`{1, ..., n}`. -/
theorem mem_pairs_alg1While2WithPairs_bounds {n : ℕ} {π : SignedPerm (n + 1)} {j fuel : ℕ}
    {cs : List (List ℤ)} {ax ay : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ (alg1While2WithPairs n π j fuel cs ax ay).2) :
    (1 ≤ q.1 ∧ q.1 ≤ n) ∧ (1 ≤ q.2 ∧ q.2 ≤ n) ∧ (q.1 + 1 = q.2 ∨ q.2 + 1 = q.1) := by
  induction fuel generalizing cs ax ay with
  | zero => simp [alg1While2WithPairs] at hq
  | succ fuel ih =>
    rw [alg1While2WithPairs_succ] at hq; split_ifs at hq with hxy hsp
    · simp at hq
    · obtain ⟨hdiff, hbds, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp
      rw [List.mem_singleton] at hq; subst hq
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hdiff⟩
    · obtain ⟨hdiff, hbds, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp
      have hq0 : q = (ax, ay) →
          (1 ≤ q.1 ∧ q.1 ≤ n) ∧ (1 ≤ q.2 ∧ q.2 ≤ n) ∧ (q.1 + 1 = q.2 ∨ q.2 + 1 = q.1) := by
        rintro rfl; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hdiff⟩
      rcases hpx : findPos? cs ax with _ | px <;> rcases hpy : findPos? cs ay with _ | py <;>
        rw [hpx, hpy] at hq <;>
        first | exact hq0 (List.mem_singleton.mp hq) | exact (List.mem_cons.mp hq).elim hq0 (ih ·)
    · simp at hq

private lemma foldl_swapEntries_lengths (cs : List (List ℤ)) (pairs : List (ℕ × ℕ)) :
    (pairs.foldl (fun c q ↦ swapEntries c q.1 q.2) cs).length = cs.length ∧
      ∀ i, ((pairs.foldl (fun c q ↦ swapEntries c q.1 q.2) cs).getD i []).length =
        (cs.getD i []).length := by
  induction pairs generalizing cs with
  | nil => exact ⟨rfl, fun _ ↦ rfl⟩
  | cons q qs ih =>
    obtain ⟨h1, h2⟩ := ih (swapEntries cs q.1 q.2); exact ⟨h1.trans (length_swapEntries _ _ _),
      fun i ↦ (h2 i).trans (length_getD_swapEntries _ _ _ _)⟩

/-- `IsCycleDecomp n` is preserved across `alg1While2WithPairs`. -/
theorem isCycleDecomp_alg1While2WithPairs {n : ℕ} {π : SignedPerm (n + 1)} {j fuel : ℕ}
    {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) (ax ay : ℕ) :
    IsCycleDecomp n (alg1While2WithPairs n π j fuel cs ax ay).1 := by
  rw [fst_alg1While2WithPairs_eq_foldl]
  have hbds := fun {q} (hq : q ∈ (alg1While2WithPairs n π j fuel cs ax ay).2) ↦
    mem_pairs_alg1While2WithPairs_bounds hq
  generalize (alg1While2WithPairs n π j fuel cs ax ay).2 = pairs at hbds ⊢
  induction pairs generalizing cs with
  | nil => exact hcd
  | cons q qs ih =>
    obtain ⟨hq1, hq2, _⟩ := hbds List.mem_cons_self
    exact ih (hcd.swapEntries hq1 hq2) fun hr ↦ hbds (List.mem_cons_of_mem q hr)

@[simp] theorem length_alg1While2WithPairs (n : ℕ) (π : SignedPerm (n + 1)) (j fuel : ℕ)
    (cs : List (List ℤ)) (ax ay : ℕ) :
    (alg1While2WithPairs n π j fuel cs ax ay).1.length = cs.length :=
  fst_alg1While2WithPairs_eq_foldl n π j fuel cs ax ay ▸ (foldl_swapEntries_lengths cs _).1

/-- Length of `i`-th cycle list is preserved under `alg1While2WithPairs`. -/
theorem length_getD_alg1While2WithPairs (n : ℕ) (π : SignedPerm (n + 1)) (j fuel : ℕ)
    (cs : List (List ℤ)) (ax ay i : ℕ) :
    ((alg1While2WithPairs n π j fuel cs ax ay).1.getD i []).length = (cs.getD i []).length :=
  fst_alg1While2WithPairs_eq_foldl n π j fuel cs ax ay ▸ (foldl_swapEntries_lengths cs _).2 i

@[simp] theorem allPositions_alg1While2WithPairs (n : ℕ) (π : SignedPerm (n + 1)) (j fuel : ℕ)
    (cs : List (List ℤ)) (ax ay : ℕ) :
    allPositions (alg1While2WithPairs n π j fuel cs ax ay).1 = allPositions cs :=
  allPositions_eq_of_lengths (length_alg1While2WithPairs n π j fuel cs ax ay)
    (length_getD_alg1While2WithPairs n π j fuel cs ax ay)

/-- `UnchangedOutsideSwapped` is preserved across `alg1While2WithPairs` upon adjoining the flatMap
of all swapped pairs to `swapped`. -/
theorem unchangedOutsideSwapped_alg1While2WithPairs {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {swapped : Finset ℕ} {j fuel ax ay : ℕ}
    (hunc : UnchangedOutsideSwapped initCs cs swapped) :
    let res := alg1While2WithPairs n π j fuel cs ax ay
    UnchangedOutsideSwapped initCs res.1
      (swapped ∪ (res.2.flatMap fun q ↦ [q.1, q.2]).toFinset) := by
  dsimp only; rw [fst_alg1While2WithPairs_eq_foldl]
  have hbds := fun {q} (hq : q ∈ (alg1While2WithPairs n π j fuel cs ax ay).2) ↦
    mem_pairs_alg1While2WithPairs_bounds hq
  generalize (alg1While2WithPairs n π j fuel cs ax ay).2 = pairs at hbds ⊢
  induction pairs generalizing cs swapped with
  | nil => simpa using hunc
  | cons q qs ih =>
    obtain ⟨hq1, hq2, _⟩ := hbds List.mem_cons_self
    have ih' := ih (unchangedOutsideSwapped_swapEntries hunc hq1.1 hq2.1)
      fun hr ↦ hbds (List.mem_cons_of_mem q hr)
    rwa [show swapped ∪ {q.1, q.2} ∪ (qs.flatMap fun r ↦ [r.1, r.2]).toFinset =
      swapped ∪ ((q :: qs).flatMap fun r ↦ [r.1, r.2]).toFinset by ext; simp] at ih'

/-- Any position `p` whose initial entry has absolute value absent from all swapped pairs of
`alg1While2WithPairs` keeps its signed entry unchanged. -/
theorem entryAt_alg1While2WithPairs_of_not_mem {n : ℕ} {π : SignedPerm (n + 1)}
    {j fuel : ℕ} {cs : List (List ℤ)} {ax ay : ℕ} {p : ℕ × ℕ}
    (hnot : (entryAt cs p).natAbs ∉
      (alg1While2WithPairs n π j fuel cs ax ay).2.flatMap fun q ↦ [q.1, q.2]) :
    entryAt (alg1While2WithPairs n π j fuel cs ax ay).1 p = entryAt cs p := by
  rw [fst_alg1While2WithPairs_eq_foldl]
  have hbds := fun {q} (hq : q ∈ (alg1While2WithPairs n π j fuel cs ax ay).2) ↦
    mem_pairs_alg1While2WithPairs_bounds hq
  generalize (alg1While2WithPairs n π j fuel cs ax ay).2 = pairs at hbds hnot ⊢
  induction pairs generalizing cs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hnot
    obtain ⟨hq1, hq2, _⟩ := hbds List.mem_cons_self
    have hent1 : entryAt (swapEntries cs q.1 q.2) p = entryAt cs p := by
      rw [entryAt_swapEntries hq1.1 hq2.1, swapAbsVal_eq_self hnot.1.1 hnot.1.2]
    rw [List.foldl_cons,
      ih (fun hr ↦ hbds (List.mem_cons_of_mem q hr)) (by rw [hent1]; exact hnot.2), hent1]

/-- If the last element of cycle `k` in `cs` has not been involved in any swaps since
`alg1InitCycles n π`, then it coincides with the last element of cycle `k` in `alg1InitCycles n π`
and its image under `π` is the next initial cycle head (or `n + 1` at the final cycle). -/
theorem evalSigned_pi_cycleLast_of_not_mem_swapped {n : ℕ} {π : SignedPerm (n + 1)}
    {cs : List (List ℤ)} {j k : ℕ} {swapped : Finset ℕ}
    (hπ : π ∈ cyclicSignedPermsPos n)
    (hop : OrderProperties n π (alg1InitCycles n π) j cs swapped)
    (hunc : UnchangedOutsideSwapped (alg1InitCycles n π) cs swapped)
    (hk : k < cs.length) (hnot : (cycleLast cs k).natAbs ∉ swapped) :
    let initCs := alg1InitCycles n π
    cycleLast cs k = cycleLast initCs k ∧
      evalSigned π (cycleLast cs k).natAbs =
        if k + 1 < initCs.length then cycleHead initCs (k + 1) else (n + 1 : ℤ) := by
  set initCs := alg1InitCycles n π
  obtain ⟨hcan, hconcat⟩ := isCanonicalCycleDecomp_alg1InitCycles hπ
  have hpi_eq : cycleDecompToSignedPerm (n + 1) [concatWithMax n initCs] = π := by
    rw [hconcat, cycleDecompToSignedPerm_singleCycleWithLastMax hπ]
  have hk_init : k < initCs.length := hop.length_eq ▸ hk
  have hlen_k := hop.cycle_length_eq k hk; have hpos_k := cycle_len_pos hop.isCycleDecomp hk
  have hp_cs := isLastPos_last hop.isCycleDecomp hk
  have hp_init : IsLastPos initCs (k, (cs.getD k []).length - 1) :=
    ⟨mk_mem_allPositions hk_init (by omega), by dsimp; omega⟩
  have hlast_eq : cycleLast cs k = cycleLast initCs k := by
    rw [← entryAt_last hop.isCycleDecomp hk,
      hunc _ hp_cs.1 (by rwa [entryAt_last hop.isCycleDecomp hk]), entryAt_of_isLastPos hp_init]
  have hf := (evalSigned_concatWithMax_at_pos hcan.1 hp_init.1).2 hp_init
  rw [hpi_eq, entryAt_of_isLastPos hp_init, ← hlast_eq] at hf; exact ⟨hlast_eq, hf⟩

end SwapEntriesAndUnchanged

section ContinuedSwapsChain

private lemma inj_pos_of_natAbs_eq' {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ allPositions cs) (hp₂ : p₂ ∈ allPositions cs)
    (heq : (entryAt cs p₁).natAbs = (entryAt cs p₂).natAbs) : p₁ = p₂ := by
  have hnd := hcd.2.1; rw [← map_entryAt_allPositions, List.map_map,
    List.nodup_map_iff_inj_on (nodup_allPositions cs)] at hnd
  exact hnd p₁ hp₁ p₂ hp₂ heq

private lemma natAbs_ne_of_ne_pos {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ allPositions cs) (hp₂ : p₂ ∈ allPositions cs) (hne : p₁ ≠ p₂) :
    (entryAt cs p₁).natAbs ≠ (entryAt cs p₂).natAbs :=
  fun heq ↦ hne (inj_pos_of_natAbs_eq' hcd hp₁ hp₂ heq)

private lemma evalSigned_ne_of_ne' {m : ℕ} (τ : SignedPerm m) {a b : ℕ}
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) (hab : a ≠ b) :
    evalSigned τ a ≠ evalSigned τ b := by
  rw [evalSigned_of_mem ha1 ham, evalSigned_of_mem hb1 hbm]; intro heq
  have habs := congrArg Int.natAbs heq; simp only [SignedPerm.natAbs_signedVal] at habs
  have hv : a - 1 = b - 1 := congrArg Fin.val (τ.perm.injective (Fin.ext (Nat.succ.inj habs)))
  omega

private lemma prevAtPos_eq (cs : List (List ℤ)) (i r : ℕ) :
    prevAtPos cs (i, r) =
      if r = 0 then entryAt cs (i, (cs.getD i []).length - 1) else entryAt cs (i, r - 1) := rfl

private lemma partner_opposite_sign_of_head_gap {u h : ℤ} (hgap : u + 1 < h)
    (hu1 : 1 ≤ u.natAbs) (hh1 : 1 ≤ h.natAbs)
    (hdiff : u.natAbs + 1 = h.natAbs ∨ h.natAbs + 1 = u.natAbs) :
    0 < h ∧ u < 0 ∧ (∃ δ : ℤ, (δ = -1 ∨ δ = 1) ∧ u = -h + δ) :=
  ⟨by omega, by omega, hdiff.elim (fun _ ↦ ⟨1, Or.inr rfl, by omega⟩)
    (fun _ ↦ ⟨-1, Or.inl rfl, by omega⟩)⟩

private lemma two_cycles_length_le {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {j k : ℕ} (hjk : j < k) (hk : k < cs.length) :
    (cs.getD j []).length + (cs.getD k []).length ≤ n := by
  have hj : j < cs.length := lt_trans hjk hk
  let sub := ((List.range (cs.getD j []).length).map (j, ·)) ++
    ((List.range (cs.getD k []).length).map (k, ·))
  have hnd : sub.Nodup := List.nodup_append.mpr
    ⟨List.nodup_range.map (fun _ _ h ↦ (Prod.mk.inj h).2),
     List.nodup_range.map (fun _ _ h ↦ (Prod.mk.inj h).2), fun p₁ hp₁ p₂ hp₂ heq ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₂
      exact Nat.ne_of_lt hjk (Prod.mk.inj heq).1⟩
  have hcard : sub.toFinset.card ≤ (allPositions cs).toFinset.card :=
    Finset.card_le_card fun p hp ↦ List.mem_toFinset.mpr <| by
      rcases List.mem_append.mp (List.mem_toFinset.mp hp) with h | h <;>
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      · exact mk_mem_allPositions hj (List.mem_range.mp hr)
      · exact mk_mem_allPositions hk (List.mem_range.mp hr)
  rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (nodup_allPositions cs)]
    at hcard
  have hall : (allPositions cs).length = n := by
    have := congrArg List.length (map_entryAt_allPositions cs)
    rwa [List.length_map, hcd.2.2.1] at this
  simpa [sub, hall] using hcard

private lemma op_descents_pair_cases {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ}
    (hop : OrderProperties n π initCs j cs swapped) {a b : ℕ}
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs) a b = true) :
    ∃ p₁ p₂ : ℕ × ℕ, IsLastPos cs p₁ ∧ p₁.1 < p₂.1 ∧ IsNonLastPos cs p₂ ∧
      (((entryAt cs p₁).natAbs = a ∧ (entryAt cs p₂).natAbs = b ∧
          evalSigned π b < evalSigned π a ∧
          evalSigned (cycleDecompToSignedPerm n cs) a <
            evalSigned (cycleDecompToSignedPerm n cs) b) ∨
       ((entryAt cs p₁).natAbs = b ∧ (entryAt cs p₂).natAbs = a ∧
          evalSigned π a < evalSigned π b ∧
          evalSigned (cycleDecompToSignedPerm n cs) b <
            evalSigned (cycleDecompToSignedPerm n cs) a)) := by
  obtain ⟨hdiff, hbds, hdes⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp
  have hd := hop.op_descents (min a b) hbds.1 hbds.2 hdes; rcases hdiff with h1 | h2
  · rw [Nat.min_eq_left (by omega : a ≤ b), h1] at hd
    rcases hd with ⟨p₁, p₂, _, hl₁, ha₁, hp12, hnl₂, ha₂, hpi, hsig⟩ |
        ⟨p₁, p₂, _, hl₁, ha₁, hp12, hnl₂, ha₂, hpi, hsig⟩ <;>
      first | exact ⟨p₁, p₂, hl₁, hp12, hnl₂, Or.inl ⟨ha₁, ha₂, hpi, hsig⟩⟩ |
              exact ⟨p₁, p₂, hl₁, hp12, hnl₂, Or.inr ⟨ha₁, ha₂, hpi, hsig⟩⟩
  · rw [Nat.min_eq_right (by omega : b ≤ a), h2] at hd
    rcases hd with ⟨p₁, p₂, _, hl₁, ha₁, hp12, hnl₂, ha₂, hpi, hsig⟩ |
        ⟨p₁, p₂, _, hl₁, ha₁, hp12, hnl₂, ha₂, hpi, hsig⟩ <;>
      first | exact ⟨p₁, p₂, hl₁, hp12, hnl₂, Or.inr ⟨ha₁, ha₂, hpi, hsig⟩⟩ |
              exact ⟨p₁, p₂, hl₁, hp12, hnl₂, Or.inl ⟨ha₁, ha₂, hpi, hsig⟩⟩

private lemma first_swap_setup {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j : ℕ} {swapped : Finset ℕ} {ay : ℕ} (hop : OrderProperties n π initCs j cs swapped)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs ay = true) :
    j < cs.length ∧ (cs.getD j []).length + 2 ≤ n ∧
      ∃ k r₀ : ℕ, j < k ∧ k < cs.length ∧ IsNonLastPos cs (k, r₀) ∧
        (entryAt cs (k, r₀)).natAbs = ay ∧
        evalSigned π ay < evalSigned π (cycleLast cs j).natAbs ∧
        evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs <
          evalSigned (cycleDecompToSignedPerm n cs) ay ∧
        cycleHead cs j + 1 < cycleHead cs k := by
  have hj : j < cs.length := by
    by_contra hge; have hnil : cs.getD j [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)]
    have hz0 : (cycleLast cs j).natAbs = 0 := by unfold cycleLast; rw [hnil]; rfl
    rw [hz0, swapPred_zero_left] at hsp; exact Bool.false_ne_true hsp
  set σ := cycleDecompToSignedPerm n cs; set z := cycleLast cs j
  have hpz := isLastPos_last hop.isCycleDecomp hj
  have hent_z := entryAt_last hop.isCycleDecomp hj
  obtain ⟨p₁, p₂, hl₁, hp12, hnl₂, hor⟩ := op_descents_pair_cases hop hsp
  have hpeq_z : ∀ {q : ℕ × ℕ}, q ∈ allPositions cs → (entryAt cs q).natAbs = z.natAbs →
      q = (j, (cs.getD j []).length - 1) := fun hq ha ↦
    inj_pos_of_natAbs_eq' hop.isCycleDecomp hq hpz.1 (ha.trans (congrArg Int.natAbs hent_z).symm)
  rcases hor with ⟨ha₁, ha₂, hpi_lt, hsig_lt⟩ | ⟨_, ha₂, _, _⟩
  · have hk_lt : p₂.1 < cs.length := ((mem_allPositions_iff cs p₂).mp hnl₂.1).1
    have hp1_eq : p₁.1 = j := congrArg Prod.fst (hpeq_z hl₁.1 ha₁)
    have hjk : j < p₂.1 := hp1_eq ▸ hp12
    have hr₀_lt : p₂.2 + 1 < (cs.getD p₂.1 []).length := hnl₂.2
    have hgap : cycleHead cs j + 1 < cycleHead cs p₂.1 := by
      rcases eq_or_lt_of_le (show j + 1 ≤ p₂.1 by omega) with hj1k | hj1k
      · have hsig_z := evalSigned_cycleLast hop.isCycleDecomp hj
        have hsig_y : evalSigned σ ay = entryAt cs (p₂.1, p₂.2 + 1) := by
          rw [← ha₂, evalSigned_entryAt_natAbs hop.isCycleDecomp hnl₂.1,
            nextAtPos_of_isNonLastPos hnl₂]
        have hlt_head := hop.op_relative.2 p₂.1 hk_lt (p₂.2 + 1) (by omega) hr₀_lt
        rw [← hj1k] at hlt_head ⊢; rw [hsig_z] at hsig_lt; rw [hsig_y, ← hj1k] at hsig_lt; omega
      · have h1 := hop.op_first.1 j (j + 1) (by omega) (lt_trans hj1k hk_lt)
        have h2 := hop.op_first.1 (j + 1) p₂.1 hj1k hk_lt; omega
    exact ⟨hj, Nat.le_trans (Nat.add_le_add_left (by omega : 2 ≤ (cs.getD p₂.1 []).length) _)
        (two_cycles_length_le hop.isCycleDecomp hjk hk_lt),
      p₂.1, p₂.2, hjk, hk_lt, hnl₂, ha₂, hpi_lt, hsig_lt, hgap⟩
  · exact absurd ⟨hpeq_z hnl₂.1 ha₂ ▸ hpz, hnl₂⟩ not_isLastPos_and_isNonLastPos

private lemma swapPred_initial_prev_eq_false {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j k : ℕ} {swapped : Finset ℕ}
    (hop : OrderProperties n π initCs j cs swapped) (hjk : j < k) {px' py' : ℕ × ℕ}
    (hpx' : px'.1 = j ∧ IsNonLastPos cs px') (hpy' : py'.1 = k ∧ py' ∈ allPositions cs) :
    swapPred n π (cycleDecompToSignedPerm n cs)
      (entryAt cs px').natAbs (entryAt cs py').natAbs = false := by
  by_contra hne; obtain ⟨p₁, p₂, hl₁, hp12, hnl₂, hor⟩ :=
    op_descents_pair_cases hop (Bool.eq_true_of_not_eq_false hne)
  rcases hor with ⟨h1, _, _, _⟩ | ⟨h1, h2, _, _⟩
  · exact not_isLastPos_and_isNonLastPos
      ⟨inj_pos_of_natAbs_eq' hop.isCycleDecomp hl₁.1 hpx'.2.1 h1 ▸ hl₁, hpx'.2⟩
  · have heq1 := inj_pos_of_natAbs_eq' hop.isCycleDecomp hl₁.1 hpy'.2 h1
    have heq2 := inj_pos_of_natAbs_eq' hop.isCycleDecomp hnl₂.1 hpx'.2.1 h2
    rw [heq1, heq2, hpy'.1, hpx'.1] at hp12; omega

private lemma sign_mul_swap_order_flip {x y : ℤ} (hx1 : 1 ≤ x.natAbs) (hy1 : 1 ≤ y.natAbs)
    (hdiff : x.natAbs + 1 = y.natAbs ∨ y.natAbs + 1 = x.natAbs) :
    ((x.sign * (y.natAbs : ℤ) < y.sign * (x.natAbs : ℤ)) ↔ ¬ (x < y)) ↔ x.sign = y.sign := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos <;>
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  all_goals first | simp at hx1 | simp at hy1 |
    (try rw [Int.sign_eq_neg_one_of_neg hx_neg]); (try rw [Int.sign_eq_one_of_pos hx_pos])
    (try rw [Int.sign_eq_neg_one_of_neg hy_neg]); (try rw [Int.sign_eq_one_of_pos hy_pos]); omega

private lemma mem_desSymmDiff_swap_iff {m : ℕ} (π : SignedPerm (m + 1)) (σ₀ σ₁ : SignedPerm m)
    {ax' ay' : ℕ} (hconsec : ax' + 1 = ay' ∨ ay' + 1 = ax')
    (hbds : 1 ≤ min ax' ay' ∧ min ax' ay' ≤ m - 1) (hnot0 : min ax' ay' ∉ desSymmDiff π σ₀)
    (hne0 : evalSigned σ₀ ax' ≠ evalSigned σ₀ ay')
    (hne1 : evalSigned σ₁ ax' ≠ evalSigned σ₁ ay') :
    min ax' ay' ∈ desSymmDiff π σ₁ ↔
      (evalSigned σ₁ ax' < evalSigned σ₁ ay' ↔ ¬ (evalSigned σ₀ ax' < evalSigned σ₀ ay')) := by
  rw [mem_desSymmDiff_iff] at hnot0 ⊢
  simp only [mem_descentSet_iff, show min ax' ay' < m by omega, show min ax' ay' < m + 1 by omega,
    true_and] at hnot0 ⊢
  have hlt1 := lt_or_gt_of_ne hne0; have hlt2 := lt_or_gt_of_ne hne1
  have ha0 : ¬ (evalSigned σ₀ ay' < evalSigned σ₀ ax' ∧ evalSigned σ₀ ax' < evalSigned σ₀ ay') :=
    fun ⟨a, b⟩ ↦ lt_asymm a b
  have ha1 : ¬ (evalSigned σ₁ ay' < evalSigned σ₁ ax' ∧ evalSigned σ₁ ax' < evalSigned σ₁ ay') :=
    fun ⟨a, b⟩ ↦ lt_asymm a b
  rcases hconsec with hc1 | hc2
  · rw [Nat.min_eq_left (by omega : ax' ≤ ay'), hc1] at hnot0 ⊢; tauto
  · rw [Nat.min_eq_right (by omega : ay' ≤ ax'), hc2] at hnot0 ⊢; tauto

private lemma swapPred_after_step_iff {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs cs₁ : List (List ℤ)} {j k : ℕ} {swapped : Finset ℕ}
    (hop : OrderProperties n π initCs j cs swapped)
    (hcd₁ : IsCycleDecomp n cs₁) (hall₁ : allPositions cs₁ = allPositions cs) (hjk : j < k)
    {px' py' : ℕ × ℕ} (hpx' : px'.1 = j ∧ IsNonLastPos cs px')
    (hpy' : py'.1 = k ∧ py' ∈ allPositions cs)
    (hent_x' : entryAt cs₁ px' = entryAt cs px') (hent_y' : entryAt cs₁ py' = entryAt cs py')
    (hnext_x' : nextAtPos cs₁ px' = (nextAtPos cs px').sign * ((nextAtPos cs py').natAbs : ℤ))
    (hnext_y' : nextAtPos cs₁ py' = (nextAtPos cs py').sign * ((nextAtPos cs px').natAbs : ℤ))
    (hx_bds : 1 ≤ (nextAtPos cs px').natAbs) (hy_bds : 1 ≤ (nextAtPos cs py').natAbs)
    (hxy_diff : (nextAtPos cs px').natAbs + 1 = (nextAtPos cs py').natAbs ∨
      (nextAtPos cs py').natAbs + 1 = (nextAtPos cs px').natAbs) :
    swapPred n π (cycleDecompToSignedPerm n cs₁)
        (entryAt cs px').natAbs (entryAt cs py').natAbs = true ↔
      (nextAtPos cs px').sign = (nextAtPos cs py').sign ∧
        ((entryAt cs px').natAbs + 1 = (entryAt cs py').natAbs ∨
          (entryAt cs py').natAbs + 1 = (entryAt cs px').natAbs) := by
  set ax' := (entryAt cs px').natAbs; set ay' := (entryAt cs py').natAbs
  set σ₀ := cycleDecompToSignedPerm n cs; set σ₁ := cycleDecompToSignedPerm n cs₁
  have hax'_bds := entryAt_natAbs_bds hop.isCycleDecomp hpx'.2.1
  have hay'_bds := entryAt_natAbs_bds hop.isCycleDecomp hpy'.2
  have hp0 := swapPred_initial_prev_eq_false hop hjk hpx' hpy'; rw [swapPred_eq_true_iff]
  by_cases hconsec : ax' + 1 = ay' ∨ ay' + 1 = ax'
  · have hbds' : 1 ≤ min ax' ay' ∧ min ax' ay' ≤ n - 1 := ⟨by omega, by omega⟩
    have hnot_des0 : min ax' ay' ∉ desSymmDiff π σ₀ := fun hmem ↦ by
      have ht := (swapPred_eq_true_iff n π σ₀ ax' ay').mpr ⟨hconsec, hbds', hmem⟩
      rw [hp0] at ht; exact Bool.false_ne_true ht
    rw [and_iff_right hconsec, and_iff_right hbds', and_iff_left hconsec,
      mem_desSymmDiff_swap_iff π σ₀ σ₁ hconsec hbds' hnot_des0
        (evalSigned_ne_of_ne' σ₀ hax'_bds.1 hax'_bds.2 hay'_bds.1 hay'_bds.2 (by omega))
        (evalSigned_ne_of_ne' σ₁ hax'_bds.1 hax'_bds.2 hay'_bds.1 hay'_bds.2 (by omega)),
      show evalSigned σ₁ ax' = nextAtPos cs₁ px' from by
        rw [show ax' = (entryAt cs₁ px').natAbs by rw [hent_x'],
          evalSigned_entryAt_natAbs hcd₁ (hall₁.symm ▸ hpx'.2.1)],
      show evalSigned σ₁ ay' = nextAtPos cs₁ py' from by
        rw [show ay' = (entryAt cs₁ py').natAbs by rw [hent_y'],
          evalSigned_entryAt_natAbs hcd₁ (hall₁.symm ▸ hpy'.2)],
      evalSigned_entryAt_natAbs hop.isCycleDecomp hpx'.2.1,
      evalSigned_entryAt_natAbs hop.isCycleDecomp hpy'.2, hnext_x', hnext_y']
    exact sign_mul_swap_order_flip hx_bds hy_bds hxy_diff
  · simp [hconsec]

private def IsPrefixSwappedState (n : ℕ) (cs : List (List ℤ)) (j k r₀ t : ℕ)
    (cs_t : List (List ℤ)) : Prop :=
  let lj := (cs.getD j []).length
  IsCycleDecomp n cs_t ∧ cs_t.length = cs.length ∧
    (∀ i, (cs_t.getD i []).length = (cs.getD i []).length) ∧
    (∀ u < t,
      entryAt cs_t (j, lj - 1 - u) =
        swapAbsVal (entryAt cs (j, lj - 1 - u)).natAbs (entryAt cs (k, r₀ - u)).natAbs
          (entryAt cs (j, lj - 1 - u)) ∧
      entryAt cs_t (k, r₀ - u) =
        swapAbsVal (entryAt cs (j, lj - 1 - u)).natAbs (entryAt cs (k, r₀ - u)).natAbs
          (entryAt cs (k, r₀ - u))) ∧
    ∀ p ∈ allPositions cs,
      (∀ s < t, p ≠ (j, lj - 1 - s) ∧ p ≠ (k, r₀ - s)) → entryAt cs_t p = entryAt cs p

private lemma isPrefixSwappedState_step {n : ℕ} {cs cs_t : List (List ℤ)} {j k r₀ t : ℕ}
    (hcd : IsCycleDecomp n cs) (hjk : j < k) (hk : k < cs.length)
    (hr₀ : r₀ + 1 < (cs.getD k []).length) (ht_lj : t < (cs.getD j []).length) (ht_r₀ : t ≤ r₀)
    (hstate : IsPrefixSwappedState n cs j k r₀ t cs_t) :
    let lj := (cs.getD j []).length
    let ax_t := (entryAt cs (j, lj - 1 - t)).natAbs; let ay_t := (entryAt cs (k, r₀ - t)).natAbs
    (1 ≤ ax_t ∧ ax_t ≤ n) ∧ (1 ≤ ay_t ∧ ay_t ≤ n) ∧
      entryAt cs_t (j, lj - 1 - t) = entryAt cs (j, lj - 1 - t) ∧
      entryAt cs_t (k, r₀ - t) = entryAt cs (k, r₀ - t) ∧
      IsPrefixSwappedState n cs j k r₀ (t + 1) (swapEntries cs_t ax_t ay_t) := by
  intro lj ax_t ay_t; obtain ⟨hcd_t, hlen_t, hclen_t, hprev_t, hunsw_t⟩ := hstate
  have hj : j < cs.length := lt_trans hjk hk
  have hpx_t := mk_mem_allPositions hj (by omega : lj - 1 - t < lj)
  have hpy_t := mk_mem_allPositions hk (by omega : r₀ - t < (cs.getD k []).length)
  have hax_bds := entryAt_natAbs_bds hcd hpx_t; have hay_bds := entryAt_natAbs_bds hcd hpy_t
  have hne_jk : ∀ {a b r₁ r₂ : ℕ}, a ≠ b → (a, r₁) ≠ (b, r₂) := fun h he ↦ h (Prod.mk.inj he).1
  have hent_px : entryAt cs_t (j, lj - 1 - t) = entryAt cs (j, lj - 1 - t) :=
    hunsw_t _ hpx_t fun s _ ↦
      ⟨fun h ↦ by have := (Prod.mk.inj h).2; omega, hne_jk (Nat.ne_of_lt hjk)⟩
  have hent_py : entryAt cs_t (k, r₀ - t) = entryAt cs (k, r₀ - t) :=
    hunsw_t _ hpy_t fun s _ ↦
      ⟨hne_jk (Nat.ne_of_gt hjk), fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
  have hall_t := allPositions_eq_of_lengths hlen_t hclen_t
  have hnot_ax_ay : ∀ q ∈ allPositions cs, q ≠ (j, lj - 1 - t) → q ≠ (k, r₀ - t) →
      (entryAt cs_t q).natAbs ≠ ax_t ∧ (entryAt cs_t q).natAbs ≠ ay_t := fun q hq hqx hqy ↦
    ⟨fun heq ↦ hqx (inj_pos_of_natAbs_eq' hcd_t (hall_t ▸ hq) (hall_t ▸ hpx_t)
      (heq.trans (congrArg Int.natAbs hent_px).symm)),
     fun heq ↦ hqy (inj_pos_of_natAbs_eq' hcd_t (hall_t ▸ hq) (hall_t ▸ hpy_t)
      (heq.trans (congrArg Int.natAbs hent_py).symm))⟩
  refine ⟨hax_bds, hay_bds, hent_px, hent_py, hcd_t.swapEntries hax_bds hay_bds,
    by rw [length_swapEntries, hlen_t], fun i ↦ by rw [length_getD_swapEntries, hclen_t], ?_, ?_⟩
  · intro u hu; rcases eq_or_lt_of_le (Nat.le_of_lt_succ hu) with rfl | hu_lt
    · rw [entryAt_swapEntries hax_bds.1 hay_bds.1, entryAt_swapEntries hax_bds.1 hay_bds.1,
        hent_px, hent_py]; exact ⟨rfl, rfl⟩
    · obtain ⟨hx1, hx2⟩ := hnot_ax_ay (j, lj - 1 - u) (mk_mem_allPositions hj (by omega))
        (fun h ↦ by have := (Prod.mk.inj h).2; omega) (hne_jk (Nat.ne_of_lt hjk))
      obtain ⟨hy1, hy2⟩ := hnot_ax_ay (k, r₀ - u) (mk_mem_allPositions hk (by omega))
        (hne_jk (Nat.ne_of_gt hjk)) (fun h ↦ by have := (Prod.mk.inj h).2; omega)
      rw [entryAt_swapEntries hax_bds.1 hay_bds.1, swapAbsVal_eq_self hx1 hx2,
        entryAt_swapEntries hax_bds.1 hay_bds.1, swapAbsVal_eq_self hy1 hy2]
      exact hprev_t u hu_lt
  · intro p hp hp_ne
    obtain ⟨h1, h2⟩ := hnot_ax_ay p hp (hp_ne t (Nat.lt_succ_self t)).1
      (hp_ne t (Nat.lt_succ_self t)).2
    rw [entryAt_swapEntries hax_bds.1 hay_bds.1, swapAbsVal_eq_self h1 h2]
    exact hunsw_t p hp fun s hs ↦ hp_ne s (by omega)

private lemma chain_step_aux {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j k r₀ t : ℕ} {swapped : Finset ℕ} (hop : OrderProperties n π initCs j cs swapped)
    (hjk : j < k) (hk : k < cs.length) (hr₀_lt : r₀ + 1 < (cs.getD k []).length)
    (hgap : cycleHead cs j + 1 < cycleHead cs k) (ht1 : t + 1 < (cs.getD j []).length)
    (ht_r₀ : t ≤ r₀) {cs_t : List (List ℤ)} (hstate : IsPrefixSwappedState n cs j k r₀ t cs_t)
    (hsp_t : swapPred n π (cycleDecompToSignedPerm n cs_t)
      (entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs
      (entryAt cs (k, r₀ - t)).natAbs = true) :
    let lj := (cs.getD j []).length; let lk := (cs.getD k []).length
    let ax_t := (entryAt cs (j, lj - 1 - t)).natAbs; let ay_t := (entryAt cs (k, r₀ - t)).natAbs
    let cs₁ := swapEntries cs_t ax_t ay_t; let px' := (j, lj - 1 - (t + 1))
    let py' := if r₀ - t = 0 then (k, lk - 1) else (k, r₀ - t - 1)
    IsPrefixSwappedState n cs j k r₀ (t + 1) cs₁ ∧
    (∀ f : ℕ, 2 ≤ f → alg1While2WithPairs n π j f cs_t ax_t ay_t =
      let sub := alg1While2WithPairs n π j (f - 1) cs₁
        (entryAt cs px').natAbs (entryAt cs py').natAbs
      (sub.1, (ax_t, ay_t) :: sub.2)) ∧
    (swapPred n π (cycleDecompToSignedPerm n cs₁)
        (entryAt cs px').natAbs (entryAt cs py').natAbs = true ↔
      (entryAt cs (j, lj - 1 - t)).sign = (entryAt cs (k, r₀ - t)).sign ∧
        ((entryAt cs px').natAbs + 1 = (entryAt cs py').natAbs ∨
          (entryAt cs py').natAbs + 1 = (entryAt cs px').natAbs)) ∧
    (swapPred n π (cycleDecompToSignedPerm n cs₁)
        (entryAt cs px').natAbs (entryAt cs py').natAbs = true → 0 < r₀ - t) := by
  intro lj lk ax_t ay_t cs₁ px' py'; have hj : j < cs.length := lt_trans hjk hk
  have hlj_pos : 0 < lj := cycle_len_pos hop.isCycleDecomp hj
  have hrj_pos : 0 < lj - 1 - t := by omega
  obtain ⟨hax_bds, hay_bds, hent_px, hent_py, hstate1⟩ :=
    isPrefixSwappedState_step hop.isCycleDecomp hjk hk hr₀_lt (by omega) ht_r₀ hstate
  have hall_t := allPositions_eq_of_lengths hstate.2.1 hstate.2.2.1
  have hall₁ : allPositions cs₁ = allPositions cs := by simp [cs₁, hall_t]
  obtain ⟨hdiff_t, _, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp_t
  have hne_t : ax_t ≠ ay_t := by dsimp [ax_t, ay_t, lj] at *; omega
  have hpx_t_mem := mk_mem_allPositions hj (by omega : lj - 1 - t < lj)
  have hpy_t_mem := mk_mem_allPositions hk (by omega : r₀ - t < lk)
  have hhead_mem := mk_mem_allPositions hj hlj_pos
  have hhead_ent : entryAt cs_t (j, 0) = entryAt cs (j, 0) :=
    hstate.2.2.2.2 (j, 0) hhead_mem fun s _ ↦
      ⟨fun h ↦ by have := (Prod.mk.inj h).2; omega, fun h ↦ by have := (Prod.mk.inj h).1; omega⟩
  have hnot_first : ¬ (ax_t = (cycleHead cs_t j).natAbs ∨ ay_t = (cycleHead cs_t j).natAbs) := by
    change ¬ (ax_t = (entryAt cs_t (j, 0)).natAbs ∨ ay_t = (entryAt cs_t (j, 0)).natAbs)
    rw [hhead_ent]; rintro (h1 | h2)
    · have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hop.isCycleDecomp hpx_t_mem hhead_mem h1)).2
      omega
    · have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hop.isCycleDecomp hpy_t_mem hhead_mem h2)).1
      omega
  have hfind_x : findPos? cs_t ax_t = some (j, lj - 1 - t) := by
    have h := findPos?_entryAt_of_mem hstate.1 (hall_t ▸ hpx_t_mem); rwa [hent_px] at h
  have hfind_y : findPos? cs_t ay_t = some (k, r₀ - t) := by
    have h := findPos?_entryAt_of_mem hstate.1 (hall_t ▸ hpy_t_mem); rwa [hent_py] at h
  have hpx'_nl : px'.1 = j ∧ IsNonLastPos cs px' :=
    ⟨rfl, mk_mem_allPositions hj (by omega), by dsimp [px', lj]; omega⟩
  have hpy'_mem : py'.1 = k ∧ py' ∈ allPositions cs := by
    dsimp only [py']; split_ifs <;> exact ⟨rfl, mk_mem_allPositions hk (by omega)⟩
  have hent_px' : entryAt cs₁ px' = entryAt cs px' :=
    hstate1.2.2.2.2 px' hpx'_nl.2.1 fun s _ ↦
      ⟨fun h ↦ by have := (Prod.mk.inj h).2; omega, fun h ↦ by have := (Prod.mk.inj h).1; omega⟩
  have hent_py' : entryAt cs₁ py' = entryAt cs py' := hstate1.2.2.2.2 py' hpy'_mem.2 fun s _ ↦ by
    dsimp only [py']; split_ifs <;> exact
      ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega, fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
  have hprev_px : prevAtPos cs₁ (j, lj - 1 - t) = entryAt cs px' := by
    rw [prevAtPos_eq, ite_eq_right (Nat.ne_of_gt hrj_pos),
      show lj - 1 - t - 1 = lj - 1 - (t + 1) by omega, hent_px']
  have hpy_rels : prevAtPos cs₁ (k, r₀ - t) = entryAt cs py' ∧
      nextAtPos cs py' = entryAt cs (k, r₀ - t) ∧
      nextAtPos cs_t py' = entryAt cs (k, r₀ - t) := by
    by_cases hr0t : r₀ - t = 0
    · have hpy'0 : py' = (k, lk - 1) := by simp [py', hr0t]
      have hl_cs := isLastPos_last hop.isCycleDecomp hk; have hl_t : IsLastPos cs_t (k, lk - 1) :=
        ⟨hall_t ▸ hl_cs.1, by dsimp [lk]; rw [hstate.2.2.1]; omega⟩
      refine ⟨by rw [prevAtPos_eq, ite_eq_left hr0t, hstate1.2.2.1 k, ← hpy'0, hent_py'],
        by rw [hpy'0, nextAtPos_of_isLastPos hl_cs, hr0t]; rfl, ?_⟩
      rw [hpy'0, nextAtPos_of_isLastPos hl_t]
      change entryAt cs_t (k, 0) = entryAt cs (k, r₀ - t); rw [← hr0t, hent_py]
    · have hpy'1 : py' = (k, r₀ - t - 1) := by simp [py', hr0t]
      have hnl_cs : IsNonLastPos cs (k, r₀ - t - 1) :=
        ⟨mk_mem_allPositions hk (by omega), by dsimp; omega⟩
      have hnl_t : IsNonLastPos cs_t (k, r₀ - t - 1) :=
        ⟨hall_t ▸ hnl_cs.1, by dsimp; rw [hstate.2.2.1]; omega⟩
      have heq_pos : (k, r₀ - t - 1 + 1) = (k, r₀ - t) := Prod.ext rfl (by omega)
      exact ⟨by rw [prevAtPos_eq, ite_eq_right hr0t, ← hpy'1, hent_py'],
        by rw [hpy'1, nextAtPos_of_isNonLastPos hnl_cs, heq_pos],
        by rw [hpy'1, nextAtPos_of_isNonLastPos hnl_t, heq_pos, hent_py]⟩
  have hnext_cs_px' : nextAtPos cs px' = entryAt cs (j, lj - 1 - t) := by
    rw [nextAtPos_of_isNonLastPos hpx'_nl.2]
    exact congrArg (entryAt cs) (Prod.ext rfl (by dsimp [px']; omega))
  have hnext_cs1_px' : nextAtPos cs₁ px' =
      (entryAt cs (j, lj - 1 - t)).sign * ((entryAt cs (k, r₀ - t)).natAbs : ℤ) := by
    rw [nextAtPos_swapEntries hax_bds.1 hay_bds.1, nextAtPos_of_isNonLastPos
      ⟨hall_t ▸ hpx'_nl.2.1, by rw [hstate.2.2.1]; exact hpx'_nl.2.2⟩,
      show (px'.1, px'.2 + 1) = (j, lj - 1 - t) from Prod.ext rfl (by dsimp [px']; omega),
      hent_px, swapAbsVal_def, ite_eq_left rfl]
  have hnext_cs1_py' : nextAtPos cs₁ py' =
      (entryAt cs (k, r₀ - t)).sign * ((entryAt cs (j, lj - 1 - t)).natAbs : ℤ) := by
    rw [nextAtPos_swapEntries hax_bds.1 hay_bds.1, hpy_rels.2.2, swapAbsVal_def,
      ite_eq_right hne_t.symm, ite_eq_left rfl]
  have hstep_iff := swapPred_after_step_iff hop hstate1.1 hall₁ hjk hpx'_nl hpy'_mem hent_px'
    hent_py' (by rw [hnext_cs1_px', hnext_cs_px', hpy_rels.2.1])
    (by rw [hnext_cs1_py', hnext_cs_px', hpy_rels.2.1])
    (hnext_cs_px'.symm ▸ hax_bds.1) (hpy_rels.2.1.symm ▸ hay_bds.1)
    (by rw [hnext_cs_px', hpy_rels.2.1]; exact hdiff_t)
  rw [hnext_cs_px', hpy_rels.2.1] at hstep_iff
  refine ⟨hstate1, fun f hf ↦ ?_, hstep_iff, fun hcont ↦ ?_⟩
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [alg1While2WithPairs_succ, ite_eq_right hne_t, ite_eq_left hsp_t,
      ite_eq_right hnot_first, hfind_x, hfind_y]
    dsimp only; rw [hprev_px, hpy_rels.1, Nat.add_sub_cancel]
  · obtain ⟨hsign_eq, _⟩ := hstep_iff.mp hcont; by_contra hr0t_le
    have hy_head : entryAt cs (k, r₀ - t) = cycleHead cs k := by
      rw [Nat.eq_zero_of_not_pos hr0t_le]; rfl
    have hux_le := hop.op_first.2 j hj j le_rfl (lj - 1 - t)
      (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hlj_pos Nat.zero_lt_one))
    obtain ⟨hh_pos, hu_neg, _⟩ := partner_opposite_sign_of_head_gap
      (Int.lt_of_le_of_lt (Int.add_le_add_right hux_le 1) hgap) hax_bds.1
      (hy_head ▸ hay_bds.1) (hy_head ▸ hdiff_t)
    rw [hy_head, Int.sign_eq_neg_one_of_neg hu_neg, Int.sign_eq_one_of_pos hh_pos] at hsign_eq
    norm_num at hsign_eq

private lemma chain_from_step {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j k r₀ : ℕ} {swapped : Finset ℕ} (hop : OrderProperties n π initCs j cs swapped)
    (hjk : j < k) (hk : k < cs.length) (hr₀_lt : r₀ + 1 < (cs.getD k []).length)
    (hgap : cycleHead cs j + 1 < cycleHead cs k) :
    ∀ rem t : ℕ, rem = (cs.getD j []).length - 1 - t → t < (cs.getD j []).length → t ≤ r₀ →
      ∀ cs_t : List (List ℤ), IsPrefixSwappedState n cs j k r₀ t cs_t →
      swapPred n π (cycleDecompToSignedPerm n cs_t)
        (entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs
        (entryAt cs (k, r₀ - t)).natAbs = true →
      ∀ f₁ f₂ : ℕ, (cs.getD j []).length - t ≤ f₁ → (cs.getD j []).length - t ≤ f₂ →
        alg1While2WithPairs n π j f₁ cs_t
          (entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs
          (entryAt cs (k, r₀ - t)).natAbs =
        alg1While2WithPairs n π j f₂ cs_t
          (entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs
          (entryAt cs (k, r₀ - t)).natAbs ∧
        ∃ m : ℕ, 1 ≤ m ∧ t + m ≤ (cs.getD j []).length ∧ t + m ≤ r₀ + 1 ∧
          (alg1While2WithPairs n π j f₁ cs_t
            (entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs
            (entryAt cs (k, r₀ - t)).natAbs).2 = (List.range m).map (fun d ↦
              ((entryAt cs (j, (cs.getD j []).length - 1 - (t + d))).natAbs,
                (entryAt cs (k, r₀ - (t + d))).natAbs)) ∧
          (∀ d, d + 1 < m → 0 < (cs.getD j []).length - 1 - (t + d) ∧ 0 < r₀ - (t + d) ∧
            (entryAt cs (j, (cs.getD j []).length - 1 - (t + d))).sign =
              (entryAt cs (k, r₀ - (t + d))).sign ∧
            ((entryAt cs (j, (cs.getD j []).length - 1 - (t + d + 1))).natAbs + 1 =
                (entryAt cs (k, r₀ - (t + d + 1))).natAbs ∨
              (entryAt cs (k, r₀ - (t + d + 1))).natAbs + 1 =
                (entryAt cs (j, (cs.getD j []).length - 1 - (t + d + 1))).natAbs)) ∧
          (let px := (j, (cs.getD j []).length - 1 - (t + m - 1))
            let py := (k, r₀ - (t + m - 1))
            px.2 = 0 ∨ (entryAt cs px).sign ≠ (entryAt cs py).sign ∨
              ¬ ((prevAtPos cs px).natAbs + 1 = (prevAtPos cs py).natAbs ∨
                (prevAtPos cs py).natAbs + 1 = (prevAtPos cs px).natAbs)) ∧
          IsPrefixSwappedState n cs j k r₀ (t + m)
            (alg1While2WithPairs n π j f₁ cs_t
              (entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs
              (entryAt cs (k, r₀ - t)).natAbs).1 := by
  have hj : j < cs.length := lt_trans hjk hk
  have hlj_pos : 0 < (cs.getD j []).length := cycle_len_pos hop.isCycleDecomp hj
  intro rem; induction rem with
  | zero =>
    intro t hrem ht_lj ht_r₀ cs_t hstate hsp_t f₁ f₂ hf₁ hf₂
    obtain ⟨_, _, hent_px, _, hstate1⟩ :=
      isPrefixSwappedState_step hop.isCycleDecomp hjk hk hr₀_lt ht_lj ht_r₀ hstate
    set ax_t := (entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs
    set ay_t := (entryAt cs (k, r₀ - t)).natAbs; have hne_t : ax_t ≠ ay_t := by
      obtain ⟨h, _, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp_t; omega
    have hfirst_cond : ax_t = (cycleHead cs_t j).natAbs ∨ ay_t = (cycleHead cs_t j).natAbs :=
      Or.inl <| by
        change ax_t = (entryAt cs_t (j, 0)).natAbs
        rw [← show (j, (cs.getD j []).length - 1 - t) = (j, 0) from Prod.ext rfl hrem.symm,
          hent_px]
    have heval_f : ∀ f : ℕ, 1 ≤ f → alg1While2WithPairs n π j f cs_t ax_t ay_t =
        (swapEntries cs_t ax_t ay_t, [(ax_t, ay_t)]) := fun f hf ↦ by
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [alg1While2WithPairs_succ, ite_eq_right hne_t, ite_eq_left hsp_t,
        ite_eq_left hfirst_cond]
    have heq1 := heval_f f₁ (by omega)
    refine ⟨heq1.trans (heval_f f₂ (by omega)).symm, 1, le_rfl, by omega, by omega,
      by rw [heq1]; simp [ax_t, ay_t], fun _ _ ↦ by omega, Or.inl (by dsimp; omega),
      by rw [heq1]; exact hstate1⟩
  | succ rem' ih =>
    intro t hrem ht_lj ht_r₀ cs_t hstate hsp_t f₁ f₂ hf₁ hf₂
    have hrj_pos : 0 < (cs.getD j []).length - 1 - t := by rw [← hrem]; exact Nat.succ_pos rem'
    have ht1 : t + 1 < (cs.getD j []).length := by omega
    obtain ⟨hstate1, hunroll, hstep_iff, hpos_rk⟩ :=
      chain_step_aux hop hjk hk hr₀_lt hgap ht1 ht_r₀ hstate hsp_t
    dsimp only at hstate1 hunroll hstep_iff hpos_rk
    set ax_t := (entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs
    set ay_t := (entryAt cs (k, r₀ - t)).natAbs; set cs₁ := swapEntries cs_t ax_t ay_t
    set px' := (j, (cs.getD j []).length - 1 - (t + 1))
    set py' := if r₀ - t = 0 then (k, (cs.getD k []).length - 1) else (k, r₀ - t - 1)
    by_cases hcont : swapPred n π (cycleDecompToSignedPerm n cs₁)
        (entryAt cs px').natAbs (entryAt cs py').natAbs = true
    · have hr0t_pos := hpos_rk hcont; obtain ⟨hsign_eq, hconsec_next⟩ := hstep_iff.mp hcont
      have hpy'_eq : py' = (k, r₀ - (t + 1)) := by
        dsimp only [py']; rw [ite_eq_right (Nat.ne_of_gt hr0t_pos)]
        exact congrArg (k, ·) (by omega)
      obtain ⟨hsub_eq, m', hm'1, hm'_lj, hm'_r0, hm'_pairs, hm'_cont, hm'_term, hm'_st⟩ :=
        ih (t + 1) (by omega) ht1 (by omega) cs₁ hstate1 (hpy'_eq ▸ hcont) (f₁ - 1) (f₂ - 1)
          (by omega) (by omega)
      have hunroll_fn : ∀ f, 2 ≤ f → alg1While2WithPairs n π j f cs_t ax_t ay_t =
          let sub := alg1While2WithPairs n π j (f - 1) cs₁
            (entryAt cs (j, (cs.getD j []).length - 1 - (t + 1))).natAbs
            (entryAt cs (k, r₀ - (t + 1))).natAbs
          (sub.1, (ax_t, ay_t) :: sub.2) := fun f hf ↦ by
        have h := hunroll f hf; rwa [hpy'_eq] at h
      have hunroll1 := hunroll_fn f₁ (by omega)
      refine ⟨hunroll1.trans ((congrArg (fun sub ↦ (sub.1, (ax_t, ay_t) :: sub.2)) hsub_eq).trans
        (hunroll_fn f₂ (by omega)).symm), m' + 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hunroll1]; dsimp only
        rw [hm'_pairs, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
        congr 1; exact List.map_congr_left fun d _ ↦ by
          simp only [Function.comp_apply, show t + 1 + d = t + (d + 1) by omega]
      · intro d hd; rcases d with _ | d
        · rw [Nat.add_zero]; exact ⟨hrj_pos, hr0t_pos, hsign_eq, hpy'_eq ▸ hconsec_next⟩
        · rw [show t + (d + 1) = t + 1 + d by omega]; exact hm'_cont d (by omega)
      · dsimp only; rw [show t + (m' + 1) - 1 = t + 1 + m' - 1 by omega]; exact hm'_term
      · rw [show t + (m' + 1) = t + 1 + m' by omega, hunroll1]; exact hm'_st
    · have hres : ∀ f, 2 ≤ f →
          alg1While2WithPairs n π j f cs_t ax_t ay_t = (cs₁, [(ax_t, ay_t)]) := fun f hf ↦ by
        rw [hunroll f hf, alg1While2WithPairs_of_swapPred_false (Bool.eq_false_iff.mpr hcont)]
      have hres1 := hres f₁ (by omega)
      refine ⟨hres1.trans (hres f₂ (by omega)).symm, 1, le_rfl, by omega, by omega,
        by rw [hres1]; simp [ax_t, ay_t], fun _ _ ↦ by omega, ?_, by rw [hres1]; exact hstate1⟩
      have hnot_both := fun hb ↦ hcont (hstep_iff.mpr hb); simp only [Nat.add_sub_cancel]
      rw [show prevAtPos cs (j, (cs.getD j []).length - 1 - t) = entryAt cs px' from by
          rw [prevAtPos_eq, ite_eq_right (Nat.ne_of_gt hrj_pos)]
          exact congrArg (entryAt cs) (Prod.ext rfl (by dsimp [px']; omega)),
        show prevAtPos cs (k, r₀ - t) = entryAt cs py' from by
          by_cases hr0t : r₀ - t = 0 <;> simp [prevAtPos_eq, py', hr0t]]
      by_cases hsgn : (entryAt cs (j, (cs.getD j []).length - 1 - t)).sign =
          (entryAt cs (k, r₀ - t)).sign
      · exact Or.inr (Or.inr fun hc ↦ hnot_both ⟨hsgn, hc⟩)
      · exact Or.inr (Or.inl hsgn)

/-- Exact trajectory and continuation/termination characterization of the inner `while` loop
`alg1While2WithPairs` from any state `cs` satisfying `OrderProperties` when an initial swap is
triggered at `(cycleLast cs j).natAbs` and `ay`. -/
theorem alg1While2WithPairs_chain {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j fuel : ℕ} {swapped : Finset ℕ} {ay : ℕ} (hop : OrderProperties n π initCs j cs swapped)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs ay = true)
    (hfuel : (cs.getD j []).length ≤ fuel) :
    let lj := (cs.getD j []).length
    let res := alg1While2WithPairs n π j fuel cs (cycleLast cs j).natAbs ay
    j < cs.length ∧ lj + 2 ≤ n ∧
      res = alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay ∧
      ∃ k r₀ s : ℕ, j < k ∧ k < cs.length ∧ IsNonLastPos cs (k, r₀) ∧
        (entryAt cs (k, r₀)).natAbs = ay ∧
        evalSigned π ay < evalSigned π (cycleLast cs j).natAbs ∧
        evalSigned (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs <
          evalSigned (cycleDecompToSignedPerm n cs) ay ∧
        cycleHead cs j + 1 < cycleHead cs k ∧ 1 ≤ s ∧ s ≤ lj ∧ s ≤ r₀ + 1 ∧
        res.2 = (List.range s).map (fun t ↦
          ((entryAt cs (j, lj - 1 - t)).natAbs, (entryAt cs (k, r₀ - t)).natAbs)) ∧
        (∀ t, t + 1 < s → 0 < lj - 1 - t ∧ 0 < r₀ - t ∧
          (entryAt cs (j, lj - 1 - t)).sign = (entryAt cs (k, r₀ - t)).sign ∧
          ((entryAt cs (j, lj - 1 - (t + 1))).natAbs + 1 =
              (entryAt cs (k, r₀ - (t + 1))).natAbs ∨
            (entryAt cs (k, r₀ - (t + 1))).natAbs + 1 =
              (entryAt cs (j, lj - 1 - (t + 1))).natAbs)) ∧
        (let px := (j, lj - 1 - (s - 1)); let py := (k, r₀ - (s - 1))
          px.2 = 0 ∨ (entryAt cs px).sign ≠ (entryAt cs py).sign ∨
            ¬ ((prevAtPos cs px).natAbs + 1 = (prevAtPos cs py).natAbs ∨
              (prevAtPos cs py).natAbs + 1 = (prevAtPos cs px).natAbs)) ∧
        (∀ t < s,
          entryAt res.1 (j, lj - 1 - t) =
            swapAbsVal (entryAt cs (j, lj - 1 - t)).natAbs (entryAt cs (k, r₀ - t)).natAbs
              (entryAt cs (j, lj - 1 - t)) ∧
          entryAt res.1 (k, r₀ - t) =
            swapAbsVal (entryAt cs (j, lj - 1 - t)).natAbs (entryAt cs (k, r₀ - t)).natAbs
              (entryAt cs (k, r₀ - t))) ∧
        (∀ p ∈ allPositions cs, (∀ t < s, p ≠ (j, lj - 1 - t) ∧ p ≠ (k, r₀ - t)) →
          entryAt res.1 p = entryAt cs p ∧
            (entryAt cs p).natAbs ∉ res.2.flatMap fun q ↦ [q.1, q.2]) := by
  obtain ⟨hj, hlj_le_n, k, r₀, hjk, hk, hnl_r₀, hay_eq, hpi_lt, hsig_lt, hgap⟩ :=
    first_swap_setup hop hsp
  set lj := (cs.getD j []).length; have hlj_pos := cycle_len_pos hop.isCycleDecomp hj
  have hsp0 : swapPred n π (cycleDecompToSignedPerm n cs)
      (entryAt cs (j, lj - 1 - 0)).natAbs (entryAt cs (k, r₀ - 0)).natAbs = true := by
    rw [Nat.sub_zero, entryAt_last hop.isCycleDecomp hj, Nat.sub_zero, hay_eq]; exact hsp
  obtain ⟨heq_fuel, s, hs1, hs_lj, hs_r0, hpairs, hcont, hterm, hst_final⟩ :=
    chain_from_step hop hjk hk hnl_r₀.2 hgap (lj - 1) 0 (by omega) hlj_pos (Nat.zero_le _) cs
      ⟨hop.isCycleDecomp, rfl, fun _ ↦ rfl, fun _ hu ↦ by omega, fun _ _ _ ↦ rfl⟩
      hsp0 fuel n (by omega) (by omega)
  simp only [Nat.sub_zero, hay_eq, Nat.zero_add] at heq_fuel hpairs hcont hterm hst_final
  rw [entryAt_last hop.isCycleDecomp hj] at heq_fuel hpairs hst_final
  have hr₀_lt : r₀ + 1 < (cs.getD k []).length := hnl_r₀.2
  refine ⟨hj, hlj_le_n, heq_fuel, k, r₀, s, hjk, hk, hnl_r₀, hay_eq, hpi_lt, hsig_lt, hgap,
    hs1, by omega, by omega, hpairs, hcont, hterm, hst_final.2.2.2.1, fun p hp hp_ne ↦
    ⟨hst_final.2.2.2.2 p hp hp_ne, fun hmem ↦ by
      rw [hpairs, List.mem_flatMap] at hmem; obtain ⟨q, hq_mem, hq_in⟩ := hmem
      obtain ⟨t, ht_range, rfl⟩ := List.mem_map.mp hq_mem
      have ht_lt := List.mem_range.mp ht_range; rcases List.mem_cons.mp hq_in with h1 | h2
      · exact (hp_ne t ht_lt).1
          (inj_pos_of_natAbs_eq' hop.isCycleDecomp hp (mk_mem_allPositions hj (by omega)) h1)
      · exact (hp_ne t ht_lt).2 (inj_pos_of_natAbs_eq' hop.isCycleDecomp hp
          (mk_mem_allPositions hk (by omega)) (List.mem_singleton.mp h2))⟩⟩

/-- Continuation and termination criterion for the inner `while` loop of Algorithm 1: under
`OrderProperties`, each swap exchanges `(j, ℓ_j - 1 - t)` with `(k, r_0 - t)` and continues iff
neither the first entry of `σ_j` was swapped, nor the swapped entries had opposite signs, nor the
preceding entries had absolute values differing by more than `1`. -/
theorem alg1While2_continued_swaps {n : ℕ} {π : SignedPerm (n + 1)} {initCs cs : List (List ℤ)}
    {j : ℕ} {swapped : Finset ℕ} {ε : ℤ} (hop : OrderProperties n π initCs j cs swapped)
    (hsp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs = true) :
    let z := cycleLast cs j; let lj := (cs.getD j []).length
    let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    ∃ k r₀ s : ℕ, j < k ∧ k < cs.length ∧ IsNonLastPos cs (k, r₀) ∧
      (entryAt cs (k, r₀)).natAbs = (z + ε).natAbs ∧ 1 ≤ s ∧ s ≤ lj ∧ s ≤ r₀ + 1 ∧
      res.2 = (List.range s).map (fun t ↦
        ((entryAt cs (j, lj - 1 - t)).natAbs, (entryAt cs (k, r₀ - t)).natAbs)) ∧
      (∀ t < s, let px := (j, lj - 1 - t); let py := (k, r₀ - t)
        t + 1 = s ↔ px.2 = 0 ∨ (entryAt cs px).sign ≠ (entryAt cs py).sign ∨
          ¬ ((prevAtPos cs px).natAbs + 1 = (prevAtPos cs py).natAbs ∨
            (prevAtPos cs py).natAbs + 1 = (prevAtPos cs px).natAbs)) := by
  obtain ⟨_, _, _, k, r₀, s, hjk, hk, hnl, hay, _, _, _, hs1, hs_lj, hs_r0, hpairs, hcont,
    hterm, _, _⟩ := alg1While2WithPairs_chain hop hsp
    (Nat.le_of_add_right_le (first_swap_setup hop hsp).2.1)
  refine ⟨k, r₀, s, hjk, hk, hnl, hay, hs1, hs_lj, hs_r0, hpairs, fun t ht ↦ ?_⟩
  dsimp only; refine ⟨fun heq ↦ (show t = s - 1 by omega) ▸ hterm, fun hstop ↦ ?_⟩
  by_contra hne; obtain ⟨hrj, hrk, hsgn, _⟩ := hcont t (by omega)
  rcases hstop with h0 | hsgn_ne | hnot_c
  · omega
  · exact hsgn_ne hsgn
  · apply hnot_c
    rw [prevAtPos_eq, ite_eq_right (Nat.ne_of_gt hrj), prevAtPos_eq,
      ite_eq_right (Nat.ne_of_gt hrk)]
    rwa [show (cs.getD j []).length - 1 - t - 1 = (cs.getD j []).length - 1 - (t + 1) by omega,
      show r₀ - t - 1 = r₀ - (t + 1) by omega]

end ContinuedSwapsChain

section StructuralSwapAndOrderLemmas

private lemma single_swap_order_preservations {n j k : ℕ} {c : List (List ℤ)}
    (hcd : IsCycleDecomp n c) (hjk : j < k) {px py : ℕ × ℕ}
    (hpx : px ∈ allPositions c ∧ px.1 = j) (hpy : py ∈ allPositions c ∧ py.1 = k)
    (hdiff : (entryAt c px).natAbs + 1 = (entryAt c py).natAbs ∨
      (entryAt c py).natAbs + 1 = (entryAt c px).natAbs)
    (hheads_opp : px = (j, 0) → py = (k, 0) → entryAt c (j, 0) < 0 ∧ 0 < entryAt c (k, 0)) :
    let ax := (entryAt c px).natAbs; let ay := (entryAt c py).natAbs
    let c' := swapEntries c ax ay
    (∀ i < c.length, ∀ r₁ < (c.getD i []).length, ∀ r₂ < (c.getD i []).length,
      (entryAt c' (i, r₁) < entryAt c' (i, r₂) ↔ entryAt c (i, r₁) < entryAt c (i, r₂))) ∧
    (∀ q₁ ∈ allPositions c, ∀ q₂ ∈ allPositions c, q₁.1 ≠ j → q₂.1 ≠ j →
      (entryAt c' q₁ < entryAt c' q₂ ↔ entryAt c q₁ < entryAt c q₂)) ∧
    ((∀ i₁ i₂, i₁ < i₂ → i₂ < c.length → cycleHead c i₁ < cycleHead c i₂) →
      (∀ i₁ i₂, i₁ < i₂ → i₂ < c.length → cycleHead c' i₁ < cycleHead c' i₂)) := by
  intro ax ay c'
  have hax_bds := entryAt_natAbs_bds hcd hpx.1; have hay_bds := entryAt_natAbs_bds hcd hpy.1
  have hdiff_z : (ax : ℤ) - ay = 1 ∨ (ay : ℤ) - ax = 1 := by omega
  have hne_fst : ∀ {q : ℕ × ℕ}, q ∈ allPositions c → q.1 ≠ j → (entryAt c q).natAbs ≠ ax :=
    fun hq hqj h ↦ hqj ((congrArg Prod.fst (inj_pos_of_natAbs_eq' hcd hq hpx.1 h)).trans hpx.2)
  have hne_fst_k : ∀ {q : ℕ × ℕ}, q ∈ allPositions c → q.1 ≠ k → (entryAt c q).natAbs ≠ ay :=
    fun hq hqk h ↦ hqk ((congrArg Prod.fst (inj_pos_of_natAbs_eq' hcd hq hpy.1 h)).trans hpy.2)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi r₁ hr₁ r₂ hr₂; rcases eq_or_ne r₁ r₂ with rfl | hne_r; · simp
    have hq₁ := mk_mem_allPositions hi hr₁; have hq₂ := mk_mem_allPositions hi hr₂
    have hne_abs := natAbs_ne_of_ne_pos hcd hq₁ hq₂ fun h ↦ hne_r (Prod.mk.inj h).2
    rw [entryAt_swapEntries hax_bds.1 hay_bds.1, entryAt_swapEntries hax_bds.1 hay_bds.1]
    by_cases hij : i = j
    · rw [swapAbsVal_comm ax ay, swapAbsVal_comm ax ay (entryAt c (i, r₂))]
      exact swapAbsVal_lt_swapAbsVal_iff hay_bds.1 hax_bds.1 hdiff_z.symm
        (hne_fst_k hq₁ (by omega)) (hne_fst_k hq₂ (by omega)) hne_abs
    · exact swapAbsVal_lt_swapAbsVal_iff hax_bds.1 hay_bds.1 hdiff_z
        (hne_fst hq₁ hij) (hne_fst hq₂ hij) hne_abs
  · intro q₁ hq₁ q₂ hq₂ hq₁j hq₂j; rcases eq_or_ne q₁ q₂ with rfl | hne_q; · simp
    rw [entryAt_swapEntries hax_bds.1 hay_bds.1, entryAt_swapEntries hax_bds.1 hay_bds.1]
    exact swapAbsVal_lt_swapAbsVal_iff hax_bds.1 hay_bds.1 hdiff_z
      (hne_fst hq₁ hq₁j) (hne_fst hq₂ hq₂j) (natAbs_ne_of_ne_pos hcd hq₁ hq₂ hne_q)
  · intro hinc i₁ i₂ h12 hi₂
    have hi₁ : i₁ < c.length := lt_trans h12 hi₂; have hlt0 := hinc i₁ i₂ h12 hi₂
    have hq₁ := mk_mem_allPositions hi₁ (cycle_len_pos hcd hi₁)
    have hq₂ := mk_mem_allPositions hi₂ (cycle_len_pos hcd hi₂)
    have hne_abs := natAbs_ne_of_ne_pos hcd hq₁ hq₂ fun h ↦ by have := (Prod.mk.inj h).1; omega
    rw [cycleHead_swapEntries hax_bds.1 hay_bds.1, cycleHead_swapEntries hax_bds.1 hay_bds.1]
    by_cases hx_none : (cycleHead c i₁).natAbs ≠ ax ∧ (cycleHead c i₂).natAbs ≠ ax
    · exact (swapAbsVal_lt_swapAbsVal_iff hax_bds.1 hay_bds.1 hdiff_z hx_none.1 hx_none.2
        hne_abs).mpr hlt0
    · by_cases hy_none : (cycleHead c i₁).natAbs ≠ ay ∧ (cycleHead c i₂).natAbs ≠ ay
      · rw [swapAbsVal_comm ax ay, swapAbsVal_comm ax ay (cycleHead c i₂)]
        exact (swapAbsVal_lt_swapAbsVal_iff hay_bds.1 hax_bds.1 hdiff_z.symm hy_none.1 hy_none.2
          hne_abs).mpr hlt0
      · push Not at hx_none hy_none
        have hpx_eq : (i₁, 0) = px ∧ (i₂, 0) = py := by
          by_cases hx1 : (cycleHead c i₁).natAbs = ax
          · have hy1_ne : (cycleHead c i₁).natAbs ≠ ay := fun hy1 ↦ by
              have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hcd hpx.1 hpy.1 (hx1.symm.trans hy1))).1
              omega
            exact ⟨inj_pos_of_natAbs_eq' hcd hq₁ hpx.1 hx1,
              inj_pos_of_natAbs_eq' hcd hq₂ hpy.1 (hy_none hy1_ne)⟩
          · have hp2 := inj_pos_of_natAbs_eq' hcd hq₂ hpx.1 (hx_none hx1)
            have hy2_ne : (cycleHead c i₂).natAbs ≠ ay := fun hy2 ↦ by
              have := (Prod.mk.inj
                (inj_pos_of_natAbs_eq' hcd hpx.1 hpy.1 ((hx_none hx1).symm.trans hy2))).1
              omega
            have hp1 : (i₁, 0) = py := if hy1 : (cycleHead c i₁).natAbs = ay then
              inj_pos_of_natAbs_eq' hcd hq₁ hpy.1 hy1 else absurd (hy_none hy1) hy2_ne
            have := (congrArg Prod.fst hp1).trans hpy.2
            have := (congrArg Prod.fst hp2).trans hpx.2; omega
        have hi₁j : i₁ = j := (congrArg Prod.fst hpx_eq.1).trans hpx.2
        have hi₂k : i₂ = k := (congrArg Prod.fst hpx_eq.2).trans hpy.2; subst hi₁j; subst hi₂k
        obtain ⟨hu_neg, hv_pos⟩ := hheads_opp hpx_eq.1.symm hpx_eq.2.symm
        have hu'_neg : swapAbsVal ax ay (cycleHead c i₁) < 0 :=
          (swapAbsVal_lt_zero_iff hax_bds.1 hay_bds.1 _).mpr hu_neg
        have hv'_nneg : ¬ swapAbsVal ax ay (cycleHead c i₂) < 0 := by
          rw [swapAbsVal_lt_zero_iff hax_bds.1 hay_bds.1]; exact not_lt.mpr (le_of_lt hv_pos)
        have hv'_ne0 : swapAbsVal ax ay (cycleHead c i₂) ≠ 0 := fun h0 ↦ by
          have habs0 := congrArg Int.natAbs h0; have hk_ay : (cycleHead c i₂).natAbs = ay := by
            change (entryAt c (i₂, 0)).natAbs = (entryAt c py).natAbs; rw [hpx_eq.2]
          rw [natAbs_swapAbsVal hax_bds.1 hay_bds.1, hk_ay,
            ite_eq_right (by omega : ay ≠ ax), ite_eq_left rfl] at habs0; simp at habs0; omega
        change swapAbsVal ax ay (cycleHead c i₁) < swapAbsVal ax ay (cycleHead c i₂); omega

private lemma chain_order_preservations {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ay : ℕ}
    (hop : OrderProperties n π initCs j cs swapped) :
    let cs' := alg1While2 n π j n cs (cycleLast cs j).natAbs ay
    (∀ i < cs.length, ∀ r₁ < (cs.getD i []).length, ∀ r₂ < (cs.getD i []).length,
      (entryAt cs' (i, r₁) < entryAt cs' (i, r₂) ↔ entryAt cs (i, r₁) < entryAt cs (i, r₂))) ∧
    (∀ q₁ ∈ allPositions cs, ∀ q₂ ∈ allPositions cs, q₁.1 ≠ j → q₂.1 ≠ j →
      (entryAt cs' q₁ < entryAt cs' q₂ ↔ entryAt cs q₁ < entryAt cs q₂)) ∧
    (∀ i₁ i₂, i₁ < i₂ → i₂ < cs.length → cycleHead cs' i₁ < cycleHead cs' i₂) := by
  intro cs'
  by_cases hsp : swapPred n π (cycleDecompToSignedPerm n cs) (cycleLast cs j).natAbs ay = true
  · obtain ⟨hj, _, _, k, r₀, s, hjk, hk, hnl, _, _, _, hgap, _, hs_lj, hs_r0, hpairs, _, _, _,
      _⟩ := alg1While2WithPairs_chain hop hsp
        (Nat.le_of_add_right_le (first_swap_setup hop hsp).2.1)
    have hr₀_lt : r₀ + 1 < (cs.getD k []).length := hnl.2; set lj := (cs.getD j []).length
    let cmFn := fun m ↦ ((List.range m).map fun t ↦
      ((entryAt cs (j, lj - 1 - t)).natAbs, (entryAt cs (k, r₀ - t)).natAbs)).foldl
        (fun c q ↦ swapEntries c q.1 q.2) cs
    have hfold : cs' = cmFn s := by
      change (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay).1 = _
      rw [fst_alg1While2WithPairs_eq_foldl, hpairs]
    have hind : ∀ m ≤ s, IsPrefixSwappedState n cs j k r₀ m (cmFn m) ∧
        (∀ i < cs.length, ∀ r₁ < (cs.getD i []).length, ∀ r₂ < (cs.getD i []).length,
          (entryAt (cmFn m) (i, r₁) < entryAt (cmFn m) (i, r₂) ↔
            entryAt cs (i, r₁) < entryAt cs (i, r₂))) ∧
        (∀ q₁ ∈ allPositions cs, ∀ q₂ ∈ allPositions cs, q₁.1 ≠ j → q₂.1 ≠ j →
          (entryAt (cmFn m) q₁ < entryAt (cmFn m) q₂ ↔ entryAt cs q₁ < entryAt cs q₂)) ∧
        (∀ i₁ i₂, i₁ < i₂ → i₂ < cs.length →
          cycleHead (cmFn m) i₁ < cycleHead (cmFn m) i₂) := by
      intro m hm; induction m with
      | zero =>
        exact ⟨⟨hop.isCycleDecomp, rfl, fun _ ↦ rfl, fun _ hu ↦ by omega, fun _ _ _ ↦ rfl⟩,
          fun _ _ _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ _ _ ↦ Iff.rfl, hop.op_first.1⟩
      | succ m ih =>
        obtain ⟨hstm, hrel_m, hout_m, hinc_m⟩ := ih (by omega)
        obtain ⟨hax_bds, hay_bds, hent_px, hent_py, hst_next⟩ :=
          isPrefixSwappedState_step hop.isCycleDecomp hjk hk hr₀_lt (by omega) (by omega) hstm
        have hall_m := allPositions_eq_of_lengths hstm.2.1 hstm.2.2.1
        have hq_mem : ((entryAt cs (j, lj - 1 - m)).natAbs, (entryAt cs (k, r₀ - m)).natAbs) ∈
            (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay).2 := by
          rw [hpairs]; exact List.mem_map_of_mem (List.mem_range.mpr (by omega))
        obtain ⟨_, _, hdiff_m⟩ := mem_pairs_alg1While2WithPairs_bounds hq_mem
        dsimp only at hdiff_m
        have hheads_opp : (j, lj - 1 - m) = (j, 0) → (k, r₀ - m) = (k, 0) →
            entryAt (cmFn m) (j, 0) < 0 ∧ 0 < entryAt (cmFn m) (k, 0) := fun h1 h2 ↦ by
          obtain ⟨hh, hu, _⟩ := partner_opposite_sign_of_head_gap hgap
            (by have := hax_bds.1; rwa [h1] at this) (by have := hay_bds.1; rwa [h2] at this)
            (by have := hdiff_m; rwa [h1, h2] at this)
          rw [show entryAt (cmFn m) (j, 0) = cycleHead cs j by
                have := hent_px; rwa [h1] at this,
            show entryAt (cmFn m) (k, 0) = cycleHead cs k by
              have := hent_py; rwa [h2] at this]
          exact ⟨hu, hh⟩
        have hsingle := single_swap_order_preservations hstm.1 hjk
          ⟨hall_m ▸ mk_mem_allPositions hj (by omega), rfl⟩
          ⟨hall_m ▸ mk_mem_allPositions hk (by omega), rfl⟩
          (by rwa [hent_px, hent_py]) hheads_opp
        dsimp only at hsingle; rw [hent_px, hent_py] at hsingle
        obtain ⟨hs_rel, hs_out, hs_inc⟩ := hsingle
        have hfold_succ : cmFn (m + 1) = swapEntries (cmFn m)
            (entryAt cs (j, lj - 1 - m)).natAbs (entryAt cs (k, r₀ - m)).natAbs := by
          dsimp only [cmFn]; rw [List.range_succ, List.map_append, List.map_singleton,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hfold_succ]; exact ⟨hst_next, fun i hi r₁ hr₁ r₂ hr₂ ↦
            (hs_rel i (hstm.2.1 ▸ hi) r₁ (hstm.2.2.1 i ▸ hr₁) r₂ (hstm.2.2.1 i ▸ hr₂)).trans
              (hrel_m i hi r₁ hr₁ r₂ hr₂),
          fun q₁ hq₁ q₂ hq₂ hq₁j hq₂j ↦
            (hs_out q₁ (hall_m ▸ hq₁) q₂ (hall_m ▸ hq₂) hq₁j hq₂j).trans
              (hout_m q₁ hq₁ q₂ hq₂ hq₁j hq₂j),
          fun i₁ i₂ h12 hi₂ ↦
            hs_inc (fun a b hab hb ↦ hinc_m a b hab (hstm.2.1 ▸ hb)) i₁ i₂ h12 (hstm.2.1 ▸ hi₂)⟩
    obtain ⟨_, hrel, hout, hinc⟩ := hind s le_rfl; rw [hfold]; exact ⟨hrel, hout, hinc⟩
  · have hcs'_eq : cs' = cs := by
      change (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs ay).1 = cs
      rw [alg1While2WithPairs_of_swapPred_false (Bool.eq_false_iff.mpr hsp)]
    rw [hcs'_eq]; exact ⟨fun _ _ _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ _ _ ↦ Iff.rfl, hop.op_first.1⟩

/-- Relative order between any two positions outside cycle `j` is preserved by `alg1While2`. -/
theorem entryAt_alg1While2_lt_iff_of_ne_cycle {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} {ay : ℕ}
    (hop : OrderProperties n π initCs j cs swapped)
    {q₁ q₂ : ℕ × ℕ} (hq₁ : q₁ ∈ allPositions cs) (hq₂ : q₂ ∈ allPositions cs)
    (hq₁j : q₁.1 ≠ j) (hq₂j : q₂.1 ≠ j) :
    let cs' := alg1While2 n π j n cs (cycleLast cs j).natAbs ay
    entryAt cs' q₁ < entryAt cs' q₂ ↔ entryAt cs q₁ < entryAt cs q₂ :=
  (chain_order_preservations hop).2.1 q₁ hq₁ q₂ hq₂ hq₁j hq₂j

/-- Swap property (I) holds for `cs`, and valid cycle decomposition structure, cycle lengths, and
order property (A) (within-cycle relative order) hold for the post-swap decomposition `cs'`. -/
theorem sp_right_and_op_relative_of_orderProperties {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} (ε : ℤ)
    (hop : OrderProperties n π initCs j cs swapped) :
    let z := cycleLast cs j
    let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    let cs' := res.1
    ((∀ q ∈ res.2, ∃ p₁ p₂ : ℕ × ℕ, p₁ ∈ allPositions cs ∧ p₂ ∈ allPositions cs ∧
        p₁.1 = j ∧ j < p₂.1 ∧ (entryAt cs p₁).natAbs = q.1 ∧ (entryAt cs p₂).natAbs = q.2) ∧
      (∀ p ∈ allPositions cs, p.1 < j → entryAt res.1 p = entryAt cs p)) ∧
    IsCycleDecomp n cs' ∧ cs'.length = initCs.length ∧
    (∀ i < cs'.length, (cs'.getD i []).length = (initCs.getD i []).length) ∧
    ((∀ i < cs'.length, ∀ r₁ < (cs'.getD i []).length, ∀ r₂ < (cs'.getD i []).length,
        (entryAt cs' (i, r₁) < entryAt cs' (i, r₂) ↔
          entryAt initCs (i, r₁) < entryAt initCs (i, r₂))) ∧
      (∀ i < cs'.length, ∀ r, 1 ≤ r → r < (cs'.getD i []).length →
        entryAt cs' (i, r) < cycleHead cs' i)) := by
  intro z res cs'; have hlen' := length_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  have hclen' := length_getD_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  obtain ⟨hrel_cs, _, _⟩ := chain_order_preservations (ay := (z + ε).natAbs) hop
  refine ⟨?_, isCycleDecomp_alg1While2WithPairs (n := n) (π := π) (j := j) (fuel := n)
      hop.isCycleDecomp z.natAbs (z + ε).natAbs, hlen'.trans hop.length_eq,
    fun i hi ↦ (hclen' i).trans (hop.cycle_length_eq i (hlen' ▸ hi)), ?_, ?_⟩
  · by_cases hsp : swapPred n π (cycleDecompToSignedPerm n cs) z.natAbs (z + ε).natAbs = true
    · obtain ⟨hj, _, _, k, r₀, s, hjk, hk, hnl, _, _, _, _, _, hs_lj, hs_r0, hpairs, _, _, _,
        hunsw⟩ := alg1While2WithPairs_chain hop hsp
          (Nat.le_of_add_right_le (first_swap_setup hop hsp).2.1)
      have hr₀_lt : r₀ + 1 < (cs.getD k []).length := hnl.2
      refine ⟨fun q hq ↦ ?_, fun p hp _ ↦ (hunsw p hp fun _ _ ↦
        ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega,
         fun h ↦ by have := (Prod.mk.inj h).1; omega⟩).1⟩
      rw [hpairs, List.mem_map] at hq; obtain ⟨t, ht, rfl⟩ := hq
      have ht_lt := List.mem_range.mp ht
      exact ⟨(j, (cs.getD j []).length - 1 - t), (k, r₀ - t), mk_mem_allPositions hj (by omega),
        mk_mem_allPositions hk (by omega), rfl, hjk, rfl, rfl⟩
    · rw [show res = (cs, []) from
        alg1While2WithPairs_of_swapPred_false (Bool.eq_false_iff.mpr hsp)]
      exact ⟨by simp, fun _ _ _ ↦ rfl⟩
  · intro i hi r₁ hr₁ r₂ hr₂; rw [hlen'] at hi; rw [hclen'] at hr₁ hr₂
    exact (hrel_cs i hi r₁ hr₁ r₂ hr₂).trans (hop.op_relative.1 i hi r₁ hr₁ r₂ hr₂)
  · intro i hi r hr1 hr; rw [hlen'] at hi; rw [hclen'] at hr
    exact (hrel_cs i hi r hr 0 (by omega)).mpr (hop.op_relative.2 i hi r hr1 hr)

/-- If `cycleHead cs (j + 1) = cycleHead cs j + 1`, then no swaps occur between cycle `j` and
cycle `j + 1` in `alg1While2WithPairs`. -/
theorem no_swaps_with_succ_of_cycleHead_eq_add_one {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} (ε : ℤ)
    (hop : OrderProperties n π initCs j cs swapped) (hj1 : j + 1 < cs.length)
    (hhead : cycleHead cs (j + 1) = cycleHead cs j + 1) :
    let z := cycleLast cs j
    let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    let sw := res.2.flatMap fun q ↦ [q.1, q.2]; ∀ r < (cs.getD (j + 1) []).length,
      entryAt res.1 (j + 1, r) = entryAt cs (j + 1, r) ∧
        (entryAt cs (j + 1, r)).natAbs ∉ sw := by
  intro z res sw r hr
  by_cases hsp : swapPred n π (cycleDecompToSignedPerm n cs) z.natAbs (z + ε).natAbs = true
  · obtain ⟨_, _, _, k, _, _, _, _, _, _, _, _, hgap, _, _, _, _, _, _, _, hunsw⟩ :=
      alg1While2WithPairs_chain hop hsp (Nat.le_of_add_right_le (first_swap_setup hop hsp).2.1)
    have hne_k : k ≠ j + 1 := fun heq ↦ by rw [heq, hhead] at hgap; omega
    exact hunsw (j + 1, r) (mk_mem_allPositions hj1 hr) fun _ _ ↦
      ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega, fun h ↦ hne_k (Prod.mk.inj h).1.symm⟩
  · simp [sw, res, alg1While2WithPairs_of_swapPred_false (Bool.eq_false_iff.mpr hsp)]

/-- If swaps occur between cycle `j` and cycle `k` (`j < k`) and a swap involves `cycleHead cs k`,
then `0 < cycleHead cs k` and its partner entry in cycle `j` equals `-cycleHead cs k + δ` for some
`δ ∈ {-1, 1}` (in particular `< 0`, opposite in sign to `cycleHead cs k`). -/
theorem cycleHead_pos_and_partner_eq_of_mem_swaps {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j k : ℕ} {swapped : Finset ℕ} {ε : ℤ}
    (hop : OrderProperties n π initCs j cs swapped) (hjk : j < k) (hk : k < cs.length)
    (hmem : (cycleHead cs k).natAbs ∈
      (alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs
        (cycleLast cs j + ε).natAbs).2.flatMap fun q ↦ [q.1, q.2]) :
    let res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
    0 < cycleHead cs k ∧
      ∃ r < (cs.getD j []).length, ∃ δ : ℤ, (δ = -1 ∨ δ = 1) ∧
        ((entryAt cs (j, r)).natAbs, (cycleHead cs k).natAbs) ∈ res.2 ∧
        entryAt cs (j, r) = -cycleHead cs k + δ ∧ entryAt cs (j, r) < 0 := by
  intro res; set z := cycleLast cs j
  have hsp : swapPred n π (cycleDecompToSignedPerm n cs) z.natAbs (z + ε).natAbs = true := by
    by_contra hnot
    simp [z, alg1While2WithPairs_of_swapPred_false (Bool.eq_false_iff.mpr hnot)] at hmem
  obtain ⟨hj, _, _, k₀, r₀, _, _, hk₀, hnl₀, _, _, _, _, _, hs_lj, hs_r0, hpairs, _, _, _, _⟩ :=
    alg1While2WithPairs_chain hop hsp (Nat.le_of_add_right_le (first_swap_setup hop hsp).2.1)
  have hr₀_lt : r₀ + 1 < (cs.getD k₀ []).length := hnl₀.2
  rw [hpairs, List.mem_flatMap] at hmem; obtain ⟨q, hq_mem, hq_in⟩ := hmem
  rw [List.mem_map] at hq_mem; obtain ⟨t, ht_range, rfl⟩ := hq_mem
  have ht_lt := List.mem_range.mp ht_range
  have hpk0 := mk_mem_allPositions hk (cycle_len_pos hop.isCycleDecomp hk)
  rcases List.mem_cons.mp hq_in with h1 | h2
  · exfalso; have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hop.isCycleDecomp hpk0
      (mk_mem_allPositions hj (by omega)) h1)).1; omega
  · have h2 := List.mem_singleton.mp h2
    obtain ⟨rfl, _⟩ := Prod.mk.inj (inj_pos_of_natAbs_eq' hop.isCycleDecomp hpk0
      (mk_mem_allPositions hk₀ (by omega)) h2)
    have hpair_mem : ((entryAt cs (j, (cs.getD j []).length - 1 - t)).natAbs,
        (cycleHead cs k).natAbs) ∈ res.2 := h2 ▸ hpairs.symm ▸ List.mem_map_of_mem ht_range
    obtain ⟨hq1, hq2, hdiff⟩ := mem_pairs_alg1While2WithPairs_bounds hpair_mem
    have hle_j := hop.op_first.2 j hj j le_rfl ((cs.getD j []).length - 1 - t) (by omega)
    obtain ⟨hh_pos, hu_neg, δ, hδ, heq_u⟩ :=
      partner_opposite_sign_of_head_gap (by omega) hq1.1 hq2.1 hdiff
    exact ⟨hh_pos, (cs.getD j []).length - 1 - t, by omega, δ, hδ, hpair_mem, heq_u, hu_neg⟩

/-- Swap property (II) holds for `cs`, and order property (B) (strictly increasing cycle heads and
prefix-cycle upper bounds) holds for `cs'`. -/
theorem sp_last_and_op_first_of_orderProperties {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} (ε : ℤ)
    (hop : OrderProperties n π initCs j cs swapped) :
    let z := cycleLast cs j
    let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    let cs' := res.1; let sw := res.2.flatMap fun q ↦ [q.1, q.2]
    ((∀ p, IsLastPos cs p → j < p.1 →
        entryAt res.1 p = entryAt cs p ∧ (entryAt cs p).natAbs ∉ sw) ∧
      (∀ py ∈ allPositions cs, (entryAt cs py).natAbs = (z + ε).natAbs →
        ∀ p ∈ allPositions cs, Prod.Lex (· < ·) (· < ·) py p →
          entryAt res.1 p = entryAt cs p ∧ (entryAt cs p).natAbs ∉ sw)) ∧
    ((∀ i₁ i₂, i₁ < i₂ → i₂ < cs'.length → cycleHead cs' i₁ < cycleHead cs' i₂) ∧
      (∀ i < cs'.length, ∀ i₀ ≤ i, ∀ r < (cs'.getD i₀ []).length,
        entryAt cs' (i₀, r) ≤ cycleHead cs' i)) := by
  intro z res cs' sw; have hlen' := length_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  obtain ⟨_, _, _, _, _, hwithin'⟩ := sp_right_and_op_relative_of_orderProperties ε hop
  obtain ⟨_, _, hinc'⟩ := chain_order_preservations (ay := (z + ε).natAbs) hop
  refine ⟨?_, fun i₁ i₂ h12 hi₂ ↦ hinc' i₁ i₂ h12 (hlen' ▸ hi₂), fun i hi i₀ hi₀ r hr ↦ ?_⟩
  · by_cases hsp : swapPred n π (cycleDecompToSignedPerm n cs) z.natAbs (z + ε).natAbs = true
    · obtain ⟨_, _, _, k, r₀, _, hjk, _, hnl, hay_eq, _, _, _, _, _, _, _, _, _, _, hunsw⟩ :=
        alg1While2WithPairs_chain hop hsp (Nat.le_of_add_right_le (first_swap_setup hop hsp).2.1)
      have hr₀_lt : r₀ + 1 < (cs.getD k []).length := hnl.2
      refine ⟨fun p hlast _ ↦ hunsw p hlast.1 fun t _ ↦ ⟨fun h ↦ by
          have := (Prod.mk.inj h).1; omega, fun h ↦ by
          obtain ⟨hp1, hp2⟩ := Prod.mk.inj h; have hl2 := hlast.2; rw [hp1, hp2] at hl2; omega⟩,
        fun py hpy hpy_abs p hp hlex ↦ ?_⟩
      have hpy_eq : py = (k, r₀) :=
        inj_pos_of_natAbs_eq' hop.isCycleDecomp hpy hnl.1 (hpy_abs.trans hay_eq.symm)
      subst hpy_eq; rw [Prod.lex_iff] at hlex
      refine hunsw p hp fun t _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hp1 := (Prod.mk.inj h).1; rcases hlex with h1 | ⟨h1, _⟩ <;> omega
      · obtain ⟨hp1, hp2⟩ := Prod.mk.inj h; rcases hlex with h1 | ⟨_, h2⟩ <;> omega
    · simp [sw, res, alg1While2WithPairs_of_swapPred_false (Bool.eq_false_iff.mpr hsp)]
  · have hle_i₀ : entryAt cs' (i₀, r) ≤ cycleHead cs' i₀ :=
      if hr0 : r = 0 then by subst hr0; exact le_rfl
      else le_of_lt (hwithin' i₀ (lt_of_le_of_lt hi₀ hi) r (Nat.pos_of_ne_zero hr0) hr)
    rcases eq_or_lt_of_le hi₀ with rfl | hlt_i; · exact hle_i₀
    exact le_trans hle_i₀ (le_of_lt (hinc' i₀ i hlt_i (hlen' ▸ hi)))

private lemma cycle_ge_succ_of_head_le_evalSigned {n : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs)
    (hinc : ∀ i₁ i₂, i₁ < i₂ → i₂ < cs.length → cycleHead cs i₁ < cycleHead cs i₂)
    (hmax : ∀ i < cs.length, ∀ i₀ ≤ i, ∀ r < (cs.getD i₀ []).length,
      entryAt cs (i₀, r) ≤ cycleHead cs i)
    {j : ℕ} (hj1 : j + 1 < cs.length) {p : ℕ × ℕ} (hp : p ∈ allPositions cs)
    (hle : cycleHead cs (j + 1) ≤
      evalSigned (cycleDecompToSignedPerm n cs) (entryAt cs p).natAbs) : j + 1 ≤ p.1 := by
  by_contra hlt; have hp_le : p.1 ≤ j := by omega
  have hj : j < cs.length := by omega
  have hev := evalSigned_entryAt_natAbs hcd hp
  have hnext_le : nextAtPos cs p ≤ cycleHead cs j := by
    rcases isLastPos_or_isNonLastPos hp with hlast | hnl
    · rw [nextAtPos_of_isLastPos hlast]
      exact (eq_or_lt_of_le hp_le).elim (fun h ↦ by subst h; rfl)
        fun h ↦ le_of_lt (hinc p.1 j h hj)
    · rw [nextAtPos_of_isNonLastPos hnl]; exact hmax j hj p.1 hp_le (p.2 + 1) hnl.2
  have hlt_j1 := hinc j (j + 1) (by omega) hj1; omega

/-- Swap property (III) holds for `cs`: any entry `x` in `cs` satisfying
`cycleHead cs (j + 1) ≤ σ(|x|)` is unaffected by swaps in `alg1While2WithPairs`. -/
theorem sp_large_of_orderProperties {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} (ε : ℤ)
    (hop : OrderProperties n π initCs j cs swapped) :
    let z := cycleLast cs j
    let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    let sw := res.2.flatMap fun q ↦ [q.1, q.2]; let σ := cycleDecompToSignedPerm n cs
    ∀ p ∈ allPositions cs, j + 1 < cs.length →
      cycleHead cs (j + 1) ≤ evalSigned σ (entryAt cs p).natAbs →
      entryAt res.1 p = entryAt cs p ∧ (entryAt cs p).natAbs ∉ sw := by
  intro z res sw σ p hp hj1 hle; by_cases hsp : swapPred n π σ z.natAbs (z + ε).natAbs = true
  · obtain ⟨hj, _, _, k, r₀, s, _, _, hnl_r₀, hay_eq, hpi_lt, _, _, _, _, hs_r0, hpairs,
      hcont, _, _, hunsw⟩ := alg1While2WithPairs_chain hop hsp
        (Nat.le_of_add_right_le (first_swap_setup hop hsp).2.1)
    have hr₀_lt : r₀ + 1 < (cs.getD k []).length := hnl_r₀.2
    have hp_ge := cycle_ge_succ_of_head_le_evalSigned hop.isCycleDecomp hop.op_first.1
      hop.op_first.2 hj1 hp hle
    have ha_bds := entryAt_natAbs_bds hop.isCycleDecomp hp
    refine hunsw p hp fun t ht ↦ ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega, fun hpeq ↦ ?_⟩
    subst hpeq; have hnl_p : IsNonLastPos cs (k, r₀ - t) := ⟨hp, by dsimp; omega⟩
    have hlge_p := hop.op_large (entryAt cs (k, r₀ - t)).natAbs ha_bds.1 ha_bds.2 (j + 1)
      le_rfl hj1
    have hstrict : cycleHead cs (j + 1) < evalSigned σ (entryAt cs (k, r₀ - t)).natAbs :=
      lt_of_le_of_ne hle fun heq ↦ by
        have hlast_j1 := isLastPos_last hop.isCycleDecomp hj1
        have hent_j1 : (entryAt cs (j + 1, (cs.getD (j + 1) []).length - 1)).natAbs =
            (entryAt cs (k, r₀ - t)).natAbs := by
          rw [entryAt_last hop.isCycleDecomp hj1, (hlge_p.2 hle).1.mp heq.symm]
        exact not_isLastPos_and_isNonLastPos
          ⟨inj_pos_of_natAbs_eq' hop.isCycleDecomp hlast_j1.1 hp hent_j1 ▸ hlast_j1, hnl_p⟩
    rcases eq_or_ne t 0 with rfl | ht_pos
    · simp only [Nat.sub_zero] at hle hlge_p
      have hpi_z := lt_trans (hay_eq ▸ hlge_p.1.mpr hle) hpi_lt
      have hpz := isLastPos_last hop.isCycleDecomp hj; have hz_bds :=
        entryAt_last hop.isCycleDecomp hj ▸ entryAt_natAbs_bds hop.isCycleDecomp hpz.1
      have hsig_z_ge := (hop.op_large (cycleLast cs j).natAbs hz_bds.1 hz_bds.2 (j + 1)
        le_rfl hj1).1.mp hpi_z
      rw [evalSigned_cycleLast hop.isCycleDecomp hj] at hsig_z_ge
      have hlt_jj1 := hop.op_first.1 j (j + 1) (by omega) hj1; omega
    · set t' := t - 1; obtain ⟨_, _, hsgn_eq, _⟩ := hcont t' (by omega)
      have hy_prev : evalSigned σ (entryAt cs (k, r₀ - t)).natAbs = entryAt cs (k, r₀ - t') := by
        rw [evalSigned_entryAt_natAbs hop.isCycleDecomp hp, nextAtPos_of_isNonLastPos hnl_p]
        exact congrArg (entryAt cs) (Prod.ext rfl (by dsimp only; omega))
      rw [hy_prev] at hstrict; have hlt_jj1 := hop.op_first.1 j (j + 1) (by omega) hj1
      have hx_le := hop.op_first.2 j hj j le_rfl ((cs.getD j []).length - 1 - t') (by omega)
      have hpair_mem : ((entryAt cs (j, (cs.getD j []).length - 1 - t')).natAbs,
          (entryAt cs (k, r₀ - t')).natAbs) ∈ res.2 :=
        hpairs.symm ▸ List.mem_map_of_mem (List.mem_range.mpr (by omega))
      obtain ⟨hq1, hq2, hdiff_prev⟩ := mem_pairs_alg1While2WithPairs_bounds hpair_mem
      obtain ⟨hh_pos, hu_neg, _⟩ :=
        partner_opposite_sign_of_head_gap (by omega) hq1.1 hq2.1 hdiff_prev
      rw [Int.sign_eq_neg_one_of_neg hu_neg, Int.sign_eq_one_of_pos hh_pos] at hsgn_eq
      exact absurd hsgn_eq (by decide)
  · dsimp only [sw, res]
    rw [alg1While2WithPairs_of_swapPred_false (Bool.eq_false_iff.mpr hsp)]; simp

private def nextPos (cs : List (List ℤ)) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 + 1 < (cs.getD p.1 []).length then (p.1, p.2 + 1) else (p.1, 0)

private lemma nextPos_spec {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    nextPos cs p ∈ allPositions cs ∧ (nextPos cs p).1 = p.1 ∧
      nextAtPos cs p = entryAt cs (nextPos cs p) := by
  have hi := ((mem_allPositions_iff cs p).mp hp).1
  rcases isLastPos_or_isNonLastPos hp with hl | hnl
  · have hnot : ¬ p.2 + 1 < (cs.getD p.1 []).length := by have := hl.2; omega
    simp only [nextPos, ite_eq_right hnot]
    exact ⟨mk_mem_allPositions hi (cycle_len_pos hcd hi), by dsimp, nextAtPos_of_isLastPos hl⟩
  · simp only [nextPos, ite_eq_left hnl.2]
    exact ⟨mk_mem_allPositions hi hnl.2, by dsimp, nextAtPos_of_isNonLastPos hnl⟩

/-- Order property (C) holds for the post-swap decomposition `cs'` at iteration `j` (and hence
also at `j + 1`) with updated swapped set
`swapped ∪ (res.2.flatMap fun q ↦ [q.1, q.2]).toFinset`. -/
theorem op_large_of_orderProperties {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ} (ε : ℤ)
    (hop : OrderProperties n π initCs j cs swapped) :
    let z := cycleLast cs j
    let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    let cs' := res.1
    let swapped' := swapped ∪ (res.2.flatMap fun q ↦ [q.1, q.2]).toFinset
    let σ' := cycleDecompToSignedPerm n cs'
    ∀ a, 1 ≤ a → a ≤ n → ∀ k, j + 1 ≤ k → k < cs'.length →
      (cycleHead initCs k < evalSigned π a ↔ cycleHead cs' k ≤ evalSigned σ' a) ∧
      (cycleHead cs' k ≤ evalSigned σ' a →
        ((evalSigned σ' a = cycleHead cs' k ↔ (cycleLast cs' k).natAbs = a) ∧
          a ∉ swapped')) := by
  intro z res cs' swapped' σ' a ha1 han k hk1 hk'
  set σ := cycleDecompToSignedPerm n cs; set sw := res.2.flatMap fun q ↦ [q.1, q.2]
  have hcd' := isCycleDecomp_alg1While2WithPairs (n := n) (π := π) (j := j) (fuel := n)
    hop.isCycleDecomp z.natAbs (z + ε).natAbs
  have hlen' := length_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  have hclen' := length_getD_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  have hall' := allPositions_alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
  have hk : k < cs.length := hlen' ▸ hk'; have hj1 : j + 1 < cs.length := lt_of_le_of_lt hk1 hk
  obtain ⟨_, hinc', hmax'⟩ := sp_last_and_op_first_of_orderProperties ε hop
  have hsp_lg := sp_large_of_orderProperties ε hop
  have hout_le : ∀ {q₁ q₂ : ℕ × ℕ}, q₁ ∈ allPositions cs → q₂ ∈ allPositions cs →
      q₁.1 ≠ j → q₂.1 ≠ j →
      (entryAt cs' q₁ ≤ entryAt cs' q₂ ↔ entryAt cs q₁ ≤ entryAt cs q₂) := by
    intro q₁ q₂ hq₁ hq₂ h1 h2
    refine (eq_or_ne q₁ q₂).elim (fun h ↦ by subst h; simp) fun hne ↦ ?_
    have hlt := entryAt_alg1While2_lt_iff_of_ne_cycle (ay := (z + ε).natAbs) hop hq₁ hq₂ h1 h2
    dsimp only at hlt
    exact ⟨fun h ↦ le_of_lt (hlt.mp (lt_of_le_of_ne h fun e ↦ natAbs_ne_of_ne_pos hcd'
      (hall' ▸ hq₁) (hall' ▸ hq₂) hne (congrArg Int.natAbs e))),
      fun h ↦ le_of_lt (hlt.mpr (lt_of_le_of_ne h fun e ↦ natAbs_ne_of_ne_pos
        hop.isCycleDecomp hq₁ hq₂ hne (congrArg Int.natAbs e)))⟩
  have hpk0 := mk_mem_allPositions hk (cycle_len_pos hop.isCycleDecomp hk)
  have hkj : k ≠ j := by omega
  have hnext_eq : ∀ p, nextPos cs' p = nextPos cs p :=
    fun p ↦ by dsimp only [nextPos]; rw [hclen']
  have hhead_j1_le : ∀ {v : ℤ}, cycleHead cs k ≤ v → cycleHead cs (j + 1) ≤ v := fun hle ↦ by
    rcases eq_or_lt_of_le hk1 with rfl | hlt_k; · exact hle
    exact le_trans (le_of_lt (hop.op_first.1 (j + 1) k hlt_k hk)) hle
  have h_fwd : cycleHead cs k ≤ evalSigned σ a → cycleHead cs' k ≤ evalSigned σ' a := by
    intro hle
    obtain ⟨pa, hpa, hpa_abs⟩ := exists_mem_allPositions_of_mem_Icc hop.isCycleDecomp ha1 han
    have hle_j1 : cycleHead cs (j + 1) ≤ evalSigned σ (entryAt cs pa).natAbs :=
      hpa_abs.symm ▸ hhead_j1_le hle
    have hpaj := Nat.ne_of_gt (cycle_ge_succ_of_head_le_evalSigned hop.isCycleDecomp
      hop.op_first.1 hop.op_first.2 hj1 hpa hle_j1)
    obtain ⟨hent_pa, _⟩ := hsp_lg pa hpa hj1 hle_j1
    obtain ⟨hqn_mem, hqn_fst, hqn_cs⟩ := nextPos_spec hop.isCycleDecomp hpa
    have hpa' : pa ∈ allPositions cs' := hall' ▸ hpa
    rw [← hpa_abs, ← congrArg Int.natAbs hent_pa, evalSigned_entryAt_natAbs hcd' hpa',
      (nextPos_spec hcd' hpa').2.2, hnext_eq]
    exact (hout_le hpk0 hqn_mem hkj (hqn_fst ▸ hpaj)).mpr <| by
      rwa [← hpa_abs, evalSigned_entryAt_natAbs hop.isCycleDecomp hpa, hqn_cs] at hle
  have h_bwd : cycleHead cs' k ≤ evalSigned σ' a → cycleHead cs k ≤ evalSigned σ a ∧ a ∉ sw := by
    intro hle'; obtain ⟨pa, hpa', hpa'_abs⟩ := exists_mem_allPositions_of_mem_Icc hcd' ha1 han
    have hpa : pa ∈ allPositions cs := hall' ▸ hpa'
    have hle_j1' : cycleHead cs' (j + 1) ≤ evalSigned σ' (entryAt cs' pa).natAbs := by
      rw [hpa'_abs]; rcases eq_or_lt_of_le hk1 with rfl | hlt_k; · exact hle'
      exact le_trans (le_of_lt (hinc' (j + 1) k hlt_k hk')) hle'
    have hpaj := Nat.ne_of_gt (cycle_ge_succ_of_head_le_evalSigned hcd' hinc' hmax'
      (hlen'.symm ▸ hj1) hpa' hle_j1')
    obtain ⟨hqn_mem, hqn_fst, hqn_cs⟩ := nextPos_spec hop.isCycleDecomp hpa
    have hle_qn : cycleHead cs k ≤ entryAt cs (nextPos cs pa) :=
      (hout_le hpk0 hqn_mem hkj (hqn_fst ▸ hpaj)).mp <| by
        rwa [← hpa'_abs, evalSigned_entryAt_natAbs hcd' hpa',
          (nextPos_spec hcd' hpa').2.2, hnext_eq] at hle'
    obtain ⟨hent_pa, hnot_sw⟩ := hsp_lg pa hpa hj1 <| by
      rw [evalSigned_entryAt_natAbs hop.isCycleDecomp hpa, hqn_cs]; exact hhead_j1_le hle_qn
    have hpa_abs : (entryAt cs pa).natAbs = a := by rw [← hent_pa, hpa'_abs]
    refine ⟨?_, hpa_abs ▸ hnot_sw⟩
    rw [← hpa_abs, evalSigned_entryAt_natAbs hop.isCycleDecomp hpa, hqn_cs]; exact hle_qn
  have hop_k := hop.op_large a ha1 han k hk1 hk
  refine ⟨hop_k.1.trans ⟨h_fwd, fun h ↦ (h_bwd h).1⟩, fun hle' ↦ ?_⟩
  obtain ⟨hle, hnot_sw⟩ := h_bwd hle'; obtain ⟨_, hnot_swapped⟩ := hop_k.2 hle
  refine ⟨⟨fun heq' ↦ ?_, fun hlast ↦ by rw [← hlast]; exact evalSigned_cycleLast hcd' hk'⟩, ?_⟩
  · have hlast_bds := entryAt_natAbs_bds hcd' (isLastPos_last hcd' hk').1
    rw [entryAt_last hcd' hk'] at hlast_bds; by_contra hne
    exact evalSigned_ne_of_ne' σ' hlast_bds.1 hlast_bds.2 ha1 han hne
      ((evalSigned_cycleLast hcd' hk').trans heq'.symm)
  · simp only [swapped', Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨hnot_swapped, hnot_sw⟩

end StructuralSwapAndOrderLemmas

end Papers.arxiv_2508_02432
