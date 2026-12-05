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

public import «Papers».arxiv_2508_02432.Defs

/-!
# Cycle Notation and Absolute-Value Swaps in Type B

This module formalizes one-line signed cycle notation $\sigma = \sigma_1 \sigma_2 \dots \sigma_m$
for elements of $B_n$, conversion between cycle decompositions and `SignedPerm n`, negative-entry
counting, single-cycle characterization of cyclic signed permutations, and sign-preserving swaps of
absolute values from Section 2.1 (`\label{sec:background1}`) and Section 3.1
(`\label{sec:algorithm_on_cycles}`) of Kevin Liu, *Descent sets of cyclic permutations in types B
and D* (`arXiv:2508.02432`).

## Main declarations

- `Papers.«arxiv-2508.02432».swapAbsVal`, `Papers.«arxiv-2508.02432».swapEntries`,
  `Papers.«arxiv-2508.02432».swapAbsVal_lt_swapAbsVal_iff`: sign-preserving swaps of absolute values
  in cycle notation and order-preservation on distinct entries.
- `Papers.«arxiv-2508.02432».IsCycleDecomp`, `Papers.«arxiv-2508.02432».cycleDecompToSignedPerm`:
  valid cycle decompositions in $B_n$ and their evaluation as elements of `SignedPerm n`.
- `Papers.«arxiv-2508.02432».negCount_cycleDecompToSignedPerm`: negative-coordinate count equals the
  number of negative entries in the cycle notation.
- `Papers.«arxiv-2508.02432».isCyclicSignedPerm_cycleDecompToSignedPerm_singleton`: a single cycle
  of length $n$ defines a cyclic signed permutation in $\mathfrak{C}_{B, n}$.

## Source correspondence

- `main.tex` (`arXiv:2508.02432`):
  - Section 2.1 (`\label{sec:background1}`), lines 169–189, 201–202, `\label{ex:3}`.
  - Section 3.1 (`\label{sec:algorithm_on_cycles}`), lines 334, 347.
-/

public section

namespace Papers.arxiv_2508_02432

open Equiv

section SwapAbsVal

/-- Replace any integer `w` having `|w| = ax` with `sgn(w) * ay`, and any `w` having `|w| = ay`
with `sgn(w) * ax`, leaving all other integers unchanged. -/
@[expose] def swapAbsVal (ax ay : ℕ) (w : ℤ) : ℤ :=
  if w.natAbs = ax then w.sign * (ay : ℤ)
  else if w.natAbs = ay then w.sign * (ax : ℤ)
  else w

lemma swapAbsVal_def (ax ay : ℕ) (w : ℤ) :
    swapAbsVal ax ay w =
      if w.natAbs = ax then w.sign * (ay : ℤ)
      else if w.natAbs = ay then w.sign * (ax : ℤ)
      else w := by rfl

theorem swapAbsVal_comm (ax ay : ℕ) (w : ℤ) :
    swapAbsVal ax ay w = swapAbsVal ay ax w := by
  by_cases hxy : ax = ay
  · subst hxy; rfl
  · by_cases hx : w.natAbs = ax
    · have hy : w.natAbs ≠ ay := fun h ↦ hxy (hx.symm.trans h)
      rw [swapAbsVal_def, swapAbsVal_def, ite_eq_left hx, ite_eq_right hy, ite_eq_left hx]
    · by_cases hy : w.natAbs = ay
      · rw [swapAbsVal_def, swapAbsVal_def, ite_eq_right hx, ite_eq_left hy, ite_eq_left hy]
      · rw [swapAbsVal_def, swapAbsVal_def, ite_eq_right hx, ite_eq_right hy, ite_eq_right hy,
          ite_eq_right hx]

private lemma sign_mul_of_natAbs_pos {a : ℕ} (ha : 1 ≤ a) {w : ℤ} (hw : 1 ≤ w.natAbs) :
    (w.sign * (a : ℤ)).natAbs = a ∧ (w.sign * (a : ℤ)).sign = w.sign ∧
      (w.sign * (a : ℤ) < 0 ↔ w < 0) := by
  rcases lt_trichotomy w 0 with hlt | rfl | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt]
    refine ⟨by simp, ?_, by omega⟩
    exact Int.sign_eq_neg_one_of_neg (by omega)
  · simp at hw
  · rw [Int.sign_eq_one_of_pos hgt]
    refine ⟨by simp, ?_, by omega⟩
    exact Int.sign_eq_one_of_pos (by omega)

theorem natAbs_swapAbsVal {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) (w : ℤ) :
    (swapAbsVal ax ay w).natAbs =
      if w.natAbs = ax then ay else if w.natAbs = ay then ax else w.natAbs := by
  by_cases hx : w.natAbs = ax
  · have hw : 1 ≤ w.natAbs := hx ▸ hax
    rw [swapAbsVal_def, ite_eq_left hx, ite_eq_left hx, (sign_mul_of_natAbs_pos hay hw).1]
  · by_cases hy : w.natAbs = ay
    · have hw : 1 ≤ w.natAbs := hy ▸ hay
      rw [swapAbsVal_def, ite_eq_right hx, ite_eq_left hy, ite_eq_right hx, ite_eq_left hy,
        (sign_mul_of_natAbs_pos hax hw).1]
    · rw [swapAbsVal_def, ite_eq_right hx, ite_eq_right hy, ite_eq_right hx, ite_eq_right hy]

@[simp] theorem sign_swapAbsVal {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) (w : ℤ) :
    (swapAbsVal ax ay w).sign = w.sign := by
  by_cases hx : w.natAbs = ax
  · have hw : 1 ≤ w.natAbs := hx ▸ hax
    rw [swapAbsVal_def, ite_eq_left hx, (sign_mul_of_natAbs_pos hay hw).2.1]
  · by_cases hy : w.natAbs = ay
    · have hw : 1 ≤ w.natAbs := hy ▸ hay
      rw [swapAbsVal_def, ite_eq_right hx, ite_eq_left hy, (sign_mul_of_natAbs_pos hax hw).2.1]
    · rw [swapAbsVal_def, ite_eq_right hx, ite_eq_right hy]

@[simp] theorem swapAbsVal_lt_zero_iff {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) (w : ℤ) :
    swapAbsVal ax ay w < 0 ↔ w < 0 := by
  by_cases hx : w.natAbs = ax
  · have hw : 1 ≤ w.natAbs := hx ▸ hax
    rw [swapAbsVal_def, ite_eq_left hx]
    exact (sign_mul_of_natAbs_pos hay hw).2.2
  · by_cases hy : w.natAbs = ay
    · have hw : 1 ≤ w.natAbs := hy ▸ hay
      rw [swapAbsVal_def, ite_eq_right hx, ite_eq_left hy]
      exact (sign_mul_of_natAbs_pos hax hw).2.2
    · rw [swapAbsVal_def, ite_eq_right hx, ite_eq_right hy]

@[simp] theorem swapAbsVal_swapAbsVal {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) (w : ℤ) :
    swapAbsVal ax ay (swapAbsVal ax ay w) = w := by
  have self_eq : ∀ {z : ℤ}, 1 ≤ z.natAbs → z.sign * (z.natAbs : ℤ) = z := fun {z} hz ↦ by
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt]; omega
    · simp at hz
    · rw [Int.sign_eq_one_of_pos hgt]; omega
  by_cases hxy : ax = ay
  · subst hxy
    by_cases hx : w.natAbs = ax
    · have hw : 1 ≤ w.natAbs := hx ▸ hax
      have heq : swapAbsVal ax ax w = w := by
        rw [swapAbsVal_def, ite_eq_left hx, ← hx]; exact self_eq hw
      rw [heq, heq]
    · have heq : swapAbsVal ax ax w = w := by
        rw [swapAbsVal_def, ite_eq_right hx, ite_eq_right hx]
      rw [heq, heq]
  · by_cases hx : w.natAbs = ax
    · have hw : 1 ≤ w.natAbs := hx ▸ hax
      have h1 : swapAbsVal ax ay w = w.sign * (ay : ℤ) := by rw [swapAbsVal_def, ite_eq_left hx]
      have hn1 : (w.sign * (ay : ℤ)).natAbs = ay := (sign_mul_of_natAbs_pos hay hw).1
      have hs1 : (w.sign * (ay : ℤ)).sign = w.sign := (sign_mul_of_natAbs_pos hay hw).2.1
      rw [h1, swapAbsVal_def, hn1, ite_eq_right (Ne.symm hxy), ite_eq_left rfl, hs1, ← hx]
      exact self_eq hw
    · by_cases hy : w.natAbs = ay
      · have hw : 1 ≤ w.natAbs := hy ▸ hay
        have h1 : swapAbsVal ax ay w = w.sign * (ax : ℤ) := by
          rw [swapAbsVal_def, ite_eq_right hx, ite_eq_left hy]
        have hn1 : (w.sign * (ax : ℤ)).natAbs = ax := (sign_mul_of_natAbs_pos hax hw).1
        have hs1 : (w.sign * (ax : ℤ)).sign = w.sign := (sign_mul_of_natAbs_pos hax hw).2.1
        rw [h1, swapAbsVal_def, hn1, ite_eq_left rfl, hs1, ← hy]
        exact self_eq hw
      · have heq : swapAbsVal ax ay w = w := by
          rw [swapAbsVal_def, ite_eq_right hx, ite_eq_right hy]
        rw [heq, heq]

/-- Order-preservation under a swap of consecutive absolute values `|ax - ay| = 1`: for any two
integers `u, v` with distinct absolute values neither of which equals `ax`, swapping `ax` and `ay`
changes at most one of `u, v` by `±1` without crossing the other, hence preserves `u < v`. -/
theorem swapAbsVal_lt_swapAbsVal_iff {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay)
    (hdiff : (ax : ℤ) - ay = 1 ∨ (ay : ℤ) - ax = 1) {u v : ℤ}
    (hu : u.natAbs ≠ ax) (hv : v.natAbs ≠ ax) (huv : u.natAbs ≠ v.natAbs) :
    swapAbsVal ax ay u < swapAbsVal ax ay v ↔ u < v := by
  rw [swapAbsVal_def, swapAbsVal_def, ite_eq_right hu, ite_eq_right hv]
  by_cases huy : u.natAbs = ay
  · have hvy : v.natAbs ≠ ay := fun h ↦ huv (huy.trans h.symm)
    rw [ite_eq_left huy, ite_eq_right hvy]
    have hvu : v ≠ u := fun h ↦ huv (congrArg Int.natAbs h).symm
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt]
      have hvx : v ≠ -(ax : ℤ) := fun h ↦ hv (by subst h; simp)
      omega
    · exfalso; simp at huy; omega
    · rw [Int.sign_eq_one_of_pos hgt]
      have hvx : v ≠ (ax : ℤ) := fun h ↦ hv (by subst h; simp)
      omega
  · rw [ite_eq_right huy]
    by_cases hvy : v.natAbs = ay
    · rw [ite_eq_left hvy]
      have huv' : u ≠ v := fun h ↦ huv (congrArg Int.natAbs h)
      rcases lt_trichotomy v 0 with hlt | rfl | hgt
      · rw [Int.sign_eq_neg_one_of_neg hlt]
        have hux : u ≠ -(ax : ℤ) := fun h ↦ hu (by subst h; simp)
        omega
      · exfalso; simp at hvy; omega
      · rw [Int.sign_eq_one_of_pos hgt]
        have hux : u ≠ (ax : ℤ) := fun h ↦ hu (by subst h; simp)
        omega
    · rw [ite_eq_right hvy]

/-- Perform a sign-preserving swap of absolute values `ax` and `ay` throughout a cycle
decomposition `cs`. -/
@[expose] def swapEntries (cs : List (List ℤ)) (ax ay : ℕ) : List (List ℤ) :=
  cs.map (List.map (swapAbsVal ax ay))

lemma swapEntries_def (cs : List (List ℤ)) (ax ay : ℕ) :
    swapEntries cs ax ay = cs.map (List.map (swapAbsVal ax ay)) := by rfl

@[simp] lemma length_swapEntries (cs : List (List ℤ)) (ax ay : ℕ) :
    (swapEntries cs ax ay).length = cs.length := by
  simp [swapEntries_def]

@[simp] lemma flatten_swapEntries (cs : List (List ℤ)) (ax ay : ℕ) :
    (swapEntries cs ax ay).flatten = cs.flatten.map (swapAbsVal ax ay) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [swapEntries_def, List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append,
      ← swapEntries_def, ih]

@[simp] theorem swapEntries_swapEntries {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay)
    (cs : List (List ℤ)) :
    swapEntries (swapEntries cs ax ay) ax ay = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [swapEntries_def, List.map_cons, List.map_map] at ih ⊢
    refine congrArg₂ List.cons ?_ ih
    have hid : swapAbsVal ax ay ∘ swapAbsVal ax ay = id :=
      funext (swapAbsVal_swapAbsVal hax hay)
    rw [hid, List.map_id]

theorem swapEntries_comm (cs : List (List ℤ)) (ax ay : ℕ) :
    swapEntries cs ax ay = swapEntries cs ay ax := by
  simp only [swapEntries_def]
  congr 1
  funext c
  congr 1
  funext w
  exact swapAbsVal_comm ax ay w

end SwapAbsVal

section CycleDecomp

private lemma injOn_of_nodup_map {α β : Type*} {l : List α} {f : α → β}
    (h : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (heq : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exfalso; exact h.1 (heq ▸ List.mem_map_of_mem hy')
    · exfalso; exact h.1 (heq.symm ▸ List.mem_map_of_mem hx')
    · exact ih h.2 hx' hy'

/-- A list of integer lists `cs` is a valid cycle decomposition of size `n` (representing an
element of $B_n$) if every cycle is nonempty and the absolute values of all entries form a
duplicate-free list of length $n$ in $\{1, \dots, n\}$. -/
@[expose] def IsCycleDecomp (n : ℕ) (cs : List (List ℤ)) : Prop :=
  (∀ c ∈ cs, c ≠ []) ∧
    (cs.flatten.map Int.natAbs).Nodup ∧
    cs.flatten.length = n ∧
    ∀ z ∈ cs.flatten, 1 ≤ z.natAbs ∧ z.natAbs ≤ n

lemma isCycleDecomp_def (n : ℕ) (cs : List (List ℤ)) :
    IsCycleDecomp n cs =
      ((∀ c ∈ cs, c ≠ []) ∧
        (cs.flatten.map Int.natAbs).Nodup ∧
        cs.flatten.length = n ∧
        ∀ z ∈ cs.flatten, 1 ≤ z.natAbs ∧ z.natAbs ≤ n) := by rfl

instance instDecidableIsCycleDecomp (n : ℕ) (cs : List (List ℤ)) :
    Decidable (IsCycleDecomp n cs) :=
  inferInstanceAs (Decidable ((∀ c ∈ cs, c ≠ []) ∧
    (cs.flatten.map Int.natAbs).Nodup ∧
    cs.flatten.length = n ∧
    ∀ z ∈ cs.flatten, 1 ≤ z.natAbs ∧ z.natAbs ≤ n))

theorem IsCycleDecomp.swapEntries {n ax ay : ℕ} {cs : List (List ℤ)} (hcs : IsCycleDecomp n cs)
    (hax : 1 ≤ ax ∧ ax ≤ n) (hay : 1 ≤ ay ∧ ay ≤ n) :
    IsCycleDecomp n (swapEntries cs ax ay) := by
  obtain ⟨hne, hnodup, hlen, hbds⟩ := hcs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [swapEntries_def, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    simpa using hne c₀ hc₀
  · rw [flatten_swapEntries, List.map_map]
    have hinj : Function.Injective
        (fun m : ℕ ↦ if m = ax then ay else if m = ay then ax else m) := by
      intro a b hab
      by_cases ha1 : a = ax <;> by_cases ha2 : a = ay <;>
        by_cases hb1 : b = ax <;> by_cases hb2 : b = ay <;>
        simp_all
    have heq : List.map (Int.natAbs ∘ swapAbsVal ax ay) cs.flatten =
        (cs.flatten.map Int.natAbs).map
          (fun m ↦ if m = ax then ay else if m = ay then ax else m) := by
      rw [List.map_map]
      congr 1
      funext z
      exact natAbs_swapAbsVal hax.1 hay.1 z
    rw [heq]
    exact hnodup.map hinj
  · rw [flatten_swapEntries, List.length_map, hlen]
  · intro z hz
    rw [flatten_swapEntries, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hw_bd := hbds w hw
    rw [natAbs_swapAbsVal hax.1 hay.1]
    split_ifs <;> omega

/-- All valid `(cycleIdx, posIdx)` coordinates in `cs`, listed in lexicographic reading order. -/
@[expose] def allPositions (cs : List (List ℤ)) : List (ℕ × ℕ) :=
  (List.range cs.length).flatMap fun j ↦
    (List.range (cs.getD j []).length).map fun r ↦ (j, r)

/-- Signed entry at position `p = (j, r)` in `cs` (returning `0` if out of bounds). -/
@[expose] def entryAt (cs : List (List ℤ)) (p : ℕ × ℕ) : ℤ :=
  (cs.getD p.1 []).getD p.2 0

/-- Element following position `p = (j, r)` in cycle `j` of `cs` (wrapping around to `(j, 0)` at
the end of cycle `j`). -/
@[expose] def nextAtPos (cs : List (List ℤ)) (p : ℕ × ℕ) : ℤ :=
  let c := cs.getD p.1 []
  c.getD (p.2 + 1) (c.getD 0 0)

/-- Element preceding position `p = (j, r)` in cycle `j` of `cs` (wrapping around to the last
position of cycle `j` when `r = 0`). -/
@[expose] def prevAtPos (cs : List (List ℤ)) (p : ℕ × ℕ) : ℤ :=
  let c := cs.getD p.1 []
  if p.2 = 0 then c.getD (c.length - 1) 0 else c.getD (p.2 - 1) 0

/-- First position `p = (j, r)` in `cs` whose entry has `|entryAt cs p| = a`. -/
@[expose] def findPos? (cs : List (List ℤ)) (a : ℕ) : Option (ℕ × ℕ) :=
  (allPositions cs).find? fun p ↦ decide ((entryAt cs p).natAbs = a)

/-- Element following `±a` in `cs` (i.e. $\sigma(a)$ when `cs` represents $\sigma \in B_n$). -/
@[expose] def cycleNextVal (cs : List (List ℤ)) (a : ℕ) : ℤ :=
  match findPos? cs a with
  | some p => nextAtPos cs p
  | none => 0

/-- Element preceding `±a` in `cs`. -/
@[expose] def cyclePrevVal (cs : List (List ℤ)) (a : ℕ) : ℤ :=
  match findPos? cs a with
  | some p => prevAtPos cs p
  | none => 0

/-- Unique signed entry `±a` appearing in `cs` (returning `0` if absent). -/
@[expose] def cycleEntryOfAbs (cs : List (List ℤ)) (a : ℕ) : ℤ :=
  match findPos? cs a with
  | some p => entryAt cs p
  | none => 0

/-- Convert a cycle decomposition `cs` into a `SignedPerm n` via one-line evaluation
`i ↦ cycleNextVal cs (i + 1)`. -/
@[expose] def cycleDecompToSignedPerm (n : ℕ) (cs : List (List ℤ)) : SignedPerm n :=
  ofOneLine fun i : Fin n ↦ cycleNextVal cs (i.val + 1)

@[simp] theorem mem_allPositions_iff (cs : List (List ℤ)) (p : ℕ × ℕ) :
    p ∈ allPositions cs ↔ p.1 < cs.length ∧ p.2 < (cs.getD p.1 []).length := by
  rcases p with ⟨j, r⟩
  simp [allPositions]

theorem nodup_allPositions (cs : List (List ℤ)) : (allPositions cs).Nodup := by
  unfold allPositions
  rw [List.nodup_flatMap]
  refine ⟨fun j _ ↦ (List.nodup_range).map (fun r₁ r₂ h ↦ (Prod.mk.inj h).2), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij ↦ ?_
  dsimp [Function.onFun]
  rw [List.disjoint_left]
  intro p hp₁ hp₂
  rw [List.mem_map] at hp₁ hp₂
  obtain ⟨r₁, _, rfl⟩ := hp₁
  obtain ⟨r₂, _, heq⟩ := hp₂
  exact hij (Prod.mk.inj heq).1.symm

theorem map_entryAt_allPositions (cs : List (List ℤ)) :
    (allPositions cs).map (entryAt cs) = cs.flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hhead : List.map (entryAt (c :: cs))
        (List.map (fun r ↦ (0, r)) (List.range c.length)) = c := by
      apply List.ext_getElem
      · simp
      · intro r hr1 hr2
        simp [entryAt, List.getD_eq_getElem?_getD, hr2]
    have htail : List.map (entryAt (c :: cs))
        (List.flatMap (fun j ↦ List.map (fun r ↦ (j + 1, r))
          (List.range ((c :: cs).getD (j + 1) []).length)) (List.range cs.length)) =
        (allPositions cs).map (entryAt cs) := by
      unfold allPositions
      rw [List.map_flatMap, List.map_flatMap]
      refine List.flatMap_congr fun j _ ↦ ?_
      simp [List.map_map, entryAt]
    unfold allPositions
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.map_append,
      List.flatMap_map, List.flatten_cons]
    simp only [List.getD_cons_zero]
    exact congrArg₂ List.append hhead (htail.trans ih)

private lemma perm_map_nextAtPos_single (c : List ℤ) (hc : c ≠ []) :
    ((List.range c.length).map (fun r ↦ c.getD (r + 1) (c.getD 0 0))).Perm c := by
  cases c with
  | nil => contradiction
  | cons x xs =>
    have hshift : (List.range (xs.length + 1)).map
        (fun r ↦ (x :: xs).getD (r + 1) ((x :: xs).getD 0 0)) = xs ++ [x] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range]
        by_cases hlt : i < xs.length
        · have hi_succ : i + 1 < (x :: xs).length := by simp; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_succ, Option.getD_some,
            List.getElem_cons_succ, List.getElem_append_left hlt]
        · have hieq : i = xs.length := by omega
          subst hieq
          have hge : ¬ xs.length + 1 < (x :: xs).length := by simp
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
            Option.getD_none, List.getD_cons_zero, List.getElem_append_right le_rfl]
          simp
    rw [List.length_cons, hshift]
    exact List.perm_append_singleton x xs

theorem perm_map_nextAtPos_allPositions {n : ℕ} {cs : List (List ℤ)} (hcs : IsCycleDecomp n cs) :
    ((allPositions cs).map (nextAtPos cs)).Perm cs.flatten := by
  have h1 : ∀ cs' : List (List ℤ), (∀ c ∈ cs', c ≠ []) →
      ((allPositions cs').map (nextAtPos cs')).Perm cs'.flatten := by
    intro cs' hne
    induction cs' with
    | nil => simp [allPositions]
    | cons c cs' ih =>
      have hhead : List.map (nextAtPos (c :: cs'))
          (List.map (fun r ↦ (0, r)) (List.range c.length)) =
          (List.range c.length).map (fun r ↦ c.getD (r + 1) (c.getD 0 0)) := by
        rw [List.map_map]
        rfl
      have htail : List.map (nextAtPos (c :: cs'))
          (List.flatMap (fun j ↦ List.map (fun r ↦ (j + 1, r))
            (List.range ((c :: cs').getD (j + 1) []).length)) (List.range cs'.length)) =
          (allPositions cs').map (nextAtPos cs') := by
        unfold allPositions
        rw [List.map_flatMap, List.map_flatMap]
        refine List.flatMap_congr fun j _ ↦ ?_
        simp [List.map_map, nextAtPos]
      unfold allPositions
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.map_append,
        List.flatMap_map, List.flatten_cons]
      simp only [List.getD_cons_zero]
      rw [hhead, htail]
      exact (perm_map_nextAtPos_single c (hne c List.mem_cons_self)).append
        (ih fun c' hc' ↦ hne c' (List.mem_cons_of_mem c hc'))
  exact h1 cs hcs.1

theorem findPos?_entryAt_of_mem {n : ℕ} {cs : List (List ℤ)} (hcs : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    findPos? cs (entryAt cs p).natAbs = some p := by
  unfold findPos?
  have hnodup_abs : ((allPositions cs).map (fun q ↦ (entryAt cs q).natAbs)).Nodup := by
    have heq : (allPositions cs).map (fun q ↦ (entryAt cs q).natAbs) =
        cs.flatten.map Int.natAbs := by
      rw [← map_entryAt_allPositions, List.map_map]
      rfl
    rw [heq]
    exact hcs.2.1
  cases hfind : (allPositions cs).find? fun q ↦ decide ((entryAt cs q).natAbs =
      (entryAt cs p).natAbs) with
  | none =>
    have hall := List.find?_eq_none.mp hfind p hp
    simp at hall
  | some q =>
    have hq_mem : q ∈ allPositions cs := List.mem_of_find?_eq_some hfind
    have hq_eq : (entryAt cs q).natAbs = (entryAt cs p).natAbs := by
      simpa using List.find?_some hfind
    congr 1
    exact injOn_of_nodup_map hnodup_abs hq_mem hp hq_eq

theorem exists_mem_allPositions_of_mem_Icc {n : ℕ} {cs : List (List ℤ)} (hcs : IsCycleDecomp n cs)
    {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) :
    ∃ p ∈ allPositions cs, (entryAt cs p).natAbs = a := by
  let s : Finset ℕ := (cs.flatten.map Int.natAbs).toFinset
  have hsub : s ⊆ Finset.Icc 1 n := by
    intro m hm
    rw [List.mem_toFinset, List.mem_map] at hm
    obtain ⟨z, hz, rfl⟩ := hm
    exact Finset.mem_Icc.mpr (hcs.2.2.2 z hz)
  have hcard : s.card = (Finset.Icc 1 n).card := by
    rw [List.toFinset_card_of_nodup hcs.2.1, List.length_map, hcs.2.2.1, Nat.card_Icc]
    omega
  have heq : s = Finset.Icc 1 n := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have ha_mem : a ∈ cs.flatten.map Int.natAbs := by
    rw [← List.mem_toFinset]
    change a ∈ s
    rw [heq]
    exact Finset.mem_Icc.mpr ⟨ha1, han⟩
  rw [← map_entryAt_allPositions, List.mem_map] at ha_mem
  obtain ⟨z, hz, rfl⟩ := ha_mem
  rw [List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact ⟨p, hp, rfl⟩

theorem cycleNextVal_entryAt {n : ℕ} {cs : List (List ℤ)} (hcs : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    cycleNextVal cs (entryAt cs p).natAbs = nextAtPos cs p := by
  rw [cycleNextVal, findPos?_entryAt_of_mem hcs hp]

theorem cyclePrevVal_entryAt {n : ℕ} {cs : List (List ℤ)} (hcs : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    cyclePrevVal cs (entryAt cs p).natAbs = prevAtPos cs p := by
  rw [cyclePrevVal, findPos?_entryAt_of_mem hcs hp]

theorem cycleEntryOfAbs_entryAt {n : ℕ} {cs : List (List ℤ)} (hcs : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    cycleEntryOfAbs cs (entryAt cs p).natAbs = entryAt cs p := by
  rw [cycleEntryOfAbs, findPos?_entryAt_of_mem hcs hp]

private lemma valid_oneLine_of_isCycleDecomp {n : ℕ} {cs : List (List ℤ)}
    (hcs : IsCycleDecomp n cs) :
    ∀ i : Fin n, 1 ≤ (cycleNextVal cs (i.val + 1)).natAbs ∧
      (cycleNextVal cs (i.val + 1)).natAbs ≤ n ∧
      ∀ j : Fin n, (cycleNextVal cs (i.val + 1)).natAbs =
        (cycleNextVal cs (j.val + 1)).natAbs → i = j := by
  have hperm := perm_map_nextAtPos_allPositions hcs
  have hnodup_next : (((allPositions cs).map (nextAtPos cs)).map Int.natAbs).Nodup :=
    (hperm.map Int.natAbs).nodup_iff.mpr hcs.2.1
  rw [List.map_map] at hnodup_next
  intro i
  obtain ⟨pi, hpi, hipi⟩ := exists_mem_allPositions_of_mem_Icc hcs (by omega : 1 ≤ i.val + 1)
    (by omega : i.val + 1 ≤ n)
  have hnext_mem : nextAtPos cs pi ∈ cs.flatten :=
    hperm.subset (List.mem_map_of_mem hpi)
  have hbd := hcs.2.2.2 (nextAtPos cs pi) hnext_mem
  rw [← hipi, cycleNextVal_entryAt hcs hpi]
  refine ⟨hbd.1, hbd.2, fun j hij ↦ ?_⟩
  obtain ⟨pj, hpj, hjpj⟩ := exists_mem_allPositions_of_mem_Icc hcs (by omega : 1 ≤ j.val + 1)
    (by omega : j.val + 1 ≤ n)
  rw [← hjpj, cycleNextVal_entryAt hcs hpj] at hij
  have hp_eq : pi = pj := injOn_of_nodup_map hnodup_next hpi hpj hij
  subst hp_eq
  exact Fin.ext (by omega)

@[simp] theorem signedVal_cycleDecompToSignedPerm {n : ℕ} {cs : List (List ℤ)}
    (hcs : IsCycleDecomp n cs) (i : Fin n) :
    (cycleDecompToSignedPerm n cs).signedVal i = cycleNextVal cs (i.val + 1) :=
  signedVal_ofOneLine _ (valid_oneLine_of_isCycleDecomp hcs) i

theorem evalSigned_cycleDecompToSignedPerm {n : ℕ} {cs : List (List ℤ)}
    (hcs : IsCycleDecomp n cs) {a : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) :
    evalSigned (cycleDecompToSignedPerm n cs) a = cycleNextVal cs a := by
  rw [evalSigned_of_mem ha1 han, signedVal_cycleDecompToSignedPerm hcs]
  congr 1
  dsimp
  omega

/-- Counting negative coordinates of `cycleDecompToSignedPerm n cs` equals the number of negative
entries in `cs.flatten`. -/
theorem negCount_cycleDecompToSignedPerm {n : ℕ} {cs : List (List ℤ)}
    (hcs : IsCycleDecomp n cs) :
    (cycleDecompToSignedPerm n cs).negCount = (cs.flatten.filter (· < 0)).length := by
  rw [SignedPerm.negCount_eq_card_signedVal_lt_zero]
  have hbij_list :
      ((List.finRange n).map fun i : Fin n ↦ (cycleDecompToSignedPerm n cs).signedVal i).Perm
        cs.flatten := by
    have hmap : ((List.finRange n).map fun i : Fin n ↦
        (cycleDecompToSignedPerm n cs).signedVal i) =
        (List.finRange n).map (fun i : Fin n ↦ cycleNextVal cs (i.val + 1)) :=
      List.map_congr_left fun i _ ↦ signedVal_cycleDecompToSignedPerm hcs i
    rw [hmap]
    refine List.Perm.trans ?_ (perm_map_nextAtPos_allPositions hcs)
    have hpos_perm : ((List.finRange n).map fun i : Fin n ↦
        (findPos? cs (i.val + 1)).getD (0, 0)).Perm (allPositions cs) := by
      have hnd : ((List.finRange n).map fun i : Fin n ↦
          (findPos? cs (i.val + 1)).getD (0, 0)).Nodup := by
        refine (List.nodup_finRange n).map fun i j hij ↦ ?_
        obtain ⟨pi, hpi, hipi⟩ := exists_mem_allPositions_of_mem_Icc hcs (by omega : 1 ≤ i.val + 1)
          (by omega : i.val + 1 ≤ n)
        obtain ⟨pj, hpj, hjpj⟩ := exists_mem_allPositions_of_mem_Icc hcs (by omega : 1 ≤ j.val + 1)
          (by omega : j.val + 1 ≤ n)
        have hfi : findPos? cs (i.val + 1) = some pi := by
          rw [← hipi]; exact findPos?_entryAt_of_mem hcs hpi
        have hfj : findPos? cs (j.val + 1) = some pj := by
          rw [← hjpj]; exact findPos?_entryAt_of_mem hcs hpj
        rw [hfi, hfj, Option.getD_some, Option.getD_some] at hij
        subst hij
        exact Fin.ext (by omega)
      refine (List.perm_ext_iff_of_nodup hnd (nodup_allPositions cs)).mpr fun p ↦ ⟨?_, ?_⟩
      · rw [List.mem_map]
        rintro ⟨i, _, rfl⟩
        obtain ⟨pi, hpi, hipi⟩ := exists_mem_allPositions_of_mem_Icc hcs (by omega : 1 ≤ i.val + 1)
          (by omega : i.val + 1 ≤ n)
        have hfi : findPos? cs (i.val + 1) = some pi := by
          rw [← hipi]; exact findPos?_entryAt_of_mem hcs hpi
        simpa [hfi] using hpi
      · intro hp
        have hbd := hcs.2.2.2 (entryAt cs p) (by
          rw [← map_entryAt_allPositions]; exact List.mem_map_of_mem hp)
        refine List.mem_map.mpr ⟨⟨(entryAt cs p).natAbs - 1, by omega⟩, List.mem_finRange _, ?_⟩
        have heq : (⟨(entryAt cs p).natAbs - 1, by omega⟩ : Fin n).val + 1 =
            (entryAt cs p).natAbs := by dsimp; omega
        rw [heq, findPos?_entryAt_of_mem hcs hp, Option.getD_some]
    have hmap2 : (List.finRange n).map (fun i : Fin n ↦ cycleNextVal cs (i.val + 1)) =
        ((List.finRange n).map fun i : Fin n ↦
          (findPos? cs (i.val + 1)).getD (0, 0)).map (nextAtPos cs) := by
      rw [List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      obtain ⟨pi, hpi, hipi⟩ := exists_mem_allPositions_of_mem_Icc hcs (by omega : 1 ≤ i.val + 1)
        (by omega : i.val + 1 ≤ n)
      have hfi : findPos? cs (i.val + 1) = some pi := by
        rw [← hipi]; exact findPos?_entryAt_of_mem hcs hpi
      simp [cycleNextVal, hfi]
    rw [hmap2]
    exact hpos_perm.map (nextAtPos cs)
  have hfilt := (hbij_list.filter (fun z : ℤ ↦ decide (z < 0))).length_eq
  rw [List.filter_map] at hfilt
  have hcard_eq : (Finset.univ.filter fun k : Fin n ↦
      (cycleDecompToSignedPerm n cs).signedVal k < 0).card =
      ((List.finRange n).filter (fun k : Fin n ↦
        decide ((cycleDecompToSignedPerm n cs).signedVal k < 0))).length := by
    have hto : ((List.finRange n).filter (fun k : Fin n ↦
        decide ((cycleDecompToSignedPerm n cs).signedVal k < 0))).toFinset =
        Finset.univ.filter (fun k : Fin n ↦ (cycleDecompToSignedPerm n cs).signedVal k < 0) := by
      ext k; simp
    rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  rw [hcard_eq]
  simpa [Function.comp_def] using hfilt

/-- If `IsCycleDecomp n [c]` (a single cycle of length `n >= 1`), then
`cycleDecompToSignedPerm n [c]` is a cyclic signed permutation. -/
theorem isCyclicSignedPerm_cycleDecompToSignedPerm_singleton {n : ℕ} (hn : 1 ≤ n) {c : List ℤ}
    (hc : IsCycleDecomp n [c]) :
    IsCyclicSignedPerm (cycleDecompToSignedPerm n [c]) := by
  rw [isCyclicSignedPerm_iff, isCyclicPerm_iff_forall_sameCycle hn]
  have hclen : c.length = n := by simpa using hc.2.2.1
  let σ := cycleDecompToSignedPerm n [c]
  have hmod_lt : ∀ r : ℕ, (r + 1) % n < c.length := fun r ↦ by
    rw [hclen]; exact Nat.mod_lt _ hn
  have hstep : ∀ r : ℕ, (hr : r < n) →
      σ.perm ⟨(c[r]'(by omega)).natAbs - 1, by
        have := hc.2.2.2 c[r] (by simp); omega⟩ =
      ⟨(c[(r + 1) % n]'(hmod_lt r)).natAbs - 1, by
        have := hc.2.2.2 (c[(r + 1) % n]'(hmod_lt r)) (by simp); omega⟩ := by
    intro r hr
    have hp : (0, r) ∈ allPositions [c] := by simp [hclen, hr]
    have hbd_r := hc.2.2.2 c[r] (by simp)
    let kr : Fin n := ⟨(c[r]'(by omega)).natAbs - 1, by omega⟩
    have hkr_val : kr.val + 1 = c[r].natAbs := by dsimp [kr]; omega
    have hval := signedVal_cycleDecompToSignedPerm hc kr
    rw [hkr_val] at hval
    have hentry : entryAt [c] (0, r) = c[r] := by
      simp [entryAt, List.getD_eq_getElem?_getD, hclen, hr]
    rw [← hentry, cycleNextVal_entryAt hc hp] at hval
    have hnext : nextAtPos [c] (0, r) = c[(r + 1) % n]'(hmod_lt r) := by
      simp only [nextAtPos, List.getD_cons_zero]
      by_cases hlt : r + 1 < n
      · have hmod : (r + 1) % n = r + 1 := Nat.mod_eq_of_lt hlt
        simp [List.getD_eq_getElem?_getD, hclen, hlt, hmod]
      · have heq : r + 1 = n := by omega
        have hge : ¬ r + 1 < c.length := by omega
        have h0lt : 0 < c.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
          Option.getD_none, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0lt,
          Option.getD_some]
        congr 1
        rw [heq, Nat.mod_self]
    rw [hnext] at hval
    have habs := congrArg Int.natAbs hval
    rw [SignedPerm.natAbs_signedVal] at habs
    let mnext : ℕ := (c[(r + 1) % n]'(hmod_lt r)).natAbs
    change (σ.perm kr).val + 1 = mnext at habs
    have hmnext_pos : 1 ≤ mnext := (hc.2.2.2 (c[(r + 1) % n]'(hmod_lt r)) (by simp)).1
    refine Fin.ext ?_
    change (σ.perm kr).val = mnext - 1
    omega
  let f : ℕ → Fin n := fun r ↦
    if hr : r < n then
      ⟨(c[r]'(by omega)).natAbs - 1, by have := hc.2.2.2 c[r] (by simp); omega⟩
    else ⟨0, hn⟩
  have hpow : ∀ t : ℕ, (ht : t < n) → (σ.perm ^ t) (f 0) = f t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < n := by omega
      rw [pow_succ', Equiv.Perm.mul_apply, ih ht_lt]
      simp only [f, dite_eq_left ht_lt, dite_eq_left ht]
      rw [hstep t ht_lt]
      have hmod : (t + 1) % n = t + 1 := Nat.mod_eq_of_lt ht
      ext
      simp [hmod]
  have hsurj : ∀ x : Fin n, ∃ r < n, f r = x := by
    intro x
    obtain ⟨p, hp, hpx⟩ := exists_mem_allPositions_of_mem_Icc hc (by omega : 1 ≤ x.val + 1)
      (by omega : x.val + 1 ≤ n)
    rw [mem_allPositions_iff] at hp
    have hp1 : p.1 = 0 := Nat.lt_one_iff.mp (by simpa using hp.1)
    have hp2 : p.2 < n := by simpa [hp1, hclen] using hp.2
    refine ⟨p.2, hp2, ?_⟩
    simp only [f, dite_eq_left hp2]
    have hent : entryAt [c] p = c[p.2]'(by omega) := by
      rcases p with ⟨p1, p2⟩
      subst hp1
      simp [entryAt, List.getD_eq_getElem?_getD, hclen, hp2]
    rw [hent] at hpx
    exact Fin.ext (by dsimp; omega)
  intro x y
  obtain ⟨rx, hrx, rfl⟩ := hsurj x
  obtain ⟨ry, hry, rfl⟩ := hsurj y
  exact (Equiv.Perm.SameCycle.symm ⟨rx, by simpa using hpow rx hrx⟩).trans
    ⟨ry, by simpa using hpow ry hry⟩

/-- Example 2.3 (`\label{ex:3}`): $\sigma = (-3, 2, 1)(-5, -4)(6) = [-3, 1, 2, -5, -4, 6] \in B_6$.
-/
theorem example_ex3_verified :
    IsCycleDecomp 6 [[-3, 2, 1], [-5, -4], [6]] ∧
      cycleDecompToSignedPerm 6 [[-3, 2, 1], [-5, -4], [6]] =
        ofOneLine ![-3, 1, 2, -5, -4, 6] := by
  have hcd : IsCycleDecomp 6 [[-3, 2, 1], [-5, -4], [6]] := by decide
  refine ⟨hcd, SignedPerm.eq_of_forall_signedVal fun i ↦ ?_⟩
  rw [signedVal_cycleDecompToSignedPerm hcd, signedVal_ofOneLine _ (by decide)]
  fin_cases i <;> decide

end CycleDecomp

end Papers.arxiv_2508_02432
