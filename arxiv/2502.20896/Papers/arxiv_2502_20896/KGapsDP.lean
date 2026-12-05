module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Jakob Roithinger,
   "Layered Graph Drawing with Few Gaps and Few Crossings", arXiv:2502.20896,
   https://arxiv.org/abs/2502.20896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_2502_20896.Defs
public import Papers.arxiv_2502_20896.Gaps
public import Papers.arxiv_2502_20896.DummyOrdering
public import Papers.arxiv_2502_20896.SideGaps

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Dynamic Program for OSCM-kG (`main.tex:255-269`)

Formalization of the slot decomposition and dynamic program in the proof of Theorem 2
(`thm:oscmkg`, Section 4, `main.tex:255-269`) of `arXiv:2502.20896`, together with the
formalization-note counterexample for the literal DP recurrence (`main.tex:264-267`).
The gap-contraction proof and Theorem 2 itself live in `KGapsContraction.lean`.

## Main definitions

- `splitByReal`, `interleaveSlots`: exact bijection between layer-2 permutations and lists of
  dummy blocks interleaved between real nodes.
- `sliceCrossings`, `dpVal`, `buildKGapsPerm`: repaired dynamic programming table (`WithTop ℕ`)
  and optimal `≤ k`-gap block interleaving (`main.tex:257-269`).
- `kGapsAlg`: Algorithm `ℬ` of Theorem 2 instrumented in `Cslib.Algorithms.Lean.TimeM`.
- `literalPaperDP`: the literal DP recurrence written in `main.tex:264-267`.

## Main results

- `dpVal_le_of_blocks`, `exists_blocks_eq_dpVal`: exact optimality of the repaired dynamic program.
- `dummyRealCrossings_eq_blocksCost`: exact correspondence between dummy-real crossings and
  `blocksCost`.
- `buildKGapsPerm_le_of_same_orders`: optimality of `buildKGapsPerm` over all `≤ k`-gap
  permutations with fixed real and dummy suborderings.
- `literal_dp_recurrence_counterexample`: counterexample showing the literal DP recurrence in
  `main.tex:264-267` (missing the `i - 1` transition) fails to achieve optimal crossings.
-/

public section

namespace Papers.arxiv_2502_20896

open Cslib.Algorithms.Lean

/-! ### Splitting Permutations into Dummy Blocks Separated by Real Nodes -/

section SlotDecomposition

variable {V₂ : Type*}

/-- Split a list of layer-2 vertices into consecutive blocks of dummy nodes separated by real
nodes. If `l` contains `r` real nodes, the output has length `r + 1`. -/
def splitByReal (isDummy : V₂ → Bool) : List V₂ → List (List V₂)
  | [] => [[]]
  | v :: tl =>
      if isDummy v then
        match splitByReal isDummy tl with
        | [] => [[v]]
        | b :: rest => (v :: b) :: rest
      else
        [] :: splitByReal isDummy tl

/-- Interleave a list of real nodes `R` with `R.length + 1` dummy blocks `B`. -/
def interleaveSlots : List V₂ → List (List V₂) → List V₂
  | [], [] => []
  | [], b :: _ => b
  | r :: rs, [] => r :: rs
  | r :: rs, b :: bs => b ++ r :: interleaveSlots rs bs

/-- Equation lemma for `interleaveSlots` on an empty real list and a single dummy block. -/
@[simp]
theorem interleaveSlots_nil_cons (b : List V₂) (bs : List (List V₂)) :
    interleaveSlots [] (b :: bs) = b := by
  rfl

/-- Equation lemma for `interleaveSlots` on nonempty real and block lists. -/
@[simp]
theorem interleaveSlots_cons_cons (r : V₂) (rs : List V₂) (b : List V₂) (bs : List (List V₂)) :
    interleaveSlots (r :: rs) (b :: bs) = b ++ r :: interleaveSlots rs bs := by
  rfl

/-- `splitByReal` always returns a nonempty list of blocks. -/
theorem splitByReal_ne_nil (isDummy : V₂ → Bool) (l : List V₂) :
    splitByReal isDummy l ≠ [] := by
  cases l with
  | nil => simp [splitByReal]
  | cons v tl =>
    simp only [splitByReal]
    split_ifs
    · cases splitByReal isDummy tl <;> simp
    · simp

/-- The number of blocks in `splitByReal isDummy l` equals `1 +` the number of real nodes in `l`. -/
theorem splitByReal_length (isDummy : V₂ → Bool) (l : List V₂) :
    (splitByReal isDummy l).length = (l.filter (fun v ↦ !isDummy v)).length + 1 := by
  induction l with
  | nil => simp [splitByReal]
  | cons v tl ih =>
    simp only [splitByReal, List.filter_cons]
    cases hd : isDummy v
    · simp [ih]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases hsp : splitByReal isDummy tl with
      | nil => exact absurd hsp (splitByReal_ne_nil isDummy tl)
      | cons b rest =>
        rw [hsp] at ih
        simpa using ih

/-- Every element of every block produced by `splitByReal` is a dummy node. -/
theorem splitByReal_mem_dummy (isDummy : V₂ → Bool) (l : List V₂) :
    ∀ b ∈ splitByReal isDummy l, ∀ v ∈ b, isDummy v = true := by
  induction l with
  | nil =>
    intro b hb v hv
    simp only [splitByReal, List.mem_singleton] at hb
    subst hb
    simp at hv
  | cons a tl ih =>
    simp only [splitByReal]
    cases ha : isDummy a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rintro b (rfl | hb) v hv
      · simp at hv
      · exact ih b hb v hv
    · simp only [↓reduceIte]
      cases hsp : splitByReal isDummy tl with
      | nil => exact absurd hsp (splitByReal_ne_nil isDummy tl)
      | cons b rest =>
        intro c hc v hv
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc_rest
        · rw [List.mem_cons] at hv
          rcases hv with rfl | hv_b
          · exact ha
          · exact ih b (by rw [hsp]; exact List.mem_cons_self) v hv_b
        · exact ih c (by rw [hsp]; exact List.mem_cons_of_mem _ hc_rest) v hv

/-- Flattening `splitByReal isDummy l` recovers the dummy subsequence of `l`. -/
theorem splitByReal_flatten (isDummy : V₂ → Bool) (l : List V₂) :
    (splitByReal isDummy l).flatten = l.filter isDummy := by
  induction l with
  | nil => simp [splitByReal]
  | cons a tl ih =>
    simp only [splitByReal, List.filter_cons]
    cases ha : isDummy a
    · simp [ih]
    · simp only [↓reduceIte]
      cases hsp : splitByReal isDummy tl with
      | nil => exact absurd hsp (splitByReal_ne_nil isDummy tl)
      | cons b rest =>
        rw [hsp] at ih
        simpa using ih

/-- Interleaving the real nodes and dummy blocks of `l` recovers `l`. -/
theorem interleaveSlots_splitByReal (isDummy : V₂ → Bool) (l : List V₂) :
    interleaveSlots (l.filter (fun v ↦ !isDummy v)) (splitByReal isDummy l) = l := by
  induction l with
  | nil => simp [splitByReal]
  | cons a tl ih =>
    simp only [splitByReal, List.filter_cons]
    cases ha : isDummy a
    · simp [ih]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases hsp : splitByReal isDummy tl with
      | nil => exact absurd hsp (splitByReal_ne_nil isDummy tl)
      | cons b rest =>
        rw [hsp] at ih
        cases hfilt : tl.filter (fun v ↦ !isDummy v) with
        | nil =>
          rw [hfilt] at ih
          simpa [interleaveSlots] using ih
        | cons r rs =>
          rw [hfilt] at ih
          simpa [interleaveSlots] using ih

/-- Splitting an interleaving of real nodes `R` and dummy blocks `B` recovers `B`. -/
theorem splitByReal_interleaveSlots (isDummy : V₂ → Bool) :
    ∀ (R : List V₂) (B : List (List V₂)),
      B.length = R.length + 1 →
      (∀ v ∈ R, isDummy v = false) →
      (∀ b ∈ B, ∀ v ∈ b, isDummy v = true) →
      splitByReal isDummy (interleaveSlots R B) = B := by
  intro R
  induction R with
  | nil =>
    intro B hlen _ hB
    cases B with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | nil =>
        simp only [interleaveSlots_nil_cons]
        have hb : ∀ v ∈ b, isDummy v = true := hB b List.mem_cons_self
        clear hlen hB
        induction b with
        | nil => simp [splitByReal]
        | cons x xs ihx =>
          have hx : isDummy x = true := hb x List.mem_cons_self
          have hxs := ihx (fun v hv ↦ hb v (List.mem_cons_of_mem _ hv))
          simp [splitByReal, hx, hxs]
      | cons _ _ => simp at hlen
  | cons r rs ih =>
    intro B hlen hR hB
    cases B with
    | nil => simp at hlen
    | cons b rest =>
      have hlen' : rest.length = rs.length + 1 := by simpa using hlen
      have hr : isDummy r = false := hR r List.mem_cons_self
      have hrs : ∀ v ∈ rs, isDummy v = false := fun v hv ↦ hR v (List.mem_cons_of_mem _ hv)
      have hrest : ∀ c ∈ rest, ∀ v ∈ c, isDummy v = true :=
        fun c hc ↦ hB c (List.mem_cons_of_mem _ hc)
      have hb : ∀ v ∈ b, isDummy v = true := hB b List.mem_cons_self
      have ih_res := ih rest hlen' hrs hrest
      simp only [interleaveSlots_cons_cons]
      clear hlen hB
      induction b with
      | nil =>
        simp [splitByReal, hr, ih_res]
      | cons x xs ihx =>
        have hx : isDummy x = true := hb x List.mem_cons_self
        have hxs := ihx (fun v hv ↦ hb v (List.mem_cons_of_mem _ hv))
        simp [splitByReal, hx, hxs]

private theorem splitByReal_head_isEmpty_iff (isDummy : V₂ → Bool) (l : List V₂) :
    ∀ b rest, splitByReal isDummy l = b :: rest →
      (b = [] ↔ (l = [] ∨ ∃ a tl, l = a :: tl ∧ isDummy a = false)) := by
  cases l with
  | nil =>
    intro b rest h
    simp [splitByReal] at h
    simp [h.1]
  | cons a tl =>
    intro b rest h
    simp only [splitByReal] at h
    cases ha : isDummy a
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      simp [h.1, ha]
    · simp only [ha, ↓reduceIte] at h
      cases hsp : splitByReal isDummy tl with
      | nil => exact absurd hsp (splitByReal_ne_nil isDummy tl)
      | cons b' rest' =>
        rw [hsp] at h
        simp only [List.cons.injEq] at h
        rw [← h.1]
        simp [ha]

/-- The gap count of any vertex list equals the number of nonempty dummy blocks in
`splitByReal isDummy l`. -/
theorem countTrueRuns_eq_card_nonempty_splitByReal (isDummy : V₂ → Bool) (l : List V₂) :
    countTrueRuns (l.map isDummy) =
      ((splitByReal isDummy l).filter (fun b ↦ !b.isEmpty)).length := by
  induction l with
  | nil => simp [splitByReal]
  | cons a tl ih =>
    simp only [List.map_cons, splitByReal]
    cases ha : isDummy a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.isEmpty_nil,
        Bool.not_true]
      simpa using ih
    · simp only [↓reduceIte]
      cases hsp : splitByReal isDummy tl with
      | nil => exact absurd hsp (splitByReal_ne_nil isDummy tl)
      | cons b rest =>
        have hhead := splitByReal_head_isEmpty_iff isDummy tl b rest hsp
        rw [hsp] at ih
        cases b with
        | nil =>
          have htl_case := hhead.mp rfl
          have hrun : countTrueRuns (true :: tl.map isDummy) =
              1 + countTrueRuns (tl.map isDummy) := by
            rcases htl_case with rfl | ⟨x, xs, rfl, hx⟩
            · simp
            · simp [hx]
          rw [hrun, ih]
          simp [Nat.add_comm]
        | cons y ys =>
          have htl_not : ¬(tl = [] ∨ ∃ x xs, tl = x :: xs ∧ isDummy x = false) := by
            intro hc
            have := hhead.mpr hc
            simp at this
          cases tl with
          | nil => exact absurd (Or.inl rfl) htl_not
          | cons x xs =>
            have hx : isDummy x = true := by
              by_contra hne
              exact htl_not (Or.inr ⟨x, xs, rfl, Bool.eq_false_iff.mpr hne⟩)
            have hrun : countTrueRuns (true :: (x :: xs).map isDummy) =
                countTrueRuns ((x :: xs).map isDummy) := by
              simp [hx]
            rw [hrun, ih]
            simp

/-- Filtering real nodes from `interleaveSlots R B` recovers `R`. -/
theorem interleaveSlots_filter_real (isDummy : V₂ → Bool) (R : List V₂) (B : List (List V₂))
    (hlen : B.length = R.length + 1)
    (hR : ∀ v ∈ R, isDummy v = false) (hB : ∀ b ∈ B, ∀ v ∈ b, isDummy v = true) :
    (interleaveSlots R B).filter (fun v ↦ !isDummy v) = R := by
  induction R generalizing B with
  | nil =>
    cases B with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | nil =>
        simp only [interleaveSlots]
        exact List.filter_eq_nil_iff.mpr fun v hv ↦ by simp [hB b List.mem_cons_self v hv]
      | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases B with
    | nil => simp at hlen
    | cons b rest =>
      simp only [interleaveSlots, List.filter_append, List.filter_cons]
      have hfb : b.filter (fun v ↦ !isDummy v) = [] :=
        List.filter_eq_nil_iff.mpr fun v hv ↦ by simp [hB b List.mem_cons_self v hv]
      have hr : isDummy r = false := hR r List.mem_cons_self
      rw [hfb, List.nil_append]
      simp [hr, ih rest (by simpa using hlen)
        (fun v hv ↦ hR v (List.mem_cons_of_mem _ hv))
        (fun c hc ↦ hB c (List.mem_cons_of_mem _ hc))]

/-- Filtering dummy nodes from `interleaveSlots R B` recovers `B.flatten`. -/
theorem interleaveSlots_filter_dummy (isDummy : V₂ → Bool) (R : List V₂) (B : List (List V₂))
    (hlen : B.length = R.length + 1)
    (hR : ∀ v ∈ R, isDummy v = false) (hB : ∀ b ∈ B, ∀ v ∈ b, isDummy v = true) :
    (interleaveSlots R B).filter isDummy = B.flatten := by
  rw [← splitByReal_flatten, splitByReal_interleaveSlots isDummy R B hlen hR hB]

/-- `interleaveSlots R B` is duplicate-free when `R` and `B.flatten` are duplicate-free. -/
theorem interleaveSlots_nodup (isDummy : V₂ → Bool) (R : List V₂) (B : List (List V₂))
    (hlen : B.length = R.length + 1)
    (hR : ∀ v ∈ R, isDummy v = false) (hB : ∀ b ∈ B, ∀ v ∈ b, isDummy v = true)
    (hR_nd : R.Nodup) (hB_nd : B.flatten.Nodup) :
    (interleaveSlots R B).Nodup := by
  induction R generalizing B with
  | nil =>
    cases B with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | nil => simpa [interleaveSlots] using hB_nd
      | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases B with
    | nil => simp at hlen
    | cons b rest =>
      rw [List.nodup_cons] at hR_nd
      simp only [List.flatten_cons, List.nodup_append] at hB_nd
      simp only [interleaveSlots, List.nodup_append, List.nodup_cons]
      have ih_nd := ih rest (by simpa using hlen)
        (fun v hv ↦ hR v (List.mem_cons_of_mem _ hv))
        (fun c hc ↦ hB c (List.mem_cons_of_mem _ hc))
        hR_nd.2 hB_nd.2.1
      have hmem_rest : ∀ x ∈ interleaveSlots rs rest,
          x ∈ rs ∨ x ∈ rest.flatten := by
        intro x hx
        by_cases hdx : isDummy x = true
        · right
          rw [← interleaveSlots_filter_dummy isDummy rs rest (by simpa using hlen)
            (fun v hv ↦ hR v (List.mem_cons_of_mem _ hv))
            (fun c hc ↦ hB c (List.mem_cons_of_mem _ hc))]
          exact List.mem_filter.mpr ⟨hx, hdx⟩
        · left
          rw [← interleaveSlots_filter_real isDummy rs rest (by simpa using hlen)
            (fun v hv ↦ hR v (List.mem_cons_of_mem _ hv))
            (fun c hc ↦ hB c (List.mem_cons_of_mem _ hc))]
          exact List.mem_filter.mpr ⟨hx, by simp [Bool.eq_false_iff.mpr hdx]⟩
      refine ⟨hB_nd.1, ⟨?_, ih_nd⟩, ?_⟩
      · intro hr_in
        rcases hmem_rest r hr_in with h1 | h2
        · exact hR_nd.1 h1
        · rcases List.mem_flatten.mp h2 with ⟨c, hc, hrc⟩
          have h1 := hR r List.mem_cons_self
          have h2' := hB c (List.mem_cons_of_mem _ hc) r hrc
          rw [h1] at h2'
          exact Bool.noConfusion h2'
      · intro a ha x hx heq
        subst heq
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · have h1 := hB b List.mem_cons_self a ha
          have h2 := hR a List.mem_cons_self
          rw [h1] at h2
          exact Bool.noConfusion h2
        · rcases hmem_rest a hx' with h1 | h2
          · have hd1 := hB b List.mem_cons_self a ha
            have hd2 := hR a (List.mem_cons_of_mem _ h1)
            rw [hd1] at hd2
            exact Bool.noConfusion hd2
          · exact hB_nd.2.2 a ha a h2 rfl

private theorem mem_interleaveSlots_of_mem_real {R : List V₂} {B : List (List V₂)}
    (hlen : B.length = R.length + 1) {r : V₂} (hr : r ∈ R) :
    r ∈ interleaveSlots R B := by
  induction R generalizing B with
  | nil => simp at hr
  | cons y ys ihy =>
    cases B with
    | nil => simp at hlen
    | cons c cs =>
      simp only [interleaveSlots_cons_cons, List.mem_append, List.mem_cons]
      rcases List.mem_cons.mp hr with rfl | hys
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (ihy (by simpa using hlen) hys))

private theorem mem_interleaveSlots_of_mem_block {R : List V₂} {B : List (List V₂)}
    (hlen : B.length = R.length + 1) {s : ℕ} (hs : s < B.length) {d : V₂}
    (hd : d ∈ B[s]'hs) :
    d ∈ interleaveSlots R B := by
  induction R generalizing B s with
  | nil =>
    cases B with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil =>
        have hs0 : s = 0 := by simp at hs; omega
        subst hs0
        simpa [interleaveSlots_nil_cons] using hd
      | cons _ _ => simp at hlen
  | cons y ys ihy =>
    cases B with
    | nil => simp at hlen
    | cons c cs =>
      simp only [interleaveSlots_cons_cons, List.mem_append, List.mem_cons]
      cases s with
      | zero => exact Or.inl (by simpa using hd)
      | succ s' =>
        exact Or.inr (Or.inr (ihy (by simpa using hlen) (by simpa using hs) (by simpa using hd)))

end SlotDecomposition

/-! ### Repaired Dynamic Program for OSCM-kG (`main.tex:257-269`) -/

section DynamicProgram

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]

private theorem nonempty_range_succ (n : ℕ) : (Finset.range (n + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩

/-- Dummy-real crossing cost of placing a block `b` of dummy nodes at slot `i`
(after `R.take i` and before `R.drop i`). -/
def blockSlotCost (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R : List V₂)
    (i : ℕ) (b : List V₂) : ℕ :=
  (b.map (fun d ↦
    ((R.take i).map (fun r ↦ vertexPairCrossings G π₁ r d)).sum +
    ((R.drop i).map (fun r ↦ vertexPairCrossings G π₁ d r)).sum)).sum

/-- Dummy-real crossing cost of placing the slice `D[j'..j)` at slot `i` (`main.tex:266`). -/
def sliceCrossings (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R D : List V₂)
    (i j' j : ℕ) : ℕ :=
  blockSlotCost G π₁ R i ((D.drop j').take (j - j'))

/-- Total dummy-real crossing cost of a sequence of blocks `B` placed at slots `0, 1, ...`. -/
def blocksCostAux (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R : List V₂) :
    ℕ → List (List V₂) → ℕ
  | _, [] => 0
  | s, b :: bs => blockSlotCost G π₁ R s b + blocksCostAux G π₁ R (s + 1) bs

/-- Total dummy-real crossing cost of a list of dummy blocks `B` placed at slots `0, ..., |B|-1`. -/
def blocksCost (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R : List V₂)
    (B : List (List V₂)) : ℕ :=
  blocksCostAux G π₁ R 0 B

/-- `blocksCostAux` splits additively across list concatenation. -/
theorem blocksCostAux_append (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R : List V₂)
    (s : ℕ) (B₁ B₂ : List (List V₂)) :
    blocksCostAux G π₁ R s (B₁ ++ B₂) =
      blocksCostAux G π₁ R s B₁ + blocksCostAux G π₁ R (s + B₁.length) B₂ := by
  induction B₁ generalizing s with
  | nil => simp [blocksCostAux]
  | cons b bs ih =>
    simp only [List.cons_append, blocksCostAux, List.length_cons, ih (s + 1)]
    have : s + 1 + bs.length = s + (bs.length + 1) := by omega
    rw [this, Nat.add_assoc]

/-- An empty dummy block incurs zero crossing cost. -/
@[simp]
theorem blockSlotCost_nil (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R : List V₂) (i : ℕ) :
    blockSlotCost G π₁ R i [] = 0 := by
  simp [blockSlotCost]

/-- Repaired dynamic programming table `DP[g, i, j] : WithTop ℕ` (fixing the missing `i - 1`
transition in `main.tex:264-267`): minimum dummy-real crossing count for placing the first `j`
nodes of `D` into at most `g` gaps among slots `0, 1, ..., i`. -/
def dpVal (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R D : List V₂) :
    ℕ → ℕ → ℕ → WithTop ℕ
  | 0, _, 0 => (0 : ℕ)
  | 0, _, _ + 1 => ⊤
  | _ + 1, 0, 0 => (0 : ℕ)
  | _ + 1, 0, j + 1 => (sliceCrossings G π₁ R D 0 0 (j + 1) : ℕ)
  | g + 1, i + 1, j =>
      min (dpVal G π₁ R D (g + 1) i j)
        ((Finset.range (j + 1)).inf' (nonempty_range_succ j)
          (fun j' ↦ dpVal G π₁ R D g i j' + (sliceCrossings G π₁ R D (i + 1) j' j : ℕ)))

private theorem dpVal_zero_right (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R D : List V₂)
    (g i : ℕ) : dpVal G π₁ R D g i 0 = (0 : ℕ) := by
  induction i generalizing g with
  | zero =>
    cases g <;> simp [dpVal]
  | succ i ih =>
    cases g with
    | zero => simp [dpVal]
    | succ g =>
      simp only [dpVal, Nat.zero_add, Finset.range_one, Finset.inf'_singleton, ih]
      have h0 : sliceCrossings G π₁ R D (i + 1) 0 0 = 0 := by simp [sliceCrossings]
      rw [h0]
      simp

/-- **DP lower bound**: every valid block placement of `D.take j` across slots `0..i` using at
most `g` nonempty gaps has dummy-real crossing cost at least `dpVal G π₁ R D g i j`. -/
theorem dpVal_le_of_blocks (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R D : List V₂) :
    ∀ (i g j : ℕ) (B : List (List V₂)),
      j ≤ D.length →
      B.length = i + 1 →
      B.flatten = D.take j →
      (B.filter (fun b ↦ !b.isEmpty)).length ≤ g →
      dpVal G π₁ R D g i j ≤ (blocksCost G π₁ R B : ℕ) := by
  intro i
  induction i with
  | zero =>
    intro g j B hj hlen hflat hgaps
    cases B with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        have hb : b = D.take j := by simpa using hflat
        cases j with
        | zero =>
          rw [dpVal_zero_right]
          exact WithTop.coe_le_coe.mpr (Nat.zero_le _)
        | succ j₁ =>
          have hb_ne : b ≠ [] := by
            intro heq
            have hblen := congrArg List.length hb
            rw [heq, List.length_nil, List.length_take, Nat.min_eq_left hj] at hblen
            omega
          have h1 : 1 ≤ g := by
            have hne_b : b.isEmpty = false := by cases b <;> simp_all
            simp only [List.filter_cons, hne_b, Bool.not_false, ↓reduceIte, List.filter_nil,
              List.length_singleton] at hgaps
            exact hgaps
          cases g with
          | zero => omega
          | succ g' =>
            simp only [dpVal, sliceCrossings, List.drop_zero, Nat.sub_zero, blocksCost,
              blocksCostAux, add_zero, ← hb]
            exact le_rfl
  | succ i ih =>
    intro g j B hj hlen hflat hgaps
    have hB_ne : B ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    let B_init := B.dropLast
    let b_last := B.getLast hB_ne
    have hB_eq : B = B_init ++ [b_last] := (List.dropLast_append_getLast hB_ne).symm
    have hinit_len : B_init.length = i + 1 := by
      have := congrArg List.length hB_eq
      simp only [List.length_append, List.length_singleton] at this
      omega
    let j' := B_init.flatten.length
    have hflat_split : B_init.flatten ++ b_last = D.take j := by
      rw [← hflat, hB_eq, List.flatten_append]
      simp
    have hj'_le_j : j' ≤ j := by
      have := congrArg List.length hflat_split
      rw [List.length_append, List.length_take, Nat.min_eq_left hj] at this
      omega
    have hinit_flat : B_init.flatten = D.take j' := by
      have h1 := congrArg (List.take j') hflat_split
      rw [List.take_left' rfl, List.take_take, Nat.min_eq_left hj'_le_j] at h1
      exact h1
    have hlast_eq : b_last = (D.drop j').take (j - j') := by
      have h1 := congrArg (List.drop j') hflat_split
      rw [List.drop_left' rfl, List.drop_take] at h1
      exact h1
    have hcost_eq : blocksCost G π₁ R B =
        blocksCost G π₁ R B_init + sliceCrossings G π₁ R D (i + 1) j' j := by
      unfold blocksCost
      rw [hB_eq, blocksCostAux_append, hinit_len, zero_add]
      simp [blocksCostAux, sliceCrossings, hlast_eq]
    rw [hcost_eq]
    cases g with
    | zero =>
      have hzero_len : (B.filter (fun b ↦ !b.isEmpty)).length = 0 := Nat.eq_zero_of_le_zero hgaps
      have hall_empty : ∀ b ∈ B, b = [] := by
        intro b hb
        have hnil := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hzero_len) b hb
        cases b with
        | nil => rfl
        | cons _ _ => simp at hnil
      have hflat_nil : B.flatten = [] := List.flatten_eq_nil_iff.mpr hall_empty
      rw [hflat_nil] at hflat
      have hj0 : j = 0 := by
        have := congrArg List.length hflat
        rw [List.length_nil, List.length_take, Nat.min_eq_left hj] at this
        omega
      subst hj0
      rw [dpVal_zero_right]
      exact WithTop.coe_le_coe.mpr (Nat.zero_le _)
    | succ g' =>
      simp only [dpVal]
      cases hb_last : b_last with
      | nil =>
        have hj'_eq : j' = j := by
          have := congrArg List.length hflat_split
          rw [hb_last, List.append_nil, List.length_take, Nat.min_eq_left hj] at this
          exact this
        have hgaps_init : (B_init.filter (fun b ↦ !b.isEmpty)).length ≤ g' + 1 := by
          rw [hB_eq, List.filter_append] at hgaps
          simpa [hb_last] using hgaps
        have hih := ih (g' + 1) j B_init hj hinit_len (by rw [← hj'_eq]; exact hinit_flat)
          hgaps_init
        calc
          min (dpVal G π₁ R D (g' + 1) i j) _
            ≤ dpVal G π₁ R D (g' + 1) i j := min_le_left _ _
          _ ≤ (blocksCost G π₁ R B_init : ℕ) := hih
          _ ≤ (blocksCost G π₁ R B_init + sliceCrossings G π₁ R D (i + 1) j' j : ℕ) :=
              WithTop.coe_le_coe.mpr (Nat.le_add_right _ _)
      | cons x xs =>
        have hgaps_init : (B_init.filter (fun b ↦ !b.isEmpty)).length ≤ g' := by
          rw [hB_eq, List.filter_append] at hgaps
          simp only [hb_last, List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
            List.filter_nil, List.length_append, List.length_singleton] at hgaps
          omega
        have hih := ih g' j' B_init (le_trans hj'_le_j hj) hinit_len hinit_flat hgaps_init
        have hj'_mem : j' ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
        calc
          min (dpVal G π₁ R D (g' + 1) i j) _
            ≤ (Finset.range (j + 1)).inf' (nonempty_range_succ j)
                (fun k' ↦ dpVal G π₁ R D g' i k' +
                  (sliceCrossings G π₁ R D (i + 1) k' j : ℕ)) := min_le_right _ _
          _ ≤ dpVal G π₁ R D g' i j' + (sliceCrossings G π₁ R D (i + 1) j' j : ℕ) :=
              Finset.inf'_le _ hj'_mem
          _ ≤ (blocksCost G π₁ R B_init : ℕ) + (sliceCrossings G π₁ R D (i + 1) j' j : ℕ) :=
              add_le_add hih le_rfl
          _ = (blocksCost G π₁ R B_init + sliceCrossings G π₁ R D (i + 1) j' j : ℕ) := rfl

/-- **DP reconstruction existence**: whenever `dpVal G π₁ R D g i j ≠ ⊤`, there exists a block
list `B` of length `i + 1` placing `D.take j` with at most `g` nonempty blocks whose exact
dummy-real crossing cost equals `dpVal G π₁ R D g i j`. -/
theorem exists_blocks_eq_dpVal (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R D : List V₂) :
    ∀ (i g j : ℕ),
      j ≤ D.length →
      dpVal G π₁ R D g i j ≠ ⊤ →
      ∃ B : List (List V₂),
        B.length = i + 1 ∧
        B.flatten = D.take j ∧
        (B.filter (fun b ↦ !b.isEmpty)).length ≤ g ∧
        (blocksCost G π₁ R B : WithTop ℕ) = dpVal G π₁ R D g i j := by
  intro i
  induction i with
  | zero =>
    intro g j hj hne
    cases j with
    | zero =>
      refine ⟨[[]], by simp, by simp, by simp, ?_⟩
      rw [dpVal_zero_right]
      simp [blocksCost, blocksCostAux]
    | succ j₁ =>
      cases g with
      | zero =>
        simp [dpVal] at hne
      | succ g' =>
        refine ⟨[D.take (j₁ + 1)], by simp, by simp, ?_, ?_⟩
        · cases htk : D.take (j₁ + 1) <;> simp
        · simp [dpVal, sliceCrossings, blocksCost, blocksCostAux]
  | succ i ih =>
    intro g j hj hne
    cases g with
    | zero =>
      cases j with
      | zero =>
        refine ⟨List.replicate (i + 2) [], by simp, by simp, ?_, ?_⟩
        · have hf : (List.replicate (i + 2) ([] : List V₂)).filter (fun b ↦ !b.isEmpty) = [] :=
            List.filter_eq_nil_iff.mpr fun b hb ↦ by
              rw [List.eq_of_mem_replicate hb]; simp
          simp [hf]
        · rw [dpVal_zero_right]
          have h0 : ∀ s m, blocksCostAux G π₁ R s (List.replicate m []) = 0 := by
            intro s m
            induction m generalizing s with
            | zero => rfl
            | succ m ihm => simp [List.replicate_succ, blocksCostAux, ihm]
          simp [blocksCost, h0]
      | succ j₁ =>
        simp [dpVal] at hne
    | succ g' =>
      let f : ℕ → WithTop ℕ :=
        fun j' ↦ dpVal G π₁ R D g' i j' + (sliceCrossings G π₁ R D (i + 1) j' j : ℕ)
      have hmin : dpVal G π₁ R D (g' + 1) (i + 1) j =
          min (dpVal G π₁ R D (g' + 1) i j)
            ((Finset.range (j + 1)).inf' (nonempty_range_succ j) f) := rfl
      by_cases hle :
          dpVal G π₁ R D (g' + 1) i j ≤
            (Finset.range (j + 1)).inf' (nonempty_range_succ j) f
      · have hval : dpVal G π₁ R D (g' + 1) (i + 1) j = dpVal G π₁ R D (g' + 1) i j := by
          rw [hmin, min_eq_left hle]
        have hne' : dpVal G π₁ R D (g' + 1) i j ≠ ⊤ := by rwa [← hval]
        obtain ⟨B_init, hlen, hflat, hgaps, hcost⟩ := ih (g' + 1) j hj hne'
        refine ⟨B_init ++ [[]], ?_, ?_, ?_, ?_⟩
        · simp [hlen]
        · simpa using hflat
        · rw [List.filter_append]
          simpa using hgaps
        · rw [hval, ← hcost]
          unfold blocksCost
          rw [blocksCostAux_append]
          simp [blocksCostAux]
      · have hval : dpVal G π₁ R D (g' + 1) (i + 1) j =
            (Finset.range (j + 1)).inf' (nonempty_range_succ j) f := by
          rw [hmin, min_eq_right (le_of_not_ge hle)]
        obtain ⟨j', hj'_mem, hj'_eq⟩ :=
          Finset.exists_mem_eq_inf' (nonempty_range_succ j) f
        have hj'_le_j : j' ≤ j := by
          have := Finset.mem_range.mp hj'_mem
          omega
        have hne_prev : dpVal G π₁ R D g' i j' ≠ ⊤ := by
          intro htop
          have htop' : f j' = ⊤ := by simp [f, htop]
          rw [← hj'_eq, ← hval] at htop'
          exact hne htop'
        obtain ⟨B_init, hlen, hflat, hgaps, hcost⟩ :=
          ih g' j' (le_trans hj'_le_j hj) hne_prev
        let b_last := (D.drop j').take (j - j')
        refine ⟨B_init ++ [b_last], ?_, ?_, ?_, ?_⟩
        · simp [hlen]
        · rw [List.flatten_append, hflat]
          simp only [List.flatten_singleton, b_last]
          have hsub : D.take j' ++ (D.drop j').take (j - j') = D.take j := by
            rw [← List.drop_take]
            have h1 : D.take j' = (D.take j).take j' := by
              rw [List.take_take, Nat.min_eq_left hj'_le_j]
            rw [h1, List.take_append_drop]
          exact hsub
        · rw [List.filter_append, List.length_append]
          have hlast_le : ([b_last].filter (fun b ↦ !b.isEmpty)).length ≤ 1 := by
            cases b_last <;> simp
          omega
        · rw [hval, hj'_eq]
          dsimp only [f]
          rw [← hcost]
          unfold blocksCost
          rw [blocksCostAux_append, hlen, zero_add]
          simp [blocksCostAux, sliceCrossings, b_last]

/-- Dummy-real crossing count of an interleaved permutation `π` with
`π.toList = interleaveSlots R B` equals `blocksCost G π₁ R B`. -/
theorem dummyRealCrossings_eq_blocksCost [Fintype V₂] [DecidableEq V₂]
    (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (π₁ : PermList V₁) (π₂ : PermList V₂) (R : List V₂) (B : List (List V₂))
    (hsplit : π₂.toList = interleaveSlots R B)
    (hlen : B.length = R.length + 1)
    (hR : ∀ v ∈ R, isDummy v = false) (hB : ∀ b ∈ B, ∀ v ∈ b, isDummy v = true) :
    (∑ d ∈ Finset.univ.filter (fun v : V₂ ↦ isDummy v = true),
      ∑ r ∈ Finset.univ.filter (fun v : V₂ ↦ isDummy v = false),
        if π₂.Before d r then vertexPairCrossings G π₁ d r
        else vertexPairCrossings G π₁ r d) =
    blocksCost G π₁ R B := by
  have hR_filt : R = π₂.toList.filter (fun v ↦ !isDummy v) := by
    rw [hsplit, interleaveSlots_filter_real isDummy R B hlen hR hB]
  have hD_filt : B.flatten = π₂.toList.filter isDummy := by
    rw [hsplit, interleaveSlots_filter_dummy isDummy R B hlen hR hB]
  have hR_nodup : R.Nodup := by rw [hR_filt]; exact π₂.nodup.filter _
  have hD_nodup : B.flatten.Nodup := by rw [hD_filt]; exact π₂.nodup.filter _
  have hR_fin : R.toFinset = Finset.univ.filter (fun v : V₂ ↦ isDummy v = false) := by
    ext v
    simp [hR_filt, π₂.complete v]
  have hD_fin : B.flatten.toFinset = Finset.univ.filter (fun v : V₂ ↦ isDummy v = true) := by
    ext v
    simp [hD_filt, π₂.complete v]
  rw [← hD_fin, ← hR_fin, List.sum_toFinset _ hD_nodup]
  simp_rw [List.sum_toFinset _ hR_nodup]
  -- Helper: for any dummy `d` in slot `s` of `B`, `r ∈ R.take s` comes before `d` and
  -- `r ∈ R.drop s` comes after `d`.
  have hslot_before : ∀ (R' : List V₂) (B' : List (List V₂)) (s : ℕ) (hs : s < B'.length)
      (d : V₂), d ∈ B'[s]'hs →
      B'.length = R'.length + 1 →
      (interleaveSlots R' B').Nodup →
      (∀ r ∈ R'.take s, (interleaveSlots R' B').idxOf r < (interleaveSlots R' B').idxOf d) ∧
      (∀ r ∈ R'.drop s, (interleaveSlots R' B').idxOf d < (interleaveSlots R' B').idxOf r) := by
    intro R'
    induction R' with
    | nil =>
      intro B' s hs d hd hlen' _
      cases B' with
      | nil => simp at hlen'
      | cons b rest =>
        cases rest with
        | nil =>
          have hs0 : s = 0 := by simp at hs; omega
          subst hs0
          simp
        | cons _ _ => simp at hlen'
    | cons r₀ rs ih =>
      intro B' s hs d hd hlen' hnd'
      cases B' with
      | nil => simp at hlen'
      | cons b rest =>
        simp only [interleaveSlots] at hnd' ⊢
        rw [List.nodup_append, List.nodup_cons] at hnd'
        cases s with
        | zero =>
          simp only [List.take_zero, List.drop_zero, List.not_mem_nil, false_implies,
            implies_true, true_and]
          intro r hr
          have hd_b : d ∈ b := by simpa using hd
          have hr_not_b : r ∉ b := by
            intro hrb
            rcases List.mem_cons.mp hr with rfl | hrs
            · exact hnd'.2.2 r hrb r List.mem_cons_self rfl
            · have hr_in : r ∈ interleaveSlots rs rest :=
                mem_interleaveSlots_of_mem_real (by simpa using hlen') hrs
              exact hnd'.2.2 r hrb r (List.mem_cons_of_mem _ hr_in) rfl
          rw [List.idxOf_append_of_mem hd_b, List.idxOf_append_of_notMem hr_not_b]
          have hlt := List.idxOf_lt_length_of_mem hd_b
          omega
        | succ s' =>
          have hs' : s' < rest.length := by simpa using hs
          have hd' : d ∈ rest[s']'hs' := by simpa using hd
          have hih := ih rest s' hs' d hd' (by simpa using hlen') hnd'.2.1.2
          have hd_in_tail : d ∈ interleaveSlots rs rest :=
            mem_interleaveSlots_of_mem_block (by simpa using hlen') hs' hd'
          have hd_not_b : d ∉ b :=
            fun hdb ↦ hnd'.2.2 d hdb d (List.mem_cons_of_mem _ hd_in_tail) rfl
          have hd_ne_r0 : d ≠ r₀ := fun heq ↦ by
            subst heq
            exact hnd'.2.1.1 hd_in_tail
          constructor
          · intro r hr
            simp only [List.take_succ_cons, List.mem_cons] at hr
            rcases hr with rfl | hr_take
            · have hr0_not_b : r ∉ b := fun h ↦ hnd'.2.2 r h r List.mem_cons_self rfl
              rw [List.idxOf_append_of_notMem hr0_not_b, List.idxOf_append_of_notMem hd_not_b,
                List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hd_ne_r0)]
              omega
            · have hr_lt := hih.1 r hr_take
              have hr_in_tail : r ∈ interleaveSlots rs rest :=
                mem_interleaveSlots_of_mem_real
                  (by simpa using hlen') (List.mem_of_mem_take hr_take)
              have hr_not_b : r ∉ b :=
                fun hrb ↦ hnd'.2.2 r hrb r (List.mem_cons_of_mem _ hr_in_tail) rfl
              have hr_ne_r0 : r ≠ r₀ := fun heq ↦ by subst heq; exact hnd'.2.1.1 hr_in_tail
              rw [List.idxOf_append_of_notMem hr_not_b, List.idxOf_append_of_notMem hd_not_b,
                List.idxOf_cons_ne _ (Ne.symm hr_ne_r0), List.idxOf_cons_ne _ (Ne.symm hd_ne_r0)]
              omega
          · intro r hr
            have hr_drop : r ∈ rs.drop s' := by simpa using hr
            have hr_lt := hih.2 r hr_drop
            have hr_in_tail : r ∈ interleaveSlots rs rest :=
              mem_interleaveSlots_of_mem_real (by simpa using hlen') (List.mem_of_mem_drop hr_drop)
            have hr_not_b : r ∉ b :=
              fun hrb ↦ hnd'.2.2 r hrb r (List.mem_cons_of_mem _ hr_in_tail) rfl
            have hr_ne_r0 : r ≠ r₀ := fun heq ↦ by subst heq; exact hnd'.2.1.1 hr_in_tail
            rw [List.idxOf_append_of_notMem hr_not_b, List.idxOf_append_of_notMem hd_not_b,
              List.idxOf_cons_ne _ (Ne.symm hr_ne_r0), List.idxOf_cons_ne _ (Ne.symm hd_ne_r0)]
            omega
  -- Now sum over blocks `s = 0..B.length-1`!
  have hsum_blocks : ∀ (k : ℕ) (B_rem : List (List V₂)),
      B_rem = B.drop k →
      (B_rem.flatten.map (fun d ↦
        (R.map (fun r ↦ if π₂.Before d r then vertexPairCrossings G π₁ d r
          else vertexPairCrossings G π₁ r d)).sum)).sum =
      blocksCostAux G π₁ R k B_rem := by
    intro k B_rem hrem
    induction B_rem generalizing k with
    | nil => simp [blocksCostAux]
    | cons b rest ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append, blocksCostAux]
      have hk : k < B.length := by
        by_contra hle
        have hnil : B.drop k = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil] at hrem
        simp at hrem
      have hb_eq : B[k]'hk = b := by
        have h1 := congrArg List.head? hrem
        rw [List.head?_drop, List.getElem?_eq_getElem hk] at h1
        simpa using h1.symm
      have hrest_eq : rest = B.drop (k + 1) := by
        have h1 := congrArg List.tail hrem
        rw [List.tail_drop] at h1
        simpa using h1
      rw [ih (k + 1) hrest_eq]
      congr 1
      unfold blockSlotCost
      refine congrArg List.sum (List.map_congr_left fun d hd ↦ ?_)
      have hnd_int : (interleaveSlots R B).Nodup := by rw [← hsplit]; exact π₂.nodup
      have hbef := hslot_before R B k hk d (by rwa [hb_eq]) hlen hnd_int
      have hR_split : R = R.take k ++ R.drop k := (List.take_append_drop k R).symm
      nth_rw 1 [hR_split]
      rw [List.map_append, List.sum_append]
      congr 1
      · refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
        have hnot : ¬π₂.Before d r := by
          rw [PermList.before_iff_pos_lt, PermList.pos_eq_idxOf, PermList.pos_eq_idxOf, hsplit]
          exact Nat.not_lt_of_gt (hbef.1 r hr)
        simp [hnot]
      · refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
        have hyes : π₂.Before d r := by
          rw [PermList.before_iff_pos_lt, PermList.pos_eq_idxOf, PermList.pos_eq_idxOf, hsplit]
          exact hbef.2 r hr
        simp [hyes]
  exact hsum_blocks 0 B rfl

end DynamicProgram

/-! ### Algorithm `ℬ` for OSCM-kG and Gap Contraction (Theorem 2) -/

/-- Build the optimal `≤ k`-gap permutation merging `π_r` and `canonicalDummyPerm` via the
repaired dynamic program (`main.tex:255-269`). Falls back to placing all dummy nodes on the left
if `k = 0` and dummy nodes exist (infeasible instance). -/
noncomputable def buildKGapsPerm {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (π₁ : PermList (Fin n₁))
    (π_r : PermList (Fin (realCount n₂ isDummy))) (k : ℕ) : PermList (Fin n₂) := by
  classical
  let R : List (Fin n₂) := π_r.toList.map (fun i ↦ ((realEquiv n₂ isDummy).symm i).1)
  let π_dm := canonicalDummyPerm G isDummy π₁
  let D : List (Fin n₂) := π_dm.toList.map Subtype.val
  by_cases hne : dpVal G π₁ R D k R.length D.length ≠ ⊤
  · let hspec := exists_blocks_eq_dpVal G π₁ R D R.length k D.length le_rfl hne
    let B := hspec.choose
    have hB_len : B.length = R.length + 1 := hspec.choose_spec.1
    have hB_flat : B.flatten = D := hspec.choose_spec.2.1.trans List.take_length
    have hR_real : ∀ v ∈ R, isDummy v = false := fun v hv ↦ by
      rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
      exact ((realEquiv n₂ isDummy).symm i).2
    have hB_dum : ∀ b ∈ B, ∀ v ∈ b, isDummy v = true := fun b hb v hv ↦ by
      have hvD : v ∈ D := by rw [← hB_flat]; exact List.mem_flatten.mpr ⟨b, hb, hv⟩
      rcases List.mem_map.mp hvD with ⟨x, _, rfl⟩
      exact x.2
    have hR_nd : R.Nodup :=
      π_r.nodup.map (Subtype.val_injective.comp (realEquiv n₂ isDummy).symm.injective)
    have hB_nd : B.flatten.Nodup := by
      rw [hB_flat]
      exact π_dm.nodup.map Subtype.val_injective
    have hnd := interleaveSlots_nodup isDummy R B hB_len hR_real hB_dum hR_nd hB_nd
    have hcomp : ∀ v : Fin n₂, v ∈ interleaveSlots R B := by
      intro v
      cases hd : isDummy v
      · have hvR : v ∈ R :=
          List.mem_map.mpr ⟨realEquiv n₂ isDummy ⟨v, hd⟩, π_r.complete _, by simp⟩
        rw [← interleaveSlots_filter_real isDummy R B hB_len hR_real hB_dum] at hvR
        exact (List.mem_filter.mp hvR).1
      · have hvD : v ∈ B.flatten := by
          rw [hB_flat]
          exact List.mem_map.mpr ⟨⟨v, hd⟩, π_dm.complete ⟨v, hd⟩, rfl⟩
        rw [← interleaveSlots_filter_dummy isDummy R B hB_len hR_real hB_dum] at hvD
        exact (List.mem_filter.mp hvD).1
    exact ⟨interleaveSlots R B, hnd, hcomp⟩
  · exact buildSideGapPerm G isDummy π₁ π_r

/-- Algorithm `ℬ` of Theorem 2 (`main.tex:252-272`): runs `A` on `G[V₁ ∪ V₂^r]`, precomputes
crossing tables, runs the `(k + 1) × (|V₂^r| + 1) × (|V₂^dm| + 1)` dynamic program with
`O(|V₂^dm|)` work per state, and reconstructs the optimal `≤ k`-gap interleaving, instrumented
in `Cslib.Algorithms.Lean.TimeM`. -/
noncomputable def kGapsAlg (A : OSCMAlgorithm) : OSCMKGapsAlgorithm where
  run n₁ n₂ G isDummy π₁ k := do
    let π_r ← A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁
    let nr := realCount n₂ isDummy
    let nd := dummyCount n₂ isDummy
    TimeM.tick ((n₁ + n₂ + G.numEdges) + (nr + 1) * (nd + 1) * (nd + 1) * (k + 1))
    pure (buildKGapsPerm G isDummy π₁ π_r k)

/-- Return value of `kGapsAlg A`. -/
theorem kGapsAlg_ret_eq (A : OSCMAlgorithm) (n₁ n₂ : ℕ)
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool) (π₁ : PermList (Fin n₁))
    (k : ℕ) :
    ((kGapsAlg A).run n₁ n₂ G isDummy π₁ k).ret =
      buildKGapsPerm G isDummy π₁
        (A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁).ret k := by
  simp [kGapsAlg]

/-- Exact runtime formula for `kGapsAlg A` in `TimeM ℕ`. -/
theorem kGapsAlg_time_eq (A : OSCMAlgorithm) (n₁ n₂ : ℕ)
    (G : TwoLayerGraph (Fin n₁) (Fin n₂)) (isDummy : Fin n₂ → Bool) (π₁ : PermList (Fin n₁))
    (k : ℕ) :
    ((kGapsAlg A).run n₁ n₂ G isDummy π₁ k).time =
      (A.run n₁ (realCount n₂ isDummy) (realSubgraph G isDummy) π₁).time +
        ((n₁ + n₂ + G.numEdges) +
          (realCount n₂ isDummy + 1) * (dummyCount n₂ isDummy + 1) *
            (dummyCount n₂ isDummy + 1) * (k + 1)) := by
  simp [kGapsAlg]

/-- Optimality of `buildKGapsPerm`: for ANY feasible permutation `π_cand` with the same real order
`π_r`, sorted dummy order `canonicalDummyPerm`, and `gapCount ≤ k`, `buildKGapsPerm` has at most
`k` gaps and at most as many crossings as `π_cand`. -/
theorem buildKGapsPerm_le_of_same_orders {n₁ n₂ : ℕ} (G : TwoLayerGraph (Fin n₁) (Fin n₂))
    (isDummy : Fin n₂ → Bool) (π₁ : PermList (Fin n₁))
    (π_r : PermList (Fin (realCount n₂ isDummy))) (k : ℕ)
    (π_cand : PermList (Fin n₂))
    (hreal_eq : π_cand.induced (fun v ↦ isDummy v = false) =
      π_r.mapEquiv (realEquiv n₂ isDummy).symm)
    (hdum_eq : π_cand.induced (fun v ↦ isDummy v = true) = canonicalDummyPerm G isDummy π₁)
    (hgaps_cand : gapCount isDummy π_cand ≤ k) :
    gapCount isDummy (buildKGapsPerm G isDummy π₁ π_r k) ≤ k ∧
    crossings G π₁ (buildKGapsPerm G isDummy π₁ π_r k) ≤ crossings G π₁ π_cand := by
  classical
  let R : List (Fin n₂) := π_r.toList.map (fun i ↦ ((realEquiv n₂ isDummy).symm i).1)
  let π_dm := canonicalDummyPerm G isDummy π₁
  let D : List (Fin n₂) := π_dm.toList.map Subtype.val
  have hcand_R : π_cand.toList.filter (fun v ↦ !isDummy v) = R := by
    have h1 := π_cand.induced_toList_map_val (fun v ↦ isDummy v = false)
    rw [hreal_eq, PermList.mapEquiv_toList, List.map_map] at h1
    have hpred : (fun v : Fin n₂ ↦ decide (isDummy v = false)) = (fun v : Fin n₂ ↦ !isDummy v) := by
      funext v; cases isDummy v <;> rfl
    rw [hpred] at h1
    exact h1.symm
  have hcand_D : π_cand.toList.filter isDummy = D := by
    have h1 := π_cand.induced_toList_map_val (fun v ↦ isDummy v = true)
    rw [hdum_eq] at h1
    have hpred : (fun v : Fin n₂ ↦ decide (isDummy v = true)) = isDummy := by
      funext v; cases isDummy v <;> rfl
    rw [hpred] at h1
    exact h1.symm
  let B_cand := splitByReal isDummy π_cand.toList
  have hBcand_len : B_cand.length = R.length + 1 := by
    rw [splitByReal_length, hcand_R]
  have hBcand_flat : B_cand.flatten = D.take D.length := by
    rw [List.take_length, splitByReal_flatten, hcand_D]
  have hBcand_gaps : (B_cand.filter (fun b ↦ !b.isEmpty)).length ≤ k := by
    rw [← countTrueRuns_eq_card_nonempty_splitByReal, ← gapCount_eq]
    exact hgaps_cand
  have hdp_le_cand :
      dpVal G π₁ R D k R.length D.length ≤ (blocksCost G π₁ R B_cand : ℕ) :=
    dpVal_le_of_blocks G π₁ R D R.length k D.length B_cand le_rfl hBcand_len hBcand_flat
      hBcand_gaps
  have hne : dpVal G π₁ R D k R.length D.length ≠ ⊤ := by
    intro htop
    rw [htop] at hdp_le_cand
    exact absurd (top_le_iff.mp hdp_le_cand) WithTop.coe_ne_top
  -- Unfold `buildKGapsPerm` on the `hne` branch
  let hspec := exists_blocks_eq_dpVal G π₁ R D R.length k D.length le_rfl hne
  let B := hspec.choose
  have hB_len : B.length = R.length + 1 := hspec.choose_spec.1
  have hB_flat : B.flatten = D := hspec.choose_spec.2.1.trans List.take_length
  have hB_gaps : (B.filter (fun b ↦ !b.isEmpty)).length ≤ k := hspec.choose_spec.2.2.1
  have hB_cost : (blocksCost G π₁ R B : WithTop ℕ) = dpVal G π₁ R D k R.length D.length :=
    hspec.choose_spec.2.2.2
  have hR_real : ∀ v ∈ R, isDummy v = false := fun v hv ↦ by
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    exact ((realEquiv n₂ isDummy).symm i).2
  have hB_dum : ∀ b ∈ B, ∀ v ∈ b, isDummy v = true := fun b hb v hv ↦ by
    have hvD : v ∈ D := by rw [← hB_flat]; exact List.mem_flatten.mpr ⟨b, hb, hv⟩
    rcases List.mem_map.mp hvD with ⟨x, _, rfl⟩
    exact x.2
  have hbuild_toList : (buildKGapsPerm G isDummy π₁ π_r k).toList = interleaveSlots R B := by
    unfold buildKGapsPerm
    dsimp only
    split_ifs with h'
    · rfl
    · exact absurd hne h'
  have hbuild_gaps : gapCount isDummy (buildKGapsPerm G isDummy π₁ π_r k) ≤ k := by
    rw [gapCount_eq, hbuild_toList, countTrueRuns_eq_card_nonempty_splitByReal,
      splitByReal_interleaveSlots isDummy R B hB_len hR_real hB_dum]
    exact hB_gaps
  refine ⟨hbuild_gaps, ?_⟩
  -- Compare crossings via `crossings_partition` and `dummyRealCrossings_eq_blocksCost`
  have hbuild_real : (buildKGapsPerm G isDummy π₁ π_r k).induced (fun v ↦ isDummy v = false) =
      π_r.mapEquiv (realEquiv n₂ isDummy).symm := by
    apply PermList.ext
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [PermList.induced_toList_map_val, hbuild_toList, PermList.mapEquiv_toList, List.map_map]
    have hpred : (fun v : Fin n₂ ↦ decide (isDummy v = false)) = (fun v : Fin n₂ ↦ !isDummy v) := by
      funext v; cases isDummy v <;> rfl
    rw [hpred, interleaveSlots_filter_real isDummy R B hB_len hR_real hB_dum]
    rfl
  have hbuild_dum : (buildKGapsPerm G isDummy π₁ π_r k).induced (fun v ↦ isDummy v = true) =
      π_dm := by
    apply PermList.ext
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [PermList.induced_toList_map_val, hbuild_toList]
    have hpred : (fun v : Fin n₂ ↦ decide (isDummy v = true)) = isDummy := by
      funext v; cases isDummy v <;> rfl
    rw [hpred, interleaveSlots_filter_dummy isDummy R B hB_len hR_real hB_dum, hB_flat]
  rw [crossings_partition G isDummy π₁ (buildKGapsPerm G isDummy π₁ π_r k),
    crossings_partition G isDummy π₁ π_cand,
    hbuild_real, hreal_eq, hbuild_dum, hdum_eq,
    dummyRealCrossings_eq_blocksCost G isDummy π₁ (buildKGapsPerm G isDummy π₁ π_r k) R B
      hbuild_toList hB_len hR_real hB_dum,
    dummyRealCrossings_eq_blocksCost G isDummy π₁ π_cand R B_cand
      (by rw [← hcand_R]; exact (interleaveSlots_splitByReal isDummy π_cand.toList).symm)
      hBcand_len hR_real (splitByReal_mem_dummy isDummy π_cand.toList)]
  have hcost_le : blocksCost G π₁ R B ≤ blocksCost G π₁ R B_cand := by
    have h1 : (blocksCost G π₁ R B : WithTop ℕ) ≤ (blocksCost G π₁ R B_cand : WithTop ℕ) := by
      rw [hB_cost]
      exact hdp_le_cand
    exact_mod_cast h1
  dsimp only [π_dm]
  omega

/-! ### Formalization-Note Counterexample (`main.tex:264-267`) -/

/-- The literal DP recurrence written in `main.tex:264-267`, which keeps `i` fixed in the recursive
term `DP[g - 1, i, j']` instead of allowing `i` to advance without placing a gap. -/
def literalPaperDP {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁) (R D : List V₂) :
    ℕ → ℕ → ℕ → WithTop ℕ
  | 0, _, 0 => (0 : ℕ)
  | 0, _, _ + 1 => ⊤
  | g + 1, i, j =>
      (Finset.range (j + 1)).inf' (nonempty_range_succ j)
        (fun j' ↦ literalPaperDP G π₁ R D g i j' + (sliceCrossings G π₁ R D i j' j : ℕ))

/-- **Formalization note (`main.tex:264-267`)**: on a 2-vertex bipartite graph with 1 real node
adjacent to `1 ∈ Fin 2` and 1 degree-1 dummy node adjacent to `0 ∈ Fin 2`, the optimal 1-gap
solution places the dummy node before the real node with `0` crossings, whereas the literal DP
recurrence `literalPaperDP` evaluates `DP[1, 1, 1] = 1 > 0` because `i` is never decremented. -/
theorem literal_dp_recurrence_counterexample :
    ∃ (G : TwoLayerGraph (Fin 2) (Fin 2)) (isDummy : Fin 2 → Bool) (π₁ : PermList (Fin 2)),
      G.IsSimple ∧ G.HasUnitDummyDegree isDummy ∧
      (∃ π₂ : PermList (Fin 2), gapCount isDummy π₂ ≤ 1 ∧ crossings G π₁ π₂ = 0) ∧
      literalPaperDP G π₁ [(0 : Fin 2)] [(1 : Fin 2)] 1 1 1 = (1 : ℕ) := by
  let G : TwoLayerGraph (Fin 2) (Fin 2) :=
    ⟨fun u v ↦ if (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) then 1 else 0⟩
  let isDummy : Fin 2 → Bool := fun v ↦ v == 1
  let π₁ : PermList (Fin 2) := PermList.finRange 2
  refine ⟨G, isDummy, π₁, ?_, ?_, ?_, ?_⟩
  · rw [TwoLayerGraph.isSimple_iff]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  · rw [TwoLayerGraph.hasUnitDummyDegree_iff]
    intro v hv
    fin_cases v
    · simp [isDummy] at hv
    · rw [TwoLayerGraph.degreeV₂_eq_sum]
      decide
  · let π₂ : PermList (Fin 2) :=
      ⟨[(1 : Fin 2), 0], by decide, fun v ↦ by fin_cases v <;> decide⟩
    refine ⟨π₂, ?_, ?_⟩
    · rw [gapCount_eq]
      simp [π₂, isDummy]
    · rw [crossings_eq_sum]
      simp only [vertexPairCrossings_eq_sum, π₁, PermList.finRange_before_iff]
      simp only [PermList.before_iff_pos_lt, PermList.pos_eq_idxOf]
      decide
  · have hrange : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
    have hdp : literalPaperDP G π₁ [(0 : Fin 2)] [(1 : Fin 2)] 1 1 1 =
        min (literalPaperDP G π₁ [(0 : Fin 2)] [(1 : Fin 2)] 0 1 0 +
              (sliceCrossings G π₁ [(0 : Fin 2)] [(1 : Fin 2)] 1 0 1 : ℕ))
            (literalPaperDP G π₁ [(0 : Fin 2)] [(1 : Fin 2)] 0 1 1 +
              (sliceCrossings G π₁ [(0 : Fin 2)] [(1 : Fin 2)] 1 1 1 : ℕ)) := by
      unfold literalPaperDP
      simp only [hrange]
      rw [Finset.inf'_insert (Finset.singleton_nonempty 1), Finset.inf'_singleton]
      rfl
    rw [hdp]
    have h0 : sliceCrossings G π₁ [(0 : Fin 2)] [(1 : Fin 2)] 1 0 1 = 1 := by
      unfold sliceCrossings blockSlotCost
      simp only [vertexPairCrossings_eq_sum, π₁, PermList.finRange_before_iff]
      decide
    have h1 : literalPaperDP G π₁ [(0 : Fin 2)] [(1 : Fin 2)] 0 1 1 = ⊤ := rfl
    have h2 : literalPaperDP G π₁ [(0 : Fin 2)] [(1 : Fin 2)] 0 1 0 = (0 : ℕ) := rfl
    rw [h0, h1, h2]
    simp

end Papers.arxiv_2502_20896
