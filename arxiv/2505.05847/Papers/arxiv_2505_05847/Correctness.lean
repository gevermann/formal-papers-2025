module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Elena Schmitz, Jens Zentgraf, Sven
   Rahmann, "Smaller and More Flexible Cuckoo Filters", arXiv:2505.05847,
   https://arxiv.org/abs/2505.05847. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05847.Addressing
public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero False Negatives and Distribution-Independent FPR Bounds

This module proves the core correctness and probabilistic false positive rate (FPR) theorems of
Schmitz, Zentgraf, and Rahmann, *Smaller and More Flexible Cuckoo Filters* (`arXiv:2505.05847`,
Sections 1, 2.2, 3.1, 3.2, 4.2, and 5.2).

## Main results

- `Papers.arxiv_2505_05847.BucketedTable.insertWalk_no_false_negatives`,
  `BucketedTable.insertList_no_false_negatives`: successful bounded-walk insertions in an
  asymmetric signed-offset bucketed Cuckoo filter preserve all previously positive queries and
  guarantee zero false negatives (`main.tex:132`, `main.tex:333-348`, `main.tex:378-385`).
- `Papers.arxiv_2505_05847.WindowedTable.insertWalk_no_false_negatives`,
  `WindowedTable.lookupAndInsert_no_false_negatives`,
  `WindowedTable.insertList_no_false_negatives`: successful bounded-walk insertions and
  lookup-and-insert operations in a $(2, l)$ windowed Cuckoo filter preserve `ValidPlacement` and
  guarantee zero false negatives (`main.tex:397-402`, `main.tex:430-436`, `main.tex:633`).
- `Papers.arxiv_2505_05847.standardBucketTable_fpr_le_of_bijective`,
  `standardBucketTable_fpr_le`, `standardBucket_2_4_fpr_le`: standard $(2, 4)$ XOR-addressed
  bucketed Cuckoo filter FPR bound $8 \cdot 2^{-(k+3)} = 2^{-k}$ (`main.tex:319-320`,
  `main.tex:325-329`).
- `Papers.arxiv_2505_05847.bucketedTable_fpr_first_le`, `bucketedTable_fpr_second_le`,
  `bucketedTable_fpr_le`, `bucketed_2_4_fpr_le`: exact choice-bit distribution-independent FPR
  bound $4 \cdot 2^{-(k+2)} \cdot (p + (1 - p)) = 2^{-k}$ (`main.tex:386-390`).
- `Papers.arxiv_2505_05847.cyclicWindowedTable_fpr_le`, `windowedTable_fpr_le`,
  `cyclicWindowed_nonzeroFp_fpr_le`, `windowedTable_nonzeroFp_fpr_le`: exact choice- and
  offset-bit distribution-independent FPR bounds $r \cdot 2^{-k} \le 2^{-k}$ and
  $r / (2^k - 1) \le 1 / (2^k - 1)$ (`main.tex:426-429`, `main.tex:438`, `main.tex:515-518`).
- `Papers.arxiv_2505_05847.nonzeroFp_fpr_ordering`: strict ordering of empty-slot-adjusted FPR
  bounds explaining why reserving fingerprint `0` affects windowed filters more strongly than
  bucketed filters at small `k` (`main.tex:709-713`).
-/

namespace Papers.arxiv_2505_05847

open Cslib.Probability.PMF

public section

/-! ### Zero False Negatives for Asymmetric Bucketed Cuckoo Filters (§2.2, §3.1) -/

namespace BucketedTable

/-- Predicate stating that entry `e` is stored in either bucket `b` or its alternative bucket
`h.altBucket b e` with flipped choice bit. -/
def HasInPair {U F : Type*} {B l : ℕ} (T : BucketedTable B l F)
    (h : BucketedHashScheme U B F) (b : Fin B) (e : BucketEntry F) : Prop :=
  (∃ j : Fin l, T.slots b j = some e) ∨
    (∃ j : Fin l, T.slots (h.altBucket b e) j = some (BucketedHashScheme.flipEntry e))

/-- `HasInPair` is symmetric under swapping `(b, e)` with `(h.altBucket b e, flipEntry e)`. -/
theorem HasInPair.flip {U F : Type*} {B l : ℕ} {T : BucketedTable B l F}
    {h : BucketedHashScheme U B F} {b : Fin B} {e : BucketEntry F}
    (hp : T.HasInPair h b e) :
    T.HasInPair h (h.altBucket b e) (BucketedHashScheme.flipEntry e) := by
  rcases hp with h1 | h2
  · right
    simpa [h.altBucket_involution, BucketedHashScheme.flipEntry_flipEntry] using h1
  · left
    exact h2

/-- A positive key query `T.query h x = true` is equivalent to `HasInPair` at
`(h.bucket₁ x, false)`. -/
theorem query_eq_true_iff_hasInPair {U F : Type*} {B l : ℕ} [DecidableEq F]
    (T : BucketedTable B l F) (h : BucketedHashScheme U B F) (x : U) :
    T.query h x = true ↔ T.HasInPair h (h.bucket₁ x) ⟨false, h.fp x⟩ := by
  rw [T.query_eq_true_iff]
  unfold HasInPair
  have halt : h.altBucket (h.bucket₁ x) ⟨false, h.fp x⟩ = h.bucket₂ x := by
    simpa using h.altBucket_bucketOf x false
  simp [halt]

/-- Core eviction-walk invariant for asymmetric bucketed Cuckoo filters: whenever `evictLoop`
succeeds, the newly inserted entry `e` is placed in its candidate bucket pair, every previously
present entry remains in its candidate bucket pair, and `occupiedCount` increases by `1`
(`main.tex:333-338`, `main.tex:378-385`). -/
theorem evictLoop_preserves {U F : Type*} {B l : ℕ}
    (h : BucketedHashScheme U B F) (pick : ℕ → Fin l) :
    ∀ (steps : ℕ) (T T' : BucketedTable B l F) (b : Fin B) (e : BucketEntry F),
      evictLoop h pick steps T b e = some T' →
      T'.HasInPair h b e ∧
      (∀ b' e', T.HasInPair h b' e' → T'.HasInPair h b' e') ∧
      T'.occupiedCount = T.occupiedCount + 1
  | 0, _, _, _, _, heq => by simp at heq
  | steps + 1, T, T', b, e, heq => by
    rw [evictLoop_succ] at heq
    cases hfind : T.findEmptyInBucket b with
    | some j =>
      rw [hfind] at heq
      injection heq with hT'
      subst hT'
      have hempty : T.slots b j = none := findEmptyInBucket_eq_some hfind
      refine ⟨Or.inl ⟨j, by simp⟩, ?_, T.occupiedCount_setSlot_of_none hempty e⟩
      intro b' e' hpair
      have hkeep : ∀ (b0 : Fin B) (e0 : BucketEntry F),
          (∃ j0, T.slots b0 j0 = some e0) →
            ∃ j0, (T.setSlot b j (some e)).slots b0 j0 = some e0 := by
        rintro b0 e0 ⟨j0, hj0⟩
        have hne : b0 ≠ b ∨ j0 ≠ j := by
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨rfl, rfl⟩
          rw [hempty] at hj0
          cases hj0
        exact ⟨j0, by rw [T.setSlot_of_ne hne]; exact hj0⟩
      exact hpair.elim (fun h1 ↦ Or.inl (hkeep _ _ h1)) (fun h2 ↦ Or.inr (hkeep _ _ h2))
    | none =>
      rw [hfind] at heq
      dsimp only at heq
      cases hslot : T.slots b (pick steps) with
      | none =>
        rw [hslot] at heq
        injection heq with hT'
        subst hT'
        refine ⟨Or.inl ⟨pick steps, by simp⟩, ?_, T.occupiedCount_setSlot_of_none hslot e⟩
        intro b' e' hpair
        have hkeep : ∀ (b0 : Fin B) (e0 : BucketEntry F),
            (∃ j0, T.slots b0 j0 = some e0) →
              ∃ j0, (T.setSlot b (pick steps) (some e)).slots b0 j0 = some e0 := by
          rintro b0 e0 ⟨j0, hj0⟩
          have hne : b0 ≠ b ∨ j0 ≠ pick steps := by
            by_contra hnot
            push Not at hnot
            rcases hnot with ⟨rfl, rfl⟩
            rw [hslot] at hj0
            cases hj0
          exact ⟨j0, by rw [T.setSlot_of_ne hne]; exact hj0⟩
        exact hpair.elim (fun h1 ↦ Or.inl (hkeep _ _ h1)) (fun h2 ↦ Or.inr (hkeep _ _ h2))
      | some evicted =>
        rw [hslot] at heq
        let T₁ := T.setSlot b (pick steps) (some e)
        have ih := evictLoop_preserves h pick steps T₁ T' (h.altBucket b evicted)
          (BucketedHashScheme.flipEntry evicted) heq
        rcases ih with ⟨hev_in, hpres, hcnt⟩
        have he_in_T₁ : T₁.HasInPair h b e := Or.inl ⟨pick steps, by simp [T₁]⟩
        refine ⟨hpres b e he_in_T₁, ?_, ?_⟩
        · intro b' e' hpair
          have hstep : ∀ (b0 : Fin B) (e0 : BucketEntry F),
              (∃ j0, T.slots b0 j0 = some e0) → T'.HasInPair h b0 e0 := by
            rintro b0 e0 ⟨j0, hj0⟩
            by_cases hsame : b0 = b ∧ j0 = pick steps
            · rcases hsame with ⟨rfl, rfl⟩
              rw [hslot] at hj0
              injection hj0 with hev_eq
              subst hev_eq
              have hflip := hev_in.flip
              simpa [h.altBucket_involution, BucketedHashScheme.flipEntry_flipEntry] using hflip
            · have hne : b0 ≠ b ∨ j0 ≠ pick steps := by tauto
              have hT₁ : T₁.HasInPair h b0 e0 :=
                Or.inl ⟨j0, by simp only [T₁]; rw [T.setSlot_of_ne hne]; exact hj0⟩
              exact hpres b0 e0 hT₁
          rcases hpair with h1 | h2
          · exact hstep _ _ h1
          · have hflip := (hstep _ _ h2).flip
            simpa [h.altBucket_involution, BucketedHashScheme.flipEntry_flipEntry] using hflip
        · rw [hcnt, T.occupiedCount_setSlot_of_some hslot e]

/-- Zero false negatives for bounded-walk insertion in an asymmetric bucketed Cuckoo filter: if
`insertWalk` succeeds, the inserted key queries `true`, every previously positive query remains
`true`, and `occupiedCount` increases by `1` (`main.tex:132`, `main.tex:333-348`). -/
theorem insertWalk_no_false_negatives {U F : Type*} {B l : ℕ} [DecidableEq F]
    {h : BucketedHashScheme U B F} {pick : ℕ → Fin l} {initSide : Bool} {maxSteps : ℕ}
    {T T' : BucketedTable B l F} {x : U}
    (hins : T.insertWalk h pick initSide maxSteps x = some T') :
    T'.query h x = true ∧
      (∀ y, T.query h y = true → T'.query h y = true) ∧
      T'.occupiedCount = T.occupiedCount + 1 := by
  rw [insertWalk_eq] at hins
  cases h1 : T.findEmptyInBucket (h.bucket₁ x) with
  | some j =>
    rw [h1] at hins
    injection hins with hT'
    subst hT'
    have hempty := findEmptyInBucket_eq_some h1
    refine ⟨?_, ?_, T.occupiedCount_setSlot_of_none hempty _⟩
    · rw [query_eq_true_iff]
      exact Or.inl ⟨j, by simp⟩
    · intro y hy
      rw [query_eq_true_iff] at hy ⊢
      have hkeep : ∀ (b0 : Fin B) (e0 : BucketEntry F),
          (∃ j0, T.slots b0 j0 = some e0) →
            ∃ j0, (T.setSlot (h.bucket₁ x) j (some ⟨false, h.fp x⟩)).slots b0 j0 = some e0 := by
        rintro b0 e0 ⟨j0, hj0⟩
        have hne : b0 ≠ h.bucket₁ x ∨ j0 ≠ j := by
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨rfl, rfl⟩
          rw [hempty] at hj0
          cases hj0
        exact ⟨j0, by rw [T.setSlot_of_ne hne]; exact hj0⟩
      exact hy.elim (fun ha ↦ Or.inl (hkeep _ _ ha)) (fun hb ↦ Or.inr (hkeep _ _ hb))
  | none =>
    rw [h1] at hins
    cases h2 : T.findEmptyInBucket (h.bucket₂ x) with
    | some j =>
      rw [h2] at hins
      injection hins with hT'
      subst hT'
      have hempty := findEmptyInBucket_eq_some h2
      refine ⟨?_, ?_, T.occupiedCount_setSlot_of_none hempty _⟩
      · rw [query_eq_true_iff]
        exact Or.inr ⟨j, by simp⟩
      · intro y hy
        rw [query_eq_true_iff] at hy ⊢
        have hkeep : ∀ (b0 : Fin B) (e0 : BucketEntry F),
            (∃ j0, T.slots b0 j0 = some e0) →
              ∃ j0, (T.setSlot (h.bucket₂ x) j (some ⟨true, h.fp x⟩)).slots b0 j0 = some e0 := by
          rintro b0 e0 ⟨j0, hj0⟩
          have hne : b0 ≠ h.bucket₂ x ∨ j0 ≠ j := by
            by_contra hnot
            push Not at hnot
            rcases hnot with ⟨rfl, rfl⟩
            rw [hempty] at hj0
            cases hj0
          exact ⟨j0, by rw [T.setSlot_of_ne hne]; exact hj0⟩
        exact hy.elim (fun ha ↦ Or.inl (hkeep _ _ ha)) (fun hb ↦ Or.inr (hkeep _ _ hb))
    | none =>
      rw [h2] at hins
      have ⟨hx_in, hpres, hcnt⟩ := evictLoop_preserves h pick maxSteps T T'
        (h.bucketOf x initSide) ⟨initSide, h.fp x⟩ hins
      refine ⟨?_, ?_, hcnt⟩
      · rw [query_eq_true_iff_hasInPair]
        cases initSide
        · simpa using hx_in
        · have hflip := hx_in.flip
          have halt : h.altBucket (h.bucket₂ x) ⟨true, h.fp x⟩ = h.bucket₁ x := by
            simpa using h.altBucket_bucketOf x true
          simpa [halt] using hflip
      · intro y hy
        rw [query_eq_true_iff_hasInPair] at hy ⊢
        exact hpres _ _ hy

/-- Sequential batch insertion of a list of keys into an asymmetric bucketed Cuckoo filter. -/
def insertList {U F : Type*} {B l : ℕ} (h : BucketedHashScheme U B F)
    (pick : ℕ → Fin l) (initSide : Bool) (maxSteps : ℕ) :
    BucketedTable B l F → List U → Option (BucketedTable B l F)
  | T, [] => some T
  | T, x :: xs =>
    match T.insertWalk h pick initSide maxSteps x with
    | none => none
    | some T₁ => insertList h pick initSide maxSteps T₁ xs

/-- Batch zero-false-negative theorem for bucketed Cuckoo filters: if inserting a list `xs` of keys
succeeds, every key in `xs` queries `true` and `occupiedCount` increases by `xs.length`. -/
theorem insertList_no_false_negatives {U F : Type*} {B l : ℕ} [DecidableEq F]
    {h : BucketedHashScheme U B F} {pick : ℕ → Fin l} {initSide : Bool} {maxSteps : ℕ} :
    ∀ (xs : List U) (T T' : BucketedTable B l F),
      insertList h pick initSide maxSteps T xs = some T' →
      (∀ x ∈ xs, T'.query h x = true) ∧
      (∀ y, T.query h y = true → T'.query h y = true) ∧
      T'.occupiedCount = T.occupiedCount + xs.length
  | [], T, T', heq => by
    simp only [insertList, Option.some.injEq] at heq
    subst heq
    exact ⟨(fun _ hx ↦ nomatch hx), fun _ hy ↦ hy, by simp⟩
  | x :: xs, T, T', heq => by
    simp only [insertList] at heq
    cases hstep : T.insertWalk h pick initSide maxSteps x with
    | none => simp [hstep] at heq
    | some T₁ =>
      simp only [hstep] at heq
      have ⟨hx₁, hpres₁, hcnt₁⟩ := insertWalk_no_false_negatives hstep
      have ⟨hxs, hpres₂, hcnt₂⟩ := insertList_no_false_negatives xs T₁ T' heq
      refine ⟨?_, fun y hy ↦ hpres₂ y (hpres₁ y hy), by simp [hcnt₂, hcnt₁]; omega⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact hpres₂ z hx₁
      · exact hxs z hmem

end BucketedTable

/-! ### Zero False Negatives for Overlapping-Window Cuckoo Filters (§3.2, §5) -/

namespace WindowedTable

/-- Predicate stating that fingerprint `f` is stored in either window `w` with choice bit `c` or
in its alternative window `h.altWindow w c f` with choice bit `!c` (at matching window offset). -/
def HasInWindows {U F : Type*} {W l : ℕ} (T : WindowedTable W l F)
    (h : WindowedHashScheme U W F) (w : Fin W) (c : Bool) (f : F) : Prop :=
  (∃ o : Fin l, T.slots (windowSlot w o) = some ⟨c, o, f⟩) ∨
    (∃ o : Fin l, T.slots (windowSlot (h.altWindow w c f) o) = some ⟨!c, o, f⟩)

/-- `HasInWindows` is symmetric under swapping `(w, c)` with `(h.altWindow w c f, !c)`. -/
theorem HasInWindows.flip {U F : Type*} {W l : ℕ} {T : WindowedTable W l F}
    {h : WindowedHashScheme U W F} {w : Fin W} {c : Bool} {f : F}
    (hw : T.HasInWindows h w c f) :
    T.HasInWindows h (h.altWindow w c f) (!c) f := by
  rcases hw with h1 | h2
  · right
    simpa [h.altWindow_involution] using h1
  · left
    exact h2

/-- A positive key query `T.query h x = true` is equivalent to `HasInWindows` at
`(h.window₁ x, false, h.fp x)`. -/
theorem query_eq_true_iff_hasInWindows {U F : Type*} {W l : ℕ} [DecidableEq F]
    (T : WindowedTable W l F) (h : WindowedHashScheme U W F) (x : U) :
    T.query h x = true ↔ T.HasInWindows h (h.window₁ x) false (h.fp x) := by
  rw [T.query_eq_true_iff]
  unfold HasInWindows
  have halt : h.altWindow (h.window₁ x) false (h.fp x) = h.window₂ x := by
    simpa using h.altWindow_windowOf x false
  simp [halt]

/-- Core eviction-walk invariant for linear $(2, l)$ windowed Cuckoo filters: whenever `evictLoop`
succeeds from a validly placed table, it preserves `ValidPlacement`, places the displaced entry
into its candidate window pair, preserves every previously present entry in its candidate window
pair, and increases `occupiedCount` by `1` (`main.tex:397-402`, `main.tex:430-436`). -/
theorem evictLoop_preserves {U F : Type*} {W l : ℕ}
    (h : WindowedHashScheme U W F) (pick : ℕ → Bool × Fin l) :
    ∀ (steps : ℕ) (T T' : WindowedTable W l F) (wCur : Fin W) (cCur : Bool) (f : F),
      T.ValidPlacement →
      evictLoop h pick steps T wCur cCur f = some T' →
      T'.ValidPlacement ∧
      T'.HasInWindows h wCur cCur f ∧
      (∀ w' c' f', T.HasInWindows h w' c' f' → T'.HasInWindows h w' c' f') ∧
      T'.occupiedCount = T.occupiedCount + 1
  | 0, _, _, _, _, _, _, heq => by simp at heq
  | steps + 1, T, T', wCur, cCur, f, hvp, heq => by
    rw [evictLoop_succ] at heq
    dsimp only at heq
    let wAlt := h.altWindow wCur cCur f
    have hplace_empty : ∀ (w0 : Fin W) (c0 : Bool) (o0 : Fin l),
        T.slots (windowSlot w0 o0) = none →
        (T.setSlot (windowSlot w0 o0) (some ⟨c0, o0, f⟩)).ValidPlacement ∧
        (∀ w' c' f', T.HasInWindows h w' c' f' →
          (T.setSlot (windowSlot w0 o0) (some ⟨c0, o0, f⟩)).HasInWindows h w' c' f') ∧
        (T.setSlot (windowSlot w0 o0) (some ⟨c0, o0, f⟩)).occupiedCount = T.occupiedCount + 1 := by
      intro w0 c0 o0 hempty
      refine ⟨validPlacement_setSlot_windowSlot hvp w0 c0 o0 f, ?_,
        T.occupiedCount_setSlot_of_none hempty _⟩
      intro w' c' f' hpair
      have hkeep : ∀ (wa : Fin W) (ca : Bool) (fa : F),
          (∃ o, T.slots (windowSlot wa o) = some ⟨ca, o, fa⟩) →
          ∃ o, (T.setSlot (windowSlot w0 o0) (some ⟨c0, o0, f⟩)).slots (windowSlot wa o) =
            some ⟨ca, o, fa⟩ := by
        rintro wa ca fa ⟨oa, hoa⟩
        have hne : windowSlot wa oa ≠ windowSlot w0 o0 := by
          intro hsame
          rw [hsame, hempty] at hoa
          cases hoa
        exact ⟨oa, by rw [T.setSlot_of_ne hne]; exact hoa⟩
      exact hpair.elim (fun ha ↦ Or.inl (hkeep _ _ _ ha)) (fun hb ↦ Or.inr (hkeep _ _ _ hb))
    cases h1 : T.findEmptyInWindow wCur with
    | some o =>
      rw [h1] at heq
      injection heq with hT'
      subst hT'
      have ⟨hvp', hpres, hcnt⟩ := hplace_empty wCur cCur o (findEmptyInWindow_eq_some h1)
      exact ⟨hvp', Or.inl ⟨o, by simp⟩, hpres, hcnt⟩
    | none =>
      rw [h1] at heq
      cases h2 : T.findEmptyInWindow (h.altWindow wCur cCur f) with
      | some o =>
        rw [h2] at heq
        injection heq with hT'
        subst hT'
        have ⟨hvp', hpres, hcnt⟩ :=
          hplace_empty (h.altWindow wCur cCur f) (!cCur) o (findEmptyInWindow_eq_some h2)
        exact ⟨hvp', Or.inr ⟨o, by simp⟩, hpres, hcnt⟩
      | none =>
        rw [h2] at heq
        dsimp only at heq
        let useAlt := (pick steps).1
        let oVic := (pick steps).2
        let wVic := if useAlt then wAlt else wCur
        let cVic := if useAlt then !cCur else cCur
        let iVic := windowSlot wVic oVic
        cases hslot : T.slots iVic with
        | none =>
          change (match T.slots iVic with
            | none => some (T.setSlot iVic (some ⟨cVic, oVic, f⟩))
            | some evicted =>
              if hvalid : evicted.offset.val ≤ iVic.val ∧ iVic.val - evicted.offset.val < W then
                evictLoop h pick steps (T.setSlot iVic (some ⟨cVic, oVic, f⟩))
                  (currentWindow hvalid) evicted.choice evicted.fp
              else none) = some T' at heq
          rw [hslot] at heq
          injection heq with hT'
          subst hT'
          have ⟨hvp', hpres, hcnt⟩ := hplace_empty wVic cVic oVic hslot
          have hf_in : (T.setSlot iVic (some ⟨cVic, oVic, f⟩)).HasInWindows h wCur cCur f := by
            cases huse : useAlt
            · exact Or.inl ⟨oVic, by simp [iVic, wVic, cVic, huse]⟩
            · exact Or.inr ⟨oVic, by simp [iVic, wVic, cVic, wAlt, huse]⟩
          exact ⟨hvp', hf_in, hpres, hcnt⟩
        | some evicted =>
          change (match T.slots iVic with
            | none => some (T.setSlot iVic (some ⟨cVic, oVic, f⟩))
            | some evicted =>
              if hvalid : evicted.offset.val ≤ iVic.val ∧ iVic.val - evicted.offset.val < W then
                evictLoop h pick steps (T.setSlot iVic (some ⟨cVic, oVic, f⟩))
                  (currentWindow hvalid) evicted.choice evicted.fp
              else none) = some T' at heq
          rw [hslot] at heq
          dsimp only at heq
          have hvalid : evicted.offset.val ≤ iVic.val ∧ iVic.val - evicted.offset.val < W :=
            (T.validPlacement_iff.mp hvp) iVic evicted hslot
          simp only [hvalid] at heq
          let T₁ := T.setSlot iVic (some ⟨cVic, oVic, f⟩)
          have hvp₁ : T₁.ValidPlacement := validPlacement_setSlot_windowSlot hvp wVic cVic oVic f
          have ih := evictLoop_preserves h pick steps T₁ T' (currentWindow hvalid)
            evicted.choice evicted.fp hvp₁ heq
          rcases ih with ⟨hvp', hev_in, hpres, hcnt⟩
          have hf_in_T₁ : T₁.HasInWindows h wCur cCur f := by
            cases huse : useAlt
            · exact Or.inl ⟨oVic, by simp [T₁, iVic, wVic, cVic, huse]⟩
            · exact Or.inr ⟨oVic, by simp [T₁, iVic, wVic, cVic, wAlt, huse]⟩
          refine ⟨hvp', hpres wCur cCur f hf_in_T₁, ?_, ?_⟩
          · intro w' c' f' hpair
            have hstep : ∀ (w0 : Fin W) (c0 : Bool) (f0 : F),
                (∃ o0, T.slots (windowSlot w0 o0) = some ⟨c0, o0, f0⟩) →
                T'.HasInWindows h w0 c0 f0 := by
              rintro w0 c0 f0 ⟨o0, ho0⟩
              by_cases hsame : windowSlot w0 o0 = iVic
              · rw [hsame, hslot] at ho0
                injection ho0 with hev_eq
                have hc_eq : c0 = evicted.choice := by
                  have := congrArg WindowEntry.choice hev_eq.symm; simpa using this
                have ho_eq : o0 = evicted.offset := by
                  have := congrArg WindowEntry.offset hev_eq.symm; simpa using this
                have hf_eq : f0 = evicted.fp := by
                  have := congrArg WindowEntry.fp hev_eq.symm; simpa using this
                have hw_eq : w0 = currentWindow hvalid := by
                  apply Fin.ext
                  have hv := congrArg Fin.val hsame
                  simp only [windowSlot_val, currentWindow_val] at hv ⊢
                  rw [← ho_eq]
                  omega
                rw [hw_eq, hc_eq, hf_eq]
                exact hev_in
              · have hT₁ : T₁.HasInWindows h w0 c0 f0 :=
                  Or.inl ⟨o0, by simp only [T₁]; rw [T.setSlot_of_ne hsame]; exact ho0⟩
                exact hpres w0 c0 f0 hT₁
            rcases hpair with h1 | h2
            · exact hstep _ _ _ h1
            · have hflip := (hstep _ _ _ h2).flip
              simpa [h.altWindow_involution] using hflip
          · rw [hcnt, T.occupiedCount_setSlot_of_some hslot _]

/-- Zero false negatives for bounded-walk insertion in a linear $(2, l)$ windowed Cuckoo filter: if
`insertWalk` succeeds from a validly placed table, `ValidPlacement` is preserved, the inserted key
queries `true`, every previously positive query remains `true`, and `occupiedCount` increases by
`1` (`main.tex:132`, `main.tex:430-436`). -/
theorem insertWalk_no_false_negatives {U F : Type*} {W l : ℕ} [DecidableEq F]
    {h : WindowedHashScheme U W F} {pick : ℕ → Bool × Fin l} {maxSteps : ℕ}
    {T T' : WindowedTable W l F} {x : U}
    (hvp : T.ValidPlacement)
    (hins : T.insertWalk h pick maxSteps x = some T') :
    T'.ValidPlacement ∧
      T'.query h x = true ∧
      (∀ y, T.query h y = true → T'.query h y = true) ∧
      T'.occupiedCount = T.occupiedCount + 1 := by
  rw [insertWalk_eq] at hins
  have hplace_empty : ∀ (w0 : Fin W) (c0 : Bool) (o0 : Fin l),
      T.slots (windowSlot w0 o0) = none →
      (T.setSlot (windowSlot w0 o0) (some ⟨c0, o0, h.fp x⟩)).ValidPlacement ∧
      (∀ y, T.query h y = true →
        (T.setSlot (windowSlot w0 o0) (some ⟨c0, o0, h.fp x⟩)).query h y = true) ∧
      (T.setSlot (windowSlot w0 o0) (some ⟨c0, o0, h.fp x⟩)).occupiedCount =
        T.occupiedCount + 1 := by
    intro w0 c0 o0 hempty
    refine ⟨validPlacement_setSlot_windowSlot hvp w0 c0 o0 (h.fp x), ?_,
      T.occupiedCount_setSlot_of_none hempty _⟩
    intro y hy
    rw [query_eq_true_iff] at hy ⊢
    have hkeep : ∀ (wa : Fin W) (ca : Bool),
        (∃ oa, T.slots (windowSlot wa oa) = some ⟨ca, oa, h.fp y⟩) →
        ∃ oa, (T.setSlot (windowSlot w0 o0) (some ⟨c0, o0, h.fp x⟩)).slots (windowSlot wa oa) =
          some ⟨ca, oa, h.fp y⟩ := by
      rintro wa ca ⟨oa, hoa⟩
      have hne : windowSlot wa oa ≠ windowSlot w0 o0 := by
        intro hsame
        rw [hsame, hempty] at hoa
        cases hoa
      exact ⟨oa, by rw [T.setSlot_of_ne hne]; exact hoa⟩
    exact hy.elim (fun ha ↦ Or.inl (hkeep _ _ ha)) (fun hb ↦ Or.inr (hkeep _ _ hb))
  cases h1 : T.findEmptyInWindow (h.window₁ x) with
  | some o =>
    rw [h1] at hins
    injection hins with hT'
    subst hT'
    have ⟨hvp', hpres, hcnt⟩ := hplace_empty (h.window₁ x) false o (findEmptyInWindow_eq_some h1)
    refine ⟨hvp', ?_, hpres, hcnt⟩
    rw [query_eq_true_iff]
    exact Or.inl ⟨o, by simp⟩
  | none =>
    rw [h1] at hins
    cases h2 : T.findEmptyInWindow (h.window₂ x) with
    | some o =>
      rw [h2] at hins
      injection hins with hT'
      subst hT'
      have ⟨hvp', hpres, hcnt⟩ := hplace_empty (h.window₂ x) true o (findEmptyInWindow_eq_some h2)
      refine ⟨hvp', ?_, hpres, hcnt⟩
      rw [query_eq_true_iff]
      exact Or.inr ⟨o, by simp⟩
    | none =>
      rw [h2] at hins
      have ⟨hvp', hx_in, hpres, hcnt⟩ :=
        evictLoop_preserves h pick maxSteps T T' (h.window₁ x) false (h.fp x) hvp hins
      refine ⟨hvp', ?_, ?_, hcnt⟩
      · exact (T'.query_eq_true_iff_hasInWindows h x).mpr hx_in
      · intro y hy
        rw [query_eq_true_iff_hasInWindows] at hy ⊢
        exact hpres _ _ _ hy

/-- Zero false negatives for `lookupAndInsert` (`main.tex:633`, `main.tex:699-700`): preserves
`ValidPlacement`, guarantees `T'.query h x = true` and monotonicity of positive queries, and leaves
`occupiedCount` unchanged when `x` already produced a hit (explaining why lookup-and-insert yields
lower empirical loads for small `k`). -/
theorem lookupAndInsert_no_false_negatives {U F : Type*} {W l : ℕ} [DecidableEq F]
    {h : WindowedHashScheme U W F} {pick : ℕ → Bool × Fin l} {maxSteps : ℕ}
    {T T' : WindowedTable W l F} {x : U}
    (hvp : T.ValidPlacement)
    (hins : T.lookupAndInsert h pick maxSteps x = some T') :
    T'.ValidPlacement ∧
      T'.query h x = true ∧
      (∀ y, T.query h y = true → T'.query h y = true) ∧
      (if T.query h x then T'.occupiedCount = T.occupiedCount
       else T'.occupiedCount = T.occupiedCount + 1) := by
  rw [lookupAndInsert_eq] at hins
  by_cases hq : T.query h x = true
  · simp only [hq, ↓reduceIte, Option.some.injEq] at hins
    subst hins
    exact ⟨hvp, hq, fun _ hy ↦ hy, by simp [hq]⟩
  · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hins
    have ⟨hvp', hx', hpres, hcnt⟩ := insertWalk_no_false_negatives hvp hins
    exact ⟨hvp', hx', hpres, by simp [hq, hcnt]⟩

/-- Sequential batch insertion of a list of keys into a linear windowed Cuckoo filter. -/
def insertList {U F : Type*} {W l : ℕ} (h : WindowedHashScheme U W F)
    (pick : ℕ → Bool × Fin l) (maxSteps : ℕ) :
    WindowedTable W l F → List U → Option (WindowedTable W l F)
  | T, [] => some T
  | T, x :: xs =>
    match T.insertWalk h pick maxSteps x with
    | none => none
    | some T₁ => insertList h pick maxSteps T₁ xs

/-- Batch zero-false-negative theorem for linear windowed Cuckoo filters: if inserting a list `xs`
succeeds from a validly placed table, every key in `xs` queries `true`, `ValidPlacement` holds,
and `occupiedCount` increases by `xs.length`. -/
theorem insertList_no_false_negatives {U F : Type*} {W l : ℕ} [DecidableEq F]
    {h : WindowedHashScheme U W F} {pick : ℕ → Bool × Fin l} {maxSteps : ℕ} :
    ∀ (xs : List U) (T T' : WindowedTable W l F),
      T.ValidPlacement →
      insertList h pick maxSteps T xs = some T' →
      T'.ValidPlacement ∧
      (∀ x ∈ xs, T'.query h x = true) ∧
      (∀ y, T.query h y = true → T'.query h y = true) ∧
      T'.occupiedCount = T.occupiedCount + xs.length
  | [], T, T', hvp, heq => by
    simp only [insertList, Option.some.injEq] at heq
    subst heq
    exact ⟨hvp, (fun _ hx ↦ nomatch hx), fun _ hy ↦ hy, by simp⟩
  | x :: xs, T, T', hvp, heq => by
    simp only [insertList] at heq
    cases hstep : T.insertWalk h pick maxSteps x with
    | none => simp [hstep] at heq
    | some T₁ =>
      simp only [hstep] at heq
      have ⟨hvp₁, hx₁, hpres₁, hcnt₁⟩ := insertWalk_no_false_negatives hvp hstep
      have ⟨hvp', hxs, hpres₂, hcnt₂⟩ := insertList_no_false_negatives xs T₁ T' hvp₁ heq
      refine ⟨hvp', ?_, fun y hy ↦ hpres₂ y (hpres₁ y hy), by simp [hcnt₂, hcnt₁]; omega⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hmem
      · exact hpres₂ z hx₁
      · exact hxs z hmem

end WindowedTable

/-! ### Core Uniform-Query Counting & Bijection Lemmas -/

private theorem card_filter_bijective_alt {N : ℕ} {F : Type*} [Fintype F]
    (alt : F → Fin N → Fin N) (halt : ∀ f : F, Function.Bijective (alt f))
    (P : Fin N → F → Prop) [DecidablePred fun p : Fin N × F ↦ P p.1 p.2]
    [DecidablePred fun p : Fin N × F ↦ P (alt p.2 p.1) p.2] :
    (Finset.univ.filter fun p : Fin N × F ↦ P (alt p.2 p.1) p.2).card =
      (Finset.univ.filter fun p : Fin N × F ↦ P p.1 p.2).card := by
  refine Finset.card_bij (fun p _ ↦ (alt p.2 p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ heq
    rcases p₁ with ⟨w₁, f₁⟩
    rcases p₂ with ⟨w₂, f₂⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hw, rfl⟩
    have hw' : w₁ = w₂ := (halt f₁).1 hw
    exact Prod.ext hw' rfl
  · intro q hq
    rcases q with ⟨w, f⟩
    rcases (halt f).2 w with ⟨w₀, hw₀⟩
    refine ⟨(w₀, f), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      simpa [hw₀] using hq
    · simp [hw₀]

private theorem card_filter_bijective_shift {W : ℕ} {F : Type*} [Fintype F]
    (offset : F → ℕ) (P : Fin W → F → Prop) [DecidablePred fun p : Fin W × F ↦ P p.1 p.2]
    [DecidablePred fun p : Fin W × F ↦ P (addMod p.1 (offset p.2)) p.2] :
    (Finset.univ.filter fun p : Fin W × F ↦ P (addMod p.1 (offset p.2)) p.2).card =
      (Finset.univ.filter fun p : Fin W × F ↦ P p.1 p.2).card :=
  card_filter_bijective_alt (fun f w ↦ addMod w (offset f))
    (fun f ↦ addMod_bijective (offset f)) P

private theorem card_filter_single_match_le {W : ℕ} {ι F α : Type*} [Fintype ι] [Fintype F]
    [DecidableEq α] [DecidableEq F]
    (slot : Fin W → ι) (hslot_inj : Function.Injective slot)
    (read : ι → Option (α × F)) (tag : α) :
    (Finset.univ.filter fun p : Fin W × F ↦ read (slot p.1) = some (tag, p.2)).card ≤
      (Finset.univ.filter fun i : ι ↦
        (match read i with | some v => v.1 == tag | none => false) = true).card := by
  refine Finset.card_le_card_of_injOn (fun p ↦ slot p.1) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simp [hp]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hw : p₁.1 = p₂.1 := hslot_inj heq
    have hread : some (tag, p₁.2) = some (tag, p₂.2) := by
      rw [← hp₁, hw, hp₂]
    injection hread with hpair
    have hf : p₁.2 = p₂.2 := congrArg (fun x : α × F ↦ x.2) hpair
    exact Prod.ext hw hf

private theorem card_filter_exists_le_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [DecidablePred fun a ↦ ∃ b, P a b]
    [∀ b, DecidablePred fun a ↦ P a b] :
    (Finset.univ.filter fun a : α ↦ ∃ b : β, P a b).card ≤
      ∑ b : β, (Finset.univ.filter fun a : α ↦ P a b).card := by
  classical
  have hsub : (Finset.univ.filter fun a : α ↦ ∃ b : β, P a b) ⊆
      Finset.univ.biUnion (fun b : β ↦ Finset.univ.filter fun a : α ↦ P a b) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨b, hb⟩
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by simp [hb]⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private theorem card_filter_or_le {α : Type*} [Fintype α] (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (Finset.univ.filter fun a : α ↦ P a ∨ Q a).card ≤
      (Finset.univ.filter P).card + (Finset.univ.filter Q).card := by
  classical
  have hsub : (Finset.univ.filter fun a : α ↦ P a ∨ Q a) ⊆
      (Finset.univ.filter P) ∪ (Finset.univ.filter Q) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact Finset.mem_union.mpr (ha.imp (fun hP ↦ by simp [hP]) (fun hQ ↦ by simp [hQ]))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem uniform_fin_prod_event_le {N : ℕ} {F : Type*} [Fintype F] [Nonempty F] [NeZero N]
    (P : Fin N × F → Prop) [DecidablePred P] {bound : ℝ}
    (hcard : ((Finset.univ.filter P).card : ℝ) ≤ bound) :
    ((uniformOfFintype (Fin N × F)).toOuterMeasure { p | P p }).toReal ≤
      bound / ((N : ℝ) * (Fintype.card F : ℝ)) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hden : (0 : ℝ) < (N : ℝ) * (Fintype.card F : ℝ) := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hF : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hcast : ((Finset.univ.filter fun p : Fin N × F ↦ p ∈ { p | P p }).card : ℝ) ≤ bound := by
    simpa [Set.mem_ofPred_eq] using hcard
  exact div_le_div_of_nonneg_right hcast (le_of_lt hden)

/-! ### Standard Bucketed Cuckoo Filter FPR Bound (§2.2) -/

/-- General FPR upper bound for a standard $(2, l)$ bucketed Cuckoo filter without choice bits
under any fingerprint-indexed family of bijections `alt : F → Fin B → Fin B` (`main.tex:319-320`,
`main.tex:325-329`): for any deterministic table `T`, under uniform `(b₁, f)` the false positive
probability is at most `2 * T.occupiedCount / (B * |F|)`. -/
theorem standardBucketTable_fpr_le_of_bijective {B l : ℕ} {F : Type*}
    [Fintype F] [Nonempty F] [DecidableEq F] [NeZero B]
    (T : StandardBucketTable B l F) (alt : F → Fin B → Fin B)
    (halt : ∀ f : F, Function.Bijective (alt f)) :
    ((uniformOfFintype (Fin B × F)).toOuterMeasure
      { p | T.query p.1 (alt p.2 p.1) p.2 = true }).toReal ≤
      2 * (T.occupiedCount : ℝ) / ((B : ℝ) * (Fintype.card F : ℝ)) := by
  classical
  refine uniform_fin_prod_event_le
    (fun p : Fin B × F ↦ T.query p.1 (alt p.2 p.1) p.2 = true) ?_
  have hcard :
      (Finset.univ.filter fun p : Fin B × F ↦
        T.query p.1 (alt p.2 p.1) p.2 = true).card ≤ 2 * T.occupiedCount := by
    have heq :
        (Finset.univ.filter fun p : Fin B × F ↦
          T.query p.1 (alt p.2 p.1) p.2 = true) =
        (Finset.univ.filter fun p : Fin B × F ↦
          (∃ j : Fin l, T.slots p.1 j = some p.2) ∨
          (∃ j : Fin l, T.slots (alt p.2 p.1) j = some p.2)) := by
      ext p
      simp [StandardBucketTable.query_eq_true_iff]
    rw [heq]
    have hor := card_filter_or_le
      (fun p : Fin B × F ↦ ∃ j : Fin l, T.slots p.1 j = some p.2)
      (fun p : Fin B × F ↦ ∃ j : Fin l, T.slots (alt p.2 p.1) j = some p.2)
    have hshift := card_filter_bijective_alt alt halt
      (fun (b : Fin B) (f : F) ↦ ∃ j : Fin l, T.slots b j = some f)
    have hsingle :
        (Finset.univ.filter fun p : Fin B × F ↦ ∃ j : Fin l, T.slots p.1 j = some p.2).card ≤
          T.occupiedCount := by
      calc (Finset.univ.filter fun p : Fin B × F ↦ ∃ j : Fin l, T.slots p.1 j = some p.2).card
          ≤ ∑ j : Fin l, (Finset.univ.filter fun p : Fin B × F ↦ T.slots p.1 j = some p.2).card :=
            card_filter_exists_le_sum _
        _ ≤ ∑ j : Fin l, (Finset.univ.filter fun b : Fin B ↦ (T.slots b j).isSome).card := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hle := card_filter_single_match_le (id : Fin B → Fin B) Function.injective_id
              (fun b ↦ (T.slots b j).map (fun f ↦ ((), f))) ()
            refine le_trans ?_ (le_trans hle ?_)
            · apply le_of_eq
              congr 1
              ext ⟨b, f⟩
              cases h : T.slots b j <;> simp [h]
            · apply le_of_eq
              congr 1
              ext b
              cases h : T.slots b j <;> simp [h]
        _ = T.occupiedCount := T.occupiedCount_eq_sum.symm
    omega
  exact_mod_cast hcard

/-- Exact FPR upper bound for a standard $(2, l)$ XOR-addressed bucketed Cuckoo filter without
choice bits (`main.tex:319-320`, `main.tex:325-329`): on `B = 2^β` buckets with second bucket
`b₂ = b₁ ⊕ h(f)`, for any deterministic table `T` and hash `h : F → Fin (2^β)`, under uniform
`(b₁, f)` the false positive probability is at most `2 * T.occupiedCount / (2^β * |F|)`. -/
theorem standardBucketTable_fpr_le {β l : ℕ} {F : Type*}
    [Fintype F] [Nonempty F] [DecidableEq F]
    (T : StandardBucketTable (2 ^ β) l F) (h : F → Fin (2 ^ β)) :
    ((uniformOfFintype (Fin (2 ^ β) × F)).toOuterMeasure
      { p | T.query p.1 (xorAltFin p.1 (h p.2)) p.2 = true }).toReal ≤
      2 * (T.occupiedCount : ℝ) / (((2 ^ β : ℕ) : ℝ) * (Fintype.card F : ℝ)) := by
  have hnz : NeZero (2 ^ β) := ⟨by positivity⟩
  exact standardBucketTable_fpr_le_of_bijective T (fun f b ↦ xorAltFin b (h f))
    (fun f ↦ xorAltFin_bijective (h f))

/-- Standard $(2, 4)$ XOR-addressed bucketed Cuckoo filter on `B = 2^β` buckets (`b₂ = b₁ ⊕ h(f)`)
with `(k + 3)`-bit fingerprints has FPR at most `8 * 2^{-(k + 3)} = 2^{-k}`
(`main.tex:319-320`, `main.tex:325-329`). -/
theorem standardBucket_2_4_fpr_le {β k : ℕ}
    (T : StandardBucketTable (2 ^ β) 4 (Fin (2 ^ (k + 3))))
    (h : Fin (2 ^ (k + 3)) → Fin (2 ^ β)) :
    ((uniformOfFintype (Fin (2 ^ β) × Fin (2 ^ (k + 3)))).toOuterMeasure
      { p | T.query p.1 (xorAltFin p.1 (h p.2)) p.2 = true }).toReal ≤
      1 / (2 : ℝ) ^ k := by
  have h1 := standardBucketTable_fpr_le T h
  have hocc : (T.occupiedCount : ℝ) ≤ ((2 ^ β : ℕ) : ℝ) * 4 := by
    exact_mod_cast T.occupiedCount_le
  have hB : (0 : ℝ) < ((2 ^ β : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc ((uniformOfFintype (Fin (2 ^ β) × Fin (2 ^ (k + 3)))).toOuterMeasure
        { p | T.query p.1 (xorAltFin p.1 (h p.2)) p.2 = true }).toReal
      ≤ 2 * (T.occupiedCount : ℝ) /
          (((2 ^ β : ℕ) : ℝ) * (Fintype.card (Fin (2 ^ (k + 3))) : ℝ)) := h1
    _ ≤ 2 * (((2 ^ β : ℕ) : ℝ) * 4) / (((2 ^ β : ℕ) : ℝ) * ((2 ^ (k + 3) : ℕ) : ℝ)) := by
        simp only [Fintype.card_fin]
        gcongr
    _ = 1 / (2 : ℝ) ^ k := by
        push_cast
        have hpow3 : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ k * 8 := by ring
        rw [hpow3]
        field_simp [hB.ne', hpow.ne']
        ring

/-! ### Asymmetric Bucketed Cuckoo Filter: Choice-Bit Distribution Independence (§3.1) -/

private theorem bucketedTable_side_card_le {B l : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (T : BucketedTable B l F) (c : Bool) :
    (Finset.univ.filter fun p : Fin B × F ↦ ∃ j : Fin l, T.slots p.1 j = some ⟨c, p.2⟩).card ≤
      T.choiceCount c := by
  calc (Finset.univ.filter fun p : Fin B × F ↦ ∃ j : Fin l, T.slots p.1 j = some ⟨c, p.2⟩).card
      ≤ ∑ j : Fin l,
          (Finset.univ.filter fun p : Fin B × F ↦ T.slots p.1 j = some ⟨c, p.2⟩).card :=
        card_filter_exists_le_sum _
    _ ≤ ∑ j : Fin l, (Finset.univ.filter fun b : Fin B ↦
          (match T.slots b j with | some e => e.choice == c | none => false) = true).card := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle := card_filter_single_match_le (id : Fin B → Fin B) Function.injective_id
          (fun b ↦ (T.slots b j).map (fun e ↦ (e.choice, e.fp))) c
        refine le_trans ?_ (le_trans hle ?_)
        · apply le_of_eq
          congr 1
          ext ⟨b, f⟩
          cases h : T.slots b j with
          | none => simp [h]
          | some e =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq, h, Option.map_some,
              Option.some.injEq, Prod.mk.injEq]
            constructor
            · intro heq; exact ⟨congrArg BucketEntry.choice heq, congrArg BucketEntry.fp heq⟩
            · rintro ⟨hc, hf⟩; exact BucketEntry.ext hc hf
        · apply le_of_eq
          congr 1
          ext b
          cases h : T.slots b j <;> simp [h]
    _ = T.choiceCount c := (T.choiceCount_eq_sum c).symm

/-- First-bucket false positive bound for an asymmetric bucketed Cuckoo filter: bounded by
`T.choiceCount false / (B * |F|) = l * p₀ / |F|` where `p₀ = choiceCount false / (B * l)` is the
fraction of slots with choice bit `0` (`main.tex:387-388`). -/
theorem bucketedTable_fpr_first_le {B l : ℕ} {F : Type*} [Fintype F] [Nonempty F]
    [NeZero B] (T : BucketedTable B l F) :
    ((uniformOfFintype (Fin B × F)).toOuterMeasure
      { p | ∃ j : Fin l, T.slots p.1 j = some ⟨false, p.2⟩ }).toReal ≤
      (T.choiceCount false : ℝ) / ((B : ℝ) * (Fintype.card F : ℝ)) := by
  classical
  refine uniform_fin_prod_event_le
    (fun p : Fin B × F ↦ ∃ j : Fin l, T.slots p.1 j = some ⟨false, p.2⟩) ?_
  exact_mod_cast bucketedTable_side_card_le T false

/-- Second-bucket false positive bound for an asymmetric bucketed Cuckoo filter: bounded by
`T.choiceCount true / (B * |F|) = l * p₁ / |F|` where `p₁ = choiceCount true / (B * l)` is the
fraction of slots with choice bit `1` (`main.tex:387-388`). -/
theorem bucketedTable_fpr_second_le {B l : ℕ} {F : Type*} [Fintype F] [Nonempty F]
    [NeZero B] (T : BucketedTable B l F) (offset : F → ℕ) :
    ((uniformOfFintype (Fin B × F)).toOuterMeasure
      { p | ∃ j : Fin l, T.slots (addMod p.1 (offset p.2)) j = some ⟨true, p.2⟩ }).toReal ≤
      (T.choiceCount true : ℝ) / ((B : ℝ) * (Fintype.card F : ℝ)) := by
  classical
  refine uniform_fin_prod_event_le
    (fun p : Fin B × F ↦ ∃ j : Fin l, T.slots (addMod p.1 (offset p.2)) j = some ⟨true, p.2⟩) ?_
  have hshift := card_filter_bijective_shift offset
    (fun (b : Fin B) (f : F) ↦ ∃ j : Fin l, T.slots b j = some ⟨true, f⟩)
  rw [hshift]
  exact_mod_cast bucketedTable_side_card_le T true

/-- Choice-bit distribution-independent FPR bound for an asymmetric $(2, l)$ bucketed Cuckoo filter:
for ANY deterministic table `T` (regardless of the balance between choice bit `0` and `1`),
`Pr[FP] ≤ T.occupiedCount / (B * |F|)` (`main.tex:386-390`). -/
theorem bucketedTable_fpr_le {B l : ℕ} {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F]
    [NeZero B] (T : BucketedTable B l F) (offset : F → ℕ) :
    ((uniformOfFintype (Fin B × F)).toOuterMeasure
      { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal ≤
      (T.occupiedCount : ℝ) / ((B : ℝ) * (Fintype.card F : ℝ)) := by
  classical
  refine uniform_fin_prod_event_le
    (fun p : Fin B × F ↦ T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true) ?_
  have hcard :
      (Finset.univ.filter fun p : Fin B × F ↦
        T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true).card ≤ T.occupiedCount := by
    have heq :
        (Finset.univ.filter fun p : Fin B × F ↦
          T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true) =
        (Finset.univ.filter fun p : Fin B × F ↦
          (∃ j : Fin l, T.slots p.1 j = some ⟨false, p.2⟩) ∨
          (∃ j : Fin l, T.slots (addMod p.1 (offset p.2)) j = some ⟨true, p.2⟩)) := by
      ext p
      simp [BucketedTable.queryRaw_eq_true_iff]
    rw [heq]
    have hor := card_filter_or_le
      (fun p : Fin B × F ↦ ∃ j : Fin l, T.slots p.1 j = some ⟨false, p.2⟩)
      (fun p : Fin B × F ↦ ∃ j : Fin l, T.slots (addMod p.1 (offset p.2)) j = some ⟨true, p.2⟩)
    have hshift := card_filter_bijective_shift offset
      (fun (b : Fin B) (f : F) ↦ ∃ j : Fin l, T.slots b j = some ⟨true, f⟩)
    have h0 := bucketedTable_side_card_le T false
    have h1 := bucketedTable_side_card_le T true
    have hsum := T.choiceCount_false_add_true
    omega
  exact_mod_cast hcard

/-- Corollary (`main.tex:387-390`): an asymmetric $(2, 4)$ bucketed Cuckoo filter with
`q = k + 2`-bit fingerprints plus 1 choice bit achieves FPR at most `r * 2^{-k} ≤ 2^{-k}`,
independent of the choice-bit distribution. -/
theorem bucketed_2_4_fpr_le {B k : ℕ} [NeZero B]
    (T : BucketedTable B 4 (Fin (2 ^ (k + 2)))) (offset : Fin (2 ^ (k + 2)) → ℕ) :
    ((uniformOfFintype (Fin B × Fin (2 ^ (k + 2)))).toOuterMeasure
      { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal ≤
      ((T.occupiedCount : ℝ) / ((B : ℝ) * 4)) * (1 / (2 : ℝ) ^ k) ∧
    ((T.occupiedCount : ℝ) / ((B : ℝ) * 4)) * (1 / (2 : ℝ) ^ k) ≤ 1 / (2 : ℝ) ^ k := by
  have h1 := bucketedTable_fpr_le T offset
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hocc : (T.occupiedCount : ℝ) ≤ (B : ℝ) * 4 := by
    exact_mod_cast T.occupiedCount_le
  constructor
  · calc ((uniformOfFintype (Fin B × Fin (2 ^ (k + 2)))).toOuterMeasure
          { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal
        ≤ (T.occupiedCount : ℝ) / ((B : ℝ) * (Fintype.card (Fin (2 ^ (k + 2))) : ℝ)) := h1
      _ = ((T.occupiedCount : ℝ) / ((B : ℝ) * 4)) * (1 / (2 : ℝ) ^ k) := by
          simp only [Fintype.card_fin]
          push_cast
          have hpow2 : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ k * 4 := by ring
          rw [hpow2]
          field_simp [hB.ne', hpow.ne']
  · have hload : (T.occupiedCount : ℝ) / ((B : ℝ) * 4) ≤ 1 :=
      (div_le_one (by positivity)).mpr hocc
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hpow.le]

/-! ### Overlapping-Window Cuckoo Filter: Choice- & Offset-Bit Independence (§3.2, §4.2) -/

private theorem cyclicWindowed_side_card_le {W l : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (T : CyclicWindowedTable W l F) (c : Bool) :
    (Finset.univ.filter fun p : Fin W × F ↦
      ∃ o : Fin l, T.slots (cyclicSlot p.1 o) = some ⟨c, o, p.2⟩).card ≤
      ∑ o : Fin l, T.choiceOffsetCount c o := by
  calc (Finset.univ.filter fun p : Fin W × F ↦
        ∃ o : Fin l, T.slots (cyclicSlot p.1 o) = some ⟨c, o, p.2⟩).card
      ≤ ∑ o : Fin l,
          (Finset.univ.filter fun p : Fin W × F ↦
            T.slots (cyclicSlot p.1 o) = some ⟨c, o, p.2⟩).card :=
        card_filter_exists_le_sum _
    _ ≤ ∑ o : Fin l, T.choiceOffsetCount c o := by
        refine Finset.sum_le_sum fun o _ ↦ ?_
        have hinj : Function.Injective (fun w : Fin W ↦ cyclicSlot w o) :=
          (addMod_bijective o.val).1
        have hle := card_filter_single_match_le (fun w : Fin W ↦ cyclicSlot w o) hinj
          (fun i ↦ (T.slots i).map (fun e ↦ ((e.choice, e.offset), e.fp))) (c, o)
        rw [T.choiceOffsetCount_eq_card_map c o]
        refine le_trans ?_ (by convert hle using 2; ext i; cases h : T.slots i <;> simp [h])
        apply le_of_eq
        congr 1
        ext ⟨w, f⟩
        cases h : T.slots (cyclicSlot w o) with
        | none => simp [h]
        | some e =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, Option.map_some,
            Option.some.injEq, Prod.mk.injEq]
          constructor
          · intro heq
            exact ⟨⟨congrArg WindowEntry.choice heq, congrArg WindowEntry.offset heq⟩,
              congrArg WindowEntry.fp heq⟩
          · rintro ⟨⟨hc, ho⟩, hf⟩
            exact WindowEntry.ext hc ho hf

/-- Exact choice- and offset-bit distribution-independent FPR bound for a cyclic $(2, l)$ windowed
Cuckoo filter: `Pr[FP] ≤ T.occupiedCount / (W * |F|)` for ANY window size `l`, ANY table contents,
and ANY offset function `offset` (`main.tex:419`, `main.tex:426-429`, `main.tex:436-438`). -/
theorem cyclicWindowedTable_fpr_le {W l : ℕ} {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F]
    [NeZero W] (T : CyclicWindowedTable W l F) (offset : F → ℕ) :
    ((uniformOfFintype (Fin W × F)).toOuterMeasure
      { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal ≤
      (T.occupiedCount : ℝ) / ((W : ℝ) * (Fintype.card F : ℝ)) := by
  classical
  refine uniform_fin_prod_event_le
    (fun p : Fin W × F ↦ T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true) ?_
  have hcard :
      (Finset.univ.filter fun p : Fin W × F ↦
        T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true).card ≤ T.occupiedCount := by
    have heq :
        (Finset.univ.filter fun p : Fin W × F ↦
          T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true) =
        (Finset.univ.filter fun p : Fin W × F ↦
          (∃ o : Fin l, T.slots (cyclicSlot p.1 o) = some ⟨false, o, p.2⟩) ∨
          (∃ o : Fin l, T.slots (cyclicSlot (addMod p.1 (offset p.2)) o) = some ⟨true, o, p.2⟩)) :=
      by ext p; simp [CyclicWindowedTable.queryRaw_eq_true_iff]
    rw [heq]
    have hor := card_filter_or_le
      (fun p : Fin W × F ↦ ∃ o : Fin l, T.slots (cyclicSlot p.1 o) = some ⟨false, o, p.2⟩)
      (fun p : Fin W × F ↦
        ∃ o : Fin l, T.slots (cyclicSlot (addMod p.1 (offset p.2)) o) = some ⟨true, o, p.2⟩)
    have hshift := card_filter_bijective_shift offset
      (fun (w : Fin W) (f : F) ↦ ∃ o : Fin l, T.slots (cyclicSlot w o) = some ⟨true, o, f⟩)
    have h0 := cyclicWindowed_side_card_le T false
    have h1 := cyclicWindowed_side_card_le T true
    have hsum :
        (∑ o : Fin l, T.choiceOffsetCount false o) + (∑ o : Fin l, T.choiceOffsetCount true o) =
          T.occupiedCount := by
      rw [← T.sum_choiceOffsetCount, Fintype.sum_prod_type]
      simp [add_comm]
    omega
  exact_mod_cast hcard

/-- Cyclic $(2, l)$ windowed Cuckoo filter with `k`-bit fingerprints achieves FPR at most
`r * 2^{-k} ≤ 2^{-k}`, where `r = T.occupiedCount / W` is the load (`main.tex:426-429`,
`main.tex:438`, `main.tex:706-707`). -/
theorem cyclicWindowed_fpr_le_pow_two {W l k : ℕ} [NeZero W]
    (T : CyclicWindowedTable W l (Fin (2 ^ k))) (offset : Fin (2 ^ k) → ℕ) :
    ((uniformOfFintype (Fin W × Fin (2 ^ k))).toOuterMeasure
      { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal ≤
      ((T.occupiedCount : ℝ) / (W : ℝ)) * (1 / (2 : ℝ) ^ k) ∧
    ((T.occupiedCount : ℝ) / (W : ℝ)) * (1 / (2 : ℝ) ^ k) ≤ 1 / (2 : ℝ) ^ k := by
  have h1 := cyclicWindowedTable_fpr_le T offset
  have hW : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hocc : (T.occupiedCount : ℝ) ≤ (W : ℝ) := by exact_mod_cast T.occupiedCount_le
  constructor
  · calc ((uniformOfFintype (Fin W × Fin (2 ^ k))).toOuterMeasure
          { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal
        ≤ (T.occupiedCount : ℝ) / ((W : ℝ) * (Fintype.card (Fin (2 ^ k)) : ℝ)) := h1
      _ = ((T.occupiedCount : ℝ) / (W : ℝ)) * (1 / (2 : ℝ) ^ k) := by
          simp only [Fintype.card_fin]
          push_cast
          field_simp [hW.ne', hpow.ne']
  · have hload : (T.occupiedCount : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hW).mpr hocc
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hpow.le]

/-- Empty-slot-adjusted FPR bound for a cyclic $(2, l)$ windowed Cuckoo filter using `2^k - 1`
nonzero fingerprints (`main.tex:515-518`): `Pr[FP] ≤ r / (2^k - 1) ≤ 1 / (2^k - 1)`. -/
theorem cyclicWindowed_nonzeroFp_fpr_le {W l k : ℕ} [NeZero W] [NeZero (2 ^ k - 1)]
    (T : CyclicWindowedTable W l (Fin (2 ^ k - 1))) (offset : Fin (2 ^ k - 1) → ℕ) :
    ((uniformOfFintype (Fin W × Fin (2 ^ k - 1))).toOuterMeasure
      { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal ≤
      1 / ((2 : ℝ) ^ k - 1) := by
  have hpos_nat : 0 < 2 ^ k - 1 := NeZero.pos (2 ^ k - 1)
  have h1 := cyclicWindowedTable_fpr_le T offset
  have hW : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hocc : (T.occupiedCount : ℝ) ≤ (W : ℝ) := by exact_mod_cast T.occupiedCount_le
  have hsub : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
    rw [← hsub]
    exact Nat.cast_pos.mpr hpos_nat
  calc ((uniformOfFintype (Fin W × Fin (2 ^ k - 1))).toOuterMeasure
        { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal
      ≤ (T.occupiedCount : ℝ) / ((W : ℝ) * (Fintype.card (Fin (2 ^ k - 1)) : ℝ)) := h1
    _ ≤ (W : ℝ) / ((W : ℝ) * ((2 ^ k - 1 : ℕ) : ℝ)) := by
        simp only [Fintype.card_fin]
        gcongr
    _ = 1 / ((2 : ℝ) ^ k - 1) := by
        rw [hsub]
        field_simp [hW.ne', hpos.ne']

private theorem linearWindowed_side_card_le {W l : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (T : WindowedTable W l F) (c : Bool) :
    (Finset.univ.filter fun p : Fin W × F ↦
      ∃ o : Fin l, T.slots (windowSlot p.1 o) = some ⟨c, o, p.2⟩).card ≤
      ∑ o : Fin l, T.choiceOffsetCount c o := by
  calc (Finset.univ.filter fun p : Fin W × F ↦
        ∃ o : Fin l, T.slots (windowSlot p.1 o) = some ⟨c, o, p.2⟩).card
      ≤ ∑ o : Fin l,
          (Finset.univ.filter fun p : Fin W × F ↦
            T.slots (windowSlot p.1 o) = some ⟨c, o, p.2⟩).card :=
        card_filter_exists_le_sum _
    _ ≤ ∑ o : Fin l, T.choiceOffsetCount c o := by
        refine Finset.sum_le_sum fun o _ ↦ ?_
        have hinj : Function.Injective (fun w : Fin W ↦ windowSlot w o) := by
          intro w₁ w₂ heq
          apply Fin.ext
          have hv := congrArg Fin.val heq
          simp only [windowSlot_val] at hv
          omega
        have hle := card_filter_single_match_le (fun w : Fin W ↦ windowSlot w o) hinj
          (fun i ↦ (T.slots i).map (fun e ↦ ((e.choice, e.offset), e.fp))) (c, o)
        rw [T.choiceOffsetCount_eq_card_map c o]
        refine le_trans ?_ (by convert hle using 2; ext i; cases h : T.slots i <;> simp [h])
        apply le_of_eq
        congr 1
        ext ⟨w, f⟩
        cases h : T.slots (windowSlot w o) with
        | none => simp [h]
        | some e =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, Option.map_some,
            Option.some.injEq, Prod.mk.injEq]
          constructor
          · intro heq
            exact ⟨⟨congrArg WindowEntry.choice heq, congrArg WindowEntry.offset heq⟩,
              congrArg WindowEntry.fp heq⟩
          · rintro ⟨⟨hc, ho⟩, hf⟩
            exact WindowEntry.ext hc ho hf

/-- Exact choice- and offset-bit distribution-independent FPR bound for a linear $(2, l)$ windowed
Cuckoo filter (`W` windows, `W + l - 1` slots): `Pr[FP] ≤ T.occupiedCount / (W * |F|)`
(`main.tex:304`, `main.tex:426-429`, `main.tex:436-438`). -/
theorem windowedTable_fpr_le {W l : ℕ} {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F]
    [NeZero W] (T : WindowedTable W l F) (offset : F → ℕ) :
    ((uniformOfFintype (Fin W × F)).toOuterMeasure
      { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal ≤
      (T.occupiedCount : ℝ) / ((W : ℝ) * (Fintype.card F : ℝ)) := by
  classical
  refine uniform_fin_prod_event_le
    (fun p : Fin W × F ↦ T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true) ?_
  have hcard :
      (Finset.univ.filter fun p : Fin W × F ↦
        T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true).card ≤ T.occupiedCount := by
    have heq :
        (Finset.univ.filter fun p : Fin W × F ↦
          T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true) =
        (Finset.univ.filter fun p : Fin W × F ↦
          (∃ o : Fin l, T.slots (windowSlot p.1 o) = some ⟨false, o, p.2⟩) ∨
          (∃ o : Fin l, T.slots (windowSlot (addMod p.1 (offset p.2)) o) = some ⟨true, o, p.2⟩)) :=
      by ext p; simp [WindowedTable.queryRaw_eq_true_iff]
    rw [heq]
    have hor := card_filter_or_le
      (fun p : Fin W × F ↦ ∃ o : Fin l, T.slots (windowSlot p.1 o) = some ⟨false, o, p.2⟩)
      (fun p : Fin W × F ↦
        ∃ o : Fin l, T.slots (windowSlot (addMod p.1 (offset p.2)) o) = some ⟨true, o, p.2⟩)
    have hshift := card_filter_bijective_shift offset
      (fun (w : Fin W) (f : F) ↦ ∃ o : Fin l, T.slots (windowSlot w o) = some ⟨true, o, f⟩)
    have h0 := linearWindowed_side_card_le T false
    have h1 := linearWindowed_side_card_le T true
    have hsum :
        (∑ o : Fin l, T.choiceOffsetCount false o) + (∑ o : Fin l, T.choiceOffsetCount true o) =
          T.occupiedCount := by
      rw [← T.sum_choiceOffsetCount, Fintype.sum_prod_type]
      simp [add_comm]
    omega
  exact_mod_cast hcard

/-- For a linear $(2, l)$ windowed Cuckoo filter with at most `W` occupied slots (`n ≤ W`,
satisfied in practice whenever `r ≤ W / (W + l - 1)`), `k`-bit fingerprints achieve FPR at most
`2^{-k}` (`main.tex:438`). -/
theorem windowedTable_fpr_le_pow_two {W l k : ℕ} [NeZero W]
    (T : WindowedTable W l (Fin (2 ^ k))) (offset : Fin (2 ^ k) → ℕ)
    (hocc : T.occupiedCount ≤ W) :
    ((uniformOfFintype (Fin W × Fin (2 ^ k))).toOuterMeasure
      { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal ≤
      1 / (2 : ℝ) ^ k := by
  have h1 := windowedTable_fpr_le T offset
  have hW : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hocc' : (T.occupiedCount : ℝ) ≤ W := by exact_mod_cast hocc
  calc ((uniformOfFintype (Fin W × Fin (2 ^ k))).toOuterMeasure
        { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal
      ≤ (T.occupiedCount : ℝ) / ((W : ℝ) * (Fintype.card (Fin (2 ^ k)) : ℝ)) := h1
    _ ≤ (W : ℝ) / ((W : ℝ) * ((2 ^ k : ℕ) : ℝ)) := by
        simp only [Fintype.card_fin]
        gcongr
    _ = 1 / (2 : ℝ) ^ k := by
        push_cast
        field_simp [hW.ne', hpow.ne']

/-- Empty-slot-adjusted FPR bound for a linear $(2, l)$ windowed Cuckoo filter using `2^k - 1`
nonzero fingerprints when `T.occupiedCount ≤ W` (`main.tex:515-518`). -/
theorem windowedTable_nonzeroFp_fpr_le {W l k : ℕ} [NeZero W] [NeZero (2 ^ k - 1)]
    (T : WindowedTable W l (Fin (2 ^ k - 1))) (offset : Fin (2 ^ k - 1) → ℕ)
    (hocc : T.occupiedCount ≤ W) :
    ((uniformOfFintype (Fin W × Fin (2 ^ k - 1))).toOuterMeasure
      { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal ≤
      1 / ((2 : ℝ) ^ k - 1) := by
  have hpos_nat : 0 < 2 ^ k - 1 := NeZero.pos (2 ^ k - 1)
  have h1 := windowedTable_fpr_le T offset
  have hW : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
  have hocc' : (T.occupiedCount : ℝ) ≤ W := by exact_mod_cast hocc
  have hsub : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by
    rw [← hsub]
    exact Nat.cast_pos.mpr hpos_nat
  calc ((uniformOfFintype (Fin W × Fin (2 ^ k - 1))).toOuterMeasure
        { p | T.queryRaw p.1 (addMod p.1 (offset p.2)) p.2 = true }).toReal
      ≤ (T.occupiedCount : ℝ) / ((W : ℝ) * (Fintype.card (Fin (2 ^ k - 1)) : ℝ)) := h1
    _ ≤ (W : ℝ) / ((W : ℝ) * ((2 ^ k - 1 : ℕ) : ℝ)) := by
        simp only [Fintype.card_fin]
        gcongr
    _ = 1 / ((2 : ℝ) ^ k - 1) := by
        rw [hsub]
        field_simp [hW.ne', hpos.ne']

/-- Exact ordering of empty-slot-adjusted FPR bounds (`main.tex:515-518`, `main.tex:709-713`):
sacrificing fingerprint `0` raises the bound from `1 / 2^k` least for $(2, 4)$ buckets
(`4 / (2^{k+2} - 1)`), next for $(2, 2)$ buckets (`2 / (2^{k+1} - 1)`), and most for windowed
filters (`1 / (2^k - 1)`), where fingerprints have width only `k`. -/
theorem nonzeroFp_fpr_ordering {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 : ℝ) ^ k < 4 / ((2 : ℝ) ^ (k + 2) - 1) ∧
      4 / ((2 : ℝ) ^ (k + 2) - 1) < 2 / ((2 : ℝ) ^ (k + 1) - 1) ∧
      2 / ((2 : ℝ) ^ (k + 1) - 1) < 1 / ((2 : ℝ) ^ k - 1) := by
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : (2 : ℕ) ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact_mod_cast this
  have hpow0 : (0 : ℝ) < (2 : ℝ) ^ k := by linarith
  have hpow1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
  have hpow2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
  have hd0 : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by linarith
  have hd1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) - 1 := by linarith
  have hd2 : (0 : ℝ) < (2 : ℝ) ^ (k + 2) - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hpow0 hd2]
    linarith
  · rw [div_lt_div_iff₀ hd2 hd1]
    linarith
  · rw [div_lt_div_iff₀ hd1 hd0]
    linarith

end

end Papers.arxiv_2505_05847
