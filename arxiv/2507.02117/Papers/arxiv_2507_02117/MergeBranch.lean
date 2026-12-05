module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Vanderkam, "A Computational Proof of
   the Highest-Scoring Boggle Board", arXiv:2507.02117, https://arxiv.org/abs/2507.02117.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02117.SumChoiceTree
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists

/-!
# Orderly Tree Merging (`merge`) and Branching (`branch`)

This module formalizes Listing 5 (`merge`, `merge_choice`) and Listing 6 (`branch`) from
Dan Vanderkam, *"A Computational Proof of the Highest-Scoring Boggle Board"* (`arXiv:2507.02117`):

- `mergeSum` and `mergeChoice`: deep merging of Sum/Choice trees.
- `forceSum_mergeSum` and `forceChoice_mergeChoice`: `F(merge(T₁, T₂), B) = F(T₁, B) + F(T₂, B)`.
- `upperBoundSum_mergeSum_le` and `upperBoundChoice_mergeChoice_le`:
  `U(merge(T₁, T₂)) ≤ U(T₁) + U(T₂)`.
- `orderlyFrom_mergeSum`: merging preserves `OrderlyFrom order k`.
- `branchOne` and `branch`: forcing the top cell of an orderly tree across allowed letters, with
  `forceSum_branchOne`, `upperBoundSum_branchOne_le`, and `orderlyFrom_branchOne`.
-/

public section

namespace Papers.arxiv_2507_02117

/-! ### Listing 5 (`merge`) and Additive Force / Subadditive Upper-Bound Theorems -/

/-- Deduplicate an association list by key, keeping the first occurrence of each key. -/
@[expose] def dedupKeys {α β : Type*} [DecidableEq α] : List (α × β) → List (α × β)
  | [] => []
  | (k, v) :: rest => (k, v) :: (dedupKeys rest).filter fun p => decide (p.1 ≠ k)

private theorem sizeOf_filter_le {γ : Type*} [SizeOf γ] (p : γ → Bool) (l : List γ) :
    sizeOf (l.filter p) ≤ sizeOf l := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filter_cons]
    split_ifs <;> simp only [List.cons.sizeOf_spec] <;> omega

private theorem sizeOf_dedupKeys_le {α β : Type*} [DecidableEq α] [SizeOf α] [SizeOf β]
    (l : List (α × β)) : sizeOf (dedupKeys l) ≤ sizeOf l := by
  induction l with
  | nil => simp [dedupKeys]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [dedupKeys, List.cons.sizeOf_spec]
    have h := sizeOf_filter_le (fun p : α × β => decide (p.1 ≠ k)) (dedupKeys tl)
    omega

private theorem lookupChild_filter_ne {ι α : Type*} [DecidableEq α] {a k : α} (h : a ≠ k)
    (l : List (α × SumNode ι α)) :
    lookupChild a (l.filter fun p => decide (p.1 ≠ k)) = lookupChild a l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', s⟩
    by_cases hk' : k' = k
    · subst hk'
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, lookupChild_cons, h.symm]
      exact ih
    · simp only [List.filter_cons, decide_eq_true hk', ↓reduceIte, lookupChild_cons]
      by_cases ha : k' = a
      · simp only [ha, ↓reduceIte]
      · simp only [ha, ↓reduceIte]
        exact ih

private theorem lookupChild_dedupKeys {ι α : Type*} [DecidableEq α] (a : α)
    (l : List (α × SumNode ι α)) :
    lookupChild a (dedupKeys l) = lookupChild a l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, s⟩
    by_cases h : k = a
    · subst h; simp [dedupKeys, lookupChild_cons]
    · simp only [dedupKeys, lookupChild_cons, h, ↓reduceIte]
      rw [lookupChild_filter_ne (Ne.symm h), ih]

private theorem nodup_map_fst_dedupKeys {α β : Type*} [DecidableEq α] (l : List (α × β)) :
    ((dedupKeys l).map Prod.fst).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [dedupKeys, List.map_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
      rw [List.mem_filter, decide_eq_true_eq] at hp
      exact hp.2 rfl
    · exact ih.sublist ((List.filter_sublist).map Prod.fst)

private theorem mem_dedupKeys_subset {α β : Type*} [DecidableEq α] {l : List (α × β)}
    {p : α × β} (h : p ∈ dedupKeys l) : p ∈ l := by
  induction l with
  | nil => simp [dedupKeys] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [dedupKeys, List.mem_cons, List.mem_filter] at h
    rcases h with rfl | ⟨hm, _⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hm)

private theorem upperBoundLetterList_dedupKeys_le {ι α : Type*} [DecidableEq α]
    (l : List (α × SumNode ι α)) :
    upperBoundLetterList (dedupKeys l) ≤ upperBoundLetterList l :=
  upperBoundLetterList_le_of_dom fun _ s hs => ⟨s, mem_dedupKeys_subset hs, le_rfl⟩

mutual
  /-- **Listing 5 (`merge`):** deep merge of two `SumNode`s, adding points and merging
  `ChoiceNode` children on matching cells. -/
  @[expose] def mergeSum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (a b : SumNode ι α) : SumNode ι α :=
    match a, b with
    | .mk pa ca, .mk pb cb => .mk (pa + pb) (mergeChoiceList ca cb)
  termination_by (sizeOf b, sizeOf a)
  decreasing_by
    simp only [SumNode.mk.sizeOf_spec]
    exact Prod.Lex.left _ _ (by omega)

  /-- Fold `insertChoice` over `b`'s `ChoiceNode` children into accumulator `acc`. -/
  @[expose] def mergeChoiceList {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (acc : List (ChoiceNode ι α)) (bs : List (ChoiceNode ι α)) : List (ChoiceNode ι α) :=
    match bs with
    | [] => acc
    | bc :: rest => mergeChoiceList (insertChoice acc bc) rest
  termination_by (sizeOf bs, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  /-- Insert a `ChoiceNode` into a child list, merging via `mergeChoice` on a matching cell. -/
  @[expose] def insertChoice {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (acc : List (ChoiceNode ι α)) (bc : ChoiceNode ι α) : List (ChoiceNode ι α) :=
    match acc with
    | [] => [bc]
    | ac :: rest =>
      if ac.cell = bc.cell then mergeChoice ac bc :: rest
      else ac :: insertChoice rest bc
  termination_by (sizeOf bc, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)

  /-- **Listing 5 (`merge_choice`):** merge two `ChoiceNode`s on the same cell by merging their
  letter-indexed `SumNode` children. -/
  @[expose] def mergeChoice {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (a b : ChoiceNode ι α) : ChoiceNode ι α :=
    match a, b with
    | .mk cell ca, .mk _ cb => .mk cell (mergeLetterList (dedupKeys ca) (dedupKeys cb))
  termination_by (sizeOf b, sizeOf a)
  decreasing_by
    have hdb := sizeOf_dedupKeys_le cb
    simp only [ChoiceNode.mk.sizeOf_spec]
    exact Prod.Lex.left _ _ (by omega)

  /-- Fold `insertLetter` over `b`'s letter-child entries into accumulator `acc`. -/
  @[expose] def mergeLetterList {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (acc : List (α × SumNode ι α)) (bs : List (α × SumNode ι α)) : List (α × SumNode ι α) :=
    match bs with
    | [] => acc
    | (l, bs₀) :: rest => mergeLetterList (insertLetter acc l bs₀) rest
  termination_by (sizeOf bs, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  /-- Insert a `(letter, SumNode)` entry into a letter-child list, merging via `mergeSum` on a
  matching letter. -/
  @[expose] def insertLetter {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (acc : List (α × SumNode ι α)) (l : α) (bs₀ : SumNode ι α) : List (α × SumNode ι α) :=
    match acc with
    | [] => [(l, bs₀)]
    | (al, as₀) :: rest =>
      if al = l then (al, mergeSum as₀ bs₀) :: rest
      else (al, as₀) :: insertLetter rest l bs₀
  termination_by (sizeOf bs₀, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
end

mutual
  /-- **Lemma (`F(merge(T₁, T₂), B) = F(T₁, B) + F(T₂, B)`):** Force distributes additively over
  deep tree merging. -/
  theorem forceSum_mergeSum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (a b : SumNode ι α) (B : Board ι α) :
      forceSum (mergeSum a b) B = forceSum a B + forceSum b B := by
    cases a with
    | mk pa ca =>
      cases b with
      | mk pb cb =>
        rw [mergeSum, forceSum, forceSum, forceSum, forceChoiceList_mergeChoiceList]
        omega
  termination_by (sizeOf b, sizeOf a)
  decreasing_by
    simp only [SumNode.mk.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  private theorem forceChoiceList_mergeChoiceList {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (acc bs : List (ChoiceNode ι α)) (B : Board ι α) :
      forceChoiceList (mergeChoiceList acc bs) B =
        forceChoiceList acc B + forceChoiceList bs B := by
    cases bs with
    | nil => simp [mergeChoiceList, forceChoiceList]
    | cons bc rest =>
      rw [mergeChoiceList, forceChoiceList_mergeChoiceList, forceChoiceList_insertChoice,
        forceChoiceList]
      omega
  termination_by (sizeOf bs, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  private theorem forceChoiceList_insertChoice {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (acc : List (ChoiceNode ι α)) (bc : ChoiceNode ι α) (B : Board ι α) :
      forceChoiceList (insertChoice acc bc) B = forceChoiceList acc B + forceChoice bc B := by
    cases acc with
    | nil => simp [insertChoice, forceChoiceList]
    | cons ac rest =>
      rw [insertChoice]
      split_ifs with hcell
      · rw [forceChoiceList, forceChoiceList, forceChoice_mergeChoice ac bc hcell B]
        omega
      · rw [forceChoiceList, forceChoiceList, forceChoiceList_insertChoice rest bc B]
        omega
  termination_by (sizeOf bc, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)

  /-- Force distributes additively over `mergeChoice` on matching cells. -/
  theorem forceChoice_mergeChoice {ι α : Type*} [DecidableEq ι] [DecidableEq α] :
      ∀ (a b : ChoiceNode ι α), a.cell = b.cell → ∀ (B : Board ι α),
        forceChoice (mergeChoice a b) B = forceChoice a B + forceChoice b B
    | .mk cell ca, .mk cell' cb, hcell, B => by
      simp only [ChoiceNode.cell] at hcell
      subst hcell
      rw [mergeChoice, forceChoice, forceChoice, forceChoice]
      have h := forceLetterList_mergeLetterList (dedupKeys ca) (dedupKeys cb)
        (nodup_map_fst_dedupKeys cb) (B cell) B
      simpa [forceLetterList_eq_lookup, lookupChild_dedupKeys] using h
  termination_by a b => (sizeOf b, sizeOf a)
  decreasing_by
    have hdb := sizeOf_dedupKeys_le cb
    simp only [ChoiceNode.mk.sizeOf_spec]
    exact Prod.Lex.left _ _ (by omega)

  private theorem forceLetterList_mergeLetterList {ι α : Type*} [DecidableEq ι] [DecidableEq α] :
      ∀ (acc bs : List (α × SumNode ι α)), (bs.map Prod.fst).Nodup →
        ∀ (x : α) (B : Board ι α),
          forceLetterList x (mergeLetterList acc bs) B =
            forceLetterList x acc B + forceLetterList x bs B
    | acc, [], _, x, B => by simp [mergeLetterList, forceLetterList]
    | acc, (l, bs₀) :: rest, hnd, x, B => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [mergeLetterList, forceLetterList_mergeLetterList _ rest hnd.2 x B,
        forceLetterList_insertLetter acc l bs₀ x B]
      simp only [forceLetterList]
      by_cases hl : l = x
      · subst hl
        have hnone : lookupChild l rest = none := by
          cases hlu : lookupChild l rest with
          | none => rfl
          | some s =>
            exfalso
            exact hnd.1 (List.mem_map.2 ⟨(l, s), mem_of_lookupChild_eq_some hlu, rfl⟩)
        simp [forceLetterList_eq_lookup, hnone]
      · simp [hl, Ne.symm hl]
  termination_by acc bs => (sizeOf bs, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  private theorem forceLetterList_insertLetter {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (acc : List (α × SumNode ι α)) (l : α) (bs₀ : SumNode ι α) (x : α) (B : Board ι α) :
      forceLetterList x (insertLetter acc l bs₀) B =
        forceLetterList x acc B + if x = l then forceSum bs₀ B else 0 := by
    cases acc with
    | nil =>
      by_cases hx : x = l
      · subst hx; simp [insertLetter, forceLetterList]
      · simp [insertLetter, forceLetterList, hx, Ne.symm hx]
    | cons hd rest =>
      rcases hd with ⟨al, as₀⟩
      rw [insertLetter]
      by_cases hEq : al = l
      · subst hEq
        simp only [↓reduceIte]
        by_cases hx : x = al
        · subst hx
          simp only [forceLetterList, ↓reduceIte]
          exact forceSum_mergeSum as₀ bs₀ B
        · simp [forceLetterList, hx, Ne.symm hx]
      · simp only [hEq, ↓reduceIte]
        by_cases hx : x = al
        · subst hx
          simp [forceLetterList, hEq]
        · simp only [forceLetterList, Ne.symm hx, ↓reduceIte]
          exact forceLetterList_insertLetter rest l bs₀ x B
  termination_by (sizeOf bs₀, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
end

mutual
  /-- **Subadditivity of `U` under `merge`:** `U(merge(T₁, T₂)) ≤ U(T₁) + U(T₂)`. -/
  theorem upperBoundSum_mergeSum_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (a b : SumNode ι α) :
      upperBoundSum (mergeSum a b) ≤ upperBoundSum a + upperBoundSum b := by
    cases a with
    | mk pa ca =>
      cases b with
      | mk pb cb =>
        rw [mergeSum, upperBoundSum, upperBoundSum, upperBoundSum]
        have h := upperBoundChoiceList_mergeChoiceList_le ca cb
        omega
  termination_by (sizeOf b, sizeOf a)
  decreasing_by
    simp only [SumNode.mk.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  private theorem upperBoundChoiceList_mergeChoiceList_le {ι α : Type*}
      [DecidableEq ι] [DecidableEq α] (acc bs : List (ChoiceNode ι α)) :
      upperBoundChoiceList (mergeChoiceList acc bs) ≤
        upperBoundChoiceList acc + upperBoundChoiceList bs := by
    cases bs with
    | nil => simp [mergeChoiceList, upperBoundChoiceList]
    | cons bc rest =>
      rw [mergeChoiceList, upperBoundChoiceList]
      have h1 := upperBoundChoiceList_mergeChoiceList_le (insertChoice acc bc) rest
      have h2 := upperBoundChoiceList_insertChoice_le acc bc
      omega
  termination_by (sizeOf bs, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  private theorem upperBoundChoiceList_insertChoice_le {ι α : Type*}
      [DecidableEq ι] [DecidableEq α] (acc : List (ChoiceNode ι α)) (bc : ChoiceNode ι α) :
      upperBoundChoiceList (insertChoice acc bc) ≤
        upperBoundChoiceList acc + upperBoundChoice bc := by
    cases acc with
    | nil => simp [insertChoice, upperBoundChoiceList]
    | cons ac rest =>
      rw [insertChoice]
      split_ifs with hcell
      · rw [upperBoundChoiceList, upperBoundChoiceList]
        have h := upperBoundChoice_mergeChoice_le ac bc
        omega
      · rw [upperBoundChoiceList, upperBoundChoiceList]
        have h := upperBoundChoiceList_insertChoice_le rest bc
        omega
  termination_by (sizeOf bc, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)

  /-- Subadditivity of `U` under `mergeChoice`: `U(mergeChoice a b) ≤ U(a) + U(b)`. -/
  theorem upperBoundChoice_mergeChoice_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
      (a b : ChoiceNode ι α) :
      upperBoundChoice (mergeChoice a b) ≤ upperBoundChoice a + upperBoundChoice b := by
    cases a with
    | mk cell ca =>
      cases b with
      | mk _ cb =>
        rw [mergeChoice, upperBoundChoice, upperBoundChoice, upperBoundChoice]
        have h1 := upperBoundLetterList_mergeLetterList_bound (dedupKeys ca) (dedupKeys cb)
          (upperBoundLetterList (dedupKeys ca)) (upperBoundLetterList (dedupKeys cb))
          (nodup_map_fst_dedupKeys cb)
          (fun p hp => (upperBoundSum_le_upperBoundLetterList hp).trans (Nat.le_add_right _ _))
          (fun p hp _ => upperBoundSum_le_upperBoundLetterList hp)
          (fun p hp => upperBoundSum_le_upperBoundLetterList hp)
        have ha := upperBoundLetterList_dedupKeys_le ca
        have hb := upperBoundLetterList_dedupKeys_le cb
        omega
  termination_by (sizeOf b, sizeOf a)
  decreasing_by
    have hdb := sizeOf_dedupKeys_le cb
    simp only [ChoiceNode.mk.sizeOf_spec]
    exact Prod.Lex.left _ _ (by omega)

  private theorem upperBoundLetterList_mergeLetterList_bound {ι α : Type*}
      [DecidableEq ι] [DecidableEq α] :
      ∀ (acc bs : List (α × SumNode ι α)) (ma mb : ℕ),
        (bs.map Prod.fst).Nodup →
        (∀ p ∈ acc, upperBoundSum p.2 ≤ ma + mb) →
        (∀ p ∈ acc, p.1 ∈ bs.map Prod.fst → upperBoundSum p.2 ≤ ma) →
        (∀ p ∈ bs, upperBoundSum p.2 ≤ mb) →
        upperBoundLetterList (mergeLetterList acc bs) ≤ ma + mb
    | acc, [], ma, mb, _, hacc_all, _, _ => by
      rw [mergeLetterList]
      induction acc with
      | nil => exact Nat.zero_le _
      | cons hd tl ih =>
        exact max_le (hacc_all hd List.mem_cons_self)
          (ih (fun p hp => hacc_all p (List.mem_cons_of_mem _ hp)) (fun _ _ h => by simp at h))
    | acc, (l, bs₀) :: rest, ma, mb, hnd, hacc_all, hacc_in, hbs => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [mergeLetterList]
      have hbs₀ : upperBoundSum bs₀ ≤ mb := hbs (l, bs₀) List.mem_cons_self
      have hrec := upperBoundLetterList_insertLetter_bound acc l bs₀ ma mb
        hacc_all
        (fun s hs => hacc_in (l, s) hs List.mem_cons_self)
        hbs₀
      refine upperBoundLetterList_mergeLetterList_bound (insertLetter acc l bs₀) rest ma mb
        hnd.2 hrec.1 (fun p hp hp_rest => ?_)
        (fun p hp => hbs p (List.mem_cons_of_mem _ hp))
      have hne : p.1 ≠ l := fun hEq => hnd.1 (hEq ▸ hp_rest)
      exact hacc_in p (hrec.2 p hp hne) (List.mem_cons_of_mem _ hp_rest)
  termination_by acc bs _ _ => (sizeOf bs, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  private theorem upperBoundLetterList_insertLetter_bound {ι α : Type*}
      [DecidableEq ι] [DecidableEq α] :
      ∀ (acc : List (α × SumNode ι α)) (l : α) (bs₀ : SumNode ι α) (ma mb : ℕ),
        (∀ p ∈ acc, upperBoundSum p.2 ≤ ma + mb) →
        (∀ s, (l, s) ∈ acc → upperBoundSum s ≤ ma) →
        upperBoundSum bs₀ ≤ mb →
        (∀ p ∈ insertLetter acc l bs₀, upperBoundSum p.2 ≤ ma + mb) ∧
        (∀ p ∈ insertLetter acc l bs₀, p.1 ≠ l → p ∈ acc)
    | [], l, bs₀, ma, mb, _, _, hbs₀ => by
      simp only [insertLetter, List.mem_singleton]
      exact ⟨fun p hp => hp ▸ (hbs₀.trans (Nat.le_add_left _ _)),
        fun p hp hne => absurd (congrArg Prod.fst hp) hne⟩
    | (al, as₀) :: rest, l, bs₀, ma, mb, hacc_all, hacc_l, hbs₀ => by
      rw [insertLetter]
      split_ifs with hEq
      · subst hEq
        have hmerge := upperBoundSum_mergeSum_le as₀ bs₀
        have has₀ := hacc_l as₀ List.mem_cons_self
        refine ⟨fun p hp => ?_, fun p hp hne => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hrest
          · dsimp only; omega
          · exact hacc_all p (List.mem_cons_of_mem _ hrest)
        · rcases List.mem_cons.1 hp with rfl | hrest
          · exact absurd rfl hne
          · exact List.mem_cons_of_mem _ hrest
      · have ih := upperBoundLetterList_insertLetter_bound rest l bs₀ ma mb
          (fun p hp => hacc_all p (List.mem_cons_of_mem _ hp))
          (fun s hs => hacc_l s (List.mem_cons_of_mem _ hs))
          hbs₀
        refine ⟨fun p hp => ?_, fun p hp hne => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hrest
          · exact hacc_all _ List.mem_cons_self
          · exact ih.1 p hrest
        · rcases List.mem_cons.1 hp with rfl | hrest
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih.2 p hrest hne)
  termination_by acc _ bs₀ _ _ => (sizeOf bs₀, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
end

mutual
  /-- Deep merging preserves canonical cell orderliness (`OrderlyFrom order k`). -/
  theorem orderlyFrom_mergeSum {ι α : Type*} [DecidableEq ι] [DecidableEq α] {N : ℕ}
      (order : Fin N ≃ ι) (k : ℕ) :
      ∀ (a b : SumNode ι α), OrderlyFrom order k a → OrderlyFrom order k b →
        OrderlyFrom order k (mergeSum a b)
    | .mk pa ca, .mk pb cb, ha, hb => by
      rw [mergeSum, OrderlyFrom]
      exact choiceListOrderlyFrom_mergeChoiceList order k ca cb ha hb
  termination_by a b => (sizeOf b, sizeOf a)
  decreasing_by
    simp only [SumNode.mk.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  private theorem choiceListOrderlyFrom_mergeChoiceList {ι α : Type*}
      [DecidableEq ι] [DecidableEq α] {N : ℕ}
      (order : Fin N ≃ ι) (k : ℕ) :
      ∀ (acc bs : List (ChoiceNode ι α)),
        ChoiceListOrderlyFrom order k acc → ChoiceListOrderlyFrom order k bs →
        ChoiceListOrderlyFrom order k (mergeChoiceList acc bs)
    | acc, [], hacc, _ => by rw [mergeChoiceList]; exact hacc
    | acc, bc :: rest, hacc, hbs => by
      rw [mergeChoiceList]
      exact choiceListOrderlyFrom_mergeChoiceList order k (insertChoice acc bc) rest
        (choiceListOrderlyFrom_insertChoice order k acc bc hacc hbs.1) hbs.2
  termination_by acc bs => (sizeOf bs, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  private theorem choiceListOrderlyFrom_insertChoice {ι α : Type*}
      [DecidableEq ι] [DecidableEq α] {N : ℕ}
      (order : Fin N ≃ ι) (k : ℕ) :
      ∀ (acc : List (ChoiceNode ι α)) (bc : ChoiceNode ι α),
        ChoiceListOrderlyFrom order k acc → ChoiceOrderlyFrom order k bc →
        ChoiceListOrderlyFrom order k (insertChoice acc bc)
    | [], bc, _, hbc => by rw [insertChoice]; exact ⟨hbc, trivial⟩
    | ac :: rest, bc, hacc, hbc => by
      rw [insertChoice]
      split_ifs with hcell
      · exact ⟨choiceOrderlyFrom_mergeChoice order k ac bc hcell hacc.1 hbc, hacc.2⟩
      · exact ⟨hacc.1, choiceListOrderlyFrom_insertChoice order k rest bc hacc.2 hbc⟩
  termination_by acc bc => (sizeOf bc, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)

  private theorem choiceOrderlyFrom_mergeChoice {ι α : Type*}
      [DecidableEq ι] [DecidableEq α] {N : ℕ}
      (order : Fin N ≃ ι) (k : ℕ) :
      ∀ (a b : ChoiceNode ι α), a.cell = b.cell →
        ChoiceOrderlyFrom order k a → ChoiceOrderlyFrom order k b →
        ChoiceOrderlyFrom order k (mergeChoice a b)
    | .mk cell ca, .mk cell' cb, hcell, ha, hb => by
      simp only [ChoiceNode.cell] at hcell
      subst hcell
      rw [mergeChoice, ChoiceOrderlyFrom]
      refine ⟨ha.1, letterListOrderlyFrom_mergeLetterList order ((order.symm cell).val + 1)
        (dedupKeys ca) (dedupKeys cb) ?_ ?_⟩
      · rw [letterListOrderlyFrom_iff]
        exact fun p hp => (letterListOrderlyFrom_iff _ _ _).1 ha.2 p (mem_dedupKeys_subset hp)
      · rw [letterListOrderlyFrom_iff]
        exact fun p hp => (letterListOrderlyFrom_iff _ _ _).1 hb.2 p (mem_dedupKeys_subset hp)
  termination_by a b => (sizeOf b, sizeOf a)
  decreasing_by
    have hdb := sizeOf_dedupKeys_le cb
    simp only [ChoiceNode.mk.sizeOf_spec]
    exact Prod.Lex.left _ _ (by omega)

  private theorem letterListOrderlyFrom_mergeLetterList {ι α : Type*}
      [DecidableEq ι] [DecidableEq α] {N : ℕ}
      (order : Fin N ≃ ι) (k : ℕ) :
      ∀ (acc bs : List (α × SumNode ι α)),
        LetterListOrderlyFrom order k acc → LetterListOrderlyFrom order k bs →
        LetterListOrderlyFrom order k (mergeLetterList acc bs)
    | acc, [], hacc, _ => by rw [mergeLetterList]; exact hacc
    | acc, (l, bs₀) :: rest, hacc, hbs => by
      rw [mergeLetterList]
      exact letterListOrderlyFrom_mergeLetterList order k (insertLetter acc l bs₀) rest
        (letterListOrderlyFrom_insertLetter order k acc l bs₀ hacc hbs.1) hbs.2
  termination_by acc bs => (sizeOf bs, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.left _ _ (by omega)

  private theorem letterListOrderlyFrom_insertLetter {ι α : Type*}
      [DecidableEq ι] [DecidableEq α] {N : ℕ}
      (order : Fin N ≃ ι) (k : ℕ) :
      ∀ (acc : List (α × SumNode ι α)) (l : α) (bs₀ : SumNode ι α),
        LetterListOrderlyFrom order k acc → OrderlyFrom order k bs₀ →
        LetterListOrderlyFrom order k (insertLetter acc l bs₀)
    | [], l, bs₀, _, hbs₀ => by rw [insertLetter]; exact ⟨hbs₀, trivial⟩
    | (al, as₀) :: rest, l, bs₀, hacc, hbs₀ => by
      rw [insertLetter]
      split_ifs
      · exact ⟨orderlyFrom_mergeSum order k as₀ bs₀ hacc.1 hbs₀, hacc.2⟩
      · exact ⟨hacc.1, letterListOrderlyFrom_insertLetter order k rest l bs₀ hacc.2 hbs₀⟩
  termination_by acc _ bs₀ => (sizeOf bs₀, sizeOf acc)
  decreasing_by
    · simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
    · simp only [List.cons.sizeOf_spec]; exact Prod.Lex.right _ (by omega)
end

/-! ### Listing 6 (`branch`) and Preservation / Tightening Theorems -/

/-- Helper step for `branchOne`: merge the `letter` branch of `ChoiceNode` `c` into `acc`. -/
@[expose] def branchMergeStep {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (letter : α) (acc : SumNode ι α) (c : ChoiceNode ι α) : SumNode ι α :=
  match lookupChild letter c.children with
  | some s => mergeSum s acc
  | none => acc

/-- **Listing 6 (single-letter branch):** force `cell` to `letter` in an orderly `SumNode` by
merging every root `ChoiceNode` on `cell` (selecting its `letter` branch, if any) into the
`skip_tree` consisting of `o.points` and all root children on cells `≠ cell`. -/
@[expose] def branchOne {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (o : SumNode ι α) (cell : ι) (letter : α) : SumNode ι α :=
  let topChoices := o.children.filter fun c => decide (c.cell = cell)
  let otherChoices := o.children.filter fun c => decide (c.cell ≠ cell)
  let skipTree := SumNode.mk o.points otherChoices
  topChoices.foldl (branchMergeStep letter) skipTree

/-- **Listing 6 (`branch`):** split an orderly `SumNode` on `cell` across all allowed letters
`letters` for that cell, returning `(letter, branchedTree)` pairs. -/
@[expose] def branch {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (o : SumNode ι α) (cell : ι) (letters : List α) : List (α × SumNode ι α) :=
  letters.map fun letter => (letter, branchOne o cell letter)

/-- Splitting a list of `ChoiceNode`s by `c.cell = cell` preserves `forceChoiceList`. -/
theorem forceChoiceList_partition_cell {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (cs : List (ChoiceNode ι α)) (cell : ι) (B : Board ι α) :
    forceChoiceList cs B =
      forceChoiceList (cs.filter fun c => decide (c.cell = cell)) B +
      forceChoiceList (cs.filter fun c => decide (c.cell ≠ cell)) B := by
  induction cs with
  | nil => simp [forceChoiceList]
  | cons c rest ih =>
    by_cases h : c.cell = cell
    · have hne : ¬c.cell ≠ cell := not_not.2 h
      simp only [List.filter_cons, decide_eq_true h, decide_eq_false hne, Bool.false_eq_true,
        ↓reduceIte, forceChoiceList, ih]
      omega
    · simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
        ne_eq, decide_eq_true h, forceChoiceList, ih]
      omega

/-- Splitting a list of `ChoiceNode`s by `c.cell = cell` preserves `upperBoundChoiceList`. -/
theorem upperBoundChoiceList_partition_cell {ι α : Type*} [DecidableEq ι]
    (cs : List (ChoiceNode ι α)) (cell : ι) :
    upperBoundChoiceList cs =
      upperBoundChoiceList (cs.filter fun c => decide (c.cell = cell)) +
      upperBoundChoiceList (cs.filter fun c => decide (c.cell ≠ cell)) := by
  induction cs with
  | nil => simp [upperBoundChoiceList]
  | cons c rest ih =>
    by_cases h : c.cell = cell
    · have hne : ¬c.cell ≠ cell := not_not.2 h
      simp only [List.filter_cons, decide_eq_true h, decide_eq_false hne, Bool.false_eq_true,
        ↓reduceIte, upperBoundChoiceList, ih]
      omega
    · simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
        ne_eq, decide_eq_true h, upperBoundChoiceList, ih]
      omega

/-- **Force preservation under `branchOne`:** whenever board `B` has `B cell = letter`,
`F(branchOne(o, cell, letter), B) = F(o, B)`. -/
theorem forceSum_branchOne {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (o : SumNode ι α) (cell : ι) (letter : α) {B : Board ι α} (hB : B cell = letter) :
    forceSum (branchOne o cell letter) B = forceSum o B := by
  cases o with
  | mk pts ch =>
    unfold branchOne
    simp only [SumNode.points_mk, SumNode.children_mk]
    have hfold : ∀ (l : List (ChoiceNode ι α)) (acc : SumNode ι α),
        (∀ c ∈ l, c.cell = cell) →
        forceSum (l.foldl (branchMergeStep letter) acc) B =
          forceChoiceList l B + forceSum acc B := by
      intro l
      induction l with
      | nil => intro acc _; simp [forceChoiceList]
      | cons c rest ih =>
        intro acc hc
        have hc₀ : c.cell = cell := hc c List.mem_cons_self
        rw [List.foldl_cons, ih _ (fun x hx => hc x (List.mem_cons_of_mem _ hx)), forceChoiceList]
        cases c with
        | mk c₀ lch =>
          simp only [ChoiceNode.cell_mk] at hc₀
          subst hc₀
          rw [branchMergeStep, ChoiceNode.children_mk, forceChoice_eq_lookup, hB]
          cases hlu : lookupChild letter lch with
          | none => dsimp only; omega
          | some s => dsimp only; rw [forceSum_mergeSum]; omega
    rw [hfold _ _ (fun c hc => of_decide_eq_true (List.mem_filter.1 hc).2),
      forceSum, forceSum, forceChoiceList_partition_cell ch cell B]
    omega

/-- **Upper-bound monotonicity under `branchOne`:** branching never increases the tree's upper
bound (`U(branchOne(o, cell, letter)) ≤ U(o)`). -/
theorem upperBoundSum_branchOne_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (o : SumNode ι α) (cell : ι) (letter : α) :
    upperBoundSum (branchOne o cell letter) ≤ upperBoundSum o := by
  cases o with
  | mk pts ch =>
    unfold branchOne
    simp only [SumNode.points_mk, SumNode.children_mk]
    have hfold : ∀ (l : List (ChoiceNode ι α)) (acc : SumNode ι α),
        upperBoundSum (l.foldl (branchMergeStep letter) acc) ≤
          upperBoundChoiceList l + upperBoundSum acc := by
      intro l
      induction l with
      | nil => intro acc; simp [upperBoundChoiceList]
      | cons c rest ih =>
        intro acc
        rw [List.foldl_cons, upperBoundChoiceList]
        have h1 := ih (branchMergeStep letter acc c)
        cases c with
        | mk c₀ lch =>
          simp only [branchMergeStep, ChoiceNode.children_mk, upperBoundChoice] at h1 ⊢
          cases hlu : lookupChild letter lch with
          | none => simp only [hlu] at h1 ⊢; omega
          | some s =>
            simp only [hlu] at h1 ⊢
            have h2 := upperBoundSum_mergeSum_le s acc
            have h3 := upperBoundSum_le_upperBoundLetterList (mem_of_lookupChild_eq_some hlu)
            omega
    have h1 := hfold (ch.filter fun c => decide (c.cell = cell))
      (SumNode.mk pts (ch.filter fun c => decide (c.cell ≠ cell)))
    simp only [upperBoundSum] at h1 ⊢
    rw [upperBoundChoiceList_partition_cell ch cell]
    omega

/-- **Orderliness advancement under `branchOne`:** branching an `OrderlyFrom order k` tree on the
rank-`k` cell `order ⟨k, hk⟩` eliminates that cell and yields an `OrderlyFrom order (k + 1)` tree.
-/
theorem orderlyFrom_branchOne {ι α : Type*} [DecidableEq ι] [DecidableEq α] {N : ℕ}
    (order : Fin N ≃ ι) {k : ℕ} (hk : k < N) {o : SumNode ι α}
    (ho : OrderlyFrom order k o) (letter : α) :
    OrderlyFrom order (k + 1) (branchOne o (order ⟨k, hk⟩) letter) := by
  cases o with
  | mk pts ch =>
    unfold branchOne
    simp only [SumNode.points_mk, SumNode.children_mk]
    rw [OrderlyFrom, choiceListOrderlyFrom_iff] at ho
    have hskip : OrderlyFrom order (k + 1)
        (SumNode.mk pts (ch.filter fun c => decide (c.cell ≠ order ⟨k, hk⟩))) := by
      rw [OrderlyFrom, choiceListOrderlyFrom_iff]
      intro c hc
      rw [List.mem_filter, decide_eq_true_eq] at hc
      have hord := ho c hc.1
      cases c with
      | mk cell lch =>
        simp only [ChoiceNode.cell_mk] at hc
        have hne : (order.symm cell).val ≠ k := fun hEq =>
          hc.2 (by rw [← order.apply_symm_apply cell]; congr 1; exact Fin.ext hEq)
        exact ⟨by have := hord.1; omega, hord.2⟩
    have hfold : ∀ (l : List (ChoiceNode ι α)) (acc : SumNode ι α),
        OrderlyFrom order (k + 1) acc →
        (∀ c ∈ l, ChoiceOrderlyFrom order k c ∧ c.cell = order ⟨k, hk⟩) →
        OrderlyFrom order (k + 1) (l.foldl (branchMergeStep letter) acc) := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons c rest ih =>
        intro acc hacc hl
        rw [List.foldl_cons]
        refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        obtain ⟨hcord, hcell⟩ := hl c List.mem_cons_self
        cases c with
        | mk c₀ lch =>
          simp only [ChoiceNode.cell_mk] at hcell
          subst hcell
          rw [branchMergeStep, ChoiceNode.children_mk]
          cases hlu : lookupChild letter lch with
          | none => exact hacc
          | some s =>
            have hs : OrderlyFrom order (k + 1) s := by
              have hmem := mem_of_lookupChild_eq_some hlu
              have hord := (letterListOrderlyFrom_iff _ _ _).1 hcord.2 (letter, s) hmem
              simpa [Equiv.symm_apply_apply] using hord
            exact orderlyFrom_mergeSum order (k + 1) s acc hs hacc
    exact hfold _ _ hskip fun c hc => by
      rw [List.mem_filter, decide_eq_true_eq] at hc
      exact ⟨ho c hc.1, hc.2⟩

end Papers.arxiv_2507_02117

