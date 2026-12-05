module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Manas, "Sorting with constraints",
   arXiv:2509.02616, https://arxiv.org/abs/2509.02616. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2509_02616.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1–4.3: Algorithms `Select` and `Pivot` (Lemmas 4.1, 4.2, and Claim 4.3)

Universe-polymorphic formalization of the tree-merging selection algorithm `Select`, the pivot
finder `Pivot`, Claim 4.3, Lemma 4.2 (`lem:4:2`), and Lemma 4.1 (`lem:4:1`) from Section 4 of
A. Manas, "Sorting with constraints" (`arXiv:2509.02616`).

## Main definitions

- `Papers.arxiv_2509_02616.ForestState`: state `(Z, parent, S₊)` maintained by `Select`.
- `Papers.arxiv_2509_02616.mergeAll`: inner merge while-loop of `Select` (`main.tex:255–265`).
- `Papers.arxiv_2509_02616.selectRound` and `Papers.arxiv_2509_02616.select`: Algorithm
  `Select` (`main.tex:241–278`).
- `Papers.arxiv_2509_02616.pivot`: Algorithm `Pivot` (`main.tex:302–311`).

## Main results

- `Papers.arxiv_2509_02616.claim_4_3`: after `mergeAll` terminates, strictly fewer than `k`
  roots remain in the forest (`main.tex:386–388`).
- `Papers.arxiv_2509_02616.lem_4_2_upper` and `Papers.arxiv_2509_02616.lem_4_2_lower`:
  Lemma 4.2 (`lem:4:2`, `main.tex:232–238`), for `S₊` and (via edge reversal) `S₋`.
- `Papers.arxiv_2509_02616.lem_4_1`: Lemma 4.1 (`lem:4:1`, `main.tex:222–228`), producing a
  balanced pivot `(u, S₋, S₊)` with `|S₋|, |S₊| ≥ n / (3k)`.
-/

public section

namespace Papers.arxiv_2509_02616

section Forest

variable {V : Type*}

/-- State maintained across rounds of `Select` (`main.tex:241–289`): the active vertex set `Z`,
a parent pointer map encoding a rooted forest `𝒯` on `Z` with edges directed toward roots, and
the accumulated strict-upper-bound sets `S₊(u)`. -/
@[ext]
structure ForestState (V : Type*) where
  /-- Active vertices `Z`. -/
  active : Finset V
  /-- Parent pointer in the rooted forest `𝒯` (`none` for tree roots). -/
  parent : V → Option V
  /-- Accumulated upper witnesses `S₊(u)` for each vertex `u`. -/
  upper : V → Finset V

/-- The set of roots of all trees in the forest `st` (active vertices with no parent). -/
def roots (st : ForestState V) : Finset V :=
  st.active.filter fun u ↦ (st.parent u).isNone

/-- Membership characterization for `roots`. -/
theorem mem_roots_iff (st : ForestState V) (u : V) :
    u ∈ roots st ↔ u ∈ st.active ∧ st.parent u = none := by
  simp only [roots, Finset.mem_filter, Option.isNone_iff_eq_none]

/-- `roots st` is a subset of `st.active`. -/
theorem roots_subset_active (st : ForestState V) : roots st ⊆ st.active :=
  Finset.filter_subset _ _

/-- One step along parent pointers (fixed at roots). -/
def parentStep (parent : V → Option V) (u : V) : V :=
  (parent u).getD u

/-- Root of the tree containing `u` in `st`, obtained by iterating `parentStep` `st.active.card`
times. -/
def rootOf (st : ForestState V) (u : V) : V :=
  (parentStep st.parent)^[st.active.card] u

/-- Loop invariant of `Select`: every parent edge lies in `D` inside `active`, every element of
`upper u` is strictly reachable from `u` in `D`, and for every active vertex `u`, `upper u` is
disjoint from `active`. -/
structure IsValidForestState (D : Digraph V) (st : ForestState V) : Prop where
  /-- Parent pointers follow directed edges of `D` inside `active`. -/
  parent_edge : ∀ u ∈ st.active, ∀ p : V, st.parent u = some p → p ∈ st.active ∧ D.Adj u p
  /-- Every vertex recorded in `upper u` is strictly reachable from `u` in `D`. -/
  upper_reachable : ∀ u x : V, x ∈ st.upper u → Relation.TransGen D.Adj u x
  /-- Active vertices only accumulate already-deleted roots in `upper`. -/
  upper_disjoint_active : ∀ u ∈ st.active, Disjoint (st.upper u) st.active

private theorem parentStep_eq_self_of_none {parent : V → Option V} {u : V}
    (h : parent u = none) : parentStep parent u = u := by
  simp [parentStep, h]

private theorem parentStep_iterate_fixed {parent : V → Option V} {u : V}
    (h : parent u = none) : ∀ n : ℕ, (parentStep parent)^[n] u = u
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply, parentStep_eq_self_of_none h]
    exact parentStep_iterate_fixed h n

private theorem parentStep_iterate_mem_active {D : Digraph V} {st : ForestState V}
    (hV : IsValidForestState D st) {u : V} (hu : u ∈ st.active) :
    ∀ n : ℕ, (parentStep st.parent)^[n] u ∈ st.active
  | 0 => hu
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have hprev := parentStep_iterate_mem_active hV hu n
    cases hp : st.parent ((parentStep st.parent)^[n] u) with
    | none => simpa [parentStep, hp] using hprev
    | some p =>
      have ⟨hp_act, _⟩ := hV.parent_edge _ hprev p hp
      simpa [parentStep, hp] using hp_act

private theorem parentStep_iterate_none_of_le {parent : V → Option V} {u : V} {m n : ℕ}
    (hmn : m ≤ n) (hm : parent ((parentStep parent)^[m] u) = none) :
    parent ((parentStep parent)^[n] u) = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, Function.iterate_add_apply, parentStep_iterate_fixed hm k]
  exact hm

private theorem parentStep_iterate_transGen {D : Digraph V} {st : ForestState V}
    (hV : IsValidForestState D st) {u : V} (hu : u ∈ st.active)
    {n : ℕ} (hnot : st.parent ((parentStep st.parent)^[n] u) ≠ none) :
    ∀ {i j : ℕ}, i < j → j ≤ n →
      Relation.TransGen D.Adj ((parentStep st.parent)^[i] u) ((parentStep st.parent)^[j] u) := by
  intro i j hij hjn
  induction j with
  | zero => omega
  | succ m ih =>
    have hm_not : st.parent ((parentStep st.parent)^[m] u) ≠ none := fun hnone ↦
      hnot (parentStep_iterate_none_of_le (by omega) hnone)
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hm_not
    have hact_m := parentStep_iterate_mem_active hV hu m
    have hadj : D.Adj ((parentStep st.parent)^[m] u) p := (hV.parent_edge _ hact_m p hp).2
    have hnext : (parentStep st.parent)^[m + 1] u = p := by
      rw [Function.iterate_succ_apply', parentStep, hp]; rfl
    rw [hnext]
    by_cases him : i = m
    · subst him
      exact Relation.TransGen.single hadj
    · exact Relation.TransGen.tail (ih (by omega) (by omega)) hadj

/-- In a valid forest state over a DAG `D`, `rootOf st u` is always a root in `roots st`. -/
theorem rootOf_mem_roots {D : Digraph V} (hA : IsAcyclic D) {st : ForestState V}
    (hV : IsValidForestState D st) {u : V} (hu : u ∈ st.active) :
    rootOf st u ∈ roots st := by
  rw [mem_roots_iff]
  refine ⟨parentStep_iterate_mem_active hV hu st.active.card, ?_⟩
  by_contra hnot
  let f : Fin (st.active.card + 1) → st.active := fun i ↦
    ⟨(parentStep st.parent)^[i.1] u, parentStep_iterate_mem_active hV hu i.1⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : (parentStep st.parent)^[i.1] u = (parentStep st.parent)^[j.1] u :=
      congrArg Subtype.val hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hpath := parentStep_iterate_transGen hV hu hnot hlt (Nat.le_of_lt_succ j.2)
      rw [hval] at hpath
      exact hA.not_transGen_self _ hpath
    · have hpath := parentStep_iterate_transGen hV hu hnot hgt (Nat.le_of_lt_succ i.2)
      rw [hval] at hpath
      exact hA.not_transGen_self _ hpath
  have hcard : Fintype.card (Fin (st.active.card + 1)) ≤ Fintype.card st.active :=
    Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- If an active vertex `u` is not a root, then `rootOf st u` is strictly reachable from `u` in
`D`. -/
theorem transGen_rootOf_of_not_root {D : Digraph V} {st : ForestState V}
    (hV : IsValidForestState D st) {u : V} (hu : u ∈ st.active) (hnot : u ∉ roots st) :
    Relation.TransGen D.Adj u (rootOf st u) := by
  have hp_ne : st.parent u ≠ none := fun hp ↦ hnot ((mem_roots_iff st u).mpr ⟨hu, hp⟩)
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hp_ne
  have ⟨hp_act, hadj_up⟩ := hV.parent_edge u hu p hp
  have hpos : 0 < st.active.card := Finset.card_pos.mpr ⟨u, hu⟩
  have hrefl : ∀ n : ℕ, ∀ w ∈ st.active,
      Relation.ReflTransGen D.Adj w ((parentStep st.parent)^[n] w) := by
    intro n
    induction n with
    | zero => intro w _; exact Relation.ReflTransGen.refl
    | succ m ih =>
      intro w hw
      rw [Function.iterate_succ_apply]
      cases hpw : st.parent w with
      | none =>
        rw [parentStep_eq_self_of_none hpw]
        exact ih w hw
      | some q =>
        have ⟨hq_act, hadj_wq⟩ := hV.parent_edge w hw q hpw
        have hstep : parentStep st.parent w = q := by simp [parentStep, hpw]
        rw [hstep]
        exact Relation.ReflTransGen.head hadj_wq (ih q hq_act)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [rootOf, hm, Function.iterate_succ_apply]
  have hstep : parentStep st.parent u = p := by simp [parentStep, hp]
  rw [hstep]
  exact Trans.trans (Relation.TransGen.single hadj_up) (hrefl m p hp_act)

/-! ### Step (a): Merging Trees with Comparable Roots -/

/-- Two distinct roots in `st` are mergeable if there is a directed edge between them in `D`. -/
def HasMergeableRoots (D : Digraph V) (st : ForestState V) : Prop :=
  ∃ r₁ ∈ roots st, ∃ r₂ ∈ roots st, r₁ ≠ r₂ ∧ D.Adj r₁ r₂

/-- Perform one root-merge step (`main.tex:255–265`): if two distinct roots have a directed edge
`D.Adj r₁ r₂`, make `r₂` the parent of `r₁`. -/
noncomputable def mergeStep (D : Digraph V) (st : ForestState V) : ForestState V := by
  classical
  exact if h : HasMergeableRoots D st then
    let r₁ := Classical.choose h
    let hr₁ := Classical.choose_spec h
    let r₂ := Classical.choose hr₁.2
    { st with parent := Function.update st.parent r₁ (some r₂) }
  else
    st

/-- `mergeStep` leaves `active` unchanged. -/
theorem mergeStep_active (D : Digraph V) (st : ForestState V) :
    (mergeStep D st).active = st.active := by
  classical
  unfold mergeStep
  split_ifs <;> rfl

/-- `mergeStep` leaves `upper` unchanged. -/
theorem mergeStep_upper (D : Digraph V) (st : ForestState V) :
    (mergeStep D st).upper = st.upper := by
  classical
  unfold mergeStep
  split_ifs <;> rfl

/-- When mergeable roots exist, `mergeStep` strictly decreases the number of roots by `1`. -/
theorem mergeStep_roots_card_lt (D : Digraph V) (st : ForestState V)
    (h : HasMergeableRoots D st) :
    (roots (mergeStep D st)).card < (roots st).card := by
  classical
  unfold mergeStep
  simp only [h, ↓reduceDIte]
  set r₁ := Classical.choose h
  have hr₁_spec := Classical.choose_spec h
  have hr₁_root : r₁ ∈ roots st := hr₁_spec.1
  set r₂ := Classical.choose hr₁_spec.2
  have hroots_eq :
      roots { st with parent := Function.update st.parent r₁ (some r₂) } =
        (roots st).erase r₁ := by
    ext u
    simp only [mem_roots_iff, Finset.mem_erase]
    by_cases hu : u = r₁
    · subst hu
      simp [Function.update_self]
    · simp [hu]
  rw [hroots_eq]
  exact Finset.card_erase_lt_of_mem hr₁_root

/-- `mergeStep` preserves `IsValidForestState D`. -/
theorem mergeStep_valid {D : Digraph V} {st : ForestState V} (hV : IsValidForestState D st) :
    IsValidForestState D (mergeStep D st) := by
  classical
  unfold mergeStep
  split_ifs with h
  · dsimp only
    set r₁ := Classical.choose h
    have hr₁_spec := Classical.choose_spec h
    set r₂ := Classical.choose hr₁_spec.2
    have hr₂_spec := Classical.choose_spec hr₁_spec.2
    refine ⟨?_, hV.upper_reachable, hV.upper_disjoint_active⟩
    intro u hu p hp
    have hupd : Function.update st.parent r₁ (some r₂) u = some p := hp
    by_cases hur : u = r₁
    · subst hur
      rw [Function.update_self] at hupd
      injection hupd with hp'
      subst hp'
      exact ⟨(mem_roots_iff st r₂).mp hr₂_spec.1 |>.1, hr₂_spec.2.2⟩
    · rw [Function.update_of_ne hur] at hupd
      exact hV.parent_edge u hu p hupd
  · exact hV

/-- Exhaustively merge all trees whose roots are adjacent in `D` (the `while` loop of `Select`,
`main.tex:255–265`). -/
noncomputable def mergeAll (D : Digraph V) (st : ForestState V) : ForestState V :=
  have := Classical.propDecidable (HasMergeableRoots D st)
  if _h : HasMergeableRoots D st then
    mergeAll D (mergeStep D st)
  else
    st
termination_by (roots st).card
decreasing_by exact mergeStep_roots_card_lt D st _h

/-- When `mergeAll` terminates, no two distinct roots have an edge between them in `D`. -/
theorem mergeAll_not_hasMergeableRoots (D : Digraph V) (st : ForestState V) :
    ¬ HasMergeableRoots D (mergeAll D st) := by
  unfold mergeAll
  split_ifs with h
  · exact mergeAll_not_hasMergeableRoots D (mergeStep D st)
  · exact h
termination_by (roots st).card
decreasing_by exact mergeStep_roots_card_lt D st h

/-- `mergeAll` preserves `active`. -/
theorem mergeAll_active (D : Digraph V) (st : ForestState V) :
    (mergeAll D st).active = st.active := by
  unfold mergeAll
  split_ifs with _h
  · rw [mergeAll_active D (mergeStep D st), mergeStep_active]
  · rfl
termination_by (roots st).card
decreasing_by exact mergeStep_roots_card_lt D st _h

/-- `mergeAll` preserves `upper`. -/
theorem mergeAll_upper (D : Digraph V) (st : ForestState V) :
    (mergeAll D st).upper = st.upper := by
  unfold mergeAll
  split_ifs with _h
  · rw [mergeAll_upper D (mergeStep D st), mergeStep_upper]
  · rfl
termination_by (roots st).card
decreasing_by exact mergeStep_roots_card_lt D st _h

/-- `mergeAll` preserves `IsValidForestState D`. -/
theorem mergeAll_valid {D : Digraph V} {st : ForestState V} (hV : IsValidForestState D st) :
    IsValidForestState D (mergeAll D st) := by
  unfold mergeAll
  split_ifs with _h
  · exact mergeAll_valid (mergeStep_valid hV)
  · exact hV
termination_by (roots st).card
decreasing_by exact mergeStep_roots_card_lt D st _h

/-- **Claim 4.3 (Section 4.3, `main.tex:386–388`)**: When the `while` loop of `Select` terminates,
there are strictly fewer than `k` trees (equivalently, strictly fewer than `k` roots) in `𝒯`. -/
theorem claim_4_3 {D : Digraph V} {k : ℕ} (hA : IsAcyclic D)
    (hNo : HasNoEmptyInduced D k) (st : ForestState V) :
    (roots (mergeAll D st)).card < k := by
  by_contra hge
  push Not at hge
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge
  obtain ⟨u, hu, v, hv, huv⟩ := (hasNoEmptyInduced_iff D k).mp hNo S hS_card
  have hne : u ≠ v := hA.ne_of_adj huv
  exact mergeAll_not_hasMergeableRoots D st ⟨u, hS_sub hu, v, hS_sub hv, hne, huv⟩

/-! ### Step (b) and Full Algorithm `Select` -/

/-- Step (b) of one round of `Select` (`main.tex:266–275`): record each tree's root in `S₊(u)` for
all non-root vertices `u` of that tree, then delete all roots from `active` and sever parent links
into deleted roots. -/
noncomputable def deleteRoots (st : ForestState V) : ForestState V := by
  classical
  let sr := roots st
  exact
    { active := st.active \ sr
      parent := fun u ↦
        match st.parent u with
        | none => none
        | some p => if p ∈ sr then none else some p
      upper := fun u ↦
        if u ∈ st.active ∧ u ∉ sr then insert (rootOf st u) (st.upper u) else st.upper u }

/-- One full round of `Select` (`main.tex:254–276`): merge comparable roots, then record and delete
all remaining roots. -/
noncomputable def selectRound (D : Digraph V) (st : ForestState V) : ForestState V :=
  deleteRoots (mergeAll D st)

/-- `deleteRoots` preserves `IsValidForestState D`. -/
theorem deleteRoots_valid {D : Digraph V} (hA : IsAcyclic D) {st : ForestState V}
    (hV : IsValidForestState D st) :
    IsValidForestState D (deleteRoots st) := by
  classical
  unfold deleteRoots
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro u hu p hp
    rw [Finset.mem_sdiff] at hu
    cases hpu : st.parent u with
    | none => simp [hpu] at hp
    | some q =>
      simp only [hpu] at hp
      by_cases hq : q ∈ roots st
      · simp [hq] at hp
      · simp only [hq, ↓reduceIte, Option.some.injEq] at hp
        subst hp
        have ⟨hq_act, hadj⟩ := hV.parent_edge u hu.1 q hpu
        exact ⟨Finset.mem_sdiff.mpr ⟨hq_act, hq⟩, hadj⟩
  · intro u x hx
    dsimp only at hx
    split_ifs at hx with hu
    · rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx_old
      · exact transGen_rootOf_of_not_root hV hu.1 hu.2
      · exact hV.upper_reachable u x hx_old
    · exact hV.upper_reachable u x hx
  · intro u hu
    rw [Finset.mem_sdiff] at hu
    dsimp only
    simp only [hu.1, hu.2, not_false_eq_true, and_self, ↓reduceIte]
    rw [Finset.disjoint_insert_left]
    refine ⟨?_, (hV.upper_disjoint_active u hu.1).mono_right Finset.sdiff_subset⟩
    intro hmem
    rw [Finset.mem_sdiff] at hmem
    exact hmem.2 (rootOf_mem_roots hA hV hu.1)

/-- For every vertex `u` surviving `deleteRoots`, `|upper u|` increases by exactly `1`. -/
theorem deleteRoots_upper_card {D : Digraph V} (hA : IsAcyclic D) {st : ForestState V}
    (hV : IsValidForestState D st) {u : V} (hu : u ∈ (deleteRoots st).active) :
    ((deleteRoots st).upper u).card = (st.upper u).card + 1 := by
  classical
  unfold deleteRoots at hu ⊢
  dsimp only at hu ⊢
  rw [Finset.mem_sdiff] at hu
  simp only [hu.1, hu.2, not_false_eq_true, and_self, ↓reduceIte]
  have hroot_mem : rootOf st u ∈ st.active :=
    roots_subset_active st (rootOf_mem_roots hA hV hu.1)
  have hnot_mem : rootOf st u ∉ st.upper u :=
    Finset.disjoint_right.mp (hV.upper_disjoint_active u hu.1) hroot_mem
  exact Finset.card_insert_of_notMem hnot_mem

/-- `deleteRoots` removes exactly `(roots st).card` vertices from `active`. -/
theorem deleteRoots_active_card (st : ForestState V) :
    (deleteRoots st).active.card + (roots st).card = st.active.card := by
  classical
  unfold deleteRoots
  dsimp only
  exact Finset.card_sdiff_add_card_eq_card (roots_subset_active st)

/-- `deleteRoots` shrinks `active` monotonically. -/
theorem deleteRoots_active_subset (st : ForestState V) :
    (deleteRoots st).active ⊆ st.active := by
  classical
  unfold deleteRoots
  dsimp only
  exact Finset.sdiff_subset

/-- Number of rounds `R = ⌈n / (3k)⌉` executed by `Select` (`main.tex:252`). -/
def selectRounds (n k : ℕ) : ℕ :=
  (n + 3 * k - 1) / (3 * k)

/-- Initial state of `Select` (`main.tex:247–253`): all vertices active as singleton trees with
empty `S₊(u)`. -/
def selectInit [Fintype V] : ForestState V where
  active := Finset.univ
  parent := fun _ ↦ none
  upper := fun _ ↦ ∅

/-- Execute `t` rounds of `Select` starting from `selectInit`. -/
noncomputable def selectRun [Fintype V] (D : Digraph V) : ℕ → ForestState V
  | 0 => selectInit
  | t + 1 => selectRound D (selectRun D t)

/-- Algorithm `Select(D, k)` (`main.tex:241–278`): runs `R = ⌈|V| / (3k)⌉` rounds and returns
the final state `(X, S₊)`. -/
noncomputable def select [Fintype V] (D : Digraph V) (k : ℕ) : ForestState V :=
  selectRun D (selectRounds (Fintype.card V) k)

/-- `selectInit` satisfies `IsValidForestState D`. -/
theorem selectInit_valid [Fintype V] (D : Digraph V) :
    IsValidForestState D (selectInit (V := V)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ hp; simp [selectInit] at hp
  · intro _ _ hx; simp [selectInit] at hx
  · intro _ _; simp [selectInit]

private theorem selectRun_invariants [Fintype V] {D : Digraph V} {k : ℕ}
    (hA : IsAcyclic D) (hNo : HasNoEmptyInduced D k) :
    ∀ t : ℕ,
      IsValidForestState D (selectRun D t) ∧
      (∀ u ∈ (selectRun D t).active, ((selectRun D t).upper u).card = t) ∧
      Fintype.card V ≤ (selectRun D t).active.card + k * t
  | 0 => by
    refine ⟨selectInit_valid D, ?_, ?_⟩
    · intro u _; simp [selectRun, selectInit]
    · simp [selectRun, selectInit]
  | t + 1 => by
    obtain ⟨hV, hcard_u, hcard_act⟩ := selectRun_invariants hA hNo t
    set st := selectRun D t
    set stM := mergeAll D st
    have hVM : IsValidForestState D stM := mergeAll_valid hV
    have hV' : IsValidForestState D (deleteRoots stM) := deleteRoots_valid hA hVM
    have hroots_lt : (roots stM).card < k := claim_4_3 hA hNo st
    refine ⟨hV', ?_, ?_⟩
    · intro u hu
      have hinc := deleteRoots_upper_card hA hVM hu
      have huM : u ∈ stM.active := deleteRoots_active_subset stM hu
      rw [mergeAll_active] at huM
      change ((deleteRoots stM).upper u).card = t + 1
      rw [hinc, mergeAll_upper, hcard_u u huM]
    · have hdel := deleteRoots_active_card stM
      rw [mergeAll_active] at hdel
      have hmul : k * (t + 1) = k * t + k := Nat.mul_succ k t
      change Fintype.card V ≤ (deleteRoots stM).active.card + k * (t + 1)
      omega

/-- **Lemma 4.2 (`lem:4:2`, upper version, `main.tex:232–238`)**: Given a DAG `D` on `n > 10k`
vertices with no empty `k`-vertex induced subdigraph, `select D k` returns a state `(X, S₊)` with
`|X| > n / 2`, `|S₊(u)| ≥ n / (3k)` for all `u ∈ X`, and `u ≺ x` (strict reachability in `D`)
for all `u ∈ V` and `x ∈ S₊(u)`. -/
theorem lem_4_2_upper [Fintype V] {D : Digraph V} {k : ℕ}
    (hA : IsAcyclic D) (hNo : HasNoEmptyInduced D k) (hn : 10 * k < Fintype.card V) :
    let st := select D k
    (Fintype.card V : ℝ) / 2 < (st.active.card : ℝ) ∧
    (∀ u ∈ st.active, (Fintype.card V : ℝ) / (3 * (k : ℝ)) ≤ ((st.upper u).card : ℝ)) ∧
    (∀ u x : V, x ∈ st.upper u → Relation.TransGen D.Adj u x) := by
  have hk2 : 2 ≤ k := two_le_of_hasNoEmptyInduced hA hNo hn
  have h3k_pos : 0 < 3 * k := by omega
  set n := Fintype.card V
  set R := selectRounds n k
  obtain ⟨hV, hcard_u, hcard_act⟩ := selectRun_invariants hA hNo R
  have hR_le : 3 * k * R ≤ n + 3 * k - 1 := Nat.mul_div_le (n + 3 * k - 1) (3 * k)
  have hR_ge : n ≤ 3 * k * R := by
    have hlt : n + 3 * k - 1 < 3 * k * (R + 1) := Nat.lt_mul_div_succ (n + 3 * k - 1) h3k_pos
    have hmul : 3 * k * (R + 1) = 3 * k * R + 3 * k := Nat.mul_succ (3 * k) R
    omega
  have hhalf_nat : n < 2 * (select D k).active.card := by
    have hact : n ≤ (select D k).active.card + k * R := hcard_act
    have hmul : 3 * (k * R) = 3 * k * R := (Nat.mul_assoc 3 k R).symm
    have h1 : 3 * n ≤ 3 * (select D k).active.card + 3 * k * R := by
      calc 3 * n ≤ 3 * ((select D k).active.card + k * R) := Nat.mul_le_mul_left 3 hact
        _ = 3 * (select D k).active.card + 3 * (k * R) := Nat.mul_add ..
        _ = 3 * (select D k).active.card + 3 * k * R := by rw [hmul]
    omega
  refine ⟨?_, ?_, hV.upper_reachable⟩
  · have hhalf_r : (n : ℝ) < 2 * ((select D k).active.card : ℝ) := by exact_mod_cast hhalf_nat
    linarith
  · intro u hu
    have huR : ((select D k).upper u).card = R := hcard_u u hu
    rw [huR]
    have h3k_r : (0 : ℝ) < 3 * (k : ℝ) := by positivity
    rw [div_le_iff₀ h3k_r]
    have hge_r : (n : ℝ) ≤ (3 * k * R : ℕ) := by exact_mod_cast hR_ge
    push_cast at hge_r
    linarith

/-- **Lemma 4.2 (`lem:4:2`, lower version via edge reversal, `main.tex:232–238, 282`)**: Running
`select` on `reverseDigraph D` yields `(X, S₋)` with `|X| > n / 2`, `|S₋(u)| ≥ n / (3k)` for all
`u ∈ X`, and `x ≺ u` (strict reachability in `D`) for all `u ∈ V` and `x ∈ S₋(u)`. -/
theorem lem_4_2_lower [Fintype V] {D : Digraph V} {k : ℕ}
    (hA : IsAcyclic D) (hNo : HasNoEmptyInduced D k) (hn : 10 * k < Fintype.card V) :
    let st := select (reverseDigraph D) k
    (Fintype.card V : ℝ) / 2 < (st.active.card : ℝ) ∧
    (∀ u ∈ st.active, (Fintype.card V : ℝ) / (3 * (k : ℝ)) ≤ ((st.upper u).card : ℝ)) ∧
    (∀ u x : V, x ∈ st.upper u → Relation.TransGen D.Adj x u) := by
  have hA' : IsAcyclic (reverseDigraph D) := (isAcyclic_reverseDigraph_iff D).mpr hA
  have hNo' : HasNoEmptyInduced (reverseDigraph D) k :=
    (hasNoEmptyInduced_reverseDigraph_iff D k).mpr hNo
  obtain ⟨hcard, hsz, hreach⟩ := lem_4_2_upper hA' hNo' hn
  refine ⟨hcard, hsz, fun u x hx ↦ ?_⟩
  exact (transGen_reverseDigraph_iff D u x).mp (hreach u x hx)

/-! ### Algorithm `Pivot` and Lemma 4.1 -/

/-- Output of Algorithm `Pivot` (`main.tex:302–311`): a pivot vertex `u` together with its lower
set `S₋` (`x ≺ u`) and upper set `S₊` (`u ≺ x`). -/
@[ext]
structure PivotResult (V : Type*) where
  /-- The chosen pivot vertex `u`. -/
  vertex : V
  /-- Vertices strictly preceding `vertex` in `D` (`S₋`). -/
  lower : Finset V
  /-- Vertices strictly succeeding `vertex` in `D` (`S₊`). -/
  upper : Finset V

/-- Under the hypotheses of Lemma 4.1, the two surviving sets `Z₁` and `Z₂` from `Select(D)` and
`Select(D')` share at least one common vertex. -/
theorem exists_mem_select_inter [Fintype V] {D : Digraph V} {k : ℕ}
    (hA : IsAcyclic D) (hNo : HasNoEmptyInduced D k) (hn : 10 * k < Fintype.card V) :
    ∃ u : V, u ∈ (select D k).active ∧ u ∈ (select (reverseDigraph D) k).active := by
  classical
  obtain ⟨h1, _, _⟩ := lem_4_2_upper hA hNo hn
  obtain ⟨h2, _, _⟩ := lem_4_2_lower hA hNo hn
  set Z₁ := (select D k).active
  set Z₂ := (select (reverseDigraph D) k).active
  have hsum : Fintype.card V < Z₁.card + Z₂.card := by
    have hr : (Fintype.card V : ℝ) < (Z₁.card : ℝ) + (Z₂.card : ℝ) := by linarith
    exact_mod_cast hr
  have hunion : (Z₁ ∪ Z₂).card ≤ Fintype.card V := Finset.card_le_univ _
  have hadd := Finset.card_union_add_card_inter Z₁ Z₂
  have hpos : 0 < (Z₁ ∩ Z₂).card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact ⟨u, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩

/-- Algorithm `Pivot(D, k)` (`main.tex:302–311`): invokes `Select` on `D` and `reverseDigraph D`,
picks a common vertex `u ∈ Z₁ ∩ Z₂`, and returns `(u, S₋(u), S₊(u))`. -/
noncomputable def pivot [Fintype V] {D : Digraph V} {k : ℕ}
    (hA : IsAcyclic D) (hNo : HasNoEmptyInduced D k) (hn : 10 * k < Fintype.card V) :
    PivotResult V :=
  let st₁ := select D k
  let st₂ := select (reverseDigraph D) k
  let u := Classical.choose (exists_mem_select_inter hA hNo hn)
  ⟨u, st₂.upper u, st₁.upper u⟩

/-- **Lemma 4.1 (`lem:4:1`, `main.tex:222–228`)**: Let `D` be a DAG on `n > 10k` vertices so that
every induced subdigraph on `k` vertices has at least one edge. Then `pivot` finds a vertex `u`
and sets `S₋, S₊` such that:
- `∀ x ∈ S₋, x ≺ u` and `∀ x ∈ S₊, u ≺ x` (strict reachability in `D`);
- `|S₋|, |S₊| ≥ n / (3k)`;
- `u ∉ S₋` and `u ∉ S₊`. -/
theorem lem_4_1 [Fintype V] {D : Digraph V} {k : ℕ}
    (hA : IsAcyclic D) (hNo : HasNoEmptyInduced D k) (hn : 10 * k < Fintype.card V) :
    let res := pivot hA hNo hn
    (∀ x ∈ res.lower, Relation.TransGen D.Adj x res.vertex) ∧
    (∀ x ∈ res.upper, Relation.TransGen D.Adj res.vertex x) ∧
    (Fintype.card V : ℝ) / (3 * (k : ℝ)) ≤ (res.lower.card : ℝ) ∧
    (Fintype.card V : ℝ) / (3 * (k : ℝ)) ≤ (res.upper.card : ℝ) ∧
    res.vertex ∉ res.lower ∧
    res.vertex ∉ res.upper := by
  obtain ⟨_, hsz₁, hreach₁⟩ := lem_4_2_upper hA hNo hn
  obtain ⟨_, hsz₂, hreach₂⟩ := lem_4_2_lower hA hNo hn
  have hmem := Classical.choose_spec (exists_mem_select_inter hA hNo hn)
  dsimp only [pivot]
  refine ⟨fun x hx ↦ hreach₂ _ x hx, fun x hx ↦ hreach₁ _ x hx, hsz₂ _ hmem.2, hsz₁ _ hmem.1,
    ?_, ?_⟩
  · intro hself
    exact hA.not_transGen_self _ (hreach₂ _ _ hself)
  · intro hself
    exact hA.not_transGen_self _ (hreach₁ _ _ hself)

end Forest

end Papers.arxiv_2509_02616
