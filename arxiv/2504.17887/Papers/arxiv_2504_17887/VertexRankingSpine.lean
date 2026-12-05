module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2504_17887.GreedyRanking

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Linear-Time Visibility Spine Primitives for Vertex Ranking

Helper module defining the pure-functional `O(n)` visibility-spine primitives in
`Cslib.Algorithms.Lean.TimeM ℕ` (`splitSpineM`, `foldSpineAuxM`, `mergeSpinesM`, `buildSpineM`,
`rankingBasedDTOnRooted`) and their structural invariants supporting Section 3.2
(`Corollary vertexRankingCorollary`) of arXiv:2504.17887.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph Cslib.Algorithms.Lean

section LinearTimeSpineAlgorithm

variable {V : Type*}

/-- An entry on the active visibility spine of a subtree: `(label, vertex, finalizedChildren)`,
ordered strictly in increasing order of 0-indexed `label`. -/
abbrev SpineEntry (V : Type*) := ℕ × V × List (SearchTree V)

/-- Split a sorted spine at threshold `r` into `< r` and `≥ r` entries,
stopping at the first entry `≥ r` (so untouched tail entries cost `O(1)`). -/
def splitSpineM (r : ℕ) :
    List (SpineEntry V) → TimeM ℕ (List (SpineEntry V) × List (SpineEntry V))
  | [] => do
    TimeM.tick 1
    pure ([], [])
  | e :: es => do
    TimeM.tick 1
    if e.1 < r then
      let (below, above) ← splitSpineM r es
      pure (e :: below, above)
    else
      pure ([], e :: es)

theorem splitSpineM_spec (r : ℕ) (sp : List (SpineEntry V)) :
    let res := splitSpineM r sp
    res.ret.1 ++ res.ret.2 = sp ∧
    (∀ e ∈ res.ret.1, e.1 < r) ∧
    (∀ e ∈ res.ret.2.head?, r ≤ e.1) ∧
    res.time = res.ret.1.length + 1 := by
  induction sp with
  | nil =>
    simp [splitSpineM, TimeM.time_tick]
  | cons e es ih =>
    simp only [splitSpineM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    split_ifs with hlt
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
      obtain ⟨happ, hbel, hhd, htm⟩ := ih
      refine ⟨by simpa using happ, ?_, hhd, by simp [htm]; omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlt
      · exact hbel x hx'
    · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero, List.nil_append, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.head?_cons, Option.mem_def, Option.some.injEq,
        forall_eq', List.length_nil, true_and, and_true]
      omega

/-- Fold a sorted spine `[(c₁, u₁, ch₁), ..., (cₘ, uₘ, chₘ)]` bottom-up into a single decision tree
by chaining each earlier folded tree as a child of the next higher-labeled spine vertex. -/
def foldSpineAuxM (acc : Option (SearchTree V)) :
    List (SpineEntry V) → TimeM ℕ (Option (SearchTree V))
  | [] => do
    TimeM.tick 1
    pure acc
  | (_, u, ch) :: rest => do
    TimeM.tick 1
    let d := match acc with
      | none => SearchTree.node u ch
      | some prev => SearchTree.node u (prev :: ch)
    foldSpineAuxM (some d) rest

theorem foldSpineAuxM_time (acc : Option (SearchTree V)) (sp : List (SpineEntry V)) :
    (foldSpineAuxM acc sp).time = sp.length + 1 := by
  induction sp generalizing acc with
  | nil => simp [foldSpineAuxM, TimeM.time_tick]
  | cons e rest ih =>
    rcases e with ⟨c, u, ch⟩
    simp only [foldSpineAuxM, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
    omega

/-- Merge two strictly increasing spines with disjoint labels, terminating as soon as the second
spine `ys` becomes empty so the tail of `xs` is spliced in `O(1)`. -/
def mergeSpinesM : List (SpineEntry V) → List (SpineEntry V) → TimeM ℕ (List (SpineEntry V))
  | xs, [] => do
    TimeM.tick 1
    pure xs
  | [], ys => do
    TimeM.tick (ys.length + 1)
    pure ys
  | x :: xs, y :: ys => do
    TimeM.tick 1
    if x.1 < y.1 then
      let rest ← mergeSpinesM xs (y :: ys)
      pure (x :: rest)
    else
      let rest ← mergeSpinesM (x :: xs) ys
      pure (y :: rest)
termination_by xs ys => xs.length + ys.length

theorem mergeSpinesM_spec (xs ys : List (SpineEntry V))
    (hxs : xs.Pairwise fun a b ↦ a.1 < b.1) (hys : ys.Pairwise fun a b ↦ a.1 < b.1)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ ys, a.1 ≠ b.1) (M : ℕ) (hM : ∀ b ∈ ys, b.1 ≤ M) :
    let res := mergeSpinesM xs ys
    res.ret.Pairwise (fun a b ↦ a.1 < b.1) ∧
    (∀ e, e ∈ res.ret ↔ e ∈ xs ∨ e ∈ ys) ∧
    res.ret.length = xs.length + ys.length ∧
    res.time ≤ (xs.filter fun e ↦ decide (e.1 ≤ M)).length + ys.length + 1 := by
  match xs, ys with
  | xs, [] =>
    simp [mergeSpinesM, TimeM.time_tick, hxs]
  | [], y :: ys =>
    simp only [mergeSpinesM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure,
      TimeM.time_pure, add_zero, List.not_mem_nil, false_or, List.length_nil, zero_add,
      List.filter_nil, le_refl, and_true, iff_self, implies_true]
    exact hys
  | x :: xs, y :: ys =>
    rw [List.pairwise_cons] at hxs hys
    have hxy_ne : x.1 ≠ y.1 := hdisj x List.mem_cons_self y List.mem_cons_self
    simp only [mergeSpinesM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    split_ifs with hlt
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
      have hrec := mergeSpinesM_spec xs (y :: ys) hxs.2 (List.pairwise_cons.mpr hys)
        (fun a ha b hb ↦ hdisj a (List.mem_cons_of_mem _ ha) b hb) M hM
      have hxM : x.1 ≤ M := le_trans (le_of_lt hlt) (hM y List.mem_cons_self)
      refine ⟨List.pairwise_cons.mpr ⟨?_, hrec.1⟩, ?_, ?_, ?_⟩
      · intro e he
        rcases (hrec.2.1 e).mp he with he_xs | he_ys
        · exact hxs.1 e he_xs
        · rcases List.mem_cons.mp he_ys with rfl | he_ys'
          · exact hlt
          · exact lt_trans hlt (hys.1 e he_ys')
      · intro e
        simp only [List.mem_cons, hrec.2.1]
        tauto
      · simp [hrec.2.2.1]; omega
      · have hflt : ((x :: xs).filter fun e ↦ decide (e.1 ≤ M)).length =
            (xs.filter fun e ↦ decide (e.1 ≤ M)).length + 1 := by
          simp [decide_eq_true hxM]
        omega
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, add_zero]
      have hgt : y.1 < x.1 := by omega
      have hrec := mergeSpinesM_spec (x :: xs) ys (List.pairwise_cons.mpr hxs) hys.2
        (fun a ha b hb ↦ hdisj a ha b (List.mem_cons_of_mem _ hb)) M
        (fun b hb ↦ hM b (List.mem_cons_of_mem _ hb))
      refine ⟨List.pairwise_cons.mpr ⟨?_, hrec.1⟩, ?_, ?_, ?_⟩
      · intro e he
        rcases (hrec.2.1 e).mp he with he_xs | he_ys
        · rcases List.mem_cons.mp he_xs with rfl | he_xs'
          · exact hgt
          · exact lt_trans hgt (hxs.1 e he_xs')
        · exact hys.1 e he_ys
      · intro e
        simp only [List.mem_cons, hrec.2.1]
        tauto
      · simp [hrec.2.2.1]; omega
      · simp only [List.length_cons]
        omega
termination_by xs.length + ys.length

theorem filter_le_length_le {xs : List (SpineEntry V)}
    (hxs : xs.Pairwise fun a b ↦ a.1 < b.1) (M : ℕ) :
    (xs.filter fun e ↦ decide (e.1 ≤ M)).length ≤ M + 1 := by
  let flt := xs.filter fun e ↦ decide (e.1 ≤ M)
  have hpw : flt.Pairwise fun a b ↦ a.1 < b.1 := hxs.filter _
  have hnd : (flt.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hpw.imp fun h ↦ Nat.ne_of_lt h
  have hsub : (flt.map Prod.fst).toFinset ⊆ Finset.range (M + 1) := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hle : e.1 ≤ M := by simpa using (List.mem_filter.mp he).2
    exact Finset.mem_range.mpr (by omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, List.toFinset_card_of_nodup hnd, List.length_map] at hcard
  exact hcard

/-- Compute `(unionMask, collMask, totalChildSize)` over child results in `O(deg)` ticks. -/
def foldChildInfoM : List (ℕ × List (SpineEntry V) × ℕ) → TimeM ℕ (ℕ × ℕ × ℕ)
  | [] => do TimeM.tick 1; pure (0, 0, 0)
  | (m, _, sz) :: rest => do
    TimeM.tick 1
    let (u, col, tot) ← foldChildInfoM rest
    pure (u ||| m, col ||| (u &&& m), sz + tot)

theorem foldChildInfoM_time (l : List (ℕ × List (SpineEntry V) × ℕ)) :
    (foldChildInfoM l).time = l.length + 1 := by
  induction l with
  | nil => simp [foldChildInfoM, TimeM.time_tick]
  | cons a rest ih =>
    rcases a with ⟨m, sp, sz⟩
    simp [foldChildInfoM, TimeM.time_bind, TimeM.time_tick, ih]
    omega

/-- Split each child's spine at `r` and fold its `< r` prefix into a finalized child of `v`. -/
def splitAndFoldChildrenM (r : ℕ) :
    List (ℕ × List (SpineEntry V) × ℕ) →
      TimeM ℕ (List (SearchTree V) × List (List (SpineEntry V) × ℕ))
  | [] => do TimeM.tick 1; pure ([], [])
  | (_, sp, sz) :: rest => do
    let (below, above) ← splitSpineM r sp
    let optD ← foldSpineAuxM none below
    let (chRest, abRest) ← splitAndFoldChildrenM r rest
    let ch' := match optD with
      | none => chRest
      | some d => d :: chRest
    pure (ch', (above, sz) :: abRest)

/-- Extract the element with maximum `sz` (second component) from a nonempty list in linear time. -/
def extractMaxBySizeM :
    List (List (SpineEntry V) × ℕ) →
      TimeM ℕ (Option ((List (SpineEntry V) × ℕ) × List (List (SpineEntry V) × ℕ)))
  | [] => do TimeM.tick 1; pure none
  | x :: xs => do
    TimeM.tick 1
    let res ← extractMaxBySizeM xs
    match res with
    | none => pure (some (x, []))
    | some (best, others) =>
      if x.2 ≥ best.2 then pure (some (x, best :: others))
      else pure (some (best, x :: others))

theorem extractMaxBySizeM_spec (l : List (List (SpineEntry V) × ℕ)) :
    (extractMaxBySizeM l).time = l.length + 1 ∧
    match (extractMaxBySizeM l).ret with
    | none => l = []
    | some (best, others) =>
      l.Perm (best :: others) ∧ ∀ p ∈ others, p.2 ≤ best.2 := by
  induction l with
  | nil =>
    simp [extractMaxBySizeM, TimeM.time_tick]
  | cons x xs ih =>
    simp only [extractMaxBySizeM, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    rcases ih with ⟨htm, hspec⟩
    cases hret : (extractMaxBySizeM xs).ret with
    | none =>
      rw [hret] at hspec
      subst hspec
      simp [htm]
    | some pair =>
      rcases pair with ⟨best, others⟩
      rw [hret] at hspec
      rcases hspec with ⟨hperm, hmax⟩
      dsimp only
      split_ifs with hge
      · simp only [TimeM.time_pure, TimeM.ret_pure, add_zero, List.length_cons]
        refine ⟨by omega, List.Perm.cons x hperm, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hge
        · exact le_trans (hmax p hp') hge
      · simp only [TimeM.time_pure, TimeM.ret_pure, add_zero, List.length_cons]
        refine ⟨by omega, (List.Perm.cons x hperm).trans (List.Perm.swap best x others), ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · omega
        · exact hmax p hp'

/-- Merge a list of non-heavy `above` spines into an accumulator spine `acc`. -/
def mergeListSpinesM (acc : List (SpineEntry V)) :
    List (List (SpineEntry V) × ℕ) → TimeM ℕ (List (SpineEntry V))
  | [] => do TimeM.tick 1; pure acc
  | (ab, _) :: rest => do
    let acc' ← mergeSpinesM acc ab
    mergeListSpinesM acc' rest

mutual
/-- Single-pass bottom-up Schäffer algorithm in `TimeM ℕ`: returns `(mask, spine, subtreeSize)`. -/
def buildSpineM : SearchTree V → TimeM ℕ (ℕ × List (SpineEntry V) × ℕ)
  | .node v cs => do
    TimeM.tick 1
    let childRes ← buildSpineListM cs
    let info := foldChildInfoM childRes
    TimeM.tick info.time
    let (u, col, totSz) := info.ret
    let r := chooseGreedyLabel u col
    let (chV, aboveList) ← splitAndFoldChildrenM r childRes
    let ext ← extractMaxBySizeM aboveList
    let mergedAbove ← match ext with
      | none => pure []
      | some ((heavyAb, _), others) => mergeListSpinesM heavyAb others
    let newMask := ((u >>> r) ||| 1) <<< r
    pure (newMask, (r, v, chV) :: mergedAbove, totSz + 1)
termination_by R => sizeOf R

/-- Process a list of child subtrees via `buildSpineM`. -/
def buildSpineListM : List (SearchTree V) → TimeM ℕ (List (ℕ × List (SpineEntry V) × ℕ))
  | [] => do TimeM.tick 1; pure []
  | c :: cs => do
    let res ← buildSpineM c
    let rest ← buildSpineListM cs
    pure (res :: rest)
termination_by cs => sizeOf cs
end

/-- Equation lemma for `buildSpineListM []`. -/
theorem buildSpineListM_nil :
    (buildSpineListM ([] : List (SearchTree V))).ret = [] ∧
    (buildSpineListM ([] : List (SearchTree V))).time = 1 := by
  simp [buildSpineListM, TimeM.time_tick]

/-- Equation lemma for `buildSpineListM (c :: cs)`. -/
theorem buildSpineListM_cons (c : SearchTree V) (cs : List (SearchTree V)) :
    (buildSpineListM (c :: cs)).ret = (buildSpineM c).ret :: (buildSpineListM cs).ret ∧
    (buildSpineListM (c :: cs)).time = (buildSpineM c).time + (buildSpineListM cs).time := by
  simp [buildSpineListM]

/-- Equation lemma for `foldChildInfoM []`. -/
theorem foldChildInfoM_nil :
    (foldChildInfoM ([] : List (ℕ × List (SpineEntry V) × ℕ))).ret = (0, 0, 0) := by
  simp [foldChildInfoM]

/-- Equation lemma for `foldChildInfoM ((m, sp, sz) :: rest)`. -/
theorem foldChildInfoM_cons (m : ℕ) (sp : List (SpineEntry V)) (sz : ℕ)
    (rest : List (ℕ × List (SpineEntry V) × ℕ)) :
    (foldChildInfoM ((m, sp, sz) :: rest)).ret =
      ((foldChildInfoM rest).ret.1 ||| m,
        (foldChildInfoM rest).ret.2.1 ||| ((foldChildInfoM rest).ret.1 &&& m),
        sz + (foldChildInfoM rest).ret.2.2) := by
  simp [foldChildInfoM]

/-- Equation lemma for `splitAndFoldChildrenM r []`. -/
theorem splitAndFoldChildrenM_nil (r : ℕ) :
    (splitAndFoldChildrenM r ([] : List (ℕ × List (SpineEntry V) × ℕ))).ret = ([], []) ∧
    (splitAndFoldChildrenM r ([] : List (ℕ × List (SpineEntry V) × ℕ))).time = 1 := by
  simp [splitAndFoldChildrenM, TimeM.time_tick]

/-- Equation lemma for `splitAndFoldChildrenM r ((m, sp, sz) :: rest)`. -/
theorem splitAndFoldChildrenM_cons (r m : ℕ) (sp : List (SpineEntry V)) (sz : ℕ)
    (rest : List (ℕ × List (SpineEntry V) × ℕ)) :
    let bel := (splitSpineM r sp).ret.1
    let ab := (splitSpineM r sp).ret.2
    let optD := (foldSpineAuxM none bel).ret
    let restRes := splitAndFoldChildrenM r rest
    (splitAndFoldChildrenM r ((m, sp, sz) :: rest)).ret =
      (match optD with | none => restRes.ret.1 | some d => d :: restRes.ret.1,
        (ab, sz) :: restRes.ret.2) ∧
    (splitAndFoldChildrenM r ((m, sp, sz) :: rest)).time =
      (splitSpineM r sp).time + (foldSpineAuxM none bel).time + restRes.time := by
  simp only [splitAndFoldChildrenM, TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure,
    TimeM.time_pure, add_zero]
  cases (foldSpineAuxM none (splitSpineM r sp).ret.1).ret <;> simp [Nat.add_assoc]

/-- Equation lemma for `buildSpineM (.node v cs)`. -/
theorem buildSpineM_node (v : V) (cs : List (SearchTree V)) :
    let childRes := (buildSpineListM cs).ret
    let info := foldChildInfoM childRes
    let (u, col, totSz) := info.ret
    let r := chooseGreedyLabel u col
    let sfRes := splitAndFoldChildrenM r childRes
    let extRes := extractMaxBySizeM sfRes.ret.2
    let mergeM : TimeM ℕ (List (SpineEntry V)) := match extRes.ret with
      | none => pure []
      | some ((heavyAb, _), others) => mergeListSpinesM heavyAb others
    (buildSpineM (.node v cs)).ret =
      (((u >>> r) ||| 1) <<< r, (r, v, sfRes.ret.1) :: mergeM.ret, totSz + 1) ∧
    (buildSpineM (.node v cs)).time =
      1 + (buildSpineListM cs).time + info.time + sfRes.time + extRes.time + mergeM.time := by
  simp only [buildSpineM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  cases (extractMaxBySizeM (splitAndFoldChildrenM
      (chooseGreedyLabel (foldChildInfoM (buildSpineListM cs).ret).ret.1
        (foldChildInfoM (buildSpineListM cs).ret).ret.2.1)
      (buildSpineListM cs).ret).ret.2).ret <;> simp <;> omega

/-- **Algorithm `RankingBasedDT` on a spanning rooted tree `R`** (`main.tex:265-276`):
runs Schäffer's bottom-up bitmask and heavy-spine-merge pass, then folds the root spine into the
optimal decision tree in `O(n)` operations. -/
def rankingBasedDTOnRooted (R : SearchTree V) : TimeM ℕ (SearchTree V) := do
  let (_, sp, _) ← buildSpineM R
  let optD ← foldSpineAuxM none sp
  pure (optD.getD (.node R.root []))

/-- Folding an empty spine returns `none`. -/
theorem foldSpineAuxM_nil :
    (foldSpineAuxM none ([] : List (SpineEntry V))).ret = none := by
  simp [foldSpineAuxM]

/-- Equation lemma for `rankingBasedDTOnRooted`. -/
theorem rankingBasedDTOnRooted_eq (R : SearchTree V) :
    (rankingBasedDTOnRooted R).ret =
      ((foldSpineAuxM none (buildSpineM R).ret.2.1).ret).getD (.node R.root []) ∧
    (rankingBasedDTOnRooted R).time =
      (buildSpineM R).time + (foldSpineAuxM none (buildSpineM R).ret.2.1).time := by
  simp [rankingBasedDTOnRooted]

/-! #### Correctness Invariant and Linear-Time Analysis of `buildSpineM` -/

/-- The component of `u` inside `{ x ∈ S | f x ≤ c }` in `T`. -/
noncomputable def belowComp (T : SimpleGraph V) (S : Finset V) (f : V → ℕ)
    (c : ℕ) (u : V) : Finset V :=
  compOf T (S.filter fun x ↦ f x ≤ c) u

/-- Characterization of `belowComp`. -/
theorem belowComp_eq (T : SimpleGraph V) (S : Finset V) (f : V → ℕ) (c : ℕ) (u : V) :
    belowComp T S f c u = compOf T (S.filter fun x ↦ f x ≤ c) u := by
  rfl

/-- The exact structural invariant of a visibility spine `sp` for `(T, R, f)`. -/
def SpineInv [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree) (R : SearchTree V)
    (f : V → ℕ) (sp : List (SpineEntry V)) : Prop :=
  sp.Pairwise (fun a b ↦ a.1 < b.1) ∧
  (∀ c, c ∈ visLabels T hT R f ↔ ∃ e ∈ sp, e.1 = c) ∧
  ∀ e ∈ sp,
    IsVisibleAt T hT R f e.2.1 ∧
    f e.2.1 = e.1 ∧
    (e.2.2.map SearchTree.verts).Nodup ∧
    (∀ d ∈ e.2.2, IsDecisionTree T d.verts d ∧ d.depth ≤ e.1) ∧
    (∀ K : Finset V,
      (K ∈ compSets T ((belowComp T R.verts f e.1 e.2.1).erase e.2.1) ∧ R.root ∉ K) ↔
      ∃ d ∈ e.2.2, d.verts = K)

/-- Characterization of `SpineInv`. -/
theorem spineInv_iff [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree} {R : SearchTree V}
    {f : V → ℕ} {sp : List (SpineEntry V)} :
    SpineInv T hT R f sp ↔
      sp.Pairwise (fun a b ↦ a.1 < b.1) ∧
      (∀ c, c ∈ visLabels T hT R f ↔ ∃ e ∈ sp, e.1 = c) ∧
      ∀ e ∈ sp,
        IsVisibleAt T hT R f e.2.1 ∧
        f e.2.1 = e.1 ∧
        (e.2.2.map SearchTree.verts).Nodup ∧
        (∀ d ∈ e.2.2, IsDecisionTree T d.verts d ∧ d.depth ≤ e.1) ∧
        (∀ K : Finset V,
          (K ∈ compSets T ((belowComp T R.verts f e.1 e.2.1).erase e.2.1) ∧ R.root ∉ K) ↔
          ∃ d ∈ e.2.2, d.verts = K) := by
  rfl

theorem root_mem_belowComp [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {R : SearchTree V} {f : V → ℕ} {u : V} (hS : IsSubtreeSet T R.verts)
    (hvis : IsVisibleAt T hT R f u) :
    R.root ∈ belowComp T R.verts f (f u) u := by
  classical
  unfold belowComp
  have huF : u ∈ R.verts.filter (fun x ↦ f x ≤ f u) :=
    Finset.mem_filter.mpr ⟨hvis.mem_verts, le_rfl⟩
  have hP_sub : treePathVerts T hT u R.root ⊆ R.verts.filter (fun x ↦ f x ≤ f u) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨treePathVerts_subset_of_isSubtreeSet hT hS hvis.mem_verts
      R.root_mem_verts hz, ?_⟩
    by_cases hzu : z = u
    · subst hzu; exact le_rfl
    · exact le_of_lt (hvis.lt_of_mem_path hz hzu)
  have hP_tree : IsSubtreeSet T (treePathVerts T hT u R.root) := by
    apply isSubtreeSet_of_path_convex hT ⟨u, left_mem_treePathVerts hT u R.root⟩
    intro x hx y hy z hz
    have h1 := treePathVerts_eq_union_of_mem hT hx
    have h2 := treePathVerts_eq_union_of_mem hT hy
    have hsub1 : treePathVerts T hT x y ⊆ treePathVerts T hT u x ∪ treePathVerts T hT u y := by
      rw [treePathVerts_symm hT u x]
      exact treePathVerts_subset_union hT x u y
    rcases Finset.mem_union.mp (hsub1 hz) with hz1 | hz2
    · rw [h1]; exact Finset.mem_union_left _ hz1
    · rw [h2]; exact Finset.mem_union_left _ hz2
  obtain ⟨K, ⟨hKm, hsubK⟩, _⟩ := existsUnique_compSets_superset hP_tree hP_sub
  rw [compOf_eq_of_mem_compSets hKm (hsubK (left_mem_treePathVerts hT u R.root))]
  exact hsubK (right_mem_treePathVerts hT u R.root)

/-- Key gap lemma: if `u` is visible at `R.root` with label `c`, and `b < c` has NO visible label
strictly between `b` and `c` (with `u_b` visible at label `b`), then the `R.root`-side component of
`belowComp(c, u) \ {u}` equals `belowComp(b, u_b)`. -/
theorem belowComp_rootSide_eq [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {R : SearchTree V} {f : V → ℕ} (hS : IsSubtreeSet T R.verts)
    (hf : IsZeroRanking T hT R.verts f)
    {u_b u_c : V} (hb : IsVisibleAt T hT R f u_b) (hc : IsVisibleAt T hT R f u_c)
    (hlt : f u_b < f u_c)
    (hgap : ∀ a ∈ visLabels T hT R f, f u_b < a → f u_c ≤ a) :
    compOf T ((belowComp T R.verts f (f u_c) u_c).erase u_c) R.root =
      belowComp T R.verts f (f u_b) u_b := by
  classical
  set Wb := belowComp T R.verts f (f u_b) u_b
  set Wc := belowComp T R.verts f (f u_c) u_c
  have hr_Wb : R.root ∈ Wb := root_mem_belowComp hS hb
  have hr_Wc : R.root ∈ Wc := root_mem_belowComp hS hc
  have hWb_sub : Wb ⊆ Wc.erase u_c := by
    have hWb_flt : Wb ⊆ R.verts.filter (fun x ↦ f x ≤ f u_c) := by
      intro x hx
      have hxF := Finset.mem_filter.mp (compOf_subset u_b hx)
      exact Finset.mem_filter.mpr ⟨hxF.1, le_of_lt (lt_of_le_of_lt hxF.2 hlt)⟩
    have hWb_tree : IsSubtreeSet T Wb :=
      isSubtreeSet_compOf (Finset.mem_filter.mpr ⟨hb.mem_verts, le_rfl⟩)
    obtain ⟨K, ⟨hKm, hWbK⟩, _⟩ := existsUnique_compSets_superset hWb_tree hWb_flt
    have hK_Wc : K = Wc := by
      have hrK : R.root ∈ K := hWbK hr_Wb
      have hWc_mem : Wc ∈ compSets T (R.verts.filter fun x ↦ f x ≤ f u_c) :=
        mem_compSets_iff.mpr ⟨u_c, Finset.mem_filter.mpr ⟨hc.mem_verts, le_rfl⟩, rfl⟩
      exact (compOf_eq_of_mem_compSets hKm hrK).symm.trans (compOf_eq_of_mem_compSets hWc_mem hr_Wc)
    intro x hx
    have hne : x ≠ u_c := by
      rintro rfl
      have := (Finset.mem_filter.mp (compOf_subset u_b hx)).2
      omega
    exact Finset.mem_erase.mpr ⟨hne, hK_Wc ▸ hWbK hx⟩
  have hWb_tree : IsSubtreeSet T Wb :=
    isSubtreeSet_compOf (Finset.mem_filter.mpr ⟨hb.mem_verts, le_rfl⟩)
  have hhr_ne : R.root ≠ u_c := (Finset.mem_erase.mp (hWb_sub hr_Wb)).1
  have hrE : R.root ∈ Wc.erase u_c := Finset.mem_erase.mpr ⟨hhr_ne, hr_Wc⟩
  set K := compOf T (Wc.erase u_c) R.root
  have hK_tree : IsSubtreeSet T K := isSubtreeSet_compOf hrE
  apply Finset.Subset.antisymm
  · -- Show every `x ∈ K` has `f x ≤ f u_b`, hence `K ⊆ Wb`.
    have hK_le : ∀ x ∈ K, f x ≤ f u_b := by
      by_contra hnot
      push Not at hnot
      obtain ⟨y, hyK, hy_max⟩ := Finset.exists_max_image K f hK_tree.nonempty
      obtain ⟨x₀, hx₀K, hx₀_gt⟩ := hnot
      have hy_gt : f u_b < f y := lt_of_lt_of_le hx₀_gt (hy_max x₀ hx₀K)
      have hyE : y ∈ Wc.erase u_c := compOf_subset R.root hyK
      have hy_ne : y ≠ u_c := (Finset.mem_erase.mp hyE).1
      have hy_Wc : y ∈ Wc := Finset.mem_of_mem_erase hyE
      have hy_flt := Finset.mem_filter.mp (compOf_subset u_c hy_Wc)
      have hy_lt : f y < f u_c := by
        rcases lt_or_eq_of_le hy_flt.2 with hlt' | heq
        · exact hlt'
        · exfalso
          obtain ⟨z, hz, hltz⟩ :=
            (isZeroRanking_iff.mp hf) y hy_flt.1 u_c hc.mem_verts hy_ne heq
          have hWc_tree : IsSubtreeSet T Wc :=
            isSubtreeSet_compOf (Finset.mem_filter.mpr ⟨hc.mem_verts, le_rfl⟩)
          have hz_Wc : z ∈ Wc := treePathVerts_subset_of_isSubtreeSet hT hWc_tree hy_Wc
            (mem_compOf_self (Finset.mem_filter.mpr ⟨hc.mem_verts, le_rfl⟩))
            ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hz).1)
          have := (Finset.mem_filter.mp (compOf_subset u_c hz_Wc)).2
          omega
      have hy_vis : IsVisibleAt T hT R f y := by
        rw [isVisibleAt_iff]
        refine ⟨hy_flt.1, fun z hz hzy ↦ ?_⟩
        have hzK : z ∈ K := treePathVerts_subset_of_isSubtreeSet hT hK_tree hyK
          (mem_compOf_self hrE) hz
        have hle := hy_max z hzK
        rcases lt_or_eq_of_le hle with hlt' | heq
        · exact hlt'
        · exfalso
          have hzS : z ∈ R.verts := (Finset.mem_filter.mp (compOf_subset u_c
            (Finset.mem_of_mem_erase (compOf_subset R.root hzK)))).1
          obtain ⟨w, hw, hwlt⟩ := (isZeroRanking_iff.mp hf) z hzS y hy_flt.1 hzy heq
          have hwK : w ∈ K := treePathVerts_subset_of_isSubtreeSet hT hK_tree hzK hyK
            ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hw).1)
          have := hy_max w hwK
          omega
      have := hgap (f y) (mem_visLabels_iff.mpr ⟨y, hy_vis, rfl⟩) hy_gt
      omega
    have hK_flt : K ⊆ R.verts.filter (fun x ↦ f x ≤ f u_b) := fun x hx ↦
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (compOf_subset u_c
          (Finset.mem_of_mem_erase (compOf_subset R.root hx)))).1,
          hK_le x hx⟩
    obtain ⟨M, ⟨hMm, hKM⟩, _⟩ := existsUnique_compSets_superset hK_tree hK_flt
    have hWb_mem : Wb ∈ compSets T (R.verts.filter fun x ↦ f x ≤ f u_b) :=
      mem_compSets_iff.mpr ⟨u_b, Finset.mem_filter.mpr ⟨hb.mem_verts, le_rfl⟩, rfl⟩
    have hMeq : M = Wb :=
      (compOf_eq_of_mem_compSets hMm (hKM (mem_compOf_self hrE))).symm.trans
        (compOf_eq_of_mem_compSets hWb_mem hr_Wb)
    exact hMeq ▸ hKM
  · obtain ⟨M, ⟨hMm, hWbM⟩, _⟩ := existsUnique_compSets_superset hWb_tree hWb_sub
    have hKm : K ∈ compSets T (Wc.erase u_c) := mem_compSets_iff.mpr ⟨R.root, hrE, rfl⟩
    have hMeq : M = K :=
      (compOf_eq_of_mem_compSets hMm (hWbM hr_Wb)).symm.trans
        (compOf_eq_of_mem_compSets hKm (mem_compOf_self hrE))
    exact hMeq ▸ hWbM

/-- Folding a prefix `pre` of a valid spine produces a valid decision tree for
`belowComp T R.verts f e_last.1 e_last.2.1` of depth `≤ e_last.1 + 1`. -/
theorem foldSpineAuxM_prefix_spec [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {R : SearchTree V} {f : V → ℕ} (hS : IsSubtreeSet T R.verts)
    (hf : IsZeroRanking T hT R.verts f)
    {sp pre suf : List (SpineEntry V)} (hsp : SpineInv T hT R f sp) (happ : pre ++ suf = sp) :
    match pre with
    | [] => (foldSpineAuxM none pre).ret = none
    | e :: es =>
      let eLast := (e :: es).getLast (by simp)
      ∃ D : SearchTree V,
        (foldSpineAuxM none (e :: es)).ret = some D ∧
        IsDecisionTree T (belowComp T R.verts f eLast.1 eLast.2.1) D ∧
        D.depth ≤ eLast.1 + 1 := by
  -- Prove a stronger invariant generalized over `acc` tracking the previous entry of `pre`.
  have hgen : ∀ (tail : List (SpineEntry V)) (prev : Option (SpineEntry V × SearchTree V)),
      (∀ e ∈ tail, e ∈ sp) →
      tail.Pairwise (fun a b ↦ a.1 < b.1) →
      (match prev with
        | none =>
          ∀ e ∈ tail.head?, e.2.1 = R.root
        | some (ePrev, Dprev) =>
          ePrev ∈ sp ∧
          IsDecisionTree T (belowComp T R.verts f ePrev.1 ePrev.2.1) Dprev ∧
          Dprev.depth ≤ ePrev.1 + 1 ∧
          ∀ e ∈ tail.head?, ePrev.1 < e.1 ∧
            ∀ a ∈ visLabels T hT R f, ePrev.1 < a → e.1 ≤ a) →
      (∀ i (hi : i + 1 < tail.length),
        ∀ a ∈ visLabels T hT R f, tail[i].1 < a → tail[i + 1].1 ≤ a) →
      match tail with
      | [] => (foldSpineAuxM (prev.map Prod.snd) tail).ret = prev.map Prod.snd
      | e :: es =>
        let eLast := (e :: es).getLast (by simp)
        ∃ D : SearchTree V,
          (foldSpineAuxM (prev.map Prod.snd) (e :: es)).ret = some D ∧
          IsDecisionTree T (belowComp T R.verts f eLast.1 eLast.2.1) D ∧
          D.depth ≤ eLast.1 + 1 := by
    intro tail
    induction tail with
    | nil =>
      intro prev _ _ _ _
      simp [foldSpineAuxM]
    | cons e rest ih =>
      intro prev hmem hpw hprev hconsec
      rcases e with ⟨c, u, ch⟩
      have he_sp : (c, u, ch) ∈ sp := hmem _ List.mem_cons_self
      obtain ⟨hu_vis, hfu, hch_nd, hch_dt, hch_cov⟩ := hsp.2.2 _ he_sp
      dsimp only at hfu hu_vis hch_nd hch_dt hch_cov
      subst hfu
      set W := belowComp T R.verts f (f u) u
      have huW : u ∈ W :=
        mem_compOf_self (by classical exact Finset.mem_filter.mpr ⟨hu_vis.mem_verts, le_rfl⟩)
      -- Build the decision tree `d` at `(f u, u, ch)`.
      let d : SearchTree V := match prev.map Prod.snd with
        | none => .node u ch
        | some dPrev => .node u (dPrev :: ch)
      have hd_dt : IsDecisionTree T W d ∧ d.depth ≤ f u + 1 := by
        cases prev with
        | none =>
          have hur : u = R.root := hprev (f u, u, ch) rfl
          have hd_eq : d = .node u ch := rfl
          rw [hd_eq]
          refine ⟨isDecisionTree_node_iff.mpr ⟨huW, ?_, hch_nd, ?_⟩, ?_⟩
          · intro c' hc'
            exact ⟨((hch_cov c'.verts).mpr ⟨c', hc', rfl⟩).1, (hch_dt c' hc').1⟩
          · intro K hK
            have hrnot : R.root ∉ K := fun h ↦
              (Finset.mem_erase.mp (subset_of_mem_compSets hK h)).1 hur.symm
            exact (hch_cov K).mp ⟨hK, hrnot⟩
          · rw [SearchTree.depth_node]
            have hle : SearchTree.depthList ch ≤ f u :=
              SearchTree.depthList_le_iff.mpr fun x hx ↦ (hch_dt x hx).2
            omega
        | some pair =>
          rcases pair with ⟨ePrev, dPrev⟩
          obtain ⟨heP_sp, hdP_dt, hdP_dep, hgapP⟩ := hprev
          obtain ⟨hP_lt, hP_gap⟩ := hgapP (f u, u, ch) rfl
          obtain ⟨huP_vis, hfuP, _, _, _⟩ := hsp.2.2 ePrev heP_sp
          rw [← hfuP] at hP_lt hP_gap hdP_dt hdP_dep
          have hrootSide : belowComp T R.verts f (f ePrev.2.1) ePrev.2.1 =
              compOf T (W.erase u) R.root :=
            (belowComp_rootSide_eq hS hf huP_vis hu_vis hP_lt hP_gap).symm
          have hr_W : R.root ∈ W := root_mem_belowComp hS hu_vis
          have hr_ne : R.root ≠ u := by
            intro h
            by_cases heq : R.root = ePrev.2.1
            · rw [← h, heq] at hP_lt; omega
            · have := huP_vis.lt_of_mem_path (right_mem_treePathVerts hT ePrev.2.1 R.root) heq
              rw [h] at this; omega
          have hrE : R.root ∈ W.erase u := Finset.mem_erase.mpr ⟨hr_ne, hr_W⟩
          have hdP_comp : dPrev.verts ∈ compSets T (W.erase u) := by
            rw [hdP_dt.verts_eq, hrootSide]
            exact mem_compSets_iff.mpr ⟨R.root, hrE, rfl⟩
          have hd_eq : d = .node u (dPrev :: ch) := rfl
          rw [hd_eq]
          refine ⟨isDecisionTree_node_iff.mpr ⟨huW, ?_, ?_, ?_⟩, ?_⟩
          · intro c' hc'
            rcases List.mem_cons.mp hc' with rfl | hc''
            · exact ⟨hdP_comp, hdP_dt.verts_eq ▸ hdP_dt⟩
            · exact ⟨((hch_cov c'.verts).mpr ⟨c', hc'', rfl⟩).1, (hch_dt c' hc'').1⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, hch_nd⟩
            intro hmem
            obtain ⟨c', hc', hc'eq⟩ := List.mem_map.mp hmem
            have hrnot := ((hch_cov c'.verts).mpr ⟨c', hc', rfl⟩).2
            rw [hc'eq, hdP_dt.verts_eq, hrootSide] at hrnot
            exact hrnot (mem_compOf_self hrE)
          · intro K hK
            by_cases hrK : R.root ∈ K
            · refine ⟨dPrev, List.mem_cons_self, ?_⟩
              rw [hdP_dt.verts_eq, hrootSide]
              exact compOf_eq_of_mem_compSets hK hrK
            · obtain ⟨c', hc', hc'eq⟩ := (hch_cov K).mp ⟨hK, hrK⟩
              exact ⟨c', List.mem_cons_of_mem _ hc', hc'eq⟩
          · rw [SearchTree.depth_node, SearchTree.depthList_cons]
            have hle : SearchTree.depthList ch ≤ f u :=
              SearchTree.depthList_le_iff.mpr fun x hx ↦ (hch_dt x hx).2
            have : dPrev.depth ≤ f u := by omega
            omega
      -- Now step `foldSpineAuxM` into `rest`.
      simp only [foldSpineAuxM, TimeM.ret_bind]
      cases rest with
      | nil =>
        simp only [foldSpineAuxM, TimeM.ret_bind, TimeM.ret_pure, List.getLast_singleton]
        exact ⟨d, rfl, hd_dt.1, hd_dt.2⟩
      | cons e₂ rest' =>
        have hpw_cons := List.pairwise_cons.mp hpw
        have hstep := ih (some ((f u, u, ch), d))
          (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hpw_cons.2
          ⟨he_sp, hd_dt.1, hd_dt.2, fun x hx ↦ by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            subst hx
            exact ⟨hpw_cons.1 e₂ List.mem_cons_self,
              hconsec 0 (by simp)⟩⟩
          (fun i hi ↦ hconsec (i + 1) (Nat.succ_lt_succ hi))
        simpa [d] using hstep
  -- Apply `hgen` to `pre` with `prev = none`.
  have hmem_pre : ∀ e ∈ pre, e ∈ sp := fun e he ↦ happ ▸ List.mem_append_left _ he
  have hpw_pre : pre.Pairwise (fun a b ↦ a.1 < b.1) := by
    have := hsp.1
    rw [← happ, List.pairwise_append] at this
    exact this.1
  have hhead : ∀ e ∈ pre.head?, e.2.1 = R.root := by
    intro e he
    cases pre with
    | nil => simp at he
    | cons e₀ pre' =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he
      have he₀_sp : e₀ ∈ sp := happ ▸ List.mem_append_left _ List.mem_cons_self
      obtain ⟨hu₀_vis, hfe₀, _, _, _⟩ := hsp.2.2 e₀ he₀_sp
      have hroot_in : f R.root ∈ visLabels T hT R f :=
        mem_visLabels_iff.mpr ⟨R.root, root_isVisibleAt T hT R f, rfl⟩
      obtain ⟨eR, heR_sp, heR_eq⟩ := (hsp.2.1 (f R.root)).mp hroot_in
      have he₀_le : e₀.1 ≤ eR.1 := by
        have hsp_eq : sp = e₀ :: (pre' ++ suf) := by simp [← happ]
        rw [hsp_eq] at heR_sp
        rcases List.mem_cons.mp heR_sp with rfl | hmem'
        · exact le_rfl
        · have hpw_sp := hsp.1
          rw [hsp_eq, List.pairwise_cons] at hpw_sp
          exact le_of_lt (hpw_sp.1 eR hmem')
      by_contra hne
      have hlt := hu₀_vis.lt_of_mem_path (right_mem_treePathVerts hT e₀.2.1 R.root) (Ne.symm hne)
      omega
  have hconsec_pre : ∀ i (hi : i + 1 < pre.length),
      ∀ a ∈ visLabels T hT R f, pre[i].1 < a → pre[i + 1].1 ≤ a := by
    intro i hi a ha hlt
    obtain ⟨eA, heA_sp, rfl⟩ := (hsp.2.1 a).mp ha
    obtain ⟨k, hk, heA_eq⟩ := List.getElem_of_mem heA_sp
    have hget : ∀ j (hj : j < pre.length),
        sp[j]'(by rw [← happ, List.length_append]; omega) = pre[j] := by
      intro j hj
      simp [← happ, List.getElem_append_left hj]
    have hpw_get := List.pairwise_iff_getElem.mp hsp.1
    have hki : i < k := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hklt
      · rw [hget k (by omega)] at heA_eq; rw [heA_eq] at hlt; omega
      · have := hpw_get k i hk (by rw [← happ, List.length_append]; omega) hklt
        rw [heA_eq, hget i (by omega)] at this
        omega
    have hk_ge : i + 1 ≤ k := by omega
    rcases eq_or_lt_of_le hk_ge with rfl | hlt2
    · rw [hget (i + 1) hi] at heA_eq; rw [heA_eq]
    · have := hpw_get (i + 1) k (by rw [← happ, List.length_append]; omega) hk hlt2
      rw [hget (i + 1) hi, heA_eq] at this
      exact le_of_lt this
  cases pre with
  | nil => exact hgen [] none hmem_pre hpw_pre hhead hconsec_pre
  | cons e es => exact hgen (e :: es) none hmem_pre hpw_pre hhead hconsec_pre

/-- Full spine folding yields a valid decision tree for all of `R.verts`. -/
theorem foldSpineAuxM_full_spec [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {R : SearchTree V} {f : V → ℕ} (hS : IsSubtreeSet T R.verts)
    (hf : IsZeroRanking T hT R.verts f) {sp : List (SpineEntry V)}
    (hsp : SpineInv T hT R f sp) :
    ∃ D : SearchTree V,
      (foldSpineAuxM none sp).ret = some D ∧
      IsDecisionTree T R.verts D ∧
      D.depth ≤ (sp.getLast (by
        intro hnil
        have hroot := (hsp.2.1 (f R.root)).mp
          (mem_visLabels_iff.mpr ⟨R.root, root_isVisibleAt T hT R f, rfl⟩)
        obtain ⟨e₀, he₀, _⟩ := hroot
        rw [hnil] at he₀; simp at he₀)).1 + 1 := by
  have hsp_ne : sp ≠ [] := by
    intro hnil
    obtain ⟨e₀, he₀, _⟩ := (hsp.2.1 (f R.root)).mp
      (mem_visLabels_iff.mpr ⟨R.root, root_isVisibleAt T hT R f, rfl⟩)
    rw [hnil] at he₀; simp at he₀
  have hpref := foldSpineAuxM_prefix_spec hS hf hsp (List.append_nil sp)
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hsp_ne
  obtain ⟨D, hret, hdt, hdep⟩ := hpref
  set eLast := (a :: rest).getLast (by simp)
  have heL_sp : eLast ∈ a :: rest := List.getLast_mem _
  obtain ⟨huL_vis, hfuL, _, _, _⟩ := hsp.2.2 eLast heL_sp
  -- Show `belowComp T R.verts f eLast.1 eLast.2.1 = R.verts` since `eLast.1` is max label in `R`.
  have hmax_all : ∀ x ∈ R.verts, f x ≤ eLast.1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨y, hyR, hy_max⟩ := Finset.exists_max_image R.verts f hS.nonempty
    obtain ⟨x₀, hx₀R, hx₀_gt⟩ := hnot
    have hy_gt : eLast.1 < f y := lt_of_lt_of_le hx₀_gt (hy_max x₀ hx₀R)
    have hy_vis : IsVisibleAt T hT R f y := by
      rw [isVisibleAt_iff]
      refine ⟨hyR, fun z hz hzy ↦ ?_⟩
      have hzR := treePathVerts_subset_of_isSubtreeSet hT hS hyR R.root_mem_verts hz
      rcases lt_or_eq_of_le (hy_max z hzR) with hlt' | heq
      · exact hlt'
      · exfalso
        obtain ⟨w, hw, hwlt⟩ := (isZeroRanking_iff.mp hf) z hzR y hyR hzy heq
        have hwR := treePathVerts_subset_of_isSubtreeSet hT hS hzR hyR
          ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hw).1)
        have := hy_max w hwR
        omega
    obtain ⟨eY, heY_sp, heY_eq⟩ := (hsp.2.1 (f y)).mp (mem_visLabels_iff.mpr ⟨y, hy_vis, rfl⟩)
    have hle : eY.1 ≤ eLast.1 := by
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem heY_sp
      have hlast_eq : eLast = (a :: rest)[(a :: rest).length - 1]'(by simp) := by
        simp [eLast, List.getLast_eq_getElem]
      rw [hlast_eq, ← hkeq]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with heq | hlt'
      · simp [heq]
      · exact le_of_lt (List.pairwise_iff_getElem.mp hsp.1 k ((a :: rest).length - 1) hk
          (by simp) hlt')
    omega
  have hW_eq : belowComp T R.verts f eLast.1 eLast.2.1 = R.verts := by
    unfold belowComp
    have hflt : (R.verts.filter fun x ↦ f x ≤ eLast.1) = R.verts := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hmax_all x
    rw [hflt]
    ext x
    simp only [mem_compOf_iff]
    exact ⟨fun h ↦ h.2.1, fun hx ↦ ⟨huL_vis.mem_verts, hx,
      hS.connected.preconnected ⟨eLast.2.1, huL_vis.mem_verts⟩ ⟨x, hx⟩⟩⟩
  rw [hW_eq] at hdt
  exact ⟨D, hret, hdt, hdep⟩

/-- Helper arithmetic lemma for heavy-child log-size telescope:
if `sz = 1 + ∑ sz_j` and every `sz_j ≤ sz_max` (`d ≥ 1` children), then
`Nat.log 2 sz ≤ Nat.log 2 sz_max + d`. -/
theorem nat_log_le_add_deg {sz sz_max d : ℕ} (hd : 1 ≤ d) (hmax : 1 ≤ sz_max)
    (hsz : sz ≤ 1 + d * sz_max) : Nat.log 2 sz ≤ Nat.log 2 sz_max + d := by
  rcases Nat.eq_zero_or_pos sz with rfl | hsz_pos
  · simp
  have h1 : d + 1 ≤ 2 ^ d := by
    clear hsz hsz_pos
    induction d with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have := ih hk
        rw [pow_succ']
        omega
  have h2 : sz ≤ 2 ^ d * sz_max := by nlinarith
  have h3 : sz < 2 ^ (Nat.log 2 sz_max + 1 + d) := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) sz_max
    rw [pow_add]
    calc sz ≤ 2 ^ d * sz_max := h2
      _ = sz_max * 2 ^ d := Nat.mul_comm _ _
      _ < 2 ^ (Nat.log 2 sz_max + 1) * 2 ^ d := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
  exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr
    (by simpa [Nat.add_right_comm] using h3))

/-- Merging a list of pairwise label-disjoint sorted spines into `acc` takes at most
`∑ (2 * (Nat.log 2 sz + 1) + 1) + 1` ticks. -/
theorem mergeListSpinesM_spec (acc : List (SpineEntry V))
    (rest : List (List (SpineEntry V) × ℕ))
    (hacc : acc.Pairwise fun a b ↦ a.1 < b.1)
    (hrest_pw : ∀ p ∈ rest, p.1.Pairwise fun a b ↦ a.1 < b.1)
    (hrest_le : ∀ p ∈ rest, ∀ e ∈ p.1, e.1 ≤ Nat.log 2 p.2)
    (hdisj_acc : ∀ p ∈ rest, ∀ a ∈ acc, ∀ b ∈ p.1, a.1 ≠ b.1)
    (hdisj_rest : rest.Pairwise fun p₁ p₂ ↦ ∀ a ∈ p₁.1, ∀ b ∈ p₂.1, a.1 ≠ b.1) :
    let res := mergeListSpinesM acc rest
    res.ret.Pairwise (fun a b ↦ a.1 < b.1) ∧
    (∀ e, e ∈ res.ret ↔ e ∈ acc ∨ ∃ p ∈ rest, e ∈ p.1) ∧
    res.ret.length = acc.length + (rest.map fun p ↦ p.1.length).sum ∧
    res.time ≤ (rest.map fun p ↦ 2 * (Nat.log 2 p.2 + 1) + 1).sum + 1 := by
  induction rest generalizing acc with
  | nil =>
    simp [mergeListSpinesM, TimeM.time_tick, hacc]
  | cons p rest ih =>
    rcases p with ⟨ab, sz⟩
    rw [List.pairwise_cons] at hdisj_rest
    have hab_pw := hrest_pw (ab, sz) List.mem_cons_self
    have hab_le := hrest_le (ab, sz) List.mem_cons_self
    have hda := hdisj_acc (ab, sz) List.mem_cons_self
    have hm := mergeSpinesM_spec acc ab hacc hab_pw hda (Nat.log 2 sz) hab_le
    set acc' := (mergeSpinesM acc ab).ret
    have hflt_le : (acc.filter fun e ↦ decide (e.1 ≤ Nat.log 2 sz)).length ≤ Nat.log 2 sz + 1 :=
      filter_le_length_le hacc (Nat.log 2 sz)
    have hab_len : ab.length ≤ Nat.log 2 sz + 1 := by
      have hflt_eq : (ab.filter fun e ↦ decide (e.1 ≤ Nat.log 2 sz)) = ab := by
        rw [List.filter_eq_self]
        intro e he; exact decide_eq_true (hab_le e he)
      rw [← hflt_eq]
      exact filter_le_length_le hab_pw (Nat.log 2 sz)
    have hdisj_acc' : ∀ q ∈ rest, ∀ a ∈ acc', ∀ b ∈ q.1, a.1 ≠ b.1 := by
      intro q hq a ha b hb
      rcases (hm.2.1 a).mp ha with ha_acc | ha_ab
      · exact hdisj_acc q (List.mem_cons_of_mem _ hq) a ha_acc b hb
      · exact hdisj_rest.1 q hq a ha_ab b hb
    have hih := ih acc' hm.1 (fun q hq ↦ hrest_pw q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hrest_le q (List.mem_cons_of_mem _ hq)) hdisj_acc' hdisj_rest.2
    simp only [mergeListSpinesM, TimeM.ret_bind, TimeM.time_bind, List.map_cons, List.sum_cons]
    refine ⟨hih.1, ?_, ?_, ?_⟩
    · intro e
      rw [hih.2.1 e, hm.2.1 e]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto
    · rw [hih.2.2.1, hm.2.2.1]; omega
    · have h1 := hm.2.2.2
      have h2 := hih.2.2.2
      dsimp only [acc'] at h2
      omega

/-- Closed components of a visible vertex `u ∈ c.verts` with label `k > f v` do not change when
passing from child `c` up to parent `.node v cs`. -/
theorem belowComp_above_closed_iff [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {v : V} {cs : List (SearchTree V)}
    (hR : IsSpanningRootedTree T S (.node v cs)) {c : SearchTree V} (hc : c ∈ cs)
    {f : V → ℕ} {u : V} (hu : u ∈ c.verts) (hfu : f v < f u)
    (hagree : ∀ x ∈ c.verts, f x = f x) :
    ∀ K : Finset V,
      (K ∈ compSets T ((belowComp T S f (f u) u).erase u) ∧ v ∉ K) ↔
      (K ∈ compSets T ((belowComp T c.verts f (f u) u).erase u) ∧ c.root ∉ K) := by
  classical
  have _ := hagree
  obtain ⟨hvS, hcs, _, _⟩ := hR.node_spec hT
  obtain ⟨hadj, hcK, hcSpan⟩ := hcs c hc
  have hS := hR.isSubtreeSet
  have hcTree := hcSpan.isSubtreeSet
  have hcSub : c.verts ⊆ S := (subset_of_mem_compSets hcK).trans (Finset.erase_subset v S)
  set Wb := belowComp T S f (f u) u
  set Ws := belowComp T c.verts f (f u) u
  have huS : u ∈ S := hcSub hu
  have hu_ne_v : u ≠ v := (Finset.mem_erase.mp (subset_of_mem_compSets hcK hu)).1
  have huFb : u ∈ S.filter (fun x ↦ f x ≤ f u) := Finset.mem_filter.mpr ⟨huS, le_rfl⟩
  have huFs : u ∈ c.verts.filter (fun x ↦ f x ≤ f u) := Finset.mem_filter.mpr ⟨hu, le_rfl⟩
  have hWb_tree : IsSubtreeSet T Wb := isSubtreeSet_compOf huFb
  have hWs_tree : IsSubtreeSet T Ws := isSubtreeSet_compOf huFs
  have hWs_sub_Wb : Ws ⊆ Wb := by
    have hflt : Ws ⊆ S.filter (fun x ↦ f x ≤ f u) := fun x hx ↦
      Finset.mem_filter.mpr ⟨hcSub (Finset.mem_filter.mp (compOf_subset u hx)).1,
        (Finset.mem_filter.mp (compOf_subset u hx)).2⟩
    obtain ⟨M, ⟨hMm, hWsM⟩, _⟩ := existsUnique_compSets_superset hWs_tree hflt
    have hWb_mem : Wb ∈ compSets T (S.filter fun x ↦ f x ≤ f u) :=
      mem_compSets_iff.mpr ⟨u, huFb, rfl⟩
    have hMeq : M = Wb :=
      (compOf_eq_of_mem_compSets hMm (hWsM (mem_compOf_self huFs))).symm.trans
        (compOf_eq_of_mem_compSets hWb_mem (mem_compOf_self huFb))
    exact hMeq ▸ hWsM
  have hWb_inter : Wb ∩ c.verts = Ws := by
    apply Finset.Subset.antisymm
    · have hinter_tree : IsSubtreeSet T (Wb ∩ c.verts) :=
        isSubtreeSet_inter hT hWb_tree hcTree ⟨u, Finset.mem_inter.mpr ⟨mem_compOf_self huFb, hu⟩⟩
      have hflt : Wb ∩ c.verts ⊆ c.verts.filter (fun x ↦ f x ≤ f u) := fun x hx ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).2,
          (Finset.mem_filter.mp (compOf_subset u (Finset.mem_inter.mp hx).1)).2⟩
      obtain ⟨M, ⟨hMm, hIM⟩, _⟩ := existsUnique_compSets_superset hinter_tree hflt
      have hWs_mem : Ws ∈ compSets T (c.verts.filter fun x ↦ f x ≤ f u) :=
        mem_compSets_iff.mpr ⟨u, huFs, rfl⟩
      have hMeq : M = Ws :=
        (compOf_eq_of_mem_compSets hMm
          (hIM (Finset.mem_inter.mpr ⟨mem_compOf_self huFb, hu⟩))).symm.trans
          (compOf_eq_of_mem_compSets hWs_mem (mem_compOf_self huFs))
      exact hMeq ▸ hIM
    · intro x hx
      exact Finset.mem_inter.mpr ⟨hWs_sub_Wb hx, (Finset.mem_filter.mp (compOf_subset u hx)).1⟩
  have hfwd : ∀ K, K ∈ compSets T (Wb.erase u) → v ∉ K →
      K ∈ compSets T (Ws.erase u) ∧ c.root ∉ K := by
    intro K hK hvnotK
    have hKtree := isSubtreeSet_of_mem_compSets hK
    obtain ⟨w, ⟨hwK, hadj_uw⟩, _⟩ :=
      existsUnique_adj_of_mem_compSets_erase hT hWb_tree (mem_compOf_self huFb) hK
    have hw_ne_v : w ≠ v := fun h ↦ hvnotK (h ▸ hwK)
    have hwS : w ∈ S := (Finset.mem_filter.mp
      (compOf_subset u (Finset.mem_of_mem_erase (subset_of_mem_compSets hK hwK)))).1
    have hwE : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hw_ne_v, hwS⟩
    have hw_in_c : w ∈ c.verts := by
      have hreach : (T.induce ((S.erase v : Finset V) : Set V)).Reachable
          ⟨u, subset_of_mem_compSets hcK hu⟩ ⟨w, hwE⟩ := SimpleGraph.Adj.reachable hadj_uw
      have hw_comp : w ∈ compOf T (S.erase v) u :=
        mem_compOf_iff.mpr ⟨subset_of_mem_compSets hcK hu, hwE, hreach⟩
      rwa [compOf_eq_of_mem_compSets hcK hu] at hw_comp
    have hK_sub_E : K ⊆ S.erase v := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hvnotK (h ▸ hx), (Finset.mem_filter.mp
        (compOf_subset u (Finset.mem_of_mem_erase (subset_of_mem_compSets hK hx)))).1⟩
    obtain ⟨Mc, ⟨hMcm, hKMc⟩, _⟩ := existsUnique_compSets_superset hKtree hK_sub_E
    have hMc_eq : Mc = c.verts :=
      (compOf_eq_of_mem_compSets hMcm (hKMc hwK)).symm.trans (compOf_eq_of_mem_compSets hcK hw_in_c)
    have hK_sub_c : K ⊆ c.verts := hMc_eq ▸ hKMc
    have hK_sub_Ws : K ⊆ Ws.erase u := fun x hx ↦ by
      have hxE := subset_of_mem_compSets hK hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxE).1,
        hWb_inter ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hxE, hK_sub_c hx⟩⟩
    obtain ⟨Ms, ⟨hMsm, hKMs⟩, _⟩ := existsUnique_compSets_superset hKtree hK_sub_Ws
    have hMs_sub_Wb : Ms ⊆ Wb.erase u := fun x hx ↦ by
      have hxE := subset_of_mem_compSets hMsm hx
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hxE).1, hWs_sub_Wb (Finset.mem_of_mem_erase hxE)⟩
    obtain ⟨Mb, ⟨hMbm, hMsMb⟩, _⟩ :=
      existsUnique_compSets_superset (isSubtreeSet_of_mem_compSets hMsm) hMs_sub_Wb
    have hMb_eq : Mb = K :=
      (compOf_eq_of_mem_compSets hMbm (hMsMb (hKMs hwK))).symm.trans
        (compOf_eq_of_mem_compSets hK hwK)
    have hMs_eq : Ms = K := Finset.Subset.antisymm (hMb_eq ▸ hMsMb) hKMs
    refine ⟨hMs_eq ▸ hMsm, ?_⟩
    intro hcrK
    have hv_Wb : v ∈ Wb := by
      have hcr_Wb : c.root ∈ Wb := Finset.mem_of_mem_erase (subset_of_mem_compSets hK hcrK)
      have hv_flt : v ∈ S.filter (fun x ↦ f x ≤ f u) := Finset.mem_filter.mpr ⟨hvS, le_of_lt hfu⟩
      have hr1 := (mem_compOf_iff.mp hcr_Wb).2.2
      exact mem_compOf_iff.mpr ⟨huFb, hv_flt, hr1.trans (SimpleGraph.Adj.reachable hadj.symm)⟩
    have hv_WbE : v ∈ Wb.erase u := Finset.mem_erase.mpr ⟨hu_ne_v.symm, hv_Wb⟩
    have hv_in_K : v ∈ compOf T (Wb.erase u) c.root := mem_compOf_iff.mpr
      ⟨subset_of_mem_compSets hK hcrK, hv_WbE, SimpleGraph.Adj.reachable hadj.symm⟩
    rw [compOf_eq_of_mem_compSets hK hcrK] at hv_in_K
    exact hvnotK hv_in_K
  intro K
  constructor
  · rintro ⟨hK, hvnotK⟩; exact hfwd K hK hvnotK
  · rintro ⟨hK, hcrnotK⟩
    have hKtree := isSubtreeSet_of_mem_compSets hK
    have hK_sub_Wb : K ⊆ Wb.erase u := fun x hx ↦ by
      have hxE := subset_of_mem_compSets hK hx
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hxE).1, hWs_sub_Wb (Finset.mem_of_mem_erase hxE)⟩
    obtain ⟨Kb, ⟨hKbm, hKKb⟩, _⟩ := existsUnique_compSets_superset hKtree hK_sub_Wb
    have hvnotKb : v ∉ Kb := by
      intro hvKb
      obtain ⟨y, hyK⟩ := hKtree.nonempty
      have hy_c : y ∈ c.verts := (Finset.mem_filter.mp
        (compOf_subset u (Finset.mem_of_mem_erase (subset_of_mem_compSets hK hyK)))).1
      have hP_sub : treePathVerts T hT y v ⊆ Kb :=
        treePathVerts_subset_of_isSubtreeSet hT (isSubtreeSet_of_mem_compSets hKbm) (hKKb hyK) hvKb
      have hPc_sub : treePathVerts T hT y c.root ⊆ Ws.erase u := fun z hz ↦ by
        have hzKb : z ∈ Kb :=
          hP_sub ((treePathVerts_child_to_root hT hR hc hy_c).symm ▸ Finset.mem_insert_of_mem hz)
        have hz_c : z ∈ c.verts :=
          treePathVerts_subset_of_isSubtreeSet hT hcTree hy_c c.root_mem_verts hz
        have hzE := subset_of_mem_compSets hKbm hzKb
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzE).1,
          hWb_inter ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hzE, hz_c⟩⟩
      have hPc_tree : IsSubtreeSet T (treePathVerts T hT y c.root) := by
        apply isSubtreeSet_of_path_convex hT ⟨y, left_mem_treePathVerts hT y c.root⟩
        intro a ha b hb z hz
        have h1 := treePathVerts_eq_union_of_mem hT ha
        have h2 := treePathVerts_eq_union_of_mem hT hb
        have hsub1 : treePathVerts T hT a b ⊆ treePathVerts T hT y a ∪ treePathVerts T hT y b := by
          rw [treePathVerts_symm hT y a]; exact treePathVerts_subset_union hT a y b
        rcases Finset.mem_union.mp (hsub1 hz) with hz1 | hz2
        · rw [h1]; exact Finset.mem_union_left _ hz1
        · rw [h2]; exact Finset.mem_union_left _ hz2
      obtain ⟨M, ⟨hMm, hPcM⟩, _⟩ := existsUnique_compSets_superset hPc_tree hPc_sub
      have hMeq : M = K :=
        (compOf_eq_of_mem_compSets hMm (hPcM (left_mem_treePathVerts hT y c.root))).symm.trans
          (compOf_eq_of_mem_compSets hK hyK)
      exact hcrnotK (hMeq ▸ hPcM (right_mem_treePathVerts hT y c.root))
    have hKb_s := (hfwd Kb hKbm hvnotKb).1
    obtain ⟨y, hyK⟩ := hKtree.nonempty
    have hKeq : K = Kb :=
      (compOf_eq_of_mem_compSets hK hyK).symm.trans (compOf_eq_of_mem_compSets hKb_s (hKKb hyK))
    exact ⟨hKeq ▸ hKbm, hKeq ▸ hvnotKb⟩

end LinearTimeSpineAlgorithm

end Papers.arxiv_2504_17887
