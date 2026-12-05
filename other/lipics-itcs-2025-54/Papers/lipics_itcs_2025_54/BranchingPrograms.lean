module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ReadOnce
public import CslibFrontier.Computability.Circuit.Support
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Once-appearance, read-`k`, OBDD, and partial branching programs

This module develops the branching-program size measures and structural classes used in the
formalization of *Partial Minimum Branching Program Size Problem Is ETH-Hard*
(`lipics-itcs-2025-54`):

* Non-sink (query) node count `nonSinkSize` and query-label sets (`queryNodes`, `queryVars`).
* Once-appearance branching programs (`IsOnceAppearance`, oaBP), read-`k` branching programs
  (`IsReadK`, `k`-BP), and ordered binary decision diagrams (`IsOBDD`, `ExistsOBDD`, OBDD).
* Essential-variable lower bounds and collapse of `BP`, `k`-BP (`k ≥ 1`), and `OBDD` of
  non-sink size at most `m` to oaBP on `m`-variable functions depending on all `m` variables.
* Proposition 6 (`proposition6_readOnceFormula_to_oaBP`) and Proposition 7
  (`proposition7_oaBP_not_readOnceFormula`).
* Partial branching programs (`PartialBP`) with outputs in `Option Bool` (`{0, 1, *}`).
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean

public section

/-! ### Step inspection, query nodes, and non-sink size -/

/-- Extract the raw action at node `v : Fin n`, returning successors in `Fin v.1` (witnessing
strict topological decrease). -/
@[expose] def nodesStepLt {ι α : Type*} :
    {n : ℕ} → BranchingProgram.Nodes ι α n → (v : Fin n) →
      BranchingProgram.Step ι α (Fin v.1)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases step (fun u => nodesStepLt P u) v

@[simp] theorem nodesStepLt_node_last {ι α : Type*} {n : ℕ}
    (P : BranchingProgram.Nodes ι α n) (step : BranchingProgram.Step ι α (Fin n)) :
    nodesStepLt (P.node step) (Fin.last n) = step := by
  simp [nodesStepLt, Fin.lastCases_last]

@[simp] theorem nodesStepLt_node_castSucc {ι α : Type*} {n : ℕ}
    (P : BranchingProgram.Nodes ι α n) (step : BranchingProgram.Step ι α (Fin n))
    (u : Fin n) :
    nodesStepLt (P.node step) u.castSucc = nodesStepLt P u := by
  simp [nodesStepLt, Fin.lastCases_castSucc]

theorem eval_eq_nodesStepLt {ι α : Type*} {n : ℕ}
    (P : BranchingProgram.Nodes ι α n) (x : ι → α) (v : Fin n) :
    P.eval x v = match nodesStepLt P v with
      | .sink b => b
      | .branch i next => P.eval x ((next (x i)).castLE (Nat.le_of_lt v.isLt)) := by
  induction P with
  | empty => exact v.elim0
  | @node m Q step ih =>
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [BranchingProgram.Nodes.eval]
      | branch i next =>
        simp only [BranchingProgram.Nodes.eval_node_last_branch, nodesStepLt_node_last]
        rw [show ((next (x i)).castLE (Nat.le_of_lt (Fin.last m).isLt) : Fin (m + 1)) =
          (next (x i)).castSucc from Fin.ext rfl, BranchingProgram.Nodes.eval_node_castSucc]
    | cast u =>
      simp only [BranchingProgram.Nodes.eval_node_castSucc, nodesStepLt_node_castSucc]
      rw [ih u]
      cases nodesStepLt Q u with
      | sink b => simp
      | branch i next =>
        simp only
        rw [show ((next (x i)).castLE (Nat.le_of_lt u.castSucc.isLt) : Fin (m + 1)) =
          ((next (x i)).castLE (Nat.le_of_lt u.isLt)).castSucc from Fin.ext rfl,
          BranchingProgram.Nodes.eval_node_castSucc]

/-- Number of non-sink (query) nodes in a `BranchingProgram.Nodes` sequence. -/
@[expose] def nodesNonSinkSize {ι α : Type*} : {n : ℕ} → BranchingProgram.Nodes ι α n → ℕ
  | _, .empty => 0
  | _, .node P (.sink _) => nodesNonSinkSize P
  | _, .node P (.branch _ _) => nodesNonSinkSize P + 1

/-- Number of non-sink (query) nodes in a `BranchingProgram`. -/
@[expose] def nonSinkSize {ι α : Type*} (P : BranchingProgram ι α) : ℕ :=
  nodesNonSinkSize P.nodes

@[simp] theorem nonSinkSize_const (ι α : Type*) (b : Bool) :
    nonSinkSize (BranchingProgram.const ι α b) = 0 := by
  simp [nonSinkSize, BranchingProgram.const, nodesNonSinkSize]

/-- Whether node `v` is a query node querying coordinate `i`. -/
@[expose] def QueriesAt {ι α : Type*} {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (v : Fin n) (i : ι) : Prop :=
  ∃ next, nodesStepLt P v = .branch i next

theorem queriesAt_iff_exists {ι α : Type*} {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (v : Fin n) (i : ι) :
    QueriesAt P v i ↔ ∃ next, nodesStepLt P v = .branch i next :=
  Iff.rfl

/-- Boolean test for whether a branching-program step is a query (non-sink). -/
@[expose] def isQueryStep {ι α Node : Type*} : BranchingProgram.Step ι α Node → Bool
  | .sink _ => false
  | .branch _ _ => true

@[simp] theorem isQueryStep_sink {ι α Node : Type*} (b : Bool) :
    isQueryStep (.sink b : BranchingProgram.Step ι α Node) = false :=
  rfl

@[simp] theorem isQueryStep_branch {ι α Node : Type*} (i : ι) (next : α → Node) :
    isQueryStep (.branch i next : BranchingProgram.Step ι α Node) = true :=
  rfl

/-- The finset of query nodes in `P`. -/
@[expose] def queryNodes {ι α : Type*} {n : ℕ} (P : BranchingProgram.Nodes ι α n) : Finset (Fin n)
  :=
  Finset.univ.filter fun v => isQueryStep (nodesStepLt P v)

@[simp] theorem mem_queryNodes {ι α : Type*} {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (v : Fin n) : v ∈ queryNodes P ↔ isQueryStep (nodesStepLt P v) = true := by
  simp [queryNodes]

theorem mem_queryNodes_iff {ι α : Type*} {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    {v : Fin n} : v ∈ queryNodes P ↔ ∃ i, QueriesAt P v i := by
  rw [mem_queryNodes]
  cases h : nodesStepLt P v <;> simp [isQueryStep, QueriesAt, h]

theorem card_queryNodes_eq_nodesNonSinkSize {ι α : Type*} :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n), (queryNodes P).card = nodesNonSinkSize P
  | _, .empty => by
    dsimp [nodesNonSinkSize]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun v _ => v.elim0
  | m + 1, .node P step => by
    cases step with
    | sink b =>
      have hsplit : queryNodes (.node P (.sink b)) = (queryNodes P).map Fin.castSuccEmb := by
        ext v
        induction v using Fin.lastCases with
        | last =>
          simp only [mem_queryNodes, nodesStepLt_node_last, isQueryStep, Finset.mem_map,
            Fin.castSuccEmb_apply]
          constructor
          · intro h; exact absurd h (by decide)
          · rintro ⟨u, _, hu⟩; exact absurd hu (Fin.castSucc_ne_last u)
        | cast u =>
          simp only [mem_queryNodes, nodesStepLt_node_castSucc, Finset.mem_map,
            Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
      rw [hsplit, Finset.card_map, card_queryNodes_eq_nodesNonSinkSize P, nodesNonSinkSize]
    | branch i next =>
      have hsplit : queryNodes (.node P (.branch i next)) =
          (queryNodes P).map Fin.castSuccEmb ∪ {Fin.last m} := by
        ext v
        induction v using Fin.lastCases with
        | last =>
          simp [mem_queryNodes, nodesStepLt_node_last, isQueryStep]
        | cast u =>
          simp only [Finset.mem_union, mem_queryNodes, nodesStepLt_node_castSucc,
            Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
            Finset.mem_singleton, Fin.castSucc_ne_last, or_false]
      have hdisj : Disjoint ((queryNodes P).map Fin.castSuccEmb) {Fin.last m} := by
        simp only [Finset.disjoint_singleton_right, Finset.mem_map, Fin.castSuccEmb_apply]
        rintro ⟨u, _, hu⟩
        exact Fin.castSucc_ne_last u hu
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map,
        Finset.card_singleton, card_queryNodes_eq_nodesNonSinkSize P, nodesNonSinkSize]

/-- The finset of variables queried anywhere in `P`. -/
@[expose] def queryVars {ι α : Type*} [DecidableEq ι] :
    {n : ℕ} → BranchingProgram.Nodes ι α n → Finset ι
  | _, .empty => ∅
  | _, .node P (.sink _) => queryVars P
  | _, .node P (.branch i _) => insert i (queryVars P)

theorem mem_queryVars_iff {ι α : Type*} [DecidableEq ι] :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) {i : ι},
      i ∈ queryVars P ↔ ∃ v, QueriesAt P v i
  | _, .empty, _ => by simp [queryVars, QueriesAt]
  | _, .node P step, i => by
    constructor
    · intro hi
      cases step with
      | sink b =>
        obtain ⟨u, next, hu⟩ := (mem_queryVars_iff P).mp hi
        exact ⟨u.castSucc, next, by simpa⟩
      | branch j next =>
        rcases Finset.mem_insert.mp hi with rfl | hj
        · exact ⟨Fin.last _, next, nodesStepLt_node_last _ _⟩
        · obtain ⟨u, next', hu⟩ := (mem_queryVars_iff P).mp hj
          exact ⟨u.castSucc, next', by simpa⟩
    · rintro ⟨v, next', hv⟩
      induction v using Fin.lastCases with
      | last =>
        rw [nodesStepLt_node_last] at hv
        cases hv
        simp [queryVars]
      | cast u =>
        rw [nodesStepLt_node_castSucc] at hv
        have hu : i ∈ queryVars P := (mem_queryVars_iff P).mpr ⟨u, next', hv⟩
        cases step <;> simp [queryVars, hu]

theorem card_queryVars_le_nodesNonSinkSize {ι α : Type*} [DecidableEq ι] :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n), (queryVars P).card ≤ nodesNonSinkSize P
  | _, .empty => le_rfl
  | _, .node P (.sink _) => card_queryVars_le_nodesNonSinkSize P
  | _, .node P (.branch _ _) =>
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (card_queryVars_le_nodesNonSinkSize P) 1)

theorem eval_eq_of_eq_on_queryVars {ι α : Type*} [DecidableEq ι] :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) {x y : ι → α},
      (∀ i ∈ queryVars P, x i = y i) → (v : Fin n) →
      P.eval x v = P.eval y v
  | _, .empty, _, _, _, v => v.elim0
  | _, .node P step, x, y, h, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp
      | branch i next =>
        simp only [BranchingProgram.Nodes.eval_node_last_branch]
        have hi : x i = y i := h i (by simp [queryVars])
        rw [hi]
        exact eval_eq_of_eq_on_queryVars P (fun j hj => h j (by simp [queryVars, hj])) _
    | cast u =>
      simp only [BranchingProgram.Nodes.eval_node_castSucc]
      have hsub : ∀ j ∈ queryVars P, x j = y j := fun j hj => by
        apply h
        cases step <;> simp [queryVars, hj]
      exact eval_eq_of_eq_on_queryVars P hsub u

/-- If `P.eval` is essential at coordinate `i` (`i : Fin m`), then `i` must be queried at some
node in `P`. -/
theorem mem_queryVars_of_essentialAt {m : ℕ} (P : BranchingProgram (Fin m) Bool)
    {i : Fin m} (hi : EssentialAt P.eval i) : i ∈ queryVars P.nodes := by
  by_contra hnot
  obtain ⟨x, y, hdiff, hne⟩ := hi
  apply hne
  exact eval_eq_of_eq_on_queryVars P.nodes
    (fun j hj => hdiff j (fun hji => hnot (hji ▸ hj))) P.start

theorem le_nonSinkSize_of_forall_essentialAt {m : ℕ} (P : BranchingProgram (Fin m) Bool)
    (hess : ∀ i : Fin m, EssentialAt P.eval i) : m ≤ nonSinkSize P := by
  have huniv : queryVars P.nodes = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i => mem_queryVars_of_essentialAt P (hess i)
  have hcard : (queryVars P.nodes).card = m := by simp [huniv]
  calc m = (queryVars P.nodes).card := hcard.symm
    _ ≤ nodesNonSinkSize P.nodes := card_queryVars_le_nodesNonSinkSize P.nodes

/-! ### Once-appearance, read-`k`, and OBDD predicates -/

/-- A branching program is *once-appearance* (oaBP) if no two distinct query nodes are labeled
with the same variable. -/
@[expose] def IsOnceAppearance {ι α : Type*} (P : BranchingProgram ι α) : Prop :=
  ∀ u v : Fin P.size, ∀ i, QueriesAt P.nodes u i → QueriesAt P.nodes v i → u = v

theorem nonSinkSize_le_of_isOnceAppearance {m : ℕ} (P : BranchingProgram (Fin m) Bool)
    (hoa : IsOnceAppearance P) : nonSinkSize P ≤ m := by
  classical
  cases m with
  | zero =>
    have hempty : queryNodes P.nodes = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨i, _⟩ := (mem_queryNodes_iff P.nodes).mp hu
      exact Fin.elim0 i
    simp [nonSinkSize, ← card_queryNodes_eq_nodesNonSinkSize, hempty]
  | succ m' =>
    have hinj : ∀ u ∈ queryNodes P.nodes, ∀ v ∈ queryNodes P.nodes,
        (match nodesStepLt P.nodes u with | .sink _ => (0 : Fin (m' + 1)) | .branch i _ => i) =
        (match nodesStepLt P.nodes v with | .sink _ => (0 : Fin (m' + 1)) | .branch i _ => i) →
          u = v := by
      intro u hu v hv heq
      obtain ⟨iu, nextu, hqu⟩ := (mem_queryNodes_iff P.nodes).mp hu
      obtain ⟨iv, nextv, hqv⟩ := (mem_queryNodes_iff P.nodes).mp hv
      simp only [hqu, hqv] at heq
      subst heq
      exact hoa u v iu ⟨nextu, hqu⟩ ⟨nextv, hqv⟩
    have hle : (queryNodes P.nodes).card ≤ (Finset.univ : Finset (Fin (m' + 1))).card :=
      Finset.card_le_card_of_injOn
        (fun u => match nodesStepLt P.nodes u with | .sink _ => 0 | .branch i _ => i)
        (fun _ _ => Finset.mem_univ _) hinj
    simpa [nonSinkSize, card_queryNodes_eq_nodesNonSinkSize] using hle

/-- If `P` has at most `m` non-sink nodes and computes a function essential in all `m` variables,
then `P` is a once-appearance branching program with `nonSinkSize P = m`. -/
theorem isOnceAppearance_of_nonSinkSize_le_of_forall_essentialAt {m : ℕ}
    (P : BranchingProgram (Fin m) Bool) (hsize : nonSinkSize P ≤ m)
    (hess : ∀ i : Fin m, EssentialAt P.eval i) :
    IsOnceAppearance P ∧ nonSinkSize P = m := by
  have hm : m ≤ nonSinkSize P := le_nonSinkSize_of_forall_essentialAt P hess
  have heq : nonSinkSize P = m := le_antisymm hsize hm
  refine ⟨?_, heq⟩
  intro u v i ⟨nextu, hqu⟩ ⟨nextv, hqv⟩
  by_contra huv
  let label : Fin P.size → Fin m := fun w =>
    match nodesStepLt P.nodes w with
    | .sink _ => i
    | .branch j _ => j
  have him : queryVars P.nodes ⊆ (queryNodes P.nodes).image label := by
    intro j hj
    obtain ⟨w, nextw, hqw⟩ := (mem_queryVars_iff P.nodes).mp hj
    refine Finset.mem_image.mpr ⟨w, (mem_queryNodes_iff P.nodes).mpr ⟨j, nextw, hqw⟩, ?_⟩
    simp [label, hqw]
  have hsub : (queryNodes P.nodes).image label =
      ((queryNodes P.nodes).erase u).image label := by
    ext j
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hwu : w = u
      · subst hwu
        refine ⟨v, ⟨Ne.symm huv, (mem_queryNodes_iff P.nodes).mpr ⟨i, nextv, hqv⟩⟩, ?_⟩
        simp [label, hqu, hqv]
      · exact ⟨w, ⟨hwu, hw⟩, rfl⟩
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
  have hcard_univ : (queryVars P.nodes).card = m := by
    rw [Finset.eq_univ_iff_forall.mpr fun j => mem_queryVars_of_essentialAt P (hess j)]
    simp
  have hu_mem : u ∈ queryNodes P.nodes := (mem_queryNodes_iff P.nodes).mpr ⟨i, nextu, hqu⟩
  have h1 : m ≤ ((queryNodes P.nodes).erase u).card := by
    calc m = (queryVars P.nodes).card := hcard_univ.symm
      _ ≤ ((queryNodes P.nodes).image label).card := Finset.card_le_card him
      _ = (((queryNodes P.nodes).erase u).image label).card := by rw [hsub]
      _ ≤ ((queryNodes P.nodes).erase u).card := Finset.card_image_le
  have h2 : ((queryNodes P.nodes).erase u).card + 1 = (queryNodes P.nodes).card :=
    Finset.card_erase_add_one hu_mem
  rw [card_queryNodes_eq_nodesNonSinkSize, ← nonSinkSize, heq] at h2
  omega

/-- Syntactic routes (lists of queried variables) from node `v` to a sink in `P`. -/
inductive HasRoute {ι α : Type*} :
    {n : ℕ} → BranchingProgram.Nodes ι α n → Fin n → List ι → Prop
  | sink {n : ℕ} (P : BranchingProgram.Nodes ι α n) (v : Fin n) (b : Bool) :
      nodesStepLt P v = .sink b → HasRoute P v []
  | branch {n : ℕ} (P : BranchingProgram.Nodes ι α n) (v : Fin n) (i : ι)
      (next : α → Fin v.1) (a : α) (r : List ι) :
      nodesStepLt P v = .branch i next →
      HasRoute P ((next a).castLE (Nat.le_of_lt v.isLt)) r →
      HasRoute P v (i :: r)

/-- Any variable on a route starting at `v` corresponds to some node `w ≤ v` querying it. -/
theorem queriesAt_of_mem_route {ι α : Type*} {n : ℕ} {P : BranchingProgram.Nodes ι α n}
    {v : Fin n} {r : List ι} (hr : HasRoute P v r) {i : ι} (hi : i ∈ r) :
    ∃ w : Fin n, w.1 ≤ v.1 ∧ QueriesAt P w i := by
  induction hr with
  | sink v _ _ => cases hi
  | branch v j next a r hv hnext ih =>
    rcases List.mem_cons.mp hi with rfl | hir
    · exact ⟨v, le_rfl, next, hv⟩
    · obtain ⟨w, hle, hq⟩ := ih hir
      exact ⟨w, hle.trans (Nat.le_of_lt (next a).isLt), hq⟩

theorem nodup_route_of_isOnceAppearance {ι α : Type*} (P : BranchingProgram ι α)
    (hoa : IsOnceAppearance P) {v : Fin P.size} {r : List ι} (hr : HasRoute P.nodes v r) :
    r.Nodup := by
  induction hr with
  | sink _ _ _ => exact List.nodup_nil
  | branch v j next a r hv hnext ih =>
    refine List.nodup_cons.mpr ⟨fun hj => ?_, ih⟩
    obtain ⟨w, hw_le, hqw⟩ := queriesAt_of_mem_route hnext hj
    have heq : v = w := hoa v w j ⟨next, hv⟩ hqw
    subst heq
    simp only [Fin.val_castLE] at hw_le
    have hlt : (next a).1 < v.1 := (next a).isLt
    omega

/-- A branching program is *read-`k`* (`k`-BP) if every syntactic path from `start` to a sink
queries each variable at most `k` times. -/
@[expose] def IsReadK {ι α : Type*} [DecidableEq ι] (k : ℕ) (P : BranchingProgram ι α) : Prop :=
  ∀ r : List ι, HasRoute P.nodes P.start r → ∀ i : ι, r.count i ≤ k

private theorem count_le_one_of_nodup {ι : Type*} [DecidableEq ι] {r : List ι}
    (h : r.Nodup) (i : ι) : r.count i ≤ 1 := by
  induction r with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp h with ⟨ha, ht⟩
    rw [List.count_cons]
    by_cases hai : a = i
    · subst hai
      have hzero : t.count a = 0 := List.count_eq_zero.mpr ha
      simp [hzero]
    · simp [beq_false_of_ne hai, ih ht]

theorem isReadK_of_isOnceAppearance {ι α : Type*} [DecidableEq ι]
    (P : BranchingProgram ι α) (hoa : IsOnceAppearance P) {k : ℕ} (hk : 1 ≤ k) :
    IsReadK k P := by
  intro r hr i
  have hnodup := nodup_route_of_isOnceAppearance P hoa hr
  exact (count_le_one_of_nodup hnodup i).trans hk

/-- An *ordered binary decision diagram* (OBDD) with respect to a variable ordering
`ord : Equiv.Perm ι`: every edge from a node querying `i` to a node querying `j` respects
`ord.symm i < ord.symm j`. -/
@[expose] def IsOBDD {ι α : Type*} [LT ι] (P : BranchingProgram ι α) (ord : Equiv.Perm ι) : Prop :=
  ∀ u v : Fin P.size, ∀ i next a j,
    nodesStepLt P.nodes u = .branch i next →
    v = (next a).castLE (Nat.le_of_lt u.isLt) →
    QueriesAt P.nodes v j →
    ord.symm i < ord.symm j

/-- A branching program is an OBDD if there exists some variable ordering `ord` making it
ordered. -/
@[expose] def ExistsOBDD {ι α : Type*} [LT ι] (P : BranchingProgram ι α) : Prop :=
  ∃ ord : Equiv.Perm ι, IsOBDD P ord

/-- Every oaBP on `Fin m` is an OBDD (taking a variable ordering compatible with the
topological node indices). -/
theorem existsOBDD_of_isOnceAppearance {m : ℕ} (P : BranchingProgram (Fin m) Bool)
    (hoa : IsOnceAppearance P) : ExistsOBDD P := by
  classical
  let pos : Fin m → ℕ := fun i =>
    if h : ∃ u : Fin P.size, QueriesAt P.nodes u i then P.size - 1 - h.choose.1 else P.size
  let f : Fin m → Lex (ℕ × Fin m) := fun i => toLex (pos i, i)
  let ord : Equiv.Perm (Fin m) := Tuple.sort f
  refine ⟨ord, fun u v i next a j hu hv hqv => ?_⟩
  have hqu : QueriesAt P.nodes u i := ⟨next, hu⟩
  have hi_ex : ∃ u' : Fin P.size, QueriesAt P.nodes u' i := ⟨u, hqu⟩
  have hj_ex : ∃ v' : Fin P.size, QueriesAt P.nodes v' j := ⟨v, hqv⟩
  have hchoose_u : hi_ex.choose = u := hoa _ _ i hi_ex.choose_spec hqu
  have hchoose_v : hj_ex.choose = v := hoa _ _ j hj_ex.choose_spec hqv
  have hvu : v.1 < u.1 := by rw [hv]; exact (next a).isLt
  have hpos_lt : pos i < pos j := by
    simp only [pos, hi_ex, hj_ex, ↓reduceDIte, hchoose_u, hchoose_v]
    omega
  have hlt_pair : f i < f j := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hpos_lt)
  by_contra hle
  have hsymm : ord.symm j ≤ ord.symm i := not_lt.mp hle
  have hmono : (f ∘ Tuple.sort f) (ord.symm j) ≤ (f ∘ Tuple.sort f) (ord.symm i) :=
    Tuple.monotone_sort f hsymm
  change f (ord (ord.symm j)) ≤ f (ord (ord.symm i)) at hmono
  simp only [Equiv.apply_symm_apply] at hmono
  exact not_le_of_gt hlt_pair hmono

/-! ### Proposition 6: Read-once DeMorgan formulas compile to oaBPs -/

/-- Support of variables occurring at leaves of a `LitFormula`. -/
@[expose] def litLeafSupport {m : ℕ} (F : LitFormula m) : Finset (Fin m) :=
  F.toPosFormula.leafSupport

/-- A `LitFormula` is read-once when no variable appears at more than one leaf. -/
@[expose] def LitIsReadOnce {m : ℕ} (F : LitFormula m) : Prop :=
  F.toPosFormula.IsReadOnce

theorem litIsReadOnce_iff {m : ℕ} (F : LitFormula m) :
    LitIsReadOnce F ↔ F.toPosFormula.IsReadOnce :=
  Iff.rfl

@[simp] theorem litLeafSupport_lit {m : ℕ} (i : Fin m) (pol : Bool) :
    litLeafSupport (.lit i pol) = {i} := by
  simp [litLeafSupport, LitFormula.toPosFormula]

@[simp] theorem litLeafSupport_and {m : ℕ} (L R : LitFormula m) :
    litLeafSupport (.and L R) = litLeafSupport L ∪ litLeafSupport R := by
  simp [litLeafSupport, LitFormula.toPosFormula]

@[simp] theorem litLeafSupport_or {m : ℕ} (L R : LitFormula m) :
    litLeafSupport (.or L R) = litLeafSupport L ∪ litLeafSupport R := by
  simp [litLeafSupport, LitFormula.toPosFormula]

@[simp] theorem litIsReadOnce_and {m : ℕ} (L R : LitFormula m) :
    LitIsReadOnce (.and L R) ↔
      LitIsReadOnce L ∧ LitIsReadOnce R ∧ Disjoint (litLeafSupport L) (litLeafSupport R) :=
  Iff.rfl

@[simp] theorem litIsReadOnce_or {m : ℕ} (L R : LitFormula m) :
    LitIsReadOnce (.or L R) ↔
      LitIsReadOnce L ∧ LitIsReadOnce R ∧ Disjoint (litLeafSupport L) (litLeafSupport R) :=
  Iff.rfl

theorem litFormula_leafSize_pos {m : ℕ} (F : LitFormula m) : 0 < F.leafSize := by
  rw [← LitFormula.leafSize_toPosFormula]
  exact F.toPosFormula.leafSize_pos

/-- Cast `BranchingProgram.Nodes` across a definitional size equality. -/
def nodesCast {ι α : Type*} {a b : ℕ} (h : a = b)
    (P : BranchingProgram.Nodes ι α a) : BranchingProgram.Nodes ι α b :=
  h ▸ P

theorem nodesCast_eval {ι α : Type*} {a b : ℕ} (h : a = b)
    (P : BranchingProgram.Nodes ι α a) (x : ι → α) (v : Fin b) :
    (nodesCast h P).eval x v = P.eval x (v.cast h.symm) := by
  subst h; rfl

theorem nodesCast_nonSinkSize {ι α : Type*} {a b : ℕ} (h : a = b)
    (P : BranchingProgram.Nodes ι α a) :
    nodesNonSinkSize (nodesCast h P) = nodesNonSinkSize P := by
  subst h; rfl

theorem nodesCast_queryVars {ι α : Type*} [DecidableEq ι] {a b : ℕ} (h : a = b)
    (P : BranchingProgram.Nodes ι α a) :
    queryVars (nodesCast h P) = queryVars P := by
  subst h; rfl

theorem queriesAt_nodesCast {ι α : Type*} {a b : ℕ} (h : a = b)
    (P : BranchingProgram.Nodes ι α a) (v : Fin b) (i : ι) :
    QueriesAt (nodesCast h P) v i ↔ QueriesAt P (v.cast h.symm) i := by
  subst h; rfl

/-- Compile a `LitFormula m` into a `BranchingProgram.Nodes` extension of `base` with false-exit
`t0` and true-exit `t1`, adding `F.leafSize` query nodes. -/
def compileLitNodes {m M : ℕ} (F : LitFormula m) (base : BranchingProgram.Nodes (Fin m) Bool M)
    (t0 t1 : Fin M) :
    BranchingProgram.Nodes (Fin m) Bool (M + F.leafSize) :=
  match F with
  | .lit i pol =>
    base.node (.branch i fun b => if b == pol then t1 else t0)
  | .and L R =>
    let baseR := compileLitNodes R base t0 t1
    let startR : Fin (M + R.leafSize) :=
      ⟨M + R.leafSize - 1, by have := litFormula_leafSize_pos R; omega⟩
    let t0' : Fin (M + R.leafSize) := t0.castAdd R.leafSize
    nodesCast (by simp [LitFormula.leafSize]; omega) (compileLitNodes L baseR t0' startR)
  | .or L R =>
    let baseR := compileLitNodes R base t0 t1
    let startR : Fin (M + R.leafSize) :=
      ⟨M + R.leafSize - 1, by have := litFormula_leafSize_pos R; omega⟩
    let t1' : Fin (M + R.leafSize) := t1.castAdd R.leafSize
    nodesCast (by simp [LitFormula.leafSize]; omega) (compileLitNodes L baseR startR t1')

/-- Earlier nodes in `base` evaluate identically in `compileLitNodes F base t0 t1`. -/
theorem eval_compileLitNodes_castAdd {m M : ℕ} (F : LitFormula m)
    (base : BranchingProgram.Nodes (Fin m) Bool M) (t0 t1 : Fin M) (x : BitString m)
    (v : Fin M) :
    (compileLitNodes F base t0 t1).eval x (v.castAdd F.leafSize) = base.eval x v := by
  induction F generalizing M t0 t1 with
  | lit i pol =>
    dsimp only [compileLitNodes]
    change (base.node (.branch i fun b => if b == pol then t1 else t0)).eval x v.castSucc =
      base.eval x v
    rw [BranchingProgram.Nodes.eval_node_castSucc]
  | and L R ihL ihR =>
    have hR := ihR base t0 t1 v
    have hL := ihL (compileLitNodes R base t0 t1) (t0.castAdd R.leafSize)
      ⟨M + R.leafSize - 1, by have := litFormula_leafSize_pos R; omega⟩
      (v.castAdd R.leafSize)
    simp only [compileLitNodes]
    rw [nodesCast_eval]
    have hv : (v.castAdd (L.and R).leafSize).cast
        (by simp [LitFormula.leafSize]; omega :
          M + (L.and R).leafSize = M + R.leafSize + L.leafSize) =
        (v.castAdd R.leafSize).castAdd L.leafSize :=
      Fin.ext rfl
    rw [hv]
    exact hL.trans hR
  | or L R ihL ihR =>
    have hR := ihR base t0 t1 v
    have hL := ihL (compileLitNodes R base t0 t1)
      ⟨M + R.leafSize - 1, by have := litFormula_leafSize_pos R; omega⟩
      (t1.castAdd R.leafSize) (v.castAdd R.leafSize)
    simp only [compileLitNodes]
    rw [nodesCast_eval]
    have hv : (v.castAdd (L.or R).leafSize).cast
        (by simp [LitFormula.leafSize]; omega :
          M + (L.or R).leafSize = M + R.leafSize + L.leafSize) =
        (v.castAdd R.leafSize).castAdd L.leafSize :=
      Fin.ext rfl
    rw [hv]
    exact hL.trans hR

/-- Evaluating `compileLitNodes F base t0 t1` at its entry node `M + F.leafSize - 1` yields
`base.eval x t1` if `F.eval x = true` and `base.eval x t0` if `F.eval x = false`. -/
theorem eval_compileLitNodes_entry {m M : ℕ} (F : LitFormula m)
    (base : BranchingProgram.Nodes (Fin m) Bool M) (t0 t1 : Fin M) (x : BitString m) :
    (compileLitNodes F base t0 t1).eval x
        ⟨M + F.leafSize - 1, by have := litFormula_leafSize_pos F; omega⟩ =
      if F.eval x then base.eval x t1 else base.eval x t0 := by
  induction F generalizing M t0 t1 with
  | lit i pol =>
    simp only [compileLitNodes, LitFormula.leafSize, Nat.add_sub_cancel]
    have hlast : (⟨M, by omega⟩ : Fin (M + 1)) = Fin.last M := rfl
    rw [hlast, BranchingProgram.Nodes.eval_node_last_branch]
    cases pol <;> cases hx : x i <;> simp [LitFormula.eval, hx]
  | and L R ihL ihR =>
    have hposR := litFormula_leafSize_pos R
    have hposL := litFormula_leafSize_pos L
    let baseR := compileLitNodes R base t0 t1
    let startR : Fin (M + R.leafSize) := ⟨M + R.leafSize - 1, by omega⟩
    let t0' : Fin (M + R.leafSize) := t0.castAdd R.leafSize
    simp only [compileLitNodes]
    rw [nodesCast_eval]
    have hidx : (Fin.cast (by simp [LitFormula.leafSize]; omega :
        M + (L.and R).leafSize = M + R.leafSize + L.leafSize)
        ⟨M + (L.and R).leafSize - 1, by simp [LitFormula.leafSize]; omega⟩) =
        ⟨M + R.leafSize + L.leafSize - 1, by omega⟩ := by
      ext; dsimp [Fin.cast]; simp [LitFormula.leafSize]; omega
    rw [hidx, ihL baseR t0' startR]
    have ht0' : baseR.eval x t0' = base.eval x t0 :=
      eval_compileLitNodes_castAdd R base t0 t1 x t0
    have hstartR : baseR.eval x startR =
        if R.eval x then base.eval x t1 else base.eval x t0 :=
      ihR base t0 t1
    rw [ht0', hstartR]
    dsimp only [LitFormula.eval]
    by_cases hL : L.eval x <;> by_cases hR : R.eval x <;> simp [hL, hR]
  | or L R ihL ihR =>
    have hposR := litFormula_leafSize_pos R
    have hposL := litFormula_leafSize_pos L
    let baseR := compileLitNodes R base t0 t1
    let startR : Fin (M + R.leafSize) := ⟨M + R.leafSize - 1, by omega⟩
    let t1' : Fin (M + R.leafSize) := t1.castAdd R.leafSize
    simp only [compileLitNodes]
    rw [nodesCast_eval]
    have hidx : (Fin.cast (by simp [LitFormula.leafSize]; omega :
        M + (L.or R).leafSize = M + R.leafSize + L.leafSize)
        ⟨M + (L.or R).leafSize - 1, by simp [LitFormula.leafSize]; omega⟩) =
        ⟨M + R.leafSize + L.leafSize - 1, by omega⟩ := by
      ext; dsimp [Fin.cast]; simp [LitFormula.leafSize]; omega
    rw [hidx, ihL baseR startR t1']
    have ht1' : baseR.eval x t1' = base.eval x t1 :=
      eval_compileLitNodes_castAdd R base t0 t1 x t1
    have hstartR : baseR.eval x startR =
        if R.eval x then base.eval x t1 else base.eval x t0 :=
      ihR base t0 t1
    rw [ht1', hstartR]
    dsimp only [LitFormula.eval]
    by_cases hL : L.eval x <;> by_cases hR : R.eval x <;> simp [hL, hR]

theorem nodesNonSinkSize_compileLitNodes {m M : ℕ} (F : LitFormula m)
    (base : BranchingProgram.Nodes (Fin m) Bool M) (t0 t1 : Fin M) :
    nodesNonSinkSize (compileLitNodes F base t0 t1) = nodesNonSinkSize base + F.leafSize := by
  induction F generalizing M t0 t1 with
  | lit i pol => rfl
  | and L R ihL ihR | or L R ihL ihR =>
    simp only [compileLitNodes]
    rw [nodesCast_nonSinkSize, ihL, ihR]
    simp [LitFormula.leafSize]
    omega

theorem queryVars_compileLitNodes {m M : ℕ} (F : LitFormula m)
    (base : BranchingProgram.Nodes (Fin m) Bool M) (t0 t1 : Fin M) :
    queryVars (compileLitNodes F base t0 t1) = queryVars base ∪ litLeafSupport F := by
  induction F generalizing M t0 t1 with
  | lit i pol =>
    ext j
    simp only [compileLitNodes, queryVars, litLeafSupport, LitFormula.toPosFormula,
      PosFormula.leafSupport, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  | and L R ihL ihR | or L R ihL ihR =>
    simp only [compileLitNodes]
    rw [nodesCast_queryVars, ihL, ihR]
    ext j
    simp only [litLeafSupport_and, litLeafSupport_or, Finset.mem_union]
    tauto

/-- Compile a `LitFormula m` into a `BranchingProgram (Fin m) Bool`. -/
def litFormulaToBP {m : ℕ} (F : LitFormula m) : BranchingProgram (Fin m) Bool :=
  let base : BranchingProgram.Nodes (Fin m) Bool 2 :=
    (BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)
  { nodes := compileLitNodes F base 0 1
    start := ⟨2 + F.leafSize - 1, by have := litFormula_leafSize_pos F; omega⟩ }

theorem eval_litFormulaToBP {m : ℕ} (F : LitFormula m) (x : BitString m) :
    (litFormulaToBP F).eval x = F.eval x := by
  unfold litFormulaToBP BranchingProgram.eval
  dsimp only
  rw [eval_compileLitNodes_entry]
  have h0 : ((BranchingProgram.Nodes.empty (ι := Fin m) (α := Bool)).node
      (.sink false) |>.node (.sink true)).eval x 0 = false := by
    rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl,
      BranchingProgram.Nodes.eval_node_castSucc,
      show (0 : Fin 1) = Fin.last 0 from rfl,
      BranchingProgram.Nodes.eval_node_last_sink]
  have h1 : ((BranchingProgram.Nodes.empty (ι := Fin m) (α := Bool)).node
      (.sink false) |>.node (.sink true)).eval x 1 = true := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl,
      BranchingProgram.Nodes.eval_node_last_sink]
  rw [h0, h1]
  cases F.eval x <;> rfl

theorem nonSinkSize_litFormulaToBP {m : ℕ} (F : LitFormula m) :
    nonSinkSize (litFormulaToBP F) = F.leafSize := by
  simp [nonSinkSize, litFormulaToBP, nodesNonSinkSize_compileLitNodes, nodesNonSinkSize]

/-- **Proposition 6** (Section 2.1): If `f` is computable by a read-once DeMorgan formula
(`LitFormula` with `LitIsReadOnce`),
  then `f` is computable by a once-appearance branching program. -/
theorem proposition6_readOnceFormula_to_oaBP {m : ℕ} (F : LitFormula m) (hro : LitIsReadOnce F) :
    ∃ P : BranchingProgram (Fin m) Bool,
      IsOnceAppearance P ∧ nonSinkSize P = F.leafSize ∧ ∀ x, P.eval x = F.eval x := by
  refine ⟨litFormulaToBP F, ?_, nonSinkSize_litFormulaToBP F, eval_litFormulaToBP F⟩
  let base : BranchingProgram.Nodes (Fin m) Bool 2 :=
    (BranchingProgram.Nodes.empty.node (.sink false)).node (.sink true)
  have hbase : ∀ u v : Fin 2, ∀ i : Fin m, QueriesAt base u i → u = v := by
    intro u v i ⟨next, hu⟩
    exfalso
    fin_cases u
    · change nodesStepLt base (Fin.castSucc 0) = BranchingProgram.Step.branch i next at hu
      rw [nodesStepLt_node_castSucc] at hu
      change nodesStepLt (BranchingProgram.Nodes.empty.node (.sink false)) (Fin.last 0) =
        BranchingProgram.Step.branch i next at hu
      rw [nodesStepLt_node_last] at hu
      cases hu
    · change nodesStepLt base (Fin.last 1) = BranchingProgram.Step.branch i next at hu
      rw [nodesStepLt_node_last] at hu
      cases hu
  have haux : ∀ (G : LitFormula m) {M : ℕ} (b : BranchingProgram.Nodes (Fin m) Bool M)
      (t0 t1 : Fin M),
      (∀ u v : Fin M, ∀ i, QueriesAt b u i → QueriesAt b v i → u = v) →
      Disjoint (queryVars b) (litLeafSupport G) →
      LitIsReadOnce G →
      ∀ u v : Fin (M + G.leafSize), ∀ i,
        QueriesAt (compileLitNodes G b t0 t1) u i →
        QueriesAt (compileLitNodes G b t0 t1) v i → u = v := by
    intro G
    induction G with
    | lit j pol =>
      intro M b t0 t1 hb hdisj _
      change ∀ u v : Fin (M + 1), ∀ i,
        QueriesAt (b.node (.branch j fun a => if a == pol then t1 else t0)) u i →
        QueriesAt (b.node (.branch j fun a => if a == pol then t1 else t0)) v i → u = v
      intro u v i ⟨nu, hqu⟩ ⟨nv, hqv⟩
      induction u using Fin.lastCases with
      | last =>
        rw [nodesStepLt_node_last] at hqu
        cases hqu
        induction v using Fin.lastCases with
        | last => rfl
        | cast v' =>
          rw [nodesStepLt_node_castSucc] at hqv
          have hv_mem : j ∈ queryVars b := (mem_queryVars_iff b).mpr ⟨v', nv, hqv⟩
          exact absurd (Finset.mem_singleton_self j)
            (Finset.disjoint_left.mp hdisj hv_mem)
      | cast u' =>
        rw [nodesStepLt_node_castSucc] at hqu
        induction v using Fin.lastCases with
        | last =>
          rw [nodesStepLt_node_last] at hqv
          cases hqv
          have hu_mem : j ∈ queryVars b := (mem_queryVars_iff b).mpr ⟨u', nu, hqu⟩
          exact absurd (Finset.mem_singleton_self j)
            (Finset.disjoint_left.mp hdisj hu_mem)
        | cast v' =>
          rw [nodesStepLt_node_castSucc] at hqv
          exact congrArg Fin.castSucc (hb u' v' i ⟨nu, hqu⟩ ⟨nv, hqv⟩)
    | and L R ihL ihR =>
      intro M b t0 t1 hb hdisj hroG u v i hqu hqv
      obtain ⟨hroL, hroR, hdisjLR⟩ := (litIsReadOnce_and L R).mp hroG
      rw [litLeafSupport_and, Finset.disjoint_union_right] at hdisj
      have hbR := ihR b t0 t1 hb hdisj.2 hroR
      have hdisjL : Disjoint (queryVars (compileLitNodes R b t0 t1)) (litLeafSupport L) := by
        rw [queryVars_compileLitNodes, Finset.disjoint_union_left]
        exact ⟨hdisj.1, hdisjLR.symm⟩
      rw [compileLitNodes, queriesAt_nodesCast] at hqu hqv
      have hL := ihL (compileLitNodes R b t0 t1) (t0.castAdd R.leafSize)
        ⟨M + R.leafSize - 1, by have := litFormula_leafSize_pos R; omega⟩
        hbR hdisjL hroL (u.cast _) (v.cast _) i hqu hqv
      exact Fin.ext (by simpa using congrArg Fin.val hL)
    | or L R ihL ihR =>
      intro M b t0 t1 hb hdisj hroG u v i hqu hqv
      obtain ⟨hroL, hroR, hdisjLR⟩ := (litIsReadOnce_or L R).mp hroG
      rw [litLeafSupport_or, Finset.disjoint_union_right] at hdisj
      have hbR := ihR b t0 t1 hb hdisj.2 hroR
      have hdisjL : Disjoint (queryVars (compileLitNodes R b t0 t1)) (litLeafSupport L) := by
        rw [queryVars_compileLitNodes, Finset.disjoint_union_left]
        exact ⟨hdisj.1, hdisjLR.symm⟩
      rw [compileLitNodes, queriesAt_nodesCast] at hqu hqv
      have hL := ihL (compileLitNodes R b t0 t1)
        ⟨M + R.leafSize - 1, by have := litFormula_leafSize_pos R; omega⟩
        (t1.castAdd R.leafSize)
        hbR hdisjL hroL (u.cast _) (v.cast _) i hqu hqv
      exact Fin.ext (by simpa using congrArg Fin.val hL)
  exact haux F base 0 1 (fun u v i hu _ => hbase u v i hu)
    (by simp [base, queryVars]) hro

/-! ### Proposition 7: `g(x, y, z) = (y ∧ x) ∨ (z ∧ ¬x)` separates oaBP from read-once formulas -/

/-- The 3-variable selector function `g(x, y, z) = (y ∧ x) ∨ (z ∧ ¬x)` of Proposition 7. -/
def selectorFn (w : BitString 3) : Bool :=
  (w 1 && w 0) || (w 2 && !w 0)

/-- The 3-query-node oaBP computing `selectorFn`. -/
def selectorOaBP : BranchingProgram (Fin 3) Bool :=
  let n0 : BranchingProgram.Nodes (Fin 3) Bool 1 := .node .empty (.sink false)
  let n1 : BranchingProgram.Nodes (Fin 3) Bool 2 := .node n0 (.sink true)
  let n2 : BranchingProgram.Nodes (Fin 3) Bool 3 :=
    .node n1 (.branch 1 fun b => if b then 1 else 0)
  let n3 : BranchingProgram.Nodes (Fin 3) Bool 4 :=
    .node n2 (.branch 2 fun b => if b then 1 else 0)
  let n4 : BranchingProgram.Nodes (Fin 3) Bool 5 :=
    .node n3 (.branch 0 fun b => if b then 2 else 3)
  { nodes := n4, start := 4 }

private theorem toPosFormula_neg_leafSupport {m : ℕ} (F : LitFormula m) :
    F.neg.toPosFormula.leafSupport = F.toPosFormula.leafSupport := by
  induction F with
  | lit j pol => simp [LitFormula.neg, LitFormula.toPosFormula]
  | and L R ihL ihR | or L R ihL ihR =>
    simp [LitFormula.neg, LitFormula.toPosFormula, ihL, ihR]

/-- **Proposition 7** (Section 2.1): `selectorFn` (`(y ∧ x) ∨ (z ∧ ¬x)`) is computable by an
oaBP (`selectorOaBP`), yet is not computable by any read-once DeMorgan formula (`LitFormula`). -/
theorem proposition7_oaBP_not_readOnceFormula :
    (IsOnceAppearance selectorOaBP ∧ ∀ w, selectorOaBP.eval w = selectorFn w) ∧
    ¬ ∃ F : LitFormula 3, LitIsReadOnce F ∧ ∀ w, F.eval w = selectorFn w := by
  have hsel : ∀ (u : Fin 5) (i : Fin 3), QueriesAt selectorOaBP.nodes u i →
      (u = 2 ∧ i = 1) ∨ (u = 3 ∧ i = 2) ∨ (u = 4 ∧ i = 0) := by
    intro u i ⟨nu, hqu⟩
    dsimp [selectorOaBP] at hqu
    induction u using Fin.lastCases with
    | last =>
      rw [nodesStepLt_node_last] at hqu
      cases hqu
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | cast u3 =>
      rw [nodesStepLt_node_castSucc] at hqu
      induction u3 using Fin.lastCases with
      | last =>
        rw [nodesStepLt_node_last] at hqu
        cases hqu
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | cast u2 =>
        rw [nodesStepLt_node_castSucc] at hqu
        induction u2 using Fin.lastCases with
        | last =>
          rw [nodesStepLt_node_last] at hqu
          cases hqu
          exact Or.inl ⟨rfl, rfl⟩
        | cast u1 =>
          rw [nodesStepLt_node_castSucc] at hqu
          induction u1 using Fin.lastCases with
          | last =>
            rw [nodesStepLt_node_last] at hqu
            cases hqu
          | cast u0 =>
            rw [nodesStepLt_node_castSucc] at hqu
            induction u0 using Fin.lastCases with
            | last =>
              rw [nodesStepLt_node_last] at hqu
              cases hqu
            | cast uEmpty => exact uEmpty.elim0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v i hqu hqv
    rcases hsel u i hqu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hsel v _ hqv with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩ <;>
      first | rfl | exact absurd hi (by decide)
  · intro w
    have hw : w = ![w 0, w 1, w 2] := by
      ext k
      fin_cases k <;> rfl
    rw [hw]
    cases w 0 <;> cases w 1 <;> cases w 2 <;> decide
  · rintro ⟨F, hro, heval⟩
    have hpos : (0 : Fin 3) ∈ F.posSupport := by
      by_contra hnot
      let w0 : BitString 3 := ![false, true, false]
      let w1 : BitString 3 := ![true, true, false]
      have hle := F.eval_le_of_not_mem_posSupport hnot (y₀ := w0) (y₁ := w1)
        (fun k hk => by fin_cases k <;> simp_all [w0, w1]) rfl rfl
      rw [heval w0, heval w1] at hle
      exact absurd hle (by decide)
    have hneg_not : (0 : Fin 3) ∉ F.neg.posSupport := by
      clear heval
      induction F with
      | lit j pol =>
        cases pol <;> simp [LitFormula.posSupport, LitFormula.neg] at hpos ⊢
      | and L R ihL ihR =>
        obtain ⟨hroL, hroR, hdisj⟩ := (litIsReadOnce_and L R).mp hro
        simp only [LitFormula.posSupport, LitFormula.neg, Finset.mem_union] at hpos ⊢
        intro hmem
        rcases hmem with hiL | hiR
        · rcases hpos with hpL | hpR
          · exact ihL hroL hpL hiL
          · have hL := L.neg.posSupport_subset_leafSupport hiL
            rw [toPosFormula_neg_leafSupport] at hL
            exact Finset.disjoint_left.mp hdisj hL (R.posSupport_subset_leafSupport hpR)
        · rcases hpos with hpL | hpR
          · have hR := R.neg.posSupport_subset_leafSupport hiR
            rw [toPosFormula_neg_leafSupport] at hR
            exact Finset.disjoint_left.mp hdisj (L.posSupport_subset_leafSupport hpL) hR
          · exact ihR hroR hpR hiR
      | or L R ihL ihR =>
        obtain ⟨hroL, hroR, hdisj⟩ := (litIsReadOnce_or L R).mp hro
        simp only [LitFormula.posSupport, LitFormula.neg, Finset.mem_union] at hpos ⊢
        intro hmem
        rcases hmem with hiL | hiR
        · rcases hpos with hpL | hpR
          · exact ihL hroL hpL hiL
          · have hL := L.neg.posSupport_subset_leafSupport hiL
            rw [toPosFormula_neg_leafSupport] at hL
            exact Finset.disjoint_left.mp hdisj hL (R.posSupport_subset_leafSupport hpR)
        · rcases hpos with hpL | hpR
          · have hR := R.neg.posSupport_subset_leafSupport hiR
            rw [toPosFormula_neg_leafSupport] at hR
            exact Finset.disjoint_left.mp hdisj (L.posSupport_subset_leafSupport hpL) hR
          · exact ihR hroR hpR hiR
    let w0' : BitString 3 := ![false, false, true]
    let w1' : BitString 3 := ![true, false, true]
    have hle' := F.neg.eval_le_of_not_mem_posSupport hneg_not (y₀ := w0') (y₁ := w1')
      (fun k hk => by fin_cases k <;> simp_all [w0', w1']) rfl rfl
    simp only [LitFormula.eval_neg, heval w0', heval w1'] at hle'
    exact absurd hle' (by decide)

/-! ### Partial branching programs (`{0, 1, *}` sinks) -/

/-- The action at a node of a partial branching program over `Bool`: either a sink returning
`Option Bool` (`none` for `*`) or a query on coordinate `i`. -/
inductive PartialBP.Step (ι Node : Type*) where
  | sink (out : Option Bool)
  | branch (i : ι) (next : Bool → Node)

/-- A sequence of `n` nodes in topological order for a partial branching program. -/
inductive PartialBP.Nodes (ι : Type*) : ℕ → Type _ where
  | empty : PartialBP.Nodes ι 0
  | node {n : ℕ} (P : PartialBP.Nodes ι n) (step : PartialBP.Step ι (Fin n)) :
      PartialBP.Nodes ι (n + 1)

namespace PartialBP.Nodes

/-- Evaluate the output reached from node `v` on input `x`. -/
@[expose] def eval {ι : Type*} (x : ι → Bool) :
    {n : ℕ} → PartialBP.Nodes ι n → Fin n → Option Bool
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink out => out
        | .branch i next => P.eval x (next (x i)))
      (P.eval x) v

@[simp] theorem eval_node_castSucc {ι : Type*} {n : ℕ} (P : PartialBP.Nodes ι n)
    (step : PartialBP.Step ι (Fin n)) (x : ι → Bool) (v : Fin n) :
    (P.node step).eval x v.castSucc = P.eval x v := by
  simp [eval]

@[simp] theorem eval_node_last_sink {ι : Type*} {n : ℕ} (P : PartialBP.Nodes ι n)
    (out : Option Bool) (x : ι → Bool) :
    (P.node (.sink out)).eval x (Fin.last n) = out := by
  simp [eval]

@[simp] theorem eval_node_last_branch {ι : Type*} {n : ℕ} (P : PartialBP.Nodes ι n)
    (i : ι) (next : Bool → Fin n) (x : ι → Bool) :
    (P.node (.branch i next)).eval x (Fin.last n) = P.eval x (next (x i)) := by
  simp [eval]

/-- Extract the action at node `v : Fin n`, with successors strictly below `v`. -/
@[expose] def stepLt {ι : Type*} :
    {n : ℕ} → PartialBP.Nodes ι n → (v : Fin n) → PartialBP.Step ι (Fin v.1)
  | _, .empty, v => v.elim0
  | _, .node P step, v => Fin.lastCases step (fun u => stepLt P u) v

/-- Number of non-sink query nodes. -/
@[expose] def nonSinkSize {ι : Type*} : {n : ℕ} → PartialBP.Nodes ι n → ℕ
  | _, .empty => 0
  | _, .node P (.sink _) => P.nonSinkSize
  | _, .node P (.branch _ _) => P.nonSinkSize + 1

/-- Syntactic routes from node `v` to a sink. -/
inductive HasRoute {ι : Type*} :
    {n : ℕ} → PartialBP.Nodes ι n → Fin n → List ι → Prop
  | sink {n : ℕ} (P : PartialBP.Nodes ι n) (v : Fin n) (out : Option Bool) :
      P.stepLt v = .sink out → HasRoute P v []
  | branch {n : ℕ} (P : PartialBP.Nodes ι n) (v : Fin n) (i : ι)
      (next : Bool → Fin v.1) (a : Bool) (r : List ι) :
      P.stepLt v = .branch i next →
      HasRoute P ((next a).castLE (Nat.le_of_lt v.isLt)) r →
      HasRoute P v (i :: r)

end PartialBP.Nodes

/-- A *partial branching program* over Boolean inputs `ι → Bool` with sink outputs in
`Option Bool` (`none` represents `*`). -/
structure PartialBP (ι : Type*) where
  /-- Number of nodes in the partial branching program. -/
  {size : ℕ}
  /-- Topological node sequence of the partial branching program. -/
  nodes : PartialBP.Nodes ι size
  /-- Entry (start) node index. -/
  start : Fin size

namespace PartialBP

/-- Evaluate `P` on input `x`. -/
@[expose] def eval {ι : Type*} (P : PartialBP ι) (x : ι → Bool) : Option Bool :=
  P.nodes.eval x P.start

theorem eval_def {ι : Type*} (P : PartialBP ι) (x : ι → Bool) :
    P.eval x = P.nodes.eval x P.start :=
  rfl

/-- Non-sink node count of `P`. -/
@[expose] def nonSinkSize {ι : Type*} (P : PartialBP ι) : ℕ :=
  P.nodes.nonSinkSize

/-- `P` is read-`k` (`k`-BP) when every syntactic path from `start` to a sink queries each
variable at most `k` times. -/
@[expose] def IsReadK {ι : Type*} [DecidableEq ι] (k : ℕ) (P : PartialBP ι) : Prop :=
  ∀ r : List ι, P.nodes.HasRoute P.start r → ∀ i : ι, r.count i ≤ k

/-- A total Boolean function `f` extends (agrees with) `P` if `f x = b` whenever
`P.eval x = some b`. -/
@[expose] def AgreesWith {ι : Type*} (P : PartialBP ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x b, P.eval x = some b → f x = b

theorem agreesWith_iff {ι : Type*} (P : PartialBP ι) (f : (ι → Bool) → Bool) :
    P.AgreesWith f ↔ ∀ x b, P.eval x = some b → f x = b :=
  Iff.rfl

/-- Lift `BranchingProgram.Nodes` to `PartialBP.Nodes` by wrapping sinks with `some`. -/
@[expose] def ofTotalGo {ι : Type*} :
    {n : ℕ} → BranchingProgram.Nodes ι Bool n → PartialBP.Nodes ι n
  | _, .empty => .empty
  | _, .node Q (.sink b) => .node (ofTotalGo Q) (.sink (some b))
  | _, .node Q (.branch i next) => .node (ofTotalGo Q) (.branch i next)

/-- View a total `BranchingProgram ι Bool` as a `PartialBP ι`. -/
@[expose] def ofTotal {ι : Type*} (P : BranchingProgram ι Bool) : PartialBP ι where
  nodes := ofTotalGo P.nodes
  start := P.start

@[simp] theorem ofTotal_nodes {ι : Type*} (P : BranchingProgram ι Bool) :
    (ofTotal P).nodes = ofTotalGo P.nodes :=
  rfl

@[simp] theorem ofTotal_start {ι : Type*} (P : BranchingProgram ι Bool) :
    (ofTotal P).start = P.start :=
  rfl

@[simp] theorem nonSinkSize_ofTotal {ι : Type*} (P : BranchingProgram ι Bool) :
    (ofTotal P).nonSinkSize = _root_.Papers.lipics_itcs_2025_54.nonSinkSize P := by
  have hgo : ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n),
      (ofTotalGo Q).nonSinkSize = _root_.Papers.lipics_itcs_2025_54.nodesNonSinkSize Q := by
    intro n Q
    induction Q with
    | empty => rfl
    | node Q step ih =>
      cases step <;> simp [ofTotalGo, PartialBP.Nodes.nonSinkSize, nodesNonSinkSize, ih]
  exact hgo P.nodes

theorem eval_ofTotal {ι : Type*} (P : BranchingProgram ι Bool) (x : ι → Bool) :
    (ofTotal P).eval x = some (P.eval x) := by
  have hgo : ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) (v : Fin n),
      (ofTotalGo Q).eval x v = some (Q.eval x v) := by
    intro n Q v
    induction Q with
    | empty => exact v.elim0
    | @node m Q step ih =>
      induction v using Fin.lastCases with
      | last =>
        cases step <;> simp [ofTotalGo, BranchingProgram.Nodes.eval, ih]
      | cast u =>
        cases step <;>
          rw [ofTotalGo, PartialBP.Nodes.eval_node_castSucc,
            BranchingProgram.Nodes.eval_node_castSucc, ih u]
  exact hgo P.nodes P.start

private theorem stepLt_ofTotalGo {ι : Type*} :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n) (v : Fin n),
      (ofTotalGo Q).stepLt v =
        match nodesStepLt Q v with
        | .sink b => .sink (some b)
        | .branch i next => .branch i next
  | _, .empty, v => v.elim0
  | _, .node Q step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step <;>
        simp [ofTotalGo, nodesStepLt, PartialBP.Nodes.stepLt, Fin.lastCases_last]
    | cast u =>
      cases step <;>
        (simp only [ofTotalGo, nodesStepLt_node_castSucc, PartialBP.Nodes.stepLt,
          Fin.lastCases_castSucc];
         rw [stepLt_ofTotalGo Q u];
         cases nodesStepLt Q u <;> rfl)

theorem hasRoute_ofTotal_iff {ι : Type*} {n : ℕ} (Q : BranchingProgram.Nodes ι Bool n)
    (v : Fin n) (r : List ι) :
    PartialBP.Nodes.HasRoute (ofTotalGo Q) v r ↔ HasRoute Q v r := by
  induction r generalizing v with
  | nil =>
    constructor <;> intro h
    · cases h with
      | sink _ out hstep =>
        rw [stepLt_ofTotalGo] at hstep
        cases hs : nodesStepLt Q v with
        | sink b => exact .sink Q v b hs
        | branch _ _ => simp [hs] at hstep
    · cases h with
      | sink _ b hstep =>
        exact .sink (ofTotalGo Q) v (some b) (by rw [stepLt_ofTotalGo, hstep])
  | cons i t ih =>
    constructor <;> intro h
    · cases h with
      | branch _ _ next a _ hstep hnext =>
        rw [stepLt_ofTotalGo] at hstep
        cases hs : nodesStepLt Q v with
        | sink _ => simp [hs] at hstep
        | branch j next' =>
          simp only [hs, PartialBP.Step.branch.injEq] at hstep
          obtain ⟨rfl, hnext_eq⟩ := hstep
          subst hnext_eq
          exact .branch Q v j next' a t hs ((ih _).mp hnext)
    · cases h with
      | branch _ _ next a _ hstep hnext =>
        exact .branch (ofTotalGo Q) v i next a t (by rw [stepLt_ofTotalGo, hstep])
          ((ih _).mpr hnext)

@[simp] theorem isReadK_ofTotal_iff {ι : Type*} [DecidableEq ι] (k : ℕ)
    (P : BranchingProgram ι Bool) :
    (ofTotal P).IsReadK k ↔ _root_.Papers.lipics_itcs_2025_54.IsReadK k P := by
  simp [IsReadK, _root_.Papers.lipics_itcs_2025_54.IsReadK, ofTotal, hasRoute_ofTotal_iff]

@[simp] theorem agreesWith_ofTotal_iff {ι : Type*} (P : BranchingProgram ι Bool)
    (f : (ι → Bool) → Bool) :
    (ofTotal P).AgreesWith f ↔ f = P.eval := by
  constructor
  · intro h; funext x; exact h x (P.eval x) (eval_ofTotal P x)
  · rintro rfl x b h
    rw [eval_ofTotal, Option.some.injEq] at h
    exact h

end PartialBP

end

end Papers.lipics_itcs_2025_54
