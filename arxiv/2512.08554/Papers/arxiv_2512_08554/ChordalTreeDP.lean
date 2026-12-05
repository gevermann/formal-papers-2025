module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalElimForest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Exact Elimination-Tree Dynamic Program for Maximum Weighted Induced Trees

This module implements the bottom-up elimination-tree dynamic program for maximum vertex- and
edge-weighted induced trees in chordal graphs (Corollary 1.5, `cor:inducedpathchordal`,
`main.tex:443-444`), and proves exact optimality together with uniform entry-magnitude bounds.

## Main definitions

* `parentNat`, `childrenList`, `rootsList`: executable elimination-forest queries on flat
  row-major adjacency bitstrings.
* `TreeDPState`, `treeChildSum1`, `treeChildSum2`, `treeDPStep`, `treeDP`, `treeDPMax`,
  `maxWeightInducedTreeOpt`: executable Tree DP and full optimization solver.
* `TreeDPInv`: prefix invariant certifying exactness and `totalAbsWeight` entry bounds.

## Main results

* `parentNat_eq`, `mem_childrenList_iff`, `mem_rootsList_iff`: exact correspondence between
  executable forest queries and `elimParent`/`elimChildren`/`elimRoots`.
* `treeDPStep_preserves`, `treeDPInv_take`: inductive preservation of `TreeDPInv`.
* `treeDPMax_spec`, `maxWeightInducedTreeOpt_spec`: exact optimality of `maxWeightInducedTreeOpt`.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph Cslib.Complexity

/-! ### Executable Forest Queries -/

/-- Executable parent computation on flat `n * n` adjacency bitstring `adjBits`. -/
@[expose] def parentNat (adjBits : List Bool) (n c : ℕ) : Option ℕ :=
  ((List.range n).filter fun u ↦ decide (c < u) && adjAt adjBits n c u).head?

theorem parentNat_formula (adjBits : List Bool) (n c : ℕ) :
    parentNat adjBits n c =
      ((List.range n).filter fun u ↦ decide (c < u) && adjAt adjBits n c u).head? := rfl

/-- Executable children list of `j` in `0..j - 1`. -/
@[expose] def childrenList (adjBits : List Bool) (n j : ℕ) : List ℕ :=
  (List.range j).filter fun c ↦ parentNat adjBits n c == some j

theorem childrenList_formula (adjBits : List Bool) (n j : ℕ) :
    childrenList adjBits n j =
      (List.range j).filter fun c ↦ parentNat adjBits n c == some j := rfl

/-- Executable roots list in `0..n - 1`. -/
@[expose] def rootsList (adjBits : List Bool) (n : ℕ) : List ℕ :=
  (List.range n).filter fun r ↦ (parentNat adjBits n r).isNone

theorem rootsList_formula (adjBits : List Bool) (n : ℕ) :
    rootsList adjBits n = (List.range n).filter fun r ↦ (parentNat adjBits n r).isNone := rfl

theorem parentNat_eq (inst : WeightedGraphInstance) (c : Fin inst.g.n) :
    parentNat inst.adjBits inst.g.n c.val = (elimParent inst.g.graph c).map Fin.val := by
  classical
  unfold parentNat
  set L := (List.range inst.g.n).filter fun u ↦
    decide (c.val < u) && adjAt inst.adjBits inst.g.n c.val u
  have hmem : ∀ u : ℕ, u ∈ L ↔ ∃ h : u < inst.g.n, ⟨u, h⟩ ∈ rightN inst.g.graph c := by
    intro u
    simp only [L, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      mem_rightN_iff]
    constructor
    · rintro ⟨hu, hcu, hadj⟩
      refine ⟨hu, hcu, ?_⟩
      change inst.g.adj c ⟨u, hu⟩ = true
      rwa [← adjAt_fin inst c ⟨u, hu⟩]
    · rintro ⟨hu, hcu, hadj⟩
      refine ⟨hu, hcu, ?_⟩
      rw [adjAt_fin inst c ⟨u, hu⟩]
      exact hadj
  cases hp : elimParent inst.g.graph c with
  | some m =>
    rw [Option.map_some]
    obtain ⟨hmR, hm_min⟩ := (elimParent_some_iff inst.g.graph).mp hp
    have hLne : L ≠ [] := by
      intro hnil
      have := (hmem m.val).mpr ⟨m.isLt, hmR⟩
      rw [hnil] at this; exact List.not_mem_nil this
    cases hL : L with
    | nil => exact absurd hL hLne
    | cons a l =>
      simp only [List.head?_cons, Option.some.injEq]
      have ha_in : a ∈ L := hL ▸ List.mem_cons_self
      obtain ⟨ha_lt, haR⟩ := (hmem a).mp ha_in
      have hm_le : m.val ≤ a := hm_min ⟨a, ha_lt⟩ haR
      have ha_le : a ≤ m.val := by
        have hm_in : m.val ∈ L := (hmem m.val).mpr ⟨m.isLt, hmR⟩
        have hsorted : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
        rw [hL, List.pairwise_cons] at hsorted
        rw [hL, List.mem_cons] at hm_in
        rcases hm_in with h | h
        · omega
        · exact le_of_lt (hsorted.1 _ h)
      omega
  | none =>
    rw [Option.map_none]
    have hemp := (elimParent_none_iff inst.g.graph).mp hp
    have hLnil : L = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro u hu
      obtain ⟨hult, huR⟩ := (hmem u).mp hu
      rw [hemp] at huR
      exact Finset.notMem_empty _ huR
    simp [hLnil]

theorem mem_childrenList_iff (inst : WeightedGraphInstance) (j : Fin inst.g.n) (c : ℕ) :
    c ∈ childrenList inst.adjBits inst.g.n j.val ↔
      ∃ h : c < inst.g.n, ⟨c, h⟩ ∈ elimChildren inst.g.graph j := by
  simp only [childrenList, List.mem_filter, List.mem_range, beq_iff_eq, mem_elimChildren_iff]
  constructor
  · rintro ⟨hcj, hpar⟩
    have hcn : c < inst.g.n := Nat.lt_trans hcj j.isLt
    rw [parentNat_eq inst ⟨c, hcn⟩] at hpar
    cases hp : elimParent inst.g.graph ⟨c, hcn⟩ with
    | none => rw [hp] at hpar; simp at hpar
    | some p =>
      rw [hp] at hpar
      have hpj : p = j := Fin.ext (Option.some.inj hpar)
      exact ⟨hcn, hpj ▸ hp⟩
  · rintro ⟨hcn, hpar⟩
    refine ⟨elimParent_lt inst.g.graph hpar, ?_⟩
    rw [parentNat_eq inst ⟨c, hcn⟩, hpar]
    rfl

theorem mem_rootsList_iff (inst : WeightedGraphInstance) (r : ℕ) :
    r ∈ rootsList inst.adjBits inst.g.n ↔
      ∃ h : r < inst.g.n, ⟨r, h⟩ ∈ elimRoots inst.g.graph := by
  simp only [rootsList, List.mem_filter, List.mem_range, mem_elimRoots_iff]
  constructor
  · rintro ⟨hr, hnone⟩
    rw [parentNat_eq inst ⟨r, hr⟩] at hnone
    cases hp : elimParent inst.g.graph ⟨r, hr⟩ with
    | none => exact ⟨hr, hp⟩
    | some p => rw [hp] at hnone; simp at hnone
  · rintro ⟨hr, hnone⟩
    refine ⟨hr, ?_⟩
    rw [parentNat_eq inst ⟨r, hr⟩, hnone]
    rfl

theorem list_foldl_max_ge {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    init ≤ l.foldl (fun acc x ↦ max acc (f x)) init ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun acc x ↦ max acc (f x)) init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (max init (f a))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx'

theorem list_foldl_max_mem {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ max acc (f x)) init = init ∨
    ∃ x ∈ l, l.foldl (fun acc x ↦ max acc (f x)) init = f x := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rcases ih (max init (f a)) with h | ⟨x, hx, h⟩
    · rw [List.foldl_cons, h]
      rcases max_choice init (f a) with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨a, List.mem_cons_self, hm⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, by simpa only [List.foldl_cons] using h⟩

theorem list_sum_children_eq_finset_sum (inst : WeightedGraphInstance) (j : Fin inst.g.n)
    (f : ℕ → ℤ) :
    ((childrenList inst.adjBits inst.g.n j.val).map f).sum =
      ∑ c ∈ elimChildren inst.g.graph j, f c.val := by
  have hnodup : (childrenList inst.adjBits inst.g.n j.val).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset f hnodup]
  refine Finset.sum_bij (fun c hc ↦ ⟨c, (mem_childrenList_iff inst j c).mp
      (List.mem_toFinset.mp hc) |>.1⟩) ?_ ?_ ?_ ?_
  · intro c hc
    exact ((mem_childrenList_iff inst j c).mp (List.mem_toFinset.mp hc)).2
  · intro _ _ _ _ h; exact congrArg Fin.val h
  · intro c hc
    exact ⟨c.val, List.mem_toFinset.mpr ((mem_childrenList_iff inst j c.val).mpr ⟨c.isLt, hc⟩), rfl⟩
  · intro _ _; rfl

/-! ### Executable Bottom-Up Tree DP -/

/-- State type of the bottom-up Tree DP: `((dp0, dp1), dp2)`. -/
abbrev TreeDPState := (List ℤ × List (List ℤ)) × List (List (List ℤ))

/-- Sum of child contributions for a 1-vertex bag interface `{x}` (`x ≥ j`). -/
@[expose] def treeChildSum1 (adjBits : List Bool) (n : ℕ) (dp1 : List (List ℤ))
    (j x : ℕ) : ℤ :=
  ((childrenList adjBits n j).map fun c ↦
    if adjAt adjBits n c x then Cslib.rowEntry dp1 c x else 0).sum

theorem treeChildSum1_formula (adjBits : List Bool) (n : ℕ) (dp1 : List (List ℤ))
    (j x : ℕ) :
    treeChildSum1 adjBits n dp1 j x =
      ((childrenList adjBits n j).map fun c ↦
        if adjAt adjBits n c x then Cslib.rowEntry dp1 c x else 0).sum := rfl

/-- Sum of child contributions for a 2-vertex bag interface `{x, y}` (`x, y ≥ j`). -/
@[expose] def treeChildSum2 (adjBits : List Bool) (n : ℕ) (dp1 : List (List ℤ))
    (dp2 : List (List (List ℤ))) (j x y : ℕ) : ℤ :=
  ((childrenList adjBits n j).map fun c ↦
    if adjAt adjBits n c x && adjAt adjBits n c y then
      Cslib.rowEntry (dp2.getD c []) x y
    else if adjAt adjBits n c x then
      Cslib.rowEntry dp1 c x
    else if adjAt adjBits n c y then
      Cslib.rowEntry dp1 c y
    else 0).sum

theorem treeChildSum2_formula (adjBits : List Bool) (n : ℕ) (dp1 : List (List ℤ))
    (dp2 : List (List (List ℤ))) (j x y : ℕ) :
    treeChildSum2 adjBits n dp1 dp2 j x y =
      ((childrenList adjBits n j).map fun c ↦
        if adjAt adjBits n c x && adjAt adjBits n c y then
          Cslib.rowEntry (dp2.getD c []) x y
        else if adjAt adjBits n c x then
          Cslib.rowEntry dp1 c x
        else if adjAt adjBits n c y then
          Cslib.rowEntry dp1 c y
        else 0).sum := rfl

/-- One bottom-up vertex step `j` of the Tree DP. -/
@[expose] def treeDPStep (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ))
    (st : TreeDPState) (j : ℕ) : TreeDPState :=
  let dp0 := st.1.1
  let dp1 := st.1.2
  let dp2 := st.2
  let d2Row := Cslib.tabulateTable n n fun a b ↦
    if decide (j < a ∧ j < b ∧ a ≠ b) && adjAt adjBits n j a && adjAt adjBits n j b then
      treeChildSum2 adjBits n dp1 dp2 j a b
    else 0
  let d1Row := (List.range n).map fun a ↦
    if decide (j < a) && adjAt adjBits n j a then
      max (treeChildSum1 adjBits n dp1 j a)
        (vw.getD j 0 + Cslib.rowEntry ew j a + treeChildSum2 adjBits n dp1 dp2 j j a)
    else 0
  let d0Val := (childrenList adjBits n j).foldl
    (fun acc c ↦ max acc (dp0.getD c 0))
    (vw.getD j 0 + treeChildSum1 adjBits n dp1 j j)
  ((dp0 ++ [d0Val], dp1 ++ [d1Row]), dp2 ++ [d2Row])

theorem treeDPStep_formula (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ))
    (st : TreeDPState) (j : ℕ) :
    treeDPStep adjBits n vw ew st j =
      ((st.1.1 ++ [(childrenList adjBits n j).foldl (fun acc c ↦ max acc (st.1.1.getD c 0))
          (vw.getD j 0 + treeChildSum1 adjBits n st.1.2 j j)],
        st.1.2 ++ [(List.range n).map fun a ↦
          if decide (j < a) && adjAt adjBits n j a then
            max (treeChildSum1 adjBits n st.1.2 j a)
              (vw.getD j 0 + Cslib.rowEntry ew j a +
                treeChildSum2 adjBits n st.1.2 st.2 j j a)
          else 0]),
       st.2 ++ [Cslib.tabulateTable n n fun a b ↦
         if decide (j < a ∧ j < b ∧ a ≠ b) && adjAt adjBits n j a && adjAt adjBits n j b then
           treeChildSum2 adjBits n st.1.2 st.2 j a b
         else 0]) := rfl

/-- Full Tree DP table built bottom-up over `j = 0, ..., n - 1`. -/
@[expose] def treeDP (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ)) :
    TreeDPState :=
  (List.range n).foldl (treeDPStep adjBits n vw ew) (([], []), [])

theorem treeDP_formula (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ)) :
    treeDP adjBits n vw ew =
      (List.range n).foldl (treeDPStep adjBits n vw ew) (([], []), []) := rfl

/-- Maximum induced-tree weight extracted from the Tree DP tables on an identity-PEO graph. -/
@[expose] def treeDPMax (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ)) :
    Option ℤ :=
  if n = 0 then none
  else
    let dp0 := (treeDP adjBits n vw ew).1.1
    some ((rootsList adjBits n).foldl (fun acc r ↦ max acc (dp0.getD r 0)) (dp0.getD (n - 1) 0))

theorem treeDPMax_formula (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ)) :
    treeDPMax adjBits n vw ew =
      if n = 0 then none
      else
        let dp0 := (treeDP adjBits n vw ew).1.1
        some ((rootsList adjBits n).foldl
          (fun acc r ↦ max acc (dp0.getD r 0)) (dp0.getD (n - 1) 0)) := rfl

/-- Full polynomial-time optimization solver for Corollary 1.5 (`cor:inducedpathchordal`):
returns `none` if the graph is non-chordal or empty, and `some M` where `M` is the exact maximum
vertex-plus-edge weight of an induced tree otherwise. -/
@[expose] def maxWeightInducedTreeOpt (inst : WeightedGraphInstance) : Option ℤ :=
  let n := inst.g.n
  let bits := inst.adjBits
  let ord := findPEO bits n
  if ord.length = n then
    treeDPMax (reindexAdjBits bits n ord) n (reindexVWeight inst.vWeightList n ord)
      (reindexEWeight inst.eWeightTable n ord)
  else none

theorem maxWeightInducedTreeOpt_formula (inst : WeightedGraphInstance) :
    maxWeightInducedTreeOpt inst =
      let n := inst.g.n
      let bits := inst.adjBits
      let ord := findPEO bits n
      if ord.length = n then
        treeDPMax (reindexAdjBits bits n ord) n (reindexVWeight inst.vWeightList n ord)
          (reindexEWeight inst.eWeightTable n ord)
      else none := rfl

/-- Prefix invariant of `treeDP` after processing vertices `0, ..., k - 1` (`k ≤ inst.g.n`). -/
@[expose] def TreeDPInv (inst : WeightedGraphInstance) (k : ℕ) (st : TreeDPState) : Prop :=
  st.1.1.length = k ∧
  st.1.2.length = k ∧
  st.2.length = k ∧
  (∀ row ∈ st.1.2, row.length = inst.g.n) ∧
  (∀ mat ∈ st.2, Cslib.IsTableShape inst.g.n inst.g.n mat) ∧
  (∀ z ∈ st.1.1, z.natAbs ≤ totalAbsWeight inst) ∧
  (∀ row ∈ st.1.2, ∀ z ∈ row, z.natAbs ≤ totalAbsWeight inst) ∧
  (∀ mat ∈ st.2, ∀ row ∈ mat, ∀ z ∈ row, z.natAbs ≤ totalAbsWeight inst) ∧
  (∀ j : Fin inst.g.n, j.val < k →
    (∃ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j ∧ IsInducedTree inst.g.graph S ∧
      inducedSubgraphWeight inst S = st.1.1.getD j.val 0) ∧
    (∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j → IsInducedTree inst.g.graph S →
      inducedSubgraphWeight inst S ≤ st.1.1.getD j.val 0) ∧
    (∀ a ∈ rightN inst.g.graph j,
      (∃ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j ∧
        IsInducedTree inst.g.graph (insert a S) ∧
        netWeight inst S {a} = Cslib.rowEntry st.1.2 j.val a.val) ∧
      (∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j →
        IsInducedTree inst.g.graph (insert a S) →
        netWeight inst S {a} ≤ Cslib.rowEntry st.1.2 j.val a.val)) ∧
    (∀ a ∈ rightN inst.g.graph j, ∀ b ∈ rightN inst.g.graph j, a ≠ b →
      (∃ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j ∧
        IsInducedTree inst.g.graph ({a, b} ∪ S) ∧
        netWeight inst S {a, b} = Cslib.rowEntry (st.2.getD j.val []) a.val b.val) ∧
      (∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j →
        IsInducedTree inst.g.graph ({a, b} ∪ S) →
        netWeight inst S {a, b} ≤ Cslib.rowEntry (st.2.getD j.val []) a.val b.val)))

private theorem treeChildSum1_spec (inst : WeightedGraphInstance)
    (hpeo : IsIdentityPEO inst.g.graph) {k : ℕ} (hk : k < inst.g.n)
    {st : TreeDPState} (hinv : TreeDPInv inst k st) :
    let j : Fin inst.g.n := ⟨k, hk⟩
    ∀ x : Fin inst.g.n, x ∈ insert j (rightN inst.g.graph j) →
      (∃ S : Finset (Fin inst.g.n),
        S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) ∧
        IsInducedTree inst.g.graph (insert x S) ∧
        netWeight inst S {x} = treeChildSum1 inst.adjBits inst.g.n st.1.2 k x.val) ∧
      (∀ S : Finset (Fin inst.g.n),
        S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) →
        IsInducedTree inst.g.graph (insert x S) →
        netWeight inst S {x} ≤ treeChildSum1 inst.adjBits inst.g.n st.1.2 k x.val) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, hspec⟩ := hinv
  intro j x hx
  have hxj : j ≤ x := by
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · exact le_rfl
    · exact le_of_lt ((mem_rightN_iff inst.g.graph).mp hxR).1
  have hsum_eq : treeChildSum1 inst.adjBits inst.g.n st.1.2 k x.val =
      ∑ c ∈ elimChildren inst.g.graph j,
        if x ∈ rightN inst.g.graph c then Cslib.rowEntry st.1.2 c.val x.val else 0 := by
    unfold treeChildSum1
    rw [list_sum_children_eq_finset_sum inst j]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcx : c < x := lt_of_lt_of_le (mem_elimChildren_lt inst.g.graph hc) hxj
    have hiff : adjAt inst.adjBits inst.g.n c.val x.val = true ↔ x ∈ rightN inst.g.graph c := by
      rw [adjAt_fin, mem_rightN_iff]; exact ⟨fun h ↦ ⟨hcx, h⟩, fun h ↦ h.2⟩
    by_cases h : x ∈ rightN inst.g.graph c
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  rw [hsum_eq]
  have hJsub : ({x} : Finset (Fin inst.g.n)) ⊆ insert j (rightN inst.g.graph j) :=
    Finset.singleton_subset_iff.mpr hx
  have hpick : ∀ c ∈ elimChildren inst.g.graph j,
      ∃ Sc : Finset (Fin inst.g.n), Sc ⊆ elimSub inst.g.graph c ∧
        (if ({x} ∩ rightN inst.g.graph c).Nonempty then
          IsInducedTree inst.g.graph (({x} ∩ rightN inst.g.graph c) ∪ Sc)
        else Sc = ∅) ∧
        netWeight inst Sc ({x} ∩ rightN inst.g.graph c) =
          if x ∈ rightN inst.g.graph c then Cslib.rowEntry st.1.2 c.val x.val else 0 := by
    intro c hc
    by_cases hxc : x ∈ rightN inst.g.graph c
    · have hinter : ({x} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = {x} := by
        ext y; simp [hxc]
      obtain ⟨Sc, hScsub, hSctree, hScw⟩ :=
        (hspec c (mem_elimChildren_lt inst.g.graph hc)).2.2.1 x hxc |>.1
      refine ⟨Sc, hScsub, ?_, ?_⟩
      · rw [hinter, ite_eq_left ⟨x, Finset.mem_singleton_self x⟩]
        simpa [Finset.singleton_union] using hSctree
      · rw [hinter, ite_eq_left hxc, hScw]
    · have hinter : ({x} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = ∅ := by
        ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]; rintro rfl; exact hxc
      refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
      · rw [hinter, ite_eq_right Finset.not_nonempty_empty]
      · rw [ite_eq_right hxc]; exact netWeight_empty_left inst _
  constructor
  · choose Sc hSc using hpick
    let S := (elimChildren inst.g.graph j).attach.biUnion fun c ↦ Sc c.1 c.2
    have hSsub : S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
      intro u hu
      obtain ⟨c, _, huc⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨c.1, c.2, (hSc c.1 c.2).1 huc⟩
    have hS_inter : ∀ c (hc : c ∈ elimChildren inst.g.graph j),
        S ∩ elimSub inst.g.graph c = Sc c hc := by
      intro c hc
      ext u
      simp only [S, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists]
      constructor
      · rintro ⟨⟨c', hc', huc'⟩, huc⟩
        have hcc' : c' = c := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (elimSub_disjoint_children inst.g.graph hc' hc hne)
            ((hSc c' hc').1 huc') huc
        subst hcc'; exact huc'
      · intro huc; exact ⟨⟨c, hc, huc⟩, (hSc c hc).1 huc⟩
    refine ⟨S, hSsub, ?_, ?_⟩
    · rw [← Finset.singleton_union,
        isInducedTree_union_children_iff inst.g.graph hpeo j hJsub (by simp) (by simp) hSsub]
      intro c hc; rw [hS_inter c hc]; exact (hSc c hc).2.1
    · rw [netWeight_biUnion_children inst hpeo j hJsub hSsub]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [hS_inter c hc]; exact (hSc c hc).2.2
  · intro S hSsub hStree
    rw [← Finset.singleton_union,
      isInducedTree_union_children_iff inst.g.graph hpeo j hJsub (by simp) (by simp) hSsub]
      at hStree
    rw [netWeight_biUnion_children inst hpeo j hJsub hSsub]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    have hcSpec := hStree c hc
    by_cases hxc : x ∈ rightN inst.g.graph c
    · have hinter : ({x} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = {x} := by
        ext y; simp [hxc]
      rw [hinter, ite_eq_left ⟨x, Finset.mem_singleton_self x⟩, Finset.singleton_union] at hcSpec
      rw [hinter, ite_eq_left hxc]
      exact (hspec c (mem_elimChildren_lt inst.g.graph hc)).2.2.1 x hxc |>.2 _
        Finset.inter_subset_right hcSpec
    · have hinter : ({x} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = ∅ := by
        ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]; rintro rfl; exact hxc
      rw [hinter, ite_eq_right Finset.not_nonempty_empty] at hcSpec
      rw [hcSpec, ite_eq_right hxc, netWeight_empty_left]

private theorem treeChildSum2_spec (inst : WeightedGraphInstance)
    (hpeo : IsIdentityPEO inst.g.graph) {k : ℕ} (hk : k < inst.g.n)
    {st : TreeDPState} (hinv : TreeDPInv inst k st) :
    let j : Fin inst.g.n := ⟨k, hk⟩
    ∀ x y : Fin inst.g.n,
      x ∈ insert j (rightN inst.g.graph j) → y ∈ insert j (rightN inst.g.graph j) → x ≠ y →
      (∃ S : Finset (Fin inst.g.n),
        S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) ∧
        IsInducedTree inst.g.graph ({x, y} ∪ S) ∧
        netWeight inst S {x, y} = treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k x.val y.val) ∧
      (∀ S : Finset (Fin inst.g.n),
        S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) →
        IsInducedTree inst.g.graph ({x, y} ∪ S) →
        netWeight inst S {x, y} ≤
          treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k x.val y.val) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, hspec⟩ := hinv
  intro j x y hx hy hxy
  have hxj : j ≤ x := by
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · exact le_rfl
    · exact le_of_lt ((mem_rightN_iff inst.g.graph).mp hxR).1
  have hyj : j ≤ y := by
    rcases Finset.mem_insert.mp hy with rfl | hyR
    · exact le_rfl
    · exact le_of_lt ((mem_rightN_iff inst.g.graph).mp hyR).1
  have hsum_eq : treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k x.val y.val =
      ∑ c ∈ elimChildren inst.g.graph j,
        if x ∈ rightN inst.g.graph c ∧ y ∈ rightN inst.g.graph c then
          Cslib.rowEntry (st.2.getD c.val []) x.val y.val
        else if x ∈ rightN inst.g.graph c then Cslib.rowEntry st.1.2 c.val x.val
        else if y ∈ rightN inst.g.graph c then Cslib.rowEntry st.1.2 c.val y.val
        else 0 := by
    unfold treeChildSum2
    rw [list_sum_children_eq_finset_sum inst j]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcx : c < x := lt_of_lt_of_le (mem_elimChildren_lt inst.g.graph hc) hxj
    have hcy : c < y := lt_of_lt_of_le (mem_elimChildren_lt inst.g.graph hc) hyj
    have hix : adjAt inst.adjBits inst.g.n c.val x.val = true ↔ x ∈ rightN inst.g.graph c := by
      rw [adjAt_fin, mem_rightN_iff]; exact ⟨fun h ↦ ⟨hcx, h⟩, fun h ↦ h.2⟩
    have hiy : adjAt inst.adjBits inst.g.n c.val y.val = true ↔ y ∈ rightN inst.g.graph c := by
      rw [adjAt_fin, mem_rightN_iff]; exact ⟨fun h ↦ ⟨hcy, h⟩, fun h ↦ h.2⟩
    by_cases hxc : x ∈ rightN inst.g.graph c <;> by_cases hyc : y ∈ rightN inst.g.graph c
    · simp [hix.mpr hxc, hiy.mpr hyc, hxc, hyc]
    · simp [hix.mpr hxc, Bool.eq_false_iff.mpr (mt hiy.mp hyc), hxc, hyc]
    · simp [Bool.eq_false_iff.mpr (mt hix.mp hxc), hiy.mpr hyc, hxc, hyc]
    · simp [Bool.eq_false_iff.mpr (mt hix.mp hxc), Bool.eq_false_iff.mpr (mt hiy.mp hyc),
        hxc, hyc]
  rw [hsum_eq]
  have hJsub : ({x, y} : Finset (Fin inst.g.n)) ⊆ insert j (rightN inst.g.graph j) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · rw [Finset.mem_singleton.mp hz']; exact hy
  have hJcard : ({x, y} : Finset (Fin inst.g.n)).card = 2 := Finset.card_pair hxy
  have hpick : ∀ c ∈ elimChildren inst.g.graph j,
      ∃ Sc : Finset (Fin inst.g.n), Sc ⊆ elimSub inst.g.graph c ∧
        (if ({x, y} ∩ rightN inst.g.graph c).Nonempty then
          IsInducedTree inst.g.graph (({x, y} ∩ rightN inst.g.graph c) ∪ Sc)
        else Sc = ∅) ∧
        netWeight inst Sc ({x, y} ∩ rightN inst.g.graph c) =
          if x ∈ rightN inst.g.graph c ∧ y ∈ rightN inst.g.graph c then
            Cslib.rowEntry (st.2.getD c.val []) x.val y.val
          else if x ∈ rightN inst.g.graph c then Cslib.rowEntry st.1.2 c.val x.val
          else if y ∈ rightN inst.g.graph c then Cslib.rowEntry st.1.2 c.val y.val
          else 0 := by
    intro c hc
    by_cases hxc : x ∈ rightN inst.g.graph c <;> by_cases hyc : y ∈ rightN inst.g.graph c
    · have hinter : ({x, y} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = {x, y} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ hxc) (· ▸ hyc)⟩⟩
      obtain ⟨Sc, hScsub, hSctree, hScw⟩ :=
        (hspec c (mem_elimChildren_lt inst.g.graph hc)).2.2.2 x hxc y hyc hxy |>.1
      refine ⟨Sc, hScsub, ?_, ?_⟩
      · rw [hinter, ite_eq_left ⟨x, by simp⟩]; exact hSctree
      · rw [hinter, ite_eq_left ⟨hxc, hyc⟩, hScw]
    · have hinter : ({x, y} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = {x} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hzR⟩
          · rfl
          · exact absurd hzR hyc
        · rintro rfl; exact ⟨Or.inl rfl, hxc⟩
      obtain ⟨Sc, hScsub, hSctree, hScw⟩ :=
        (hspec c (mem_elimChildren_lt inst.g.graph hc)).2.2.1 x hxc |>.1
      refine ⟨Sc, hScsub, ?_, ?_⟩
      · rw [hinter, ite_eq_left ⟨x, by simp⟩]; simpa [Finset.singleton_union] using hSctree
      · rw [hinter, ite_eq_right (by tauto), ite_eq_left hxc, hScw]
    · have hinter : ({x, y} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = {y} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hzR⟩
          · exact absurd hzR hxc
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hyc⟩
      obtain ⟨Sc, hScsub, hSctree, hScw⟩ :=
        (hspec c (mem_elimChildren_lt inst.g.graph hc)).2.2.1 y hyc |>.1
      refine ⟨Sc, hScsub, ?_, ?_⟩
      · rw [hinter, ite_eq_left ⟨y, by simp⟩]; simpa [Finset.singleton_union] using hSctree
      · rw [hinter, ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_left hyc, hScw]
    · have hinter : ({x, y} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> assumption
      refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
      · rw [hinter, ite_eq_right Finset.not_nonempty_empty]
      · rw [ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_right hyc]
        exact netWeight_empty_left inst _
  constructor
  · choose Sc hSc using hpick
    let S := (elimChildren inst.g.graph j).attach.biUnion fun c ↦ Sc c.1 c.2
    have hSsub : S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
      intro u hu
      obtain ⟨c, _, huc⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨c.1, c.2, (hSc c.1 c.2).1 huc⟩
    have hS_inter : ∀ c (hc : c ∈ elimChildren inst.g.graph j),
        S ∩ elimSub inst.g.graph c = Sc c hc := by
      intro c hc
      ext u
      simp only [S, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Subtype.exists]
      constructor
      · rintro ⟨⟨c', hc', huc'⟩, huc⟩
        have hcc' : c' = c := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (elimSub_disjoint_children inst.g.graph hc' hc hne)
            ((hSc c' hc').1 huc') huc
        subst hcc'; exact huc'
      · intro huc; exact ⟨⟨c, hc, huc⟩, (hSc c hc).1 huc⟩
    refine ⟨S, hSsub, ?_, ?_⟩
    · rw [isInducedTree_union_children_iff inst.g.graph hpeo j hJsub (by omega) (by omega) hSsub]
      intro c hc; rw [hS_inter c hc]; exact (hSc c hc).2.1
    · rw [netWeight_biUnion_children inst hpeo j hJsub hSsub]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [hS_inter c hc]; exact (hSc c hc).2.2
  · intro S hSsub hStree
    rw [isInducedTree_union_children_iff inst.g.graph hpeo j hJsub (by omega) (by omega) hSsub]
      at hStree
    rw [netWeight_biUnion_children inst hpeo j hJsub hSsub]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    have hcSpec := hStree c hc
    by_cases hxc : x ∈ rightN inst.g.graph c <;> by_cases hyc : y ∈ rightN inst.g.graph c
    · have hinter : ({x, y} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = {x, y} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ hxc) (· ▸ hyc)⟩⟩
      rw [hinter, ite_eq_left ⟨x, by simp⟩] at hcSpec
      rw [hinter, ite_eq_left ⟨hxc, hyc⟩]
      exact (hspec c (mem_elimChildren_lt inst.g.graph hc)).2.2.2 x hxc y hyc hxy |>.2 _
        Finset.inter_subset_right hcSpec
    · have hinter : ({x, y} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = {x} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hzR⟩
          · rfl
          · exact absurd hzR hyc
        · rintro rfl; exact ⟨Or.inl rfl, hxc⟩
      rw [hinter, ite_eq_left ⟨x, by simp⟩, Finset.singleton_union] at hcSpec
      rw [hinter, ite_eq_right (by tauto), ite_eq_left hxc]
      exact (hspec c (mem_elimChildren_lt inst.g.graph hc)).2.2.1 x hxc |>.2 _
        Finset.inter_subset_right hcSpec
    · have hinter : ({x, y} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = {y} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hzR⟩
          · exact absurd hzR hxc
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hyc⟩
      rw [hinter, ite_eq_left ⟨y, by simp⟩, Finset.singleton_union] at hcSpec
      rw [hinter, ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_left hyc]
      exact (hspec c (mem_elimChildren_lt inst.g.graph hc)).2.2.1 y hyc |>.2 _
        Finset.inter_subset_right hcSpec
    · have hinter : ({x, y} : Finset (Fin inst.g.n)) ∩ rightN inst.g.graph c = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> assumption
      rw [hinter, ite_eq_right Finset.not_nonempty_empty] at hcSpec
      rw [hcSpec, ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_right hyc, netWeight_empty_left]

private theorem list_map_range_getD {α : Type*} (f : ℕ → α) (n a : ℕ) (d : α) (ha : a < n) :
    ((List.range n).map f).getD a d = f a := by
  rw [List.getD_eq_getElem _ _ (by simp [ha]), List.getElem_map, List.getElem_range]

private theorem not_isInducedTree_of_triangle {V : Type*} {G : SimpleGraph V} {W : Finset V}
    {x y z : V} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : ¬ IsInducedTree G W := by
  intro htree
  have ha1 : (G.induce (W : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
  have ha2 : (G.induce (W : Set V)).Adj ⟨y, hy⟩ ⟨z, hz⟩ := hyz
  have ha3 : (G.induce (W : Set V)).Adj ⟨z, hz⟩ ⟨x, hx⟩ := hzx
  let w : (G.induce (W : Set V)).Walk ⟨x, hx⟩ ⟨x, hx⟩ :=
    SimpleGraph.Walk.cons ha1 (SimpleGraph.Walk.cons ha2 (SimpleGraph.Walk.cons ha3 .nil))
  have hne1 : x ≠ y := hxy.ne
  have hne2 : y ≠ z := hyz.ne
  have hne3 : z ≠ x := hzx.ne
  have hcyc : w.IsCycle :=
    { edges_nodup := by
        simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
          Sym2.eq_iff, Subtype.mk.injEq]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> tauto
      ne_nil := by simp [w]
      support_nodup := by
        simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          and_true, Subtype.mk.injEq, not_false_eq_true]
        exact ⟨⟨hne2, hne1.symm⟩, hne3⟩ }
  exact (isInducedTree_iff.mp htree).isAcyclic w hcyc

/-- Core inductive step proving `TreeDPInv` is preserved by `treeDPStep`. -/
theorem treeDPStep_preserves (inst : WeightedGraphInstance)
    (hpeo : IsIdentityPEO inst.g.graph) {k : ℕ} (hk : k < inst.g.n)
    {st : TreeDPState} (hinv : TreeDPInv inst k st) :
    TreeDPInv inst (k + 1)
      (treeDPStep inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable st k) := by
  classical
  have hcs1_spec := treeChildSum1_spec inst hpeo hk hinv
  have hcs2_spec := treeChildSum2_spec inst hpeo hk hinv
  obtain ⟨hl0, hl1, hl2, hrow1, hmat2, hb0, hb1, hb2, hspec⟩ := hinv
  let j : Fin inst.g.n := ⟨k, hk⟩
  dsimp only [j] at hcs1_spec hcs2_spec
  set d2Row := Cslib.tabulateTable inst.g.n inst.g.n fun a b ↦
    if decide (k < a ∧ k < b ∧ a ≠ b) && adjAt inst.adjBits inst.g.n k a &&
        adjAt inst.adjBits inst.g.n k b then
      treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k a b
    else 0
  set d1Row := (List.range inst.g.n).map fun a ↦
    if decide (k < a) && adjAt inst.adjBits inst.g.n k a then
      max (treeChildSum1 inst.adjBits inst.g.n st.1.2 k a)
        (inst.vWeightList.getD k 0 + Cslib.rowEntry inst.eWeightTable k a +
          treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k k a)
    else 0
  set d0Val := (childrenList inst.adjBits inst.g.n k).foldl
    (fun acc c ↦ max acc (st.1.1.getD c 0))
    (inst.vWeightList.getD k 0 + treeChildSum1 inst.adjBits inst.g.n st.1.2 k k)
  have hd0_ach : ∃ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j ∧
      IsInducedTree inst.g.graph S ∧ inducedSubgraphWeight inst S = d0Val := by
    rcases list_foldl_max_mem (childrenList inst.adjBits inst.g.n k)
        (fun c ↦ st.1.1.getD c 0)
        (inst.vWeightList.getD k 0 + treeChildSum1 inst.adjBits inst.g.n st.1.2 k k) with
      heq | ⟨c, hcL, heq⟩
    · obtain ⟨S', hS'sub, hS'tree, hS'w⟩ :=
        (hcs1_spec j (Finset.mem_insert_self _ _)).1
      have hlt : ∀ u ∈ S', ∀ a ∈ ({j} : Finset (Fin inst.g.n)), u < a := by
        intro u hu a ha
        rw [Finset.mem_singleton.mp ha]
        obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp (hS'sub hu)
        exact lt_of_le_of_lt (mem_elimSub_le inst.g.graph huc) (mem_elimChildren_lt inst.g.graph hc)
      refine ⟨insert j S', ?_, hS'tree, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact mem_elimSub_self _ _
        · rw [elimSub_eq]; exact Finset.mem_insert_of_mem (hS'sub hu')
      · dsimp only [d0Val]
        rw [heq, ← Finset.singleton_union, inducedSubgraphWeight_union_of_lt inst hlt,
          inducedSubgraphWeight_singleton, hS'w, inst.getD_vWeightList j]
    · obtain ⟨hcn, hc⟩ := (mem_childrenList_iff inst j c).mp hcL
      obtain ⟨S, hSsub, hStree, hSw⟩ := (hspec ⟨c, hcn⟩ (mem_elimChildren_lt inst.g.graph hc)).1
      refine ⟨S, fun u hu ↦ mem_elimSub_of_mem_child inst.g.graph hc (hSsub hu), hStree,
        hSw.trans heq.symm⟩
  have hd0_ub : ∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j →
      IsInducedTree inst.g.graph S → inducedSubgraphWeight inst S ≤ d0Val := by
    intro S hSsub hStree
    have hmax := list_foldl_max_ge (childrenList inst.adjBits inst.g.n k)
      (fun c ↦ st.1.1.getD c 0)
      (inst.vWeightList.getD k 0 + treeChildSum1 inst.adjBits inst.g.n st.1.2 k k)
    by_cases hjS : j ∈ S
    · let S' := S.erase j
      have hS'sub : S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
        intro u hu
        obtain ⟨huj, huS⟩ := Finset.mem_erase.mp hu
        have huSub := hSsub huS
        rw [elimSub_eq, Finset.mem_insert] at huSub
        exact huSub.resolve_left huj
      have hS_eq : S = insert j S' := (Finset.insert_erase hjS).symm
      have hlt : ∀ u ∈ S', ∀ a ∈ ({j} : Finset (Fin inst.g.n)), u < a := by
        intro u hu a ha
        rw [Finset.mem_singleton.mp ha]
        obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp (hS'sub hu)
        exact lt_of_le_of_lt (mem_elimSub_le inst.g.graph huc) (mem_elimChildren_lt inst.g.graph hc)
      have hw := (hcs1_spec j (Finset.mem_insert_self _ _)).2 S' hS'sub (hS_eq ▸ hStree)
      rw [hS_eq, ← Finset.singleton_union, inducedSubgraphWeight_union_of_lt inst hlt]
      have hjw : inducedSubgraphWeight inst {j} = inst.vWeightList.getD k 0 := by
        rw [inducedSubgraphWeight_singleton, inst.getD_vWeightList j]
      linarith [hmax.1]
    · obtain ⟨c, hc, hSc⟩ := exists_child_subset_elimSub inst.g.graph hpeo
        (isInducedTree_iff.mp hStree).connected hSsub hjS
      have hle := (hspec c (mem_elimChildren_lt inst.g.graph hc)).2.1 S hSc hStree
      have hcL : c.val ∈ childrenList inst.adjBits inst.g.n k :=
        (mem_childrenList_iff inst j c.val).mpr ⟨c.isLt, hc⟩
      exact le_trans hle (hmax.2 c.val hcL)
  have hd1_spec : ∀ a ∈ rightN inst.g.graph j,
      (∃ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j ∧
        IsInducedTree inst.g.graph (insert a S) ∧
        netWeight inst S {a} = d1Row.getD a.val 0) ∧
      (∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j →
        IsInducedTree inst.g.graph (insert a S) →
        netWeight inst S {a} ≤ d1Row.getD a.val 0) := by
    intro a haR
    obtain ⟨hja, hadj_ja⟩ := (mem_rightN_iff inst.g.graph).mp haR
    have hval : d1Row.getD a.val 0 =
        max (treeChildSum1 inst.adjBits inst.g.n st.1.2 k a.val)
          (inst.vWeightList.getD k 0 + Cslib.rowEntry inst.eWeightTable k a.val +
            treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k k a.val) := by
      have hadjb : adjAt inst.adjBits inst.g.n k a.val = true := by
        change adjAt inst.adjBits inst.g.n j.val a.val = true
        rw [adjAt_fin]; exact hadj_ja
      have hja' : k < a.val := hja
      rw [list_map_range_getD _ inst.g.n a.val 0 a.isLt]
      simp [hja', hadjb]
    rw [hval]
    have ha_in : a ∈ insert j (rightN inst.g.graph j) := Finset.mem_insert_of_mem haR
    have hne_ja : j ≠ a := ne_of_lt hja
    have hpairW : inducedSubgraphWeight inst {j, a} =
        inst.vWeight j + inst.vWeight a + inst.eWeight j a :=
      inducedSubgraphWeight_pair_of_lt_adj inst hja hadj_ja
    have hsingW : inducedSubgraphWeight inst {a} = inst.vWeight a :=
      inducedSubgraphWeight_singleton inst a
    constructor
    · rcases max_choice (treeChildSum1 inst.adjBits inst.g.n st.1.2 k a.val)
          (inst.vWeightList.getD k 0 + Cslib.rowEntry inst.eWeightTable k a.val +
            treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k k a.val) with hm | hm
      · rw [hm]
        obtain ⟨S, hSsub, hStree, hSw⟩ := (hcs1_spec a ha_in).1
        refine ⟨S, fun u hu ↦ by rw [elimSub_eq]; exact Finset.mem_insert_of_mem (hSsub hu),
          hStree, hSw⟩
      · rw [hm]
        obtain ⟨S', hS'sub, hS'tree, hS'w⟩ :=
          (hcs2_spec j a (Finset.mem_insert_self _ _) ha_in hne_ja).1
        refine ⟨insert j S', ?_, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact mem_elimSub_self _ _
          · rw [elimSub_eq]; exact Finset.mem_insert_of_mem (hS'sub hu')
        · have heq : insert a (insert j S') = {j, a} ∪ S' := by
            ext u; simp [or_left_comm]
          rw [heq]; exact hS'tree
        · have hlt_a : ∀ u ∈ insert j S', ∀ x ∈ ({a} : Finset (Fin inst.g.n)), u < x := by
            intro u hu x hx
            rw [Finset.mem_singleton.mp hx]
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hja
            · obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp (hS'sub hu')
              exact lt_trans (lt_of_le_of_lt (mem_elimSub_le inst.g.graph huc)
                (mem_elimChildren_lt inst.g.graph hc)) hja
          have hlt_ja : ∀ u ∈ S', ∀ x ∈ ({j, a} : Finset (Fin inst.g.n)), u < x := by
            intro u hu x hx
            obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp (hS'sub hu)
            have huj : u < j := lt_of_le_of_lt (mem_elimSub_le inst.g.graph huc)
              (mem_elimChildren_lt inst.g.graph hc)
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact huj
            · rw [Finset.mem_singleton.mp hx']; exact lt_trans huj hja
          have h1 := inducedSubgraphWeight_union_of_lt inst hlt_a
          have h2 := inducedSubgraphWeight_union_of_lt inst hlt_ja
          have heqU : ({a} : Finset (Fin inst.g.n)) ∪ insert j S' = {j, a} ∪ S' := by
            ext u; simp [or_left_comm]
          rw [heqU] at h1
          rw [inst.getD_vWeightList j, inst.rowEntry_eWeightTable j a, ← hS'w]
          linarith
    · intro S hSsub hStree
      by_cases hjS : j ∈ S
      · let S' := S.erase j
        have hS'sub : S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
          intro u hu
          obtain ⟨huj, huS⟩ := Finset.mem_erase.mp hu
          have huSub := hSsub huS
          rw [elimSub_eq, Finset.mem_insert] at huSub
          exact huSub.resolve_left huj
        have hS_eq : S = insert j S' := (Finset.insert_erase hjS).symm
        have heqU : insert a S = {j, a} ∪ S' := by
          rw [hS_eq]; ext u; simp [or_left_comm]
        have hS'tree : IsInducedTree inst.g.graph ({j, a} ∪ S') := heqU ▸ hStree
        have hle := (hcs2_spec j a (Finset.mem_insert_self _ _) ha_in hne_ja).2 S' hS'sub hS'tree
        have hlt_a : ∀ u ∈ S, ∀ x ∈ ({a} : Finset (Fin inst.g.n)), u < x := by
          intro u hu x hx
          rw [Finset.mem_singleton.mp hx]
          exact lt_of_le_of_lt (mem_elimSub_le inst.g.graph (hSsub hu)) hja
        have hlt_ja : ∀ u ∈ S', ∀ x ∈ ({j, a} : Finset (Fin inst.g.n)), u < x := by
          intro u hu x hx
          obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp (hS'sub hu)
          have huj : u < j := lt_of_le_of_lt (mem_elimSub_le inst.g.graph huc)
            (mem_elimChildren_lt inst.g.graph hc)
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact huj
          · rw [Finset.mem_singleton.mp hx']; exact lt_trans huj hja
        have h1 := inducedSubgraphWeight_union_of_lt inst hlt_a
        have h2 := inducedSubgraphWeight_union_of_lt inst hlt_ja
        rw [Finset.singleton_union, heqU] at h1
        rw [inst.getD_vWeightList j, inst.rowEntry_eWeightTable j a]
        exact le_trans (by linarith) (le_max_right _ _)
      · have hSsub' : S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
          intro u hu
          have huSub := hSsub hu
          rw [elimSub_eq, Finset.mem_insert] at huSub
          exact huSub.resolve_left (fun h ↦ hjS (h ▸ hu))
        exact le_trans ((hcs1_spec a ha_in).2 S hSsub' hStree) (le_max_left _ _)
  have hd2_spec : ∀ a ∈ rightN inst.g.graph j, ∀ b ∈ rightN inst.g.graph j, a ≠ b →
      (∃ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j ∧
        IsInducedTree inst.g.graph ({a, b} ∪ S) ∧
        netWeight inst S {a, b} = Cslib.rowEntry d2Row a.val b.val) ∧
      (∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j →
        IsInducedTree inst.g.graph ({a, b} ∪ S) →
        netWeight inst S {a, b} ≤ Cslib.rowEntry d2Row a.val b.val) := by
    intro a haR b hbR hab
    obtain ⟨hja, hadj_ja⟩ := (mem_rightN_iff inst.g.graph).mp haR
    obtain ⟨hjb, hadj_jb⟩ := (mem_rightN_iff inst.g.graph).mp hbR
    have hval : Cslib.rowEntry d2Row a.val b.val =
        treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k a.val b.val := by
      rw [Cslib.rowEntry_tabulateTable_of_lt _ a.isLt b.isLt]
      have haB : adjAt inst.adjBits inst.g.n k a.val = true := by
        change adjAt inst.adjBits inst.g.n j.val a.val = true
        rw [adjAt_fin]; exact hadj_ja
      have hbB : adjAt inst.adjBits inst.g.n k b.val = true := by
        change adjAt inst.adjBits inst.g.n j.val b.val = true
        rw [adjAt_fin]; exact hadj_jb
      have hab' : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      have hja' : k < a.val := hja
      have hjb' : k < b.val := hjb
      simp [hja', hjb', hab', haB, hbB]
    rw [hval]
    have ha_in : a ∈ insert j (rightN inst.g.graph j) := Finset.mem_insert_of_mem haR
    have hb_in : b ∈ insert j (rightN inst.g.graph j) := Finset.mem_insert_of_mem hbR
    constructor
    · obtain ⟨S, hSsub, hStree, hSw⟩ := (hcs2_spec a b ha_in hb_in hab).1
      exact ⟨S, fun u hu ↦ by rw [elimSub_eq]; exact Finset.mem_insert_of_mem (hSsub hu),
        hStree, hSw⟩
    · intro S hSsub hStree
      have hj_notS : j ∉ S := by
        intro hjS
        have hab_adj : inst.g.graph.Adj a b := rightN_isClique inst.g.graph hpeo j haR hbR hab
        exact not_isInducedTree_of_triangle (Finset.mem_union_right _ hjS)
          (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp))
          hadj_ja hab_adj hadj_jb.symm hStree
      have hSsub' : S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
        intro u hu
        have huSub := hSsub hu
        rw [elimSub_eq, Finset.mem_insert] at huSub
        exact huSub.resolve_left (fun h ↦ hj_notS (h ▸ hu))
      exact (hcs2_spec a b ha_in hb_in hab).2 S hSsub' hStree
  have hstep_eq : treeDPStep inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable st k =
      ((st.1.1 ++ [d0Val], st.1.2 ++ [d1Row]), st.2 ++ [d2Row]) := rfl
  rw [hstep_eq]
  refine ⟨by simp [hl0], by simp [hl1], by simp [hl2], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro row hrow
    simp only [List.mem_append, List.mem_singleton] at hrow
    rcases hrow with h | rfl
    · exact hrow1 row h
    · simp [d1Row]
  · intro mat hmat
    simp only [List.mem_append, List.mem_singleton] at hmat
    rcases hmat with h | rfl
    · exact hmat2 mat h
    · exact Cslib.isTableShape_tabulateTable _ _ _
  · intro z hz
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with h | rfl
    · exact hb0 z h
    · obtain ⟨S, _, _, hSw⟩ := hd0_ach
      rw [← hSw]; exact inducedSubgraphWeight_natAbs_le inst S
  · intro row hrow z hz
    simp only [List.mem_append, List.mem_singleton] at hrow
    rcases hrow with h | rfl
    · exact hb1 row h z hz
    · dsimp only [d1Row] at hz
      obtain ⟨a, ha_rng, rfl⟩ := List.mem_map.mp hz
      have ha_lt : a < inst.g.n := List.mem_range.mp ha_rng
      by_cases hcond : k < a ∧ adjAt inst.adjBits inst.g.n k a = true
      · have haR : ⟨a, ha_lt⟩ ∈ rightN inst.g.graph j := by
          rw [mem_rightN_iff]; refine ⟨hcond.1, ?_⟩
          have := hcond.2; change adjAt inst.adjBits inst.g.n j.val a = true at this
          rwa [adjAt_fin inst j ⟨a, ha_lt⟩] at this
        obtain ⟨S, hSsub, _, hSw⟩ := (hd1_spec ⟨a, ha_lt⟩ haR).1
        have hdisj : Disjoint S {⟨a, ha_lt⟩} := by
          rw [Finset.disjoint_singleton_right]
          intro h
          exact not_lt_of_ge (mem_elimSub_le inst.g.graph (hSsub h)) hcond.1
        have hget : d1Row.getD a 0 =
            (if decide (k < a) && adjAt inst.adjBits inst.g.n k a then
              max (treeChildSum1 inst.adjBits inst.g.n st.1.2 k a)
                (inst.vWeightList.getD k 0 + Cslib.rowEntry inst.eWeightTable k a +
                  treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k k a)
            else 0) := list_map_range_getD _ inst.g.n a 0 ha_lt
        have hbound := netWeight_natAbs_le inst S {⟨a, ha_lt⟩} hdisj
        rw [hSw] at hbound
        change (d1Row.getD a 0).natAbs ≤ totalAbsWeight inst at hbound
        rw [hget] at hbound
        exact hbound
      · have h0 : (if decide (k < a) && adjAt inst.adjBits inst.g.n k a then
            max (treeChildSum1 inst.adjBits inst.g.n st.1.2 k a)
              (inst.vWeightList.getD k 0 + Cslib.rowEntry inst.eWeightTable k a +
                treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k k a)
          else 0) = 0 := by
          rw [ite_eq_right]; intro h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hcond h
        rw [h0]; simp
  · intro mat hmat row hrow z hz
    simp only [List.mem_append, List.mem_singleton] at hmat
    rcases hmat with h | rfl
    · exact hb2 mat h row hrow z hz
    · dsimp only [d2Row] at hrow
      obtain ⟨a, b, ha, hb, heq⟩ := Cslib.exists_rowEntry_eq_of_mem hrow hz
      rw [Cslib.length_tabulateTable] at ha
      rw [Cslib.length_of_mem_tabulateTable hrow] at hb
      rw [← heq, Cslib.rowEntry_tabulateTable_of_lt _ ha hb]
      by_cases hcond : (k < a ∧ k < b ∧ a ≠ b) ∧
          adjAt inst.adjBits inst.g.n k a = true ∧ adjAt inst.adjBits inst.g.n k b = true
      · have haR : ⟨a, ha⟩ ∈ rightN inst.g.graph j := by
          rw [mem_rightN_iff]; refine ⟨hcond.1.1, ?_⟩
          have := hcond.2.1; change adjAt inst.adjBits inst.g.n j.val a = true at this
          rwa [adjAt_fin inst j ⟨a, ha⟩] at this
        have hbR : ⟨b, hb⟩ ∈ rightN inst.g.graph j := by
          rw [mem_rightN_iff]; refine ⟨hcond.1.2.1, ?_⟩
          have := hcond.2.2; change adjAt inst.adjBits inst.g.n j.val b = true at this
          rwa [adjAt_fin inst j ⟨b, hb⟩] at this
        have hab : (⟨a, ha⟩ : Fin inst.g.n) ≠ ⟨b, hb⟩ := fun h ↦ hcond.1.2.2 (congrArg Fin.val h)
        obtain ⟨S, hSsub, _, hSw⟩ := (hd2_spec ⟨a, ha⟩ haR ⟨b, hb⟩ hbR hab).1
        have hdisj : Disjoint S {⟨a, ha⟩, ⟨b, hb⟩} := by
          rw [Finset.disjoint_right]
          intro x hx hxS
          have hle := mem_elimSub_le inst.g.graph (hSsub hxS)
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact not_lt_of_ge hle hcond.1.1
          · rw [Finset.mem_singleton.mp hx'] at hle; exact not_lt_of_ge hle hcond.1.2.1
        have hrow_eq : Cslib.rowEntry d2Row a b =
            (if decide (k < a ∧ k < b ∧ a ≠ b) && adjAt inst.adjBits inst.g.n k a &&
                adjAt inst.adjBits inst.g.n k b then
              treeChildSum2 inst.adjBits inst.g.n st.1.2 st.2 k a b
            else 0) := Cslib.rowEntry_tabulateTable_of_lt _ ha hb
        have hbound := netWeight_natAbs_le inst S {⟨a, ha⟩, ⟨b, hb⟩} hdisj
        rw [hSw] at hbound
        change (Cslib.rowEntry d2Row a b).natAbs ≤ totalAbsWeight inst at hbound
        rw [hrow_eq] at hbound
        exact hbound
      · rw [ite_eq_right]
        · simp
        · intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hcond ⟨h.1.1, h.1.2, h.2⟩
  · intro i hi
    have hlt_or : i.val < k ∨ i.val = k := Nat.lt_succ_iff_lt_or_eq.mp hi
    rcases hlt_or with hilt | hieq
    · have h0 : (st.1.1 ++ [d0Val]).getD i.val 0 = st.1.1.getD i.val 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hl0]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
      have h1 : ∀ a : ℕ, Cslib.rowEntry (st.1.2 ++ [d1Row]) i.val a =
          Cslib.rowEntry st.1.2 i.val a := by
        intro a
        have hrow_eq : (st.1.2 ++ [d1Row]).getD i.val [] = st.1.2.getD i.val [] := by
          rw [List.getD_eq_getElem _ _ (by simp [hl1]; omega),
            List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
        simp only [Cslib.rowEntry, hrow_eq]
      have h2 : ∀ a b : ℕ, Cslib.rowEntry ((st.2 ++ [d2Row]).getD i.val []) a b =
          Cslib.rowEntry (st.2.getD i.val []) a b := by
        intro a b
        rw [List.getD_eq_getElem _ _ (by simp [hl2]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
      simpa only [h0, h1, h2] using hspec i hilt
    · have hij : i = j := Fin.ext hieq
      subst hij
      have h0 : (st.1.1 ++ [d0Val]).getD j.val 0 = d0Val := by
        rw [hieq, List.getD_eq_getElem _ _ (by simp [hl0]), List.getElem_append_right (by omega)]
        simp [hl0]
      have h1 : ∀ a : ℕ, Cslib.rowEntry (st.1.2 ++ [d1Row]) j.val a = d1Row.getD a 0 := by
        intro a
        have hrow_eq : (st.1.2 ++ [d1Row]).getD j.val [] = d1Row := by
          rw [hieq, List.getD_eq_getElem _ _ (by simp [hl1]), List.getElem_append_right (by omega)]
          simp [hl1]
        simp only [Cslib.rowEntry, hrow_eq]
      have h2 : ∀ a b : ℕ, Cslib.rowEntry ((st.2 ++ [d2Row]).getD j.val []) a b =
          Cslib.rowEntry d2Row a b := by
        intro a b
        have hmat_eq : (st.2 ++ [d2Row]).getD j.val [] = d2Row := by
          rw [hieq, List.getD_eq_getElem _ _ (by simp [hl2]), List.getElem_append_right (by omega)]
          simp [hl2]
        rw [hmat_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [h0] using hd0_ach
      · simpa only [h0] using hd0_ub
      · intro a haR; simpa only [h1] using hd1_spec a haR
      · intro a haR b hbR hab; simpa only [h2] using hd2_spec a haR b hbR hab

/-- Prefix invariant holds for every prefix `take k (List.range n)` of `treeDP`. -/
theorem treeDPInv_take (inst : WeightedGraphInstance) (hpeo : IsIdentityPEO inst.g.graph)
    (k : ℕ) (hk : k ≤ inst.g.n) :
    TreeDPInv inst k
      (((List.range inst.g.n).take k).foldl
        (treeDPStep inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable) (([], []), [])) := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, rfl, by simp, by simp, by simp, by simp, by simp, fun _ h ↦ by omega⟩
  | succ k ih =>
    have hlt : k < inst.g.n := hk
    have htake : (List.range inst.g.n).take (k + 1) = (List.range inst.g.n).take k ++ [k] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [List.getElem_range]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact treeDPStep_preserves inst hpeo hlt (ih (Nat.le_of_succ_le hk))

/-- **Exact optimality of `treeDPMax` on identity-PEO weighted graphs**. -/
theorem treeDPMax_spec (inst : WeightedGraphInstance) (hpeo : IsIdentityPEO inst.g.graph) :
    match treeDPMax inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable with
    | none => inst.g.n = 0
    | some M =>
      0 < inst.g.n ∧
      (∃ W : Finset (Fin inst.g.n), IsInducedTree inst.g.graph W ∧
        inducedSubgraphWeight inst W = M) ∧
      (∀ W : Finset (Fin inst.g.n), IsInducedTree inst.g.graph W →
        inducedSubgraphWeight inst W ≤ M) := by
  unfold treeDPMax
  by_cases hn0 : inst.g.n = 0
  · rw [ite_eq_left hn0]; exact hn0
  · rw [ite_eq_right hn0]
    have hpos : 0 < inst.g.n := Nat.pos_of_ne_zero hn0
    have hinv : TreeDPInv inst inst.g.n
        (treeDP inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable) := by
      simpa [treeDP] using treeDPInv_take inst hpeo inst.g.n le_rfl
    set st := treeDP inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable
    refine ⟨hpos, ?_, ?_⟩
    · rcases list_foldl_max_mem (rootsList inst.adjBits inst.g.n)
          (fun r ↦ st.1.1.getD r 0) (st.1.1.getD (inst.g.n - 1) 0) with heq | ⟨r, hrL, heq⟩
      · obtain ⟨W, _, hWt, hWw⟩ := hinv.2.2.2.2.2.2.2.2 ⟨inst.g.n - 1, by omega⟩ (by omega) |>.1
        exact ⟨W, hWt, hWw.trans heq.symm⟩
      · obtain ⟨hrn, _⟩ := (mem_rootsList_iff inst r).mp hrL
        obtain ⟨W, _, hWt, hWw⟩ := hinv.2.2.2.2.2.2.2.2 ⟨r, hrn⟩ hrn |>.1
        exact ⟨W, hWt, hWw.trans heq.symm⟩
    · intro W hWt
      obtain ⟨r, hr, hWr⟩ := exists_unique_root_subset_elimSub inst.g.graph hpeo
        (isInducedTree_iff.mp hWt).connected
      have hle := hinv.2.2.2.2.2.2.2.2 r r.isLt |>.2.1 W hWr hWt
      have hrL : r.val ∈ rootsList inst.adjBits inst.g.n :=
        (mem_rootsList_iff inst r.val).mpr ⟨r.isLt, hr⟩
      exact le_trans hle (list_foldl_max_ge (rootsList inst.adjBits inst.g.n)
        (fun r ↦ st.1.1.getD r 0) (st.1.1.getD (inst.g.n - 1) 0) |>.2 r.val hrL)

/-- **Exact specification of `maxWeightInducedTreeOpt`** for every finite weighted graph `inst`:
returns `some M` iff `inst.g.graph.IsChordal ∧ 0 < inst.g.n`, in which case `M` is the exact
maximum vertex-plus-edge weight of a nonempty induced tree in `inst`. -/
theorem maxWeightInducedTreeOpt_spec (inst : WeightedGraphInstance) :
    match maxWeightInducedTreeOpt inst with
    | none => ¬ (inst.g.graph.IsChordal ∧ 0 < inst.g.n)
    | some M =>
      inst.g.graph.IsChordal ∧ 0 < inst.g.n ∧
      (∃ W : Finset (Fin inst.g.n), IsInducedTree inst.g.graph W ∧
        inducedSubgraphWeight inst W = M) ∧
      (∀ W : Finset (Fin inst.g.n), IsInducedTree inst.g.graph W →
        inducedSubgraphWeight inst W ≤ M) := by
  unfold maxWeightInducedTreeOpt
  set ord := findPEO inst.adjBits inst.g.n
  by_cases hlen : ord.length = inst.g.n
  · rw [ite_eq_left hlen]
    have hch : inst.g.graph.IsChordal := (findPEO_length_eq_iff_isChordal inst.g).mp hlen
    obtain ⟨_, _, σ0, hσ0, hpeo0⟩ := findPEO_isPerfectElimination inst.g hlen
    let σ : Fin inst.g.n ≃ Fin inst.g.n :=
      (finCongr (Fintype.card_fin inst.g.n).symm).trans σ0
    have hσ : ∀ i : Fin inst.g.n, (σ i).val = ord.getD i.val 0 := fun i ↦ hσ0 i
    let inst' := reindexInstance inst σ
    have hpeo : IsIdentityPEO inst'.g.graph := by
      intro i j k hij hik hjk hadj1 hadj2
      exact SimpleGraph.isPerfectElimination_iff.mp hpeo0
        (i := i.cast (Fintype.card_fin inst.g.n).symm)
        (j := j.cast (Fintype.card_fin inst.g.n).symm)
        (k := k.cast (Fintype.card_fin inst.g.n).symm)
        hij hik
        (fun h' ↦ hjk (Fin.ext (congrArg (fun x : Fin (Fintype.card (Fin inst.g.n)) ↦ x.val) h')))
        hadj1 hadj2
    rw [reindexAdjBits_eq_adjBits inst ord σ hσ, reindexVWeight_eq inst ord σ hσ,
      reindexEWeight_eq inst ord σ hσ]
    have hspec := treeDPMax_spec inst' hpeo
    have hres_eq : treeDPMax (reindexInstance inst σ).adjBits inst.g.n
        (reindexInstance inst σ).vWeightList (reindexInstance inst σ).eWeightTable =
        treeDPMax inst'.adjBits inst'.g.n inst'.vWeightList inst'.eWeightTable := rfl
    rw [hres_eq]
    cases hres : treeDPMax inst'.adjBits inst'.g.n inst'.vWeightList inst'.eWeightTable with
    | none =>
      rw [hres] at hspec
      intro ⟨_, hpos⟩
      exact absurd hspec (Nat.ne_of_gt hpos)
    | some M =>
      rw [hres] at hspec
      obtain ⟨hpos, ⟨W', hW't, hW'w⟩, hmax'⟩ := hspec
      refine ⟨hch, hpos, ?_, ?_⟩
      · refine ⟨W'.map σ.toEmbedding, ?_, ?_⟩
        · have hiso : inst'.g.graph.induce (W' : Set (Fin inst'.g.n)) ≃g
              inst.g.graph.induce ((W'.map σ.toEmbedding : Finset (Fin inst.g.n)) :
                Set (Fin inst.g.n)) :=
            { toFun := fun x ↦ ⟨σ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦ ⟨σ.symm y.1, by
                obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp y.2
                have : σ.symm y.1 = a := by rw [← hae]; exact σ.symm_apply_apply a
                exact this ▸ ha⟩
              left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
              right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1)
              map_rel_iff' := Iff.rfl }
          exact isInducedTree_iff.mpr ((SimpleGraph.Iso.isTree_iff hiso).mp
            (isInducedTree_iff.mp hW't))
        · rw [← inducedSubgraphWeight_reindex inst σ W']; exact hW'w
      · intro W hWt
        let W' : Finset (Fin inst.g.n) := W.map σ.symm.toEmbedding
        have hW_eq : W'.map σ.toEmbedding = W := by
          ext x
          rw [Finset.mem_map]
          constructor
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hy
            rw [← hzy]; simpa using hz
          · intro hx
            exact ⟨σ.symm x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩
        have hW't : IsInducedTree inst'.g.graph W' := by
          have hiso : inst.g.graph.induce (W : Set (Fin inst.g.n)) ≃g
              inst'.g.graph.induce (W' : Set (Fin inst.g.n)) :=
            { toFun := fun x ↦ ⟨σ.symm x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦ ⟨σ y.1, by
                obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp y.2
                have : σ y.1 = a := by rw [← hae]; exact σ.apply_symm_apply a
                exact this ▸ ha⟩
              left_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)
              right_inv := fun y ↦ Subtype.ext (σ.symm_apply_apply y.1)
              map_rel_iff' := by
                intro a b
                change inst.g.adj (σ (σ.symm a.1)) (σ (σ.symm b.1)) = true ↔
                  inst.g.adj a.1 b.1 = true
                simp }
          exact isInducedTree_iff.mpr ((SimpleGraph.Iso.isTree_iff hiso).mp
            (isInducedTree_iff.mp hWt))
        rw [← hW_eq, ← inducedSubgraphWeight_reindex inst σ W']
        exact hmax' W' hW't
  · rw [ite_eq_right hlen]
    intro ⟨hch, _⟩
    exact hlen ((findPEO_length_eq_iff_isChordal inst.g).mpr hch)

end Papers.arxiv_2512_08554
