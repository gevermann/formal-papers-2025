module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2510_18584.Complexity
public import Papers.arxiv_2510_18584.DFSForest
public import Papers.arxiv_2510_18584.FPTCode

import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Fixed-Parameter Tractability of Unweighted Treedepth

This module implements the padded bottom-up dynamic program over a bounded-depth DFS forest using
the bitset profile encoding from `FPTCode` and the soundness/completeness theorems of `FPTProfile`,
proving that unweighted `UnweightedTreedepth` belongs to `FPT encTreedepthInstance (·.k)`
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_18584.baseTable`, `Papers.arxiv_2510_18584.forgetTable`,
  `Papers.arxiv_2510_18584.joinTable`
* `Papers.arxiv_2510_18584.dpVertexTable`, `Papers.arxiv_2510_18584.dpRun`,
  `Papers.arxiv_2510_18584.dpDecide`, `Papers.arxiv_2510_18584.fptPadExp`

## Main results

* `Papers.arxiv_2510_18584.dpDecide_eq_true_iff`
* `Papers.arxiv_2510_18584.computableInPolyTime_fptPadExp`
* `Papers.arxiv_2510_18584.computableInPolyTime_dpDecide`
* `Papers.arxiv_2510_18584.UnweightedTreedepth_mem_FPT`

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
* F. Reidl, P. Rossmanith, F. Sánchez Villaamil, S. Sikdar, *A Faster Parameterized Algorithm for
  Treedepth*, ICALP 2014, LNCS 8572, pp. 931–942.
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable bottom-up DP tables over a DFS forest -/

/-- Base DP table of length `pad` for boundary list `anc` of length `s`. -/
def baseTable (G : Graph) (anc : List ℕ) (k d s pad : ℕ) : List Bool :=
  (List.range pad).map fun p => isBaseCode G anc k d s p

/-- Forget DP table mapping boundary size `s + 1` to `s`. -/
def forgetTable (k d s pad : ℕ) (tblChild : List Bool) : List Bool :=
  (List.range pad).map fun pPar =>
    isValidCode k d s pPar &&
      (List.range pad).any fun pC => tblChild.getD pC false && isForgetCode k d s pC pPar

/-- Join DP table merging two tables on boundary size `s`. -/
def joinTable (k d s pad : ℕ) (tbl₁ tbl₂ : List Bool) : List Bool :=
  (List.range pad).map fun pOut =>
    isValidCode k d s pOut &&
      (List.range pad).any fun p₁ =>
        tbl₁.getD p₁ false &&
          (List.range pad).any fun p₂ => tbl₂.getD p₂ false && isJoinCode k d s p₁ p₂ pOut

/-- Compute the DP table for DFS vertex `u` from already-computed child tables. -/
def dpVertexTable (G : Graph) (par : List ℕ) (k d pad : ℕ) (tables : List (List Bool))
    (u : ℕ) : List Bool :=
  let n := G.distinctVertices.length
  let anc := dfsAncestors par n u
  let s := anc.length
  let base := baseTable G anc k d s pad
  let children := (List.range n).filter fun c => par.getD c n == u
  children.foldl
    (fun acc c => joinTable k d s pad acc (forgetTable k d s pad (tables.getD c []))) base

/-- Run the bottom-up DP across all vertices in DFS post-order. -/
def dpRun (G : Graph) (k d pad : ℕ) : List (List Bool) :=
  let dfs := runDFS G
  let n := G.distinctVertices.length
  dfs.postOrder.foldl
    (fun tables u => listUpdate n tables u (dpVertexTable G dfs.parent k d pad tables u) [])
    (List.replicate n [])

/-- Padding exponent `ν` (in unary) bounding the profile bitmask width. -/
def fptPadExp (inst : TreedepthInstance) : ℕ :=
  let n := inst.graph.distinctVertices.length
  let k := min n inst.k
  let d := dfsDepth inst.graph
  if decide (inst.k = 0) || decide (n ≤ inst.k) || decide (2 ^ k ≤ d) then 0
  else k * (d * d + 2 * d)

/-- Padded polynomial-time decider for unweighted treedepth. -/
def dpDecide (inst : TreedepthInstance) (pad : ℕ) : Bool :=
  let G := inst.graph
  let n := G.distinctVertices.length
  let k := min n inst.k
  let d := dfsDepth G
  if decide (inst.k = 0) then decide (n = 0)
  else if decide (n ≤ inst.k) then true
  else if decide (2 ^ k ≤ d) then false
  else
    let dfs := runDFS G
    let tables := dpRun G k d pad
    (List.range n).all fun r =>
      !(dfs.parent.getD r n == n) || (tables.getD r []).any id

/-! ### DFS forest geometry lemmas -/

private theorem isAnc_lt_right {G : Graph} {a b : ℕ}
    (h : IsAnc (runDFS G).parent G.distinctVertices.length a b)
    (ha : a < G.distinctVertices.length) : b < G.distinctVertices.length := by
  rw [isAnc_iff] at h
  cases h with
  | refl => exact ha
  | tail _ hxy => exact hxy.2.1

private theorem isAnc_lt_left {G : Graph} {a b : ℕ}
    (h : IsAnc (runDFS G).parent G.distinctVertices.length a b)
    (hb : b < G.distinctVertices.length) : a < G.distinctVertices.length := by
  rw [isAnc_iff] at h
  induction h with
  | refl => exact hb
  | tail _ hxy ih => exact ih hxy.1

private theorem isAnc_idxOf_le {G : Graph} {a b : ℕ}
    (h : IsAnc (runDFS G).parent G.distinctVertices.length a b) :
    a = b ∨ (runDFS G).postOrder.idxOf b < (runDFS G).postOrder.idxOf a := by
  rw [isAnc_iff] at h
  induction h with
  | refl => exact Or.inl rfl
  | @tail y z _ hyz ih =>
    have hlt := runDFS_parent_idxOf_lt G hyz.2.1 hyz.1 hyz.2.2
    rcases ih with rfl | hlt'
    · exact Or.inr hlt
    · exact Or.inr (lt_trans hlt hlt')

private theorem isAnc_antisymm {G : Graph} {a b : ℕ}
    (h1 : IsAnc (runDFS G).parent G.distinctVertices.length a b)
    (h2 : IsAnc (runDFS G).parent G.distinctVertices.length b a) : a = b := by
  rcases isAnc_idxOf_le h1 with rfl | hlt1
  · rfl
  · rcases isAnc_idxOf_le h2 with rfl | hlt2
    · rfl
    · exact False.elim (lt_asymm hlt1 hlt2)

private theorem isAnc_total_of_same_desc {G : Graph} {a b x : ℕ}
    (ha : IsAnc (runDFS G).parent G.distinctVertices.length a x)
    (hb : IsAnc (runDFS G).parent G.distinctVertices.length b x) :
    IsAnc (runDFS G).parent G.distinctVertices.length a b ∨
      IsAnc (runDFS G).parent G.distinctVertices.length b a := by
  rw [isAnc_iff] at ha hb
  rw [isAnc_iff, isAnc_iff]
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | tail hay hyz ih =>
    cases hb with
    | refl => exact Or.inl (Relation.ReflTransGen.tail hay hyz)
    | tail hby' hy'z =>
      have heq : _ = _ := hy'z.2.2.symm.trans hyz.2.2
      rw [heq] at hby'
      exact ih hby'

private theorem isAnc_of_parent_eq {G : Graph} {u c x : ℕ}
    (hu : u < G.distinctVertices.length) (hc : c < G.distinctVertices.length)
    (hp : (runDFS G).parent.getD c G.distinctVertices.length = u)
    (hcx : IsAnc (runDFS G).parent G.distinctVertices.length c x) :
    IsAnc (runDFS G).parent G.distinctVertices.length u x := by
  rw [isAnc_iff] at hcx ⊢
  exact Relation.ReflTransGen.head ⟨hu, hc, hp⟩ hcx

private theorem isAnc_child_cases {G : Graph} {u c x : ℕ}
    (hp : (runDFS G).parent.getD c G.distinctVertices.length = u)
    (hxc : IsAnc (runDFS G).parent G.distinctVertices.length x c) :
    x = c ∨ IsAnc (runDFS G).parent G.distinctVertices.length x u := by
  rw [isAnc_iff] at hxc ⊢
  cases hxc with
  | refl => exact Or.inl rfl
  | tail hxy hyc =>
    have hyu : _ = u := hyc.2.2.symm.trans hp
    exact Or.inr (hyu ▸ hxy)

private theorem isAnc_child_disjoint {G : Graph} {u c₁ c₂ x : ℕ}
    (hc₁ : c₁ < G.distinctVertices.length) (hc₂ : c₂ < G.distinctVertices.length)
    (hp₁ : (runDFS G).parent.getD c₁ G.distinctVertices.length = u)
    (hp₂ : (runDFS G).parent.getD c₂ G.distinctVertices.length = u)
    (hne : c₁ ≠ c₂)
    (h1 : IsAnc (runDFS G).parent G.distinctVertices.length c₁ x)
    (h2 : IsAnc (runDFS G).parent G.distinctVertices.length c₂ x) : False := by
  rcases isAnc_total_of_same_desc h1 h2 with h12 | h21
  · rcases isAnc_child_cases hp₂ h12 with rfl | h1u
    · exact hne rfl
    · have huc1 : IsAnc (runDFS G).parent G.distinctVertices.length u c₁ :=
        isAnc_iff.mpr (Relation.ReflTransGen.single ⟨by
          have := runDFS_parent_le G hc₁; have := isAnc_lt_left h12 hc₂
          rw [isAnc_iff] at h1u; cases h1u with
          | refl => exact hc₁
          | tail _ hstep => exact hstep.2.1, hc₁, hp₁⟩)
      have heq := isAnc_antisymm h1u huc1
      subst heq
      have hadj := runDFS_parent_adj G hc₁ (by rw [hp₁]; exact hc₁)
      rw [hp₁] at hadj; exact hadj.ne rfl
  · rcases isAnc_child_cases hp₁ h21 with rfl | h2u
    · exact hne rfl
    · have huc2 : IsAnc (runDFS G).parent G.distinctVertices.length u c₂ :=
        isAnc_iff.mpr (Relation.ReflTransGen.single ⟨by
          rw [isAnc_iff] at h2u; cases h2u with
          | refl => exact hc₂
          | tail _ hstep => exact hstep.2.1, hc₂, hp₂⟩)
      have heq := isAnc_antisymm h2u huc2
      subst heq
      have hadj := runDFS_parent_adj G hc₂ (by rw [hp₂]; exact hc₂)
      rw [hp₂] at hadj; exact hadj.ne rfl

private theorem isAnc_child_no_edge {G : Graph} {u c₁ c₂ x y : ℕ}
    (hc₁ : c₁ < G.distinctVertices.length) (hc₂ : c₂ < G.distinctVertices.length)
    (hp₁ : (runDFS G).parent.getD c₁ G.distinctVertices.length = u)
    (hp₂ : (runDFS G).parent.getD c₂ G.distinctVertices.length = u)
    (hne : c₁ ≠ c₂)
    (hx : IsAnc (runDFS G).parent G.distinctVertices.length c₁ x)
    (hy : IsAnc (runDFS G).parent G.distinctVertices.length c₂ y) :
    ¬ G.toSimpleGraph.Adj (G.distinctVertices.getD x 0) (G.distinctVertices.getD y 0) := by
  intro hadj
  have hxlt := isAnc_lt_right hx hc₁
  have hylt := isAnc_lt_right hy hc₂
  rcases runDFS_no_cross_edges_isAnc G hxlt hylt hadj with hyx | hxy
  · exact isAnc_child_disjoint hc₁ hc₂ hp₁ hp₂ hne hx
      (isAnc_iff.mpr (Relation.ReflTransGen.trans (isAnc_iff.mp hy) (isAnc_iff.mp hyx)))
  · exact isAnc_child_disjoint hc₁ hc₂ hp₁ hp₂ hne
      (isAnc_iff.mpr (Relation.ReflTransGen.trans (isAnc_iff.mp hx) (isAnc_iff.mp hxy))) hy

private theorem exists_dfsRoot (G : Graph) :
    ∀ (m x : ℕ), x < G.distinctVertices.length →
      G.distinctVertices.length - (runDFS G).postOrder.idxOf x ≤ m →
      ∃ r < G.distinctVertices.length,
        (runDFS G).parent.getD r G.distinctVertices.length = G.distinctVertices.length ∧
        IsAnc (runDFS G).parent G.distinctVertices.length r x := by
  intro m
  induction m with
  | zero =>
    intro x hx hidx
    have hlt : (runDFS G).postOrder.idxOf x < G.distinctVertices.length := by
      rw [← runDFS_postOrder_length G]
      exact List.idxOf_lt_length_iff.mpr ((runDFS_mem_postOrder_iff G).mpr hx)
    omega
  | succ m ih =>
    intro x hx hidx
    by_cases hp : (runDFS G).parent.getD x G.distinctVertices.length < G.distinctVertices.length
    · set p := (runDFS G).parent.getD x G.distinctVertices.length
      have hlt_idx := runDFS_parent_idxOf_lt G hx hp rfl
      obtain ⟨r, hr, hroot, hrp⟩ := ih p hp (by omega)
      exact ⟨r, hr, hroot,
        isAnc_iff.mpr (Relation.ReflTransGen.tail (isAnc_iff.mp hrp) ⟨hp, hx, rfl⟩)⟩
    · have hle := runDFS_parent_le G hx
      exact ⟨x, hx, by omega, isAnc_iff.mpr Relation.ReflTransGen.refl⟩

private theorem dfsRoot_unique {G : Graph} {r₁ r₂ x : ℕ}
    (hr₁ : (runDFS G).parent.getD r₁ G.distinctVertices.length = G.distinctVertices.length)
    (hr₂ : (runDFS G).parent.getD r₂ G.distinctVertices.length = G.distinctVertices.length)
    (h1 : IsAnc (runDFS G).parent G.distinctVertices.length r₁ x)
    (h2 : IsAnc (runDFS G).parent G.distinctVertices.length r₂ x) : r₁ = r₂ := by
  rcases isAnc_total_of_same_desc h1 h2 with h12 | h21
  · rw [isAnc_iff] at h12
    cases h12 with
    | refl => rfl
    | tail _ hstep => have := hstep.2.2; rw [hr₂] at this; have := hstep.1; omega
  · rw [isAnc_iff] at h21
    cases h21 with
    | refl => rfl
    | tail _ hstep => have := hstep.2.2; rw [hr₁] at this; have := hstep.1; omega

private theorem dfsRoot_no_edge {G : Graph} {r₁ r₂ x y : ℕ}
    (hr₁_lt : r₁ < G.distinctVertices.length) (hr₂_lt : r₂ < G.distinctVertices.length)
    (hr₁ : (runDFS G).parent.getD r₁ G.distinctVertices.length = G.distinctVertices.length)
    (hr₂ : (runDFS G).parent.getD r₂ G.distinctVertices.length = G.distinctVertices.length)
    (hne : r₁ ≠ r₂)
    (hx : IsAnc (runDFS G).parent G.distinctVertices.length r₁ x)
    (hy : IsAnc (runDFS G).parent G.distinctVertices.length r₂ y) :
    ¬ G.toSimpleGraph.Adj (G.distinctVertices.getD x 0) (G.distinctVertices.getD y 0) := by
  intro hadj
  have hxlt := isAnc_lt_right hx hr₁_lt
  have hylt := isAnc_lt_right hy hr₂_lt
  rcases runDFS_no_cross_edges_isAnc G hxlt hylt hadj with hyx | hxy
  · exact hne (dfsRoot_unique hr₁ hr₂ hx
      (isAnc_iff.mpr (Relation.ReflTransGen.trans (isAnc_iff.mp hy) (isAnc_iff.mp hyx))))
  · exact hne (dfsRoot_unique hr₁ hr₂
      (isAnc_iff.mpr (Relation.ReflTransGen.trans (isAnc_iff.mp hx) (isAnc_iff.mp hxy))) hy)

/-! ### Correctness of the bottom-up DP invariant -/

private def vertexIdx (G : Graph) (v : {v // v ∈ G.vertices}) : ℕ :=
  (G.vertexEquiv.symm v).1

private theorem vertexIdx_lt (G : Graph) (v : {v // v ∈ G.vertices}) :
    vertexIdx G v < G.distinctVertices.length := (G.vertexEquiv.symm v).2

private theorem vertexEquiv_vertexIdx (G : Graph) (v : {v // v ∈ G.vertices}) :
    G.vertexEquiv ⟨vertexIdx G v, vertexIdx_lt G v⟩ = v :=
  G.vertexEquiv.apply_symm_apply v

private theorem vertexIdx_vertexEquiv (G : Graph) (i : Fin G.distinctVertices.length) :
    vertexIdx G (G.vertexEquiv i) = i.1 := by
  simp [vertexIdx]

private theorem val_eq_getD_vertexIdx (G : Graph) (v : {v // v ∈ G.vertices}) :
    v.1 = G.distinctVertices.getD (vertexIdx G v) 0 := by
  conv_lhs => rw [← vertexEquiv_vertexIdx G v]
  exact Graph.vertexEquiv_apply G _

/-- Boundary embedding for `u < n` given by `dfsAncestors (runDFS G).parent n u`. -/
private def ancEmb (G : Graph) (u : ℕ) (hu : u < G.distinctVertices.length) :
    Fin (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length ↪
      {v // v ∈ G.vertices} where
  toFun i := G.vertexEquiv ⟨(dfsAncestors (runDFS G).parent G.distinctVertices.length u)[i.1]'i.2,
    dfsAncestors_lt G hu (List.getElem_mem i.2)⟩
  inj' i j heq := by
    have h1 := G.vertexEquiv.injective heq
    have h2 : (dfsAncestors (runDFS G).parent G.distinctVertices.length u)[i.1]'i.2 =
        (dfsAncestors (runDFS G).parent G.distinctVertices.length u)[j.1]'j.2 :=
      congrArg Fin.val h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff (dfsAncestors_nodup G hu)).mp h2)

private theorem ancEmb_val (G : Graph) {u : ℕ} (hu : u < G.distinctVertices.length)
    (i : Fin (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length) :
    (ancEmb G u hu i).1 =
      G.distinctVertices.getD
        ((dfsAncestors (runDFS G).parent G.distinctVertices.length u).getD i.1 0) 0 := by
  change (G.vertexEquiv _).1 = _
  rw [Graph.vertexEquiv_apply]
  simp [List.getD_eq_getElem?_getD, i.2]

private lemma ancEmb_apply (G : Graph) {u : ℕ} (hu : u < G.distinctVertices.length)
    (i : Fin (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length) :
    ancEmb G u hu i = G.vertexEquiv
      ⟨(dfsAncestors (runDFS G).parent G.distinctVertices.length u)[i.1],
        dfsAncestors_lt G hu (List.getElem_mem i.2)⟩ := rfl

private theorem mem_range_ancEmb_iff (G : Graph) {u : ℕ} (hu : u < G.distinctVertices.length)
    (v : {v // v ∈ G.vertices}) :
    v ∈ Set.range (ancEmb G u hu) ↔
      IsAnc (runDFS G).parent G.distinctVertices.length (vertexIdx G v) u := by
  rw [← dfsAncestors_mem_iff G hu, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, i.2, by rw [ancEmb_apply, vertexIdx_vertexEquiv]⟩
  · rintro ⟨i, hi, hget⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    apply G.vertexEquiv.symm.injective
    ext
    change (G.vertexEquiv.symm (G.vertexEquiv _)).1 = vertexIdx G v
    simpa [Equiv.symm_apply_apply] using hget

/-- Closed DFS subtree of `u`: `u`'s ancestors together with `u`'s descendants. -/
private def closedSubtree (G : Graph) (u : ℕ) : Set {v // v ∈ G.vertices} :=
  { v | IsAnc (runDFS G).parent G.distinctVertices.length u (vertexIdx G v) ∨
        IsAnc (runDFS G).parent G.distinctVertices.length (vertexIdx G v) u }

private theorem realizes_congr_emb {V : Type*} {G : SimpleGraph V} {U : Set V} {k s : ℕ}
    {S₁ S₂ : Fin s ↪ V} (heq : ∀ i, S₁ i = S₂ i) (p : RankingProfile k s) :
    p.Realizes G U S₁ ↔ p.Realizes G U S₂ := by
  have hS : S₁ = S₂ := DFunLike.ext S₁ S₂ heq
  subst hS; rfl

/-- Child embedding with boundary `Fin (anc_u.length + 1)` agreeing with `ancEmb G u` on `castSucc`
and mapping `Fin.last` to `c`. -/
private def childAncEmb (G : Graph) {u c : ℕ} (hu : u < G.distinctVertices.length)
    (hc : c < G.distinctVertices.length)
    (hp : (runDFS G).parent.getD c G.distinctVertices.length = u) :
    Fin ((dfsAncestors (runDFS G).parent G.distinctVertices.length u).length + 1) ↪
      {v // v ∈ G.vertices} where
  toFun i :=
    if h : i.1 < (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length then
      ancEmb G u hu ⟨i.1, h⟩
    else G.vertexEquiv ⟨c, hc⟩
  inj' i j heq := by
    have hanc_eq := dfsAncestors_eq_child G hc (by rw [hp]; exact hu)
    rw [hp] at hanc_eq
    have hc_not_anc : c ∉ dfsAncestors (runDFS G).parent G.distinctVertices.length u := by
      have hnd := dfsAncestors_nodup G hc
      rw [hanc_eq, List.nodup_append] at hnd
      intro hmem
      exact hnd.2.2 c hmem c (List.mem_singleton_self c) rfl
    dsimp only at heq
    split_ifs at heq with hi hj hj
    · have h := (ancEmb G u hu).injective heq
      exact Fin.ext (Fin.mk.inj h)
    · have hmem : G.vertexEquiv ⟨c, hc⟩ ∈ Set.range (ancEmb G u hu) := ⟨⟨i.1, hi⟩, heq⟩
      rw [mem_range_ancEmb_iff, vertexIdx_vertexEquiv, ← dfsAncestors_mem_iff G hu] at hmem
      exact False.elim (hc_not_anc hmem)
    · have hmem : G.vertexEquiv ⟨c, hc⟩ ∈ Set.range (ancEmb G u hu) := ⟨⟨j.1, hj⟩, heq.symm⟩
      rw [mem_range_ancEmb_iff, vertexIdx_vertexEquiv, ← dfsAncestors_mem_iff G hu] at hmem
      exact False.elim (hc_not_anc hmem)
    · exact Fin.ext (by omega)

private lemma childAncEmb_apply (G : Graph) {u c : ℕ} (hu : u < G.distinctVertices.length)
    (hc : c < G.distinctVertices.length)
    (hp : (runDFS G).parent.getD c G.distinctVertices.length = u)
    (i : Fin ((dfsAncestors (runDFS G).parent G.distinctVertices.length u).length + 1)) :
    childAncEmb G hu hc hp i =
      if h : i.1 < (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length then
        ancEmb G u hu ⟨i.1, h⟩
      else G.vertexEquiv ⟨c, hc⟩ := rfl

private theorem baseTable_spec (G : Graph) {u k d pad : ℕ}
    (hu : u < G.distinctVertices.length) (hk : 0 < k) :
    let anc := dfsAncestors (runDFS G).parent G.distinctVertices.length u
    (baseTable G anc k d anc.length pad).length = pad ∧
    ∀ p < pad, (baseTable G anc k d anc.length pad).getD p false = true ↔
      ∃ hv : isValidCode k d anc.length p = true,
        (decodeProfile k d anc.length p hv).Realizes G.induced
          (Set.range (ancEmb G u hu)) (ancEmb G u hu) := by
  intro anc
  refine ⟨by simp [baseTable], fun p hp => ?_⟩
  simp only [baseTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp,
    Option.map_some, Option.getD_some]
  rw [isBaseCode_eq_true_iff G anc (ancEmb G u hu) (ancEmb_val G hu)]
  constructor
  · rintro ⟨hv, h⟩; exact ⟨hv, (realizes_base_iff G.induced hk _ _).mpr h⟩
  · rintro ⟨hv, h⟩; exact ⟨hv, (realizes_base_iff G.induced hk _ _).mp h⟩

private theorem forgetTable_spec (G : Graph) {U : Set {v // v ∈ G.vertices}} {k d s pad : ℕ}
    (S' : Fin (s + 1) ↪ {v // v ∈ G.vertices}) (hlast : S' (Fin.last s) ∈ U)
    (hsd : s + 1 ≤ d) (hpad : pad = 2 ^ (k * (d * d + 2 * d)))
    {tblChild : List Bool}
    (htbl : ∀ p < pad, tblChild.getD p false = true ↔
      ∃ hv : isValidCode k d (s + 1) p = true,
        (decodeProfile k d (s + 1) p hv).Realizes G.induced U S') :
    (forgetTable k d s pad tblChild).length = pad ∧
    ∀ p < pad, (forgetTable k d s pad tblChild).getD p false = true ↔
      ∃ hv : isValidCode k d s p = true,
        (decodeProfile k d s p hv).Realizes G.induced U (Fin.castSuccEmb.trans S') := by
  refine ⟨by simp [forgetTable], fun p hp => ?_⟩
  simp only [forgetTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp,
    Option.map_some, Option.getD_some, Bool.and_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨hv, pC, hpC, hmemC, hforg⟩
    obtain ⟨hvC, hrealC⟩ := (htbl pC hpC).mp hmemC
    refine ⟨hv, (realizes_forget_iff G.induced U S' hlast _).mpr
      ⟨decodeProfile k d (s + 1) pC hvC, hrealC, (isForgetCode_eq_true_iff hvC hv).mp hforg⟩⟩
  · rintro ⟨hv, hreal⟩
    obtain ⟨prC, hrealC, hforg⟩ := (realizes_forget_iff G.induced U S' hlast _).mp hreal
    let pC := encodeProfile k d prC
    have hpC : pC < pad := hpad ▸ encodeProfile_lt k d prC
    have hvC : isValidCode k d (s + 1) pC = true := isValidCode_encodeProfile hsd prC
    have hdec : decodeProfile k d (s + 1) pC hvC = prC := decodeProfile_encodeProfile hsd prC
    refine ⟨hv, pC, hpC, (htbl pC hpC).mpr ⟨hvC, hdec.symm ▸ hrealC⟩,
      (isForgetCode_eq_true_iff hvC hv).mpr (hdec.symm ▸ hforg)⟩

private theorem joinTable_spec (G : Graph) {U₁ U₂ : Set {v // v ∈ G.vertices}} {k d s pad : ℕ}
    (S : Fin s ↪ {v // v ∈ G.vertices}) (hS₁ : Set.range S ⊆ U₁) (hS₂ : Set.range S ⊆ U₂)
    (hinter : U₁ ∩ U₂ = Set.range S)
    (hno_cross : ∀ u v, u ∈ U₁ → u ∉ Set.range S → v ∈ U₂ → v ∉ Set.range S → ¬ G.induced.Adj u v)
    (hsd : s ≤ d) (hpad : pad = 2 ^ (k * (d * d + 2 * d)))
    {tbl₁ tbl₂ : List Bool}
    (htbl₁ : ∀ p < pad, tbl₁.getD p false = true ↔
      ∃ hv : isValidCode k d s p = true, (decodeProfile k d s p hv).Realizes G.induced U₁ S)
    (htbl₂ : ∀ p < pad, tbl₂.getD p false = true ↔
      ∃ hv : isValidCode k d s p = true, (decodeProfile k d s p hv).Realizes G.induced U₂ S) :
    (joinTable k d s pad tbl₁ tbl₂).length = pad ∧
    ∀ p < pad, (joinTable k d s pad tbl₁ tbl₂).getD p false = true ↔
      ∃ hv : isValidCode k d s p = true,
        (decodeProfile k d s p hv).Realizes G.induced (U₁ ∪ U₂) S := by
  refine ⟨by simp [joinTable], fun p hp => ?_⟩
  simp only [joinTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp,
    Option.map_some, Option.getD_some, Bool.and_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨hv, p₁, hp₁, hmem₁, p₂, hp₂, hmem₂, hjoin⟩
    obtain ⟨hv₁, hreal₁⟩ := (htbl₁ p₁ hp₁).mp hmem₁
    obtain ⟨hv₂, hreal₂⟩ := (htbl₂ p₂ hp₂).mp hmem₂
    exact ⟨hv, (realizes_join_iff G.induced U₁ U₂ S hS₁ hS₂ hinter hno_cross _).mpr
      ⟨_, _, hreal₁, hreal₂, (isJoinCode_eq_true_iff hv₁ hv₂ hv).mp hjoin⟩⟩
  · rintro ⟨hv, hreal⟩
    obtain ⟨pr₁, pr₂, hreal₁, hreal₂, hjoin⟩ :=
      (realizes_join_iff G.induced U₁ U₂ S hS₁ hS₂ hinter hno_cross _).mp hreal
    let p₁ := encodeProfile k d pr₁
    let p₂ := encodeProfile k d pr₂
    have hp₁ : p₁ < pad := hpad ▸ encodeProfile_lt k d pr₁
    have hp₂ : p₂ < pad := hpad ▸ encodeProfile_lt k d pr₂
    have hv₁ := isValidCode_encodeProfile hsd pr₁
    have hv₂ := isValidCode_encodeProfile hsd pr₂
    have hd₁ := decodeProfile_encodeProfile hsd pr₁
    have hd₂ := decodeProfile_encodeProfile hsd pr₂
    refine ⟨hv, p₁, hp₁, (htbl₁ p₁ hp₁).mpr ⟨hv₁, hd₁.symm ▸ hreal₁⟩,
      p₂, hp₂, (htbl₂ p₂ hp₂).mpr ⟨hv₂, hd₂.symm ▸ hreal₂⟩,
      (isJoinCode_eq_true_iff hv₁ hv₂ hv).mpr (by rw [hd₁, hd₂]; exact hjoin)⟩

private theorem dpVertexTable_spec (G : Graph) {u k d pad : ℕ}
    (hu : u < G.distinctVertices.length) (hk : 0 < k) (hd : d = dfsDepth G)
    (hpad : pad = 2 ^ (k * (d * d + 2 * d))) {tables : List (List Bool)}
    (hchildren : ∀ (c : ℕ) (hc : c < G.distinctVertices.length),
      (runDFS G).parent.getD c G.distinctVertices.length = u →
      ∀ p < pad, (tables.getD c []).getD p false = true ↔
        ∃ hv : isValidCode k d
            (dfsAncestors (runDFS G).parent G.distinctVertices.length c).length p = true,
          (decodeProfile k d _ p hv).Realizes G.induced (closedSubtree G c) (ancEmb G c hc)) :
    let anc := dfsAncestors (runDFS G).parent G.distinctVertices.length u
    (dpVertexTable G (runDFS G).parent k d pad tables u).length = pad ∧
    ∀ p < pad, (dpVertexTable G (runDFS G).parent k d pad tables u).getD p false = true ↔
      ∃ hv : isValidCode k d anc.length p = true,
        (decodeProfile k d anc.length p hv).Realizes G.induced (closedSubtree G u)
          (ancEmb G u hu) := by
  set n := G.distinctVertices.length
  set par := (runDFS G).parent
  set anc := dfsAncestors par n u
  set s := anc.length
  have hsd : s ≤ d := hd ▸ dfsAncestors_length_le_dfsDepth G hu
  let children := (List.range n).filter fun c => par.getD c n == u
  -- Helper: set accumulated after processing a list `cs` of children of `u`
  let unionOf : List ℕ → Set {v // v ∈ G.vertices} := fun cs =>
    Set.range (ancEmb G u hu) ∪ { v | ∃ c ∈ cs, v ∈ closedSubtree G c }
  have hfold_spec : ∀ (cs : List ℕ), cs.Nodup →
      (∀ c ∈ cs, c < n ∧ par.getD c n = u) →
      let acc := cs.foldl
        (fun a c => joinTable k d s pad a (forgetTable k d s pad (tables.getD c [])))
        (baseTable G anc k d s pad)
      acc.length = pad ∧
      ∀ p < pad, acc.getD p false = true ↔
        ∃ hv : isValidCode k d s p = true,
          (decodeProfile k d s p hv).Realizes G.induced (unionOf cs) (ancEmb G u hu) := by
    intro cs
    induction cs using List.reverseRecOn with
    | nil =>
      intro _ _
      have hunion : unionOf [] = Set.range (ancEmb G u hu) := by
        ext v; simp [unionOf]
      rw [hunion]
      exact baseTable_spec G hu hk
    | append_singleton cs c ih =>
      intro hnd hcs
      have hnd' : cs.Nodup ∧ c ∉ cs := by
        rw [List.nodup_append] at hnd
        exact ⟨hnd.1, fun hc => hnd.2.2 c hc c (List.mem_singleton_self c) rfl⟩
      have hcs' : ∀ x ∈ cs, x < n ∧ par.getD x n = u := fun x hx =>
        hcs x (List.mem_append_left _ hx)
      obtain ⟨hc_lt, hc_par⟩ := hcs c (List.mem_append_right _ (List.mem_singleton_self c))
      obtain ⟨_, hacc⟩ := ih hnd'.1 hcs'
      have hanc_c : dfsAncestors par n c = anc ++ [c] := by
        have h1 := dfsAncestors_eq_child G hc_lt (by rw [hc_par]; exact hu)
        rwa [hc_par] at h1
      have hlen_c : (dfsAncestors par n c).length = s + 1 := by simp [hanc_c, s]
      have hsd_c : s + 1 ≤ d := by
        rw [← hlen_c]; exact hd ▸ dfsAncestors_length_le_dfsDepth G hc_lt
      -- Transport child table invariant from `ancEmb G c hc_lt` to `childAncEmb G hu hc_lt hc_par`
      have hchild_tbl : ∀ p < pad, (tables.getD c []).getD p false = true ↔
          ∃ hv : isValidCode k d (s + 1) p = true,
            (decodeProfile k d (s + 1) p hv).Realizes G.induced (closedSubtree G c)
              (childAncEmb G hu hc_lt hc_par) := by
        intro p hp
        rw [hchildren c hc_lt hc_par p hp]
        -- Cast across `hlen_c : (dfsAncestors par n c).length = s + 1`
        have hcongr_emb : ∀ (hv₁ : isValidCode k d (dfsAncestors par n c).length p = true)
            (hv₂ : isValidCode k d (s + 1) p = true),
            (decodeProfile k d (dfsAncestors par n c).length p hv₁).Realizes G.induced
              (closedSubtree G c) (ancEmb G c hc_lt) ↔
            (decodeProfile k d (s + 1) p hv₂).Realizes G.induced
              (closedSubtree G c) (childAncEmb G hu hc_lt hc_par) := by
          intro hv₁ hv₂
          have hS_eq : ∀ (i : Fin (s + 1)),
              ancEmb G c hc_lt ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_c.symm⟩ =
                childAncEmb G hu hc_lt hc_par i := by
            intro i
            apply G.vertexEquiv.symm.injective
            ext
            rw [ancEmb_apply, childAncEmb_apply]
            split_ifs with hi
            · rw [ancEmb_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              dsimp only
              have hget : (dfsAncestors par n c)[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_c.symm) =
                  (anc ++ [c])[i.1]'(by rw [← hanc_c]; exact Nat.lt_of_lt_of_eq i.2 hlen_c.symm) :=
                by simp only [hanc_c]
              rw [hget]
              exact List.getElem_append_left hi
            · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              dsimp only
              have hget : (dfsAncestors par n c)[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_c.symm) =
                  (anc ++ [c])[i.1]'(by rw [← hanc_c]; exact Nat.lt_of_lt_of_eq i.2 hlen_c.symm) :=
                by simp only [hanc_c]
              have hi_ge : anc.length ≤ i.1 := by
                change ¬ i.1 < anc.length at hi; omega
              have hi_lt : i.1 < anc.length + 1 := i.2
              rw [hget, List.getElem_append_right hi_ge]
              have hsub : i.1 - anc.length = 0 := by omega
              simp [hsub]
          have hrng : Set.range (ancEmb G c hc_lt) =
              Set.range (childAncEmb G hu hc_lt hc_par) := by
            ext x; constructor
            · rintro ⟨j, rfl⟩
              exact ⟨⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen_c⟩,
                (hS_eq ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen_c⟩).symm⟩
            · rintro ⟨j, rfl⟩
              exact ⟨⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen_c.symm⟩, hS_eq j⟩
          simp only [RankingProfile.realizes_iff, RankingProfile.realizesBy_iff]
          constructor <;> rintro ⟨f, hvr, hcol, hreach, hhas⟩
          · refine ⟨f, hvr, fun i => ?_, fun r i j => ?_, fun r i => ?_⟩
            · rw [← hS_eq i, hcol ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_c.symm⟩]
              exact Fin.ext (by rw [decodeProfile_col_val, decodeProfile_col_val])
            · rw [← hS_eq i, ← hS_eq j, decodeProfile_reach]
              simpa only [decodeProfile_reach] using
                hreach r ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_c.symm⟩
                  ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen_c.symm⟩
            · rw [← hS_eq i, ← hrng, decodeProfile_hasInt]
              simpa only [decodeProfile_hasInt] using
                hhas r ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_c.symm⟩
          · refine ⟨f, hvr, fun i => ?_, fun r i j => ?_, fun r i => ?_⟩
            · have hi := hS_eq ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_c⟩
              rw [show (⟨i.1, _⟩ : Fin (dfsAncestors par n c).length) = i from Fin.ext rfl] at hi
              rw [hi, hcol ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_c⟩]
              exact Fin.ext (by rw [decodeProfile_col_val, decodeProfile_col_val])
            · have hi := hS_eq ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_c⟩
              have hj := hS_eq ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen_c⟩
              rw [show (⟨i.1, _⟩ : Fin (dfsAncestors par n c).length) = i from Fin.ext rfl] at hi
              rw [show (⟨j.1, _⟩ : Fin (dfsAncestors par n c).length) = j from Fin.ext rfl] at hj
              rw [hi, hj, decodeProfile_reach]
              simpa only [decodeProfile_reach] using
                hreach r ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_c⟩
                  ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen_c⟩
            · have hi := hS_eq ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_c⟩
              rw [show (⟨i.1, _⟩ : Fin (dfsAncestors par n c).length) = i from Fin.ext rfl] at hi
              rw [hi, hrng, decodeProfile_hasInt]
              simpa only [decodeProfile_hasInt] using
                hhas r ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen_c⟩
        constructor
        · rintro ⟨hv₁, hr₁⟩
          have hv₂ : isValidCode k d (s + 1) p = true := hlen_c ▸ hv₁
          exact ⟨hv₂, (hcongr_emb hv₁ hv₂).mp hr₁⟩
        · rintro ⟨hv₂, hr₂⟩
          have hv₁ : isValidCode k d (dfsAncestors par n c).length p = true := hlen_c.symm ▸ hv₂
          exact ⟨hv₁, (hcongr_emb hv₁ hv₂).mpr hr₂⟩
      have hlast_mem : childAncEmb G hu hc_lt hc_par (Fin.last s) ∈ closedSubtree G c := by
        have hval : childAncEmb G hu hc_lt hc_par (Fin.last s) = G.vertexEquiv ⟨c, hc_lt⟩ := by
          rw [childAncEmb_apply]
          split_ifs with h
          · exact absurd h (by simp [s, anc, par, n])
          · rfl
        rw [hval]
        exact Or.inl (by rw [vertexIdx_vertexEquiv]; exact isAnc_iff.mpr Relation.ReflTransGen.refl)
      have hcast_eq : ∀ i : Fin s,
          (Fin.castSuccEmb.trans (childAncEmb G hu hc_lt hc_par)) i = ancEmb G u hu i := fun i => by
        change childAncEmb G hu hc_lt hc_par i.castSucc = ancEmb G u hu i
        rw [childAncEmb_apply]
        split_ifs with h
        · rfl
        · exact absurd i.2 h
      have hforg_spec : ∀ p < pad, (forgetTable k d s pad (tables.getD c [])).getD p false = true ↔
          ∃ hv : isValidCode k d s p = true,
            (decodeProfile k d s p hv).Realizes G.induced (closedSubtree G c) (ancEmb G u hu) := by
        intro p hp
        rw [(forgetTable_spec G (childAncEmb G hu hc_lt hc_par) hlast_mem hsd_c hpad hchild_tbl).2
          p hp]
        constructor
        · rintro ⟨hv, h⟩; exact ⟨hv, (realizes_congr_emb hcast_eq _).mp h⟩
        · rintro ⟨hv, h⟩; exact ⟨hv, (realizes_congr_emb hcast_eq _).mpr h⟩
      -- Verify separator hypotheses for `joinTable_spec` between `unionOf cs` and
      -- `closedSubtree G c`
      have hS₁ : Set.range (ancEmb G u hu) ⊆ unionOf cs := Set.subset_union_left
      have hS₂ : Set.range (ancEmb G u hu) ⊆ closedSubtree G c := by
        intro v hv
        rw [mem_range_ancEmb_iff] at hv
        exact Or.inr (isAnc_iff.mpr
          (Relation.ReflTransGen.tail (isAnc_iff.mp hv) ⟨hu, hc_lt, hc_par⟩))
      have hinter : unionOf cs ∩ closedSubtree G c = Set.range (ancEmb G u hu) := by
        apply Set.Subset.antisymm _ (Set.subset_inter hS₁ hS₂)
        intro v ⟨hv1, hv2⟩
        rw [mem_range_ancEmb_iff]
        rcases hv1 with hv_anc | ⟨c', hc'_mem, hv_c'⟩
        · exact (mem_range_ancEmb_iff G hu v).mp hv_anc
        · obtain ⟨hc'_lt, hc'_par⟩ := hcs' c' hc'_mem
          have hne : c' ≠ c := fun h => hnd'.2 (h ▸ hc'_mem)
          rcases hv_c' with h1 | h1
          · rcases hv2 with h2 | h2
            · exact False.elim (isAnc_child_disjoint hc'_lt hc_lt hc'_par hc_par hne h1 h2)
            · rcases isAnc_child_cases hc_par h2 with hvc | hvu
              · exact False.elim (isAnc_child_disjoint hc'_lt hc_lt hc'_par hc_par hne h1
                  (hvc ▸ isAnc_iff.mpr Relation.ReflTransGen.refl))
              · exact hvu
          · rcases isAnc_child_cases hc'_par h1 with hvc' | hvu
            · rcases hv2 with h2 | h2
              · exact False.elim (isAnc_child_disjoint hc'_lt hc_lt hc'_par hc_par hne
                  (hvc' ▸ isAnc_iff.mpr Relation.ReflTransGen.refl) h2)
              · rcases isAnc_child_cases hc_par h2 with hvc | hvu'
                · exact False.elim (hne (hvc'.symm.trans hvc))
                · exact hvu'
            · exact hvu
      have hno_cross : ∀ x y, x ∈ unionOf cs → x ∉ Set.range (ancEmb G u hu) →
          y ∈ closedSubtree G c → y ∉ Set.range (ancEmb G u hu) → ¬ G.induced.Adj x y := by
        intro x y hx hxnot hy hynot hadj
        rw [mem_range_ancEmb_iff] at hxnot hynot
        rcases hx with hx_anc | ⟨c', hc'_mem, hx_c'⟩
        · exact hxnot ((mem_range_ancEmb_iff G hu x).mp hx_anc)
        · obtain ⟨hc'_lt, hc'_par⟩ := hcs' c' hc'_mem
          have hne : c' ≠ c := fun h => hnd'.2 (h ▸ hc'_mem)
          have hxc' : IsAnc par n c' (vertexIdx G x) := by
            rcases hx_c' with h | h
            · exact h
            · rcases isAnc_child_cases hc'_par h with rfl | hxu
              · exact isAnc_iff.mpr Relation.ReflTransGen.refl
              · exact False.elim (hxnot hxu)
          have hyc : IsAnc par n c (vertexIdx G y) := by
            rcases hy with h | h
            · exact h
            · rcases isAnc_child_cases hc_par h with rfl | hyu
              · exact isAnc_iff.mpr Relation.ReflTransGen.refl
              · exact False.elim (hynot hyu)
          have hadj' : G.toSimpleGraph.Adj (G.distinctVertices.getD (vertexIdx G x) 0)
              (G.distinctVertices.getD (vertexIdx G y) 0) := by
            rw [← val_eq_getD_vertexIdx G x, ← val_eq_getD_vertexIdx G y]; exact hadj
          exact isAnc_child_no_edge hc'_lt hc_lt hc'_par hc_par hne hxc' hyc hadj'
      have hunion_step : unionOf (cs ++ [c]) = unionOf cs ∪ closedSubtree G c := by
        ext v; simp only [unionOf, Set.mem_union, Set.mem_ofPred_eq, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro (h | ⟨x, hx | rfl, hvx⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨x, hx, hvx⟩)
          · exact Or.inr hvx
        · rintro ((h | ⟨x, hx, hvx⟩) | hvc)
          · exact Or.inl h
          · exact Or.inr ⟨x, Or.inl hx, hvx⟩
          · exact Or.inr ⟨c, Or.inr rfl, hvc⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hunion_step]
      exact joinTable_spec G (ancEmb G u hu) hS₁ hS₂ hinter hno_cross hsd hpad hacc hforg_spec
  have hunion_all : unionOf children = closedSubtree G u := by
    ext v
    simp only [unionOf, closedSubtree, Set.mem_union, Set.mem_ofPred_eq, mem_range_ancEmb_iff]
    constructor
    · rintro (h | ⟨c, hc_mem, hv_c⟩)
      · exact Or.inr h
      · simp only [children, List.mem_filter, List.mem_range, beq_iff_eq] at hc_mem
        rcases hv_c with h | h
        · exact Or.inl (isAnc_of_parent_eq hu hc_mem.1 hc_mem.2 h)
        · rcases isAnc_child_cases hc_mem.2 h with heq | hvu
          · exact Or.inl (isAnc_of_parent_eq hu hc_mem.1 hc_mem.2
              (heq ▸ isAnc_iff.mpr Relation.ReflTransGen.refl))
          · exact Or.inr hvu
    · rintro (h | h)
      · rw [isAnc_iff] at h
        cases h using Relation.ReflTransGen.head_induction_on with
        | refl => exact Or.inl (isAnc_iff.mpr Relation.ReflTransGen.refl)
        | @head a b hab hbv _ =>
          refine Or.inr ⟨b, ?_, Or.inl (isAnc_iff.mpr hbv)⟩
          simp only [children, List.mem_filter, List.mem_range, beq_iff_eq]
          exact ⟨hab.2.1, hab.2.2⟩
      · exact Or.inl h
  have hspec := hfold_spec children (List.Nodup.filter _ List.nodup_range) (fun c hc => by
    simp only [children, List.mem_filter, List.mem_range, beq_iff_eq] at hc; exact hc)
  rw [hunion_all] at hspec
  exact hspec

private theorem dpRun_spec (G : Graph) {k d pad : ℕ} (hk : 0 < k) (hd : d = dfsDepth G)
    (hpad : pad = 2 ^ (k * (d * d + 2 * d))) :
    ∀ (u : ℕ) (hu : u < G.distinctVertices.length),
      ((dpRun G k d pad).getD u []).length = pad ∧
      ∀ p < pad, ((dpRun G k d pad).getD u []).getD p false = true ↔
        ∃ hv : isValidCode k d
            (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length p = true,
          (decodeProfile k d _ p hv).Realizes G.induced (closedSubtree G u) (ancEmb G u hu) := by
  set dfs := runDFS G
  set n := G.distinctVertices.length
  have hprefix : ∀ (i : ℕ) (hi : i ≤ dfs.postOrder.length),
      let tbl := (dfs.postOrder.take i).foldl
        (fun t u => listUpdate n t u (dpVertexTable G dfs.parent k d pad t u) [])
        (List.replicate n [])
      tbl.length = n ∧
      ∀ (v : ℕ) (hv : v < n), dfs.postOrder.idxOf v < i →
        (tbl.getD v []).length = pad ∧
        ∀ p < pad, (tbl.getD v []).getD p false = true ↔
          ∃ hv' : isValidCode k d (dfsAncestors dfs.parent n v).length p = true,
            (decodeProfile k d _ p hv').Realizes G.induced (closedSubtree G v) (ancEmb G v hv) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨by simp, fun _ _ hj => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨hlen_prev, hprev⟩ := ih (Nat.le_of_succ_le hi)
      set tblPrev := (dfs.postOrder.take i).foldl
        (fun t u => listUpdate n t u (dpVertexTable G dfs.parent k d pad t u) [])
        (List.replicate n [])
      set u := dfs.postOrder[i]'(Nat.lt_of_succ_le hi)
      have hu : u < n := (runDFS_mem_postOrder_iff G).mp (List.getElem_mem _)
      have hidx_u : dfs.postOrder.idxOf u = i :=
        List.Nodup.idxOf_getElem (runDFS_postOrder_nodup G) i (Nat.lt_of_succ_le hi)
      have htake : dfs.postOrder.take (i + 1) = dfs.postOrder.take i ++ [u] :=
        List.take_succ_eq_append_getElem (Nat.lt_of_succ_le hi)
      have hfold_eq : (dfs.postOrder.take (i + 1)).foldl
            (fun t v => listUpdate n t v (dpVertexTable G dfs.parent k d pad t v) [])
            (List.replicate n []) =
          listUpdate n tblPrev u (dpVertexTable G dfs.parent k d pad tblPrev u) [] := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hfold_eq]
      have hch_prev : ∀ (c : ℕ) (hc : c < n), dfs.parent.getD c n = u →
          ∀ p < pad, (tblPrev.getD c []).getD p false = true ↔
            ∃ hv' : isValidCode k d (dfsAncestors dfs.parent n c).length p = true,
              (decodeProfile k d _ p hv').Realizes G.induced (closedSubtree G c) (ancEmb G c hc) :=
        fun c hc hcp => (hprev c hc (by rw [← hidx_u]; exact runDFS_parent_idxOf_lt G hc hu hcp)).2
      have hu_spec := dpVertexTable_spec G hu hk hd hpad hch_prev
      refine ⟨length_listUpdate .., fun v hv hidx_v => ?_⟩
      rw [getD_listUpdate n tblPrev u _ [] hv]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        exact hu_spec
      · simp only [hvu, ↓reduceIte]
        have hne_i : dfs.postOrder.idxOf v ≠ i := by
          intro heq
          have hv_mem : v ∈ dfs.postOrder := (runDFS_mem_postOrder_iff G).mpr hv
          have hv_lt : dfs.postOrder.idxOf v < dfs.postOrder.length :=
            List.idxOf_lt_length_iff.mpr hv_mem
          have h1 : dfs.postOrder[dfs.postOrder.idxOf v]'hv_lt = v := List.getElem_idxOf hv_lt
          have h2 : dfs.postOrder[dfs.postOrder.idxOf v]'hv_lt = u := by
            simp only [u]; congr 1
          exact hvu (h1.symm.trans h2)
        exact hprev v hv (by omega)
  intro u hu
  have hfull := hprefix dfs.postOrder.length le_rfl
  dsimp only at hfull
  rw [List.take_length] at hfull
  have hu_mem : u ∈ dfs.postOrder := (runDFS_mem_postOrder_iff G).mpr hu
  exact hfull.2 u hu (List.idxOf_lt_length_iff.mpr hu_mem)

theorem dpDecide_eq_true_iff (inst : TreedepthInstance) :
    inst ∈ UnweightedTreedepth ↔ dpDecide inst (2 ^ fptPadExp inst) = true := by
  rw [mem_UnweightedTreedepth_iff]
  unfold dpDecide fptPadExp
  dsimp only
  set G := inst.graph
  set n := G.distinctVertices.length
  set k := min n inst.k
  set d := dfsDepth G
  by_cases hk0 : inst.k = 0
  · simp only [hk0, decide_true, ↓reduceIte, decide_eq_true_eq]
    rw [treedepth_le_iff_exists_ranking]
    constructor
    · rintro ⟨c, _⟩
      by_contra hne
      have hpos : 0 < n := Nat.pos_of_ne_zero hne
      exact Fin.elim0 (c (G.vertexEquiv ⟨0, hpos⟩))
    · intro hn0
      refine ⟨fun v => False.elim (by have := vertexIdx_lt G v; omega), ?_⟩
      rw [isVertexRanking_iff]
      intro u _ _ _ _; exact False.elim (by have := vertexIdx_lt G u; omega)
  · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hnk : n ≤ inst.k
    · simp only [hnk, decide_true, ↓reduceIte, iff_true]
      rw [treedepth_le_iff_exists_ranking]
      refine ⟨fun v => ⟨vertexIdx G v, lt_of_lt_of_le (vertexIdx_lt G v) hnk⟩, ?_⟩
      rw [isVertexRanking_iff]
      intro u v _ huv hceq
      have hidx : G.vertexEquiv.symm u = G.vertexEquiv.symm v :=
        Fin.ext (congrArg (Fin.val : Fin inst.k → ℕ) hceq)
      exact False.elim (huv (G.vertexEquiv.symm.injective hidx))
    · simp only [hnk, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hk_eq : k = inst.k := Nat.min_eq_right (by omega)
      have hk_pos : 0 < k := by omega
      by_cases h2k : 2 ^ k ≤ d
      · simp only [h2k, decide_true, ↓reduceIte, Bool.false_eq_true, iff_false]
        have hlt := lt_treedepth_of_two_pow_le_dfsDepth G h2k
        omega
      · simp only [h2k, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        set pad := 2 ^ (k * (d * d + 2 * d))
        have hspec := dpRun_spec G hk_pos rfl (rfl : pad = 2 ^ (k * (d * d + 2 * d)))
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne, List.any_eq_true, id_eq]
        rw [treedepth_le_iff_exists_ranking, ← hk_eq]
        constructor
        · rintro ⟨c, hvr⟩ r hr
          by_cases hroot : (runDFS G).parent.getD r n = n
          · refine Or.inr ?_
            have hanc_r : dfsAncestors (runDFS G).parent n r = [r] :=
              dfsAncestors_eq_root G hr (by rw [hroot]; exact lt_irrefl _)
            have hsd_r : (dfsAncestors (runDFS G).parent n r).length ≤ d :=
              dfsAncestors_length_le_dfsDepth G hr
            classical
            let pr : RankingProfile k (dfsAncestors (runDFS G).parent n r).length :=
              { col := fun i => c (ancEmb G r hr i)
                reach := fun col i j =>
                  @decide (BoundedWalk G.induced (closedSubtree G r) c col
                    (ancEmb G r hr i) (ancEmb G r hr j)) (Classical.propDecidable _)
                hasInt := fun col i =>
                  @decide (∃ z ∈ closedSubtree G r, z ∉ Set.range (ancEmb G r hr) ∧ c z = col ∧
                    BoundedWalk G.induced (closedSubtree G r) c col (ancEmb G r hr i) z)
                    (Classical.propDecidable _) }
            have hpr_real : pr.Realizes G.induced (closedSubtree G r) (ancEmb G r hr) := by
              rw [RankingProfile.realizes_iff]
              refine ⟨c, RankingProfile.realizesBy_iff.mpr
                ⟨isVertexRankingOn_subset (Set.subset_univ _)
                  (isVertexRankingOn_univ_iff.mpr hvr), fun _ => rfl,
                  fun _ _ _ => by simp [pr], fun _ _ => by simp [pr]⟩⟩
            let p := encodeProfile k d pr
            have hp_lt : p < pad := encodeProfile_lt k d pr
            have hvp := isValidCode_encodeProfile hsd_r pr
            have hdp := decodeProfile_encodeProfile hsd_r pr
            have hmem : ((dpRun G k d pad).getD r []).getD p false = true :=
              ((hspec r hr).2 p hp_lt).mpr ⟨hvp, hdp.symm ▸ hpr_real⟩
            have hlen_tbl := (hspec r hr).1
            have hp_tbl : p < ((dpRun G k d pad).getD r []).length := hlen_tbl.symm ▸ hp_lt
            refine ⟨true, ?_, rfl⟩
            have hget : ((dpRun G k d pad).getD r [])[p]'hp_tbl = true := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_tbl,
                Option.getD_some] at hmem
              exact hmem
            exact hget ▸ List.getElem_mem hp_tbl
          · exact Or.inl hroot
        · intro hall
          have htree_rank : ∀ r < n, (runDFS G).parent.getD r n = n →
              ∃ c_r : {v // v ∈ G.vertices} → Fin k,
                IsVertexRankingOn G.induced (closedSubtree G r) c_r := by
            intro r hr hroot
            rcases hall r hr with hne | ⟨b, hb_mem, rfl⟩
            · exact False.elim (hne hroot)
            · obtain ⟨p, hp_tbl, hget⟩ := List.mem_iff_getElem.mp hb_mem
              have hp_lt : p < pad := (hspec r hr).1 ▸ hp_tbl
              have hmem : ((dpRun G k d pad).getD r []).getD p false = true := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_tbl,
                  Option.getD_some]
                exact hget
              obtain ⟨hv, hreal_r⟩ := ((hspec r hr).2 p hp_lt).mp hmem
              obtain ⟨c_r, hby_r⟩ := RankingProfile.realizes_iff.mp hreal_r
              exact ⟨c_r, (RankingProfile.realizesBy_iff.mp hby_r).1⟩
          have hroot_ex : ∀ v : {v // v ∈ G.vertices},
              ∃ r < n, (runDFS G).parent.getD r n = n ∧
                IsAnc (runDFS G).parent n r (vertexIdx G v) := fun v =>
            exists_dfsRoot G n (vertexIdx G v) (vertexIdx_lt G v) (by omega)
          let rootOf : {v // v ∈ G.vertices} → ℕ := fun v => (hroot_ex v).choose
          have hroot_spec : ∀ v, rootOf v < n ∧ (runDFS G).parent.getD (rootOf v) n = n ∧
              IsAnc (runDFS G).parent n (rootOf v) (vertexIdx G v) := fun v =>
            (hroot_ex v).choose_spec
          let c : {v // v ∈ G.vertices} → Fin k := fun v =>
            (htree_rank (rootOf v) (hroot_spec v).1 (hroot_spec v).2.1).choose v
          refine ⟨c, isVertexRankingOn_univ_iff.mp ?_⟩
          rw [isVertexRankingOn_iff]
          intro u v _ _ huv hceq hbw
          obtain ⟨w, hw⟩ := boundedWalk_iff.mp hbw
          have hsame_root : ∀ x ∈ w.support, rootOf x = rootOf u := by
            have hwalk_root : ∀ {a b : {v // v ∈ G.vertices}} (q : G.induced.Walk a b),
                ∀ x ∈ q.support, rootOf x = rootOf a := by
              intro a b q
              induction q with
              | nil => intro x hx; rw [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ rfl
              | @cons a b' _ hadj q' ih =>
                intro x hx
                have hab_root : rootOf b' = rootOf a := by
                  by_contra hne
                  have hadj' : G.toSimpleGraph.Adj (G.distinctVertices.getD (vertexIdx G a) 0)
                      (G.distinctVertices.getD (vertexIdx G b') 0) := by
                    rw [← val_eq_getD_vertexIdx G a, ← val_eq_getD_vertexIdx G b']; exact hadj
                  exact dfsRoot_no_edge (hroot_spec a).1 (hroot_spec b').1
                    (hroot_spec a).2.1 (hroot_spec b').2.1 (Ne.symm hne)
                    (hroot_spec a).2.2 (hroot_spec b').2.2 hadj'
                rcases List.mem_cons.mp hx with rfl | hx'
                · rfl
                · exact (ih x hx').trans hab_root
            exact hwalk_root w
          set r := rootOf u
          have hr_lt := (hroot_spec u).1
          have hr_root := (hroot_spec u).2.1
          have hvr_r := (htree_rank r hr_lt hr_root).choose_spec
          have hc_eq_r : ∀ x ∈ w.support, c x = (htree_rank r hr_lt hr_root).choose x := by
            intro x hx
            dsimp only [c]
            have hrx := hsame_root x hx
            grind
          have hv_mem : v ∈ w.support := Walk.end_mem_support w
          have hu_mem : u ∈ w.support := Walk.start_mem_support w
          have hu_sub : u ∈ closedSubtree G r := Or.inl (hroot_spec u).2.2
          have hv_sub : v ∈ closedSubtree G r := Or.inl (hsame_root v hv_mem ▸ (hroot_spec v).2.2)
          refine (isVertexRankingOn_iff.mp hvr_r) hu_sub hv_sub huv ?_
            (boundedWalk_iff.mpr ⟨w, fun x hx => ?_⟩)
          · rw [← hc_eq_r u hu_mem, ← hc_eq_r v hv_mem]; exact hceq
          · refine ⟨Or.inl (hsame_root x hx ▸ (hroot_spec x).2.2), ?_⟩
            rw [← hc_eq_r x hx, ← hc_eq_r u hu_mem]
            exact (hw x hx).2

/-! ### Polynomial-time certificates and `UnweightedTreedepth ∈ FPT` -/

theorem computableInPolyTime_fptPadExp :
    ComputableInPolyTime fptPadExp encTreedepthInstance encUnary := by
  unfold fptPadExp
  have hG := encTreedepthInstance_graph_polyTime id'
  have hkBin := encTreedepthInstance_k_polyTime id'
  have hn := (length encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hkU := binary_min_unary' hn hkBin
  have hd := computableInPolyTime_dfsDepth.comp hG
  have hc1 := ComputableInPolyTime.beq hkBin (const (encOut := encNat) 0)
  have hc2 := binary_le' (unary_to_binary.comp hn) hkBin
  have hc3 := binary_le' (binary_two_pow.comp hkU) (unary_to_binary.comp hd)
  have hcond := bool_or.comp ((bool_or.comp (hc1.prod hc2)).prod hc3)
  have hexp := unary_mul' hkU (unary_add' (unary_mul' hd hd) (unary_mul' (const 2) hd))
  refine (hcond.ite' (const 0) hexp).of_enc_eq fun inst => congrArg encUnary ?_
  dsimp only [Function.comp_apply]
  have hbeq : ∀ a b : ℕ, (a == b) = decide (a = b) := fun a b => Bool.eq_iff_iff.mpr (by simp)
  simp only [hbeq]

private theorem computableInPolyTime_baseTable {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → Graph} {anc : γ → List ℕ} {k d s pad : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encGraph)
    (hanc : ComputableInPolyTime anc encIn (encList encUnary))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hpad : ComputableInPolyTime pad encIn encUnary) :
    ComputableInPolyTime (fun x => baseTable (G x) (anc x) (k x) (d x) (s x) (pad x))
      encIn encBits := by
  unfold baseTable
  refine (bits_encList_polyTime encBool).2.comp (mapWithInput (range.comp hpad) ?_)
  have hx := fst encIn encUnary; have hp := snd encIn encUnary
  exact computableInPolyTime_isBaseCode (hG.comp hx) (hanc.comp hx) (hk.comp hx) (hd.comp hx)
    (hs.comp hx) hp

private theorem computableInPolyTime_forgetTable {γ : Type} {encIn : γ ↪ List Bool}
    {k d s pad : γ → ℕ} {tbl : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hpad : ComputableInPolyTime pad encIn encUnary)
    (htbl : ComputableInPolyTime tbl encIn encBits) :
    ComputableInPolyTime (fun x => forgetTable (k x) (d x) (s x) (pad x) (tbl x))
      encIn encBits := by
  unfold forgetTable
  refine (bits_encList_polyTime encBool).2.comp (mapWithInput (range.comp hpad) ?_)
  have hx := fst encIn encUnary; have hpPar := snd encIn encUnary
  have hv := computableInPolyTime_isValidCode (hk.comp hx) (hd.comp hx) (hs.comp hx) hpPar
  have hany : ComputableInPolyTime
      (fun q : γ × ℕ => (List.range (pad q.1)).any fun pC =>
        (tbl q.1).getD pC false && isForgetCode (k q.1) (d q.1) (s q.1) pC q.2)
      (encPair encIn encUnary) encBool := by
    refine anyWithInput (range.comp (hpad.comp hx)) ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hpC := snd (encPair encIn encUnary) encUnary
    have hx' := hx.comp hq
    exact bool_and.comp
      ((bitsGetDWithInput (htbl.comp hx') hpC false).prod
        (computableInPolyTime_isForgetCode (hk.comp hx') (hd.comp hx') (hs.comp hx') hpC
          (hpPar.comp hq)))
  exact bool_and.comp (hv.prod hany)

private theorem computableInPolyTime_joinTable {γ : Type} {encIn : γ ↪ List Bool}
    {k d s pad : γ → ℕ} {tbl₁ tbl₂ : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hpad : ComputableInPolyTime pad encIn encUnary)
    (htbl₁ : ComputableInPolyTime tbl₁ encIn encBits)
    (htbl₂ : ComputableInPolyTime tbl₂ encIn encBits) :
    ComputableInPolyTime (fun x => joinTable (k x) (d x) (s x) (pad x) (tbl₁ x) (tbl₂ x))
      encIn encBits := by
  unfold joinTable
  refine (bits_encList_polyTime encBool).2.comp (mapWithInput (range.comp hpad) ?_)
  have hx := fst encIn encUnary; have hpO := snd encIn encUnary
  have hv := computableInPolyTime_isValidCode (hk.comp hx) (hd.comp hx) (hs.comp hx) hpO
  have hany1 : ComputableInPolyTime
      (fun q : γ × ℕ => (List.range (pad q.1)).any fun p₁ =>
        (tbl₁ q.1).getD p₁ false &&
          (List.range (pad q.1)).any fun p₂ =>
            (tbl₂ q.1).getD p₂ false && isJoinCode (k q.1) (d q.1) (s q.1) p₁ p₂ q.2)
      (encPair encIn encUnary) encBool := by
    refine anyWithInput (range.comp (hpad.comp hx)) ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hp₁ := snd (encPair encIn encUnary) encUnary
    have hx' := hx.comp hq
    have h1 := bitsGetDWithInput (htbl₁.comp hx') hp₁ false
    have hany2 : ComputableInPolyTime
        (fun z : (γ × ℕ) × ℕ => (List.range (pad z.1.1)).any fun p₂ =>
          (tbl₂ z.1.1).getD p₂ false && isJoinCode (k z.1.1) (d z.1.1) (s z.1.1) z.2 p₂ z.1.2)
        (encPair (encPair encIn encUnary) encUnary) encBool := by
      refine anyWithInput (range.comp (hpad.comp hx')) ?_
      have hz := fst (encPair (encPair encIn encUnary) encUnary) encUnary
      have hp₂ := snd (encPair (encPair encIn encUnary) encUnary) encUnary
      have hq' := hq.comp hz; have hx'' := hx.comp hq'
      exact bool_and.comp
        ((bitsGetDWithInput (htbl₂.comp hx'') hp₂ false).prod
          (computableInPolyTime_isJoinCode (hk.comp hx'') (hd.comp hx'') (hs.comp hx'')
            (hp₁.comp hz) hp₂ (hpO.comp hq')))
    exact bool_and.comp (h1.prod hany2)
  exact bool_and.comp (hv.prod hany1)

private theorem computableInPolyTime_dpVertexTable :
    ComputableInPolyTime
      (fun p : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × List (List Bool)) × ℕ =>
        dpVertexTable p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encGraph (encList encUnary))
        (encPair encUnary encUnary)) encUnary) (encList encBits)) encUnary) encBits := by
  unfold dpVertexTable
  set encP := encPair (encPair (encPair (encPair (encPair encGraph (encList encUnary))
    (encPair encUnary encUnary)) encUnary) (encList encBits)) encUnary
  have hp1 := fst (encPair (encPair (encPair (encPair encGraph (encList encUnary))
    (encPair encUnary encUnary)) encUnary) (encList encBits)) encUnary
  have hu := snd (encPair (encPair (encPair (encPair encGraph (encList encUnary))
    (encPair encUnary encUnary)) encUnary) (encList encBits)) encUnary
  have htbls := (snd _ _).comp hp1
  have hp2 := (fst _ _).comp hp1
  have hpad := (snd _ _).comp hp2
  have hp3 := (fst _ _).comp hp2
  have hkd := (snd _ _).comp hp3
  have hk := (fst encUnary encUnary).comp hkd
  have hd := (snd encUnary encUnary).comp hkd
  have hGp := (fst _ _).comp hp3
  have hG := (fst encGraph (encList encUnary)).comp hGp
  have hpar := (snd encGraph (encList encUnary)).comp hGp
  have hn := (length encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hanc := computableInPolyTime_dfsAncestors.comp ((hpar.prod hn).prod hu)
  have hs := (length encUnary).comp hanc
  have hbase := computableInPolyTime_baseTable hG hanc hk hd hs hpad
  have hch : ComputableInPolyTime
      (fun p : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × List (List Bool)) × ℕ =>
        (List.range p.1.1.1.1.1.distinctVertices.length).filter fun c =>
          p.1.1.1.1.2.getD c p.1.1.1.1.1.distinctVertices.length == p.2)
      encP (encList encUnary) := by
    refine filterWithInput (range.comp hn) ?_
    have hx := fst encP encUnary; have hc := snd encP encUnary
    have hget := (optionGetDWithInput (getElem? (hpar.comp hx) hc) (hn.comp hx)).of_enc_eq
      fun z => congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
    exact unary_beq hget (hu.comp hx)
  have hstep : ComputableInPolyTime
      (fun q : (((((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × List (List Bool)) × ℕ) × List Bool) × ℕ) =>
        let p := q.1.1
        let s := (dfsAncestors p.1.1.1.1.2 p.1.1.1.1.1.distinctVertices.length p.2).length
        joinTable p.1.1.1.2.1 p.1.1.1.2.2 s p.1.1.2 q.1.2
          (forgetTable p.1.1.1.2.1 p.1.1.1.2.2 s p.1.1.2 (p.1.2.getD q.2 [])))
      (encPair (encPair encP encBits) encUnary) encBits := by
    have hq1 := fst (encPair encP encBits) encUnary
    have hc := snd (encPair encP encBits) encUnary
    have hp' := (fst encP encBits).comp hq1
    have hacc := (snd encP encBits).comp hq1
    have hgetC := (listGetD (encA := encBits) []).comp ((htbls.comp hp').prod hc)
    have hforg := computableInPolyTime_forgetTable (hk.comp hp') (hd.comp hp') (hs.comp hp')
      (hpad.comp hp') hgetC
    exact computableInPolyTime_joinTable (hk.comp hp') (hd.comp hp') (hs.comp hp')
      (hpad.comp hp') hacc hforg
  exact foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encP) (encB := encBits)
    (par := id)
    (list := fun p => (List.range p.1.1.1.1.1.distinctVertices.length).filter fun c =>
      p.1.1.1.1.2.getD c p.1.1.1.1.1.distinctVertices.length == p.2)
    (step := fun p acc c =>
      let s := (dfsAncestors p.1.1.1.1.2 p.1.1.1.1.1.distinctVertices.length p.2).length
      joinTable p.1.1.1.2.1 p.1.1.1.2.2 s p.1.1.2 acc
        (forgetTable p.1.1.1.2.1 p.1.1.1.2.2 s p.1.1.2 (p.1.2.getD c [])))
    id' hch hbase hstep (B := fun p => p.1.1.2)
    hpad.polyBounded
    (fun p i _ => by
      have hgen : ∀ (l : List ℕ) (acc : List Bool), acc.length = p.1.1.2 →
          (l.foldl (fun a c => joinTable p.1.1.1.2.1 p.1.1.1.2.2
            (dfsAncestors p.1.1.1.1.2 p.1.1.1.1.1.distinctVertices.length p.2).length
            p.1.1.2 a (forgetTable p.1.1.1.2.1 p.1.1.1.2.2
              (dfsAncestors p.1.1.1.1.2 p.1.1.1.1.1.distinctVertices.length p.2).length
              p.1.1.2 (p.1.2.getD c []))) acc).length = p.1.1.2 := by
        intro l; induction l with
        | nil => intro acc ha; exact ha
        | cons _ tl ih => intro acc _; simp only [List.foldl_cons]; exact ih _ (by simp [joinTable])
      dsimp only [id_eq, encBits_apply]
      exact (hgen _ _ (by simp [baseTable])).le)

private theorem computableInPolyTime_dpRun :
    ComputableInPolyTime (fun p : (Graph × (ℕ × ℕ)) × ℕ => dpRun p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encGraph (encPair encUnary encUnary)) encUnary) (encList encBits) := by
  unfold dpRun
  set encP := encPair (encPair encGraph (encPair encUnary encUnary)) encUnary
  have hp1 := fst (encPair encGraph (encPair encUnary encUnary)) encUnary
  have hpad := snd (encPair encGraph (encPair encUnary encUnary)) encUnary
  have hG := (fst encGraph (encPair encUnary encUnary)).comp hp1
  have hkd := (snd encGraph (encPair encUnary encUnary)).comp hp1
  have hk := (fst encUnary encUnary).comp hkd
  have hd := (snd encUnary encUnary).comp hkd
  have hn := (length encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hdfs := computableInPolyTime_runDFS.comp hG
  have hpar := encDFSState_parent_polyTime hdfs
  have hpost := encDFSState_postOrder_polyTime hdfs
  have hinit := replicate hn (const (encOut := encBits) [])
  have hstep : ComputableInPolyTime
      (fun q : (((Graph × (ℕ × ℕ)) × ℕ) × List (List Bool)) × ℕ =>
        listUpdate q.1.1.1.1.distinctVertices.length q.1.2 q.2
          (dpVertexTable q.1.1.1.1 (runDFS q.1.1.1.1).parent q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2
            q.1.2 q.2) [])
      (encPair (encPair encP (encList encBits)) encUnary) (encList encBits) := by
    have hq1 := fst (encPair encP (encList encBits)) encUnary
    have hu := snd (encPair encP (encList encBits)) encUnary
    have hp' := (fst encP (encList encBits)).comp hq1
    have htbls := (snd encP (encList encBits)).comp hq1
    have hval := computableInPolyTime_dpVertexTable.comp
      ((((((hG.comp hp').prod (hpar.comp hp')).prod ((hk.comp hp').prod (hd.comp hp'))).prod
        (hpad.comp hp')).prod htbls).prod hu)
    exact computableInPolyTime_listUpdate (encA := encBits) [] (hn.comp hp') htbls hu hval
  have hB : PolyBounded (fun p => (encP p).length)
      (fun p => p.1.1.distinctVertices.length * (2 * p.2 + 1)) := by
    have h1 := hn.polyBounded
    have h2 := ((PolyBounded.const 2).mul hpad.polyBounded).add (PolyBounded.const 1)
    exact h1.mul h2
  exact foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encP)
    (encB := encList encBits) (par := id) (list := fun p => (runDFS p.1.1).postOrder)
    (step := fun p tables u => listUpdate p.1.1.distinctVertices.length tables u
      (dpVertexTable p.1.1 (runDFS p.1.1).parent p.1.2.1 p.1.2.2 p.2 tables u) [])
    id' hpost hinit hstep (B := fun p => p.1.1.distinctVertices.length * (2 * p.2 + 1)) hB
    (fun p i _ => by
      have hgen : ∀ (l : List ℕ) (tbls : List (List Bool)),
          tbls.length = p.1.1.distinctVertices.length →
          (∀ t ∈ tbls, t.length ≤ p.2) →
          let res := l.foldl (fun tables u => listUpdate p.1.1.distinctVertices.length tables u
            (dpVertexTable p.1.1 (runDFS p.1.1).parent p.1.2.1 p.1.2.2 p.2 tables u) []) tbls
          res.length = p.1.1.distinctVertices.length ∧ ∀ t ∈ res, t.length ≤ p.2 := by
        intro l; induction l with
        | nil => intro tbls hlen hall; exact ⟨hlen, hall⟩
        | cons u tl ih =>
          intro tbls hlen hall
          simp only [List.foldl_cons]
          refine ih _ (length_listUpdate ..) fun t ht => ?_
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
          have hjn : j < p.1.1.distinctVertices.length := by
            rw [length_listUpdate] at hj; exact hj
          have hget : (listUpdate p.1.1.distinctVertices.length tbls u
              (dpVertexTable p.1.1 (runDFS p.1.1).parent p.1.2.1 p.1.2.2 p.2 tbls u) [])[j]'hj =
              if j = u then dpVertexTable p.1.1 (runDFS p.1.1).parent p.1.2.1 p.1.2.2 p.2 tbls u
              else tbls.getD j [] := by
            have := getD_listUpdate p.1.1.distinctVertices.length tbls u
              (dpVertexTable p.1.1 (runDFS p.1.1).parent p.1.2.1 p.1.2.2 p.2 tbls u) [] hjn
            simpa [List.getD_eq_getElem?_getD, hj] using this
          rw [hget]
          split_ifs
          · unfold dpVertexTable; dsimp only
            have hfl : ∀ (cs : List ℕ) (a : List Bool), a.length = p.2 →
                (cs.foldl (fun acc c => joinTable p.1.2.1 p.1.2.2
                  (dfsAncestors (runDFS p.1.1).parent p.1.1.distinctVertices.length u).length p.2
                  acc (forgetTable p.1.2.1 p.1.2.2
                    (dfsAncestors (runDFS p.1.1).parent p.1.1.distinctVertices.length u).length p.2
                    (tbls.getD c []))) a).length = p.2 := by
              intro cs; induction cs with
              | nil => intro a ha; exact ha
              | cons _ rest ihr =>
                intro a _; simp only [List.foldl_cons]; exact ihr _ (by simp [joinTable])
            exact (hfl _ _ (by simp [baseTable])).le
          · have hjl : j < tbls.length := hlen.symm ▸ hjn
            have hge : tbls.getD j [] = tbls[j]'hjl := by simp [List.getD_eq_getElem?_getD, hjl]
            rw [hge]; exact hall _ (List.getElem_mem hjl)
      have hres := hgen ((runDFS p.1.1).postOrder.take i)
        (List.replicate p.1.1.distinctVertices.length [])
        (by simp) (fun t ht => by rw [List.mem_replicate] at ht; simp [ht.2])
      have hlen_enc := length_encList_le encBits _ (fun t ht => hres.2 t ht)
      rw [hres.1] at hlen_enc
      dsimp only [id_eq]
      exact hlen_enc)

theorem computableInPolyTime_dpDecide :
    ComputableInPolyTime (fun p : TreedepthInstance × ℕ => dpDecide p.1 p.2)
      (encPair encTreedepthInstance encUnary) encBool := by
  unfold dpDecide
  set encP := encPair encTreedepthInstance encUnary
  have hinst := fst encTreedepthInstance encUnary
  have hpad := snd encTreedepthInstance encUnary
  have hG := encTreedepthInstance_graph_polyTime hinst
  have hkBin := encTreedepthInstance_k_polyTime hinst
  have hn := (length encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hkU := binary_min_unary' hn hkBin
  have hd := computableInPolyTime_dfsDepth.comp hG
  have hc1 := ComputableInPolyTime.beq hkBin (const (encOut := encNat) 0)
  have hc2 := binary_le' (unary_to_binary.comp hn) hkBin
  have hc3 := binary_le' (binary_two_pow.comp hkU) (unary_to_binary.comp hd)
  have hbr1 := unary_beq hn (const 0)
  have hdp : ComputableInPolyTime
      (fun p : TreedepthInstance × ℕ =>
        let G := p.1.graph
        let n := G.distinctVertices.length
        let dfs := runDFS G
        let tables := dpRun G (min n p.1.k) (dfsDepth G) p.2
        (List.range n).all fun r =>
          !(dfs.parent.getD r n == n) || (tables.getD r []).any id)
      encP encBool := by
    have hpar := encDFSState_parent_polyTime (computableInPolyTime_runDFS.comp hG)
    have htbls := computableInPolyTime_dpRun.comp ((hG.prod (hkU.prod hd)).prod hpad)
    refine allWithInput (range.comp hn) ?_
    have hp := fst encP encUnary; have hr := snd encP encUnary
    have hgetP := (optionGetDWithInput (getElem? (hpar.comp hp) hr) (hn.comp hp)).of_enc_eq
      fun z => congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
    have h1 := bool_not.comp (unary_beq hgetP (hn.comp hp))
    have hgetT := (listGetD (encA := encBits) []).comp ((htbls.comp hp).prod hr)
    have h2 : ComputableInPolyTime
        (fun z : (TreedepthInstance × ℕ) × ℕ =>
          ((dpRun z.1.1.graph (min z.1.1.graph.distinctVertices.length z.1.1.k)
            (dfsDepth z.1.1.graph) z.1.2).getD z.2 []).any id)
        (encPair encP encUnary) encBool :=
      anyWithEncoding (encA := encBool) (encL := encBits) (snd encUnit encBool) (const ()) hgetT
    exact bool_or.comp (h1.prod h2)
  refine (hc1.ite' hbr1 (hc2.ite' (const true) (hc3.ite' (const false) hdp))).of_enc_eq fun p =>
    congrArg encBool ?_
  dsimp only [Function.comp_apply]
  have hbeq : ∀ a b : ℕ, (a == b) = decide (a = b) := fun a b => Bool.eq_iff_iff.mpr (by simp)
  simp only [hbeq]

/-- **Unweighted Treedepth is fixed-parameter tractable** parameterized by the target treedepth `k`
(Reidl et al., ICALP 2014; cited in `thm:fpt`, `main.tex:365-373`). -/
theorem UnweightedTreedepth_mem_FPT :
    UnweightedTreedepth ∈ FPT encTreedepthInstance (·.k) := by
  let μ : TreedepthInstance → ℕ := fun inst => inst.k * (4 ^ inst.k + 2 * 2 ^ inst.k)
  have hνμ : ∀ inst : TreedepthInstance, fptPadExp inst ≤ μ inst := by
    intro inst
    unfold fptPadExp
    dsimp only [μ]
    split_ifs with h
    · exact Nat.zero_le _
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
      rcases h with ⟨⟨_, hnk⟩, h2k⟩
      have hk_eq : min inst.graph.distinctVertices.length inst.k = inst.k :=
        Nat.min_eq_right (by omega)
      rw [hk_eq] at h2k ⊢
      have hd_le : dfsDepth inst.graph ≤ 2 ^ inst.k := by omega
      have hsq : dfsDepth inst.graph * dfsDepth inst.graph ≤ 4 ^ inst.k := by
        calc dfsDepth inst.graph * dfsDepth inst.graph
            ≤ 2 ^ inst.k * 2 ^ inst.k := Nat.mul_le_mul hd_le hd_le
          _ = (2 * 2) ^ inst.k := (Nat.mul_pow 2 2 inst.k).symm
          _ = 4 ^ inst.k := rfl
      exact Nat.mul_le_mul_left inst.k (by omega)
  obtain ⟨δ, hExp⟩ := DecidableInExpTime.of_computableInPolyTime_pad
    computableInPolyTime_dpDecide computableInPolyTime_fptPadExp hνμ dpDecide_eq_true_iff
  exact FPT_subset_FPT_of_le_comp (κ := μ) (κ' := fun inst => inst.k)
    (h := fun k => k * (4 ^ k + 2 * 2 ^ k)) (fun _ => le_rfl) hExp.mem_FPT

end Papers.arxiv_2510_18584
