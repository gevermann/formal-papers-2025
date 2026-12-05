module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Umezaki, Hiroki Shibata, Dominik
   Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, "Counting Distinct (Non-)Crossing
   Substrings in Optimal Time", arXiv:2506.22728, https://arxiv.org/abs/2506.22728. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2506_22728.SuffixTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-!
# Linear-Time LNF Table Construction from Suffix Trees (Section 2.4)

This module formalizes Lemma `lem:LNF-linear` (`main.tex:394-408`) of Umezaki et al.
(`arXiv:2506.22728`): given the compacted suffix tree `STree(w$)` with leaves indexed in
suffix-number order, the longest next factor table `LNF_w[1..n]` is computed in `O(n)`
(`≤ 3 * n + 1`) additional time and `O(n)` space by deleting leaves in ascending suffix-number
order and contracting unary non-root internal nodes in `O(1)` time per step.

## Main definitions

* `computeLnfFromSuffixTreeM`: `O(n)` leaf-deletion and unary-parent-contraction algorithm in
  `TimeM ℕ` (`main.tex:399-408`).
* `IsValidSuffixTreeAlg`, `computeLnfViaSuffixTreeM`: parameterized `T_ST(n) + O(n)` composition
  (`main.tex:396`).

## Main results

* `computeLnfFromSuffixTreeM_time_le`: `computeLnfFromSuffixTreeM st` runs in `≤ 3 * |w| + 1` steps.
* `computeLnfFromSuffixTreeM_ret`: exact correctness `(computeLnfFromSuffixTreeM st).ret.toList =
  lnfTable w`.
* `lem_LNF_linear`: Lemma `lem:LNF-linear` (`main.tex:394-408`) combining correctness and
  `T_ST(n) + 3 * n + 1` running time.
-/

public section

namespace Papers.arxiv_2506_22728

open Finset Cslib.Algorithms.Lean

/-! ### Algorithm for Lemma `lem:LNF-linear` (`main.tex:394-408`) -/

/-- Initialize `(parent, deg, childSum)` arrays of size `st.numNodes` in `st.numNodes` steps. -/
private def initTreeStateM {α : Type*} {w : List α} (st : SuffixTree w) (v : ℕ)
    (par : Array (Option ℕ)) (deg csum : Array ℕ) :
    TimeM ℕ (Array (Option ℕ) × Array ℕ × Array ℕ) :=
  if hv : v < st.numNodes then
    let node : Fin st.numNodes := ⟨v, hv⟩
    let p := (st.parent node).map Fin.val
    let ch := st.children node
    let s := (ch.map Fin.val).sum
    TimeM.tick 1 >>= fun _ =>
      initTreeStateM st (v + 1) (par.push p) (deg.push ch.length) (csum.push s)
  else
    pure (par, deg, csum)
termination_by st.numNodes - v

/-- Main loop of Lemma `lem:LNF-linear` (`main.tex:400-407`): processes leaves in ascending suffix
number order `i = 0, ..., n - 1`, recording the depth of the current parent into `LNF_w[i+1]`,
removing the leaf, and contracting its parent if it becomes a unary non-root internal node. -/
private def lnfDeleteLoopM {α : Type*} {w : List α} (st : SuffixTree w) (i : ℕ)
    (par : Array (Option ℕ)) (deg csum out : Array ℕ) : TimeM ℕ (Array ℕ) :=
  if hi : i < w.length then
    let u := (st.leafOfSuffix ⟨i, hi⟩).1
    let p := (par.getD u none).getD 0
    let dp := if hp : p < st.numNodes then st.depth ⟨p, hp⟩ else 0
    let out' := out.push dp
    let degP := deg.getD p 0 - 1
    let csumP := csum.getD p 0 - u
    let deg' := deg.set! p degP
    let csum' := csum.set! p csumP
    if p ≠ 0 ∧ degP = 1 then
      let c := csumP
      let gp := (par.getD p none).getD 0
      let par' := par.set! c (some gp)
      let csum'' := csum'.set! gp (csum'.getD gp 0 - p + c)
      TimeM.tick 1 >>= fun _ => lnfDeleteLoopM st (i + 1) par' deg' csum'' out'
    else
      TimeM.tick 1 >>= fun _ => lnfDeleteLoopM st (i + 1) par deg' csum' out'
  else
    pure out
termination_by w.length - i

/-- **Linear-time `LNF_w` algorithm from `STree(w)`** (`lem:LNF-linear`, `main.tex:394-408`):
given `st : SuffixTree w`, computes `[LNF_w[1], ..., LNF_w[n]]` in `O(n)` (`≤ 3 * n + 1`) time and
`O(n)` space. -/
def computeLnfFromSuffixTreeM {α : Type*} {w : List α} (st : SuffixTree w) :
    TimeM ℕ (Array ℕ) :=
  initTreeStateM st 0 #[] #[] #[] >>= fun state =>
    lnfDeleteLoopM st 0 state.1 state.2.1 state.2.2 #[]

/-! ### Tree helper lemmas -/

private theorem depth_lt_of_parent {α : Type*} {w : List α} (st : SuffixTree w)
    {p c : Fin st.numNodes} (hpc : st.parent c = some p) : st.depth p < st.depth c := by
  have hc0 : c.1 ≠ 0 := by
    intro h0
    have hc : c = st.root := (st.eq_root_iff c).mpr h0
    rw [hc, st.parent_root_eq] at hpc
    cases hpc
  obtain ⟨p', hp', hlt⟩ := st.parent_some_of_ne_root c hc0
  rw [hp'] at hpc
  injection hpc with hpeq
  subst hpeq
  exact hlt

private theorem exists_child_of_ancestor_ne {α : Type*} {w : List α} (st : SuffixTree w)
    {u v : Fin st.numNodes} (h : IsTreeAncestor st.parent u v) (hne : u ≠ v) :
    ∃ c, st.parent c = some u ∧ IsTreeAncestor st.parent c v := by
  rcases h.cases_head with rfl | ⟨c, huc, hcv⟩
  · exact (hne rfl).elim
  · exact ⟨c, huc, hcv⟩

private theorem depth_lt_of_ancestor_ne {α : Type*} {w : List α} (st : SuffixTree w)
    {u v : Fin st.numNodes} (h : IsTreeAncestor st.parent u v) (hne : u ≠ v) :
    st.depth u < st.depth v := by
  obtain ⟨c, huc, hcv⟩ := exists_child_of_ancestor_ne st h hne
  exact lt_of_lt_of_le (depth_lt_of_parent st huc) (st.depth_le_of_ancestor hcv)

private theorem children_subtrees_disjoint {α : Type*} {w : List α} (st : SuffixTree w)
    {p c₁ c₂ x : Fin st.numNodes}
    (hc₁ : c₁ ∈ st.children p) (hc₂ : c₂ ∈ st.children p) (hne : c₁ ≠ c₂)
    (h1 : IsTreeAncestor st.parent c₁ x) (h2 : IsTreeAncestor st.parent c₂ x) : False := by
  have hp1 : st.parent c₁ = some p := (st.mem_children_iff p c₁).mp hc₁
  have hp2 : st.parent c₂ = some p := (st.mem_children_iff p c₂).mp hc₂
  rcases st.ancestor_total_of_descendant h1 h2 with h12 | h21
  · rcases h12.cases_tail with rfl | ⟨b, hb1, hb2⟩
    · exact hne rfl
    · rw [hp2] at hb2
      injection hb2 with hbp
      subst hbp
      have := st.depth_le_of_ancestor hb1
      have := depth_lt_of_parent st hp1
      omega
  · rcases h21.cases_tail with rfl | ⟨b, hb1, hb2⟩
    · exact hne rfl
    · rw [hp1] at hb2
      injection hb2 with hbp
      subst hbp
      have := st.depth_le_of_ancestor hb1
      have := depth_lt_of_parent st hp2
      omega

/-! ### Correctness and linear-time proof of Lemma `lem:LNF-linear` -/

private theorem initTreeStateM_spec {α : Type*} {w : List α} (st : SuffixTree w) (v : ℕ)
    (par : Array (Option ℕ)) (deg csum : Array ℕ)
    (hv : v ≤ st.numNodes)
    (hpar_sz : par.size = v) (hdeg_sz : deg.size = v) (hcsum_sz : csum.size = v)
    (hpar_eq : ∀ k (hk : k < v), par.getD k none = (st.parent ⟨k, by omega⟩).map Fin.val)
    (hdeg_eq : ∀ k (hk : k < v), deg.getD k 0 = (st.children ⟨k, by omega⟩).length)
    (hcsum_eq : ∀ k (hk : k < v), csum.getD k 0 = ((st.children ⟨k, by omega⟩).map Fin.val).sum) :
    let res := (initTreeStateM st v par deg csum).ret
    res.1.size = st.numNodes ∧ res.2.1.size = st.numNodes ∧ res.2.2.size = st.numNodes ∧
    (∀ k (hk : k < st.numNodes), res.1.getD k none = (st.parent ⟨k, hk⟩).map Fin.val) ∧
    (∀ k (hk : k < st.numNodes), res.2.1.getD k 0 = (st.children ⟨k, hk⟩).length) ∧
    (∀ k (hk : k < st.numNodes), res.2.2.getD k 0 = ((st.children ⟨k, hk⟩).map Fin.val).sum) ∧
    (initTreeStateM st v par deg csum).time = st.numNodes - v := by
  fun_induction initTreeStateM st v par deg csum with
  | case2 v par deg csum hnv =>
    have hveq : v = st.numNodes := by omega
    subst hveq
    rw [TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hpar_sz, hdeg_sz, hcsum_sz, hpar_eq, hdeg_eq, hcsum_eq, by omega⟩
  | case1 v par deg csum hlt node p ch s ih =>
    rw [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have h1 : (par.push p).size = v + 1 := by rw [Array.size_push, hpar_sz]
    have h2 : (deg.push ch.length).size = v + 1 := by rw [Array.size_push, hdeg_sz]
    have h3 : (csum.push s).size = v + 1 := by rw [Array.size_push, hcsum_sz]
    have hgetP : ∀ k (hk : k < v + 1),
        (par.push p).getD k none = (st.parent ⟨k, by omega⟩).map Fin.val := by
      intro k hk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        Array.getElem_push]
      split_ifs with hkv
      · have := hpar_eq k (by omega)
        rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at this
      · have hkeq : k = v := by omega
        subst hkeq; rfl
    have hgetD : ∀ k (hk : k < v + 1),
        (deg.push ch.length).getD k 0 = (st.children ⟨k, by omega⟩).length := by
      intro k hk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        Array.getElem_push]
      split_ifs with hkv
      · have := hdeg_eq k (by omega)
        rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at this
      · have hkeq : k = v := by omega
        subst hkeq; rfl
    have hgetC : ∀ k (hk : k < v + 1),
        (csum.push s).getD k 0 = ((st.children ⟨k, by omega⟩).map Fin.val).sum := by
      intro k hk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        Array.getElem_push]
      split_ifs with hkv
      · have := hcsum_eq k (by omega)
        rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at this
      · have hkeq : k = v := by omega
        subst hkeq; rfl
    obtain ⟨r1, r2, r3, r4, r5, r6, rt⟩ := ih (by omega) h1 h2 h3 hgetP hgetD hgetC
    exact ⟨r1, r2, r3, r4, r5, r6, by omega⟩

private theorem lnfDeleteLoopM_time {α : Type*} {w : List α} (st : SuffixTree w) (i : ℕ)
    (par : Array (Option ℕ)) (deg csum out : Array ℕ) :
    (lnfDeleteLoopM st i par deg csum out).time = w.length - i := by
  fun_induction lnfDeleteLoopM st i par deg csum out with
  | case3 i par deg csum out hni =>
    rw [TimeM.time_pure]; omega
  | case1 i par deg csum out hi u p dp out' degP csumP deg' csum' hcond c gp par' csum'' ih =>
    rw [TimeM.time_bind, TimeM.time_tick, ih]; omega
  | case2 i par deg csum out hi u p dp out' degP csumP deg' csum' hcond ih =>
    rw [TimeM.time_bind, TimeM.time_tick, ih]; omega

/-- **Lemma `lem:LNF-linear` (linear time)** (`main.tex:394-408`):
`computeLnfFromSuffixTreeM st` runs in at most `3 * |w| + 1` unit-cost steps. -/
theorem computeLnfFromSuffixTreeM_time_le {α : Type*} {w : List α} (st : SuffixTree w) :
    (computeLnfFromSuffixTreeM st).time ≤ 3 * w.length + 1 := by
  unfold computeLnfFromSuffixTreeM
  rw [TimeM.time_bind, lnfDeleteLoopM_time]
  have hinit := initTreeStateM_spec st 0 #[] #[] #[] (Nat.zero_le _) rfl rfl rfl
    (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega)
  have hle := st.numNodes_le
  omega

/-- Set of nodes alive in the compacted trie restricted to suffixes `{j | i ≤ j < n}`:
root `0`, remaining leaves `leafOfSuffix j` (`j ≥ i`), and internal nodes that have remaining
leaves in at least two distinct child subtrees of `st`. -/
private noncomputable def aliveNodes {α : Type*} {w : List α} (st : SuffixTree w) (i : ℕ) :
    Finset (Fin st.numNodes) := by
  classical
  exact Finset.univ.filter fun v =>
    v = st.root ∨
    (∃ j : Fin w.length, i ≤ j.1 ∧ v = st.leafOfSuffix j) ∨
    (∃ c₁ c₂, c₁ ∈ st.children v ∧ c₂ ∈ st.children v ∧ c₁ ≠ c₂ ∧
      (∃ j₁ : Fin w.length, i ≤ j₁.1 ∧ IsTreeAncestor st.parent c₁ (st.leafOfSuffix j₁)) ∧
      (∃ j₂ : Fin w.length, i ≤ j₂.1 ∧ IsTreeAncestor st.parent c₂ (st.leafOfSuffix j₂)))

private theorem aliveNodes_zero {α : Type*} {w : List α} (st : SuffixTree w) :
    aliveNodes st 0 = Finset.univ := by
  classical
  ext v
  simp only [aliveNodes, mem_filter, mem_univ, true_and, iff_true]
  by_cases h0 : v.1 = 0
  · exact Or.inl ((st.eq_root_iff v).mpr h0)
  · by_cases hl : ∃ j : Fin w.length, st.leafOfSuffix j = v
    · rcases hl with ⟨j, rfl⟩
      exact Or.inr (Or.inl ⟨j, Nat.zero_le _, rfl⟩)
    · push Not at hl
      right; right
      have h2 := st.internal_two_children v h0 hl
      have hcard : 2 ≤ (st.children v).toFinset.card := by
        rw [List.toFinset_card_of_nodup (st.children_nodup v)]; exact h2
      obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (st.children v).toFinset.card)
      rw [List.mem_toFinset] at hc₁ hc₂
      have hc₁0 : c₁.1 ≠ 0 := by
        intro h; have hc := (st.mem_children_iff v c₁).mp hc₁
        have : c₁ = st.root := (st.eq_root_iff c₁).mpr h
        rw [this, st.parent_root_eq] at hc; cases hc
      have hc₂0 : c₂.1 ≠ 0 := by
        intro h; have hc := (st.mem_children_iff v c₂).mp hc₂
        have : c₂ = st.root := (st.eq_root_iff c₂).mpr h
        rw [this, st.parent_root_eq] at hc; cases hc
      obtain ⟨j₁, hj₁⟩ := st.exists_descendant_leaf c₁ hc₁0
      obtain ⟨j₂, hj₂⟩ := st.exists_descendant_leaf c₂ hc₂0
      exact ⟨c₁, c₂, hc₁, hc₂, hne, ⟨j₁, Nat.zero_le _, hj₁⟩, ⟨j₂, Nat.zero_le _, hj₂⟩⟩

/-- Invariant on `(par, deg, csum)` for the maintained compacted trie of remaining suffixes
`{j | i ≤ j < n}` (`main.tex:401-405`). -/
private structure TreeStateInv {α : Type*} {w : List α} (st : SuffixTree w) (i : ℕ)
    (par : Array (Option ℕ)) (deg csum : Array ℕ) : Prop where
  par_size : par.size = st.numNodes
  deg_size : deg.size = st.numNodes
  csum_size : csum.size = st.numNodes
  par_root : par.getD 0 none = none
  par_alive : ∀ v ∈ aliveNodes st i, v ≠ st.root →
    ∃ p ∈ aliveNodes st i,
      par.getD v.1 none = some p.1 ∧
      IsTreeAncestor st.parent p v ∧ p ≠ v ∧
      ∀ q ∈ aliveNodes st i, IsTreeAncestor st.parent q v → q ≠ v →
        IsTreeAncestor st.parent q p
  deg_alive : ∀ v ∈ aliveNodes st i,
    deg.getD v.1 0 = ((aliveNodes st i).filter fun u => par.getD u.1 none = some v.1).card
  csum_alive : ∀ v ∈ aliveNodes st i,
    csum.getD v.1 0 = ∑ u ∈ (aliveNodes st i).filter (fun u => par.getD u.1 none = some v.1), u.1

private theorem lnf_eq_max_lcp {α : Type*} [DecidableEq α] (w : List α) {i : ℕ}
    (hi : i < w.length) :
    ∀ m : ℕ,
      (∀ j : Fin w.length, i < j.1 → List.lcpLen (w.drop i) (w.drop j.1) ≤ m) →
      (m = 0 ∨ ∃ j : Fin w.length, i < j.1 ∧ m ≤ List.lcpLen (w.drop i) (w.drop j.1)) →
      m = lnf w (i + 1) := by
  intro m hle hex
  apply le_antisymm
  · rcases hex with rfl | ⟨j, hji, hm⟩
    · exact Nat.zero_le _
    · by_cases hm0 : m = 0
      · omega
      · have hm1 : 1 ≤ m := by omega
        have hm_le : m ≤ w.length + 1 - (i + 1) := by
          have := List.lcpLen_le_length_left (w.drop i) (w.drop j.1)
          rw [List.length_drop] at this; omega
        rw [← slice_mem_suffix_iff_le_lnf w (by omega) (by omega) hm1 hm_le,
          mem_nonemptySubstr_iff_infix]
        refine ⟨slice_ne_nil w (by omega) (by omega) (by omega), ?_⟩
        have htake := (List.le_lcpLen_iff.mp hm).2.2
        have hslice_eq : slice w (i + 1) (i + 1 + m - 1) = (w.drop j.1).take m := by
          rw [slice_eq_take_drop w (by omega) (by omega), Nat.add_sub_cancel,
            show i + 1 + m - 1 + 1 - (i + 1) = m by omega, htake]
        rw [hslice_eq, slice_length_eq_drop w (by omega), Nat.add_sub_cancel]
        have hdrop : w.drop j.1 = (w.drop (i + 1)).drop (j.1 - (i + 1)) := by
          rw [List.drop_drop]; congr 1; omega
        rw [hdrop]
        exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  · by_cases h0 : lnf w (i + 1) = 0
    · omega
    · have hl1 : 1 ≤ lnf w (i + 1) := by omega
      have hlle := lnf_le w (i := i + 1) (by omega) (by omega)
      have hmem :=
        (slice_mem_suffix_iff_le_lnf w (i := i + 1) (by omega) (by omega) hl1 hlle).mpr le_rfl
      rw [slice_length_eq_drop w (by omega), Nat.add_sub_cancel,
        mem_nonemptySubstr_iff_infix] at hmem
      rcases hmem.2 with ⟨u, v, huv⟩
      have hlen_sl : (slice w (i + 1) (i + 1 + lnf w (i + 1) - 1)).length = lnf w (i + 1) := by
        rw [length_slice w (by omega) (by omega) (by omega)]; omega
      have hlen_uv : u.length + lnf w (i + 1) + v.length = w.length - (i + 1) := by
        have := congrArg List.length huv
        rw [List.length_append, List.length_append, List.length_drop, hlen_sl] at this
        exact this
      let j : Fin w.length := ⟨i + 1 + u.length, by omega⟩
      have hj_val : j.1 = i + 1 + u.length := rfl
      have hl_le : lnf w (i + 1) ≤ List.lcpLen (w.drop i) (w.drop j.1) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by rw [List.length_drop]; omega, by rw [List.length_drop, hj_val]; omega, ?_⟩
        have hdrop_j : w.drop j.1 = slice w (i + 1) (i + 1 + lnf w (i + 1) - 1) ++ v := by
          have : w.drop j.1 = (w.drop (i + 1)).drop u.length := by rw [hj_val, List.drop_drop]
          rw [this, ← huv, List.append_assoc, List.drop_left' rfl]
        rw [hdrop_j, List.take_left' hlen_sl, slice_eq_take_drop w (by omega) (by omega),
          Nat.add_sub_cancel,
          show i + 1 + lnf w (i + 1) - 1 + 1 - (i + 1) = lnf w (i + 1) by omega]
      exact hl_le.trans (hle j (by omega))

private theorem lca_mem_aliveNodes {α : Type*} [DecidableEq α] {w : List α} (st : SuffixTree w)
    {i : ℕ} {j₁ j₂ : Fin w.length} (hne : j₁ ≠ j₂) (hj₁ : i ≤ j₁.1) (hj₂ : i ≤ j₂.1)
    {q : Fin st.numNodes}
    (hq1 : IsTreeAncestor st.parent q (st.leafOfSuffix j₁))
    (hq2 : IsTreeAncestor st.parent q (st.leafOfSuffix j₂))
    (hqd : st.depth q = List.lcpLen (w.drop j₁.1) (w.drop j₂.1)) :
    q ∈ aliveNodes st i := by
  classical
  simp only [aliveNodes, mem_filter, mem_univ, true_and]
  by_cases hq0 : q = st.root
  · exact Or.inl hq0
  · right; right
    have hq_ne1 : q ≠ st.leafOfSuffix j₁ := fun h => by
      rw [h] at hq2
      exact hne (st.leafOfSuffix_injective (st.leaf_not_proper_ancestor j₁ hq2).symm)
    have hq_ne2 : q ≠ st.leafOfSuffix j₂ := fun h => by
      rw [h] at hq1
      exact hne (st.leafOfSuffix_injective (st.leaf_not_proper_ancestor j₂ hq1))
    obtain ⟨c₁, hc₁p, hc₁i⟩ := exists_child_of_ancestor_ne st hq1 hq_ne1
    obtain ⟨c₂, hc₂p, hc₂j⟩ := exists_child_of_ancestor_ne st hq2 hq_ne2
    have hc_ne : c₁ ≠ c₂ := by
      intro heq; subst heq
      have hle := st.depth_le_lcpLen_of_common_ancestor hne hc₁i hc₂j
      have hlt := depth_lt_of_parent st hc₁p
      omega
    exact ⟨c₁, c₂, (st.mem_children_iff q c₁).mpr hc₁p, (st.mem_children_iff q c₂).mpr hc₂p,
      hc_ne, ⟨j₁, hj₁, hc₁i⟩, ⟨j₂, hj₂, hc₂j⟩⟩

private theorem treeStateInv_parent_depth_eq_lnf {α : Type*} [DecidableEq α] {w : List α}
    (st : SuffixTree w) {i : ℕ} (hi : i < w.length)
    {parO : Array (Option ℕ)} {deg csum : Array ℕ}
    (hinv : TreeStateInv st i parO deg csum) :
    let u := st.leafOfSuffix ⟨i, hi⟩
    ∃ p ∈ aliveNodes st i,
      parO.getD u.1 none = some p.1 ∧ st.depth p = lnf w (i + 1) := by
  classical
  let u := st.leafOfSuffix ⟨i, hi⟩
  have hu_alive : u ∈ aliveNodes st i := by
    simp only [aliveNodes, mem_filter, mem_univ, true_and]
    exact Or.inr (Or.inl ⟨⟨i, hi⟩, le_rfl, rfl⟩)
  have hu_ne : u ≠ st.root := fun h => st.leafOfSuffix_ne_root ⟨i, hi⟩ ((st.eq_root_iff u).mp h)
  obtain ⟨p, hp_alive, hp_par, hp_anc, hp_ne, hp_max⟩ := hinv.par_alive u hu_alive hu_ne
  refine ⟨p, hp_alive, hp_par, ?_⟩
  apply lnf_eq_max_lcp w hi (st.depth p)
  · intro j hji
    have hne : (⟨i, hi⟩ : Fin w.length) ≠ j := fun h => by
      have hv : i = j.1 := congrArg Fin.val h; omega
    obtain ⟨q, hqi, hqj, hqd⟩ := st.exists_common_ancestor_eq_lcpLen hne
    rw [← hqd]
    have hq_ne_u : q ≠ u := fun h => by
      rw [h] at hqj
      exact hne (st.leafOfSuffix_injective (st.leaf_not_proper_ancestor ⟨i, hi⟩ hqj).symm)
    have hq_alive := lca_mem_aliveNodes st (i := i) hne le_rfl (by omega) hqi hqj hqd
    exact st.depth_le_of_ancestor (hp_max q hq_alive hqi hq_ne_u)
  · by_cases hp0 : p = st.root
    · left; rw [hp0, st.depth_root_eq]
    · right
      rcases (mem_filter.mp hp_alive).2 with
          hroot | ⟨j, _, hleaf⟩ | ⟨c₁, c₂, hc₁, hc₂, hcne, ⟨j₁, hj₁, ha₁⟩, ⟨j₂, hj₂, ha₂⟩⟩
      · exact (hp0 hroot).elim
      · rw [hleaf] at hp_anc hp_ne
        exact (hp_ne (st.leaf_not_proper_ancestor j hp_anc).symm).elim
      · have hdisj : j₁ ≠ j₂ := by
          intro heq; subst heq
          exact children_subtrees_disjoint st hc₁ hc₂ hcne ha₁ ha₂
        by_cases hj1i : j₁ = ⟨i, hi⟩
        · have hj2_gt : i < j₂.1 := by
            by_contra hle; exact hdisj (hj1i.trans (Fin.ext (by dsimp only; omega)))
          have hp_anc2 : IsTreeAncestor st.parent p (st.leafOfSuffix j₂) :=
            (IsTreeAncestor.of_parent ((st.mem_children_iff p c₂).mp hc₂)).trans ha₂
          exact ⟨j₂, hj2_gt, st.depth_le_lcpLen_of_common_ancestor
            (fun h => by have hv : i = j₂.1 := congrArg Fin.val h; omega) hp_anc hp_anc2⟩
        · have hj1_gt : i < j₁.1 := by
            by_contra hle; exact hj1i (Fin.ext (by dsimp only; omega))
          have hp_anc1 : IsTreeAncestor st.parent p (st.leafOfSuffix j₁) :=
            (IsTreeAncestor.of_parent ((st.mem_children_iff p c₁).mp hc₁)).trans ha₁
          exact ⟨j₁, hj1_gt, st.depth_le_lcpLen_of_common_ancestor
            (fun h => by have hv : i = j₁.1 := congrArg Fin.val h; omega) hp_anc hp_anc1⟩

private theorem array_getD_setBang {β : Type*} (a : Array β) (idx k : ℕ) (v d : β)
    (hidx : idx < a.size) (hk : k < a.size) :
    (a.set! idx v).getD k d = if idx = k then v else a.getD k d := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hk, Option.getD_some]
  by_cases heq : idx = k
  · subst heq
    simp only [hidx, ↓reduceIte, Option.getD_some]
  · simp only [heq, ↓reduceIte, Option.getD_some]

private theorem treeStateInv_step {α : Type*} {w : List α} (st : SuffixTree w)
    {i : ℕ} (hi : i < w.length)
    {par : Array (Option ℕ)} {deg csum : Array ℕ}
    (hinv : TreeStateInv st i par deg csum) :
    let u := (st.leafOfSuffix ⟨i, hi⟩).1
    let p := (par.getD u none).getD 0
    let degP := deg.getD p 0 - 1
    let csumP := csum.getD p 0 - u
    let deg' := deg.set! p degP
    let csum' := csum.set! p csumP
    if p ≠ 0 ∧ degP = 1 then
      let c := csumP
      let gp := (par.getD p none).getD 0
      TreeStateInv st (i + 1) (par.set! c (some gp)) deg'
        (csum'.set! gp (csum'.getD gp 0 - p + c))
    else
      TreeStateInv st (i + 1) par deg' csum' := by
  classical
  dsimp only
  set uFin := st.leafOfSuffix ⟨i, hi⟩
  have hu_alive : uFin ∈ aliveNodes st i := by
    simp only [aliveNodes, mem_filter, mem_univ, true_and]
    exact Or.inr (Or.inl ⟨⟨i, hi⟩, le_rfl, rfl⟩)
  have hu_ne_root : uFin ≠ st.root := fun h =>
    st.leafOfSuffix_ne_root ⟨i, hi⟩ ((st.eq_root_iff uFin).mp h)
  obtain ⟨pFin, hp_alive, hp_par, hp_anc, hp_ne, hp_max⟩ := hinv.par_alive uFin hu_alive hu_ne_root
  have hp_eq : (par.getD uFin.1 none).getD 0 = pFin.1 := by rw [hp_par]; rfl
  rw [hp_eq]
  set chP := (aliveNodes st i).filter fun x => par.getD x.1 none = some pFin.1
  have hu_in_chP : uFin ∈ chP := mem_filter.mpr ⟨hu_alive, hp_par⟩
  have hdegP_eq : deg.getD pFin.1 0 = chP.card := hinv.deg_alive pFin hp_alive
  have hcsumP_eq : csum.getD pFin.1 0 = ∑ x ∈ chP, x.1 := hinv.csum_alive pFin hp_alive
  have hchP_erase_card : (chP.erase uFin).card = chP.card - 1 :=
    Finset.card_erase_of_mem hu_in_chP
  have hchP_erase_sum : ∑ x ∈ chP.erase uFin, x.1 = (∑ x ∈ chP, x.1) - uFin.1 := by
    have := Finset.add_sum_erase chP (fun x : Fin st.numNodes => x.1) hu_in_chP
    omega
  have hchP_sub_anc : ∀ x ∈ chP, IsTreeAncestor st.parent pFin x ∧ pFin ≠ x := by
    intro x hx
    rw [mem_filter] at hx
    have hx_ne0 : x ≠ st.root := by
      intro h; rw [h, st.root_val] at hx; rw [hinv.par_root] at hx; cases hx.2
    obtain ⟨q, _, hqp, hqa, hqne, _⟩ := hinv.par_alive x hx.1 hx_ne0
    rw [hqp] at hx; injection hx.2 with hqp'; have : q = pFin := Fin.ext hqp'; subst this
    exact ⟨hqa, hqne⟩
  have hchP_max : ∀ x ∈ chP, ∀ q ∈ aliveNodes st i,
      IsTreeAncestor st.parent q x → q ≠ x → IsTreeAncestor st.parent q pFin := by
    intro x hx q hq hqx hqne
    have hx_ne0 : x ≠ st.root := by
      intro h; have h1 := (mem_filter.mp hx).2; rw [h, st.root_val, hinv.par_root] at h1; cases h1
    obtain ⟨r, _, hrp, _, _, hrmax⟩ := hinv.par_alive x (mem_filter.mp hx).1 hx_ne0
    rw [(mem_filter.mp hx).2] at hrp; injection hrp with hrp'
    have : r = pFin := Fin.ext hrp'.symm; subst this
    exact hrmax q hq hqx hqne
  have halive_sub : aliveNodes st (i + 1) ⊆ aliveNodes st i := by
    intro v hv
    simp only [aliveNodes, mem_filter, mem_univ, true_and] at hv ⊢
    rcases hv with h0 | ⟨j, hj, hl⟩ | ⟨c₁, c₂, h1, h2, hne, ⟨j₁, hj₁, ha₁⟩, ⟨j₂, hj₂, ha₂⟩⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨j, by omega, hl⟩)
    · exact Or.inr (Or.inr ⟨c₁, c₂, h1, h2, hne, ⟨j₁, by omega, ha₁⟩, ⟨j₂, by omega, ha₂⟩⟩)
  have hu_not_alive : uFin ∉ aliveNodes st (i + 1) := by
    simp only [aliveNodes, mem_filter, mem_univ, true_and, not_or]
    refine ⟨hu_ne_root, ?_, ?_⟩
    · rintro ⟨j, hj, hleaf⟩
      have hv : i = j.1 := congrArg Fin.val (st.leafOfSuffix_injective hleaf); omega
    · rintro ⟨c₁, _, hc₁, _⟩
      rw [st.children_leaf ⟨i, hi⟩] at hc₁; simp at hc₁
  have h_alive_char : ∀ v ∈ aliveNodes st i, v ≠ uFin → v ≠ pFin →
      v ∈ aliveNodes st (i + 1) := by
    intro v hv hvu hvp
    simp only [aliveNodes, mem_filter, mem_univ, true_and] at hv ⊢
    rcases hv with h0 | ⟨j, hj, hl⟩ | ⟨c₁, c₂, hc₁, hc₂, hcne, ⟨j₁, hj₁, ha₁⟩, ⟨j₂, hj₂, ha₂⟩⟩
    · exact Or.inl h0
    · right; left
      have hjne : j.1 ≠ i := fun h => hvu (hl.trans (congrArg st.leafOfSuffix (Fin.ext h)))
      exact ⟨j, by omega, hl⟩
    · by_cases hv_anc_u : IsTreeAncestor st.parent v uFin
      · have hv_anc_p : IsTreeAncestor st.parent v pFin := hp_max v (by
          simp only [aliveNodes, mem_filter, mem_univ, true_and]
          exact Or.inr (Or.inr ⟨c₁, c₂, hc₁, hc₂, hcne, ⟨j₁, hj₁, ha₁⟩, ⟨j₂, hj₂, ha₂⟩⟩))
          hv_anc_u hvu
        have hp_has_other : ∃ j' : Fin w.length, i + 1 ≤ j'.1 ∧
            IsTreeAncestor st.parent pFin (st.leafOfSuffix j') := by
          rcases (mem_filter.mp hp_alive).2 with
              hp0 | ⟨j, _, hleaf⟩ | ⟨d₁, d₂, hd₁, hd₂, hdne, ⟨k₁, hk₁, hka₁⟩, ⟨k₂, hk₂, hka₂⟩⟩
          · by_cases hj1 : j₁.1 = i
            · have hj2 : j₂.1 ≠ i := fun hj2' => by
                have heq : j₁ = j₂ := Fin.ext (hj1.trans hj2'.symm); subst heq
                exact children_subtrees_disjoint st hc₁ hc₂ hcne ha₁ ha₂
              exact ⟨j₂, by omega, by rw [hp0]; exact st.root_isAncestor _⟩
            · exact ⟨j₁, by omega, by rw [hp0]; exact st.root_isAncestor _⟩
          · rw [hleaf] at hp_anc hp_ne
            exact (hp_ne (st.leaf_not_proper_ancestor j hp_anc).symm).elim
          · by_cases hk1i : k₁.1 = i
            · have hk2i : k₂.1 ≠ i := fun hk2i' => by
                have heq : k₁ = k₂ := Fin.ext (hk1i.trans hk2i'.symm); subst heq
                exact children_subtrees_disjoint st hd₁ hd₂ hdne hka₁ hka₂
              exact ⟨k₂, by omega,
                (IsTreeAncestor.of_parent ((st.mem_children_iff pFin d₂).mp hd₂)).trans hka₂⟩
            · exact ⟨k₁, by omega,
                (IsTreeAncestor.of_parent ((st.mem_children_iff pFin d₁).mp hd₁)).trans hka₁⟩
        obtain ⟨j', hj', hpj'⟩ := hp_has_other
        obtain ⟨cP, hcPp, hcP_anc⟩ := exists_child_of_ancestor_ne st hv_anc_p hvp
        have hnot_u_if_ne : ∀ c, c ∈ st.children v → c ≠ cP →
            ∀ j : Fin w.length, i ≤ j.1 → IsTreeAncestor st.parent c (st.leafOfSuffix j) →
              i + 1 ≤ j.1 := by
          intro c hc hne_cP j hj hcj
          by_contra hlt
          have hjeq : j = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
          subst hjeq
          exact children_subtrees_disjoint st hc ((st.mem_children_iff v cP).mpr hcPp) hne_cP
            hcj (hcP_anc.trans hp_anc)
        right; right
        by_cases h1 : c₁ = cP
        · subst h1
          exact ⟨c₁, c₂, hc₁, hc₂, hcne, ⟨j', hj', hcP_anc.trans hpj'⟩,
            ⟨j₂, hnot_u_if_ne c₂ hc₂ hcne.symm j₂ hj₂ ha₂, ha₂⟩⟩
        · by_cases h2 : c₂ = cP
          · subst h2
            exact ⟨c₁, c₂, hc₁, hc₂, hcne,
              ⟨j₁, hnot_u_if_ne c₁ hc₁ h1 j₁ hj₁ ha₁, ha₁⟩,
              ⟨j', hj', hcP_anc.trans hpj'⟩⟩
          · exact ⟨c₁, c₂, hc₁, hc₂, hcne,
              ⟨j₁, hnot_u_if_ne c₁ hc₁ h1 j₁ hj₁ ha₁, ha₁⟩,
              ⟨j₂, hnot_u_if_ne c₂ hc₂ h2 j₂ hj₂ ha₂, ha₂⟩⟩
      · right; right
        have hj1_ne : j₁.1 ≠ i := fun h => hv_anc_u (by
          have : j₁ = ⟨i, hi⟩ := Fin.ext h; subst this
          exact (IsTreeAncestor.of_parent ((st.mem_children_iff v c₁).mp hc₁)).trans ha₁)
        have hj2_ne : j₂.1 ≠ i := fun h => hv_anc_u (by
          have : j₂ = ⟨i, hi⟩ := Fin.ext h; subst this
          exact (IsTreeAncestor.of_parent ((st.mem_children_iff v c₂).mp hc₂)).trans ha₂)
        exact ⟨c₁, c₂, hc₁, hc₂, hcne, ⟨j₁, by omega, ha₁⟩, ⟨j₂, by omega, ha₂⟩⟩
  have hlift_child : ∀ (c : Fin st.numNodes) (j : Fin w.length),
      c ∈ st.children pFin → i + 1 ≤ j.1 → IsTreeAncestor st.parent c (st.leafOfSuffix j) →
      ∃ x ∈ chP.erase uFin, IsTreeAncestor st.parent c x := by
    intro c j hc hj hcj
    have hlj_alive : st.leafOfSuffix j ∈ aliveNodes st i := by
      simp only [aliveNodes, mem_filter, mem_univ, true_and]
      exact Or.inr (Or.inl ⟨j, by omega, rfl⟩)
    suffices ∀ v ∈ aliveNodes st i, IsTreeAncestor st.parent c v →
        IsTreeAncestor st.parent v (st.leafOfSuffix j) →
        ∃ x ∈ chP.erase uFin, IsTreeAncestor st.parent c x by
      exact this (st.leafOfSuffix j) hlj_alive hcj (IsTreeAncestor.refl _ _)
    intro v
    induction hd : st.depth v using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      intro hv hcv hvj
      have hpc : st.parent c = some pFin := (st.mem_children_iff pFin c).mp hc
      have hlt_pc := depth_lt_of_parent st hpc
      have hv0 : v ≠ st.root := fun h => by
        have := st.depth_le_of_ancestor hcv; rw [h, st.depth_root_eq] at this; omega
      obtain ⟨q, hq_alive, hqp, hqa, hqne, hqmax⟩ := hinv.par_alive v hv hv0
      by_cases hq_eq : q = pFin
      · subst hq_eq
        have hv_ne_u : v ≠ uFin := fun h => by
          subst h
          have hv : j.1 = i := congrArg Fin.val
            (st.leafOfSuffix_injective (st.leaf_not_proper_ancestor ⟨i, hi⟩ hvj))
          omega
        exact ⟨v, mem_erase.mpr ⟨hv_ne_u, mem_filter.mpr ⟨hv, hqp⟩⟩, hcv⟩
      · have hp_anc_v : IsTreeAncestor st.parent pFin v := (IsTreeAncestor.of_parent hpc).trans hcv
        have hp_ne_v : pFin ≠ v := fun h => by
          subst h; have := st.depth_le_of_ancestor hcv; omega
        have hp_anc_q := hqmax pFin hp_alive hp_anc_v hp_ne_v
        have hc_anc_q : IsTreeAncestor st.parent c q := by
          rcases st.ancestor_total_of_descendant hcv hqa with h1 | h2
          · exact h1
          · rcases h2.cases_tail with rfl | ⟨b, hqb, hbc⟩
            · exact IsTreeAncestor.refl _ _
            · rw [hpc] at hbc; injection hbc with hbp; subst hbp
              exact (hq_eq (st.ancestor_antisymm hqb hp_anc_q)).elim
        have hq_lt : st.depth q < st.depth v := depth_lt_of_ancestor_ne st hqa hqne
        exact ih (st.depth q) (by omega) q rfl hq_alive hc_anc_q (hqa.trans hvj)
  have hp_alive_next_iff :
      pFin ∈ aliveNodes st (i + 1) ↔ pFin = st.root ∨ 2 ≤ (chP.erase uFin).card := by
    have hch_to_subtree : ∀ x ∈ chP, ∃ c ∈ st.children pFin, IsTreeAncestor st.parent c x := by
      intro x hx
      obtain ⟨hpa, hpne⟩ := hchP_sub_anc x hx
      obtain ⟨c, hpc, hcx⟩ := exists_child_of_ancestor_ne st hpa hpne
      exact ⟨c, (st.mem_children_iff pFin c).mpr hpc, hcx⟩
    have hdistinct_ch : ∀ x₁ ∈ chP, ∀ x₂ ∈ chP, x₁ ≠ x₂ →
        ∀ c₁ ∈ st.children pFin, ∀ c₂ ∈ st.children pFin,
          IsTreeAncestor st.parent c₁ x₁ → IsTreeAncestor st.parent c₂ x₂ → c₁ ≠ c₂ := by
      intro x₁ hx₁ x₂ hx₂ hne c₁ hc₁ c₂ hc₂ h1 h2 heq
      subst heq
      have hpc₁ : st.parent c₁ = some pFin := (st.mem_children_iff pFin c₁).mp hc₁
      have hleaf_under : ∀ x ∈ aliveNodes st i, x ≠ st.root →
          ∃ j : Fin w.length, i ≤ j.1 ∧ IsTreeAncestor st.parent x (st.leafOfSuffix j) := by
        intro x hx hx0
        rcases (mem_filter.mp hx).2 with h0 | ⟨j, hj, hl⟩ | ⟨d₁, _, hd₁, _, _, ⟨j₁, hj₁, ha₁⟩, _⟩
        · exact (hx0 h0).elim
        · exact ⟨j, hj, by rw [hl]; exact IsTreeAncestor.refl _ _⟩
        · exact ⟨j₁, hj₁, (IsTreeAncestor.of_parent ((st.mem_children_iff x d₁).mp hd₁)).trans ha₁⟩
      have hx₁0 : x₁ ≠ st.root := fun h => by
        have := st.depth_le_of_ancestor h1; rw [h, st.depth_root_eq] at this
        have := depth_lt_of_parent st hpc₁; omega
      have hx₂0 : x₂ ≠ st.root := fun h => by
        have := st.depth_le_of_ancestor h2; rw [h, st.depth_root_eq] at this
        have := depth_lt_of_parent st hpc₁; omega
      obtain ⟨j₁, hj₁, hxj₁⟩ := hleaf_under x₁ (mem_filter.mp hx₁).1 hx₁0
      obtain ⟨j₂, hj₂, hxj₂⟩ := hleaf_under x₂ (mem_filter.mp hx₂).1 hx₂0
      by_cases hj12 : j₁ = j₂
      · subst hj12
        rcases st.ancestor_total_of_descendant hxj₁ hxj₂ with h12 | h21
        · exact (hchP_sub_anc x₁ hx₁).2 (st.ancestor_antisymm (hchP_sub_anc x₁ hx₁).1
            (hchP_max x₂ hx₂ x₁ (mem_filter.mp hx₁).1 h12 hne))
        · exact (hchP_sub_anc x₂ hx₂).2 (st.ancestor_antisymm (hchP_sub_anc x₂ hx₂).1
            (hchP_max x₁ hx₁ x₂ (mem_filter.mp hx₂).1 h21 hne.symm))
      · obtain ⟨q, hqi, hqj, hqd⟩ := st.exists_common_ancestor_eq_lcpLen hj12
        have hq_alive := lca_mem_aliveNodes st hj12 hj₁ hj₂ hqi hqj hqd
        have hc1_anc_q : IsTreeAncestor st.parent c₁ q := by
          rcases st.ancestor_total_of_descendant (h1.trans hxj₁) hqi with hle | hge
          · exact hle
          · have hlt_c1 : st.depth c₁ ≤ st.depth q := by
              rw [hqd]
              exact st.depth_le_lcpLen_of_common_ancestor hj12 (h1.trans hxj₁) (h2.trans hxj₂)
            by_cases hqc : q = c₁
            · rw [hqc]; exact IsTreeAncestor.refl _ _
            · have := depth_lt_of_ancestor_ne st hge hqc; omega
        have hq_ne_p : q ≠ pFin := fun h => by
          subst h; have := st.depth_le_of_ancestor hc1_anc_q
          have := depth_lt_of_parent st hpc₁; omega
        have hq_anc_x1 : IsTreeAncestor st.parent q x₁ := by
          rcases st.ancestor_total_of_descendant hqi hxj₁ with hqx | hxq
          · exact hqx
          · exfalso
            rcases st.ancestor_total_of_descendant hqj hxj₂ with hqx2 | hxq2
            · by_cases hqx2_eq : q = x₂
              · subst q
                exact (hchP_sub_anc x₁ hx₁).2 (st.ancestor_antisymm (hchP_sub_anc x₁ hx₁).1
                  (hchP_max x₂ hx₂ x₁ (mem_filter.mp hx₁).1 hxq hne))
              · exact hq_ne_p (st.ancestor_antisymm (hchP_max x₂ hx₂ q hq_alive hqx2 hqx2_eq)
                  ((IsTreeAncestor.of_parent hpc₁).trans hc1_anc_q))
            · rcases st.ancestor_total_of_descendant hxq hxq2 with h12 | h21
              · exact (hchP_sub_anc x₁ hx₁).2 (st.ancestor_antisymm (hchP_sub_anc x₁ hx₁).1
                  (hchP_max x₂ hx₂ x₁ (mem_filter.mp hx₁).1 h12 hne))
              · exact (hchP_sub_anc x₂ hx₂).2 (st.ancestor_antisymm (hchP_sub_anc x₂ hx₂).1
                  (hchP_max x₁ hx₁ x₂ (mem_filter.mp hx₂).1 h21 hne.symm))
        have hq_ne_x1 : q ≠ x₁ := fun h => by
          subst q
          rcases st.ancestor_total_of_descendant hqj hxj₂ with h12 | h21
          · exact (hchP_sub_anc x₁ hx₁).2 (st.ancestor_antisymm (hchP_sub_anc x₁ hx₁).1
              (hchP_max x₂ hx₂ x₁ (mem_filter.mp hx₁).1 h12 hne))
          · exact (hchP_sub_anc x₂ hx₂).2 (st.ancestor_antisymm (hchP_sub_anc x₂ hx₂).1
              (hchP_max x₁ hx₁ x₂ (mem_filter.mp hx₂).1 h21 hne.symm))
        exact hq_ne_p (st.ancestor_antisymm (hchP_max x₁ hx₁ q hq_alive hq_anc_x1 hq_ne_x1)
          ((IsTreeAncestor.of_parent hpc₁).trans hc1_anc_q))
    constructor
    · intro hp_in
      by_cases hp0 : pFin = st.root
      · exact Or.inl hp0
      · right
        rcases (mem_filter.mp hp_in).2 with
            h0 | ⟨j, _, hl⟩ | ⟨c₁, c₂, hc₁, hc₂, hcne, ⟨j₁, hj₁, ha₁⟩, ⟨j₂, hj₂, ha₂⟩⟩
        · exact (hp0 h0).elim
        · rw [hl] at hp_anc hp_ne; exact (hp_ne (st.leaf_not_proper_ancestor j hp_anc).symm).elim
        · obtain ⟨x₁, hx₁, hcx₁⟩ := hlift_child c₁ j₁ hc₁ hj₁ ha₁
          obtain ⟨x₂, hx₂, hcx₂⟩ := hlift_child c₂ j₂ hc₂ hj₂ ha₂
          have hx_ne : x₁ ≠ x₂ := fun h => by
            subst h; exact children_subtrees_disjoint st hc₁ hc₂ hcne hcx₁ hcx₂
          exact Finset.one_lt_card.mpr ⟨x₁, hx₁, x₂, hx₂, hx_ne⟩
    · rintro (hp0 | h2)
      · rw [hp0]; simp only [aliveNodes, mem_filter, mem_univ, true_and]; exact Or.inl trivial
      · obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (chP.erase uFin).card)
        have hx₁c := mem_of_mem_erase hx₁
        have hx₂c := mem_of_mem_erase hx₂
        obtain ⟨c₁, hc₁, hcx₁⟩ := hch_to_subtree x₁ hx₁c
        obtain ⟨c₂, hc₂, hcx₂⟩ := hch_to_subtree x₂ hx₂c
        have hcne := hdistinct_ch x₁ hx₁c x₂ hx₂c hne c₁ hc₁ c₂ hc₂ hcx₁ hcx₂
        have hx₁_alive : x₁ ∈ aliveNodes st (i + 1) :=
          h_alive_char x₁ (mem_filter.mp hx₁c).1 (ne_of_mem_erase hx₁) (hchP_sub_anc x₁ hx₁c).2.symm
        have hx₂_alive : x₂ ∈ aliveNodes st (i + 1) :=
          h_alive_char x₂ (mem_filter.mp hx₂c).1 (ne_of_mem_erase hx₂) (hchP_sub_anc x₂ hx₂c).2.symm
        have hleaf_next : ∀ x ∈ aliveNodes st (i + 1), x ≠ st.root →
            ∃ j : Fin w.length, i + 1 ≤ j.1 ∧ IsTreeAncestor st.parent x (st.leafOfSuffix j) := by
          intro x hx hx0
          rcases (mem_filter.mp hx).2 with h0 | ⟨j, hj, hl⟩ | ⟨d₁, _, hd₁, _, _, ⟨j₁, hj₁, ha₁⟩, _⟩
          · exact (hx0 h0).elim
          · exact ⟨j, hj, by rw [hl]; exact IsTreeAncestor.refl _ _⟩
          · exact ⟨j₁, hj₁,
              (IsTreeAncestor.of_parent ((st.mem_children_iff x d₁).mp hd₁)).trans ha₁⟩
        have hx₁0 : x₁ ≠ st.root := fun h => by
          have := st.depth_le_of_ancestor hcx₁; rw [h, st.depth_root_eq] at this
          have := depth_lt_of_parent st ((st.mem_children_iff pFin c₁).mp hc₁); omega
        have hx₂0 : x₂ ≠ st.root := fun h => by
          have := st.depth_le_of_ancestor hcx₂; rw [h, st.depth_root_eq] at this
          have := depth_lt_of_parent st ((st.mem_children_iff pFin c₂).mp hc₂); omega
        obtain ⟨j₁, hj₁, hxj₁⟩ := hleaf_next x₁ hx₁_alive hx₁0
        obtain ⟨j₂, hj₂, hxj₂⟩ := hleaf_next x₂ hx₂_alive hx₂0
        simp only [aliveNodes, mem_filter, mem_univ, true_and]
        exact Or.inr (Or.inr ⟨c₁, c₂, hc₁, hc₂, hcne, ⟨j₁, hj₁, hcx₁.trans hxj₁⟩,
          ⟨j₂, hj₂, hcx₂.trans hxj₂⟩⟩)
  have hp_card_ge1 : pFin ≠ st.root → 1 ≤ (chP.erase uFin).card := by
    intro hp0
    rcases (mem_filter.mp hp_alive).2 with
        h0 | ⟨j, _, hl⟩ | ⟨c₁, c₂, hc₁, hc₂, hcne, ⟨j₁, hj₁, ha₁⟩, ⟨j₂, hj₂, ha₂⟩⟩
    · exact (hp0 h0).elim
    · rw [hl] at hp_anc hp_ne; exact (hp_ne (st.leaf_not_proper_ancestor j hp_anc).symm).elim
    · by_cases hj1 : j₁.1 = i
      · have hj2 : j₂.1 ≠ i := fun hj2' => by
          have heq : j₁ = j₂ := Fin.ext (hj1.trans hj2'.symm); subst heq
          exact children_subtrees_disjoint st hc₁ hc₂ hcne ha₁ ha₂
        obtain ⟨x, hx, _⟩ := hlift_child c₂ j₂ hc₂ (by omega) ha₂
        exact Finset.card_pos.mpr ⟨x, hx⟩
      · obtain ⟨x, hx, _⟩ := hlift_child c₁ j₁ hc₁ (by omega) ha₁
        exact Finset.card_pos.mpr ⟨x, hx⟩
  split_ifs with hcontract
  · rcases hcontract with ⟨hp_ne0, hdeg1⟩
    have hp_ne_root : pFin ≠ st.root := fun h => hp_ne0 ((st.eq_root_iff pFin).mp h)
    have hcard_one : (chP.erase uFin).card = 1 := by omega
    obtain ⟨cFin, hc_eq_sng⟩ := Finset.card_eq_one.mp hcard_one
    have hc_in_erase : cFin ∈ chP.erase uFin := by rw [hc_eq_sng]; exact mem_singleton_self _
    have hc_ne_u : cFin ≠ uFin := ne_of_mem_erase hc_in_erase
    have hc_in_chP : cFin ∈ chP := mem_of_mem_erase hc_in_erase
    have hc_sum : csum.getD pFin.1 0 - uFin.1 = cFin.1 := by
      rw [hcsumP_eq, ← hchP_erase_sum, hc_eq_sng, Finset.sum_singleton]
    have hp_not_alive : pFin ∉ aliveNodes st (i + 1) := by
      rw [hp_alive_next_iff]; push Not; exact ⟨hp_ne_root, by omega⟩
    have hnext_eq : aliveNodes st (i + 1) = ((aliveNodes st i).erase uFin).erase pFin := by
      ext v
      simp only [mem_erase]
      constructor
      · intro hv
        exact ⟨fun h => hp_not_alive (h ▸ hv), fun h => hu_not_alive (h ▸ hv), halive_sub hv⟩
      · rintro ⟨hvp, hvu, hvi⟩
        exact h_alive_char v hvi hvu hvp
    obtain ⟨gpFin, hgp_alive, hgp_par, hgp_anc, hgp_ne, hgp_max⟩ :=
      hinv.par_alive pFin hp_alive hp_ne_root
    have hgp_eq : (par.getD pFin.1 none).getD 0 = gpFin.1 := by rw [hgp_par]; rfl
    rw [hc_sum, hgp_eq]
    have hc_ne_root : cFin ≠ st.root := fun h => by
      have := st.depth_le_of_ancestor (hchP_sub_anc cFin hc_in_chP).1
      rw [h, st.depth_root_eq] at this
      obtain ⟨r, _, hlt⟩ := st.parent_some_of_ne_root pFin hp_ne0; omega
    have hc_ne_p : cFin ≠ pFin := (hchP_sub_anc cFin hc_in_chP).2.symm
    have hgp_ne_u : gpFin ≠ uFin := fun h => by
      subst h
      exact hgp_ne (st.leaf_not_proper_ancestor ⟨i, hi⟩ hgp_anc).symm
    have hgp_alive_next : gpFin ∈ aliveNodes st (i + 1) := by
      rw [hnext_eq]; exact mem_erase.mpr ⟨hgp_ne, mem_erase.mpr ⟨hgp_ne_u, hgp_alive⟩⟩
    have hc_alive_next : cFin ∈ aliveNodes st (i + 1) := by
      rw [hnext_eq]
      exact mem_erase.mpr ⟨hc_ne_p, mem_erase.mpr ⟨hc_ne_u, (mem_filter.mp hc_in_chP).1⟩⟩
    have hpar'_get : ∀ v : Fin st.numNodes,
        (par.set! cFin.1 (some gpFin.1)).getD v.1 none =
          if v = cFin then some gpFin.1 else par.getD v.1 none := by
      intro v
      rw [array_getD_setBang par cFin.1 v.1 _ none (hinv.par_size.symm ▸ cFin.2)
        (hinv.par_size.symm ▸ v.2)]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 (Fin.ext h1.symm)).elim
      · exact (h1 (congrArg Fin.val h2.symm)).elim
      · rfl
    have hfilter_next : ∀ v ∈ aliveNodes st (i + 1),
        (aliveNodes st (i + 1)).filter
            (fun x => (par.set! cFin.1 (some gpFin.1)).getD x.1 none = some v.1) =
          if v = gpFin then
            insert cFin
              (((aliveNodes st i).filter fun x => par.getD x.1 none = some gpFin.1).erase pFin)
          else
            (aliveNodes st i).filter fun x => par.getD x.1 none = some v.1 := by
      intro v hv_next
      have hv_ne_p : v ≠ pFin := fun h => hp_not_alive (h ▸ hv_next)
      ext x
      rw [mem_filter, hpar'_get x]
      by_cases hv_gp : v = gpFin
      · subst v
        simp only [↓reduceIte, mem_insert, mem_erase, mem_filter]
        constructor
        · rintro ⟨hx_next, hx_par⟩
          by_cases hxc : x = cFin
          · exact Or.inl hxc
          · right
            simp only [hxc, ↓reduceIte] at hx_par
            exact ⟨fun h => hp_not_alive (h ▸ hx_next), halive_sub hx_next, hx_par⟩
        · rintro (rfl | ⟨hxp, hxi, hxpar⟩)
          · exact ⟨hc_alive_next, by simp⟩
          · have hxu : x ≠ uFin := fun h => by
              subst h; rw [hp_par] at hxpar; injection hxpar with hpeq
              exact hgp_ne (Fin.ext hpeq.symm)
            have hxc : x ≠ cFin := fun h => by
              subst h; rw [(mem_filter.mp hc_in_chP).2] at hxpar; injection hxpar with hpeq
              exact hgp_ne (Fin.ext hpeq.symm)
            refine ⟨by rw [hnext_eq]; exact mem_erase.mpr ⟨hxp, mem_erase.mpr ⟨hxu, hxi⟩⟩, ?_⟩
            simp only [hxc, ↓reduceIte, hxpar]
      · simp only [hv_gp, ↓reduceIte, mem_filter]
        constructor
        · rintro ⟨hx_next, hx_par⟩
          by_cases hxc : x = cFin
          · simp only [hxc, ↓reduceIte] at hx_par
            injection hx_par with hv'
            exact (hv_gp (Fin.ext hv'.symm)).elim
          · simp only [hxc, ↓reduceIte] at hx_par
            exact ⟨halive_sub hx_next, hx_par⟩
        · rintro ⟨hxi, hxpar⟩
          have hxp : x ≠ pFin := fun h => by
            subst h; rw [hgp_par] at hxpar; injection hxpar with hv'
            exact hv_gp (Fin.ext hv'.symm)
          have hxu : x ≠ uFin := fun h => by
            subst h; rw [hp_par] at hxpar; injection hxpar with hv'
            exact hv_ne_p (Fin.ext hv'.symm)
          have hxc : x ≠ cFin := fun h => by
            subst h; rw [(mem_filter.mp hc_in_chP).2] at hxpar; injection hxpar with hv'
            exact hv_ne_p (Fin.ext hv'.symm)
          refine ⟨by rw [hnext_eq]; exact mem_erase.mpr ⟨hxp, mem_erase.mpr ⟨hxu, hxi⟩⟩, ?_⟩
          simp only [hxc, ↓reduceIte, hxpar]
    have hpar_sz' : (par.set! cFin.1 (some gpFin.1)).size = st.numNodes := by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hinv.par_size]
    have hdeg_sz' : (deg.set! pFin.1 (deg.getD pFin.1 0 - 1)).size = st.numNodes := by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hinv.deg_size]
    set csum1 := csum.set! pFin.1 cFin.1
    have hcsum1_sz : csum1.size = st.numNodes := by
      dsimp only [csum1]
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hinv.csum_size]
    have hcsum_sz' : (csum1.set! gpFin.1 (csum1.getD gpFin.1 0 - pFin.1 + cFin.1)).size =
        st.numNodes := by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hcsum1_sz]
    refine ⟨hpar_sz', hdeg_sz', hcsum_sz', ?_, ?_, ?_, ?_⟩
    · have h0 := hpar'_get st.root
      have hne : st.root ≠ cFin := hc_ne_root.symm
      rw [st.root_val] at h0
      simp only [hne, ↓reduceIte, hinv.par_root] at h0
      exact h0
    · intro v hv_next hv_ne0
      by_cases hvc : v = cFin
      · subst v
        refine ⟨gpFin, hgp_alive_next, by rw [hpar'_get cFin]; simp,
          hgp_anc.trans (hchP_sub_anc cFin hc_in_chP).1,
          fun h => hgp_ne (st.ancestor_antisymm hgp_anc (h ▸ (hchP_sub_anc cFin hc_in_chP).1)),
          fun q hq_next hqv hqne => ?_⟩
        have hq_i : q ∈ aliveNodes st i := halive_sub hq_next
        have hq_ne_p : q ≠ pFin := fun h => hp_not_alive (h ▸ hq_next)
        exact hgp_max q hq_i (hchP_max cFin hc_in_chP q hq_i hqv hqne) hq_ne_p
      · obtain ⟨q, hq_i, hqp, hqa, hqne, hqmax⟩ := hinv.par_alive v (halive_sub hv_next) hv_ne0
        have hq_ne_u : q ≠ uFin := fun h => by
          subst h; exact hqne (st.leaf_not_proper_ancestor ⟨i, hi⟩ hqa).symm
        have hq_ne_p : q ≠ pFin := fun h => by
          subst h
          have hv_in_er : v ∈ chP.erase uFin :=
            mem_erase.mpr ⟨fun h' => hu_not_alive (h' ▸ hv_next),
              mem_filter.mpr ⟨halive_sub hv_next, hqp⟩⟩
          rw [hc_eq_sng, mem_singleton] at hv_in_er
          exact hvc hv_in_er
        have hq_next : q ∈ aliveNodes st (i + 1) := by
          rw [hnext_eq]; exact mem_erase.mpr ⟨hq_ne_p, mem_erase.mpr ⟨hq_ne_u, hq_i⟩⟩
        refine ⟨q, hq_next, ?_, hqa, hqne,
          fun r hr_next hrv hrne => hqmax r (halive_sub hr_next) hrv hrne⟩
        rw [hpar'_get v]; simp only [hvc, ↓reduceIte, hqp]
    · intro v hv_next
      have hv_ne_p : v ≠ pFin := fun h => hp_not_alive (h ▸ hv_next)
      rw [array_getD_setBang deg pFin.1 v.1 _ 0 (hinv.deg_size.symm ▸ pFin.2)
        (hinv.deg_size.symm ▸ v.2)]
      have hne_val : pFin.1 ≠ v.1 := fun h => hv_ne_p (Fin.ext h.symm)
      simp only [hne_val, ↓reduceIte, hinv.deg_alive v (halive_sub hv_next), hfilter_next v hv_next]
      split_ifs with hv_gp
      · subst v
        set chGP := (aliveNodes st i).filter fun x => par.getD x.1 none = some gpFin.1
        have hp_in_chGP : pFin ∈ chGP := mem_filter.mpr ⟨hp_alive, hgp_par⟩
        have hc_not_in : cFin ∉ chGP.erase pFin := fun h => by
          have hc_gp := (mem_filter.mp (mem_of_mem_erase h)).2
          rw [(mem_filter.mp hc_in_chP).2] at hc_gp
          injection hc_gp with hpeq
          exact hgp_ne (Fin.ext hpeq.symm)
        rw [Finset.card_insert_of_notMem hc_not_in, Finset.card_erase_of_mem hp_in_chGP]
        have hpos : 0 < chGP.card := Finset.card_pos.mpr ⟨pFin, hp_in_chGP⟩
        omega
      · rfl
    · intro v hv_next
      have hv_ne_p : v ≠ pFin := fun h => hp_not_alive (h ▸ hv_next)
      have hne_p : pFin.1 ≠ v.1 := fun h => hv_ne_p (Fin.ext h.symm)
      have hne_gp_p : pFin.1 ≠ gpFin.1 := fun h => hgp_ne (Fin.ext h.symm)
      rw [array_getD_setBang csum1 gpFin.1 v.1 _ 0 (hcsum1_sz.symm ▸ gpFin.2)
        (hcsum1_sz.symm ▸ v.2), hfilter_next v hv_next]
      split_ifs with h1 h2 h2
      · subst v
        have hgp_get : csum1.getD gpFin.1 0 = csum.getD gpFin.1 0 := by
          dsimp only [csum1]
          rw [array_getD_setBang csum pFin.1 gpFin.1 _ 0 (hinv.csum_size.symm ▸ pFin.2)
            (hinv.csum_size.symm ▸ gpFin.2)]
          simp only [hne_gp_p, ↓reduceIte]
        rw [hgp_get, hinv.csum_alive gpFin hgp_alive]
        set chGP := (aliveNodes st i).filter fun x => par.getD x.1 none = some gpFin.1
        have hp_in_chGP : pFin ∈ chGP := mem_filter.mpr ⟨hp_alive, hgp_par⟩
        have hc_not_in : cFin ∉ chGP.erase pFin := fun h => by
          have hc_gp := (mem_filter.mp (mem_of_mem_erase h)).2
          rw [(mem_filter.mp hc_in_chP).2] at hc_gp
          injection hc_gp with hpeq
          exact hgp_ne (Fin.ext hpeq.symm)
        rw [Finset.sum_insert hc_not_in]
        have hadd := Finset.add_sum_erase chGP (fun x : Fin st.numNodes => x.1) hp_in_chGP
        omega
      · exact (h2 (Fin.ext h1.symm)).elim
      · exact (h1 (congrArg Fin.val h2.symm)).elim
      · dsimp only [csum1]
        rw [array_getD_setBang csum pFin.1 v.1 _ 0 (hinv.csum_size.symm ▸ pFin.2)
          (hinv.csum_size.symm ▸ v.2)]
        simp only [hne_p, ↓reduceIte, hinv.csum_alive v (halive_sub hv_next)]
  · have hp_alive_next : pFin ∈ aliveNodes st (i + 1) := by
      rw [hp_alive_next_iff]
      by_cases hp0 : pFin = st.root
      · exact Or.inl hp0
      · right
        have hge1 := hp_card_ge1 hp0
        have hp0' : pFin.1 ≠ 0 := fun h => hp0 ((st.eq_root_iff pFin).mpr h)
        have hne1 : deg.getD pFin.1 0 - 1 ≠ 1 := fun h => hcontract ⟨hp0', h⟩
        omega
    have hnext_eq : aliveNodes st (i + 1) = (aliveNodes st i).erase uFin := by
      ext v
      simp only [mem_erase]
      constructor
      · intro hv
        exact ⟨fun h => hu_not_alive (h ▸ hv), halive_sub hv⟩
      · rintro ⟨hvu, hvi⟩
        by_cases hvp : v = pFin
        · exact hvp ▸ hp_alive_next
        · exact h_alive_char v hvi hvu hvp
    have hfilter_next : ∀ v ∈ aliveNodes st (i + 1),
        (aliveNodes st (i + 1)).filter (fun x => par.getD x.1 none = some v.1) =
          if v = pFin then chP.erase uFin
          else (aliveNodes st i).filter fun x => par.getD x.1 none = some v.1 := by
      intro v hv_next
      ext x
      rw [hnext_eq, mem_filter, mem_erase]
      split_ifs with hvp
      · subst hvp
        simp only [mem_erase, chP, mem_filter]; tauto
      · simp only [mem_filter]
        constructor
        · rintro ⟨⟨_, hxi⟩, hxp⟩; exact ⟨hxi, hxp⟩
        · rintro ⟨hxi, hxp⟩
          have hxu : x ≠ uFin := fun h => by
            subst h; rw [hp_par] at hxp; injection hxp with hv'; exact hvp (Fin.ext hv'.symm)
          exact ⟨⟨hxu, hxi⟩, hxp⟩
    have hdeg_sz' : (deg.set! pFin.1 (deg.getD pFin.1 0 - 1)).size = st.numNodes := by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hinv.deg_size]
    have hcsum_sz' : (csum.set! pFin.1 (csum.getD pFin.1 0 - uFin.1)).size = st.numNodes := by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hinv.csum_size]
    refine ⟨hinv.par_size, hdeg_sz', hcsum_sz', hinv.par_root, ?_, ?_, ?_⟩
    · intro v hv_next hv_ne0
      obtain ⟨q, hq_i, hqp, hqa, hqne, hqmax⟩ := hinv.par_alive v (halive_sub hv_next) hv_ne0
      have hq_ne_u : q ≠ uFin := fun h => by
        subst h; exact hqne (st.leaf_not_proper_ancestor ⟨i, hi⟩ hqa).symm
      have hq_next : q ∈ aliveNodes st (i + 1) := by
        rw [hnext_eq]; exact mem_erase.mpr ⟨hq_ne_u, hq_i⟩
      exact ⟨q, hq_next, hqp, hqa, hqne,
        fun r hr_next hrv hrne => hqmax r (halive_sub hr_next) hrv hrne⟩
    · intro v hv_next
      rw [array_getD_setBang deg pFin.1 v.1 _ 0 (hinv.deg_size.symm ▸ pFin.2)
        (hinv.deg_size.symm ▸ v.2), hfilter_next v hv_next]
      split_ifs with h1 h2 h2
      · rw [hdegP_eq, hchP_erase_card]
      · exact (h2 (Fin.ext h1.symm)).elim
      · exact (h1 (congrArg Fin.val h2.symm)).elim
      · exact hinv.deg_alive v (halive_sub hv_next)
    · intro v hv_next
      rw [array_getD_setBang csum pFin.1 v.1 _ 0 (hinv.csum_size.symm ▸ pFin.2)
        (hinv.csum_size.symm ▸ v.2), hfilter_next v hv_next]
      split_ifs with h1 h2 h2
      · rw [hcsumP_eq, hchP_erase_sum]
      · exact (h2 (Fin.ext h1.symm)).elim
      · exact (h1 (congrArg Fin.val h2.symm)).elim
      · exact hinv.csum_alive v (halive_sub hv_next)

private theorem lnfDeleteLoopM_ret {α : Type*} [DecidableEq α] {w : List α} (st : SuffixTree w)
    (i : ℕ) (par : Array (Option ℕ)) (deg csum out : Array ℕ)
    (hi : i ≤ w.length) (hinv : TreeStateInv st i par deg csum)
    (hout : out.toList = (lnfTable w).take i) :
    (lnfDeleteLoopM st i par deg csum out).ret.toList = lnfTable w := by
  fun_induction lnfDeleteLoopM st i par deg csum out with
  | case3 i par deg csum out hni =>
    have hieq : i = w.length := by omega
    subst hieq
    rw [TimeM.ret_pure, hout, ← length_lnfTable w, List.take_length]
  | case1 i par deg csum out hlt u p dp out' degP csumP deg' csum' hcond c gp par' csum'' ih =>
    rw [TimeM.ret_bind]
    obtain ⟨pFin, _, hp_par, hp_depth⟩ := treeStateInv_parent_depth_eq_lnf st hlt hinv
    have hp_val : p = pFin.1 := by dsimp only [p, u]; rw [hp_par]; rfl
    have hdp_eq : dp = lnf w (i + 1) := by
      dsimp only [dp]
      split_ifs with hp
      · exact (congrArg st.depth (Fin.ext hp_val)).trans hp_depth
      · exact (hp (hp_val.symm ▸ pFin.2)).elim
    have hout' : out'.toList = (lnfTable w).take (i + 1) := by
      dsimp only [out']
      rw [Array.toList_push, hout, hdp_eq, List.take_add_one,
        List.getElem?_eq_getElem (by rw [length_lnfTable]; exact hlt), Option.toList_some,
        getElem_lnfTable]
    have hstep := treeStateInv_step st hlt hinv
    dsimp only at hstep
    split_ifs at hstep with hcond'
    · exact ih (by omega) hstep hout'
    · exact (hcond' hcond).elim
  | case2 i par deg csum out hlt u p dp out' degP csumP deg' csum' hcond ih =>
    rw [TimeM.ret_bind]
    obtain ⟨pFin, _, hp_par, hp_depth⟩ := treeStateInv_parent_depth_eq_lnf st hlt hinv
    have hp_val : p = pFin.1 := by dsimp only [p, u]; rw [hp_par]; rfl
    have hdp_eq : dp = lnf w (i + 1) := by
      dsimp only [dp]
      split_ifs with hp
      · exact (congrArg st.depth (Fin.ext hp_val)).trans hp_depth
      · exact (hp (hp_val.symm ▸ pFin.2)).elim
    have hout' : out'.toList = (lnfTable w).take (i + 1) := by
      dsimp only [out']
      rw [Array.toList_push, hout, hdp_eq, List.take_add_one,
        List.getElem?_eq_getElem (by rw [length_lnfTable]; exact hlt), Option.toList_some,
        getElem_lnfTable]
    have hstep := treeStateInv_step st hlt hinv
    dsimp only at hstep
    split_ifs at hstep with hcond'
    · exact (hcond hcond').elim
    · exact ih (by omega) hstep hout'

/-- **Lemma `lem:LNF-linear` (correctness)** (`main.tex:394-408`):
`computeLnfFromSuffixTreeM st` returns the exact `LNF_w` table `[LNF_w[1], ..., LNF_w[n]]`. -/
theorem computeLnfFromSuffixTreeM_ret {α : Type*} [DecidableEq α] {w : List α}
    (st : SuffixTree w) :
    (computeLnfFromSuffixTreeM st).ret.toList = lnfTable w := by
  unfold computeLnfFromSuffixTreeM
  rw [TimeM.ret_bind]
  have hinit := initTreeStateM_spec st 0 #[] #[] #[] (Nat.zero_le _) rfl rfl rfl
    (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega)
  obtain ⟨hsz1, hsz2, hsz3, hpar, hdeg, hcsum, _⟩ := hinit
  have hinv0 : TreeStateInv st 0 (initTreeStateM st 0 #[] #[] #[]).ret.1
      (initTreeStateM st 0 #[] #[] #[]).ret.2.1 (initTreeStateM st 0 #[] #[] #[]).ret.2.2 := by
    refine ⟨hsz1, hsz2, hsz3, ?_, ?_, ?_, ?_⟩
    · rw [hpar 0 st.numNodes_pos, st.parent_root]; rfl
    · intro v _ hv_ne0
      have hv0 : v.1 ≠ 0 := fun h => hv_ne0 ((st.eq_root_iff v).mpr h)
      obtain ⟨p, hp, hlt⟩ := st.parent_some_of_ne_root v hv0
      refine ⟨p, by rw [aliveNodes_zero]; exact mem_univ p, by rw [hpar v.1 v.2, hp]; rfl,
        IsTreeAncestor.of_parent hp, fun h => by subst h; omega, fun q _ hqv hqne => ?_⟩
      rcases hqv.cases_tail with rfl | ⟨b, hqb, hbv⟩
      · exact (hqne rfl).elim
      · rw [hp] at hbv; injection hbv with hbp; subst hbp; exact hqb
    · intro v _
      rw [hdeg v.1 v.2, aliveNodes_zero, ← List.toFinset_card_of_nodup (st.children_nodup v)]
      congr 1
      ext u
      simp only [List.mem_toFinset, st.mem_children_iff, mem_filter, mem_univ, true_and,
        hpar u.1 u.2]
      cases hpu : st.parent u with
      | none => simp
      | some p => simp [Fin.ext_iff]
    · intro v _
      rw [hcsum v.1 v.2, aliveNodes_zero]
      have hset : ((Finset.univ : Finset (Fin st.numNodes)).filter fun u =>
            (initTreeStateM st 0 #[] #[] #[]).ret.1.getD u.1 none = some v.1) =
          (st.children v).toFinset := by
        ext u
        simp only [List.mem_toFinset, st.mem_children_iff, mem_filter, mem_univ, true_and,
          hpar u.1 u.2]
        cases hpu : st.parent u with
        | none => simp
        | some p => simp [Fin.ext_iff]
      rw [hset]
      have hnd := st.children_nodup v
      clear hset
      generalize st.children v = L at hnd ⊢
      induction L with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        have ha : a ∉ l.toFinset := by simp [hnd.1]
        rw [List.toFinset_cons, List.map_cons, List.sum_cons, Finset.sum_insert ha, ih hnd.2]
  exact lnfDeleteLoopM_ret st 0 _ _ _ #[] (Nat.zero_le _) hinv0 (by simp)

/-- Specification of a suffix-tree construction algorithm running in `T_ST(n)` time
(`main.tex:372-378, 396`). -/
@[expose] def IsValidSuffixTreeAlg {α : Type*}
    (stAlg : (w : List α) → TimeM ℕ (SuffixTree w)) (T : ℕ → ℕ) : Prop :=
  ∀ w : List α, (stAlg w).time ≤ T w.length

/-- Parameterized `LNF_w` construction: build `STree(w)` then run `computeLnfFromSuffixTreeM`
(`main.tex:396`). -/
def computeLnfViaSuffixTreeM {α : Type*}
    (stAlg : (w : List α) → TimeM ℕ (SuffixTree w)) (w : List α) : TimeM ℕ (Array ℕ) :=
  stAlg w >>= fun st => computeLnfFromSuffixTreeM st

/-- **Lemma `lem:LNF-linear` (parameterized total time)** (`main.tex:394-397`):
if suffix-tree construction takes `T_ST(n)` time, then `LNF_w` is computed in
`T_ST(n) + O(n)` (`≤ T_ST(n) + 3 * n + 1`) time and `O(n)` space. -/
theorem lem_LNF_linear {α : Type*} [DecidableEq α]
    {stAlg : (w : List α) → TimeM ℕ (SuffixTree w)} {T : ℕ → ℕ}
    (hst : IsValidSuffixTreeAlg stAlg T) (w : List α) :
    (computeLnfViaSuffixTreeM stAlg w).ret.toList = lnfTable w ∧
    (computeLnfViaSuffixTreeM stAlg w).time ≤ T w.length + 3 * w.length + 1 := by
  unfold computeLnfViaSuffixTreeM
  refine ⟨?_, ?_⟩
  · rw [TimeM.ret_bind]
    exact computeLnfFromSuffixTreeM_ret _
  · rw [TimeM.time_bind]
    have h1 := hst w
    have h2 := computeLnfFromSuffixTreeM_time_le (stAlg w).ret
    omega

end Papers.arxiv_2506_22728
