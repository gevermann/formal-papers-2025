module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.RealRAM

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Persistent `(2, 5)`-B+-Tree with Sarnak–Tarjan Node Copying (`arXiv:2502.17600`, Section 4)

This module formalizes an `O(m)`-space, `O(log k)`-query partially persistent predecessor search
tree supporting `m` arbitrary insertions and deletions over real keys:

1. **Ephemeral `(2, 5)`-B+-tree (`BTree`)**: internal nodes have degree `2..5` with static routing
   separators, height `h ≤ log₂(#leaves)`, and potential `Φ = #{deg ∈ {2, 5}}` bounding total
   created and modified logical nodes per insert/delete by `O(1)` amortized.
2. **Sarnak–Tarjan node-copying arena (`PersArena`)**: each physical node stores a `base` payload
   and up to `3` timestamped modification slots (`1 ≤ mod1Ver ≤ mod2Ver ≤ mod3Ver`), handling
   in-degree `≤ 2` (parent + leaf `prev` pointer) with potential `Ψ = ∑ mods.length` so `m`
   logical updates allocate `O(m)` physical nodes total while preserving all historical versions.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Ephemeral `(2, 5)`-B+-tree with logical node IDs -/

/-- A `(2, 5)`-B+-tree carrying a logical node identifier at every leaf and internal node. -/
inductive BTree where
  /-- Leaf holding logical node ID `id`, real key `key`, and payload `val`. -/
  | leaf (id : ℕ) (key : ℝ) (val : ℕ)
  /-- Internal node with logical ID `id`, routing separators `seps`, and child subtrees `cs`. -/
  | node (id : ℕ) (seps : List ℝ) (cs : List BTree)

/-- Root logical ID of a `BTree`. -/
@[expose] def BTree.rootId : BTree → ℕ
  | .leaf id _ _ => id
  | .node id _ _ => id

@[simp] theorem BTree.rootId_leaf (id : ℕ) (key : ℝ) (val : ℕ) :
    (BTree.leaf id key val).rootId = id := rfl

@[simp] theorem BTree.rootId_node (id : ℕ) (seps : List ℝ) (cs : List BTree) :
    (BTree.node id seps cs).rootId = id := rfl

/-- Ordered list of `(id, key, val)` leaves of a `BTree`. -/
@[expose] def BTree.leaves : BTree → List (ℕ × ℝ × ℕ)
  | .leaf id key val => [(id, key, val)]
  | .node _ _ cs => cs.flatMap BTree.leaves

@[simp] theorem BTree.leaves_leaf (id : ℕ) (key : ℝ) (val : ℕ) :
    (BTree.leaf id key val).leaves = [(id, key, val)] := by rw [BTree.leaves]

@[simp] theorem BTree.leaves_node (id : ℕ) (seps : List ℝ) (cs : List BTree) :
    (BTree.node id seps cs).leaves = cs.flatMap BTree.leaves := by rw [BTree.leaves]

/-- List of all logical IDs appearing in a `BTree`. -/
@[expose] def BTree.idList : BTree → List ℕ
  | .leaf id _ _ => [id]
  | .node id _ cs => id :: cs.flatMap BTree.idList

@[simp] theorem BTree.idList_leaf (id : ℕ) (key : ℝ) (val : ℕ) :
    (BTree.leaf id key val).idList = [id] := by rw [BTree.idList]

@[simp] theorem BTree.idList_node (id : ℕ) (seps : List ℝ) (cs : List BTree) :
    (BTree.node id seps cs).idList = id :: cs.flatMap BTree.idList := by rw [BTree.idList]

/-- Local potential contribution of an internal node degree (`1` for `{2, 5}`, `0` for `{3, 4}`). -/
@[expose] def btreeDegPhi (d : ℕ) : ℕ :=
  if d = 2 ∨ d = 5 then 1 else 0

theorem btreeDegPhi_eq (d : ℕ) : btreeDegPhi d = if d = 2 ∨ d = 5 then 1 else 0 := rfl

/-- Potential `Φ(T)` counting internal nodes of degree `2` or `5`. -/
@[expose] def BTree.potential : BTree → ℕ
  | .leaf _ _ _ => 0
  | .node _ _ cs => btreeDegPhi cs.length + (cs.map BTree.potential).sum

@[simp] theorem BTree.potential_leaf (id : ℕ) (key : ℝ) (val : ℕ) :
    (BTree.leaf id key val).potential = 0 := by rw [BTree.potential]

@[simp] theorem BTree.potential_node (id : ℕ) (seps : List ℝ) (cs : List BTree) :
    (BTree.node id seps cs).potential =
      btreeDegPhi cs.length + (cs.map BTree.potential).sum := by rw [BTree.potential]

/-- Left boundary of child `j` given outer lower bound `lo` and separator list `seps`. -/
@[expose] def childLo (lo : WithBot ℝ) (seps : List ℝ) (j : ℕ) : WithBot ℝ :=
  match j with
  | 0 => lo
  | j' + 1 =>
    match seps[j']? with
    | some s => (s : WithBot ℝ)
    | none => lo

@[simp] theorem childLo_zero (lo : WithBot ℝ) (seps : List ℝ) :
    childLo lo seps 0 = lo := rfl

@[simp] theorem childLo_succ (lo : WithBot ℝ) (seps : List ℝ) (j : ℕ) :
    childLo lo seps (j + 1) =
      match seps[j]? with | some s => (s : WithBot ℝ) | none => lo := rfl

/-- Right boundary of child `j` given outer upper bound `hi` and separator list `seps`. -/
@[expose] def childHi (hi : WithTop ℝ) (seps : List ℝ) (j : ℕ) : WithTop ℝ :=
  match seps[j]? with
  | some s => (s : WithTop ℝ)
  | none => hi

theorem childHi_eq (hi : WithTop ℝ) (seps : List ℝ) (j : ℕ) :
    childHi hi seps j = match seps[j]? with | some s => (s : WithTop ℝ) | none => hi := rfl

/-- Well-formedness of a `(2, 5)`-B+-tree of height `h` whose keys lie in `[lo, hi)`. -/
@[expose] def BTree.WF (t : BTree) : ℕ → WithBot ℝ → WithTop ℝ → Prop
  | 0, lo, hi =>
      match t with
      | .leaf _ key _ => lo ≤ (key : WithBot ℝ) ∧ (key : WithTop ℝ) < hi
      | .node _ _ _ => False
  | h' + 1, lo, hi =>
      match t with
      | .leaf _ _ _ => False
      | .node _ seps cs =>
          2 ≤ cs.length ∧ cs.length ≤ 5 ∧
          seps.length + 1 = cs.length ∧
          ∀ (j : ℕ) (hj : j < cs.length),
            (cs[j]'hj).WF h' (childLo lo seps j) (childHi hi seps j)

/-- Weakening bounds preserves `BTree.WF`. -/
theorem BTree.WF.mono_bounds {t : BTree} {h : ℕ} {lo lo' : WithBot ℝ} {hi hi' : WithTop ℝ}
    (hwf : t.WF h lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : t.WF h lo' hi' := by
  induction h generalizing t lo lo' hi hi' with
  | zero =>
    cases t with
    | leaf id key val => exact ⟨le_trans hlo hwf.1, lt_of_lt_of_le hwf.2 hhi⟩
    | node _ _ _ => exact hwf.elim
  | succ h' ih =>
    cases t with
    | leaf _ _ _ => exact hwf.elim
    | node id seps cs =>
      rcases hwf with ⟨h2, h5, hlen, hcs⟩
      refine ⟨h2, h5, hlen, fun j hj ↦ ?_⟩
      have hlo' : childLo lo' seps j ≤ childLo lo seps j := by
        cases j with
        | zero => exact hlo
        | succ j' =>
          simp only [childLo]
          cases seps[j']? with
          | none => exact hlo
          | some _ => exact le_rfl
      have hhi' : childHi hi seps j ≤ childHi hi' seps j := by
        simp only [childHi]
        cases seps[j]? with
        | none => exact hhi
        | some _ => exact le_rfl
      exact ih (hcs j hj) hlo' hhi'

/-- Every well-formed tree of height `h` has at least `2 ^ h` leaves. -/
theorem BTree.WF.pow_two_le_leaves_length {t : BTree} {h : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    (hwf : t.WF h lo hi) : 2 ^ h ≤ t.leaves.length := by
  induction h generalizing t lo hi with
  | zero =>
    cases t with
    | leaf _ _ _ => simp
    | node _ _ _ => exact hwf.elim
  | succ h' ih =>
    cases t with
    | leaf _ _ _ => exact hwf.elim
    | node _ seps cs =>
      rcases hwf with ⟨h2, _, _, hcs⟩
      have hlen : (cs.flatMap BTree.leaves).length = (cs.map fun c ↦ c.leaves.length).sum := by
        simp [List.length_flatMap]
      simp only [BTree.leaves, hlen]
      have h0 : 0 < cs.length := by omega
      have h1 : 1 < cs.length := by omega
      have hb0 : 2 ^ h' ≤ (cs[0]'h0).leaves.length := ih (hcs 0 h0)
      have hb1 : 2 ^ h' ≤ (cs[1]'h1).leaves.length := ih (hcs 1 h1)
      cases cs with
      | nil => simp at h2
      | cons c0 rest =>
        cases rest with
        | nil => simp at h2
        | cons c1 rest' =>
          simp only [List.map_cons, List.sum_cons]
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
          rw [pow_succ]; omega

/-- Every leaf in a well-formed tree lies inside `[lo, hi)`. -/
theorem BTree.WF.mem_leaves_bounds {t : BTree} {h : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    (hwf : t.WF h lo hi) {id : ℕ} {k : ℝ} {v : ℕ} (hmem : (id, k, v) ∈ t.leaves) :
    lo ≤ (k : WithBot ℝ) ∧ (k : WithTop ℝ) < hi := by
  induction h generalizing t lo hi id k v with
  | zero =>
    cases t with
    | leaf id' k' v' =>
      simp only [BTree.leaves, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact hwf
    | node _ _ _ => exact hwf.elim
  | succ h' ih =>
    cases t with
    | leaf _ _ _ => exact hwf.elim
    | node nid seps cs =>
      rcases hwf with ⟨h2, h5, hlen, hcs⟩
      have hadj : ∀ (j : ℕ) (hj : j < cs.length),
          ∃ k : ℝ, childLo lo seps j ≤ (k : WithBot ℝ) ∧ (k : WithTop ℝ) < childHi hi seps j := by
        intro j hj
        have hpos : 0 < (cs[j]'hj).leaves.length :=
          lt_of_lt_of_le (Nat.two_pow_pos h') (hcs j hj).pow_two_le_leaves_length
        rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨⟨_, lk, _⟩, hl⟩
        exact ⟨lk, ih (hcs j hj) hl⟩
      have hlo_sep : ∀ (i : ℕ) (hi_lt : i < seps.length),
          lo ≤ (seps[i]'hi_lt : WithBot ℝ) := by
        intro i
        induction i with
        | zero =>
          intro h0
          obtain ⟨k0, hk0l, hk0r⟩ := hadj 0 (by omega)
          simp only [childLo, childHi, List.getElem?_eq_getElem h0] at hk0l hk0r
          exact le_trans hk0l (le_of_lt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp hk0r)))
        | succ i' ihi =>
          intro hi_lt
          have hprev := ihi (by omega)
          obtain ⟨k1, hk1l, hk1r⟩ := hadj (i' + 1) (by omega)
          simp only [childLo, childHi, List.getElem?_eq_getElem (by omega : i' < seps.length),
            List.getElem?_eq_getElem hi_lt] at hk1l hk1r
          have h1 : seps[i'] ≤ k1 := WithBot.coe_le_coe.mp hk1l
          have h2' : k1 < seps[i' + 1] := WithTop.coe_lt_coe.mp hk1r
          exact le_trans hprev (WithBot.coe_le_coe.mpr (le_of_lt (lt_of_le_of_lt h1 h2')))
      have hhi_sep : ∀ (i : ℕ) (hi_lt : i < seps.length),
          (seps[i]'hi_lt : WithTop ℝ) < hi := by
        intro i hi_lt
        have hstep : ∀ d : ℕ, ∀ i : ℕ, (hi_lt : i < seps.length) → seps.length - i = d →
            (seps[i]'hi_lt : WithTop ℝ) < hi := by
          intro d
          induction d with
          | zero => intro i hi_lt h0; omega
          | succ d' ihd =>
            intro i hi_lt hdiff
            by_cases hlast : i + 1 = seps.length
            · obtain ⟨k1, hk1l, hk1r⟩ := hadj (i + 1) (by omega)
              have hnone : seps[i + 1]? = none := List.getElem?_eq_none (by omega)
              simp only [childLo, childHi, List.getElem?_eq_getElem hi_lt, hnone] at hk1l hk1r
              exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mp hk1l)) hk1r
            · have hi1 : i + 1 < seps.length := by omega
              have hnext := ihd (i + 1) hi1 (by omega)
              obtain ⟨k1, hk1l, hk1r⟩ := hadj (i + 1) (by omega)
              simp only [childLo, childHi, List.getElem?_eq_getElem hi_lt,
                List.getElem?_eq_getElem hi1] at hk1l hk1r
              have h1 : seps[i] ≤ k1 := WithBot.coe_le_coe.mp hk1l
              have h2' : k1 < seps[i + 1] := WithTop.coe_lt_coe.mp hk1r
              exact lt_trans (WithTop.coe_lt_coe.mpr (lt_of_le_of_lt h1 h2')) hnext
        exact hstep (seps.length - i) i hi_lt rfl
      simp only [BTree.leaves, List.mem_flatMap] at hmem
      rcases hmem with ⟨c, hc_mem, hl_mem⟩
      rcases List.getElem_of_mem hc_mem with ⟨j, hj, rfl⟩
      have ⟨hkl, hkr⟩ := ih (hcs j hj) hl_mem
      constructor
      · cases j with
        | zero => simpa [childLo] using hkl
        | succ j' =>
          have hj' : j' < seps.length := by omega
          simp only [childLo, List.getElem?_eq_getElem hj'] at hkl
          exact le_trans (hlo_sep j' hj') hkl
      · by_cases hj_last : j < seps.length
        · simp only [childHi, List.getElem?_eq_getElem hj_last] at hkr
          exact lt_trans hkr (hhi_sep j hj_last)
        · have hnone : seps[j]? = none := List.getElem?_eq_none (by omega)
          simpa [childHi, hnone] using hkr

/-- Keys of a well-formed tree's leaves are strictly increasing. -/
theorem BTree.WF.leaves_pairwise_lt {t : BTree} {h : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    (hwf : t.WF h lo hi) : t.leaves.Pairwise fun a b ↦ a.2.1 < b.2.1 := by
  induction h generalizing t lo hi with
  | zero =>
    cases t with
    | leaf _ _ _ => simp
    | node _ _ _ => exact hwf.elim
  | succ h' ih =>
    cases t with
    | leaf _ _ _ => exact hwf.elim
    | node _ seps cs =>
      rcases hwf with ⟨h2, _, hlen, hcs⟩
      have hsep_mono : ∀ (i j : ℕ) (hi_lt : i < seps.length) (hj_lt : j < seps.length),
          i < j → seps[i]'hi_lt < seps[j]'hj_lt := by
        have hsucc : ∀ (i : ℕ) (hi1 : i + 1 < seps.length),
            seps[i]'(by omega) < seps[i + 1]'hi1 := by
          intro i hi1
          have hwf_mid := hcs (i + 1) (by omega)
          have hpos : 0 < (cs[i + 1]'(by omega)).leaves.length :=
            lt_of_lt_of_le (Nat.two_pow_pos h') hwf_mid.pow_two_le_leaves_length
          rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with
            ⟨⟨_, k, _⟩, hl⟩
          have ⟨h1, h2'⟩ := hwf_mid.mem_leaves_bounds hl
          simp only [childLo, childHi, List.getElem?_eq_getElem (by omega : i < seps.length),
            List.getElem?_eq_getElem hi1] at h1 h2'
          exact lt_of_le_of_lt (WithBot.coe_le_coe.mp h1) (WithTop.coe_lt_coe.mp h2')
        intro i j hi_lt hj_lt hij
        have hstep : ∀ d : ℕ, ∀ i : ℕ, (hi' : i + d < seps.length) → d > 0 →
            seps[i]'(by omega) < seps[i + d]'hi' := by
          intro d
          induction d with
          | zero => intro _ _ h0; omega
          | succ d' ihd =>
            intro i hi' _
            cases d' with
            | zero => exact hsucc i hi'
            | succ d'' =>
              have h1 := ihd i (by omega) (by omega)
              have h2' := hsucc (i + (d'' + 1)) (by omega)
              exact lt_trans h1 h2'
        simpa [Nat.add_sub_cancel' (le_of_lt hij)] using hstep (j - i) i (by omega) (by omega)
      rw [BTree.leaves, List.flatMap_def, List.pairwise_flatten]
      constructor
      · intro l hl
        rcases List.mem_map.mp hl with ⟨c, hc, rfl⟩
        rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
        exact ih (hcs j hj)
      · rw [List.pairwise_map, List.pairwise_iff_getElem]
        intro i j hi_lt hj_lt hij a ha b hb
        have hia := (hcs i hi_lt).mem_leaves_bounds ha
        have hjb := (hcs j hj_lt).mem_leaves_bounds hb
        have hi_sep : i < seps.length := by omega
        have hj_pred : j - 1 < seps.length := by omega
        have h1 : a.2.1 < seps[i]'hi_sep := by
          have := hia.2
          simp only [childHi, List.getElem?_eq_getElem hi_sep] at this
          exact WithTop.coe_lt_coe.mp this
        have h2' : seps[j - 1]'hj_pred ≤ b.2.1 := by
          have := hjb.1
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
          simp only [childLo,
            List.getElem?_eq_getElem (by omega : j' < seps.length)] at this ⊢
          exact WithBot.coe_le_coe.mp this
        by_cases heq : i = j - 1
        · subst heq; exact lt_of_lt_of_le h1 h2'
        · exact lt_trans h1 (lt_of_lt_of_le (hsep_mono i (j - 1) hi_sep hj_pred (by omega)) h2')

/-- Routing index `0 ≤ j ≤ seps.length` for key `x`: count of separators `s ≤ x`. -/
@[expose] noncomputable def routeIdx (seps : List ℝ) (x : ℝ) : ℕ :=
  match seps with
  | [] => 0
  | s :: rest => by
    classical
    exact if s ≤ x then routeIdx rest x + 1 else 0

@[simp] theorem routeIdx_nil (x : ℝ) : routeIdx [] x = 0 := rfl

theorem routeIdx_cons_of_le {s : ℝ} {rest : List ℝ} {x : ℝ} (h : s ≤ x) :
    routeIdx (s :: rest) x = routeIdx rest x + 1 := by
  conv_lhs => unfold routeIdx
  simp [h]

theorem routeIdx_cons_of_lt {s : ℝ} {rest : List ℝ} {x : ℝ} (h : x < s) :
    routeIdx (s :: rest) x = 0 := by
  conv_lhs => unfold routeIdx
  simp [not_le.mpr h]

theorem routeIdx_le (seps : List ℝ) (x : ℝ) : routeIdx seps x ≤ seps.length := by
  induction seps with
  | nil => simp [routeIdx]
  | cons s rest ih =>
    unfold routeIdx
    split_ifs
    · simp; omega
    · simp

theorem routeIdx_spec (seps : List ℝ) (x : ℝ) :
    (∀ (i : ℕ) (hi : i < routeIdx seps x),
      seps[i]'(lt_of_lt_of_le hi (routeIdx_le seps x)) ≤ x) ∧
    (∀ (h : routeIdx seps x < seps.length), x < seps[routeIdx seps x]'h) := by
  induction seps with
  | nil => simp [routeIdx]
  | cons s rest ih =>
    unfold routeIdx
    split_ifs with hsx
    · constructor
      · intro i hi
        cases i with
        | zero => simpa using hsx
        | succ i' => simpa using ih.1 i' (by omega)
      · intro h
        have h' : routeIdx rest x < rest.length := by simp at h; omega
        simpa using ih.2 h'
    · constructor
      · intro i hi; omega
      · intro _; exact lt_of_not_ge hsx

/-- Descend a `BTree` using `routeIdx` to a single leaf `(id, key, val)`. -/
@[expose] noncomputable def BTree.routeLeaf (t : BTree) (x : ℝ) : ℕ × ℝ × ℕ :=
  match t with
  | .leaf id key val => (id, key, val)
  | .node _ seps cs =>
    let j := routeIdx seps x
    match _h : cs[j]? with
    | some c => c.routeLeaf x
    | none => (0, 0, 0)
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ‹_›)
  decreasing_tactic

@[simp] theorem BTree.routeLeaf_leaf (id : ℕ) (key : ℝ) (val : ℕ) (x : ℝ) :
    (BTree.leaf id key val).routeLeaf x = (id, key, val) := by
  rw [BTree.routeLeaf]

theorem BTree.routeLeaf_node_of_lt {id : ℕ} {seps : List ℝ} {cs : List BTree} {x : ℝ}
    (hj : routeIdx seps x < cs.length) :
    (BTree.node id seps cs).routeLeaf x = (cs[routeIdx seps x]'hj).routeLeaf x := by
  rw [BTree.routeLeaf]
  have hget : cs[routeIdx seps x]? = some (cs[routeIdx seps x]'hj) := List.getElem?_eq_getElem hj
  split <;> simp_all

/-- Routing in a well-formed `(2, 5)`-B+-tree lands on a leaf `v ∈ t.leaves` such that every leaf
strictly before `v` has key `< x` and every leaf strictly after `v` has key `> x`. -/
theorem BTree.WF.routeLeaf_spec {t : BTree} {h : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    (hwf : t.WF h lo hi) (x : ℝ) :
    ∃ idx : ℕ, ∃ hidx : idx < t.leaves.length,
      t.leaves[idx]'hidx = t.routeLeaf x ∧
      (∀ (i : ℕ) (hi' : i < idx), (t.leaves[i]'(lt_trans hi' hidx)).2.1 < x) ∧
      (∀ (i : ℕ) (hi' : i < t.leaves.length), idx < i → x < (t.leaves[i]'hi').2.1) := by
  induction h generalizing t lo hi with
  | zero =>
    cases t with
    | leaf id key val =>
      refine ⟨0, by simp, by simp, ?_, ?_⟩
      · intro i hi'; omega
      · intro i hi' hgt; simp at hi'; omega
    | node _ _ _ => exact hwf.elim
  | succ h' ih =>
    cases t with
    | leaf _ _ _ => exact hwf.elim
    | node nid seps cs =>
      rcases hwf with ⟨h2, _, hlen, hcs⟩
      set j := routeIdx seps x
      have hj_le : j ≤ seps.length := routeIdx_le seps x
      have hj_lt : j < cs.length := by omega
      have hget : cs[j]? = some (cs[j]'hj_lt) := List.getElem?_eq_getElem hj_lt
      have hroute : (BTree.node nid seps cs).routeLeaf x = (cs[j]'hj_lt).routeLeaf x := by
        rw [BTree.routeLeaf]
        split <;> simp_all [j]
      obtain ⟨subIdx, hsubIdx, hsubEq, hsubBefore, hsubAfter⟩ := ih (hcs j hj_lt)
      have hsplit : cs = cs.take j ++ cs[j]'hj_lt :: cs.drop (j + 1) := by
        conv_lhs => rw [← List.take_append_drop j cs, List.drop_eq_getElem_cons hj_lt]
      have hleaves_split : (BTree.node nid seps cs).leaves =
          (cs.take j).flatMap BTree.leaves ++
            ((cs[j]'hj_lt).leaves ++ (cs.drop (j + 1)).flatMap BTree.leaves) := by
        have h1 := congrArg (List.flatMap BTree.leaves) hsplit
        simp only [List.flatMap_append, List.flatMap_cons] at h1
        simpa [BTree.leaves] using h1
      set pre := (cs.take j).flatMap BTree.leaves
      set mid := (cs[j]'hj_lt).leaves
      set post := (cs.drop (j + 1)).flatMap BTree.leaves
      have htot_len : (BTree.node nid seps cs).leaves.length =
          pre.length + (mid.length + post.length) := by
        rw [hleaves_split, List.length_append, List.length_append]
      refine ⟨pre.length + subIdx, by omega, ?_, ?_, ?_⟩
      · rw [hroute, ← hsubEq]
        simp only [hleaves_split,
          List.getElem_append_right (by omega : pre.length ≤ pre.length + subIdx),
          Nat.add_sub_cancel_left, List.getElem_append_left hsubIdx]
        rfl
      · intro i hi'
        simp only [hleaves_split]
        by_cases hipre : i < pre.length
        · rw [List.getElem_append_left hipre]
          have hmem : pre[i]'hipre ∈ pre := List.getElem_mem hipre
          simp only [pre, List.mem_flatMap] at hmem
          rcases hmem with ⟨c, hc_take, hl_c⟩
          rcases List.getElem_of_mem hc_take with ⟨r, hr, rfl⟩
          have hr_j : r < j := by rw [List.length_take] at hr; omega
          have hr_cs : r < cs.length := by omega
          have hget_take : (cs.take j)[r]'hr = cs[r]'hr_cs := List.getElem_take
          rw [hget_take] at hl_c
          have hr_sep : r < seps.length := by omega
          have hhi_b := ((hcs r hr_cs).mem_leaves_bounds hl_c).2
          simp only [childHi, List.getElem?_eq_getElem hr_sep] at hhi_b
          have hk_lt : (pre[i]'hipre).2.1 < seps[r]'hr_sep := WithTop.coe_lt_coe.mp hhi_b
          have hsep_le : seps[r]'hr_sep ≤ x := (routeIdx_spec seps x).1 r hr_j
          exact lt_of_lt_of_le hk_lt hsep_le
        · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          exact hsubBefore (i - pre.length) (by omega)
      · intro i hi' hgt
        simp only [hleaves_split]
        rw [List.getElem_append_right (by omega)]
        by_cases himid : i - pre.length < mid.length
        · rw [List.getElem_append_left himid]
          exact hsubAfter (i - pre.length) himid (by omega)
        · rw [List.getElem_append_right (by omega)]
          have hidx_post : i - pre.length - mid.length < post.length := by omega
          have hmem : post[i - pre.length - mid.length]'hidx_post ∈ post :=
            List.getElem_mem hidx_post
          simp only [post, List.mem_flatMap] at hmem
          rcases hmem with ⟨c, hc_drop, hl_c⟩
          rcases List.getElem_of_mem hc_drop with ⟨r, hr, rfl⟩
          have hr_cs : j + 1 + r < cs.length := by rw [List.length_drop] at hr; omega
          have hget_drop : (cs.drop (j + 1))[r]'hr = cs[j + 1 + r]'hr_cs := List.getElem_drop
          rw [hget_drop] at hl_c
          have hj_sep : j < seps.length := by omega
          have hsep_gt : x < seps[j]'hj_sep := (routeIdx_spec seps x).2 hj_sep
          have hlo_b := ((hcs (j + 1 + r) hr_cs).mem_leaves_bounds hl_c).1
          have hjr_sep : j + r < seps.length := by omega
          have hlo_val : seps[j + r]'hjr_sep ≤
              (post[i - pre.length - mid.length]'hidx_post).2.1 := by
            have h1 : childLo lo seps (j + 1 + r) = (seps[j + r]'hjr_sep : WithBot ℝ) := by
              have heq : j + 1 + r = (j + r) + 1 := by omega
              rw [heq]; simp [childLo, List.getElem?_eq_getElem hjr_sep]
            rw [h1] at hlo_b
            exact WithBot.coe_le_coe.mp hlo_b
          have hmono : seps[j]'hj_sep ≤ seps[j + r]'hjr_sep := by
            clear hlo_val hlo_b hl_c
            have hstep : ∀ q : ℕ, (hq : j + q < seps.length) →
                seps[j]'hj_sep ≤ seps[j + q]'hq := by
              intro q
              induction q with
              | zero => intro _; simp
              | succ q' ihq =>
                intro hq
                have hprev := ihq (by omega)
                have hwf_m := hcs (j + q' + 1) (by omega)
                have hm_pos : 0 < (cs[j + q' + 1]'(by omega)).leaves.length :=
                  lt_of_lt_of_le (Nat.two_pow_pos h') hwf_m.pow_two_le_leaves_length
                rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hm_pos) with
                  ⟨⟨_, km, _⟩, hkm⟩
                have ⟨hkm1, hkm2⟩ := hwf_m.mem_leaves_bounds hkm
                simp only [childLo, childHi,
                  List.getElem?_eq_getElem (by omega : j + q' < seps.length),
                  List.getElem?_eq_getElem (by omega : j + q' + 1 < seps.length)] at hkm1 hkm2
                have h1' : seps[j + q']'(by omega) ≤ km := WithBot.coe_le_coe.mp hkm1
                have h2' : km < seps[j + q' + 1]'(by omega) := WithTop.coe_lt_coe.mp hkm2
                exact le_trans hprev (le_of_lt (lt_of_le_of_lt h1' h2'))
            exact hstep r hjr_sep
          exact lt_of_lt_of_le hsep_gt (le_trans hmono hlo_val)

/-! ### Part 2: Logical-node snapshot, `insert`, and `delete` with `O(1)` amortized changes -/

/-- Logical node state using logical IDs (0 = null, `lid + 1` = logical node `lid`). -/
inductive LogicalNode where
  | leaf (key : ℝ) (val : ℕ) (prev : ℕ)
  | internal (deg : ℕ) (seps : Fin 4 → ℝ) (ch : Fin 5 → ℕ)

/-- Logical node table extracted from a `BTree` (internal nodes). -/
@[expose] def BTree.internalNodeAt (t : BTree) (lid : ℕ) : Option LogicalNode :=
  match t with
  | .leaf _ _ _ => none
  | .node id seps cs =>
    if id = lid then
      some (.internal cs.length
        (fun i ↦ seps.getD i.val 0)
        (fun i ↦ match cs[i.val]? with | some c => c.rootId + 1 | none => 0))
    else
      cs.attach.findSome? fun ⟨c, _⟩ ↦ c.internalNodeAt lid
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹c ∈ cs›
  decreasing_tactic

@[simp] theorem BTree.internalNodeAt_leaf (id : ℕ) (key : ℝ) (val lid : ℕ) :
    (BTree.leaf id key val).internalNodeAt lid = none := by
  rw [BTree.internalNodeAt]

theorem BTree.internalNodeAt_node (id : ℕ) (seps : List ℝ) (cs : List BTree) (lid : ℕ) :
    (BTree.node id seps cs).internalNodeAt lid =
      if id = lid then
        some (.internal cs.length
          (fun i ↦ seps.getD i.val 0)
          (fun i ↦ match cs[i.val]? with | some c => c.rootId + 1 | none => 0))
      else
        cs.attach.findSome? fun ⟨c, _⟩ ↦ c.internalNodeAt lid := by
  rw [BTree.internalNodeAt]

/-- Predecessor logical ID (`0` or `prevId + 1`) of a leaf `lid` in a leaf list. -/
@[expose] def prevInLeaves (ls : List (ℕ × ℝ × ℕ)) (lid : ℕ) : ℕ :=
  go 0 ls
where
  /-- Tail-recursive scan tracking the predecessor leaf ID. -/
  go (prev : ℕ) : List (ℕ × ℝ × ℕ) → ℕ
    | [] => 0
    | (id, _, _) :: rest => if id = lid then prev else go (id + 1) rest

/-- Full logical node state of `lid` in `t`. -/
@[expose] def BTree.logicalNodeAt (t : BTree) (lid : ℕ) : LogicalNode :=
  match t.internalNodeAt lid with
  | some n => n
  | none =>
    match t.leaves.find? (fun l ↦ l.1 = lid) with
    | some (_, key, val) => .leaf key val (prevInLeaves t.leaves lid)
    | none => .leaf 0 0 0

/-- Tree height (`0` for leaf, `1 + child.height` for internal). -/
@[expose] def BTree.height : BTree → ℕ
  | .leaf _ _ _ => 0
  | .node _ _ cs => match cs with | [] => 0 | c :: _ => c.height + 1

theorem BTree.WF.height_eq {t : BTree} {h : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    (hwf : t.WF h lo hi) : t.height = h := by
  induction h generalizing t lo hi with
  | zero =>
    cases t with
    | leaf _ _ _ => rfl
    | node _ _ _ => exact hwf.elim
  | succ h' ih =>
    cases t with
    | leaf _ _ _ => exact hwf.elim
    | node _ seps cs =>
      rcases hwf with ⟨h2, _, _, hcs⟩
      cases cs with
      | nil => simp at h2
      | cons c rest =>
        simp only [BTree.height]
        have h0 := ih (hcs 0 (by simp))
        simp only [List.getElem_cons_zero] at h0
        omega

/-- Result of inserting `(key, val)` into a `BTree` using fresh IDs starting at `nextId`. -/
inductive InsRes where
  | same (t : BTree) (nextId : ℕ)
  | split (l : BTree) (sep : ℝ) (r : BTree) (nextId : ℕ)

/-- Insert `(key, val)` (assumed not present in `t`) into a well-formed `(2, 5)`-B+-tree. -/
@[expose] noncomputable def BTree.insertAux (t : BTree) (key : ℝ) (val : ℕ) (nextId : ℕ) : InsRes :=
  match t with
  | .leaf id k v => by
    classical
    exact if key < k then
      .split (.leaf nextId key val) k (.leaf id k v) (nextId + 1)
    else
      .split (.leaf id k v) key (.leaf nextId key val) (nextId + 1)
  | .node id seps cs =>
    let j := routeIdx seps key
    match _h : cs[j]? with
    | none => .same (.node id seps cs) nextId
    | some c =>
      match c.insertAux key val nextId with
      | .same c' nextId' =>
        .same (.node id seps (cs.set j c')) nextId'
      | .split cL sNew cR nextId' =>
        let seps' := seps.take j ++ sNew :: seps.drop j
        let cs' := cs.take j ++ cL :: cR :: cs.drop (j + 1)
        if cs'.length ≤ 5 then
          .same (.node id seps' cs') nextId'
        else
          let lNode := BTree.node id (seps'.take 2) (cs'.take 3)
          let rNode := BTree.node nextId' (seps'.drop 3) (cs'.drop 3)
          let midSep := seps'.getD 2 0
          .split lNode midSep rNode (nextId' + 1)
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ‹_›)
  decreasing_tactic

theorem BTree.insertAux_leaf_of_lt {id : ℕ} {k : ℝ} {v : ℕ} {key : ℝ} {val nextId : ℕ}
    (h : key < k) :
    (BTree.leaf id k v).insertAux key val nextId =
      .split (.leaf nextId key val) k (.leaf id k v) (nextId + 1) := by
  rw [BTree.insertAux]; simp [h]

theorem BTree.insertAux_leaf_of_le {id : ℕ} {k : ℝ} {v : ℕ} {key : ℝ} {val nextId : ℕ}
    (h : k ≤ key) :
    (BTree.leaf id k v).insertAux key val nextId =
      .split (.leaf id k v) key (.leaf nextId key val) (nextId + 1) := by
  rw [BTree.insertAux]; simp [not_lt.mpr h]

theorem BTree.insertAux_node_of_lt {id : ℕ} {seps : List ℝ} {cs : List BTree}
    {key : ℝ} {val nextId : ℕ} (hj : routeIdx seps key < cs.length) :
    let j := routeIdx seps key
    (BTree.node id seps cs).insertAux key val nextId =
      match (cs[j]'hj).insertAux key val nextId with
      | .same c' nextId' => .same (.node id seps (cs.set j c')) nextId'
      | .split cL sNew cR nextId' =>
        let seps' := seps.take j ++ sNew :: seps.drop j
        let cs' := cs.take j ++ cL :: cR :: cs.drop (j + 1)
        if cs'.length ≤ 5 then .same (.node id seps' cs') nextId'
        else
          .split (.node id (seps'.take 2) (cs'.take 3)) (seps'.getD 2 0)
            (.node nextId' (seps'.drop 3) (cs'.drop 3)) (nextId' + 1) := by
  intro j
  have hget : cs[j]? = some (cs[j]'hj) := List.getElem?_eq_getElem hj
  rw [BTree.insertAux]; dsimp only
  split
  · rename_i hnone; simp [j, hget] at hnone
  · rename_i c hsome
    have hc : c = cs[j]'hj := Option.some.inj (by simpa [j, hget] using hsome.symm)
    subst hc; rfl

/-- Top-level insert into an `Option BTree` (handles empty tree and root splits). -/
@[expose] noncomputable def btreeInsert (t? : Option BTree) (key : ℝ) (val : ℕ) (nextId : ℕ) :
    BTree × ℕ :=
  match t? with
  | none => (.leaf nextId key val, nextId + 1)
  | some t =>
    match t.insertAux key val nextId with
    | .same t' nextId' => (t', nextId')
    | .split l sep r nextId' => (.node nextId' [sep] [l, r], nextId' + 1)

@[simp] theorem btreeInsert_none (key : ℝ) (val nextId : ℕ) :
    btreeInsert none key val nextId = (.leaf nextId key val, nextId + 1) := rfl

theorem btreeInsert_some (t : BTree) (key : ℝ) (val nextId : ℕ) :
    btreeInsert (some t) key val nextId =
      match t.insertAux key val nextId with
      | .same t' nextId' => (t', nextId')
      | .split l sep r nextId' => (.node nextId' [sep] [l, r], nextId' + 1) := rfl

/-- Result of deleting `key` from a `BTree`. -/
inductive DelRes where
  | ok (t : BTree) (nextId : ℕ)
  | underflow (c : BTree) (nextId : ℕ)
  | deleted (nextId : ℕ)

/-- Rebalance when child `0` underflowed to `c0` against right sibling `sib` across `s0`, with
remaining separators `sepsTail` and remaining children `csTail`. -/
@[expose] def fixUnderflowZero (id : ℕ) (c0 : BTree) (s0 : ℝ) (sib : BTree)
    (sepsTail : List ℝ) (csTail : List BTree) (nextId : ℕ) : DelRes :=
  match sib with
  | .leaf _ _ _ => .ok (.node id (s0 :: sepsTail) (c0 :: sib :: csTail)) nextId
  | .node sid sSeps sCs =>
    if sCs.length ≤ 3 then
      let sib' := BTree.node sid (s0 :: sSeps) (c0 :: sCs)
      match csTail with
      | [] => .underflow sib' nextId
      | _ :: _ => .ok (.node id sepsTail (sib' :: csTail)) nextId
    else if sCs.length = 4 then
      match sSeps, sCs with
      | [u0, u1, u2], [e0, e1, e2, e3] =>
        let w := BTree.node nextId [s0] [c0, e0]
        let sib' := BTree.node sid [u1, u2] [e1, e2, e3]
        .ok (.node id (u0 :: sepsTail) (w :: sib' :: csTail)) (nextId + 1)
      | _, _ => .ok (.node id (s0 :: sepsTail) (c0 :: sib :: csTail)) nextId
    else
      match sSeps, sCs with
      | [u0, u1, u2, u3], [e0, e1, e2, e3, e4] =>
        let w := BTree.node nextId [s0, u0] [c0, e0, e1]
        let sib' := BTree.node sid [u2, u3] [e2, e3, e4]
        .ok (.node id (u1 :: sepsTail) (w :: sib' :: csTail)) (nextId + 1)
      | _, _ => .ok (.node id (s0 :: sepsTail) (c0 :: sib :: csTail)) nextId

theorem fixUnderflowZero_node (id : ℕ) (c0 : BTree) (s0 : ℝ) (sid : ℕ)
    (sSeps : List ℝ) (sCs : List BTree) (sepsTail : List ℝ) (csTail : List BTree) (nextId : ℕ) :
    fixUnderflowZero id c0 s0 (.node sid sSeps sCs) sepsTail csTail nextId =
      if sCs.length ≤ 3 then
        let sib' := BTree.node sid (s0 :: sSeps) (c0 :: sCs)
        match csTail with
        | [] => .underflow sib' nextId
        | _ :: _ => .ok (.node id sepsTail (sib' :: csTail)) nextId
      else if sCs.length = 4 then
        match sSeps, sCs with
        | [u0, u1, u2], [e0, e1, e2, e3] =>
          .ok (.node id (u0 :: sepsTail)
            (.node nextId [s0] [c0, e0] :: .node sid [u1, u2] [e1, e2, e3] :: csTail)) (nextId + 1)
        | _, _ => .ok (.node id (s0 :: sepsTail) (c0 :: .node sid sSeps sCs :: csTail)) nextId
      else
        match sSeps, sCs with
        | [u0, u1, u2, u3], [e0, e1, e2, e3, e4] =>
          .ok (.node id (u1 :: sepsTail)
            (.node nextId [s0, u0] [c0, e0, e1] :: .node sid [u2, u3] [e2, e3, e4] :: csTail))
            (nextId + 1)
        | _, _ => .ok (.node id (s0 :: sepsTail) (c0 :: .node sid sSeps sCs :: csTail)) nextId :=
  rfl

/-- Rebalance when child `j = j' + 1` underflowed to `c0` against left sibling `sib = cs[j']`
across `sMid = seps[j']`. -/
@[expose] def fixUnderflowSucc (id : ℕ) (seps : List ℝ) (cs : List BTree) (j' : ℕ)
    (sib : BTree) (sMid : ℝ) (c0 : BTree) (nextId : ℕ) : DelRes :=
  let preSeps := seps.take j'
  let postSeps := seps.drop (j' + 1)
  let preCs := cs.take j'
  let postCs := cs.drop (j' + 2)
  match sib with
  | .leaf _ _ _ => .ok (.node id seps (cs.set (j' + 1) c0)) nextId
  | .node sid sSeps sCs =>
    if sCs.length ≤ 3 then
      let sib' := BTree.node sid (sSeps ++ [sMid]) (sCs ++ [c0])
      let newCs := preCs ++ sib' :: postCs
      let newSeps := preSeps ++ postSeps
      if newCs.length ≤ 1 then
        .underflow sib' nextId
      else
        .ok (.node id newSeps newCs) nextId
    else if sCs.length = 4 then
      match sSeps, sCs with
      | [u0, u1, u2], [e0, e1, e2, e3] =>
        let sib' := BTree.node sid [u0, u1] [e0, e1, e2]
        let w := BTree.node nextId [sMid] [e3, c0]
        .ok (.node id (preSeps ++ u2 :: postSeps) (preCs ++ sib' :: w :: postCs)) (nextId + 1)
      | _, _ => .ok (.node id seps (cs.set (j' + 1) c0)) nextId
    else
      match sSeps, sCs with
      | [u0, u1, u2, u3], [e0, e1, e2, e3, e4] =>
        let sib' := BTree.node sid [u0, u1] [e0, e1, e2]
        let w := BTree.node nextId [u3, sMid] [e3, e4, c0]
        .ok (.node id (preSeps ++ u2 :: postSeps) (preCs ++ sib' :: w :: postCs)) (nextId + 1)
      | _, _ => .ok (.node id seps (cs.set (j' + 1) c0)) nextId

theorem fixUnderflowSucc_node (id : ℕ) (seps : List ℝ) (cs : List BTree) (j' : ℕ)
    (sid : ℕ) (sSeps : List ℝ) (sCs : List BTree) (sMid : ℝ) (c0 : BTree) (nextId : ℕ) :
    fixUnderflowSucc id seps cs j' (.node sid sSeps sCs) sMid c0 nextId =
      let preSeps := seps.take j'
      let postSeps := seps.drop (j' + 1)
      let preCs := cs.take j'
      let postCs := cs.drop (j' + 2)
      if sCs.length ≤ 3 then
        let sib' := BTree.node sid (sSeps ++ [sMid]) (sCs ++ [c0])
        let newCs := preCs ++ sib' :: postCs
        if newCs.length ≤ 1 then .underflow sib' nextId
        else .ok (.node id (preSeps ++ postSeps) newCs) nextId
      else if sCs.length = 4 then
        match sSeps, sCs with
        | [u0, u1, u2], [e0, e1, e2, e3] =>
          .ok (.node id (preSeps ++ u2 :: postSeps)
            (preCs ++ .node sid [u0, u1] [e0, e1, e2] :: .node nextId [sMid] [e3, c0] :: postCs))
            (nextId + 1)
        | _, _ => .ok (.node id seps (cs.set (j' + 1) c0)) nextId
      else
        match sSeps, sCs with
        | [u0, u1, u2, u3], [e0, e1, e2, e3, e4] =>
          .ok (.node id (preSeps ++ u2 :: postSeps)
            (preCs ++ .node sid [u0, u1] [e0, e1, e2] ::
              .node nextId [u3, sMid] [e3, e4, c0] :: postCs)) (nextId + 1)
        | _, _ => .ok (.node id seps (cs.set (j' + 1) c0)) nextId := rfl

/-- Delete `key` from a well-formed `(2, 5)`-B+-tree. -/
@[expose] noncomputable def BTree.deleteAux (t : BTree) (key : ℝ) (nextId : ℕ) : DelRes :=
  match t with
  | .leaf id k v => by
    classical
    exact if k = key then .deleted nextId else .ok (.leaf id k v) nextId
  | .node id seps cs =>
    let j := routeIdx seps key
    match _h : cs[j]? with
    | none => .ok (.node id seps cs) nextId
    | some c =>
      match c.deleteAux key nextId with
      | .ok c' nextId' =>
        .ok (.node id seps (cs.set j c')) nextId'
      | .deleted nextId' =>
        let newCs := cs.take j ++ cs.drop (j + 1)
        let newSeps := match j with
          | 0 => seps.drop 1
          | j' + 1 => seps.take j' ++ seps.drop (j' + 1)
        match newCs with
        | [sole] => .underflow sole nextId'
        | _ => .ok (.node id newSeps newCs) nextId'
      | .underflow c0 nextId' =>
        match j with
        | 0 =>
          match seps, cs with
          | s0 :: sepsTail, _ :: sib :: csTail =>
            fixUnderflowZero id c0 s0 sib sepsTail csTail nextId'
          | _, _ => .ok (.node id seps cs) nextId'
        | j' + 1 =>
          match seps[j']?, cs[j']? with
          | some sMid, some sib =>
            fixUnderflowSucc id seps cs j' sib sMid c0 nextId'
          | _, _ => .ok (.node id seps cs) nextId'
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ‹_›)
  decreasing_tactic

theorem BTree.deleteAux_leaf_of_eq {id : ℕ} {k : ℝ} {v : ℕ} {key : ℝ} {nextId : ℕ}
    (h : k = key) : (BTree.leaf id k v).deleteAux key nextId = .deleted nextId := by
  rw [BTree.deleteAux]; simp [h]

theorem BTree.deleteAux_leaf_of_ne {id : ℕ} {k : ℝ} {v : ℕ} {key : ℝ} {nextId : ℕ}
    (h : k ≠ key) : (BTree.leaf id k v).deleteAux key nextId = .ok (.leaf id k v) nextId := by
  rw [BTree.deleteAux]; simp [h]

theorem BTree.deleteAux_node_of_lt {id : ℕ} {seps : List ℝ} {cs : List BTree}
    {key : ℝ} {nextId : ℕ} (hj : routeIdx seps key < cs.length) :
    let j := routeIdx seps key
    (BTree.node id seps cs).deleteAux key nextId =
      match (cs[j]'hj).deleteAux key nextId with
      | .ok c' nextId' => .ok (.node id seps (cs.set j c')) nextId'
      | .deleted nextId' =>
        let newCs := cs.take j ++ cs.drop (j + 1)
        let newSeps := match j with
          | 0 => seps.drop 1
          | j' + 1 => seps.take j' ++ seps.drop (j' + 1)
        match newCs with
        | [sole] => .underflow sole nextId'
        | _ => .ok (.node id newSeps newCs) nextId'
      | .underflow c0 nextId' =>
        match j with
        | 0 =>
          match seps, cs with
          | s0 :: sepsTail, _ :: sib :: csTail =>
            fixUnderflowZero id c0 s0 sib sepsTail csTail nextId'
          | _, _ => .ok (.node id seps cs) nextId'
        | j' + 1 =>
          match seps[j']?, cs[j']? with
          | some sMid, some sib => fixUnderflowSucc id seps cs j' sib sMid c0 nextId'
          | _, _ => .ok (.node id seps cs) nextId' := by
  intro j
  have hget : cs[j]? = some (cs[j]'hj) := List.getElem?_eq_getElem hj
  rw [BTree.deleteAux]; dsimp only
  split
  · rename_i hnone; simp [j, hget] at hnone
  · rename_i c hsome
    have hc : c = cs[j]'hj := Option.some.inj (by simpa [j, hget] using hsome.symm)
    rw [← hc]; dsimp only [j]
    revert hsome; generalize routeIdx seps key = k; intro hsome
    cases c.deleteAux key nextId with
    | ok _ _ => rfl
    | deleted _ =>
      cases List.take k cs ++ List.drop (k + 1) cs with
      | nil => cases k <;> rfl
      | cons _ l => cases l with | nil => rfl | cons _ _ => cases k <;> rfl
    | underflow _ _ =>
      cases k with
      | zero =>
        cases seps with
        | nil => rfl
        | cons _ _ => cases cs with | nil => rfl | cons _ l => cases l <;> rfl
      | succ k' => cases seps[k']? <;> cases cs[k']? <;> rfl

/-- Top-level delete from an `Option BTree`. -/
@[expose] noncomputable def btreeDelete (t? : Option BTree) (key : ℝ) (nextId : ℕ) :
    Option BTree × ℕ :=
  match t? with
  | none => (none, nextId)
  | some t =>
    match t.deleteAux key nextId with
    | .ok t' nextId' => (some t', nextId')
    | .underflow c nextId' => (some c, nextId')
    | .deleted nextId' => (none, nextId')

@[simp] theorem btreeDelete_none (key : ℝ) (nextId : ℕ) :
    btreeDelete none key nextId = (none, nextId) := rfl

theorem btreeDelete_some (t : BTree) (key : ℝ) (nextId : ℕ) :
    btreeDelete (some t) key nextId =
      match t.deleteAux key nextId with
      | .ok t' nextId' => (some t', nextId')
      | .underflow c nextId' => (some c, nextId')
      | .deleted nextId' => (none, nextId') := rfl

/-! ### Part 3: Leaf-list helpers and ID well-formedness -/

/-- Exact sorted insertion of `(id, key, val)` into a list of leaves sorted by `key`. -/
@[expose] noncomputable def insertLeafSorted (e : ℕ × ℝ × ℕ) :
    List (ℕ × ℝ × ℕ) → List (ℕ × ℝ × ℕ)
  | [] => [e]
  | x :: xs => by
    classical
    exact if e.2.1 < x.2.1 then e :: x :: xs else x :: insertLeafSorted e xs

@[simp] theorem insertLeafSorted_nil (e : ℕ × ℝ × ℕ) : insertLeafSorted e [] = [e] := rfl

theorem insertLeafSorted_cons_of_lt {e x : ℕ × ℝ × ℕ} {xs : List (ℕ × ℝ × ℕ)}
    (h : e.2.1 < x.2.1) : insertLeafSorted e (x :: xs) = e :: x :: xs := by
  simp [insertLeafSorted, h]

theorem insertLeafSorted_cons_of_le {e x : ℕ × ℝ × ℕ} {xs : List (ℕ × ℝ × ℕ)}
    (h : x.2.1 ≤ e.2.1) : insertLeafSorted e (x :: xs) = x :: insertLeafSorted e xs := by
  simp [insertLeafSorted, not_lt.mpr h]

/-- Remove the first leaf with key `key` from a leaf list. -/
@[expose] noncomputable def removeLeafByKey (key : ℝ) : List (ℕ × ℝ × ℕ) → List (ℕ × ℝ × ℕ)
  | [] => []
  | x :: xs => by
    classical
    exact if x.2.1 = key then xs else x :: removeLeafByKey key xs

@[simp] theorem removeLeafByKey_nil (key : ℝ) : removeLeafByKey key [] = [] := rfl

theorem removeLeafByKey_cons_of_eq {key : ℝ} {x : ℕ × ℝ × ℕ} {xs : List (ℕ × ℝ × ℕ)}
    (h : x.2.1 = key) : removeLeafByKey key (x :: xs) = xs := by
  simp [removeLeafByKey, h]

theorem removeLeafByKey_cons_of_ne {key : ℝ} {x : ℕ × ℝ × ℕ} {xs : List (ℕ × ℝ × ℕ)}
    (h : x.2.1 ≠ key) : removeLeafByKey key (x :: xs) = x :: removeLeafByKey key xs := by
  simp [removeLeafByKey, h]

/-- Every logical ID in `t` is strictly less than `bound`, and all IDs in `t` are distinct. -/
@[expose] def BTree.IdsWF (t : BTree) (bound : ℕ) : Prop :=
  t.idList.Nodup ∧ ∀ lid ∈ t.idList, lid < bound

theorem insertLeafSorted_append_left {e : ℕ × ℝ × ℕ} {l₁ l₂ : List (ℕ × ℝ × ℕ)}
    (h : ∀ x ∈ l₂, e.2.1 < x.2.1) :
    insertLeafSorted e (l₁ ++ l₂) = insertLeafSorted e l₁ ++ l₂ := by
  induction l₁ with
  | nil =>
    cases l₂ with
    | nil => simp [insertLeafSorted]
    | cons y ys =>
      have hy : e.2.1 < y.2.1 := h y (by simp)
      simp [insertLeafSorted, hy]
  | cons x xs ih =>
    simp only [List.cons_append, insertLeafSorted]
    split_ifs with hlt
    · rfl
    · simp [ih]

theorem insertLeafSorted_append_right {e : ℕ × ℝ × ℕ} {l₁ l₂ : List (ℕ × ℝ × ℕ)}
    (h : ∀ x ∈ l₁, x.2.1 ≤ e.2.1) :
    insertLeafSorted e (l₁ ++ l₂) = l₁ ++ insertLeafSorted e l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    have hx : ¬ e.2.1 < x.2.1 := not_lt.mpr (h x (by simp))
    simp only [List.cons_append, insertLeafSorted, hx, ↓reduceIte]
    rw [ih fun y hy ↦ h y (by simp [hy])]

theorem removeLeafByKey_append_left {key : ℝ} {l₁ l₂ : List (ℕ × ℝ × ℕ)}
    (hmem : ∃ x ∈ l₁, x.2.1 = key) :
    removeLeafByKey key (l₁ ++ l₂) = removeLeafByKey key l₁ ++ l₂ := by
  induction l₁ with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [List.cons_append, removeLeafByKey]
    split_ifs with heq
    · rfl
    · rcases hmem with ⟨y, hy, hyk⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact absurd hyk heq
      · simp [ih ⟨y, hy', hyk⟩]

theorem removeLeafByKey_append_right {key : ℝ} {l₁ l₂ : List (ℕ × ℝ × ℕ)}
    (h : ∀ x ∈ l₁, x.2.1 ≠ key) :
    removeLeafByKey key (l₁ ++ l₂) = l₁ ++ removeLeafByKey key l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    have hx : x.2.1 ≠ key := h x (by simp)
    simp only [List.cons_append, removeLeafByKey, hx, ↓reduceIte]
    rw [ih fun y hy ↦ h y (by simp [hy])]

theorem removeLeafByKey_eq_self {key : ℝ} {l : List (ℕ × ℝ × ℕ)}
    (h : ∀ x ∈ l, x.2.1 ≠ key) : removeLeafByKey key l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.2.1 ≠ key := h x (by simp)
    simp only [removeLeafByKey, hx, ↓reduceIte]
    rw [ih fun y hy ↦ h y (by simp [hy])]

/-! ### Part 4: ID disjointness, `internalNodeAt` locality, and `btreeInsert_spec` -/

theorem BTree.rootId_mem_idList (t : BTree) : t.rootId ∈ t.idList := by
  cases t <;> simp

theorem BTree.mem_idList_of_mem_leaves (t : BTree) {lid : ℕ} {k : ℝ} {v : ℕ}
    (h : (lid, k, v) ∈ t.leaves) : lid ∈ t.idList :=
  match t with
  | .leaf id key val => by
    simp only [BTree.leaves, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    simp
  | .node id seps cs => by
    simp only [BTree.leaves, List.mem_flatMap] at h
    rcases h with ⟨c, hc, hmem⟩
    have := List.sizeOf_lt_of_mem hc
    simp only [BTree.idList]
    exact List.mem_cons_of_mem id (List.mem_flatMap.mpr ⟨c, hc, c.mem_idList_of_mem_leaves hmem⟩)
termination_by sizeOf t

theorem BTree.internalNodeAt_eq_none_of_not_mem (t : BTree) {lid : ℕ} (hnot : lid ∉ t.idList) :
    t.internalNodeAt lid = none :=
  match t with
  | .leaf _ _ _ => by rw [BTree.internalNodeAt]
  | .node id seps cs => by
    rw [BTree.internalNodeAt]
    have hne : id ≠ lid := fun heq ↦ hnot (by simp [heq])
    rw [ite_eq_right hne, List.findSome?_eq_none_iff]
    intro ⟨c, hc⟩ _
    have hnot_c : lid ∉ c.idList := fun hm ↦
      hnot (by
        simp only [BTree.idList]
        exact List.mem_cons_of_mem id (List.mem_flatMap.mpr ⟨c, hc, hm⟩))
    have := List.sizeOf_lt_of_mem hc
    exact c.internalNodeAt_eq_none_of_not_mem hnot_c
termination_by sizeOf t

theorem list_findSome?_eq_of_unique {α β : Type*} (l : List α) (f : α → Option β) (j : ℕ)
    (hj : j < l.length) (hother : ∀ (i : ℕ) (hi : i < l.length), i ≠ j → f (l[i]'hi) = none) :
    l.findSome? f = f (l[j]'hj) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
    cases j with
    | zero =>
      simp only [List.findSome?_cons, List.getElem_cons_zero]
      cases hfa : f a with
      | some b => rfl
      | none =>
        rw [List.findSome?_eq_none_iff]
        intro x hx
        rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
        exact hother (k + 1) (by simp; omega) (by omega)
    | succ j' =>
      have ha : f a = none := hother 0 (by simp) (by omega)
      simp only [List.findSome?_cons, ha, List.getElem_cons_succ]
      exact ih j' (by simp at hj; omega) fun i hi hne ↦
        hother (i + 1) (by simp; omega) (by omega)

theorem BTree.internalNodeAt_node_child {nid : ℕ} {seps : List ℝ} {cs : List BTree}
    (hnodup : (BTree.node nid seps cs).idList.Nodup) {j : ℕ} (hj : j < cs.length)
    {lid : ℕ} (hmem : lid ∈ (cs[j]'hj).idList) :
    (BTree.node nid seps cs).internalNodeAt lid = (cs[j]'hj).internalNodeAt lid := by
  rw [BTree.internalNodeAt]
  simp only [BTree.idList, List.nodup_cons, List.mem_flatMap] at hnodup
  have hne : nid ≠ lid := fun heq ↦ hnodup.1 ⟨cs[j]'hj, List.getElem_mem hj, heq ▸ hmem⟩
  rw [ite_eq_right hne]
  have hdisj : ∀ (i : ℕ) (hi : i < cs.length), i ≠ j → lid ∉ (cs[i]'hi).idList := by
    intro i hi hij hmemi
    have hpw := List.nodup_flatMap.mp hnodup.2
    have hpw2 := List.pairwise_iff_getElem.mp hpw.2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpw2 i j hi hj hlt hmemi hmem
    · exact hpw2 j i hj hi hgt hmem hmemi
  have hj' : j < cs.attach.length := by simpa using hj
  have hres := list_findSome?_eq_of_unique cs.attach (fun x ↦ x.1.internalNodeAt lid) j hj'
    (fun i hi hij ↦ by
      have hi' : i < cs.length := by simpa using hi
      have hget : (cs.attach[i]'hi).1 = cs[i]'hi' := by simp
      rw [hget]
      exact (cs[i]'hi').internalNodeAt_eq_none_of_not_mem (hdisj i hi' hij))
  rw [hres]; simp

/-- Well-formedness of a child/separator list (for any length `cs.length ≥ 1`). -/
@[expose] def ChildrenWF (h' : ℕ) (lo : WithBot ℝ) (hi : WithTop ℝ)
    (seps : List ℝ) (cs : List BTree) : Prop :=
  seps.length + 1 = cs.length ∧
  ∀ (j : ℕ) (hj : j < cs.length),
    (cs[j]'hj).WF h' (childLo lo seps j) (childHi hi seps j)

theorem childrenWF_set {h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {seps : List ℝ} {cs : List BTree} (hwf : ChildrenWF h' lo hi seps cs)
    {j : ℕ} (hj : j < cs.length) {c' : BTree}
    (hc' : c'.WF h' (childLo lo seps j) (childHi hi seps j)) :
    ChildrenWF h' lo hi seps (cs.set j c') := by
  refine ⟨by simp [hwf.1], fun i hi' ↦ ?_⟩
  have hi_cs : i < cs.length := by simpa using hi'
  by_cases hij : i = j
  · subst hij; simpa [List.getElem_set_self] using hc'
  · simpa [List.getElem_set_ne (Ne.symm hij)] using hwf.2 i hi_cs

theorem childrenWF_insertSplit {h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {seps : List ℝ} {cs : List BTree} (hwf : ChildrenWF h' lo hi seps cs)
    {j : ℕ} (hj : j < cs.length) {cL cR : BTree} {sNew : ℝ}
    (hL : cL.WF h' (childLo lo seps j) (sNew : WithTop ℝ))
    (hR : cR.WF h' (sNew : WithBot ℝ) (childHi hi seps j)) :
    ChildrenWF h' lo hi
      (seps.take j ++ sNew :: seps.drop j)
      (cs.take j ++ cL :: cR :: cs.drop (j + 1)) := by
  set seps' := seps.take j ++ sNew :: seps.drop j
  set cs' := cs.take j ++ cL :: cR :: cs.drop (j + 1)
  have hj_le_seps : j ≤ seps.length := by have := hwf.1; omega
  have hseps'_len : seps'.length = seps.length + 1 := by
    simp [seps', Nat.min_eq_left hj_le_seps]; omega
  have hcs'_len : cs'.length = cs.length + 1 := by
    simp [cs', Nat.min_eq_left (le_of_lt hj)]; omega
  have htake_seps : (seps.take j).length = j := List.length_take_of_le hj_le_seps
  have htake_cs : (cs.take j).length = j := List.length_take_of_le (le_of_lt hj)
  have hseps'_get : ∀ (k : ℕ), seps'[k]? =
      if k < j then seps[k]?
      else if k = j then some sNew
      else seps[k - 1]? := by
    intro k
    dsimp only [seps']
    by_cases hkj : k < j
    · rw [ite_eq_left hkj, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hkj]
    · rw [ite_eq_right hkj, List.getElem?_append_right (by omega), htake_seps]
      by_cases heq : k = j
      · subst heq; simp
      · rw [ite_eq_right heq]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0) with ⟨r, hr⟩
        rw [hr, List.getElem?_cons_succ, List.getElem?_drop]
        congr 1; omega
  refine ⟨by have := hwf.1; omega, fun i hi' ↦ ?_⟩
  have hlo_eq : childLo lo seps' i =
      if i ≤ j then childLo lo seps i
      else if i = j + 1 then (sNew : WithBot ℝ)
      else childLo lo seps (i - 1) := by
    cases i with
    | zero => simp [childLo]
    | succ i' =>
      simp only [childLo, hseps'_get i']
      by_cases h1 : i' + 1 ≤ j
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
        by_cases h2 : i' + 1 = j + 1
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
          cases hi'eq : i' with
          | zero => omega
          | succ i'' => simp
  have hhi_eq : childHi hi seps' i =
      if i < j then childHi hi seps i
      else if i = j then (sNew : WithTop ℝ)
      else childHi hi seps (i - 1) := by
    simp only [childHi, hseps'_get i]
    by_cases h1 : i < j
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : i = j
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
  rw [hlo_eq, hhi_eq]
  by_cases hlt : i < j
  · have hget : cs'[i]'hi' = cs[i]'(by omega) := by
      dsimp only [cs']; rw [List.getElem_append_left (by omega), List.getElem_take]
    rw [hget, ite_eq_left (le_of_lt hlt), ite_eq_left hlt]
    exact hwf.2 i (by omega)
  · by_cases heq : i = j
    · subst heq
      have hget : cs'[i]'hi' = cL := by
        simp only [cs', List.getElem_append_right (by omega : (cs.take i).length ≤ i),
          htake_cs, Nat.sub_self, List.getElem_cons_zero]
      rw [hget, ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      exact hL
    · by_cases heq1 : i = j + 1
      · subst heq1
        have hget : cs'[j + 1]'hi' = cR := by
          simp only [cs', List.getElem_append_right (by omega : (cs.take j).length ≤ j + 1),
            htake_cs, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hget, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
          ite_eq_right (by omega), Nat.add_sub_cancel]
        exact hR
      · have hgt : j + 1 < i := by omega
        have hget : cs'[i]'hi' = cs[i - 1]'(by omega) := by
          simp only [cs', List.getElem_append_right (by omega : (cs.take j).length ≤ i), htake_cs]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - j ≠ 0) with ⟨r, hr⟩
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨q, hq⟩
          have hq_eq : q = i - j - 2 := by omega
          have hi2 : q < (cs.drop (j + 1)).length := by simp; omega
          have hdrop : (cs.drop (j + 1))[q]'hi2 = cs[i - 1]'(by omega) := by
            rw [List.getElem_drop]; congr 1; omega
          simpa [hr, hq] using hdrop
        rw [hget, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hwf.2 (i - 1) (by omega)

theorem childrenWF_split6 {h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {seps' : List ℝ} {cs' : List BTree}
    (hwf : ChildrenWF h' lo hi seps' cs') (hlen : cs'.length = 6) :
    ChildrenWF h' lo (seps'.getD 2 0 : WithTop ℝ) (seps'.take 2) (cs'.take 3) ∧
    ChildrenWF h' (seps'.getD 2 0 : WithBot ℝ) hi (seps'.drop 3) (cs'.drop 3) := by
  have hslen : seps'.length = 5 := by have := hwf.1; omega
  have hmid : seps'.getD 2 0 = seps'[2]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 2 < seps'.length)]
  rw [hmid]
  constructor
  · refine ⟨by simp [hslen, hlen], fun i hi' ↦ ?_⟩
    have hi3 : i < 3 := by simp [hlen] at hi'; omega
    have hget : (cs'.take 3)[i]'hi' = cs'[i]'(by omega) := List.getElem_take
    rw [hget]
    have hlo_eq : childLo lo (seps'.take 2) i = childLo lo seps' i := by
      cases i with
      | zero => rfl
      | succ i' => simp [childLo, List.getElem?_take_of_lt (by omega : i' < 2)]
    have hhi_eq : childHi (seps'[2]'(by omega) : WithTop ℝ) (seps'.take 2) i =
        childHi hi seps' i := by
      by_cases hi2 : i < 2
      · simp [childHi, List.getElem?_take_of_lt hi2,
          List.getElem?_eq_getElem (by omega : i < seps'.length)]
      · have hi_eq : i = 2 := by omega
        subst hi_eq
        simp [childHi, List.getElem?_eq_getElem (by omega : 2 < seps'.length)]
    rw [hlo_eq, hhi_eq]
    exact hwf.2 i (by omega)
  · refine ⟨by simp [hslen, hlen], fun i hi' ↦ ?_⟩
    have hi3 : i < 3 := by simp [hlen] at hi'; omega
    have hget : (cs'.drop 3)[i]'hi' = cs'[3 + i]'(by omega) := List.getElem_drop
    rw [hget]
    have hlo_eq : childLo (seps'[2]'(by omega) : WithBot ℝ) (seps'.drop 3) i =
        childLo lo seps' (3 + i) := by
      cases i with
      | zero =>
        simp [childLo, List.getElem?_eq_getElem (by omega : 2 < seps'.length)]
      | succ i' =>
        have heq : 3 + (i' + 1) = (3 + i') + 1 := by omega
        rw [heq]
        simp [childLo, List.getElem?_drop,
          List.getElem?_eq_getElem (by omega : 3 + i' < seps'.length)]
    have hhi_eq : childHi hi (seps'.drop 3) i = childHi hi seps' (3 + i) := by
      simp [childHi, List.getElem?_drop]
    rw [hlo_eq, hhi_eq]
    exact hwf.2 (3 + i) (by omega)

/-- Auxiliary helper: `cs.map f` sum after replacing `cs[j]` with `c'`. -/
theorem sum_map_set {α : Type*} (l : List α) (f : α → ℕ) (j : ℕ) (hj : j < l.length)
    (a : α) :
    ((l.set j a).map f).sum + f (l[j]'hj) = (l.map f).sum + f a := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp; omega
    | succ j' =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have h := ih j' (by simp at hj; omega)
      omega

/-- Auxiliary helper: `cs.map f` sum after replacing `cs[j]` with `cL :: cR`. -/
theorem sum_map_insertSplit {α : Type*} (l : List α) (f : α → ℕ) (j : ℕ)
    (hj : j < l.length) (a b : α) :
    ((l.take j ++ a :: b :: l.drop (j + 1)).map f).sum + f (l[j]'hj) =
      (l.map f).sum + f a + f b := by
  have hsplit : l = l.take j ++ l[j]'hj :: l.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  have h1 := congrArg (fun x ↦ (x.map f).sum) hsplit
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1 ⊢
  omega

/-- Auxiliary helper: `Nodup` preservation when replacing `cs[j]` with a fresh-ID `c'`. -/
theorem idList_nodup_set {nid : ℕ} {seps : List ℝ} {cs : List BTree} {bound bound' : ℕ}
    (hids : (BTree.node nid seps cs).IdsWF bound) (hbb : bound ≤ bound')
    {j : ℕ} (hj : j < cs.length) {c' : BTree}
    (hc'_ids : c'.IdsWF bound')
    (hc'_sub : ∀ lid ∈ c'.idList, lid ∈ (cs[j]'hj).idList ∨ bound ≤ lid) :
    (BTree.node nid seps (cs.set j c')).IdsWF bound' ∧
    (∀ lid ∈ (BTree.node nid seps (cs.set j c')).idList,
      lid ∈ (BTree.node nid seps cs).idList ∨ bound ≤ lid) := by
  have hsub : ∀ lid ∈ (BTree.node nid seps (cs.set j c')).idList,
      lid ∈ (BTree.node nid seps cs).idList ∨ bound ≤ lid := by
    intro lid hmem
    simp only [BTree.idList, List.mem_cons, List.mem_flatMap] at hmem ⊢
    rcases hmem with rfl | ⟨x, hx, hlid⟩
    · exact Or.inl (Or.inl rfl)
    · rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      have hi_cs : i < cs.length := by simpa using hi
      by_cases hij : i = j
      · subst hij
        rw [List.getElem_set_self] at hlid
        rcases hc'_sub lid hlid with h1 | h2
        · exact Or.inl (Or.inr ⟨cs[i]'hi_cs, List.getElem_mem hi_cs, h1⟩)
        · exact Or.inr h2
      · rw [List.getElem_set_ne (Ne.symm hij)] at hlid
        exact Or.inl (Or.inr ⟨cs[i]'hi_cs, List.getElem_mem hi_cs, hlid⟩)
  refine ⟨⟨?_, ?_⟩, hsub⟩
  · rcases hids with ⟨hnodup, hlt⟩
    simp only [BTree.idList, List.nodup_cons, List.mem_flatMap] at hnodup ⊢
    have hpw := List.nodup_flatMap.mp hnodup.2
    have hid_lt : nid < bound := hlt nid (by simp)
    constructor
    · rintro ⟨x, hx, hidx⟩
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      have hi_cs : i < cs.length := by simpa using hi
      by_cases hij : i = j
      · subst hij
        rw [List.getElem_set_self] at hidx
        rcases hc'_sub nid hidx with h1 | h2
        · exact hnodup.1 ⟨cs[i]'hi_cs, List.getElem_mem hi_cs, h1⟩
        · omega
      · rw [List.getElem_set_ne (Ne.symm hij)] at hidx
        exact hnodup.1 ⟨cs[i]'hi_cs, List.getElem_mem hi_cs, hidx⟩
    · rw [List.nodup_flatMap]
      constructor
      · intro x hx
        rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        have hi_cs : i < cs.length := by simpa using hi
        by_cases hij : i = j
        · subst hij; rw [List.getElem_set_self]; exact hc'_ids.1
        · rw [List.getElem_set_ne (Ne.symm hij)]; exact hpw.1 _ (List.getElem_mem hi_cs)
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab lid ha_mem hb_mem
        have ha_cs : a < cs.length := by simpa using ha
        have hb_cs : b < cs.length := by simpa using hb
        have hpw2 := List.pairwise_iff_getElem.mp hpw.2
        by_cases haj : a = j
        · subst haj
          rw [List.getElem_set_self] at ha_mem
          rw [List.getElem_set_ne (by omega : a ≠ b)] at hb_mem
          rcases hc'_sub lid ha_mem with h1 | h2
          · exact hpw2 a b ha_cs hb_cs hab h1 hb_mem
          · have := hlt lid <| (BTree.idList_node ..).symm ▸ List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨_, List.getElem_mem hb_cs, hb_mem⟩)
            omega
        · by_cases hbj : b = j
          · subst hbj
            rw [List.getElem_set_ne (by omega : b ≠ a)] at ha_mem
            rw [List.getElem_set_self] at hb_mem
            rcases hc'_sub lid hb_mem with h1 | h2
            · exact hpw2 a b ha_cs hb_cs hab ha_mem h1
            · have := hlt lid <| (BTree.idList_node ..).symm ▸ List.mem_cons_of_mem _
                (List.mem_flatMap.mpr ⟨_, List.getElem_mem ha_cs, ha_mem⟩)
              omega
          · rw [List.getElem_set_ne (Ne.symm haj)] at ha_mem
            rw [List.getElem_set_ne (Ne.symm hbj)] at hb_mem
            exact hpw2 a b ha_cs hb_cs hab ha_mem hb_mem
  · intro lid hmem
    simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap] at hmem
    rcases hmem with rfl | ⟨x, hx, hlid⟩
    · exact lt_of_lt_of_le (hids.2 lid (by simp)) hbb
    · rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      have hi_cs : i < cs.length := by simpa using hi
      by_cases hij : i = j
      · subst hij; rw [List.getElem_set_self] at hlid; exact hc'_ids.2 lid hlid
      · rw [List.getElem_set_ne (Ne.symm hij)] at hlid
        exact lt_of_lt_of_le (hids.2 lid <| (BTree.idList_node ..).symm ▸ List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi_cs, hlid⟩)) hbb

/-- Auxiliary helper: `Nodup` for flatMap of `cs' = cs.take j ++ cL :: cR :: cs.drop (j + 1)`. -/
theorem flatMap_idList_nodup_split {nid : ℕ} {seps : List ℝ} {cs : List BTree}
    {bound bound' : ℕ} (hids : (BTree.node nid seps cs).IdsWF bound) (hbb : bound ≤ bound')
    {j : ℕ} (hj : j < cs.length) {cL cR : BTree}
    (hL_ids : cL.IdsWF bound') (hR_ids : cR.IdsWF bound')
    (hLR_disj : List.Disjoint cL.idList cR.idList)
    (hLR_sub : ∀ lid, lid ∈ cL.idList ∨ lid ∈ cR.idList →
      lid ∈ (cs[j]'hj).idList ∨ bound ≤ lid) :
    let cs' := cs.take j ++ cL :: cR :: cs.drop (j + 1)
    (nid :: cs'.flatMap BTree.idList).Nodup ∧
    (∀ lid ∈ nid :: cs'.flatMap BTree.idList, lid < bound') ∧
    (∀ lid ∈ nid :: cs'.flatMap BTree.idList,
      lid ∈ (BTree.node nid seps cs).idList ∨ bound ≤ lid) := by
  intro cs'
  rcases hids with ⟨hnodup, hlt⟩
  have hnodup' := hnodup
  simp only [BTree.idList, List.nodup_cons, List.mem_flatMap] at hnodup'
  have hsplit : cs = cs.take j ++ cs[j]'hj :: cs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j cs, List.drop_eq_getElem_cons hj]
  have hfm_old : cs.flatMap BTree.idList =
      (cs.take j).flatMap BTree.idList ++
        ((cs[j]'hj).idList ++ (cs.drop (j + 1)).flatMap BTree.idList) := by
    have h1 := congrArg (List.flatMap BTree.idList) hsplit
    simp only [List.flatMap_append, List.flatMap_cons] at h1
    exact h1
  have hfm_new : cs'.flatMap BTree.idList =
      (cs.take j).flatMap BTree.idList ++
        (cL.idList ++ cR.idList ++ (cs.drop (j + 1)).flatMap BTree.idList) := by
    simp [cs', List.append_assoc]
  have hnodup_old := hnodup'.2
  rw [hfm_old, List.nodup_append, List.nodup_append] at hnodup_old
  rcases hnodup_old with ⟨hn_pre, ⟨hn_j, hn_post, hdisj_j_post⟩, hdisj_pre⟩
  have hmem_pre_lt : ∀ lid ∈ (cs.take j).flatMap BTree.idList, lid < bound := fun lid hl ↦
    hlt lid (by
      simp only [BTree.idList, List.mem_cons]
      right; rw [hfm_old]; exact List.mem_append_left _ hl)
  have hmem_post_lt : ∀ lid ∈ (cs.drop (j + 1)).flatMap BTree.idList, lid < bound := fun lid hl ↦
    hlt lid (by
      simp only [BTree.idList, List.mem_cons]
      right; rw [hfm_old]; exact List.mem_append_right _ (List.mem_append_right _ hl))
  have hid_lt : nid < bound := hlt nid (by simp)
  have hsub : ∀ lid ∈ nid :: cs'.flatMap BTree.idList,
      lid ∈ (BTree.node nid seps cs).idList ∨ bound ≤ lid := by
    intro lid hmem
    simp only [List.mem_cons, hfm_new, List.mem_append] at hmem
    rcases hmem with rfl | hpre | hLR | hpost
    · exact Or.inl (by simp)
    · exact Or.inl (by simp [hfm_old, hpre])
    · rcases hLR_sub lid hLR with h1 | h2
      · exact Or.inl (by simp [hfm_old, h1])
      · exact Or.inr h2
    · exact Or.inl (by simp [hfm_old, hpost])
  refine ⟨?_, ?_, hsub⟩
  · rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · rw [hfm_new] at hmem; simp only [List.mem_append] at hmem
      rcases hmem with hpre | hLR | hpost
      · exact hnodup'.1 (by rw [← List.mem_flatMap, hfm_old]; exact List.mem_append_left _ hpre)
      · rcases hLR_sub nid hLR with h1 | h2
        · exact hnodup'.1 ⟨cs[j]'hj, List.getElem_mem hj, h1⟩
        · omega
      · exact hnodup'.1 (by
          rw [← List.mem_flatMap, hfm_old]
          exact List.mem_append_right _ (List.mem_append_right _ hpost))
    · rw [hfm_new, List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨hn_pre, ⟨⟨hL_ids.1, hR_ids.1, fun a ha b hb heq ↦ hLR_disj ha (heq ▸ hb)⟩,
        hn_post, fun a ha b hb heq ↦ ?_⟩, fun a ha b hb heq ↦ ?_⟩
      · subst heq
        rcases hLR_sub a (List.mem_append.mp ha) with h1 | h2
        · exact hdisj_j_post a h1 a hb rfl
        · have := hmem_post_lt a hb; omega
      · subst heq; simp only [List.mem_append] at hb
        rcases hb with hLR | hpost
        · rcases hLR_sub a hLR with h1 | h2
          · exact hdisj_pre a ha a (List.mem_append_left _ h1) rfl
          · have := hmem_pre_lt a ha; omega
        · exact hdisj_pre a ha a (List.mem_append_right _ hpost) rfl
  · intro lid hmem
    simp only [List.mem_cons, hfm_new, List.mem_append] at hmem
    rcases hmem with rfl | hpre | (hL | hR) | hpost
    · exact lt_of_lt_of_le hid_lt hbb
    · exact lt_of_lt_of_le (hmem_pre_lt lid hpre) hbb
    · exact hL_ids.2 lid hL
    · exact hR_ids.2 lid hR
    · exact lt_of_lt_of_le (hmem_post_lt lid hpost) hbb

end Papers.arxiv_2502_17600
