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

public import Papers.arxiv_2502_17600.SplitTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of Linear-Size Well-Separated Pair Decompositions (`arXiv:2502.17600`)

This module runs the recursive pair-generation procedure `findPairs` on the fair split tree of
`Papers.arxiv_2502_17600.SplitTree` and proves that every finite point set `S ⊆ ℝ^d` (`d ≥ 1`)
and separation ratio `s > 0` admits a `WSPD S s` of size at most `wspdPackingConst d s * |S|`
(in particular `O_d(s^d * |S|)` for `s > 1`).

## Main definitions

- `wspdPackingConst`: explicit constant `(2 * ⌈2 * (s + 3) * √d + 1⌉ + 1)^d + 1`.

## Main results

- `exists_wspd_card_le`: every finite `S ⊆ ℝ^d` (`d ≥ 1`) and `s > 0` admits a `WSPD S s`
  with at most `wspdPackingConst d s * S.card` pairs.
- `wspdPackingConst_le_mul_pow`: for `s ≥ 1`, `wspdPackingConst d s ≤ C_d * s^d`.
-/

public section

namespace Papers.arxiv_2502_17600

/-- Separation test used by `findPairs`: bounding-box balls of equal radius
`(√d / 2) * max(L(u), L(v))` have centers at distance at least `(s + 2) * ρ`. -/
@[expose] noncomputable def isPairSeparated {d : ℕ} (hd : 0 < d) (s : ℝ)
    (u v : SplitTree d) : Prop :=
  ∃ (hu : u.pts.Nonempty) (hv : v.pts.Nonempty),
    (s + 2) * ((Real.sqrt d / 2) * max (bboxMaxSide hd u.pts hu) (bboxMaxSide hd v.pts hv)) ≤
      dist (bboxCenter u.pts hu) (bboxCenter v.pts hv)

private theorem isPairSeparated_isWellSeparated {d : ℕ} (hd : 0 < d) {s : ℝ}
    {u v : SplitTree d} (hsep : isPairSeparated hd s u v) :
    IsWellSeparated s u.pts v.pts := by
  rcases hsep with ⟨hu, hv, hdist⟩
  set ρ : ℝ := (Real.sqrt d / 2) * max (bboxMaxSide hd u.pts hu) (bboxMaxSide hd v.pts hv)
  refine ⟨bboxCenter u.pts hu, bboxCenter v.pts hv, ρ, ?_, ?_, ?_, hdist⟩
  · have := bboxMaxSide_nonneg hd hu
    have := le_max_left (bboxMaxSide hd u.pts hu) (bboxMaxSide hd v.pts hv)
    positivity
  · intro p hp
    calc dist p (bboxCenter u.pts hu)
        ≤ (Real.sqrt d / 2) * bboxMaxSide hd u.pts hu := dist_bboxCenter_le hd hu hp
      _ ≤ ρ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · intro q hq
    calc dist q (bboxCenter v.pts hv)
        ≤ (Real.sqrt d / 2) * bboxMaxSide hd v.pts hv := dist_bboxCenter_le hd hv hq
      _ ≤ ρ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

theorem isPairSeparated_of_leaves {d : ℕ} (hd : 0 < d) {s : ℝ}
    {p q : Point d} {Bu Bv : OuterBox d} :
    isPairSeparated hd s (.leaf p Bu) (.leaf q Bv) := by
  refine ⟨Finset.singleton_nonempty p, Finset.singleton_nonempty q, ?_⟩
  simp only [SplitTree.pts_leaf]
  rw [bboxMaxSide_singleton, bboxMaxSide_singleton, max_self, mul_zero, mul_zero]
  exact dist_nonneg

/-- Recursive pair-generation procedure `FindPairs(u, v)` on two disjoint subtrees `u, v`. -/
noncomputable def findPairs {d : ℕ} (hd : 0 < d) (s : ℝ)
    (u v : SplitTree d) : List (Finset (Point d) × Finset (Point d)) := by
  classical
  exact if isPairSeparated hd s u v then
    [(u.pts, v.pts)]
  else if u.maxSide hd ≥ v.maxSide hd then
    match u with
    | .leaf _ _ => [(u.pts, v.pts)]
    | .node _ _ ul ur => findPairs hd s ul v ++ findPairs hd s ur v
  else
    match v with
    | .leaf _ _ => [(u.pts, v.pts)]
    | .node _ _ vl vr => findPairs hd s u vl ++ findPairs hd s u vr
termination_by u.nodeCount + v.nodeCount
decreasing_by all_goals (simp only [SplitTree.nodeCount_node]; omega)

theorem findPairs_of_sep {d : ℕ} (hd : 0 < d) {s : ℝ} {u v : SplitTree d}
    (hsep : isPairSeparated hd s u v) :
    findPairs hd s u v = [(u.pts, v.pts)] := by
  unfold findPairs
  simp [hsep]

theorem findPairs_of_split_left {d : ℕ} (hd : 0 < d) {s : ℝ}
    {P : Finset (Point d)} {B : OuterBox d} {ul ur v : SplitTree d}
    (hsep : ¬ isPairSeparated hd s (.node P B ul ur) v)
    (hcmp : (SplitTree.node P B ul ur).maxSide hd ≥ v.maxSide hd) :
    findPairs hd s (.node P B ul ur) v = findPairs hd s ul v ++ findPairs hd s ur v := by
  conv_lhs => unfold findPairs
  simp [hsep, hcmp]

theorem findPairs_of_split_right {d : ℕ} (hd : 0 < d) {s : ℝ}
    {u : SplitTree d} {P : Finset (Point d)} {B : OuterBox d} {vl vr : SplitTree d}
    (hsep : ¬ isPairSeparated hd s u (.node P B vl vr))
    (hcmp : ¬ u.maxSide hd ≥ (SplitTree.node P B vl vr).maxSide hd) :
    findPairs hd s u (.node P B vl vr) = findPairs hd s u vl ++ findPairs hd s u vr := by
  conv_lhs => unfold findPairs
  simp [hsep, hcmp]

/-- Record every split event `(w, other)` performed during `findPairs hd s u v` where `w` is
the internal node being split and `other` is its partner subtree. -/
private noncomputable def splitCalls {d : ℕ} (hd : 0 < d) (s : ℝ)
    (u v : SplitTree d) : List (SplitTree d × SplitTree d) := by
  classical
  exact if isPairSeparated hd s u v then
    []
  else if u.maxSide hd ≥ v.maxSide hd then
    match u with
    | .leaf _ _ => []
    | .node P B ul ur =>
      (.node P B ul ur, v) :: (splitCalls hd s ul v ++ splitCalls hd s ur v)
  else
    match v with
    | .leaf _ _ => []
    | .node P B vl vr =>
      (.node P B vl vr, u) :: (splitCalls hd s u vl ++ splitCalls hd s u vr)
termination_by u.nodeCount + v.nodeCount
decreasing_by all_goals (simp only [SplitTree.nodeCount_node]; omega)

private theorem splitCalls_of_sep {d : ℕ} (hd : 0 < d) {s : ℝ} {u v : SplitTree d}
    (hsep : isPairSeparated hd s u v) :
    splitCalls hd s u v = [] := by
  unfold splitCalls
  simp [hsep]

private theorem splitCalls_of_leaf_left {d : ℕ} (hd : 0 < d) {s : ℝ}
    {p : Point d} {Bu : OuterBox d} {v : SplitTree d}
    (hcmp : (SplitTree.leaf p Bu).maxSide hd ≥ v.maxSide hd) :
    splitCalls hd s (.leaf p Bu) v = [] := by
  unfold splitCalls
  split_ifs <;> rfl

private theorem splitCalls_of_leaf_right {d : ℕ} (hd : 0 < d) {s : ℝ}
    {u : SplitTree d} {q : Point d} {Bv : OuterBox d}
    (hcmp : ¬ u.maxSide hd ≥ (SplitTree.leaf q Bv).maxSide hd) :
    splitCalls hd s u (.leaf q Bv) = [] := by
  unfold splitCalls
  split_ifs <;> rfl

private theorem splitCalls_of_split_left {d : ℕ} (hd : 0 < d) {s : ℝ}
    {P : Finset (Point d)} {B : OuterBox d} {ul ur v : SplitTree d}
    (hsep : ¬ isPairSeparated hd s (.node P B ul ur) v)
    (hcmp : (SplitTree.node P B ul ur).maxSide hd ≥ v.maxSide hd) :
    splitCalls hd s (.node P B ul ur) v =
      (.node P B ul ur, v) :: (splitCalls hd s ul v ++ splitCalls hd s ur v) := by
  conv_lhs => unfold splitCalls
  simp [hsep, hcmp]

private theorem splitCalls_of_split_right {d : ℕ} (hd : 0 < d) {s : ℝ}
    {u : SplitTree d} {P : Finset (Point d)} {B : OuterBox d} {vl vr : SplitTree d}
    (hsep : ¬ isPairSeparated hd s u (.node P B vl vr))
    (hcmp : ¬ u.maxSide hd ≥ (SplitTree.node P B vl vr).maxSide hd) :
    splitCalls hd s u (.node P B vl vr) =
      (.node P B vl vr, u) :: (splitCalls hd s u vl ++ splitCalls hd s u vr) := by
  conv_lhs => unfold splitCalls
  simp [hsep, hcmp]

private theorem existsUnique_fin_append_left {α : Type*} {L₁ L₂ : List α} (P : α → Prop)
    (h1 : ∃! i : Fin L₁.length, P (L₁.get i)) (h2 : ∀ a ∈ L₂, ¬ P a) :
    ∃! i : Fin (L₁ ++ L₂).length, P ((L₁ ++ L₂).get i) := by
  obtain ⟨i, hi, huniq⟩ := h1
  refine ⟨⟨i.val, by simp; omega⟩, ?_, ?_⟩
  · simpa [List.get_eq_getElem, List.getElem_append_left i.isLt] using hi
  · intro j hj
    rw [List.get_eq_getElem] at hj
    by_cases hlt : j.val < L₁.length
    · rw [List.getElem_append_left hlt] at hj
      have heq : j.val = i.val := congrArg Fin.val (huniq ⟨j.val, hlt⟩ hj)
      exact Fin.ext heq
    · exfalso
      have hge : L₁.length ≤ j.val := Nat.not_lt.mp hlt
      have hr : j.val - L₁.length < L₂.length := by
        have := j.isLt; simp only [List.length_append] at this; omega
      rw [List.getElem_append_right hge] at hj
      exact h2 _ (List.getElem_mem hr) hj

private theorem existsUnique_fin_append_right {α : Type*} {L₁ L₂ : List α} (P : α → Prop)
    (h1 : ∀ a ∈ L₁, ¬ P a) (h2 : ∃! i : Fin L₂.length, P (L₂.get i)) :
    ∃! i : Fin (L₁ ++ L₂).length, P ((L₁ ++ L₂).get i) := by
  obtain ⟨i, hi, huniq⟩ := h2
  refine ⟨⟨L₁.length + i.val, by simp⟩, ?_, ?_⟩
  · simpa [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)] using hi
  · intro j hj
    rw [List.get_eq_getElem] at hj
    by_cases hlt : j.val < L₁.length
    · exfalso
      rw [List.getElem_append_left hlt] at hj
      exact h1 _ (List.getElem_mem hlt) hj
    · have hge : L₁.length ≤ j.val := Nat.not_lt.mp hlt
      have hr : j.val - L₁.length < L₂.length := by
        have := j.isLt; simp only [List.length_append] at this; omega
      rw [List.getElem_append_right hge] at hj
      have heq : j.val - L₁.length = i.val := congrArg Fin.val (huniq ⟨j.val - L₁.length, hr⟩ hj)
      exact Fin.ext (by dsimp; omega)

/-- The set of point subsets of all internal nodes of `t`. -/
private noncomputable def internalNodeSets {d : ℕ} : SplitTree d → Finset (Finset (Point d))
  | .leaf _ _ => ∅
  | .node P _ l r => insert P (internalNodeSets l ∪ internalNodeSets r)

private theorem card_internalNodeSets_le {d : ℕ} (t : SplitTree d) :
    (internalNodeSets t).card ≤ t.internalCount := by
  classical
  induction t with
  | leaf _ _ => simp [internalNodeSets]
  | node P _ l r ihl ihr =>
    simp only [internalNodeSets, SplitTree.internalCount_node]
    calc
      (insert P (internalNodeSets l ∪ internalNodeSets r)).card
        ≤ (internalNodeSets l ∪ internalNodeSets r).card + 1 := Finset.card_insert_le _ _
      _ ≤ (internalNodeSets l).card + (internalNodeSets r).card + 1 := by
          linarith [Finset.card_union_le (internalNodeSets l) (internalNodeSets r)]
      _ ≤ 1 + l.internalCount + r.internalCount := by omega

private theorem splitCalls_fst_mem_internalNodeSets {d : ℕ} (hd : 0 < d) (s : ℝ)
    (u v : SplitTree d) :
    ∀ wo ∈ splitCalls hd s u v, wo.1.pts ∈ internalNodeSets u ∪ internalNodeSets v := by
  classical
  induction hN : u.nodeCount + v.nodeCount using Nat.strong_induction_on generalizing u v with
  | ind N ih =>
    intro wo hwo
    unfold splitCalls at hwo
    by_cases hsep : isPairSeparated hd s u v
    · rw [ite_eq_left hsep] at hwo; simp at hwo
    · rw [ite_eq_right hsep] at hwo
      by_cases hcmp : u.maxSide hd ≥ v.maxSide hd
      · rw [ite_eq_left hcmp] at hwo
        cases u with
        | leaf _ _ => simp at hwo
        | node P B ul ur =>
          rcases List.mem_cons.mp hwo with rfl | hrest
          · simp [internalNodeSets]
          · rcases List.mem_append.mp hrest with hl | hr
            · have hm := ih (ul.nodeCount + v.nodeCount)
                (by simp only [SplitTree.nodeCount_node] at hN; omega) ul v rfl wo hl
              simp only [internalNodeSets, Finset.mem_union, Finset.mem_insert] at hm ⊢
              rcases hm with h1 | h2
              · exact Or.inl (Or.inr (Or.inl h1))
              · exact Or.inr h2
            · have hm := ih (ur.nodeCount + v.nodeCount)
                (by simp only [SplitTree.nodeCount_node] at hN; omega) ur v rfl wo hr
              simp only [internalNodeSets, Finset.mem_union, Finset.mem_insert] at hm ⊢
              rcases hm with h1 | h2
              · exact Or.inl (Or.inr (Or.inr h1))
              · exact Or.inr h2
      · rw [ite_eq_right hcmp] at hwo
        cases v with
        | leaf _ _ => simp at hwo
        | node P B vl vr =>
          rcases List.mem_cons.mp hwo with rfl | hrest
          · simp [internalNodeSets]
          · rcases List.mem_append.mp hrest with hl | hr
            · have hm := ih (u.nodeCount + vl.nodeCount)
                (by simp only [SplitTree.nodeCount_node] at hN; omega) u vl rfl wo hl
              simp only [internalNodeSets, Finset.mem_union, Finset.mem_insert] at hm ⊢
              rcases hm with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inr (Or.inl h2))
            · have hm := ih (u.nodeCount + vr.nodeCount)
                (by simp only [SplitTree.nodeCount_node] at hN; omega) u vr rfl wo hr
              simp only [internalNodeSets, Finset.mem_union, Finset.mem_insert] at hm ⊢
              rcases hm with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inr (Or.inr h2))

private theorem findPairs_length_eq {d : ℕ} (hd : 0 < d) (s : ℝ) (u v : SplitTree d) :
    (findPairs hd s u v).length = (splitCalls hd s u v).length + 1 := by
  classical
  induction hN : u.nodeCount + v.nodeCount using Nat.strong_induction_on generalizing u v with
  | ind N ih =>
    unfold findPairs splitCalls
    by_cases hsep : isPairSeparated hd s u v
    · simp [hsep]
    · rw [ite_eq_right hsep, ite_eq_right hsep]
      by_cases hcmp : u.maxSide hd ≥ v.maxSide hd
      · rw [ite_eq_left hcmp, ite_eq_left hcmp]
        cases u with
        | leaf _ _ => simp
        | node P B ul ur =>
          simp only [List.length_append, List.length_cons]
          have h1 := ih (ul.nodeCount + v.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) ul v rfl
          have h2 := ih (ur.nodeCount + v.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) ur v rfl
          omega
      · rw [ite_eq_right hcmp, ite_eq_right hcmp]
        cases v with
        | leaf _ _ => simp
        | node P B vl vr =>
          simp only [List.length_append, List.length_cons]
          have h1 := ih (u.nodeCount + vl.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) u vl rfl
          have h2 := ih (u.nodeCount + vr.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) u vr rfl
          omega

theorem findPairs_length_pos {d : ℕ} (hd : 0 < d) (s : ℝ) (u v : SplitTree d) :
    1 ≤ (findPairs hd s u v).length := by
  rw [findPairs_length_eq hd s u v]
  omega

private theorem findPairs_spec {d : ℕ} (hd : 0 < d) (s : ℝ) (u v : SplitTree d)
    (hu : u.WF hd) (hv : v.WF hd) (hdisj : Disjoint u.pts v.pts) :
    (∀ ab ∈ findPairs hd s u v, ab.1 ⊆ u.pts ∧ ab.2 ⊆ v.pts ∧ IsWellSeparated s ab.1 ab.2) ∧
    (∀ p ∈ u.pts, ∀ q ∈ v.pts,
      ∃! i : Fin (findPairs hd s u v).length,
        p ∈ ((findPairs hd s u v).get i).1 ∧ q ∈ ((findPairs hd s u v).get i).2) := by
  classical
  induction hN : u.nodeCount + v.nodeCount using Nat.strong_induction_on generalizing u v with
  | ind N ih =>
    by_cases hsep : isPairSeparated hd s u v
    · rw [findPairs_of_sep hd hsep]
      refine ⟨?_, ?_⟩
      · intro ab hab
        rw [List.mem_singleton] at hab
        subst hab
        exact ⟨Finset.Subset.refl _, Finset.Subset.refl _,
          isPairSeparated_isWellSeparated hd hsep⟩
      · intro p hp q hq
        refine ⟨⟨0, by simp⟩, ⟨hp, hq⟩, fun i _ ↦ Fin.ext ?_⟩
        have := i.isLt
        simp only [List.length_singleton] at this
        dsimp
        omega
    · by_cases hcmp : u.maxSide hd ≥ v.maxSide hd
      · cases u with
        | leaf p Bu =>
          exfalso
          have hu0 : (SplitTree.leaf p Bu).maxSide hd = 0 := SplitTree.maxSide_leaf hd p Bu
          cases v with
          | leaf q Bv => exact hsep (isPairSeparated_of_leaves hd)
          | node P B vl vr =>
            have hvpos := SplitTree.maxSide_pos_of_node hv
            linarith
        | node P B ul ur =>
          rw [findPairs_of_split_left hd hsep hcmp]
          rcases hu with ⟨_, _, hunion, hdisj_lr, _, _, _, _, _, _, hwul, hwur⟩
          have hdisj_l : Disjoint ul.pts v.pts :=
            hdisj.mono_left (hunion ▸ Finset.subset_union_left)
          have hdisj_r : Disjoint ur.pts v.pts :=
            hdisj.mono_left (hunion ▸ Finset.subset_union_right)
          obtain ⟨hl_sub, hl_cov⟩ := ih (ul.nodeCount + v.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) ul v hwul hv hdisj_l rfl
          obtain ⟨hr_sub, hr_cov⟩ := ih (ur.nodeCount + v.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) ur v hwur hv hdisj_r rfl
          refine ⟨?_, ?_⟩
          · intro ab hab
            rcases List.mem_append.mp hab with hl | hr
            · obtain ⟨h1, h2, h3⟩ := hl_sub ab hl
              exact ⟨h1.trans (hunion ▸ Finset.subset_union_left), h2, h3⟩
            · obtain ⟨h1, h2, h3⟩ := hr_sub ab hr
              exact ⟨h1.trans (hunion ▸ Finset.subset_union_right), h2, h3⟩
          · intro p hp q hq
            have hpU : p ∈ ul.pts ∪ ur.pts := hunion.symm ▸ hp
            rcases Finset.mem_union.mp hpU with hpl | hpr
            · refine existsUnique_fin_append_left
                (fun ab : Finset (Point d) × Finset (Point d) ↦ p ∈ ab.1 ∧ q ∈ ab.2)
                (hl_cov p hpl q hq) fun ab hab hmem ↦ ?_
              exact Finset.disjoint_left.mp hdisj_lr hpl ((hr_sub ab hab).1 hmem.1)
            · refine existsUnique_fin_append_right
                (fun ab : Finset (Point d) × Finset (Point d) ↦ p ∈ ab.1 ∧ q ∈ ab.2)
                (fun ab hab hmem ↦ ?_) (hr_cov p hpr q hq)
              exact Finset.disjoint_right.mp hdisj_lr hpr ((hl_sub ab hab).1 hmem.1)
      · cases v with
        | leaf q Bv =>
          exfalso
          have hv0 : (SplitTree.leaf q Bv).maxSide hd = 0 := SplitTree.maxSide_leaf hd q Bv
          have hu0 : 0 ≤ u.maxSide hd := by
            rw [SplitTree.maxSide_eq hd hu.nonempty]
            exact bboxMaxSide_nonneg hd hu.nonempty
          linarith
        | node P B vl vr =>
          rw [findPairs_of_split_right hd hsep hcmp]
          rcases hv with ⟨_, _, hunion, hdisj_lr, _, _, _, _, _, _, hwvl, hwvr⟩
          have hdisj_l : Disjoint u.pts vl.pts :=
            hdisj.mono_right (hunion ▸ Finset.subset_union_left)
          have hdisj_r : Disjoint u.pts vr.pts :=
            hdisj.mono_right (hunion ▸ Finset.subset_union_right)
          obtain ⟨hl_sub, hl_cov⟩ := ih (u.nodeCount + vl.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) u vl hu hwvl hdisj_l rfl
          obtain ⟨hr_sub, hr_cov⟩ := ih (u.nodeCount + vr.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) u vr hu hwvr hdisj_r rfl
          refine ⟨?_, ?_⟩
          · intro ab hab
            rcases List.mem_append.mp hab with hl | hr
            · obtain ⟨h1, h2, h3⟩ := hl_sub ab hl
              exact ⟨h1, h2.trans (hunion ▸ Finset.subset_union_left), h3⟩
            · obtain ⟨h1, h2, h3⟩ := hr_sub ab hr
              exact ⟨h1, h2.trans (hunion ▸ Finset.subset_union_right), h3⟩
          · intro p hp q hq
            have hqU : q ∈ vl.pts ∪ vr.pts := hunion.symm ▸ hq
            rcases Finset.mem_union.mp hqU with hql | hqr
            · refine existsUnique_fin_append_left
                (fun ab : Finset (Point d) × Finset (Point d) ↦ p ∈ ab.1 ∧ q ∈ ab.2)
                (hl_cov p hp q hql) fun ab hab hmem ↦ ?_
              exact Finset.disjoint_left.mp hdisj_lr hql ((hr_sub ab hab).2.1 hmem.2)
            · refine existsUnique_fin_append_right
                (fun ab : Finset (Point d) × Finset (Point d) ↦ p ∈ ab.1 ∧ q ∈ ab.2)
                (fun ab hab hmem ↦ ?_) (hr_cov p hp q hqr)
              exact Finset.disjoint_right.mp hdisj_lr hqr ((hl_sub ab hab).2.1 hmem.2)

/-- Helper: if `(x, y)` is not `isPairSeparated` and `y.maxSide ≤ x.maxSide`, then `y.outer`
contains a point within `L∞` distance `(s + 3) * √d * x.maxSide` of `bboxCenter x.pts`. -/
private theorem exists_near_of_not_sep {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {x y : SplitTree d} (hxwf : x.WF hd) (hywf : y.WF hd)
    (hnot : ¬ isPairSeparated hd s x y) (hle : y.maxSide hd ≤ x.maxSide hd) :
    ∃ (hx : x.pts.Nonempty) (q : Point d), y.outer.Mem q ∧
      ∀ j : Fin d, |q j - (bboxCenter x.pts hx) j| ≤
        (s + 3) * Real.sqrt d * x.maxSide hd := by
  have hx := hxwf.nonempty
  have hy := hywf.nonempty
  have hlt : dist (bboxCenter x.pts hx) (bboxCenter y.pts hy) <
      (s + 2) * ((Real.sqrt d / 2) *
        max (bboxMaxSide hd x.pts hx) (bboxMaxSide hd y.pts hy)) := by
    by_contra hge
    push Not at hge
    exact hnot ⟨hx, hy, hge⟩
  rw [SplitTree.maxSide_eq hd hx, SplitTree.maxSide_eq hd hy] at hle
  rw [max_eq_left hle] at hlt
  have ⟨q, hq⟩ := hy
  refine ⟨hx, q, hywf.mem_outer hq, fun j ↦ ?_⟩
  have hq_cy : dist q (bboxCenter y.pts hy) ≤ (Real.sqrt d / 2) * bboxMaxSide hd x.pts hx := by
    calc dist q (bboxCenter y.pts hy)
        ≤ (Real.sqrt d / 2) * bboxMaxSide hd y.pts hy := dist_bboxCenter_le hd hy hq
      _ ≤ (Real.sqrt d / 2) * bboxMaxSide hd x.pts hx :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  have hq_cx : dist q (bboxCenter x.pts hx) ≤
      (s + 3) * Real.sqrt d * bboxMaxSide hd x.pts hx := by
    have htri := dist_triangle q (bboxCenter y.pts hy) (bboxCenter x.pts hx)
    rw [dist_comm (bboxCenter y.pts hy) (bboxCenter x.pts hx)] at htri
    have hL0 := bboxMaxSide_nonneg hd hx
    have hsq0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    have hprod0 : 0 ≤ Real.sqrt d * bboxMaxSide hd x.pts hx := mul_nonneg hsq0 hL0
    nlinarith
  have hcoord : |q j - (bboxCenter x.pts hx) j| ≤ dist q (bboxCenter x.pts hx) := by
    rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (abs_nonneg _)]
    apply Real.sqrt_le_sqrt
    calc
      |q j - (bboxCenter x.pts hx) j| ^ 2 = dist (q j) ((bboxCenter x.pts hx) j) ^ 2 := by
        rw [Real.dist_eq]
      _ ≤ ∑ i : Fin d, dist (q i) ((bboxCenter x.pts hx) i) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ dist (q i) ((bboxCenter x.pts hx) i) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [SplitTree.maxSide_eq hd hx]
  linarith

/-- Disjointness of two lists concatenated after a head when elements with equal `fst.pts`
cannot cross branches or match the head. -/
private theorem cons_append_outer_disj {d : ℕ}
    {head : SplitTree d × SplitTree d} {L₁ L₂ : List (SplitTree d × SplitTree d)}
    (hhead : ∀ e ∈ L₁ ++ L₂, e.1.pts ≠ head.1.pts)
    (h1 : ∀ (i₁ i₂ : Fin L₁.length), i₁ ≠ i₂ → (L₁.get i₁).1.pts = (L₁.get i₂).1.pts →
      ∀ p, ¬ ((L₁.get i₁).2.outer.Mem p ∧ (L₁.get i₂).2.outer.Mem p))
    (h2 : ∀ (i₁ i₂ : Fin L₂.length), i₁ ≠ i₂ → (L₂.get i₁).1.pts = (L₂.get i₂).1.pts →
      ∀ p, ¬ ((L₂.get i₁).2.outer.Mem p ∧ (L₂.get i₂).2.outer.Mem p))
    (hcross : ∀ e₁ ∈ L₁, ∀ e₂ ∈ L₂, e₁.1.pts = e₂.1.pts →
      ∀ p, ¬ (e₁.2.outer.Mem p ∧ e₂.2.outer.Mem p)) :
    ∀ (i₁ i₂ : Fin (head :: (L₁ ++ L₂)).length), i₁ ≠ i₂ →
      ((head :: (L₁ ++ L₂)).get i₁).1.pts = ((head :: (L₁ ++ L₂)).get i₂).1.pts →
      ∀ p, ¬ (((head :: (L₁ ++ L₂)).get i₁).2.outer.Mem p ∧
        ((head :: (L₁ ++ L₂)).get i₂).2.outer.Mem p) := by
  intro i₁ i₂ hne hpts p ⟨hm1, hm2⟩
  cases i₁ using Fin.cases with
  | zero =>
    cases i₂ using Fin.cases with
    | zero => exact hne rfl
    | succ j₂ => exact hhead _ (List.get_mem _ j₂) hpts.symm
  | succ j₁ =>
    cases i₂ using Fin.cases with
    | zero => exact hhead _ (List.get_mem _ j₁) hpts
    | succ j₂ =>
      have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg Fin.succ h)
      simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at hpts hm1 hm2
      by_cases h1lt : j₁.val < L₁.length <;> by_cases h2lt : j₂.val < L₁.length
      · simp only [List.getElem_append_left h1lt, List.getElem_append_left h2lt] at hpts hm1 hm2
        exact h1 ⟨j₁.val, h1lt⟩ ⟨j₂.val, h2lt⟩
          (fun h ↦ hjne (Fin.ext (by have := congrArg Fin.val h; exact this))) hpts p ⟨hm1, hm2⟩
      · have h2ge : L₁.length ≤ j₂.val := Nat.not_lt.mp h2lt
        have h2r : j₂.val - L₁.length < L₂.length := by
          have := j₂.isLt; simp only [List.length_append] at this; omega
        simp only [List.getElem_append_left h1lt, List.getElem_append_right h2ge] at hpts hm1 hm2
        exact hcross _ (List.getElem_mem h1lt) _ (List.getElem_mem h2r) hpts p ⟨hm1, hm2⟩
      · have h1ge : L₁.length ≤ j₁.val := Nat.not_lt.mp h1lt
        have h1r : j₁.val - L₁.length < L₂.length := by
          have := j₁.isLt; simp only [List.length_append] at this; omega
        simp only [List.getElem_append_right h1ge, List.getElem_append_left h2lt] at hpts hm1 hm2
        exact hcross _ (List.getElem_mem h2lt) _ (List.getElem_mem h1r) hpts.symm p ⟨hm2, hm1⟩
      · have h1ge : L₁.length ≤ j₁.val := Nat.not_lt.mp h1lt
        have h2ge : L₁.length ≤ j₂.val := Nat.not_lt.mp h2lt
        have h1r : j₁.val - L₁.length < L₂.length := by
          have := j₁.isLt; simp only [List.length_append] at this; omega
        have h2r : j₂.val - L₁.length < L₂.length := by
          have := j₂.isLt; simp only [List.length_append] at this; omega
        simp only [List.getElem_append_right h1ge, List.getElem_append_right h2ge] at hpts hm1 hm2
        exact h2 ⟨_, h1r⟩ ⟨_, h2r⟩
          (fun h ↦ hjne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          hpts p ⟨hm1, hm2⟩

/-- Every split event `(w, other)` in `splitCalls hd s u v` satisfies the geometric packing
preconditions, and any two distinct events with the same `w.pts` have disjoint `other.outer`
boxes. -/
private theorem splitCalls_spec {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (u v : SplitTree d) (hu : u.WF hd) (hv : v.WF hd)
    (hOuterDisj : ∀ p, ¬ (u.outer.Mem p ∧ v.outer.Mem p))
    (hSideU : u.outer.SideGe (max (u.maxSide hd) (v.maxSide hd) / 2))
    (hSideV : v.outer.SideGe (max (u.maxSide hd) (v.maxSide hd) / 2)) :
    (∀ wo ∈ splitCalls hd s u v,
      wo.1.WF hd ∧ wo.2.WF hd ∧
      0 < wo.1.maxSide hd ∧
      ((wo.1.pts ⊆ u.pts ∧ (∀ p, wo.1.outer.Mem p → u.outer.Mem p) ∧
        wo.2.pts ⊆ v.pts ∧ (∀ p, wo.2.outer.Mem p → v.outer.Mem p)) ∨
       (wo.1.pts ⊆ v.pts ∧ (∀ p, wo.1.outer.Mem p → v.outer.Mem p) ∧
        wo.2.pts ⊆ u.pts ∧ (∀ p, wo.2.outer.Mem p → u.outer.Mem p))) ∧
      wo.2.outer.SideGe (wo.1.maxSide hd / 2) ∧
      ∃ (hw : wo.1.pts.Nonempty) (q : Point d),
        wo.2.outer.Mem q ∧
        ∀ j : Fin d, |q j - (bboxCenter wo.1.pts hw) j| ≤
          (s + 3) * Real.sqrt d * wo.1.maxSide hd) ∧
    (∀ (i₁ i₂ : Fin (splitCalls hd s u v).length), i₁ ≠ i₂ →
      ((splitCalls hd s u v).get i₁).1.pts = ((splitCalls hd s u v).get i₂).1.pts →
      ∀ p : Point d, ¬ (((splitCalls hd s u v).get i₁).2.outer.Mem p ∧
        ((splitCalls hd s u v).get i₂).2.outer.Mem p)) := by
  classical
  induction hN : u.nodeCount + v.nodeCount using Nat.strong_induction_on generalizing u v with
  | ind N ih =>
    by_cases hsep : isPairSeparated hd s u v
    · rw [splitCalls_of_sep hd hsep]
      exact ⟨by simp, fun i₁ _ _ _ _ ↦ Fin.elim0 i₁⟩
    · by_cases hcmp : u.maxSide hd ≥ v.maxSide hd
      · cases u with
        | leaf p Bu =>
          rw [splitCalls_of_leaf_left hd hcmp]
          exact ⟨by simp, fun i₁ _ _ _ _ ↦ Fin.elim0 i₁⟩
        | node P B ul ur =>
          rw [splitCalls_of_split_left hd hsep hcmp]
          rcases hu with ⟨hP, h2, hunion, hdisj_lr, hmemP, hsubL, hsubR, hdisjO, hsideL, hsideR,
            hwl, hwr⟩
          have hwWF : (SplitTree.node P B ul ur).WF hd :=
            ⟨hP, h2, hunion, hdisj_lr, hmemP, hsubL, hsubR, hdisjO, hsideL, hsideR, hwl, hwr⟩
          have hwPos : 0 < (SplitTree.node P B ul ur).maxSide hd :=
            SplitTree.maxSide_pos_of_node hwWF
          have hwMaxEq : (SplitTree.node P B ul ur).maxSide hd = bboxMaxSide hd P hP :=
            SplitTree.maxSide_eq hd (t := .node P B ul ur) hP
          have hLsub : ul.pts ⊆ P := hunion ▸ Finset.subset_union_left
          have hRsub : ur.pts ⊆ P := hunion ▸ Finset.subset_union_right
          have hL_ul : ul.maxSide hd ≤ (SplitTree.node P B ul ur).maxSide hd := by
            rw [SplitTree.maxSide_eq hd hwl.nonempty, hwMaxEq]
            exact bboxMaxSide_mono hd hwl.nonempty hP hLsub
          have hL_ur : ur.maxSide hd ≤ (SplitTree.node P B ul ur).maxSide hd := by
            rw [SplitTree.maxSide_eq hd hwr.nonempty, hwMaxEq]
            exact bboxMaxSide_mono hd hwr.nonempty hP hRsub
          have hmax_l : max (ul.maxSide hd) (v.maxSide hd) ≤
              (SplitTree.node P B ul ur).maxSide hd := max_le hL_ul hcmp
          have hmax_r : max (ur.maxSide hd) (v.maxSide hd) ≤
              (SplitTree.node P B ul ur).maxSide hd := max_le hL_ur hcmp
          have hSideV_w : v.outer.SideGe ((SplitTree.node P B ul ur).maxSide hd / 2) := by
            rwa [max_eq_left hcmp] at hSideV
          have hSideL_w : ul.outer.SideGe ((SplitTree.node P B ul ur).maxSide hd / 2) := by
            rwa [hwMaxEq]
          have hSideR_w : ur.outer.SideGe ((SplitTree.node P B ul ur).maxSide hd / 2) := by
            rwa [hwMaxEq]
          obtain ⟨hl_all, hl_disj⟩ := ih (ul.nodeCount + v.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) ul v hwl hv
            (fun p ⟨h1, h2'⟩ ↦ hOuterDisj p ⟨hsubL p h1, h2'⟩)
            (hSideL_w.mono (by linarith)) (hSideV_w.mono (by linarith)) rfl
          obtain ⟨hr_all, hr_disj⟩ := ih (ur.nodeCount + v.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) ur v hwr hv
            (fun p ⟨h1, h2'⟩ ↦ hOuterDisj p ⟨hsubR p h1, h2'⟩)
            (hSideR_w.mono (by linarith)) (hSideV_w.mono (by linarith)) rfl
          refine ⟨?_, cons_append_outer_disj ?_ hl_disj hr_disj ?_⟩
          · intro wo hwo
            rcases List.mem_cons.mp hwo with rfl | hrest
            · exact ⟨hwWF, hv, hwPos,
                Or.inl ⟨Finset.Subset.refl _, fun _ h ↦ h, Finset.Subset.refl _, fun _ h ↦ h⟩,
                hSideV_w, exists_near_of_not_sep hd hs hwWF hv hsep hcmp⟩
            · rcases List.mem_append.mp hrest with hl | hr
              · obtain ⟨h1, h2', h3, h4, h5, h6⟩ := hl_all wo hl
                refine ⟨h1, h2', h3, ?_, h5, h6⟩
                rcases h4 with ⟨ha, hao, hb, hbo⟩ | ⟨ha, hao, hb, hbo⟩
                · exact Or.inl ⟨ha.trans hLsub, fun p hp ↦ hsubL p (hao p hp), hb, hbo⟩
                · exact Or.inr ⟨ha, hao, hb.trans hLsub, fun p hp ↦ hsubL p (hbo p hp)⟩
              · obtain ⟨h1, h2', h3, h4, h5, h6⟩ := hr_all wo hr
                refine ⟨h1, h2', h3, ?_, h5, h6⟩
                rcases h4 with ⟨ha, hao, hb, hbo⟩ | ⟨ha, hao, hb, hbo⟩
                · exact Or.inl ⟨ha.trans hRsub, fun p hp ↦ hsubR p (hao p hp), hb, hbo⟩
                · exact Or.inr ⟨ha, hao, hb.trans hRsub, fun p hp ↦ hsubR p (hbo p hp)⟩
          · intro e he heq
            rcases List.mem_append.mp he with hl | hr
            · rcases (hl_all e hl).2.2.2.1 with ⟨ha, _⟩ | ⟨ha, _⟩
              · obtain ⟨q, hq⟩ := hwr.nonempty
                exact Finset.disjoint_left.mp hdisj_lr
                  ((heq ▸ ha) (hunion ▸ Finset.mem_union_right _ hq)) hq
              · obtain ⟨q, hq⟩ := hP
                exact hOuterDisj q ⟨hmemP q hq, hv.mem_outer ((heq ▸ ha) hq)⟩
            · rcases (hr_all e hr).2.2.2.1 with ⟨ha, _⟩ | ⟨ha, _⟩
              · obtain ⟨q, hq⟩ := hwl.nonempty
                exact Finset.disjoint_left.mp hdisj_lr hq
                  ((heq ▸ ha) (hunion ▸ Finset.mem_union_left _ hq))
              · obtain ⟨q, hq⟩ := hP
                exact hOuterDisj q ⟨hmemP q hq, hv.mem_outer ((heq ▸ ha) hq)⟩
          · intro e₁ he₁ e₂ he₂ hpts p ⟨hp1, hp2⟩
            have h1m := hl_all e₁ he₁
            have h2m := hr_all e₂ he₂
            rcases h1m.2.2.2.1 with ⟨ha1, _, _, _⟩ | ⟨ha1, _, _, hbo1⟩ <;>
              rcases h2m.2.2.2.1 with ⟨ha2, _, _, _⟩ | ⟨ha2, _, _, hbo2⟩
            · obtain ⟨q, hq⟩ := h1m.1.nonempty
              exact Finset.disjoint_left.mp hdisj_lr (ha1 hq) (ha2 (hpts ▸ hq))
            · obtain ⟨q, hq⟩ := h1m.1.nonempty
              exact hOuterDisj q ⟨hsubL q (hwl.mem_outer (ha1 hq)),
                hv.mem_outer (ha2 (hpts ▸ hq))⟩
            · obtain ⟨q, hq⟩ := h1m.1.nonempty
              exact hOuterDisj q ⟨hsubR q (hwr.mem_outer (ha2 (hpts ▸ hq))),
                hv.mem_outer (ha1 hq)⟩
            · exact hdisjO p ⟨hbo1 p hp1, hbo2 p hp2⟩
      · cases v with
        | leaf q Bv =>
          rw [splitCalls_of_leaf_right hd hcmp]
          exact ⟨by simp, fun i₁ _ _ _ _ ↦ Fin.elim0 i₁⟩
        | node P B vl vr =>
          rw [splitCalls_of_split_right hd hsep hcmp]
          have hcmp_le : u.maxSide hd ≤ (SplitTree.node P B vl vr).maxSide hd :=
            le_of_lt (lt_of_not_ge hcmp)
          have hnotSep' : ¬ isPairSeparated hd s (.node P B vl vr) u := by
            intro ⟨h1, h2, hdist⟩
            apply hsep
            refine ⟨h2, h1, ?_⟩
            rw [max_comm, dist_comm]; exact hdist
          rcases hv with ⟨hP, h2, hunion, hdisj_lr, hmemP, hsubL, hsubR, hdisjO, hsideL, hsideR,
            hwl, hwr⟩
          have hwWF : (SplitTree.node P B vl vr).WF hd :=
            ⟨hP, h2, hunion, hdisj_lr, hmemP, hsubL, hsubR, hdisjO, hsideL, hsideR, hwl, hwr⟩
          have hwPos : 0 < (SplitTree.node P B vl vr).maxSide hd :=
            SplitTree.maxSide_pos_of_node hwWF
          have hwMaxEq : (SplitTree.node P B vl vr).maxSide hd = bboxMaxSide hd P hP :=
            SplitTree.maxSide_eq hd (t := .node P B vl vr) hP
          have hLsub : vl.pts ⊆ P := hunion ▸ Finset.subset_union_left
          have hRsub : vr.pts ⊆ P := hunion ▸ Finset.subset_union_right
          have hL_vl : vl.maxSide hd ≤ (SplitTree.node P B vl vr).maxSide hd := by
            rw [SplitTree.maxSide_eq hd hwl.nonempty, hwMaxEq]
            exact bboxMaxSide_mono hd hwl.nonempty hP hLsub
          have hL_vr : vr.maxSide hd ≤ (SplitTree.node P B vl vr).maxSide hd := by
            rw [SplitTree.maxSide_eq hd hwr.nonempty, hwMaxEq]
            exact bboxMaxSide_mono hd hwr.nonempty hP hRsub
          have hmax_l : max (u.maxSide hd) (vl.maxSide hd) ≤
              (SplitTree.node P B vl vr).maxSide hd := max_le hcmp_le hL_vl
          have hmax_r : max (u.maxSide hd) (vr.maxSide hd) ≤
              (SplitTree.node P B vl vr).maxSide hd := max_le hcmp_le hL_vr
          have hSideU_w : u.outer.SideGe ((SplitTree.node P B vl vr).maxSide hd / 2) := by
            rwa [max_eq_right hcmp_le] at hSideU
          have hSideL_w : vl.outer.SideGe ((SplitTree.node P B vl vr).maxSide hd / 2) := by
            rwa [hwMaxEq]
          have hSideR_w : vr.outer.SideGe ((SplitTree.node P B vl vr).maxSide hd / 2) := by
            rwa [hwMaxEq]
          obtain ⟨hl_all, hl_disj⟩ := ih (u.nodeCount + vl.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) u vl hu hwl
            (fun p ⟨h1, h2'⟩ ↦ hOuterDisj p ⟨h1, hsubL p h2'⟩)
            (hSideU_w.mono (by linarith)) (hSideL_w.mono (by linarith)) rfl
          obtain ⟨hr_all, hr_disj⟩ := ih (u.nodeCount + vr.nodeCount)
            (by simp only [SplitTree.nodeCount_node] at hN; omega) u vr hu hwr
            (fun p ⟨h1, h2'⟩ ↦ hOuterDisj p ⟨h1, hsubR p h2'⟩)
            (hSideU_w.mono (by linarith)) (hSideR_w.mono (by linarith)) rfl
          refine ⟨?_, cons_append_outer_disj ?_ hl_disj hr_disj ?_⟩
          · intro wo hwo
            rcases List.mem_cons.mp hwo with rfl | hrest
            · exact ⟨hwWF, hu, hwPos,
                Or.inr ⟨Finset.Subset.refl _, fun _ h ↦ h, Finset.Subset.refl _, fun _ h ↦ h⟩,
                hSideU_w, exists_near_of_not_sep hd hs hwWF hu hnotSep' hcmp_le⟩
            · rcases List.mem_append.mp hrest with hl | hr
              · obtain ⟨h1, h2', h3, h4, h5, h6⟩ := hl_all wo hl
                refine ⟨h1, h2', h3, ?_, h5, h6⟩
                rcases h4 with ⟨ha, hao, hb, hbo⟩ | ⟨ha, hao, hb, hbo⟩
                · exact Or.inl ⟨ha, hao, hb.trans hLsub, fun p hp ↦ hsubL p (hbo p hp)⟩
                · exact Or.inr ⟨ha.trans hLsub, fun p hp ↦ hsubL p (hao p hp), hb, hbo⟩
              · obtain ⟨h1, h2', h3, h4, h5, h6⟩ := hr_all wo hr
                refine ⟨h1, h2', h3, ?_, h5, h6⟩
                rcases h4 with ⟨ha, hao, hb, hbo⟩ | ⟨ha, hao, hb, hbo⟩
                · exact Or.inl ⟨ha, hao, hb.trans hRsub, fun p hp ↦ hsubR p (hbo p hp)⟩
                · exact Or.inr ⟨ha.trans hRsub, fun p hp ↦ hsubR p (hao p hp), hb, hbo⟩
          · intro e he heq
            rcases List.mem_append.mp he with hl | hr
            · rcases (hl_all e hl).2.2.2.1 with ⟨ha, _⟩ | ⟨ha, _⟩
              · obtain ⟨q, hq⟩ := hP
                exact hOuterDisj q ⟨hu.mem_outer ((heq ▸ ha) hq), hmemP q hq⟩
              · obtain ⟨q, hq⟩ := hwr.nonempty
                exact Finset.disjoint_left.mp hdisj_lr
                  ((heq ▸ ha) (hunion ▸ Finset.mem_union_right _ hq)) hq
            · rcases (hr_all e hr).2.2.2.1 with ⟨ha, _⟩ | ⟨ha, _⟩
              · obtain ⟨q, hq⟩ := hP
                exact hOuterDisj q ⟨hu.mem_outer ((heq ▸ ha) hq), hmemP q hq⟩
              · obtain ⟨q, hq⟩ := hwl.nonempty
                exact Finset.disjoint_left.mp hdisj_lr hq
                  ((heq ▸ ha) (hunion ▸ Finset.mem_union_left _ hq))
          · intro e₁ he₁ e₂ he₂ hpts p ⟨hp1, hp2⟩
            have h1m := hl_all e₁ he₁
            have h2m := hr_all e₂ he₂
            rcases h1m.2.2.2.1 with ⟨ha1, _, _, hbo1⟩ | ⟨ha1, _, _, _⟩ <;>
              rcases h2m.2.2.2.1 with ⟨ha2, _, _, hbo2⟩ | ⟨ha2, _, _, _⟩
            · exact hdisjO p ⟨hbo1 p hp1, hbo2 p hp2⟩
            · obtain ⟨q, hq⟩ := h1m.1.nonempty
              exact hOuterDisj q ⟨hu.mem_outer (ha1 hq),
                hsubR q (hwr.mem_outer (ha2 (hpts ▸ hq)))⟩
            · obtain ⟨q, hq⟩ := h1m.1.nonempty
              exact hOuterDisj q ⟨hu.mem_outer (ha2 (hpts ▸ hq)),
                hsubL q (hwl.mem_outer (ha1 hq))⟩
            · obtain ⟨q, hq⟩ := h1m.1.nonempty
              exact Finset.disjoint_left.mp hdisj_lr (ha1 hq) (ha2 (hpts ▸ hq))

/-- Collect all WSPD pairs across every internal node of `t`. -/
@[expose] noncomputable def allPairs {d : ℕ} (hd : 0 < d) (s : ℝ) :
    SplitTree d → List (Finset (Point d) × Finset (Point d))
  | .leaf _ _ => []
  | .node _ _ l r => findPairs hd s l r ++ allPairs hd s l ++ allPairs hd s r

@[simp] theorem allPairs_leaf {d : ℕ} (hd : 0 < d) (s : ℝ) (p : Point d) (B : OuterBox d) :
    allPairs hd s (.leaf p B) = [] := rfl

@[simp] theorem allPairs_node {d : ℕ} (hd : 0 < d) (s : ℝ) (P : Finset (Point d))
    (B : OuterBox d) (l r : SplitTree d) :
    allPairs hd s (.node P B l r) =
      findPairs hd s l r ++ allPairs hd s l ++ allPairs hd s r := rfl

/-- Collect all split events across every internal node of `t`. -/
private noncomputable def allSplitCalls {d : ℕ} (hd : 0 < d) (s : ℝ) :
    SplitTree d → List (SplitTree d × SplitTree d)
  | .leaf _ _ => []
  | .node _ _ l r => splitCalls hd s l r ++ allSplitCalls hd s l ++ allSplitCalls hd s r

private theorem allPairs_length_eq {d : ℕ} (hd : 0 < d) (s : ℝ) (t : SplitTree d) :
    (allPairs hd s t).length = (allSplitCalls hd s t).length + t.internalCount := by
  induction t with
  | leaf _ _ => simp [allPairs, allSplitCalls]
  | node P B l r ihl ihr =>
    simp only [allPairs, allSplitCalls, SplitTree.internalCount_node, List.length_append]
    rw [findPairs_length_eq hd s l r, ihl, ihr]
    omega

private theorem allPairs_spec {d : ℕ} (hd : 0 < d) (s : ℝ) (t : SplitTree d) (ht : t.WF hd) :
    (∀ ab ∈ allPairs hd s t, ab.1 ⊆ t.pts ∧ ab.2 ⊆ t.pts ∧ IsWellSeparated s ab.1 ab.2) ∧
    (∀ p ∈ t.pts, ∀ q ∈ t.pts, p ≠ q →
      ∃! i : Fin (allPairs hd s t).length,
        (p ∈ ((allPairs hd s t).get i).1 ∧ q ∈ ((allPairs hd s t).get i).2) ∨
        (p ∈ ((allPairs hd s t).get i).2 ∧ q ∈ ((allPairs hd s t).get i).1)) := by
  classical
  induction t with
  | leaf p B =>
    refine ⟨by simp [allPairs], fun a ha b hb hab ↦ ?_⟩
    simp only [SplitTree.pts_leaf, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | node P B l r ihl ihr =>
    rw [show allPairs hd s (.node P B l r) =
      findPairs hd s l r ++ allPairs hd s l ++ allPairs hd s r from rfl]
    rcases ht with ⟨_, _, hunion, hdisj, _, _, _, _, _, _, hwl, hwr⟩
    obtain ⟨hfp_sub, hfp_cov⟩ := findPairs_spec hd s l r hwl hwr hdisj
    obtain ⟨hl_sub, hl_cov⟩ := ihl hwl
    obtain ⟨hr_sub, hr_cov⟩ := ihr hwr
    have hLsub : l.pts ⊆ P := hunion ▸ Finset.subset_union_left
    have hRsub : r.pts ⊆ P := hunion ▸ Finset.subset_union_right
    refine ⟨?_, ?_⟩
    · intro ab hab
      simp only [List.mem_append] at hab
      rcases hab with (h | h) | h
      · obtain ⟨h1, h2, h3⟩ := hfp_sub ab h
        exact ⟨h1.trans hLsub, h2.trans hRsub, h3⟩
      · obtain ⟨h1, h2, h3⟩ := hl_sub ab h
        exact ⟨h1.trans hLsub, h2.trans hLsub, h3⟩
      · obtain ⟨h1, h2, h3⟩ := hr_sub ab h
        exact ⟨h1.trans hRsub, h2.trans hRsub, h3⟩
    · intro p hp q hq hpq
      have hpU : p ∈ l.pts ∪ r.pts := hunion.symm ▸ hp
      have hqU : q ∈ l.pts ∪ r.pts := hunion.symm ▸ hq
      have hA_mem : ∀ ab ∈ findPairs hd s l r,
          (p ∈ ab.1 ∧ q ∈ ab.2 → p ∈ l.pts ∧ q ∈ r.pts) ∧
          (p ∈ ab.2 ∧ q ∈ ab.1 → p ∈ r.pts ∧ q ∈ l.pts) := fun ab hab ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨(hfp_sub ab hab).1 h1, (hfp_sub ab hab).2.1 h2⟩,
         fun ⟨h1, h2⟩ ↦ ⟨(hfp_sub ab hab).2.1 h1, (hfp_sub ab hab).1 h2⟩⟩
      have hB_mem : ∀ ab ∈ allPairs hd s l,
          ((p ∈ ab.1 ∧ q ∈ ab.2) ∨ (p ∈ ab.2 ∧ q ∈ ab.1)) → p ∈ l.pts ∧ q ∈ l.pts := by
        intro ab hab h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(hl_sub ab hab).1 h1, (hl_sub ab hab).2.1 h2⟩
        · exact ⟨(hl_sub ab hab).2.1 h1, (hl_sub ab hab).1 h2⟩
      have hC_mem : ∀ ab ∈ allPairs hd s r,
          ((p ∈ ab.1 ∧ q ∈ ab.2) ∨ (p ∈ ab.2 ∧ q ∈ ab.1)) → p ∈ r.pts ∧ q ∈ r.pts := by
        intro ab hab h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(hr_sub ab hab).1 h1, (hr_sub ab hab).2.1 h2⟩
        · exact ⟨(hr_sub ab hab).2.1 h1, (hr_sub ab hab).1 h2⟩
      let Q : Finset (Point d) × Finset (Point d) → Prop :=
        fun ab ↦ (p ∈ ab.1 ∧ q ∈ ab.2) ∨ (p ∈ ab.2 ∧ q ∈ ab.1)
      rcases Finset.mem_union.mp hpU with hpl | hpr <;>
        rcases Finset.mem_union.mp hqU with hql | hqr
      · have hpNotR : p ∉ r.pts := Finset.disjoint_left.mp hdisj hpl
        have hqNotR : q ∉ r.pts := Finset.disjoint_left.mp hdisj hql
        refine existsUnique_fin_append_left Q ?_ (fun ab hab h ↦ hpNotR (hC_mem ab hab h).1)
        refine existsUnique_fin_append_right Q (fun ab hab h ↦ ?_) (hl_cov p hpl q hql hpq)
        rcases h with h | h
        · exact hqNotR ((hA_mem ab hab).1 h).2
        · exact hpNotR ((hA_mem ab hab).2 h).1
      · have hpNotR : p ∉ r.pts := Finset.disjoint_left.mp hdisj hpl
        have hqNotL : q ∉ l.pts := Finset.disjoint_right.mp hdisj hqr
        refine existsUnique_fin_append_left Q ?_ (fun ab hab h ↦ hpNotR (hC_mem ab hab h).1)
        refine existsUnique_fin_append_left Q ?_ (fun ab hab h ↦ hqNotL (hB_mem ab hab h).2)
        obtain ⟨i, hi, huniq⟩ := hfp_cov p hpl q hqr
        refine ⟨i, Or.inl hi, fun j hj ↦ ?_⟩
        rcases hj with h | h
        · exact huniq j h
        · exact absurd ((hA_mem _ (List.get_mem _ j)).2 h).1 hpNotR
      · have hpNotL : p ∉ l.pts := Finset.disjoint_right.mp hdisj hpr
        have hqNotR : q ∉ r.pts := Finset.disjoint_left.mp hdisj hql
        refine existsUnique_fin_append_left Q ?_ (fun ab hab h ↦ hqNotR (hC_mem ab hab h).2)
        refine existsUnique_fin_append_left Q ?_ (fun ab hab h ↦ hpNotL (hB_mem ab hab h).1)
        obtain ⟨i, hi, huniq⟩ := hfp_cov q hql p hpr
        refine ⟨i, Or.inr ⟨hi.2, hi.1⟩, fun j hj ↦ ?_⟩
        rcases hj with h | h
        · exact absurd ((hA_mem _ (List.get_mem _ j)).1 h).1 hpNotL
        · exact huniq j ⟨h.2, h.1⟩
      · have hpNotL : p ∉ l.pts := Finset.disjoint_right.mp hdisj hpr
        have hqNotL : q ∉ l.pts := Finset.disjoint_right.mp hdisj hqr
        refine existsUnique_fin_append_right Q (fun ab hab h ↦ ?_) (hr_cov p hpr q hqr hpq)
        rcases List.mem_append.mp hab with hA | hB
        · rcases h with h | h
          · exact hpNotL ((hA_mem ab hA).1 h).1
          · exact hqNotL ((hA_mem ab hA).2 h).2
        · exact hpNotL (hB_mem ab hB h).1

/-- Helper: outer-box disjointness across a 3-way list concatenation `A ++ B ++ C`. -/
private theorem append3_outer_disj {d : ℕ} {A B C : List (SplitTree d × SplitTree d)}
    (hA : ∀ (i₁ i₂ : Fin A.length), i₁ ≠ i₂ → (A.get i₁).1.pts = (A.get i₂).1.pts →
      ∀ p, ¬ ((A.get i₁).2.outer.Mem p ∧ (A.get i₂).2.outer.Mem p))
    (hB : ∀ (i₁ i₂ : Fin B.length), i₁ ≠ i₂ → (B.get i₁).1.pts = (B.get i₂).1.pts →
      ∀ p, ¬ ((B.get i₁).2.outer.Mem p ∧ (B.get i₂).2.outer.Mem p))
    (hC : ∀ (i₁ i₂ : Fin C.length), i₁ ≠ i₂ → (C.get i₁).1.pts = (C.get i₂).1.pts →
      ∀ p, ¬ ((C.get i₁).2.outer.Mem p ∧ (C.get i₂).2.outer.Mem p))
    (hAB : ∀ e₁ ∈ A, ∀ e₂ ∈ B, e₁.1.pts = e₂.1.pts →
      ∀ p, ¬ (e₁.2.outer.Mem p ∧ e₂.2.outer.Mem p))
    (hAC : ∀ e₁ ∈ A, ∀ e₂ ∈ C, e₁.1.pts = e₂.1.pts →
      ∀ p, ¬ (e₁.2.outer.Mem p ∧ e₂.2.outer.Mem p))
    (hBC : ∀ e₁ ∈ B, ∀ e₂ ∈ C, e₁.1.pts = e₂.1.pts →
      ∀ p, ¬ (e₁.2.outer.Mem p ∧ e₂.2.outer.Mem p)) :
    ∀ (i₁ i₂ : Fin (A ++ B ++ C).length), i₁ ≠ i₂ →
      ((A ++ B ++ C).get i₁).1.pts = ((A ++ B ++ C).get i₂).1.pts →
      ∀ p, ¬ (((A ++ B ++ C).get i₁).2.outer.Mem p ∧
        ((A ++ B ++ C).get i₂).2.outer.Mem p) := by
  -- Prove 2-way append helper and apply twice.
  have happ : ∀ (X Y : List (SplitTree d × SplitTree d)),
      (∀ (i₁ i₂ : Fin X.length), i₁ ≠ i₂ → (X.get i₁).1.pts = (X.get i₂).1.pts →
        ∀ p, ¬ ((X.get i₁).2.outer.Mem p ∧ (X.get i₂).2.outer.Mem p)) →
      (∀ (i₁ i₂ : Fin Y.length), i₁ ≠ i₂ → (Y.get i₁).1.pts = (Y.get i₂).1.pts →
        ∀ p, ¬ ((Y.get i₁).2.outer.Mem p ∧ (Y.get i₂).2.outer.Mem p)) →
      (∀ e₁ ∈ X, ∀ e₂ ∈ Y, e₁.1.pts = e₂.1.pts →
        ∀ p, ¬ (e₁.2.outer.Mem p ∧ e₂.2.outer.Mem p)) →
      ∀ (i₁ i₂ : Fin (X ++ Y).length), i₁ ≠ i₂ →
        ((X ++ Y).get i₁).1.pts = ((X ++ Y).get i₂).1.pts →
        ∀ p, ¬ (((X ++ Y).get i₁).2.outer.Mem p ∧ ((X ++ Y).get i₂).2.outer.Mem p) := by
    intro X Y hX hY hXY i₁ i₂ hne hpts p ⟨hm1, hm2⟩
    simp only [List.get_eq_getElem] at hpts hm1 hm2
    by_cases h1 : i₁.val < X.length <;> by_cases h2 : i₂.val < X.length
    · simp only [List.getElem_append_left h1, List.getElem_append_left h2] at hpts hm1 hm2
      exact hX ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩
        (fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; exact this))) hpts p ⟨hm1, hm2⟩
    · have h2ge : X.length ≤ i₂.val := Nat.not_lt.mp h2
      have h2r : i₂.val - X.length < Y.length := by
        have := i₂.isLt; simp only [List.length_append] at this; omega
      simp only [List.getElem_append_left h1, List.getElem_append_right h2ge] at hpts hm1 hm2
      exact hXY _ (List.getElem_mem h1) _ (List.getElem_mem h2r) hpts p ⟨hm1, hm2⟩
    · have h1ge : X.length ≤ i₁.val := Nat.not_lt.mp h1
      have h1r : i₁.val - X.length < Y.length := by
        have := i₁.isLt; simp only [List.length_append] at this; omega
      simp only [List.getElem_append_right h1ge, List.getElem_append_left h2] at hpts hm1 hm2
      exact hXY _ (List.getElem_mem h2) _ (List.getElem_mem h1r) hpts.symm p ⟨hm2, hm1⟩
    · have h1ge : X.length ≤ i₁.val := Nat.not_lt.mp h1
      have h2ge : X.length ≤ i₂.val := Nat.not_lt.mp h2
      have h1r : i₁.val - X.length < Y.length := by
        have := i₁.isLt; simp only [List.length_append] at this; omega
      have h2r : i₂.val - X.length < Y.length := by
        have := i₂.isLt; simp only [List.length_append] at this; omega
      simp only [List.getElem_append_right h1ge, List.getElem_append_right h2ge] at hpts hm1 hm2
      exact hY ⟨_, h1r⟩ ⟨_, h2r⟩
        (fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
        hpts p ⟨hm1, hm2⟩
  refine happ (A ++ B) C (happ A B hA hB hAB) hC ?_
  intro e₁ he₁ e₂ he₂
  rcases List.mem_append.mp he₁ with h1 | h1
  · exact hAC e₁ h1 e₂ he₂
  · exact hBC e₁ h1 e₂ he₂

private theorem allSplitCalls_spec {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (t : SplitTree d) (ht : t.WF hd) :
    (∀ wo ∈ allSplitCalls hd s t,
      wo.1.WF hd ∧ wo.2.WF hd ∧
      0 < wo.1.maxSide hd ∧
      wo.1.pts ∈ internalNodeSets t ∧
      wo.1.pts ⊆ t.pts ∧ (∀ p, wo.1.outer.Mem p → t.outer.Mem p) ∧
      wo.2.pts ⊆ t.pts ∧ (∀ p, wo.2.outer.Mem p → t.outer.Mem p) ∧
      wo.2.outer.SideGe (wo.1.maxSide hd / 2) ∧
      ∃ (hw : wo.1.pts.Nonempty) (q : Point d),
        wo.2.outer.Mem q ∧
        ∀ j : Fin d, |q j - (bboxCenter wo.1.pts hw) j| ≤
          (s + 3) * Real.sqrt d * wo.1.maxSide hd) ∧
    (∀ (i₁ i₂ : Fin (allSplitCalls hd s t).length), i₁ ≠ i₂ →
      ((allSplitCalls hd s t).get i₁).1.pts = ((allSplitCalls hd s t).get i₂).1.pts →
      ∀ p : Point d, ¬ (((allSplitCalls hd s t).get i₁).2.outer.Mem p ∧
        ((allSplitCalls hd s t).get i₂).2.outer.Mem p)) := by
  classical
  induction t with
  | leaf _ _ =>
    rw [show allSplitCalls hd s (.leaf _ _) = [] from rfl]
    exact ⟨by simp, fun i₁ _ _ _ _ ↦ Fin.elim0 i₁⟩
  | node P B l r ihl ihr =>
    rw [show allSplitCalls hd s (.node P B l r) =
      splitCalls hd s l r ++ allSplitCalls hd s l ++ allSplitCalls hd s r from rfl]
    rcases ht with ⟨hP, h2, hunion, hdisj, hmemP, hsubL, hsubR, hdisjO, hsideL, hsideR, hwl, hwr⟩
    have hLsub : l.pts ⊆ P := hunion ▸ Finset.subset_union_left
    have hRsub : r.pts ⊆ P := hunion ▸ Finset.subset_union_right
    have hL_l : l.maxSide hd ≤ bboxMaxSide hd P hP := by
      rw [SplitTree.maxSide_eq hd hwl.nonempty]; exact bboxMaxSide_mono hd hwl.nonempty hP hLsub
    have hL_r : r.maxSide hd ≤ bboxMaxSide hd P hP := by
      rw [SplitTree.maxSide_eq hd hwr.nonempty]; exact bboxMaxSide_mono hd hwr.nonempty hP hRsub
    have hmax_lr : max (l.maxSide hd) (r.maxSide hd) ≤ bboxMaxSide hd P hP := max_le hL_l hL_r
    obtain ⟨hA_all, hA_disj⟩ := splitCalls_spec hd hs l r hwl hwr hdisjO
      (hsideL.mono (by linarith)) (hsideR.mono (by linarith))
    obtain ⟨hB_all, hB_disj⟩ := ihl hwl
    obtain ⟨hC_all, hC_disj⟩ := ihr hwr
    refine ⟨?_, ?_⟩
    · intro wo hwo
      simp only [List.mem_append] at hwo
      rcases hwo with (hA | hB) | hC
      · obtain ⟨h1, h2', h3, h4, h5, h6⟩ := hA_all wo hA
        have hmem := splitCalls_fst_mem_internalNodeSets hd s l r wo hA
        refine ⟨h1, h2', h3, Finset.mem_insert_of_mem hmem, ?_, ?_, ?_, ?_, h5, h6⟩
        all_goals rcases h4 with ⟨ha, hao, hb, hbo⟩ | ⟨ha, hao, hb, hbo⟩
        · exact ha.trans hLsub
        · exact ha.trans hRsub
        · exact fun p hp ↦ hsubL p (hao p hp)
        · exact fun p hp ↦ hsubR p (hao p hp)
        · exact hb.trans hRsub
        · exact hb.trans hLsub
        · exact fun p hp ↦ hsubR p (hbo p hp)
        · exact fun p hp ↦ hsubL p (hbo p hp)
      · obtain ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9, h10⟩ := hB_all wo hB
        exact ⟨h1, h2', h3, Finset.mem_insert_of_mem (Finset.mem_union_left _ h4),
          h5.trans hLsub, fun p hp ↦ hsubL p (h6 p hp),
          h7.trans hLsub, fun p hp ↦ hsubL p (h8 p hp), h9, h10⟩
      · obtain ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9, h10⟩ := hC_all wo hC
        exact ⟨h1, h2', h3, Finset.mem_insert_of_mem (Finset.mem_union_right _ h4),
          h5.trans hRsub, fun p hp ↦ hsubR p (h6 p hp),
          h7.trans hRsub, fun p hp ↦ hsubR p (h8 p hp), h9, h10⟩
    · refine append3_outer_disj hA_disj hB_disj hC_disj ?_ ?_ ?_
      · -- `e₁ ∈ splitCalls l r`, `e₂ ∈ allSplitCalls l`:
        -- `e₂.1.pts ⊆ l.pts` and `e₂.2.outer ⊆ l.outer`, so `e₁.2.outer ⊆ r.outer`.
        intro e₁ he₁ e₂ he₂ hpts p ⟨hp1, hp2⟩
        have h1m := hA_all e₁ he₁
        have h2m := hB_all e₂ he₂
        rcases h1m.2.2.2.1 with ⟨_, _, _, hbo1⟩ | ⟨ha1, _, _, _⟩
        · exact hdisjO p ⟨h2m.2.2.2.2.2.2.2.1 p hp2, hbo1 p hp1⟩
        · obtain ⟨q, hq⟩ := h1m.1.nonempty
          exact Finset.disjoint_left.mp hdisj (h2m.2.2.2.2.1 (hpts ▸ hq)) (ha1 hq)
      · -- `e₁ ∈ splitCalls l r`, `e₂ ∈ allSplitCalls r`: symmetric!
        intro e₁ he₁ e₂ he₂ hpts p ⟨hp1, hp2⟩
        have h1m := hA_all e₁ he₁
        have h2m := hC_all e₂ he₂
        rcases h1m.2.2.2.1 with ⟨ha1, _, _, _⟩ | ⟨_, _, _, hbo1⟩
        · obtain ⟨q, hq⟩ := h1m.1.nonempty
          exact Finset.disjoint_left.mp hdisj (ha1 hq) (h2m.2.2.2.2.1 (hpts ▸ hq))
        · exact hdisjO p ⟨hbo1 p hp1, h2m.2.2.2.2.2.2.2.1 p hp2⟩
      · -- `e₁ ∈ allSplitCalls l`, `e₂ ∈ allSplitCalls r`: disjoint `l.pts` and `r.pts`!
        intro e₁ he₁ e₂ he₂ hpts _ _
        have h1m := hB_all e₁ he₁
        have h2m := hC_all e₂ he₂
        obtain ⟨q, hq⟩ := h1m.1.nonempty
        exact Finset.disjoint_left.mp hdisj (h1m.2.2.2.2.1 hq) (h2m.2.2.2.2.1 (hpts ▸ hq))

/-- Explicit packing constant `C_d(s) = (2 * ⌈2 * (s + 3) * √d + 1⌉ + 1)^d + 1` bounding the
number of WSPD pairs per point. -/
noncomputable def wspdPackingConst (d : ℕ) (s : ℝ) : ℕ :=
  (2 * Nat.ceil (2 * (s + 3) * Real.sqrt d + 1) + 1) ^ d + 1

/-- Any well-formed fair split tree `t` produces a `WSPD t.pts s` whose pairs list is exactly
`allPairs hd s t` and has length at most `wspdPackingConst d s * t.pts.card`. -/
theorem wspd_of_splitTree {d : ℕ} (hd : 0 < d) (t : SplitTree d) (hwf : t.WF hd)
    {s : ℝ} (hs : 0 < s) :
    ∃ W : WSPD t.pts s,
      W.pairs = allPairs hd s t ∧ W.pairs.length ≤ wspdPackingConst d s * t.pts.card := by
  classical
  obtain ⟨hp_sub, hp_cov⟩ := allPairs_spec hd s t hwf
  obtain ⟨hc_all, hc_disj⟩ := allSplitCalls_spec hd hs t hwf
  -- Bound `(allSplitCalls hd s t).length` by grouping by `wo.1.pts ∈ internalNodeSets t`.
  set L := allSplitCalls hd s t
  have hL_len : L.length =
      ∑ U ∈ internalNodeSets t, (L.filter fun wo ↦ decide (wo.1.pts = U)).length := by
    have hmem_all : ∀ wo ∈ L, wo.1.pts ∈ internalNodeSets t := fun wo hwo ↦
      (hc_all wo hwo).2.2.2.1
    suffices hsum : ∀ (M : List (SplitTree d × SplitTree d)),
        (∀ wo ∈ M, wo.1.pts ∈ internalNodeSets t) →
        M.length = ∑ U ∈ internalNodeSets t, (M.filter fun wo ↦ decide (wo.1.pts = U)).length by
      exact hsum L hmem_all
    intro M
    induction M with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hxs
      have hx : x.1.pts ∈ internalNodeSets t := hxs x (by simp)
      have hxs' : ∀ wo ∈ xs, wo.1.pts ∈ internalNodeSets t := fun wo hwo ↦
        hxs wo (List.mem_cons_of_mem x hwo)
      rw [List.length_cons, ih hxs']
      have hsplit : ∀ U ∈ internalNodeSets t,
          ((x :: xs).filter fun wo ↦ decide (wo.1.pts = U)).length =
            (if x.1.pts = U then 1 else 0) +
              (xs.filter fun wo ↦ decide (wo.1.pts = U)).length := by
        intro U _
        by_cases hEq : x.1.pts = U
        · simp [hEq]; omega
        · simp [hEq]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      simp [hx, Nat.add_comm]
  set K := (2 * Nat.ceil (2 * (s + 3) * Real.sqrt d + 1) + 1) ^ d
  have hfiber_le : ∀ U ∈ internalNodeSets t,
      (L.filter fun wo ↦ decide (wo.1.pts = U)).length ≤ K := by
    intro U _
    set F := L.filter fun wo ↦ decide (wo.1.pts = U)
    cases hF : F with
    | nil => simp
    | cons head tail =>
      have hhead_mem : head ∈ L ∧ head.1.pts = U := by
        have hmem : head ∈ F := hF ▸ List.mem_cons_self
        simpa [F] using hmem
      have hhead_spec := hc_all head hhead_mem.1
      have hUne : U.Nonempty := hhead_mem.2 ▸ hhead_spec.1.nonempty
      have hUpos : 0 < bboxMaxSide hd U hUne := by
        have := hhead_spec.2.2.1
        rw [SplitTree.maxSide_eq hd hhead_spec.1.nonempty] at this
        simpa [hhead_mem.2] using this
      set δ : ℝ := bboxMaxSide hd U hUne / 2
      set R : ℝ := (s + 3) * Real.sqrt d * bboxMaxSide hd U hUne
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hratio : (R + δ) / δ = 2 * (s + 3) * Real.sqrt d + 1 := by
        have hne0 : bboxMaxSide hd U hUne ≠ 0 := ne_of_gt hUpos
        dsimp [R, δ]
        field_simp [hne0]
      have hpack := length_le_packing_boxes (R := R) hδ (bboxCenter U hUne)
        (F.map fun wo ↦ wo.2.outer) ?_ ?_ ?_
      · rw [List.length_map, hratio] at hpack
        simpa [hF, K] using hpack
      · intro B hB
        rcases List.mem_map.mp hB with ⟨wo, hwoF, rfl⟩
        have hwoL : wo ∈ L ∧ wo.1.pts = U := by simpa [F] using hwoF
        have hspec := hc_all wo hwoL.1
        have hside := hspec.2.2.2.2.2.2.2.2.1
        rw [SplitTree.maxSide_eq hd hspec.1.nonempty] at hside
        simpa [δ, hwoL.2] using hside
      · intro B hB
        rcases List.mem_map.mp hB with ⟨wo, hwoF, rfl⟩
        have hwoL : wo ∈ L ∧ wo.1.pts = U := by simpa [F] using hwoF
        have hspec := hc_all wo hwoL.1
        rcases hspec.2.2.2.2.2.2.2.2.2 with ⟨hw, q, hqMem, hqNear⟩
        refine ⟨q, hqMem, fun j ↦ ?_⟩
        have hnear := hqNear j
        rw [SplitTree.maxSide_eq hd hw] at hnear
        simpa [R, hwoL.2] using hnear
      · have hsub_inj : ∃ idx : Fin F.length → Fin L.length,
            Function.Injective idx ∧ ∀ k : Fin F.length, L.get (idx k) = F.get k := by
          suffices hgen : ∀ (M : List (SplitTree d × SplitTree d))
              (p : SplitTree d × SplitTree d → Bool),
              ∃ idx : Fin (M.filter p).length → Fin M.length,
                Function.Injective idx ∧
                ∀ k : Fin (M.filter p).length, M.get (idx k) = (M.filter p).get k by
            exact hgen L (fun wo ↦ decide (wo.1.pts = U))
          intro M p
          induction M with
          | nil =>
            exact ⟨fun k ↦ Fin.elim0 k, fun k _ _ ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
          | cons a as ih =>
            obtain ⟨idx, hinj, hget⟩ := ih
            cases hpa : p a
            · rw [List.filter_cons_of_neg (by simp [hpa])]
              refine ⟨fun k ↦ (idx k).succ, fun k₁ k₂ h ↦ hinj (Fin.succ_injective _ h), ?_⟩
              intro k
              simpa using hget k
            · rw [List.filter_cons_of_pos hpa]
              refine ⟨fun k ↦ k.cases ⟨0, Nat.zero_lt_succ _⟩ (fun k' ↦ (idx k').succ), ?_, ?_⟩
              · intro k₁ k₂ heq
                cases k₁ using Fin.cases with
                | zero =>
                  cases k₂ using Fin.cases with
                  | zero => rfl
                  | succ j₂ =>
                    simp only [Fin.cases_zero, Fin.cases_succ, Fin.ext_iff, Fin.val_succ] at heq
                    omega
                | succ j₁ =>
                  cases k₂ using Fin.cases with
                  | zero =>
                    simp only [Fin.cases_zero, Fin.cases_succ, Fin.ext_iff, Fin.val_succ] at heq
                    omega
                  | succ j₂ =>
                    simp only [Fin.cases_succ] at heq
                    exact congrArg Fin.succ (hinj (Fin.succ_injective _ heq))
              · intro k
                cases k using Fin.cases with
                | zero => simp
                | succ k' => simpa using hget k'
        obtain ⟨idx, hinj, hget⟩ := hsub_inj
        intro i₁ i₂ hne p
        let j₁ : Fin F.length := ⟨i₁.val, by simpa using i₁.isLt⟩
        let j₂ : Fin F.length := ⟨i₂.val, by simpa using i₂.isLt⟩
        have hjne : j₁ ≠ j₂ :=
          fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; exact this))
        have h1U : (L.get (idx j₁)).1.pts = U := by
          rw [hget j₁]
          exact of_decide_eq_true (List.mem_filter.mp (List.get_mem F j₁)).2
        have h2U : (L.get (idx j₂)).1.pts = U := by
          rw [hget j₂]
          exact of_decide_eq_true (List.mem_filter.mp (List.get_mem F j₂)).2
        have hd' := hc_disj (idx j₁) (idx j₂) (fun h ↦ hjne (hinj h)) (h1U.trans h2U.symm) p
        rw [hget j₁, hget j₂] at hd'
        simpa [j₁, j₂] using hd'
  have hL_le : L.length ≤ K * t.internalCount := by
    calc
      L.length = ∑ U ∈ internalNodeSets t, (L.filter fun wo ↦ decide (wo.1.pts = U)).length :=
        hL_len
      _ ≤ ∑ _U ∈ internalNodeSets t, K := Finset.sum_le_sum fun U hU ↦ hfiber_le U hU
      _ = (internalNodeSets t).card * K := by simp
      _ ≤ t.internalCount * K := Nat.mul_le_mul_right K (card_internalNodeSets_le t)
      _ = K * t.internalCount := Nat.mul_comm _ _
  have ht_int : t.internalCount ≤ t.pts.card := by
    have h1 : t.internalCount + 1 = t.pts.card := hwf.internalCount_eq
    omega
  refine ⟨⟨allPairs hd s t,
    fun ab hab ↦ (hp_sub ab hab).1,
    fun ab hab ↦ (hp_sub ab hab).2.1,
    fun ab hab ↦ (hp_sub ab hab).2.2,
    fun p hp q hq hpq ↦ hp_cov p hp q hq hpq⟩, rfl, ?_⟩
  rw [allPairs_length_eq]
  calc
    L.length + t.internalCount ≤ K * t.internalCount + t.internalCount :=
      Nat.add_le_add_right hL_le _
    _ = (K + 1) * t.internalCount := by ring
    _ ≤ (K + 1) * t.pts.card := Nat.mul_le_mul_left _ ht_int

/-- **Existence of linear-size WSPDs** (`main.tex:440-442`, Callahan–Kosaraju):
For every finite point set `S ⊆ ℝ^d` (`d ≥ 1`) and separation ratio `s > 0`, there exists a
`WSPD S s` with at most `wspdPackingConst d s * S.card` pairs. -/
theorem exists_wspd_card_le {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) {s : ℝ} (hs : 0 < s) :
    ∃ W : WSPD S s, W.pairs.length ≤ wspdPackingConst d s * S.card := by
  by_cases hS : S.Nonempty
  · set t := buildSplitTree hd S
    obtain ⟨hpts, hwf⟩ := buildSplitTree_spec hd hS
    obtain ⟨⟨ps, h1, h2, h3, h4⟩, _, hlen⟩ := wspd_of_splitTree hd t hwf hs
    change t.pts = S at hpts
    dsimp only at hlen
    rw [hpts] at hlen
    exact ⟨⟨ps, fun ab hab ↦ hpts ▸ h1 ab hab, fun ab hab ↦ hpts ▸ h2 ab hab, h3,
      fun p hp q hq hpq ↦ h4 p (hpts.symm ▸ hp) q (hpts.symm ▸ hq) hpq⟩, hlen⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨⟨[], by simp, by simp, by simp, fun p hp ↦ by simp at hp⟩, by simp⟩

/-- Asymptotic polynomial growth in `s`: for `s ≥ 1`, `wspdPackingConst d s ≤ C_d * s^d`. -/
theorem wspdPackingConst_le_mul_pow (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → (wspdPackingConst d s : ℝ) ≤ C * s ^ d := by
  let B : ℝ := 16 * Real.sqrt d + 5
  refine ⟨B ^ d + 1, by positivity, fun s hs ↦ ?_⟩
  have hceil : (Nat.ceil (2 * (s + 3) * Real.sqrt d + 1) : ℝ) ≤ 2 * (s + 3) * Real.sqrt d + 2 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (s + 3) * Real.sqrt d + 1 by positivity)
    linarith
  have hbase : (2 * (Nat.ceil (2 * (s + 3) * Real.sqrt d + 1) : ℝ) + 1) ≤ B * s := by
    have hsq0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    dsimp [B]
    nlinarith
  have hpow : (2 * (Nat.ceil (2 * (s + 3) * Real.sqrt d + 1) : ℝ) + 1) ^ d ≤ (B * s) ^ d :=
    pow_le_pow_left₀ (by positivity) hbase d
  have hsd : (1 : ℝ) ≤ s ^ d := one_le_pow₀ hs
  simp only [wspdPackingConst, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  rw [mul_pow] at hpow
  nlinarith

end Papers.arxiv_2502_17600
