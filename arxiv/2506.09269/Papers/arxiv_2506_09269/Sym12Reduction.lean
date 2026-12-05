module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Duc Bui, "Straight-line Orthogonal
   Drawing of Complete Ternary Tree Requires $O(n^{1.032})$ Area", arXiv:2506.09269,
   https://arxiv.org/abs/2506.09269. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09269.Sym12
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Reduction to Symmetric 1-2 Drawings and Exact Recurrence `N(S_l) = S_{l+1}`

Formalizes the structural reduction theorems from Sections 2–3 of `arXiv:2506.09269`:

* `exists_sym12_of_subtreeSep_emptyTopRay` (`main.tex:242-246`, repaired; Covella–Frati–Patrignani
  2021, Lemma 3): every straight-line orthogonal drawing of `T_{l+1}` with subtree separation and
  an empty vertical ray above the root is dominated in both width and height by a symmetric 1-2
  drawing.
* `exists_sym12_pred_area_le_of_subtreeSep`: every subtree-separated straight-line orthogonal
  drawing of `T_{l+2}` (without middle-line or empty-top-ray restrictions) has area at least that
  of some symmetric 1-2 drawing of `T_{l+1}`.
* `lemma_N_advance_S` (`main.tex:319-322`): `N(S_l) = S_{l+1}` for all `l ≥ 1`.
* `upperGridSet_one`, `upperGridSet_two`: explicit characterizations of `S_1` and `S_2`.
-/

public section

namespace Papers.arxiv_2506_09269

open Cslib.Orthogonal hiding segment

/-- Along any walk in `G`, if a predicate holds at the start and fails at the end, some edge of
the walk crosses the boundary. -/
private theorem exists_crossing_edge_of_walk {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {u v : V} (w : G.Walk u v) (hu : P u) (hv : ¬P v) :
    ∃ a b, G.Adj a b ∧ P a ∧ ¬P b := by
  induction w with
  | nil => exact False.elim (hv hu)
  | cons hadj rest ih =>
    rename_i a b c
    by_cases hb : P b
    · exact ih hb hv
    · exact ⟨a, b, hadj, hu, hb⟩

/-- Every `ℤ`-valued function on `TernaryNode (l + 1)` attains both its minimum and maximum. -/
private theorem exists_min_max_ternary {l : ℕ} (f : TernaryNode (l + 1) → ℤ) :
    ∃ (uMin uMax : TernaryNode (l + 1)),
      ∀ u : TernaryNode (l + 1), f uMin ≤ f u ∧ f u ≤ f uMax := by
  classical
  have hne : (Finset.univ : Finset (TernaryNode (l + 1))).Nonempty := ⟨.root, Finset.mem_univ _⟩
  obtain ⟨uMin, _, hmin⟩ := Finset.exists_min_image Finset.univ f hne
  obtain ⟨uMax, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
  exact ⟨uMin, uMax, fun u => ⟨hmin u (Finset.mem_univ u), hmax u (Finset.mem_univ u)⟩⟩

/-- Every vertex of a child subtree whose child lies left of the root has `x < x_r`. -/
private theorem left_subtree_strict_left {l w h : ℕ}
    (D : StraightLineOrthogonalDrawing (l + 2) w h)
    (hsep : HasSubtreeSeparation D) (hray : HasEmptyTopRay D)
    {dL dB : Fin 3} (hdLB : dL ≠ dB)
    (hL : (D.pos (.child dL .root)).1 < (D.pos .root).1 ∧
          (D.pos (.child dL .root)).2 = (D.pos .root).2)
    (hB : (D.pos (.child dB .root)).1 = (D.pos .root).1 ∧
          (D.pos (.child dB .root)).2 < (D.pos .root).2) :
    ∀ u : TernaryNode (l + 1), (D.pos (.child dL u)).1 < (D.pos .root).1 := by
  have hsep' := (hasSubtreeSeparation_iff D).1 hsep
  have hray' := (hasEmptyTopRay_iff D).1 hray
  intro u
  by_contra hge
  push Not at hge
  obtain ⟨w_walk⟩ := completeTernaryTree_reachable_root u
  obtain ⟨a, b, hadj, ha, hb⟩ := exists_crossing_edge_of_walk
    (P := fun t => (D.pos (.child dL t)).1 < (D.pos .root).1) w_walk hL.1 (by omega)
  push Not at hb
  have hadj2 : (completeTernaryTree (l + 2)).Adj (.child dL a) (.child dL b) :=
    (completeTernaryTree_adj_child_child dL dL a b).2 ⟨rfl, hadj⟩
  have hysame : (D.pos (.child dL a)).2 = (D.pos (.child dL b)).2 := by
    rcases (D.edgeAxisAligned _ _ hadj2).1 with hx | hy
    · omega
    · exact hy
  let ystar := (D.pos (.child dL a)).2
  have hmem_ab : realPoint ((D.pos .root).1, ystar) ∈
      Cslib.Orthogonal.segment (D.pos (.child dL a)) (D.pos (.child dL b)) := by
    rw [realPoint_mem_segment_iff (Or.inr hysame)]
    dsimp [ystar]; omega
  have hle_yr : ystar ≤ (D.pos .root).2 := by
    have := hray'.2 _ _ hadj2 _ hmem_ab rfl
    dsimp [realPoint] at this
    exact_mod_cast this
  have hlt_yr : ystar < (D.pos .root).2 := by
    rcases lt_or_eq_of_le hle_yr with hlt | heq
    · exact hlt
    · exfalso
      have hrmem : realPoint (D.pos .root) ∈
          Cslib.Orthogonal.segment (D.pos (.child dL a)) (D.pos (.child dL b)) := by
        have hpt : ((D.pos .root).1, ystar) = D.pos .root := Prod.ext rfl heq
        rwa [hpt] at hmem_ab
      rcases D.edgeAvoidsVertex _ _ .root hadj2 hrmem with h | h <;> cases h
  have hlt_yB : ystar < (D.pos (.child dB .root)).2 := by
    by_contra hgeB
    push Not at hgeB
    have hadjB : (completeTernaryTree (l + 2)).Adj .root (.child dB .root) :=
      (completeTernaryTree_adj_root_child dB .root).2 rfl
    have hmem_B : realPoint ((D.pos .root).1, ystar) ∈
        Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dB .root)) := by
      rw [realPoint_mem_segment_iff (Or.inl hB.1.symm)]
      omega
    have hne : s(TernaryNode.child dL a, TernaryNode.child dL b) ≠
        s(TernaryNode.root, TernaryNode.child dB .root) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
    obtain ⟨x, hx1, hx2, _⟩ := D.edgeContacts _ _ _ _ hadj2 hadjB hne _ hmem_ab hmem_B
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h
    · exact hdLB rfl
    · exact hdLB rfl
  have hdisj : ∀ v : TernaryNode (l + 2),
      ¬(IsDescendant (.child dL .root) v ∧ IsDescendant (.child dB .root) v) := by
    intro v ⟨h1, h2⟩
    cases v with
    | root => exact h1
    | child dv _ =>
      rw [isDescendant_child_child_iff] at h1 h2; exact hdLB (h1.1.trans h2.1.symm)
  have hB_in_L : InSubtreeBBox D.pos (.child dL .root) (D.pos (.child dB .root)) :=
    (inSubtreeBBox_iff _ _ _).2
      ⟨⟨.child dL .root, isDescendant_refl _, by omega⟩,
       ⟨.child dL b, ⟨rfl, trivial⟩, by omega⟩,
       ⟨.child dL a, ⟨rfl, trivial⟩, by omega⟩,
       ⟨.child dL .root, isDescendant_refl _, by omega⟩⟩
  exact hsep' _ _ hdisj (D.pos (.child dB .root))
    ⟨hB_in_L, mem_inSubtreeBBox_of_descendant D.pos (isDescendant_refl _)⟩

/-- Symmetrically, every vertex of a child subtree whose child lies right of the root has
`x > x_r`. -/
private theorem right_subtree_strict_right {l w h : ℕ}
    (D : StraightLineOrthogonalDrawing (l + 2) w h)
    (hsep : HasSubtreeSeparation D) (hray : HasEmptyTopRay D)
    {dR dB : Fin 3} (hdRB : dR ≠ dB)
    (hR : (D.pos .root).1 < (D.pos (.child dR .root)).1 ∧
          (D.pos (.child dR .root)).2 = (D.pos .root).2)
    (hB : (D.pos (.child dB .root)).1 = (D.pos .root).1 ∧
          (D.pos (.child dB .root)).2 < (D.pos .root).2) :
    ∀ u : TernaryNode (l + 1), (D.pos .root).1 < (D.pos (.child dR u)).1 := by
  have hsep' := (hasSubtreeSeparation_iff D).1 hsep
  have hray' := (hasEmptyTopRay_iff D).1 hray
  intro u
  by_contra hle
  push Not at hle
  obtain ⟨w_walk⟩ := completeTernaryTree_reachable_root u
  obtain ⟨a, b, hadj, ha, hb⟩ := exists_crossing_edge_of_walk
    (P := fun t => (D.pos .root).1 < (D.pos (.child dR t)).1) w_walk hR.1 (by omega)
  push Not at hb
  have hadj2 : (completeTernaryTree (l + 2)).Adj (.child dR a) (.child dR b) :=
    (completeTernaryTree_adj_child_child dR dR a b).2 ⟨rfl, hadj⟩
  have hysame : (D.pos (.child dR a)).2 = (D.pos (.child dR b)).2 := by
    rcases (D.edgeAxisAligned _ _ hadj2).1 with hx | hy
    · omega
    · exact hy
  let ystar := (D.pos (.child dR a)).2
  have hmem_ab : realPoint ((D.pos .root).1, ystar) ∈
      Cslib.Orthogonal.segment (D.pos (.child dR a)) (D.pos (.child dR b)) := by
    rw [realPoint_mem_segment_iff (Or.inr hysame)]
    dsimp [ystar]; omega
  have hle_yr : ystar ≤ (D.pos .root).2 := by
    have := hray'.2 _ _ hadj2 _ hmem_ab rfl
    dsimp [realPoint] at this
    exact_mod_cast this
  have hlt_yr : ystar < (D.pos .root).2 := by
    rcases lt_or_eq_of_le hle_yr with hlt | heq
    · exact hlt
    · exfalso
      have hrmem : realPoint (D.pos .root) ∈
          Cslib.Orthogonal.segment (D.pos (.child dR a)) (D.pos (.child dR b)) := by
        have hpt : ((D.pos .root).1, ystar) = D.pos .root := Prod.ext rfl heq
        rwa [hpt] at hmem_ab
      rcases D.edgeAvoidsVertex _ _ .root hadj2 hrmem with h | h <;> cases h
  have hlt_yB : ystar < (D.pos (.child dB .root)).2 := by
    by_contra hgeB
    push Not at hgeB
    have hadjB : (completeTernaryTree (l + 2)).Adj .root (.child dB .root) :=
      (completeTernaryTree_adj_root_child dB .root).2 rfl
    have hmem_B : realPoint ((D.pos .root).1, ystar) ∈
        Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dB .root)) := by
      rw [realPoint_mem_segment_iff (Or.inl hB.1.symm)]
      omega
    have hne : s(TernaryNode.child dR a, TernaryNode.child dR b) ≠
        s(TernaryNode.root, TernaryNode.child dB .root) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
    obtain ⟨x, hx1, hx2, _⟩ := D.edgeContacts _ _ _ _ hadj2 hadjB hne _ hmem_ab hmem_B
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h
    · exact hdRB rfl
    · exact hdRB rfl
  have hdisj : ∀ v : TernaryNode (l + 2),
      ¬(IsDescendant (.child dR .root) v ∧ IsDescendant (.child dB .root) v) := by
    intro v ⟨h1, h2⟩
    cases v with
    | root => exact h1
    | child dv _ =>
      rw [isDescendant_child_child_iff] at h1 h2; exact hdRB (h1.1.trans h2.1.symm)
  have hB_in_R : InSubtreeBBox D.pos (.child dR .root) (D.pos (.child dB .root)) :=
    (inSubtreeBBox_iff _ _ _).2
      ⟨⟨.child dR b, ⟨rfl, trivial⟩, by omega⟩,
       ⟨.child dR .root, isDescendant_refl _, by omega⟩,
       ⟨.child dR a, ⟨rfl, trivial⟩, by omega⟩,
       ⟨.child dR .root, isDescendant_refl _, by omega⟩⟩
  exact hsep' _ _ hdisj (D.pos (.child dB .root))
    ⟨hB_in_R, mem_inSubtreeBBox_of_descendant D.pos (isDescendant_refl _)⟩

/-- Every vertex of the bottom child subtree has `y < y_r` (uses only subtree separation and
left/right/bottom children, without requiring an empty top ray). -/
private theorem bottom_subtree_strict_below {l w h : ℕ}
    (D : StraightLineOrthogonalDrawing (l + 2) w h)
    (hsep : HasSubtreeSeparation D)
    {dL dR dB : Fin 3} (hdLB : dL ≠ dB) (hdRB : dR ≠ dB)
    (hL : (D.pos (.child dL .root)).1 < (D.pos .root).1 ∧
          (D.pos (.child dL .root)).2 = (D.pos .root).2)
    (hR : (D.pos .root).1 < (D.pos (.child dR .root)).1 ∧
          (D.pos (.child dR .root)).2 = (D.pos .root).2)
    (hB : (D.pos (.child dB .root)).1 = (D.pos .root).1 ∧
          (D.pos (.child dB .root)).2 < (D.pos .root).2) :
    ∀ u : TernaryNode (l + 1), (D.pos (.child dB u)).2 < (D.pos .root).2 := by
  have hsep' := (hasSubtreeSeparation_iff D).1 hsep
  intro u
  by_contra hge
  push Not at hge
  obtain ⟨w_walk⟩ := completeTernaryTree_reachable_root u
  obtain ⟨a, b, hadj, ha, hb⟩ := exists_crossing_edge_of_walk
    (P := fun t => (D.pos (.child dB t)).2 < (D.pos .root).2) w_walk hB.2 (by omega)
  push Not at hb
  have hadj2 : (completeTernaryTree (l + 2)).Adj (.child dB a) (.child dB b) :=
    (completeTernaryTree_adj_child_child dB dB a b).2 ⟨rfl, hadj⟩
  have hxsame : (D.pos (.child dB a)).1 = (D.pos (.child dB b)).1 := by
    rcases (D.edgeAxisAligned _ _ hadj2).1 with hx | hy
    · exact hx
    · omega
  let xstar := (D.pos (.child dB a)).1
  have hmem_ab : realPoint (xstar, (D.pos .root).2) ∈
      Cslib.Orthogonal.segment (D.pos (.child dB a)) (D.pos (.child dB b)) := by
    rw [realPoint_mem_segment_iff (Or.inl hxsame)]
    dsimp [xstar]; omega
  have hnot_L : ¬((D.pos (.child dL .root)).1 ≤ xstar ∧ xstar ≤ (D.pos .root).1) := by
    rintro ⟨h1, h2⟩
    have hadjL : (completeTernaryTree (l + 2)).Adj .root (.child dL .root) :=
      (completeTernaryTree_adj_root_child dL .root).2 rfl
    have hmem_L : realPoint (xstar, (D.pos .root).2) ∈
        Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dL .root)) := by
      rw [realPoint_mem_segment_iff (Or.inr hL.2.symm)]
      omega
    have hne : s(TernaryNode.child dB a, TernaryNode.child dB b) ≠
        s(TernaryNode.root, TernaryNode.child dL .root) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
    obtain ⟨x, hx1, hx2, _⟩ := D.edgeContacts _ _ _ _ hadj2 hadjL hne _ hmem_ab hmem_L
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h
    · exact hdLB rfl
    · exact hdLB rfl
  have hnot_R : ¬((D.pos .root).1 ≤ xstar ∧ xstar ≤ (D.pos (.child dR .root)).1) := by
    rintro ⟨h1, h2⟩
    have hadjR : (completeTernaryTree (l + 2)).Adj .root (.child dR .root) :=
      (completeTernaryTree_adj_root_child dR .root).2 rfl
    have hmem_R : realPoint (xstar, (D.pos .root).2) ∈
        Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dR .root)) := by
      rw [realPoint_mem_segment_iff (Or.inr hR.2.symm)]
      omega
    have hne : s(TernaryNode.child dB a, TernaryNode.child dB b) ≠
        s(TernaryNode.root, TernaryNode.child dR .root) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
    obtain ⟨x, hx1, hx2, _⟩ := D.edgeContacts _ _ _ _ hadj2 hadjR hne _ hmem_ab hmem_R
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> cases h
    · exact hdRB rfl
    · exact hdRB rfl
  have hcase : xstar < (D.pos (.child dL .root)).1 ∨ (D.pos (.child dR .root)).1 < xstar := by
    omega
  rcases hcase with hltL | hgtR
  · have hdisj : ∀ v : TernaryNode (l + 2),
        ¬(IsDescendant (.child dB .root) v ∧ IsDescendant (.child dL .root) v) := by
      intro v ⟨h1, h2⟩
      cases v with
      | root => exact h1
      | child dv _ =>
        rw [isDescendant_child_child_iff] at h1 h2; exact hdLB (h2.1.trans h1.1.symm)
    have hL_in_B : InSubtreeBBox D.pos (.child dB .root) (D.pos (.child dL .root)) :=
      (inSubtreeBBox_iff _ _ _).2
        ⟨⟨.child dB a, ⟨rfl, trivial⟩, by omega⟩,
         ⟨.child dB .root, isDescendant_refl _, by omega⟩,
         ⟨.child dB .root, isDescendant_refl _, by omega⟩,
         ⟨.child dB b, ⟨rfl, trivial⟩, by omega⟩⟩
    exact hsep' _ _ hdisj (D.pos (.child dL .root))
      ⟨hL_in_B, mem_inSubtreeBBox_of_descendant D.pos (isDescendant_refl _)⟩
  · have hdisj : ∀ v : TernaryNode (l + 2),
        ¬(IsDescendant (.child dB .root) v ∧ IsDescendant (.child dR .root) v) := by
      intro v ⟨h1, h2⟩
      cases v with
      | root => exact h1
      | child dv _ =>
        rw [isDescendant_child_child_iff] at h1 h2; exact hdRB (h2.1.trans h1.1.symm)
    have hR_in_B : InSubtreeBBox D.pos (.child dB .root) (D.pos (.child dR .root)) :=
      (inSubtreeBBox_iff _ _ _).2
        ⟨⟨.child dB .root, isDescendant_refl _, by omega⟩,
         ⟨.child dB a, ⟨rfl, trivial⟩, by omega⟩,
         ⟨.child dB .root, isDescendant_refl _, by omega⟩,
         ⟨.child dB b, ⟨rfl, trivial⟩, by omega⟩⟩
    exact hsep' _ _ hdisj (D.pos (.child dR .root))
      ⟨hR_in_B, mem_inSubtreeBBox_of_descendant D.pos (isDescendant_refl _)⟩

/-- The three children of the root of a straight-line orthogonal drawing with empty top ray occupy
distinct cardinal directions: left, right, and below the root. -/
private theorem root_children_directions {l w h : ℕ}
    (D : StraightLineOrthogonalDrawing (l + 2) w h) (hray : HasEmptyTopRay D) :
    ∃ dL dR dB : Fin 3, dL ≠ dR ∧ dL ≠ dB ∧ dR ≠ dB ∧
      ((D.pos (.child dL .root)).1 < (D.pos .root).1 ∧
        (D.pos (.child dL .root)).2 = (D.pos .root).2) ∧
      ((D.pos .root).1 < (D.pos (.child dR .root)).1 ∧
        (D.pos (.child dR .root)).2 = (D.pos .root).2) ∧
      ((D.pos (.child dB .root)).1 = (D.pos .root).1 ∧
        (D.pos (.child dB .root)).2 < (D.pos .root).2) := by
  have hray' := (hasEmptyTopRay_iff D).1 hray
  let dirOf (d : Fin 3) : Fin 3 :=
    if (D.pos (.child d .root)).1 < (D.pos .root).1 then 0
    else if (D.pos .root).1 < (D.pos (.child d .root)).1 then 1
    else 2
  have hchar : ∀ d : Fin 3,
      (dirOf d = 0 → (D.pos (.child d .root)).1 < (D.pos .root).1 ∧
          (D.pos (.child d .root)).2 = (D.pos .root).2) ∧
      (dirOf d = 1 → (D.pos .root).1 < (D.pos (.child d .root)).1 ∧
          (D.pos (.child d .root)).2 = (D.pos .root).2) ∧
      (dirOf d = 2 → (D.pos (.child d .root)).1 = (D.pos .root).1 ∧
          (D.pos (.child d .root)).2 < (D.pos .root).2) := by
    intro d
    have hadj : (completeTernaryTree (l + 2)).Adj .root (.child d .root) :=
      (completeTernaryTree_adj_root_child d .root).2 rfl
    have hnotup : ¬((D.pos (.child d .root)).1 = (D.pos .root).1 ∧
        (D.pos .root).2 < (D.pos (.child d .root)).2) :=
      hray'.1 (.child d .root) (by rintro ⟨⟩)
    rcases D.edgeAxisAligned _ _ hadj with ⟨hx | hy, hne⟩
    · have hne2 : (D.pos (.child d .root)).2 ≠ (D.pos .root).2 :=
        fun h => hne (Prod.ext hx h.symm)
      have hlt : (D.pos (.child d .root)).2 < (D.pos .root).2 := by omega
      have hdir : dirOf d = 2 := by dsimp [dirOf]; split_ifs <;> omega
      rw [hdir]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨hx.symm, hlt⟩⟩
    · have hne1 : (D.pos (.child d .root)).1 ≠ (D.pos .root).1 :=
        fun h => hne (Prod.ext h.symm hy)
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hdir : dirOf d = 0 := by dsimp [dirOf]; simp [hlt]
        rw [hdir]
        exact ⟨fun _ => ⟨hlt, hy.symm⟩, fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
      · have hdir : dirOf d = 1 := by
          dsimp [dirOf]; split_ifs <;> omega
        rw [hdir]
        exact ⟨fun h => absurd h (by decide), fun _ => ⟨hgt, hy.symm⟩,
          fun h => absurd h (by decide)⟩
  have hinj : Function.Injective dirOf := by
    intro d₁ d₂ hEq
    by_contra hne
    have h1 := hchar d₁; have h2 := hchar d₂
    have hadj1 : (completeTernaryTree (l + 2)).Adj .root (.child d₁ .root) :=
      (completeTernaryTree_adj_root_child d₁ .root).2 rfl
    have hadj2 : (completeTernaryTree (l + 2)).Adj .root (.child d₂ .root) :=
      (completeTernaryTree_adj_root_child d₂ .root).2 rfl
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 (dirOf d₁) with hd | hd | hd
    · obtain ⟨hx1, hy1⟩ := h1.1 hd; obtain ⟨hx2, hy2⟩ := h2.1 (hEq.symm.trans hd)
      rcases le_total (D.pos (.child d₁ .root)).1 (D.pos (.child d₂ .root)).1 with hle | hle
      · have hmem : realPoint (D.pos (.child d₂ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₁ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inr hy1.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj1 hmem with h | h <;> cases h; exact hne rfl
      · have hmem : realPoint (D.pos (.child d₁ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₂ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inr hy2.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj2 hmem with h | h <;> cases h; exact hne rfl
    · obtain ⟨hx1, hy1⟩ := h1.2.1 hd; obtain ⟨hx2, hy2⟩ := h2.2.1 (hEq.symm.trans hd)
      rcases le_total (D.pos (.child d₁ .root)).1 (D.pos (.child d₂ .root)).1 with hle | hle
      · have hmem : realPoint (D.pos (.child d₁ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₂ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inr hy2.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj2 hmem with h | h <;> cases h; exact hne rfl
      · have hmem : realPoint (D.pos (.child d₂ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₁ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inr hy1.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj1 hmem with h | h <;> cases h; exact hne rfl
    · obtain ⟨hx1, hy1⟩ := h1.2.2 hd; obtain ⟨hx2, hy2⟩ := h2.2.2 (hEq.symm.trans hd)
      rcases le_total (D.pos (.child d₁ .root)).2 (D.pos (.child d₂ .root)).2 with hle | hle
      · have hmem : realPoint (D.pos (.child d₂ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₁ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inl hx1.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj1 hmem with h | h <;> cases h; exact hne rfl
      · have hmem : realPoint (D.pos (.child d₁ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₂ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inl hx2.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj2 hmem with h | h <;> cases h; exact hne rfl
  have hsurj : Function.Surjective dirOf := Finite.injective_iff_surjective.1 hinj
  obtain ⟨dL, hdL⟩ := hsurj 0
  obtain ⟨dR, hdR⟩ := hsurj 1
  obtain ⟨dB, hdB⟩ := hsurj 2
  refine ⟨dL, dR, dB, fun h => by rw [h, hdR] at hdL; exact absurd hdL (by decide),
    fun h => by rw [h, hdB] at hdL; exact absurd hdL (by decide),
    fun h => by rw [h, hdB] at hdR; exact absurd hdR (by decide),
    (hchar dL).1 hdL, (hchar dR).2.1 hdR, (hchar dB).2.2 hdB⟩

/-- Restricting a drawing of `T_{l+2}` to a child subtree via an axis-preserving grid motion
yields a valid subtree-separated drawing of `T_{l+1}`. -/
private def restrictChildDrawing {l w h w' h' : ℕ}
    (D : StraightLineOrthogonalDrawing (l + 2) w h)
    (hsep : HasSubtreeSeparation D)
    (d : Fin 3) (M : GridMotion)
    (hinGrid' : ∀ u : TernaryNode (l + 1),
      0 ≤ (M.toPoint (D.pos (.child d u))).1 ∧ (M.toPoint (D.pos (.child d u))).1 < w' ∧
      0 ≤ (M.toPoint (D.pos (.child d u))).2 ∧ (M.toPoint (D.pos (.child d u))).2 < h')
    (hbbox : ∀ (a : TernaryNode (l + 1)) (q : Point),
      InSubtreeBBox (fun u => M.toPoint (D.pos (.child d u))) a q →
      InSubtreeBBox (fun u => D.pos (.child d u)) a (M.invPoint q)) :
    { D' : StraightLineOrthogonalDrawing (l + 1) w' h' //
      D'.pos = (fun u => M.toPoint (D.pos (.child d u))) ∧ HasSubtreeSeparation D' } := by
  let D' : StraightLineOrthogonalDrawing (l + 1) w' h' :=
    { pos := fun u => M.toPoint (D.pos (.child d u))
      inGrid := hinGrid'
      injective := fun u v h => by have h1 := D.injective (M.injective h); cases h1; rfl
      edgeAxisAligned := fun u v hadj =>
        M.preservesAxisAligned _ _ (D.edgeAxisAligned _ _
          ((completeTernaryTree_adj_child_child d d u v).2 ⟨rfl, hadj⟩))
      edgeAvoidsVertex := fun u v x hadj hx => by
        have hadj2 := (completeTernaryTree_adj_child_child d d u v).2 ⟨rfl, hadj⟩
        rcases D.edgeAvoidsVertex _ _ (.child d x) hadj2 (M.realPoint_mem_segment_iff.1 hx) with
          h | h <;> cases h
        · exact Or.inl rfl
        · exact Or.inr rfl
      edgeContacts := fun u₁ v₁ u₂ v₂ h₁ h₂ hne p hp₁ hp₂ => by
        have h₁' := (completeTernaryTree_adj_child_child d d u₁ v₁).2 ⟨rfl, h₁⟩
        have h₂' := (completeTernaryTree_adj_child_child d d u₂ v₂).2 ⟨rfl, h₂⟩
        have hne' : s(TernaryNode.child d u₁, TernaryNode.child d v₁) ≠
            s(TernaryNode.child d u₂, TernaryNode.child d v₂) := by
          rw [ne_eq, Sym2.eq_iff] at hne ⊢
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> cases h1 <;> cases h2
          · exact hne (Or.inl ⟨rfl, rfl⟩)
          · exact hne (Or.inr ⟨rfl, rfl⟩)
        obtain ⟨x, hx₁, hx₂, hpx⟩ := D.edgeContacts _ _ _ _ h₁' h₂' hne' (M.invReal p)
          (M.mem_segment_iff.1 hp₁) (M.mem_segment_iff.1 hp₂)
        have hpx' : p = M.toReal (realPoint (D.pos x)) := by
          calc p = M.toReal (M.invReal p) := (M.right_inv_real p).symm
            _ = M.toReal (realPoint (D.pos x)) := by rw [hpx]
        rcases hx₁ with rfl | rfl
        · rcases hx₂ with h | h <;> cases h
          · exact ⟨u₁, Or.inl rfl, Or.inl rfl, hpx'.trans (M.compat _)⟩
          · exact ⟨u₁, Or.inl rfl, Or.inr rfl, hpx'.trans (M.compat _)⟩
        · rcases hx₂ with h | h <;> cases h
          · exact ⟨v₁, Or.inr rfl, Or.inl rfl, hpx'.trans (M.compat _)⟩
          · exact ⟨v₁, Or.inr rfl, Or.inr rfl, hpx'.trans (M.compat _)⟩ }
  refine ⟨D', rfl, (hasSubtreeSeparation_iff D').2 ?_⟩
  intro a b hdisj q ⟨ha, hb⟩
  have lift : ∀ (c : TernaryNode (l + 1)) (r : Point),
      InSubtreeBBox (fun u => D.pos (.child d u)) c r → InSubtreeBBox D.pos (.child d c) r := by
    intro c r hcr
    rcases (inSubtreeBBox_iff _ _ _).1 hcr with
      ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
    exact (inSubtreeBBox_iff _ _ _).2
      ⟨⟨.child d u₁, ⟨rfl, hu₁⟩, h₁⟩, ⟨.child d u₂, ⟨rfl, hu₂⟩, h₂⟩,
       ⟨.child d u₃, ⟨rfl, hu₃⟩, h₃⟩, ⟨.child d u₄, ⟨rfl, hu₄⟩, h₄⟩⟩
  have hdisj2 : ∀ v : TernaryNode (l + 2),
      ¬(IsDescendant (.child d a) v ∧ IsDescendant (.child d b) v) := by
    intro v ⟨h1, h2⟩
    cases v with
    | root => exact h1
    | child dv w => rw [isDescendant_child_child_iff] at h1 h2; exact hdisj w ⟨h1.2, h2.2⟩
  exact (hasSubtreeSeparation_iff D).1 hsep (.child d a) (.child d b) hdisj2 (M.invPoint q)
    ⟨lift a _ (hbbox a q ha), lift b _ (hbbox b q hb)⟩

/-- Pure integer-arithmetic combination step for `exists_sym12_le_extents`: given plans for the
left, right, and bottom child subtrees bounded by their bounding-box extents, combines them via
Construction 1 or 2 into a plan for the parent within `(L, R, H)`. -/
private theorem combine_sym12_extents {l : ℕ} (pL pR pB : Sym12Plan (l + 1))
    {L R H : ℕ} {yMin xr yr xMinL xMaxL yMinL yMaxL xMinR xMaxR yMinR yMaxR
      xMinB xMaxB yMinB yMaxB : ℤ}
    (hLx_ord : xMinL ≤ xMaxL ∧ xMaxL < xr)
    (hLy_ord : yMinL ≤ yr ∧ yr ≤ yMaxL)
    (hRx_ord : xr < xMinR ∧ xMinR ≤ xMaxR)
    (hRy_ord : yMinR ≤ yr ∧ yr ≤ yMaxR)
    (hBx_ord : xMinB ≤ xr ∧ xr ≤ xMaxB)
    (hBy_ord : yMinB ≤ yMaxB ∧ yMaxB < yr)
    (hpL1 : pL.halfWidth ≤ (yr - yMinL).toNat)
    (hpL2 : pL.halfWidth ≤ (yMaxL - yr).toNat)
    (hpLh : pL.height ≤ (xMaxL - xMinL + 1).toNat)
    (hpR1 : pR.halfWidth ≤ (yr - yMinR).toNat)
    (hpR2 : pR.halfWidth ≤ (yMaxR - yr).toNat)
    (hpRh : pR.height ≤ (xMaxR - xMinR + 1).toNat)
    (hpB1 : pB.halfWidth ≤ (xr - xMinB).toNat)
    (hpB2 : pB.halfWidth ≤ (xMaxB - xr).toNat)
    (hpBh : pB.height ≤ (yMaxB - yMinB + 1).toNat)
    (hsepLB : xMaxL < xMinB ∨ yMaxB < yMinL)
    (hsepRB : xMaxB < xMinR ∨ yMaxB < yMinR)
    (hbLxMin : xr - (L : ℤ) ≤ xMinL) (hbRxMax : xMaxR ≤ xr + (R : ℤ))
    (hbBxMin : xr - (L : ℤ) ≤ xMinB) (hbBxMax : xMaxB ≤ xr + (R : ℤ))
    (hbLyMin : yMin ≤ yMinL) (hbLyMax : yMaxL < yMin + (H : ℤ))
    (hbRyMin : yMin ≤ yMinR) (hbRyMax : yMaxR < yMin + (H : ℤ))
    (hbByMin : yMin ≤ yMinB) :
    ∃ p : Sym12Plan (l + 2), p.halfWidth ≤ L ∧ p.halfWidth ≤ R ∧ p.height ≤ H := by
  rcases hsepLB with hLB_H | hLB_V <;> rcases hsepRB with hRB_H | hRB_V
  · by_cases hle : pL.height ≤ pR.height
    · refine ⟨.c1 pL pB, ?_, ?_, ?_⟩ <;>
        simp only [Sym12Plan.halfWidth_c1, Sym12Plan.height_c1] <;> omega
    · refine ⟨.c1 pR pB, ?_, ?_, ?_⟩ <;>
        simp only [Sym12Plan.halfWidth_c1, Sym12Plan.height_c1] <;> omega
  · by_cases hcmp : pB.halfWidth + pL.height ≤ max pB.halfWidth pR.height
    · refine ⟨.c1 pL pB, ?_, ?_, ?_⟩ <;>
        simp only [Sym12Plan.halfWidth_c1, Sym12Plan.height_c1] <;> omega
    · refine ⟨.c2 pR pB, ?_, ?_, ?_⟩ <;>
        simp only [Sym12Plan.halfWidth_c2, Sym12Plan.height_c2] <;> omega
  · by_cases hcmp : pB.halfWidth + pR.height ≤ max pB.halfWidth pL.height
    · refine ⟨.c1 pR pB, ?_, ?_, ?_⟩ <;>
        simp only [Sym12Plan.halfWidth_c1, Sym12Plan.height_c1] <;> omega
    · refine ⟨.c2 pL pB, ?_, ?_, ?_⟩ <;>
        simp only [Sym12Plan.halfWidth_c2, Sym12Plan.height_c2] <;> omega
  · by_cases hle : pL.height ≤ pR.height
    · refine ⟨.c2 pL pB, ?_, ?_, ?_⟩ <;>
        simp only [Sym12Plan.halfWidth_c2, Sym12Plan.height_c2] <;> omega
    · refine ⟨.c2 pR pB, ?_, ?_, ?_⟩ <;>
        simp only [Sym12Plan.halfWidth_c2, Sym12Plan.height_c2] <;> omega

/-- Core inductive form of Covella–Frati–Patrignani [2021, Lemma 3] (`main.tex:242-246`, repaired):
every subtree-separated drawing of `T_{l+1}` with an empty top ray and left/right/vertical extents
`(L, R, H)` is dominated by a symmetric 1-2 drawing with `halfWidth ≤ min L R` and `height ≤ H`. -/
theorem exists_sym12_le_extents :
    ∀ (l : ℕ) (w h : ℕ) (D : StraightLineOrthogonalDrawing (l + 1) w h),
      HasSubtreeSeparation D → HasEmptyTopRay D →
      ∀ (L R H : ℕ) (yMin : ℤ),
        (∀ v : TernaryNode (l + 1),
          (D.pos .root).1 - (L : ℤ) ≤ (D.pos v).1 ∧ (D.pos v).1 ≤ (D.pos .root).1 + (R : ℤ) ∧
          yMin ≤ (D.pos v).2 ∧ (D.pos v).2 < yMin + (H : ℤ)) →
        ∃ p : Sym12Plan (l + 1), p.halfWidth ≤ L ∧ p.halfWidth ≤ R ∧ p.height ≤ H
  | 0, _, _, D, _, _, L, R, H, yMin, hbox => by
    have hr := hbox .root
    exact ⟨.base, Nat.zero_le L, Nat.zero_le R, by simp; omega⟩
  | l + 1, _, _, D, hsep, hray, L, R, H, yMin, hbox => by
    have hsep' := (hasSubtreeSeparation_iff D).1 hsep
    obtain ⟨dL, dR, dB, _, hdLB, hdRB, hL, hR, hB⟩ := root_children_directions D hray
    have hL_all := left_subtree_strict_left D hsep hray hdLB hL hB
    have hR_all := right_subtree_strict_right D hsep hray hdRB hR hB
    have hB_all := bottom_subtree_strict_below D hsep hdLB hdRB hL hR hB
    obtain ⟨uLxMin, uLxMax, hLx⟩ := exists_min_max_ternary (fun u => (D.pos (.child dL u)).1)
    obtain ⟨uLyMin, uLyMax, hLy⟩ := exists_min_max_ternary (fun u => (D.pos (.child dL u)).2)
    obtain ⟨uRxMin, uRxMax, hRx⟩ := exists_min_max_ternary (fun u => (D.pos (.child dR u)).1)
    obtain ⟨uRyMin, uRyMax, hRy⟩ := exists_min_max_ternary (fun u => (D.pos (.child dR u)).2)
    obtain ⟨uBxMin, uBxMax, hBx⟩ := exists_min_max_ternary (fun u => (D.pos (.child dB u)).1)
    obtain ⟨uByMin, uByMax, hBy⟩ := exists_min_max_ternary (fun u => (D.pos (.child dB u)).2)
    let xMinL := (D.pos (.child dL uLxMin)).1; let xMaxL := (D.pos (.child dL uLxMax)).1
    let yMinL := (D.pos (.child dL uLyMin)).2; let yMaxL := (D.pos (.child dL uLyMax)).2
    let xMinR := (D.pos (.child dR uRxMin)).1; let xMaxR := (D.pos (.child dR uRxMax)).1
    let yMinR := (D.pos (.child dR uRyMin)).2; let yMaxR := (D.pos (.child dR uRyMax)).2
    let xMinB := (D.pos (.child dB uBxMin)).1; let xMaxB := (D.pos (.child dB uBxMax)).1
    let yMinB := (D.pos (.child dB uByMin)).2; let yMaxB := (D.pos (.child dB uByMax)).2
    have hLx_ord : xMinL ≤ xMaxL ∧ xMaxL < (D.pos .root).1 := ⟨(hLx uLxMax).1, hL_all uLxMax⟩
    have hLy_ord : yMinL ≤ (D.pos .root).2 ∧ (D.pos .root).2 ≤ yMaxL :=
      ⟨hL.2 ▸ (hLy .root).1, hL.2 ▸ (hLy .root).2⟩
    have hRx_ord : (D.pos .root).1 < xMinR ∧ xMinR ≤ xMaxR := ⟨hR_all uRxMin, (hRx uRxMax).1⟩
    have hRy_ord : yMinR ≤ (D.pos .root).2 ∧ (D.pos .root).2 ≤ yMaxR :=
      ⟨hR.2 ▸ (hRy .root).1, hR.2 ▸ (hRy .root).2⟩
    have hBx_ord : xMinB ≤ (D.pos .root).1 ∧ (D.pos .root).1 ≤ xMaxB :=
      ⟨hB.1 ▸ (hBx .root).1, hB.1 ▸ (hBx .root).2⟩
    have hBy_ord : yMinB ≤ yMaxB ∧ yMaxB < (D.pos .root).2 := ⟨(hBy uByMax).1, hB_all uByMax⟩
    -- 1. Left child via gridTransposeShift xMinL yMinL
    let wL : ℕ := (yMaxL - yMinL + 1).toNat
    let hL_dim : ℕ := (xMaxL - xMinL + 1).toNat
    let ML := gridTransposeShift xMinL yMinL
    obtain ⟨DL, hDL_pos, hDL_sep⟩ := restrictChildDrawing D hsep dL ML
      (w' := wL) (h' := hL_dim)
      (fun u => by
        have hx := hLx u; have hy := hLy u
        simp only [ML, gridTransposeShift_toPoint, wL, hL_dim]; omega)
      (fun a q hq => (inSubtreeBBox_transposeShift (fun u => D.pos (.child dL u))
        xMinL yMinL a q).1 hq)
    have hDL_ray : HasEmptyTopRay DL := by
      rw [hasEmptyTopRay_iff]
      have hadjL : (completeTernaryTree (l + 2)).Adj .root (.child dL .root) :=
        (completeTernaryTree_adj_root_child dL .root).2 rfl
      constructor
      · intro v hv ⟨hvx, hvy⟩
        rw [hDL_pos] at hvx hvy; simp only [ML, gridTransposeShift_toPoint] at hvx hvy
        have hlt_xr := hL_all v
        have hmem : realPoint (D.pos (.child dL v)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dL .root)) := by
          rw [realPoint_mem_segment_iff (Or.inr hL.2.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadjL hmem with h | h <;> cases h; exact hv rfl
      · intro u v hadj p hp hpx
        rw [hDL_pos] at hp hpx
        have hinv := ML.mem_segment_iff.1 hp
        have hy_eq : (ML.invReal p).2 = ((D.pos .root).2 : ℝ) := by
          simp only [ML, gridTransposeShift_toPoint, gridTransposeShift_invReal] at hpx ⊢
          rw [hL.2] at hpx; push_cast at hpx ⊢; linarith
        by_contra hgt; push Not at hgt
        have hx_gt : ((D.pos (.child dL .root)).1 : ℝ) < (ML.invReal p).1 := by
          rw [hDL_pos] at hgt
          simp only [ML, gridTransposeShift_toPoint, gridTransposeShift_invReal] at hgt ⊢
          push_cast at hgt ⊢; linarith
        have hx_lt : (ML.invReal p).1 < ((D.pos .root).1 : ℝ) := by
          have hb := segment_bounds_int
            ⟨(hLx u).1, (hLx u).2, (hLy u).1, (hLy u).2⟩
            ⟨(hLx v).1, (hLx v).2, (hLy v).1, (hLy v).2⟩ hinv
          exact hb.2.1.trans_lt (by exact_mod_cast hLx_ord.2)
        have hmemL : ML.invReal p ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dL .root)) := by
          have : Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dL .root)) =
              _root_.segment ℝ (((D.pos .root).1 : ℝ), ((D.pos .root).2 : ℝ))
                (((D.pos (.child dL .root)).1 : ℝ), ((D.pos .root).2 : ℝ)) := by
            simp [Cslib.Orthogonal.segment, realPoint, hL.2]
          rw [this, mem_horizontal, Set.mem_uIcc]
          exact ⟨hy_eq, Or.inr ⟨hx_gt.le, hx_lt.le⟩⟩
        have hadj2 := (completeTernaryTree_adj_child_child dL dL u v).2 ⟨rfl, hadj⟩
        have hne : s(TernaryNode.child dL u, TernaryNode.child dL v) ≠
            s(TernaryNode.root, TernaryNode.child dL .root) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
        obtain ⟨x, _, hx2, hpx'⟩ := D.edgeContacts _ _ _ _ hadj2 hadjL hne _ hinv hmemL
        rcases hx2 with rfl | rfl
        · have : (ML.invReal p).1 = ((D.pos .root).1 : ℝ) := congrArg Prod.fst hpx'; linarith
        · have : (ML.invReal p).1 = ((D.pos (.child dL .root)).1 : ℝ) := congrArg Prod.fst hpx'
          linarith
    -- 2. Right child via gridNegTransposeShift xMaxR yMinR
    let wR : ℕ := (yMaxR - yMinR + 1).toNat
    let hR_dim : ℕ := (xMaxR - xMinR + 1).toNat
    let MR := gridNegTransposeShift xMaxR yMinR
    obtain ⟨DR, hDR_pos, hDR_sep⟩ := restrictChildDrawing D hsep dR MR
      (w' := wR) (h' := hR_dim)
      (fun u => by
        have hx := hRx u; have hy := hRy u
        simp only [MR, gridNegTransposeShift_toPoint, wR, hR_dim]; omega)
      (fun a q hq => (inSubtreeBBox_negTransposeShift (fun u => D.pos (.child dR u))
        xMaxR yMinR a q).1 hq)
    have hDR_ray : HasEmptyTopRay DR := by
      rw [hasEmptyTopRay_iff]
      have hadjR : (completeTernaryTree (l + 2)).Adj .root (.child dR .root) :=
        (completeTernaryTree_adj_root_child dR .root).2 rfl
      constructor
      · intro v hv ⟨hvx, hvy⟩
        rw [hDR_pos] at hvx hvy; simp only [MR, gridNegTransposeShift_toPoint] at hvx hvy
        have hgt_xr := hR_all v
        have hmem : realPoint (D.pos (.child dR v)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dR .root)) := by
          rw [realPoint_mem_segment_iff (Or.inr hR.2.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadjR hmem with h | h <;> cases h; exact hv rfl
      · intro u v hadj p hp hpx
        rw [hDR_pos] at hp hpx
        have hinv := MR.mem_segment_iff.1 hp
        have hy_eq : (MR.invReal p).2 = ((D.pos .root).2 : ℝ) := by
          simp only [MR, gridNegTransposeShift_toPoint, gridNegTransposeShift_invReal] at hpx ⊢
          rw [hR.2] at hpx; push_cast at hpx ⊢; linarith
        by_contra hgt; push Not at hgt
        have hx_lt : (MR.invReal p).1 < ((D.pos (.child dR .root)).1 : ℝ) := by
          rw [hDR_pos] at hgt
          simp only [MR, gridNegTransposeShift_toPoint, gridNegTransposeShift_invReal] at hgt ⊢
          push_cast at hgt ⊢
          linarith
        have hx_gt : ((D.pos .root).1 : ℝ) < (MR.invReal p).1 := by
          have hb := segment_bounds_int
            ⟨(hRx u).1, (hRx u).2, (hRy u).1, (hRy u).2⟩
            ⟨(hRx v).1, (hRx v).2, (hRy v).1, (hRy v).2⟩ hinv
          exact (by exact_mod_cast hRx_ord.1 : ((D.pos .root).1 : ℝ) < xMinR).trans_le hb.1
        have hmemR : MR.invReal p ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dR .root)) := by
          have : Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dR .root)) =
              _root_.segment ℝ (((D.pos .root).1 : ℝ), ((D.pos .root).2 : ℝ))
                (((D.pos (.child dR .root)).1 : ℝ), ((D.pos .root).2 : ℝ)) := by
            simp [Cslib.Orthogonal.segment, realPoint, hR.2]
          rw [this, mem_horizontal, Set.mem_uIcc]
          exact ⟨hy_eq, Or.inl ⟨hx_gt.le, hx_lt.le⟩⟩
        have hadj2 := (completeTernaryTree_adj_child_child dR dR u v).2 ⟨rfl, hadj⟩
        have hne : s(TernaryNode.child dR u, TernaryNode.child dR v) ≠
            s(TernaryNode.root, TernaryNode.child dR .root) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
        obtain ⟨x, _, hx2, hpx'⟩ := D.edgeContacts _ _ _ _ hadj2 hadjR hne _ hinv hmemR
        rcases hx2 with rfl | rfl
        · have : (MR.invReal p).1 = ((D.pos .root).1 : ℝ) := congrArg Prod.fst hpx'; linarith
        · have : (MR.invReal p).1 = ((D.pos (.child dR .root)).1 : ℝ) := congrArg Prod.fst hpx'
          linarith
    -- 3. Bottom child via gridTranslate (-xMinB) (-yMinB)
    let wB : ℕ := (xMaxB - xMinB + 1).toNat
    let hB_dim : ℕ := (yMaxB - yMinB + 1).toNat
    let MB := gridTranslate (-xMinB) (-yMinB)
    obtain ⟨DB, hDB_pos, hDB_sep⟩ := restrictChildDrawing D hsep dB MB
      (w' := wB) (h' := hB_dim)
      (fun u => by
        have hx := hBx u; have hy := hBy u
        simp only [MB, gridTranslate_toPoint, wB, hB_dim]; omega)
      (fun a q hq => by
        have h1 := (inSubtreeBBox_translate (fun u => D.pos (.child dB u))
          (-xMinB) (-yMinB) a q).1 hq
        simpa [MB] using h1)
    have hDB_ray : HasEmptyTopRay DB := by
      rw [hasEmptyTopRay_iff]
      have hadjB : (completeTernaryTree (l + 2)).Adj .root (.child dB .root) :=
        (completeTernaryTree_adj_root_child dB .root).2 rfl
      constructor
      · intro v hv ⟨hvx, hvy⟩
        rw [hDB_pos] at hvx hvy; simp only [MB, gridTranslate_toPoint] at hvx hvy
        have hlt_yr := hB_all v
        have hmem : realPoint (D.pos (.child dB v)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dB .root)) := by
          rw [realPoint_mem_segment_iff (Or.inl hB.1.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadjB hmem with h | h <;> cases h; exact hv rfl
      · intro u v hadj p hp hpx
        rw [hDB_pos] at hp hpx
        have hinv := MB.mem_segment_iff.1 hp
        have hx_eq : (MB.invReal p).1 = ((D.pos .root).1 : ℝ) := by
          simp only [MB, gridTranslate_toPoint, gridTranslate_invReal] at hpx ⊢
          rw [hB.1] at hpx; push_cast at hpx ⊢; linarith
        by_contra hgt; push Not at hgt
        have hy_gt : ((D.pos (.child dB .root)).2 : ℝ) < (MB.invReal p).2 := by
          rw [hDB_pos] at hgt
          simp only [MB, gridTranslate_toPoint, gridTranslate_invReal] at hgt ⊢
          push_cast at hgt ⊢; linarith
        have hy_lt : (MB.invReal p).2 < ((D.pos .root).2 : ℝ) := by
          have hb := segment_bounds_int
            ⟨(hBx u).1, (hBx u).2, (hBy u).1, (hBy u).2⟩
            ⟨(hBx v).1, (hBx v).2, (hBy v).1, (hBy v).2⟩ hinv
          exact hb.2.2.2.trans_lt (by exact_mod_cast hBy_ord.2)
        have hmemB : MB.invReal p ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dB .root)) := by
          have : Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child dB .root)) =
              _root_.segment ℝ (((D.pos .root).1 : ℝ), ((D.pos .root).2 : ℝ))
                (((D.pos .root).1 : ℝ), ((D.pos (.child dB .root)).2 : ℝ)) := by
            simp [Cslib.Orthogonal.segment, realPoint, hB.1]
          rw [this, mem_vertical, Set.mem_uIcc]
          exact ⟨hx_eq, Or.inr ⟨hy_gt.le, hy_lt.le⟩⟩
        have hadj2 := (completeTernaryTree_adj_child_child dB dB u v).2 ⟨rfl, hadj⟩
        have hne : s(TernaryNode.child dB u, TernaryNode.child dB v) ≠
            s(TernaryNode.root, TernaryNode.child dB .root) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
        obtain ⟨x, _, hx2, hpx'⟩ := D.edgeContacts _ _ _ _ hadj2 hadjB hne _ hinv hmemB
        rcases hx2 with rfl | rfl
        · have : (MB.invReal p).2 = ((D.pos .root).2 : ℝ) := congrArg Prod.snd hpx'; linarith
        · have : (MB.invReal p).2 = ((D.pos (.child dB .root)).2 : ℝ) := congrArg Prod.snd hpx'
          linarith
    obtain ⟨pL, hpL1, hpL2, hpLh⟩ := exists_sym12_le_extents l wL hL_dim DL hDL_sep hDL_ray
      ((D.pos .root).2 - yMinL).toNat (yMaxL - (D.pos .root).2).toNat hL_dim 0 (fun u => by
        rw [hDL_pos]; have hx := hLx u; have hy := hLy u
        simp only [ML, gridTransposeShift_toPoint, hL_dim]; omega)
    obtain ⟨pR, hpR1, hpR2, hpRh⟩ := exists_sym12_le_extents l wR hR_dim DR hDR_sep hDR_ray
      ((D.pos .root).2 - yMinR).toNat (yMaxR - (D.pos .root).2).toNat hR_dim 0 (fun u => by
        rw [hDR_pos]; have hx := hRx u; have hy := hRy u
        simp only [MR, gridNegTransposeShift_toPoint, hR_dim]; omega)
    obtain ⟨pB, hpB1, hpB2, hpBh⟩ := exists_sym12_le_extents l wB hB_dim DB hDB_sep hDB_ray
      ((D.pos .root).1 - xMinB).toNat (xMaxB - (D.pos .root).1).toNat hB_dim 0 (fun u => by
        rw [hDB_pos]; have hx := hBx u; have hy := hBy u
        simp only [MB, gridTranslate_toPoint, hB_dim]; omega)
    have hsepLB : xMaxL < xMinB ∨ yMaxB < yMinL := by
      by_contra hnot; push Not at hnot
      let q : Point := (max xMinL xMinB, max yMinL yMinB)
      have hqL : InSubtreeBBox D.pos (.child dL .root) q :=
        (inSubtreeBBox_iff _ _ _).2
          ⟨⟨.child dL uLxMin, ⟨rfl, trivial⟩, by dsimp [q, xMinL]; omega⟩,
           ⟨.child dL uLxMax, ⟨rfl, trivial⟩, by dsimp [q, xMaxL]; omega⟩,
           ⟨.child dL uLyMin, ⟨rfl, trivial⟩, by dsimp [q, yMinL]; omega⟩,
           ⟨.child dL uLyMax, ⟨rfl, trivial⟩, by dsimp [q, yMaxL]; omega⟩⟩
      have hqB : InSubtreeBBox D.pos (.child dB .root) q :=
        (inSubtreeBBox_iff _ _ _).2
          ⟨⟨.child dB uBxMin, ⟨rfl, trivial⟩, by dsimp [q, xMinB]; omega⟩,
           ⟨.child dB uBxMax, ⟨rfl, trivial⟩, by dsimp [q, xMaxB]; omega⟩,
           ⟨.child dB uByMin, ⟨rfl, trivial⟩, by dsimp [q, yMinB]; omega⟩,
           ⟨.child dB uByMax, ⟨rfl, trivial⟩, by dsimp [q, yMaxB]; omega⟩⟩
      have hdisj : ∀ v : TernaryNode (l + 2),
      ¬(IsDescendant (.child dL .root) v ∧ IsDescendant (.child dB .root) v) := by
        intro v ⟨h1, h2⟩; cases v with
        | root => exact h1
        | child dv _ =>
          rw [isDescendant_child_child_iff] at h1 h2; exact hdLB (h1.1.trans h2.1.symm)
      exact hsep' _ _ hdisj q ⟨hqL, hqB⟩
    have hsepRB : xMaxB < xMinR ∨ yMaxB < yMinR := by
      by_contra hnot; push Not at hnot
      let q : Point := (max xMinR xMinB, max yMinR yMinB)
      have hqR : InSubtreeBBox D.pos (.child dR .root) q :=
        (inSubtreeBBox_iff _ _ _).2
          ⟨⟨.child dR uRxMin, ⟨rfl, trivial⟩, by dsimp [q, xMinR]; omega⟩,
           ⟨.child dR uRxMax, ⟨rfl, trivial⟩, by dsimp [q, xMaxR]; omega⟩,
           ⟨.child dR uRyMin, ⟨rfl, trivial⟩, by dsimp [q, yMinR]; omega⟩,
           ⟨.child dR uRyMax, ⟨rfl, trivial⟩, by dsimp [q, yMaxR]; omega⟩⟩
      have hqB : InSubtreeBBox D.pos (.child dB .root) q :=
        (inSubtreeBBox_iff _ _ _).2
          ⟨⟨.child dB uBxMin, ⟨rfl, trivial⟩, by dsimp [q, xMinB]; omega⟩,
           ⟨.child dB uBxMax, ⟨rfl, trivial⟩, by dsimp [q, xMaxB]; omega⟩,
           ⟨.child dB uByMin, ⟨rfl, trivial⟩, by dsimp [q, yMinB]; omega⟩,
           ⟨.child dB uByMax, ⟨rfl, trivial⟩, by dsimp [q, yMaxB]; omega⟩⟩
      have hdisj : ∀ v : TernaryNode (l + 2),
      ¬(IsDescendant (.child dR .root) v ∧ IsDescendant (.child dB .root) v) := by
        intro v ⟨h1, h2⟩; cases v with
        | root => exact h1
        | child dv _ =>
          rw [isDescendant_child_child_iff] at h1 h2; exact hdRB (h1.1.trans h2.1.symm)
      exact hsep' _ _ hdisj q ⟨hqR, hqB⟩
    exact combine_sym12_extents pL pR pB hLx_ord hLy_ord hRx_ord hRy_ord hBx_ord hBy_ord
      hpL1 hpL2 hpLh hpR1 hpR2 hpRh hpB1 hpB2 hpBh hsepLB hsepRB
      (hbox (.child dL uLxMin)).1 (hbox (.child dR uRxMax)).2.1
      (hbox (.child dB uBxMin)).1 (hbox (.child dB uBxMax)).2.1
      (hbox (.child dL uLyMin)).2.2.1 (hbox (.child dL uLyMax)).2.2.2
      (hbox (.child dR uRyMin)).2.2.1 (hbox (.child dR uRyMax)).2.2.2
      (hbox (.child dB uByMin)).2.2.1

/-- Repaired Lemma (`main.tex:242-246`; Covella–Frati–Patrignani 2021, Lemma 3):
given any straight-line orthogonal drawing `D` of `T_{l+1}` satisfying the subtree separation
property and having an empty vertical ray above the root, there exists a symmetric 1-2 drawing
whose width and height are both at most those of `D`. -/
theorem exists_sym12_of_subtreeSep_emptyTopRay {l w h : ℕ}
    (D : StraightLineOrthogonalDrawing (l + 1) w h)
    (hsep : HasSubtreeSeparation D) (hray : HasEmptyTopRay D) :
    ∃ p : Sym12Plan (l + 1), p.width ≤ w ∧ p.height ≤ h := by
  have hrg := D.inGrid .root
  let L : ℕ := (D.pos .root).1.toNat
  let R : ℕ := (w - 1) - L
  obtain ⟨p, hpL, hpR, hph⟩ := exists_sym12_le_extents l w h D hsep hray L R h 0 (fun v => by
    have hg := D.inGrid v; dsimp [L, R]; omega)
  exact ⟨p, by
    rw [Sym12Plan.width_eq_two_mul_halfWidth_add_one]; dsimp [L, R] at *; omega, hph⟩

/-- Specialization to `TreeFits (l + 1) w h`: every valid grid size `(w, h)` is dominated by a
symmetric 1-2 drawing. -/
theorem exists_sym12_of_treeFits {l w h : ℕ} (hfit : TreeFits (l + 1) w h) :
    ∃ p : Sym12Plan (l + 1), p.width ≤ w ∧ p.height ≤ h := by
  rcases (treeFits_succ_iff l w h).1 hfit with ⟨_, _, D, hsep, _, hray⟩
  exact exists_sym12_of_subtreeSep_emptyTopRay D hsep hray

/-- Corollary for arbitrary subtree-separated straight-line orthogonal drawings of `T_{l+2}`
(without middle-line or empty-top-ray restrictions, bridging the Abstract to the Lower Bound
Theorem): some symmetric 1-2 drawing of `T_{l+1}` has area at most `w * h`. -/
theorem exists_sym12_pred_area_le_of_subtreeSep {l w h : ℕ}
    (D : StraightLineOrthogonalDrawing (l + 2) w h) (hsep : HasSubtreeSeparation D) :
    ∃ p : Sym12Plan (l + 1), p.width * p.height ≤ w * h := by
  have hsep' := (hasSubtreeSeparation_iff D).1 hsep
  let dir4 (d : Fin 3) : Fin 4 :=
    if (D.pos (.child d .root)).1 < (D.pos .root).1 then 0
    else if (D.pos .root).1 < (D.pos (.child d .root)).1 then 1
    else if (D.pos (.child d .root)).2 < (D.pos .root).2 then 2
    else 3
  have hchar : ∀ d : Fin 3,
      (dir4 d = 0 → (D.pos (.child d .root)).1 < (D.pos .root).1 ∧
          (D.pos (.child d .root)).2 = (D.pos .root).2) ∧
      (dir4 d = 1 → (D.pos .root).1 < (D.pos (.child d .root)).1 ∧
          (D.pos (.child d .root)).2 = (D.pos .root).2) ∧
      (dir4 d = 2 → (D.pos (.child d .root)).1 = (D.pos .root).1 ∧
          (D.pos (.child d .root)).2 < (D.pos .root).2) ∧
      (dir4 d = 3 → (D.pos (.child d .root)).1 = (D.pos .root).1 ∧
          (D.pos .root).2 < (D.pos (.child d .root)).2) := by
    intro d
    have hadj : (completeTernaryTree (l + 2)).Adj .root (.child d .root) :=
      (completeTernaryTree_adj_root_child d .root).2 rfl
    rcases D.edgeAxisAligned _ _ hadj with ⟨hx | hy, hne⟩
    · have hne2 : (D.pos (.child d .root)).2 ≠ (D.pos .root).2 :=
        fun h => hne (Prod.ext hx h.symm)
      rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · have hdir : dir4 d = 2 := by dsimp [dir4]; split_ifs <;> omega
        rw [hdir]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => ⟨hx.symm, hlt⟩, fun h => absurd h (by decide)⟩
      · have hdir : dir4 d = 3 := by dsimp [dir4]; split_ifs <;> omega
        rw [hdir]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => ⟨hx.symm, hgt⟩⟩
    · have hne1 : (D.pos (.child d .root)).1 ≠ (D.pos .root).1 :=
        fun h => hne (Prod.ext h.symm hy)
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hdir : dir4 d = 0 := by dsimp [dir4]; simp [hlt]
        rw [hdir]
        exact ⟨fun _ => ⟨hlt, hy.symm⟩, fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · have hdir : dir4 d = 1 := by dsimp [dir4]; split_ifs <;> omega
        rw [hdir]
        exact ⟨fun h => absurd h (by decide), fun _ => ⟨hgt, hy.symm⟩,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have hinj : Function.Injective dir4 := by
    intro d₁ d₂ hEq
    by_contra hne
    have h1 := hchar d₁; have h2 := hchar d₂
    have hadj1 : (completeTernaryTree (l + 2)).Adj .root (.child d₁ .root) :=
      (completeTernaryTree_adj_root_child d₁ .root).2 rfl
    have hadj2 : (completeTernaryTree (l + 2)).Adj .root (.child d₂ .root) :=
      (completeTernaryTree_adj_root_child d₂ .root).2 rfl
    have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases hfin4 (dir4 d₁) with hd | hd | hd | hd
    · obtain ⟨hx1, hy1⟩ := h1.1 hd; obtain ⟨hx2, hy2⟩ := h2.1 (hEq.symm.trans hd)
      rcases le_total (D.pos (.child d₁ .root)).1 (D.pos (.child d₂ .root)).1 with hle | hle
      · have hmem : realPoint (D.pos (.child d₂ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₁ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inr hy1.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj1 hmem with h | h <;> cases h; exact hne rfl
      · have hmem : realPoint (D.pos (.child d₁ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₂ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inr hy2.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj2 hmem with h | h <;> cases h; exact hne rfl
    · obtain ⟨hx1, hy1⟩ := h1.2.1 hd; obtain ⟨hx2, hy2⟩ := h2.2.1 (hEq.symm.trans hd)
      rcases le_total (D.pos (.child d₁ .root)).1 (D.pos (.child d₂ .root)).1 with hle | hle
      · have hmem : realPoint (D.pos (.child d₁ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₂ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inr hy2.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj2 hmem with h | h <;> cases h; exact hne rfl
      · have hmem : realPoint (D.pos (.child d₂ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₁ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inr hy1.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj1 hmem with h | h <;> cases h; exact hne rfl
    · obtain ⟨hx1, hy1⟩ := h1.2.2.1 hd; obtain ⟨hx2, hy2⟩ := h2.2.2.1 (hEq.symm.trans hd)
      rcases le_total (D.pos (.child d₁ .root)).2 (D.pos (.child d₂ .root)).2 with hle | hle
      · have hmem : realPoint (D.pos (.child d₂ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₁ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inl hx1.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj1 hmem with h | h <;> cases h; exact hne rfl
      · have hmem : realPoint (D.pos (.child d₁ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₂ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inl hx2.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj2 hmem with h | h <;> cases h; exact hne rfl
    · obtain ⟨hx1, hy1⟩ := h1.2.2.2 hd; obtain ⟨hx2, hy2⟩ := h2.2.2.2 (hEq.symm.trans hd)
      rcases le_total (D.pos (.child d₁ .root)).2 (D.pos (.child d₂ .root)).2 with hle | hle
      · have hmem : realPoint (D.pos (.child d₁ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₂ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inl hx2.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj2 hmem with h | h <;> cases h; exact hne rfl
      · have hmem : realPoint (D.pos (.child d₂ .root)) ∈
            Cslib.Orthogonal.segment (D.pos .root) (D.pos (.child d₁ .root)) := by
          rw [realPoint_mem_segment_iff (Or.inl hx1.symm)]; omega
        rcases D.edgeAvoidsVertex _ _ _ hadj1 hmem with h | h <;> cases h; exact hne rfl
  have from_LRB : ∀ (w' h' : ℕ) (D' : StraightLineOrthogonalDrawing (l + 2) w' h'),
      HasSubtreeSeparation D' →
      (∃ dL dR dB : Fin 3, dL ≠ dB ∧ dR ≠ dB ∧
        ((D'.pos (.child dL .root)).1 < (D'.pos .root).1 ∧
          (D'.pos (.child dL .root)).2 = (D'.pos .root).2) ∧
        ((D'.pos .root).1 < (D'.pos (.child dR .root)).1 ∧
          (D'.pos (.child dR .root)).2 = (D'.pos .root).2) ∧
        ((D'.pos (.child dB .root)).1 = (D'.pos .root).1 ∧
          (D'.pos (.child dB .root)).2 < (D'.pos .root).2)) →
      ∃ p : Sym12Plan (l + 1), p.width ≤ w' ∧ p.height ≤ h' := by
    rintro w' h' D' hsep'' ⟨dL, dR, dB, hdLB, hdRB, hL, hR, hB⟩
    have hB_all := bottom_subtree_strict_below D' hsep'' hdLB hdRB hL hR hB
    obtain ⟨DB, hDB_pos, hDB_sep⟩ := restrictChildDrawing D' hsep'' dB (gridTranslate 0 0)
      (w' := w') (h' := h')
      (fun u => by simpa using D'.inGrid (.child dB u))
      (fun a q hq => by
        have h1 := (inSubtreeBBox_translate (fun u => D'.pos (.child dB u)) 0 0 a q).1 hq
        simpa using h1)
    have hDB_ray : HasEmptyTopRay DB := by
      rw [hasEmptyTopRay_iff]
      have hadjB : (completeTernaryTree (l + 2)).Adj .root (.child dB .root) :=
        (completeTernaryTree_adj_root_child dB .root).2 rfl
      constructor
      · intro v hv ⟨hvx, hvy⟩
        rw [hDB_pos] at hvx hvy; simp only [gridTranslate_toPoint] at hvx hvy
        have hlt_yr := hB_all v
        have hmem : realPoint (D'.pos (.child dB v)) ∈
            Cslib.Orthogonal.segment (D'.pos .root) (D'.pos (.child dB .root)) := by
          rw [realPoint_mem_segment_iff (Or.inl hB.1.symm)]; omega
        rcases D'.edgeAvoidsVertex _ _ _ hadjB hmem with h | h <;> cases h; exact hv rfl
      · intro u v hadj p hp hpx
        rw [hDB_pos] at hp hpx
        have hinv := (gridTranslate 0 0).mem_segment_iff.1 hp
        have hx_eq : ((gridTranslate 0 0).invReal p).1 = ((D'.pos .root).1 : ℝ) := by
          simp only [gridTranslate_toPoint, gridTranslate_invReal] at hpx ⊢
          rw [hB.1] at hpx; push_cast at hpx ⊢; linarith
        by_contra hgt; push Not at hgt
        have hy_gt : ((D'.pos (.child dB .root)).2 : ℝ) < ((gridTranslate 0 0).invReal p).2 := by
          rw [hDB_pos] at hgt
          simp only [gridTranslate_toPoint, gridTranslate_invReal] at hgt ⊢
          push_cast at hgt ⊢; linarith
        have hy_lt : ((gridTranslate 0 0).invReal p).2 < ((D'.pos .root).2 : ℝ) := by
          obtain ⟨_, hy⟩ := mem_segment_bounds hinv
          rw [Set.mem_uIcc] at hy
          have hu : ((D'.pos (.child dB u)).2 : ℝ) < ((D'.pos .root).2 : ℝ) := by
            exact_mod_cast hB_all u
          have hv : ((D'.pos (.child dB v)).2 : ℝ) < ((D'.pos .root).2 : ℝ) := by
            exact_mod_cast hB_all v
          exact hy.elim (·.2.trans_lt hv) (·.2.trans_lt hu)
        have hmemB : (gridTranslate 0 0).invReal p ∈
            Cslib.Orthogonal.segment (D'.pos .root) (D'.pos (.child dB .root)) := by
          have : Cslib.Orthogonal.segment (D'.pos .root) (D'.pos (.child dB .root)) =
              _root_.segment ℝ (((D'.pos .root).1 : ℝ), ((D'.pos .root).2 : ℝ))
                (((D'.pos .root).1 : ℝ), ((D'.pos (.child dB .root)).2 : ℝ)) := by
            simp [Cslib.Orthogonal.segment, realPoint, hB.1]
          rw [this, mem_vertical, Set.mem_uIcc]
          exact ⟨hx_eq, Or.inr ⟨hy_gt.le, hy_lt.le⟩⟩
        have hadj2 := (completeTernaryTree_adj_child_child dB dB u v).2 ⟨rfl, hadj⟩
        have hne : s(TernaryNode.child dB u, TernaryNode.child dB v) ≠
            s(TernaryNode.root, TernaryNode.child dB .root) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
        obtain ⟨x, _, hx2, hpx'⟩ := D'.edgeContacts _ _ _ _ hadj2 hadjB hne _ hinv hmemB
        rcases hx2 with rfl | rfl
        · have : ((gridTranslate 0 0).invReal p).2 = ((D'.pos .root).2 : ℝ) :=
            congrArg Prod.snd hpx'
          linarith
        · have : ((gridTranslate 0 0).invReal p).2 = ((D'.pos (.child dB .root)).2 : ℝ) :=
            congrArg Prod.snd hpx'
          linarith
    exact exists_sym12_of_subtreeSep_emptyTopRay DB hDB_sep hDB_ray
  have applyMotion : ∀ (w' h' : ℕ) (M : GridMotion),
      (∀ v, 0 ≤ (M.toPoint (D.pos v)).1 ∧ (M.toPoint (D.pos v)).1 < w' ∧
            0 ≤ (M.toPoint (D.pos v)).2 ∧ (M.toPoint (D.pos v)).2 < h') →
      (∀ a q, InSubtreeBBox (fun v => M.toPoint (D.pos v)) a q →
              InSubtreeBBox D.pos a (M.invPoint q)) →
      { D' : StraightLineOrthogonalDrawing (l + 2) w' h' //
        D'.pos = (fun v => M.toPoint (D.pos v)) ∧ HasSubtreeSeparation D' } := by
    intro w' h' M hg hbb
    let D' : StraightLineOrthogonalDrawing (l + 2) w' h' :=
      { pos := fun v => M.toPoint (D.pos v)
        inGrid := hg
        injective := M.injective.comp D.injective
        edgeAxisAligned := fun u v hadj =>
          M.preservesAxisAligned _ _ (D.edgeAxisAligned u v hadj)
        edgeAvoidsVertex := fun u v x hadj hx =>
          D.edgeAvoidsVertex u v x hadj (M.realPoint_mem_segment_iff.1 hx)
        edgeContacts := fun u₁ v₁ u₂ v₂ h₁ h₂ hne p hp₁ hp₂ => by
          obtain ⟨x, hx₁, hx₂, hpx⟩ := D.edgeContacts u₁ v₁ u₂ v₂ h₁ h₂ hne (M.invReal p)
            (M.mem_segment_iff.1 hp₁) (M.mem_segment_iff.1 hp₂)
          refine ⟨x, hx₁, hx₂, ?_⟩
          calc p = M.toReal (M.invReal p) := (M.right_inv_real p).symm
            _ = M.toReal (realPoint (D.pos x)) := by rw [hpx]
            _ = realPoint (M.toPoint (D.pos x)) := M.compat _ }
    refine ⟨D', rfl, (hasSubtreeSeparation_iff D').2 ?_⟩
    intro a b hdisj q ⟨ha, hb⟩
    exact hsep' a b hdisj (M.invPoint q) ⟨hbb a q ha, hbb b q hb⟩
  have hmiss : ∃ m : Fin 4, ∀ d : Fin 3, dir4 d ≠ m := by
    by_contra hall; push Not at hall
    have hcard := Fintype.card_le_of_surjective dir4 hall
    simp at hcard
  have hmem_other : ∀ m : Fin 4, (∀ d : Fin 3, dir4 d ≠ m) →
      ∀ k : Fin 4, k ≠ m → ∃ d : Fin 3, dir4 d = k := by
    intro m hm k hkm
    let f : Fin 3 → { x : Fin 4 // x ≠ m } := fun d => ⟨dir4 d, hm d⟩
    have hfinj : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
    have hcard_eq : Fintype.card (Fin 3) = Fintype.card { x : Fin 4 // x ≠ m } := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; simp
    have hfsurj := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, hcard_eq⟩).2
    obtain ⟨d, hd⟩ := hfsurj ⟨k, hkm⟩
    exact ⟨d, congrArg Subtype.val hd⟩
  obtain ⟨m, hm⟩ := hmiss
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases hfin4 m with rfl | rfl | rfl | rfl
  · obtain ⟨d1, hd1⟩ := hmem_other 0 hm 1 (by decide)
    obtain ⟨d2, hd2⟩ := hmem_other 0 hm 2 (by decide)
    obtain ⟨d3, hd3⟩ := hmem_other 0 hm 3 (by decide)
    let M' := gridRotCW 0 ((w : ℤ) - 1)
    obtain ⟨D'', hD''pos, hD''sep⟩ := applyMotion h w M'
      (fun v => by have := D.inGrid v; simp only [M', gridRotCW_toPoint]; omega)
      (fun a q hq => (inSubtreeBBox_rotCW D.pos 0 ((w : ℤ) - 1) a q).1 hq)
    obtain ⟨p, hpw, hph⟩ := from_LRB h w D'' hD''sep ⟨d2, d3, d1,
      fun h => by rw [h, hd1] at hd2; exact absurd hd2 (by decide),
      fun h => by rw [h, hd1] at hd3; exact absurd hd3 (by decide),
      by have := (hchar d2).2.2.1 hd2; rw [hD''pos]; simp only [M', gridRotCW_toPoint]; omega,
      by have := (hchar d3).2.2.2 hd3; rw [hD''pos]; simp only [M', gridRotCW_toPoint]; omega,
      by have := (hchar d1).2.1 hd1; rw [hD''pos]; simp only [M', gridRotCW_toPoint]; omega⟩
    exact ⟨p, (Nat.mul_le_mul hpw hph).trans_eq (Nat.mul_comm h w)⟩
  · obtain ⟨d0, hd0⟩ := hmem_other 1 hm 0 (by decide)
    obtain ⟨d2, hd2⟩ := hmem_other 1 hm 2 (by decide)
    obtain ⟨d3, hd3⟩ := hmem_other 1 hm 3 (by decide)
    let M := gridRotCCW ((h : ℤ) - 1) 0
    obtain ⟨D', hD'pos, hD'sep⟩ := applyMotion h w M
      (fun v => by have := D.inGrid v; simp only [M, gridRotCCW_toPoint]; omega)
      (fun a q hq => (inSubtreeBBox_rotCCW D.pos ((h : ℤ) - 1) 0 a q).1 hq)
    obtain ⟨p, hpw, hph⟩ := from_LRB h w D' hD'sep ⟨d3, d2, d0,
      fun h => by rw [h, hd0] at hd3; exact absurd hd3 (by decide),
      fun h => by rw [h, hd0] at hd2; exact absurd hd2 (by decide),
      by have := (hchar d3).2.2.2 hd3; rw [hD'pos]; simp only [M, gridRotCCW_toPoint]; omega,
      by have := (hchar d2).2.2.1 hd2; rw [hD'pos]; simp only [M, gridRotCCW_toPoint]; omega,
      by have := (hchar d0).1 hd0; rw [hD'pos]; simp only [M, gridRotCCW_toPoint]; omega⟩
    exact ⟨p, (Nat.mul_le_mul hpw hph).trans_eq (Nat.mul_comm h w)⟩
  · obtain ⟨d0, hd0⟩ := hmem_other 2 hm 0 (by decide)
    obtain ⟨d1, hd1⟩ := hmem_other 2 hm 1 (by decide)
    obtain ⟨d3, hd3⟩ := hmem_other 2 hm 3 (by decide)
    let M := gridRot180 ((w : ℤ) - 1) ((h : ℤ) - 1)
    obtain ⟨D', hD'pos, hD'sep⟩ := applyMotion w h M
      (fun v => by have := D.inGrid v; simp only [M, gridRot180_toPoint]; omega)
      (fun a q hq => (inSubtreeBBox_rot180 D.pos ((w : ℤ) - 1) ((h : ℤ) - 1) a q).1 hq)
    obtain ⟨p, hpw, hph⟩ := from_LRB w h D' hD'sep ⟨d1, d0, d3,
      fun h => by rw [h, hd3] at hd1; exact absurd hd1 (by decide),
      fun h => by rw [h, hd3] at hd0; exact absurd hd0 (by decide),
      by have := (hchar d1).2.1 hd1; rw [hD'pos]; simp only [M, gridRot180_toPoint]; omega,
      by have := (hchar d0).1 hd0; rw [hD'pos]; simp only [M, gridRot180_toPoint]; omega,
      by have := (hchar d3).2.2.2 hd3; rw [hD'pos]; simp only [M, gridRot180_toPoint]; omega⟩
    exact ⟨p, Nat.mul_le_mul hpw hph⟩
  · obtain ⟨d0, hd0⟩ := hmem_other 3 hm 0 (by decide)
    obtain ⟨d1, hd1⟩ := hmem_other 3 hm 1 (by decide)
    obtain ⟨d2, hd2⟩ := hmem_other 3 hm 2 (by decide)
    obtain ⟨p, hpw, hph⟩ := from_LRB w h D hsep ⟨d0, d1, d2,
      fun h => by rw [h, hd2] at hd0; exact absurd hd0 (by decide),
      fun h => by rw [h, hd2] at hd1; exact absurd hd1 (by decide),
      (hchar d0).1 hd0, (hchar d1).2.1 hd1, (hchar d2).2.2.1 hd2⟩
    exact ⟨p, Nat.mul_le_mul hpw hph⟩

/-! ## Exact Recurrence `N(S_l) = S_{l+1}` (`main.tex:319-322`) -/

/-- Membership in `upperGridSet (l + 1)` is witnessed by a symmetric 1-2 drawing. -/
theorem mem_upperGridSet_iff_sym12 {l : ℕ} {q : ℝ × ℝ} :
    q ∈ upperGridSet (l + 1) ↔
      ∃ p : Sym12Plan (l + 1), (p.width : ℝ) ≤ q.1 ∧ (p.height : ℝ) ≤ q.2 := by
  rw [mem_upperGridSet_iff]
  constructor
  · rintro ⟨w, h, hfit, hw, hh⟩
    obtain ⟨p, hpw, hph⟩ := exists_sym12_of_treeFits hfit
    exact ⟨p, le_trans (by exact_mod_cast hpw) hw, le_trans (by exact_mod_cast hph) hh⟩
  · rintro ⟨p, hw, hh⟩
    exact ⟨p.width, p.height, p.treeFits, hw, hh⟩

/-- Lemma `lemma_N_advance_S` (`main.tex:319-322`): for every positive integer `l ≥ 1`,
`N(S_l) = S_{l+1}`. -/
theorem lemma_N_advance_S {l : ℕ} (hl : 1 ≤ l) :
    advance (upperGridSet l) = upperGridSet (l + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  ext r
  change r ∈ advance (upperGridSet (k + 1)) ↔ r ∈ upperGridSet (k + 2)
  rw [mem_advance_iff, mem_upperGridSet_iff_sym12]
  constructor
  · rintro (⟨p, hp, q, hq, hle⟩ | ⟨p, hp, q, hq, hle⟩)
    · obtain ⟨pl, hpl1, hpl2⟩ := mem_upperGridSet_iff_sym12.1 hp
      obtain ⟨pb, hpb1, hpb2⟩ := mem_upperGridSet_iff_sym12.1 hq
      have hrec := (claim_recursion_formula pl pb).2.2.1
      have hmono := c1Map_mono (show ((pl.width : ℝ), (pl.height : ℝ)) ≤ p from ⟨hpl1, hpl2⟩)
        (show ((pb.width : ℝ), (pb.height : ℝ)) ≤ q from ⟨hpb1, hpb2⟩)
      have hfin := le_trans (hrec ▸ hmono) hle
      exact ⟨.c1 pl pb, hfin.1, hfin.2⟩
    · obtain ⟨pl, hpl1, hpl2⟩ := mem_upperGridSet_iff_sym12.1 hp
      obtain ⟨pb, hpb1, hpb2⟩ := mem_upperGridSet_iff_sym12.1 hq
      have hrec := (claim_recursion_formula pl pb).2.2.2
      have hmono := c2Map_mono (show ((pl.width : ℝ), (pl.height : ℝ)) ≤ p from ⟨hpl1, hpl2⟩)
        (show ((pb.width : ℝ), (pb.height : ℝ)) ≤ q from ⟨hpb1, hpb2⟩)
      have hfin := le_trans (hrec ▸ hmono) hle
      exact ⟨.c2 pl pb, hfin.1, hfin.2⟩
  · rintro ⟨p, hpw, hph⟩
    cases p with
    | c1 pl pb =>
      refine Or.inl ⟨((pl.width : ℝ), (pl.height : ℝ)),
        mem_upperGridSet_iff_sym12.2 ⟨pl, le_rfl, le_rfl⟩,
        ((pb.width : ℝ), (pb.height : ℝ)),
        mem_upperGridSet_iff_sym12.2 ⟨pb, le_rfl, le_rfl⟩, ?_⟩
      rw [← (claim_recursion_formula pl pb).2.2.1]
      exact ⟨hpw, hph⟩
    | c2 pl pb =>
      refine Or.inr ⟨((pl.width : ℝ), (pl.height : ℝ)),
        mem_upperGridSet_iff_sym12.2 ⟨pl, le_rfl, le_rfl⟩,
        ((pb.width : ℝ), (pb.height : ℝ)),
        mem_upperGridSet_iff_sym12.2 ⟨pb, le_rfl, le_rfl⟩, ?_⟩
      rw [← (claim_recursion_formula pl pb).2.2.2]
      exact ⟨hpw, hph⟩

/-- Base level `S_1 = C({(1, 1)})`. -/
theorem upperGridSet_one : upperGridSet 1 = upperClosure ({(1, 1)} : Set (ℝ × ℝ)) := by
  ext p
  change p ∈ upperGridSet 1 ↔ p ∈ upperClosure ({(1, 1)} : Set (ℝ × ℝ))
  rw [mem_upperGridSet_iff_sym12, mem_upperClosure]
  constructor
  · rintro ⟨q, h1, h2⟩
    cases q with
    | base => exact ⟨(1, 1), rfl, by simpa using h1, by simpa using h2⟩
  · rintro ⟨_, rfl, h1, h2⟩
    exact ⟨.base, by simpa using h1, by simpa using h2⟩

/-- Level `2`: `S_2 = C({(3, 2)})` (`main.tex:254, 294-296`). -/
theorem upperGridSet_two : upperGridSet 2 = upperClosure ({(3, 2)} : Set (ℝ × ℝ)) := by
  ext p
  change p ∈ upperGridSet 2 ↔ p ∈ upperClosure ({(3, 2)} : Set (ℝ × ℝ))
  rw [mem_upperGridSet_iff_sym12, mem_upperClosure]
  constructor
  · rintro ⟨q, h1, h2⟩
    cases q with
    | c1 pl pb =>
      cases pl with | base => cases pb with | base =>
        exact ⟨(3, 2), rfl, by simpa using h1, by simpa using h2⟩
    | c2 pl pb =>
      cases pl with | base => cases pb with | base =>
        exact ⟨(3, 2), rfl, by simpa using h1, by simpa using h2⟩
  · rintro ⟨_, rfl, h1, h2⟩
    exact ⟨.c1 .base .base, by simpa using h1, by simpa using h2⟩

end Papers.arxiv_2506_09269
