module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2505_08020.KeyLemma

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Linear Recolouring Diameter Bounds: Stage 1 (Keeping an Unfrozen Vertex)

Formalizes Stage 1 of the proof of Lemma `lem:degreeplus_linearbound` in `arXiv:2505.08020`
(lines 499-528):
- `unfreeze_v_and_v4`: unfreezing a vertex `v_4` at distance `4` from an unfrozen vertex `v` of
  degree `≥ 3` in at most `10` steps while keeping `v` unfrozen.
- `fixVertex_keep_unfrozen`: recolouring a vertex `w` at distance `≥ 5` from an unfrozen vertex
  `v` of degree `≥ 3` to a target colour `b w` in at most `2 * |P| + deg(w) + 25` steps while
  keeping `v` unfrozen and touching only `V(P) ∪ N(v) ∪ (N(w) ∩ a⁻¹(b w))`.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Lemma `\label{lem:degreeplus_linearbound}`, Stage 1 (lines 499-512): `unfreeze_v_and_v4`,
  `fixVertex_keep_unfrozen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section RecoloringHelpers

variable {V α : Type*}

private lemma append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ := List.length_pos_of_ne_nil h₁; have hp₂ := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]; omega

private lemma append_preserve {G : SimpleGraph V} {L : V → Finset α}
    {a b c : G.Coloring α} {s₁ s₂ : List (G.Coloring α)} {P : V → Prop}
    (h₁ : IsListRecoloringSeqFrom L a b s₁) (h₂ : IsListRecoloringSeqFrom L b c s₂)
    (hp₁ : ∀ d ∈ s₁, ∀ z : V, P z → d z = a z) (hp₂ : ∀ d ∈ s₂, ∀ z : V, P z → d z = b z) :
    IsListRecoloringSeqFrom L a c (s₁ ++ s₂.tail) ∧
    (∀ d ∈ s₁ ++ s₂.tail, ∀ z : V, P z → d z = a z) ∧
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  refine ⟨h₁.append h₂, fun d hd z hz ↦ ?_, append_length_sub_one h₁.1.ne_nil h₂.1.ne_nil⟩
  rcases List.mem_append.mp hd with hd1 | hd2
  · exact hp₁ d hd1 z hz
  · exact (hp₂ d (List.mem_of_mem_tail hd2) z hz).trans
      (hp₁ b (List.mem_of_getLast? h₁.1.2.2) z hz)

private lemma respectsList_recolorVertex {G : SimpleGraph V} {L : V → Finset α}
    {a : G.Coloring α} (ha : a.RespectsList L) (u : V) (col : α)
    (hcolL : col ∈ L u) (hnbr : ∀ z : V, G.Adj u z → a z ≠ col) :
    (a.recolorVertex u col hnbr).RespectsList L := fun z ↦ by
  classical
  by_cases hz : z = u
  · subst hz; simpa using hcolL
  · rw [a.recolorVertex_of_ne u col hnbr hz]; exact ha z

private lemma step_seq {G : SimpleGraph V} {L : V → Finset α}
    {a : G.Coloring α} (ha : a.RespectsList L) (u : V) (col : α)
    (hcolL : col ∈ L u) (hnbr : ∀ z : V, G.Adj u z → a z ≠ col) :
    let b := a.recolorVertex u col hnbr
    IsListRecoloringSeqFrom L a b [a, b] ∧ b.RespectsList L ∧
    (∀ d ∈ [a, b], ∀ z : V, z ≠ u → d z = a z) ∧ ([a, b].length - 1 = 1) := by
  refine ⟨IsListRecoloringSeqFrom.of_recolorVertex ha u col hnbr hcolL,
    respectsList_recolorVertex ha u col hcolL hnbr, fun d hd z hz ↦ ?_, rfl⟩
  rcases List.mem_cons.mp hd with rfl | hd'
  · rfl
  · rw [List.mem_singleton.mp hd', a.recolorVertex_of_ne u col hnbr hz]

private lemma append_recolor {G : SimpleGraph V} {L : V → Finset α}
    {a b : G.Coloring α} {s : List (G.Coloring α)} {P : V → Prop}
    (hs : IsListRecoloringSeqFrom L a b s) (hp : ∀ d ∈ s, ∀ z : V, P z → d z = a z)
    (u : V) (col : α) (hcolL : col ∈ L u) (hnbr : ∀ z : V, G.Adj u z → b z ≠ col) (hu : ¬ P u) :
    let c := b.recolorVertex u col hnbr
    IsListRecoloringSeqFrom L a c (s ++ [b, c].tail) ∧ c.RespectsList L ∧
    (∀ d ∈ s ++ [b, c].tail, ∀ z : V, P z → d z = a z) ∧
    (s ++ [b, c].tail).length - 1 = (s.length - 1) + 1 := by
  have hbL := hs.2 b (List.mem_of_getLast? hs.1.2.2)
  obtain ⟨hs2, hcL, hsupp2, _⟩ := step_seq hbL u col hcolL hnbr
  have h12 := append_preserve hs hs2 hp fun d hd z hz ↦ hsupp2 d hd z fun h ↦ hu (h ▸ hz)
  exact ⟨h12.1, hcL, h12.2.1, by omega⟩

private lemma recolor_step_from_unfrozen {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V)
    (hu : IsVertexUnfrozen G L a u) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ c.RespectsList L ∧ c u ≠ a u ∧
      (∀ z : V, z ≠ u → c z = a z) ∧ (∀ d ∈ seq, ∀ z : V, z ≠ u → d z = a z) ∧
      seq.length - 1 ≤ 1 := by
  obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  obtain ⟨hseq, hcL, hsupp, _⟩ := step_seq ha u col hcolL hcolnbr
  exact ⟨_, [a, _], hseq, hcL, by simpa using hcolne,
    fun z hz ↦ a.recolorVertex_of_ne u col hcolnbr hz, hsupp, by simp⟩

private lemma isVertexUnfrozen_of_agree_nbr {G : SimpleGraph V}
    {L : V → Finset α} {a b : G.Coloring α} {v : V}
    (ha : IsVertexUnfrozen G L a v) (heq : ∀ u : V, (u = v ∨ G.Adj v u) → b u = a u) :
    IsVertexUnfrozen G L b v := by
  obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := ha
  exact ⟨col, hcolL, by rw [heq v (Or.inl rfl)]; exact hcolne,
    fun u hvu ↦ by rw [heq u (Or.inr hvu)]; exact hcolnbr u hvu⟩

private lemma not_isVertexUnfrozen_of_agree_nbr {G : SimpleGraph V}
    {L : V → Finset α} {a b : G.Coloring α} {v : V}
    (ha : ¬ IsVertexUnfrozen G L a v) (heq : ∀ u : V, (u = v ∨ G.Adj v u) → b u = a u) :
    ¬ IsVertexUnfrozen G L b v :=
  fun hb ↦ ha (isVertexUnfrozen_of_agree_nbr hb fun u hu ↦ (heq u hu).symm)

private lemma unf_of_ne_not_adj {G : SimpleGraph V} {L : V → Finset α}
    {a b : G.Coloring α} {u v : V} (hv : IsVertexUnfrozen G L a v)
    (heq : ∀ z : V, z ≠ u → b z = a z) (hne : v ≠ u) (hnadj : ¬ G.Adj u v) :
    IsVertexUnfrozen G L b v :=
  isVertexUnfrozen_of_agree_nbr hv fun z hz ↦ heq z fun h ↦ by
    subst h; rcases hz with rfl | h' <;> [exact hne rfl; exact hnadj h'.symm]

private lemma not_unf_of_ne_not_adj {G : SimpleGraph V} {L : V → Finset α}
    {a b : G.Coloring α} {u w : V} (hw : ¬ IsVertexUnfrozen G L a w)
    (heq : ∀ z : V, z ≠ u → b z = a z) (hne : w ≠ u) (hnadj : ¬ G.Adj u w) :
    ¬ IsVertexUnfrozen G L b w :=
  not_isVertexUnfrozen_of_agree_nbr hw fun z hz ↦ heq z fun h ↦ by
    subst h; rcases hz with rfl | h' <;> [exact hne rfl; exact hnadj h'.symm]

private lemma unf_recolor {G : SimpleGraph V} {L : V → Finset α} {a : G.Coloring α}
    {u v : V} (col : α) (hnbr : ∀ z, G.Adj u z → a z ≠ col)
    (hv : IsVertexUnfrozen G L a v) (hne : v ≠ u) (hnadj : ¬ G.Adj u v) :
    IsVertexUnfrozen G L (a.recolorVertex u col hnbr) v :=
  unf_of_ne_not_adj hv (fun _ ↦ a.recolorVertex_of_ne u col hnbr) hne hnadj

private lemma not_unf_recolor {G : SimpleGraph V} {L : V → Finset α} {a : G.Coloring α}
    {u w : V} (col : α) (hnbr : ∀ z, G.Adj u z → a z ≠ col)
    (hw : ¬ IsVertexUnfrozen G L a w) (hne : w ≠ u) (hnadj : ¬ G.Adj u w) :
    ¬ IsVertexUnfrozen G L (a.recolorVertex u col hnbr) w :=
  not_unf_of_ne_not_adj hw (fun _ ↦ a.recolorVertex_of_ne u col hnbr) hne hnadj

private lemma adj_dist_add_one {G : SimpleGraph V} {u x y : V}
    (hr : G.Reachable u x) (hadj : G.Adj x y) : G.dist u y ≤ G.dist u x + 1 := by
  have h1 := hr.dist_triangle_left y; rwa [dist_eq_one_iff_adj.mpr hadj] at h1

private lemma ne_of_dist_pos {G : SimpleGraph V} {u v : V} (h : 0 < G.dist u v) : u ≠ v :=
  fun heq ↦ by subst heq; simp at h

private lemma not_adj_of_one_lt_dist {G : SimpleGraph V} {u v : V} (h : 1 < G.dist u v) :
    ¬ G.Adj u v := fun hadj ↦ by rw [dist_eq_one_iff_adj.mpr hadj] at h; omega

private lemma unf_of_dist_ge_two {G : SimpleGraph V} {L : V → Finset α}
    {a b : G.Coloring α} {u v : V} (hv : IsVertexUnfrozen G L a v)
    (heq : ∀ z : V, z ≠ u → b z = a z) (hd : 2 ≤ G.dist v u) :
    IsVertexUnfrozen G L b v :=
  unf_of_ne_not_adj hv heq (fun h ↦ by subst h; simp at hd)
    fun h ↦ by have h1 : G.dist v u = 1 := dist_eq_one_iff_adj.mpr h.symm; omega

private lemma unf_recolor_of_dist_ge_two {G : SimpleGraph V} {L : V → Finset α}
    {a : G.Coloring α} {u v : V} (col : α) (hnbr : ∀ z, G.Adj u z → a z ≠ col)
    (hv : IsVertexUnfrozen G L a v) (hd : 2 ≤ G.dist v u) :
    IsVertexUnfrozen G L (a.recolorVertex u col hnbr) v :=
  unf_of_dist_ge_two hv (fun _ ↦ a.recolorVertex_of_ne u col hnbr) hd

private lemma dist_le_one_of_eq_or_adj {G : SimpleGraph V} {v z : V}
    (hz : z = v ∨ G.Adj v z) : G.dist v z ≤ 1 := by
  rcases hz with rfl | hadj <;> [simp; rw [dist_eq_one_iff_adj.mpr hadj]]

private lemma unf_v_of_ge4 {G : SimpleGraph V} {L : V → Finset α} {a c : G.Coloring α}
    {v : V} (l : List V) (hv : IsVertexUnfrozen G L a v) (hge : ∀ z ∈ l, 4 ≤ G.dist v z)
    (heq : ∀ z : V, z ∉ l → c z = a z) : IsVertexUnfrozen G L c v :=
  isVertexUnfrozen_of_agree_nbr hv fun z hz ↦ heq z fun h ↦ by
    have := dist_le_one_of_eq_or_adj hz; have := hge z h; omega

private lemma penultimate_mem_support {G : SimpleGraph V} {u v : V}
    {P : G.Walk u v} (h : ¬ P.Nil) : P.penultimate ∈ P.support := by
  rw [← P.support_dropLast_concat h]; exact List.mem_append_left _ P.dropLast.end_mem_support

private lemma walk_dist_split {G : SimpleGraph V} {v w z : V}
    (P : G.Walk v w) (hP : P.length = G.dist v w) (hz : z ∈ P.support) :
    G.dist v z + G.dist z w = G.dist v w := by
  classical
  have h1 : G.dist v z ≤ (P.takeUntil z hz).length := SimpleGraph.dist_le _
  have h2 : G.dist z w ≤ (P.dropUntil z hz).length := SimpleGraph.dist_le _
  have h3 : (P.takeUntil z hz).length + (P.dropUntil z hz).length = P.length := by
    rw [← Walk.length_append, P.take_spec hz]
  have h4 := (P.takeUntil z hz).reachable.dist_triangle_left w; omega

private lemma no_adj_end_of_mem_dropLast_ne {G : SimpleGraph V} {v w u : V}
    {P : G.Walk v w} (hP : P.length = G.dist v w) (hnotnil : ¬ P.Nil)
    (hu : u ∈ P.dropLast.support) (hune : u ≠ P.penultimate) : ¬ G.Adj w u := by
  classical
  intro hwu
  have hlt := Walk.length_takeUntil_lt_length hu hune
  have hstep : G.dist v w ≤ ((P.dropLast.takeUntil u hu).concat hwu.symm).length :=
    SimpleGraph.dist_le _
  rw [Walk.length_concat] at hstep; rw [Walk.length_dropLast] at hlt
  have hpos := Walk.not_nil_iff_lt_length.mp hnotnil; omega

private lemma prefix_takeUntil_shortest [DecidableEq V] {G : SimpleGraph V} {v w u : V}
    {P : G.Walk v w} (hP : P.length = G.dist v w) (hnotnil : ¬ P.Nil)
    (hu : u ∈ P.dropLast.support) :
    (P.dropLast.takeUntil u hu).length = G.dist v u ∧
    (P.dropLast.takeUntil u hu).length ≤ P.length - 1 ∧
    ∀ z ∈ (P.dropLast.takeUntil u hu).support, z ≠ u → z ≠ w ∧ ¬ G.Adj w z := by
  have hsub : (P.dropLast.takeUntil u hu).IsSubwalk P :=
    (Walk.isSubwalk_takeUntil P.dropLast hu).trans (P.isSubwalk_take (P.length - 1))
  have hdist := SimpleGraph.length_eq_dist_of_subwalk hP hsub
  have hle1 := Walk.length_takeUntil_le_length P.dropLast hu; rw [Walk.length_dropLast] at hle1
  refine ⟨hdist, hle1, fun z hz hzu ↦ ?_⟩
  have hzw : z ≠ w := fun hzw_eq ↦ by
    subst hzw_eq; have hnd := (P.isPath_of_length_eq_dist hP).support_nodup
    rw [← P.support_dropLast_concat hnotnil, List.nodup_append] at hnd
    exact hnd.2.2 z (Walk.support_takeUntil_subset_support P.dropLast hu hz)
      z (List.mem_singleton_self z) rfl
  have hlt_z := Walk.length_takeUntil_lt_length hz hzu
  have hlen_z := SimpleGraph.length_eq_dist_of_subwalk hP
    ((Walk.isSubwalk_takeUntil _ hz).trans hsub)
  refine ⟨hzw, fun hwz ↦ ?_⟩
  have hle_w : G.dist v w ≤
      (((P.dropLast.takeUntil u hu).takeUntil z hz).concat hwz.symm).length := SimpleGraph.dist_le _
  rw [Walk.length_concat] at hle_w; omega

private lemma split_walk_four {G : SimpleGraph V} {v w : V}
    (P : G.Walk v w) (hP : P.length = G.dist v w) (h4 : 4 ≤ P.length) :
    ∃ (v₁ v₂ v₃ v₄ : V)
      (h01 : G.Adj v v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
      (P_tail : G.Walk v₄ w),
      let P₄ : G.Walk v v₄ := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 .nil)))
      P₄.length = G.dist v v₄ ∧ P_tail.length = G.dist v₄ w ∧ P_tail.length + 4 = P.length ∧
      (∀ z ∈ P₄.support, z ∈ P.support) ∧ (∀ z ∈ P_tail.support, z ∈ P.support) ∧
      (∀ z ∈ P_tail.support, 4 ≤ G.dist v z) := by
  classical
  cases P with
  | nil => simp at h4
  | cons h01 p1 => cases p1 with
    | nil => simp [Walk.length_cons] at h4
    | cons h12 p2 => cases p2 with
      | nil => simp [Walk.length_cons] at h4
      | cons h23 p3 => cases p3 with
        | nil => simp [Walk.length_cons] at h4
        | cons h34 P_tail =>
          rename_i v₁ v₂ v₃ v₄
          let P₄ : G.Walk v v₄ :=
            Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 .nil)))
          have hcat : P₄.append P_tail =
              Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 P_tail))) := rfl
          have hlen_sum : P_tail.length + 4 =
              (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 P_tail)))).length := by
            simp [Walk.length_cons]
          refine ⟨v₁, v₂, v₃, v₄, h01, h12, h23, h34, P_tail,
            SimpleGraph.length_eq_dist_of_subwalk hP ⟨.nil, P_tail, rfl⟩,
            SimpleGraph.length_eq_dist_of_subwalk hP ⟨P₄, .nil, by simp [P₄]⟩, hlen_sum,
            fun z hz ↦ (hcat ▸ Walk.mem_support_append_iff _ _).mpr (Or.inl hz),
            fun z hz ↦ (hcat ▸ Walk.mem_support_append_iff _ _).mpr (Or.inr hz), fun z hz ↦ ?_⟩
          have hsplit := walk_dist_split _ hP ((hcat ▸ Walk.mem_support_append_iff _ _).mpr
            (Or.inr hz))
          have hzw : G.dist z w ≤ (P_tail.dropUntil z hz).length := SimpleGraph.dist_le _
          have hdrop := Walk.length_dropUntil_le_length P_tail hz; omega

end RecoloringHelpers

section Stage1

variable {V α : Type*}

private structure FourPath (G : SimpleGraph V) (v v₁ v₂ v₃ v₄ : V) where
  h01 : G.Adj v v₁
  h12 : G.Adj v₁ v₂
  h23 : G.Adj v₂ v₃
  h34 : G.Adj v₃ v₄
  hdist4 : G.dist v v₄ = 4

private lemma FourPath.walk_dist {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) :
    (Walk.cons fp.h01 (Walk.cons fp.h12 (Walk.cons fp.h23 (Walk.cons fp.h34 .nil)))).length =
      G.dist v v₄ := by simp [Walk.length_cons, fp.hdist4]

private lemma FourPath.dist_v1 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : G.dist v v₁ = 1 := dist_eq_one_iff_adj.mpr fp.h01

private lemma FourPath.dist_v2 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : G.dist v v₂ = 2 := by
  have hsub : (Walk.cons fp.h01 (Walk.cons fp.h12 .nil)).IsSubwalk
      (Walk.cons fp.h01 (Walk.cons fp.h12 (Walk.cons fp.h23 (Walk.cons fp.h34 .nil)))) :=
    ⟨.nil, Walk.cons fp.h23 (Walk.cons fp.h34 .nil), rfl⟩
  simpa [Walk.length_cons] using (SimpleGraph.length_eq_dist_of_subwalk fp.walk_dist hsub).symm

private lemma FourPath.dist_v3 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : G.dist v v₃ = 3 := by
  have hsub : (Walk.cons fp.h01 (Walk.cons fp.h12 (Walk.cons fp.h23 .nil))).IsSubwalk
      (Walk.cons fp.h01 (Walk.cons fp.h12 (Walk.cons fp.h23 (Walk.cons fp.h34 .nil)))) :=
    ⟨.nil, Walk.cons fp.h34 .nil, rfl⟩
  simpa [Walk.length_cons] using (SimpleGraph.length_eq_dist_of_subwalk fp.walk_dist hsub).symm

private lemma FourPath.ne02 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : v ≠ v₂ := ne_of_dist_pos (by rw [fp.dist_v2]; omega)
private lemma FourPath.ne03 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : v ≠ v₃ := ne_of_dist_pos (by rw [fp.dist_v3]; omega)
private lemma FourPath.ne04 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : v ≠ v₄ := ne_of_dist_pos (by rw [fp.hdist4]; omega)
private lemma FourPath.ne13 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : v₁ ≠ v₃ :=
  fun h ↦ by have := fp.dist_v1; have := fp.dist_v3; rw [h] at *; omega
private lemma FourPath.ne14 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : v₁ ≠ v₄ :=
  fun h ↦ by have := fp.dist_v1; have := fp.hdist4; rw [h] at *; omega
private lemma FourPath.ne24 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : v₂ ≠ v₄ :=
  fun h ↦ by have := fp.dist_v2; have := fp.hdist4; rw [h] at *; omega
private lemma FourPath.na02 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : ¬ G.Adj v v₂ :=
  not_adj_of_one_lt_dist (by rw [fp.dist_v2]; omega)
private lemma FourPath.na03 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : ¬ G.Adj v v₃ :=
  not_adj_of_one_lt_dist (by rw [fp.dist_v3]; omega)
private lemma FourPath.na04 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : ¬ G.Adj v v₄ :=
  not_adj_of_one_lt_dist (by rw [fp.hdist4]; omega)
private lemma FourPath.na13 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : ¬ G.Adj v₁ v₃ := fun h ↦ by
  have := adj_dist_add_one fp.h01.reachable h; have := fp.dist_v1; have := fp.dist_v3; omega
private lemma FourPath.na14 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : ¬ G.Adj v₁ v₄ := fun h ↦ by
  have := adj_dist_add_one fp.h01.reachable h; have := fp.dist_v1; have := fp.hdist4; omega
private lemma FourPath.na24 {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) : ¬ G.Adj v₂ v₄ := fun h ↦ by
  have := adj_dist_add_one (fp.h01.reachable.trans fp.h12.reachable) h
  have := fp.dist_v2; have := fp.hdist4; omega

private def Touch4 (G : SimpleGraph V) (v v₂ v₃ : V) (u : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj v u ∧ u ≠ v₂ ∧ u ≠ v₃

private lemma touch4_of_dist_ge_four {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ u : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) (h4 : 4 ≤ G.dist v u) : Touch4 G v v₂ v₃ u :=
  ⟨fun h ↦ by subst h; simp at h4, fun h ↦ not_adj_of_one_lt_dist (by omega) h,
   fun h ↦ by have := fp.dist_v2; rw [h] at h4; omega,
   fun h ↦ by have := fp.dist_v3; rw [h] at h4; omega⟩

private lemma touch4_ne {G : SimpleGraph V} {v v₁ v₂ v₃ v₄ z : V}
    (fp : FourPath G v v₁ v₂ v₃ v₄) (hz : Touch4 G v v₂ v₃ z) :
    z ≠ v ∧ z ≠ v₁ ∧ z ≠ v₂ ∧ z ≠ v₃ :=
  ⟨hz.1, fun h ↦ hz.2.1 (h ▸ fp.h01), hz.2.2.1, hz.2.2.2⟩

private lemma step_v_to_c0 {G : SimpleGraph V} {L : V → Finset α}
    {v v₁ v₂ v₃ v₄ : V} (fp : FourPath G v v₁ v₂ v₃ v₄) {a : G.Coloring α}
    (ha : a.RespectsList L) (hf₂ : ¬ IsVertexUnfrozen G L a v₂)
    (hf₃ : ¬ IsVertexUnfrozen G L a v₃) (hf₄ : ¬ IsVertexUnfrozen G L a v₄)
    (c₀ : α) (hc₀L : c₀ ∈ L v) (hc₀_ne : c₀ ≠ a v) (hc₀_nbr : ∀ z : V, G.Adj v z → a z ≠ c₀) :
    let b₁ := a.recolorVertex v c₀ hc₀_nbr
    IsListRecoloringSeqFrom L a b₁ [a, b₁] ∧ b₁.RespectsList L ∧ IsVertexUnfrozen G L b₁ v ∧
    ¬ IsVertexUnfrozen G L b₁ v₂ ∧ ¬ IsVertexUnfrozen G L b₁ v₃ ∧
    ¬ IsVertexUnfrozen G L b₁ v₄ ∧
    (∀ d ∈ [a, b₁], ∀ z : V, Touch4 G v v₂ v₃ z → d z = a z) ∧ ([a, b₁].length - 1 = 1) := by
  obtain ⟨hs, hbL, hsupp, hl⟩ := step_seq ha v c₀ hc₀L hc₀_nbr
  exact ⟨hs, hbL, ⟨a v, ha v, by simpa using hc₀_ne.symm, fun z hz ↦ by
    rw [a.recolorVertex_of_ne v c₀ hc₀_nbr hz.ne.symm]; exact (a.valid hz).symm⟩,
    not_unf_recolor c₀ hc₀_nbr hf₂ fp.ne02.symm fp.na02,
    not_unf_recolor c₀ hc₀_nbr hf₃ fp.ne03.symm fp.na03,
    not_unf_recolor c₀ hc₀_nbr hf₄ fp.ne04.symm fp.na04,
    fun d hd z hz ↦ hsupp d hd z hz.1, hl⟩

private lemma push_v2_to_v4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1)
    {v v₁ v₂ v₃ v₄ : V} (fp : FourPath G v v₁ v₂ v₃ v₄) {a : G.Coloring α}
    (ha : a.RespectsList L) (hv : IsVertexUnfrozen G L a v) (hv₂ : IsVertexUnfrozen G L a v₂) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ IsVertexUnfrozen G L c v ∧
      IsVertexUnfrozen G L c v₄ ∧
      (∀ d ∈ seq, ∀ z : V, Touch4 G v v₂ v₃ z → d z = a z) ∧ seq.length - 1 ≤ 2 := by
  classical
  let Q : G.Walk v₂ v₄ := Walk.cons fp.h23 (Walk.cons fp.h34 .nil)
  have hQ_dist : Q.length = G.dist v₂ v₄ := SimpleGraph.length_eq_dist_of_subwalk fp.walk_dist
    ⟨Walk.cons fp.h01 (Walk.cons fp.h12 .nil), .nil, rfl⟩
  obtain ⟨c, seq, hseq, hcv₄, hsupp, hlen⟩ := unfreeze_along_path hplus ha Q hQ_dist hv₂
  have hQ_supp : ∀ z : V, z ≠ v₂ → z ≠ v₃ → (z ∉ Q.support ∨ z = v₄) := fun z hz2 hz3 ↦ by
    by_cases hz4 : z = v₄
    · exact Or.inr hz4
    · exact Or.inl fun hm ↦ by
        simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> contradiction
  have hcv : IsVertexUnfrozen G L c v := isVertexUnfrozen_of_agree_nbr hv fun z hz ↦
    hsupp c (List.mem_of_getLast? hseq.1.2.2) z <| by
      have hz1 := dist_le_one_of_eq_or_adj hz
      exact hQ_supp z (fun h ↦ by have := fp.dist_v2; rw [h] at hz1; omega)
        (fun h ↦ by have := fp.dist_v3; rw [h] at hz1; omega)
  have hQ_len : G.dist v₂ v₄ = 2 := by rw [← hQ_dist]; rfl
  exact ⟨c, seq, hseq, hcv, hcv₄, fun d hd z hz ↦ hsupp d hd z (hQ_supp z hz.2.2.1 hz.2.2.2),
    by omega⟩

private lemma pullback_from_v1_move [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hplus : IsPlusList G L 1)
    {v v₁ v₂ v₃ v₄ : V} (fp : FourPath G v v₁ v₂ v₃ v₄) {a : G.Coloring α}
    (ha : a.RespectsList L) (hv : IsVertexUnfrozen G L a v)
    (hf₂ : ¬ IsVertexUnfrozen G L a v₂) (hf₃ : ¬ IsVertexUnfrozen G L a v₃)
    (hf₄ : ¬ IsVertexUnfrozen G L a v₄) (col₁ : α) (hcol₁L : col₁ ∈ L v₁)
    (hcol₁_ne : col₁ ≠ a v₁) (hcol₁_nbr : ∀ z : V, G.Adj v₁ z → a z ≠ col₁)
    (hcol₁_v3 : col₁ ≠ a v₃) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ IsVertexUnfrozen G L c v ∧
      IsVertexUnfrozen G L c v₄ ∧
      (∀ d ∈ seq, ∀ z : V, Touch4 G v v₂ v₃ z → d z = a z) ∧ seq.length - 1 ≤ 5 := by
  classical
  obtain ⟨hv1_L2, hv1_u2⟩ := mem_list_and_unique_of_frozen_adj (hplus v₂) fp.h12 hf₂
  obtain ⟨hv3_L2, hv3_u2⟩ := mem_list_and_unique_of_frozen_adj (hplus v₂) fp.h23.symm hf₂
  obtain ⟨hv2_L3, hv2_u3⟩ := mem_list_and_unique_of_frozen_adj (hplus v₃) fp.h23 hf₃
  have hv1_ne_v3 : a v₁ ≠ a v₃ := (hv1_u2 v₃ fp.h23 fp.ne13.symm).symm
  let b₁ := a.recolorVertex v₁ col₁ hcol₁_nbr
  obtain ⟨hs1, _, hsupp1, hl1⟩ := step_seq ha v₁ col₁ hcol₁L hcol₁_nbr
  have h2_nbr : ∀ z : V, G.Adj v₂ z → b₁ z ≠ a v₁ := fun z hz ↦ by
    by_cases hz1 : z = v₁
    · subst hz1; simpa [b₁] using hcol₁_ne
    · rw [a.recolorVertex_of_ne v₁ col₁ hcol₁_nbr hz1]; exact hv1_u2 z hz hz1
  let b₂ := b₁.recolorVertex v₂ (a v₁) h2_nbr
  obtain ⟨hs2, _, hsupp2, hl2⟩ := append_recolor hs1
    (fun d hd z hz ↦ hsupp1 d hd z (touch4_ne fp hz).2.1)
    v₂ (a v₁) hv1_L2 h2_nbr (fun h ↦ h.2.2.1 rfl)
  have h3_nbr : ∀ z : V, G.Adj v₃ z → b₂ z ≠ a v₂ := fun z hz ↦ by
    by_cases hz2 : z = v₂
    · subst hz2; simpa [b₂] using a.valid fp.h12
    · rw [b₁.recolorVertex_of_ne v₂ (a v₁) h2_nbr hz2,
        a.recolorVertex_of_ne v₁ col₁ hcol₁_nbr (fun h ↦ fp.na13 (h ▸ hz.symm))]
      exact hv2_u3 z hz hz2
  let b₃ := b₂.recolorVertex v₃ (a v₂) h3_nbr
  obtain ⟨hs3, _, hsupp3, hl3⟩ :=
    append_recolor hs2 hsupp2 v₃ (a v₂) hv2_L3 h3_nbr (fun h ↦ h.2.2.2 rfl)
  have hf4_b2 := not_unf_recolor (a v₁) h2_nbr
    (not_unf_recolor col₁ hcol₁_nbr hf₄ fp.ne14.symm fp.na14) fp.ne24.symm fp.na24
  have hb2_v3 : b₂ v₃ = a v₃ := by
    rw [b₁.recolorVertex_of_ne v₂ (a v₁) h2_nbr fp.h23.ne.symm,
      a.recolorVertex_of_ne v₁ col₁ hcol₁_nbr fp.ne13.symm]
  have hb3_v4 := isVertexUnfrozen_of_recolor_neighbor (hplus v₄) fp.h34 hf4_b2
    (by rw [Coloring.recolorVertex_self, hb2_v3]; exact a.valid fp.h23)
    (fun z hz ↦ b₂.recolorVertex_of_ne v₃ (a v₂) h3_nbr hz)
  have h4_nbr : ∀ z : V, G.Adj v₂ z → b₃ z ≠ a v₃ := fun z hz ↦ by
    by_cases hz3 : z = v₃
    · rw [hz3]; dsimp only [b₃]; rw [Coloring.recolorVertex_self]; exact a.valid fp.h23
    · rw [b₂.recolorVertex_of_ne v₃ (a v₂) h3_nbr hz3,
        b₁.recolorVertex_of_ne v₂ (a v₁) h2_nbr hz.ne.symm]
      by_cases hz1 : z = v₁
      · subst hz1; simpa [b₁] using hcol₁_v3
      · rw [a.recolorVertex_of_ne v₁ col₁ hcol₁_nbr hz1]; exact hv3_u2 z hz hz3
  let b₄ := b₃.recolorVertex v₂ (a v₃) h4_nbr
  obtain ⟨hs4, _, hsupp4, hl4⟩ :=
    append_recolor hs3 hsupp3 v₂ (a v₃) hv3_L2 h4_nbr (fun h ↦ h.2.2.1 rfl)
  have h5_nbr : ∀ z : V, G.Adj v₁ z → b₄ z ≠ a v₁ := fun z hz ↦ by
    by_cases hz2 : z = v₂
    · subst hz2; simpa [b₄] using hv1_ne_v3.symm
    · rw [b₃.recolorVertex_of_ne v₂ (a v₃) h4_nbr hz2,
        b₂.recolorVertex_of_ne v₃ (a v₂) h3_nbr (fun h ↦ fp.na13 (h ▸ hz)),
        b₁.recolorVertex_of_ne v₂ (a v₁) h2_nbr hz2,
        a.recolorVertex_of_ne v₁ col₁ hcol₁_nbr hz.ne.symm]; exact (a.valid hz).symm
  let b₅ := b₄.recolorVertex v₁ (a v₁) h5_nbr
  obtain ⟨hs5, _, hsupp5, hl5⟩ := append_recolor hs4 hsupp4 v₁ (a v₁) (ha v₁) h5_nbr
    (fun h ↦ (touch4_ne fp h).2.1 rfl)
  have hb5_v : IsVertexUnfrozen G L b₅ v := isVertexUnfrozen_of_agree_nbr hv fun z hz ↦ by
    have hz1 := dist_le_one_of_eq_or_adj hz
    have hz2 : z ≠ v₂ := fun h ↦ by have := fp.dist_v2; rw [h] at hz1; omega
    have hz3 : z ≠ v₃ := fun h ↦ by have := fp.dist_v3; rw [h] at hz1; omega
    by_cases hzv1 : z = v₁
    · subst hzv1; simp [b₅]
    · rw [b₄.recolorVertex_of_ne v₁ (a v₁) h5_nbr hzv1,
        b₃.recolorVertex_of_ne v₂ (a v₃) h4_nbr hz2,
        b₂.recolorVertex_of_ne v₃ (a v₂) h3_nbr hz3,
        b₁.recolorVertex_of_ne v₂ (a v₁) h2_nbr hz2,
        a.recolorVertex_of_ne v₁ col₁ hcol₁_nbr hzv1]
  have hb5_v4 := unf_recolor (a v₁) h5_nbr
    (unf_recolor (a v₃) h4_nbr hb3_v4 fp.ne24.symm fp.na24) fp.ne14.symm fp.na14
  exact ⟨b₅, _, hs5, hb5_v, hb5_v4, hsupp5, by omega⟩

private lemma miracle_four_steps [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hplus : IsPlusList G L 1)
    {v v₁ v₂ v₃ v₄ : V} (fp : FourPath G v v₁ v₂ v₃ v₄) {a : G.Coloring α}
    (ha : a.RespectsList L) (hf₁ : ¬ IsVertexUnfrozen G L a v₁)
    (hf₂ : ¬ IsVertexUnfrozen G L a v₂) (hf₃ : ¬ IsVertexUnfrozen G L a v₃)
    (hf₄ : ¬ IsVertexUnfrozen G L a v₄) (c₀ : α) (hc₀L : c₀ ∈ L v) (hc₀_ne : c₀ ≠ a v)
    (hc₀_nbr : ∀ z : V, G.Adj v z → a z ≠ c₀) (hc₀_v2 : c₀ ≠ a v₂) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ IsVertexUnfrozen G L c v ∧
      IsVertexUnfrozen G L c v₄ ∧ (∀ d ∈ seq, ∀ z : V, Touch4 G v v₂ v₃ z → d z = a z) ∧
      seq.length - 1 ≤ 5 := by
  classical
  obtain ⟨hv_L1, hv_u1⟩ := mem_list_and_unique_of_frozen_adj (hplus v₁) fp.h01 hf₁
  obtain ⟨hv2_L1, hv2_u1⟩ := mem_list_and_unique_of_frozen_adj (hplus v₁) fp.h12.symm hf₁
  obtain ⟨hv1_L2, hv1_u2⟩ := mem_list_and_unique_of_frozen_adj (hplus v₂) fp.h12 hf₂
  have hv_ne_v2 : a v ≠ a v₂ := (hv_u1 v₂ fp.h12 fp.ne02.symm).symm
  let b₁ := a.recolorVertex v c₀ hc₀_nbr
  obtain ⟨hs1, _, hsupp1, hl1⟩ := step_seq ha v c₀ hc₀L hc₀_nbr
  have h2_nbr : ∀ z : V, G.Adj v₁ z → b₁ z ≠ a v := fun z hz ↦ by
    by_cases hzv : z = v
    · subst hzv; simpa [b₁] using hc₀_ne
    · rw [a.recolorVertex_of_ne v c₀ hc₀_nbr hzv]; exact hv_u1 z hz hzv
  let b₂ := b₁.recolorVertex v₁ (a v) h2_nbr
  obtain ⟨hs2, _, hsupp2, hl2⟩ := append_recolor hs1
    (fun d hd z hz ↦ hsupp1 d hd z hz.1) v₁ (a v) hv_L1 h2_nbr
    (fun h ↦ (touch4_ne fp h).2.1 rfl)
  have h3_nbr : ∀ z : V, G.Adj v₂ z → b₂ z ≠ a v₁ := fun z hz ↦ by
    by_cases hz1 : z = v₁
    · subst hz1; simpa [b₂] using a.valid fp.h01
    · rw [b₁.recolorVertex_of_ne v₁ (a v) h2_nbr hz1,
        a.recolorVertex_of_ne v c₀ hc₀_nbr (fun h ↦ fp.na02 (h ▸ hz.symm))]
      exact hv1_u2 z hz hz1
  let b₃ := b₂.recolorVertex v₂ (a v₁) h3_nbr
  obtain ⟨hs3, _, hsupp3, hl3⟩ :=
    append_recolor hs2 hsupp2 v₂ (a v₁) hv1_L2 h3_nbr (fun h ↦ h.2.2.1 rfl)
  have h4_nbr : ∀ z : V, G.Adj v₁ z → b₃ z ≠ a v₂ := fun z hz ↦ by
    by_cases hz2 : z = v₂
    · rw [hz2]; dsimp only [b₃]; rw [Coloring.recolorVertex_self]; exact a.valid fp.h12
    · rw [b₂.recolorVertex_of_ne v₂ (a v₁) h3_nbr hz2,
        b₁.recolorVertex_of_ne v₁ (a v) h2_nbr hz.ne.symm]
      by_cases hzv : z = v
      · subst hzv; simpa [b₁] using hc₀_v2
      · rw [a.recolorVertex_of_ne v c₀ hc₀_nbr hzv]; exact hv2_u1 z hz hz2
  let b₄ := b₃.recolorVertex v₁ (a v₂) h4_nbr
  obtain ⟨hs4, hb4L, hsupp4, hl4⟩ := append_recolor hs3 hsupp3 v₁ (a v₂) hv2_L1 h4_nbr
    (fun h ↦ (touch4_ne fp h).2.1 rfl)
  have hb4_v : IsVertexUnfrozen G L b₄ v := ⟨a v, ha v, by
    rw [b₃.recolorVertex_of_ne v₁ (a v₂) h4_nbr fp.h01.ne,
      b₂.recolorVertex_of_ne v₂ (a v₁) h3_nbr fp.ne02,
      b₁.recolorVertex_of_ne v₁ (a v) h2_nbr fp.h01.ne]
    simpa [b₁] using hc₀_ne.symm, fun z hz ↦ by
    by_cases hz1 : z = v₁
    · subst hz1; simpa [b₄] using hv_ne_v2.symm
    · have hz2 : z ≠ v₂ := fun h ↦ fp.na02 (h ▸ hz)
      rw [b₃.recolorVertex_of_ne v₁ (a v₂) h4_nbr hz1, b₂.recolorVertex_of_ne v₂ (a v₁) h3_nbr hz2,
        b₁.recolorVertex_of_ne v₁ (a v) h2_nbr hz1,
        a.recolorVertex_of_ne v c₀ hc₀_nbr hz.ne.symm]; exact (a.valid hz).symm⟩
  have hf3_b2 := not_unf_recolor (a v) h2_nbr
    (not_unf_recolor c₀ hc₀_nbr hf₃ fp.ne03.symm fp.na03) fp.ne13.symm fp.na13
  have hb2_v2 : b₂ v₂ = a v₂ := by
    rw [b₁.recolorVertex_of_ne v₁ (a v) h2_nbr fp.h12.ne.symm,
      a.recolorVertex_of_ne v c₀ hc₀_nbr fp.ne02.symm]
  have hb3_v3 := isVertexUnfrozen_of_recolor_neighbor (hplus v₃) fp.h23 hf3_b2
    (by rw [Coloring.recolorVertex_self, hb2_v2]; exact a.valid fp.h12)
    (fun z hz ↦ b₂.recolorVertex_of_ne v₂ (a v₁) h3_nbr hz)
  have hb4_v3 := unf_recolor (a v₂) h4_nbr hb3_v3 fp.ne13.symm fp.na13
  obtain ⟨b₅, s5, hs5, _, hb5_v3_ne, hb5_of_ne, hsupp5, hl5⟩ :=
    recolor_step_from_unfrozen hb4L v₃ hb4_v3
  have hf4_b4 := not_unf_recolor (a v₂) h4_nbr (not_unf_recolor (a v₁) h3_nbr
    (not_unf_recolor (a v) h2_nbr (not_unf_recolor c₀ hc₀_nbr hf₄ fp.ne04.symm fp.na04)
      fp.ne14.symm fp.na14) fp.ne24.symm fp.na24) fp.ne14.symm fp.na14
  have hb5_v4 := isVertexUnfrozen_of_recolor_neighbor (hplus v₄) fp.h34 hf4_b4 hb5_v3_ne hb5_of_ne
  have hb5_v := unf_of_ne_not_adj hb4_v hb5_of_ne fp.ne03 (fun h ↦ fp.na03 h.symm)
  have h12345 := append_preserve hs4 hs5 hsupp4 fun d hd z hz ↦ hsupp5 d hd z hz.2.2.2
  exact ⟨b₅, _, h12345.1, hb5_v, hb5_v4, h12345.2.1, by omega⟩

private lemma unfreeze_v_and_v4_of_two_free [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hplus : IsPlusList G L 1)
    {v v₁ v₂ v₃ v₄ : V} (fp : FourPath G v v₁ v₂ v₃ v₄) {a : G.Coloring α}
    (ha : a.RespectsList L) (hf₂ : ¬ IsVertexUnfrozen G L a v₂)
    (c₀ c₁ : α) (hc₀L : c₀ ∈ L v) (hc₀_ne : c₀ ≠ a v) (hc₀_nbr : ∀ z, G.Adj v z → a z ≠ c₀)
    (hc₁L : c₁ ∈ L v) (hc₁_ne : c₁ ≠ a v) (hc₁_nbr : ∀ z, G.Adj v z → a z ≠ c₁) (hcc : c₀ ≠ c₁) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ IsVertexUnfrozen G L c v ∧
      IsVertexUnfrozen G L c v₄ ∧ (∀ d ∈ seq, ∀ z : V, Touch4 G v v₂ v₃ z → d z = a z) ∧
      seq.length - 1 ≤ 4 := by
  classical
  by_cases hv₁ : IsVertexUnfrozen G L a v₁
  · obtain ⟨b₁, s₁, hs₁, hb₁L, hb₁_ne, hb₁_of_ne, hsupp₁, hl₁⟩ :=
      recolor_step_from_unfrozen ha v₁ hv₁
    have hb₁_v : IsVertexUnfrozen G L b₁ v := by
      by_cases heq : b₁ v₁ = c₀
      · refine ⟨c₁, hc₁L, by rw [hb₁_of_ne v fp.h01.ne]; exact hc₁_ne, fun z hz ↦ ?_⟩
        by_cases hz1 : z = v₁
        · subst hz1; rw [heq]; exact hcc
        · rw [hb₁_of_ne z hz1]; exact hc₁_nbr z hz
      · refine ⟨c₀, hc₀L, by rw [hb₁_of_ne v fp.h01.ne]; exact hc₀_ne, fun z hz ↦ ?_⟩
        by_cases hz1 : z = v₁
        · subst hz1; exact heq
        · rw [hb₁_of_ne z hz1]; exact hc₀_nbr z hz
    have hb₁_v2 := isVertexUnfrozen_of_recolor_neighbor (hplus v₂) fp.h12 hf₂ hb₁_ne hb₁_of_ne
    obtain ⟨c, s₂, hs₂, hcv, hcv₄, hsupp₂, hl₂⟩ := push_v2_to_v4 hplus fp hb₁L hb₁_v hb₁_v2
    have h12 := append_preserve hs₁ hs₂ (fun d hd z hz ↦ hsupp₁ d hd z (touch4_ne fp hz).2.1) hsupp₂
    exact ⟨c, _, h12.1, hcv, hcv₄, h12.2.1, by omega⟩
  · obtain ⟨hv_L1, hv_u1⟩ := mem_list_and_unique_of_frozen_adj (hplus v₁) fp.h01 hv₁
    let b₁ := a.recolorVertex v c₀ hc₀_nbr
    obtain ⟨hs₁, _, hsupp₁, hl₁⟩ := step_seq ha v c₀ hc₀L hc₀_nbr
    have h2_nbr : ∀ z : V, G.Adj v₁ z → b₁ z ≠ a v := fun z hz ↦ by
      by_cases hzv : z = v
      · subst hzv; simpa [b₁] using hc₀_ne
      · rw [a.recolorVertex_of_ne v c₀ hc₀_nbr hzv]; exact hv_u1 z hz hzv
    let b₂ := b₁.recolorVertex v₁ (a v) h2_nbr
    obtain ⟨hs₂, hb₂L, hsupp₂, hl₂⟩ := append_recolor hs₁
      (fun d hd z hz ↦ hsupp₁ d hd z hz.1) v₁ (a v) hv_L1 h2_nbr (fun h ↦ (touch4_ne fp h).2.1 rfl)
    have hb₂_v : IsVertexUnfrozen G L b₂ v := ⟨c₁, hc₁L,
      by rw [b₁.recolorVertex_of_ne v₁ (a v) h2_nbr fp.h01.ne]; simpa [b₁] using hcc.symm,
      fun z hz ↦ by
        by_cases hz1 : z = v₁
        · subst hz1; simpa [b₂] using hc₁_ne.symm
        · rw [b₁.recolorVertex_of_ne v₁ (a v) h2_nbr hz1,
            a.recolorVertex_of_ne v c₀ hc₀_nbr hz.ne.symm]; exact hc₁_nbr z hz⟩
    have hf₂_b1 := not_unf_recolor c₀ hc₀_nbr hf₂ fp.ne02.symm fp.na02
    have hb₂_v2 := isVertexUnfrozen_of_recolor_neighbor (hplus v₂) fp.h12 hf₂_b1
      (by rw [a.recolorVertex_of_ne v c₀ hc₀_nbr fp.h01.ne.symm]; simpa [b₂] using a.valid fp.h01)
      (fun z hz ↦ b₁.recolorVertex_of_ne v₁ (a v) h2_nbr hz)
    obtain ⟨c, s₃, hs₃, hcv, hcv₄, hsupp₃, hl₃⟩ := push_v2_to_v4 hplus fp hb₂L hb₂_v hb₂_v2
    have h123 := append_preserve hs₂ hs₃ hsupp₂ hsupp₃
    exact ⟨c, _, h123.1, hcv, hcv₄, h123.2.1, by omega⟩

private lemma exists_unique_free_nbr_of_bijective [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L)
    {v v₁ : V} (hv1 : IsPlusListAt G L 1 v) (h01 : G.Adj v v₁) (hdeg : 3 ≤ G.degree v)
    (c₀ : α) (hc₀L : c₀ ∈ L v) (hc₀_ne : c₀ ≠ a v)
    (hc₀_uniq : ∀ c ∈ L v, c ≠ a v → (∀ z : V, G.Adj v z → a z ≠ c) → c = c₀)
    (hnot : ¬ (a v₁ ∈ L v ∧ ∀ u : V, G.Adj v u → u ≠ v₁ → a u ≠ a v₁)) :
    ∃ u₁ : V, G.Adj v u₁ ∧ u₁ ≠ v₁ ∧ a u₁ ∈ L v ∧ a u₁ ≠ a v ∧ a u₁ ≠ c₀ ∧
      a u₁ ≠ a v₁ ∧ ∀ z : V, G.Adj v z → z ≠ u₁ → a z ≠ a u₁ := by
  classical
  let S : Finset V := (G.neighborFinset v).erase v₁
  let T : Finset α := ((L v).erase (a v)).erase c₀
  have hv1_mem : v₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v v₁).mpr h01
  have hS_card : S.card = G.degree v - 1 := by
    rw [Finset.card_erase_of_mem hv1_mem, G.card_neighborFinset_eq_degree]
  have hT_card : T.card = (L v).card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc₀_ne, hc₀L⟩),
      Finset.card_erase_of_mem (ha v)]; omega
  have hT_sub : T ⊆ S.image a := fun c hc ↦ by
    have hc1 := Finset.mem_erase.mp hc; have hc2 := Finset.mem_erase.mp hc1.2
    have hex : ∃ z : V, G.Adj v z ∧ a z = c := by
      by_contra hno; push Not at hno; exact hc1.1 (hc₀_uniq c hc2.2 hc2.1 hno)
    obtain ⟨z, hvz, haz⟩ := hex
    by_cases hz1 : z = v₁
    · have hbad : ∃ u : V, G.Adj v u ∧ u ≠ v₁ ∧ a u = a v₁ := by
        by_contra hno; push Not at hno; exact hnot ⟨(hz1 ▸ haz) ▸ hc2.2, hno⟩
      obtain ⟨u, hvu, hu1, hau⟩ := hbad
      exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr
        ⟨hu1, (G.mem_neighborFinset v u).mpr hvu⟩, hau.trans (hz1 ▸ haz)⟩
    · exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr
        ⟨hz1, (G.mem_neighborFinset v z).mpr hvz⟩, haz⟩
  have hcard_le : S.card ≤ T.card := by have hL : G.degree v + 1 ≤ (L v).card := hv1; omega
  have himg_eq : S.image a = T :=
    (Finset.eq_of_subset_of_card_le hT_sub (Finset.card_image_le.trans hcard_le)).symm
  have hinj : Set.InjOn a S := Finset.card_image_iff.mp (by
    have := Finset.card_le_card hT_sub; have := Finset.card_image_le (s := S) (f := a); omega)
  obtain ⟨u₁, hu₁S, u₂, hu₂S, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have pick : ∀ u ∈ S, a u ≠ a v₁ → ∃ u₁ : V, G.Adj v u₁ ∧ u₁ ≠ v₁ ∧ a u₁ ∈ L v ∧
      a u₁ ≠ a v ∧ a u₁ ≠ c₀ ∧ a u₁ ≠ a v₁ ∧ ∀ z : V, G.Adj v z → z ≠ u₁ → a z ≠ a u₁ := by
    intro u huS hu_v1
    have hu_mem := Finset.mem_erase.mp huS
    have hau1 := Finset.mem_erase.mp (himg_eq ▸ Finset.mem_image_of_mem a huS)
    have hau2 := Finset.mem_erase.mp hau1.2
    refine ⟨u, (G.mem_neighborFinset v u).mp hu_mem.2, hu_mem.1, hau2.2, hau2.1, hau1.1,
      hu_v1, fun z hvz hzu heq ↦ ?_⟩
    by_cases hz1 : z = v₁
    · exact hu_v1 (hz1 ▸ heq).symm
    · exact hzu (hinj (Finset.mem_erase.mpr ⟨hz1, (G.mem_neighborFinset v z).mpr hvz⟩) huS heq)
  by_cases h1 : a u₁ = a v₁
  · exact pick u₂ hu₂S (h1 ▸ fun h ↦ hu12 (hinj hu₁S hu₂S h.symm))
  · exact pick u₁ hu₁S h1

private lemma unfreeze_v_and_v4_of_v1_frozen [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hplus : IsPlusList G L 1)
    {v v₁ v₂ v₃ v₄ : V} (fp : FourPath G v v₁ v₂ v₃ v₄) {a : G.Coloring α}
    (ha : a.RespectsList L) (hv : IsVertexUnfrozen G L a v) (hdeg : 3 ≤ G.degree v)
    (hf₁ : ¬ IsVertexUnfrozen G L a v₁) (hf₂ : ¬ IsVertexUnfrozen G L a v₂)
    (hf₃ : ¬ IsVertexUnfrozen G L a v₃) (hf₄ : ¬ IsVertexUnfrozen G L a v₄) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ IsVertexUnfrozen G L c v ∧
      IsVertexUnfrozen G L c v₄ ∧ (∀ d ∈ seq, ∀ z : V, Touch4 G v v₂ v₃ z → d z = a z) ∧
      seq.length - 1 ≤ 7 := by
  classical
  obtain ⟨c₀, hc₀L, hc₀_ne, hc₀_nbr⟩ := hv
  by_cases htwo : ∃ c₁ ∈ L v, c₁ ≠ a v ∧ (∀ z : V, G.Adj v z → a z ≠ c₁) ∧ c₀ ≠ c₁
  · obtain ⟨c₁, hc₁L, hc₁_ne, hc₁_nbr, hcc⟩ := htwo
    obtain ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl⟩ := unfreeze_v_and_v4_of_two_free hplus fp ha hf₂
      c₀ c₁ hc₀L hc₀_ne hc₀_nbr hc₁L hc₁_ne hc₁_nbr hcc
    exact ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl.trans (by omega)⟩
  · push Not at htwo
    have hc₀_uniq : ∀ c ∈ L v, c ≠ a v → (∀ z : V, G.Adj v z → a z ≠ c) → c = c₀ :=
      fun c hcL hcne hcnbr ↦ by_contra fun hne ↦ hne (htwo c hcL hcne hcnbr).symm
    by_cases h_c0_v2 : c₀ ≠ a v₂
    · obtain ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl⟩ :=
        miracle_four_steps hplus fp ha hf₁ hf₂ hf₃ hf₄ c₀ hc₀L hc₀_ne hc₀_nbr h_c0_v2
      exact ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl.trans (by omega)⟩
    · push Not at h_c0_v2
      by_cases h_v_v3 : a v ≠ a v₃
      · obtain ⟨hv_L1, hv_u1⟩ := mem_list_and_unique_of_frozen_adj (hplus v₁) fp.h01 hf₁
        let b₁ := a.recolorVertex v c₀ hc₀_nbr
        obtain ⟨hs₁, hb₁L, hb₁_v, hf2_b1, hf3_b1, hf4_b1, hsupp₁, hl₁⟩ :=
          step_v_to_c0 fp ha hf₂ hf₃ hf₄ c₀ hc₀L hc₀_ne hc₀_nbr
        have h_av_nbr : ∀ z : V, G.Adj v₁ z → b₁ z ≠ a v := fun z hz ↦ by
          by_cases hzv : z = v
          · subst hzv; simpa [b₁] using hc₀_ne
          · rw [a.recolorVertex_of_ne v c₀ hc₀_nbr hzv]; exact hv_u1 z hz hzv
        obtain ⟨c, s₂, hs₂, hcv, hcv₄, hsupp₂, hl₂⟩ := pullback_from_v1_move hplus fp hb₁L hb₁_v
          hf2_b1 hf3_b1 hf4_b1 (a v) hv_L1
          (by rw [a.recolorVertex_of_ne v c₀ hc₀_nbr fp.h01.ne.symm]; exact a.valid fp.h01)
          h_av_nbr (by rw [a.recolorVertex_of_ne v c₀ hc₀_nbr fp.ne03.symm]; exact h_v_v3)
        have h12 := append_preserve hs₁ hs₂ hsupp₁ hsupp₂
        exact ⟨c, _, h12.1, hcv, hcv₄, h12.2.1, by rw [h12.2.2, hl₁]; omega⟩
      · push Not at h_v_v3
        by_cases h_v1_uniq : a v₁ ∈ L v ∧ ∀ u : V, G.Adj v u → u ≠ v₁ → a u ≠ a v₁
        · obtain ⟨hv_L1, hv_u1⟩ := mem_list_and_unique_of_frozen_adj (hplus v₁) fp.h01 hf₁
          let b₁ := a.recolorVertex v c₀ hc₀_nbr
          obtain ⟨hs₁, _, _, hf2_b1, _, _, hsupp₁, hl₁⟩ :=
            step_v_to_c0 fp ha hf₂ hf₃ hf₄ c₀ hc₀L hc₀_ne hc₀_nbr
          have h2_nbr : ∀ z : V, G.Adj v₁ z → b₁ z ≠ a v := fun z hz ↦ by
            by_cases hzv : z = v
            · subst hzv; simpa [b₁] using hc₀_ne
            · rw [a.recolorVertex_of_ne v c₀ hc₀_nbr hzv]; exact hv_u1 z hz hzv
          let b₂ := b₁.recolorVertex v₁ (a v) h2_nbr
          obtain ⟨hs₂, hb₂L, hsupp₂, hl₂⟩ := append_recolor hs₁ hsupp₁ v₁ (a v) hv_L1 h2_nbr
            (fun h ↦ (touch4_ne fp h).2.1 rfl)
          have hb₂_v : IsVertexUnfrozen G L b₂ v := ⟨a v₁, h_v1_uniq.1, by
            rw [b₁.recolorVertex_of_ne v₁ (a v) h2_nbr fp.h01.ne]
            simpa [b₁] using hc₀_nbr v₁ fp.h01, fun z hz ↦ by
            by_cases hz1 : z = v₁
            · subst hz1; simpa [b₂] using a.valid fp.h01
            · rw [b₁.recolorVertex_of_ne v₁ (a v) h2_nbr hz1,
                a.recolorVertex_of_ne v c₀ hc₀_nbr hz.ne.symm]; exact h_v1_uniq.2 z hz hz1⟩
          have hb₂_v2 := isVertexUnfrozen_of_recolor_neighbor (hplus v₂) fp.h12 hf2_b1
            (by rw [a.recolorVertex_of_ne v c₀ hc₀_nbr fp.h01.ne.symm]
                simpa [b₂] using a.valid fp.h01)
            (fun z hz ↦ b₁.recolorVertex_of_ne v₁ (a v) h2_nbr hz)
          obtain ⟨c, s₃, hs₃, hcv, hcv₄, hsupp₃, hl₃⟩ := push_v2_to_v4 hplus fp hb₂L hb₂_v hb₂_v2
          have h123 := append_preserve hs₂ hs₃ hsupp₂ hsupp₃
          exact ⟨c, _, h123.1, hcv, hcv₄, h123.2.1, by rw [h123.2.2, hl₂, hl₁]; omega⟩
        · obtain ⟨u₁, hvu₁, hu₁_v1, hau₁L, hau₁_v, hau₁_c0, hau₁_v1, hau₁_uniq⟩ :=
            exists_unique_free_nbr_of_bijective ha (hplus v) fp.h01 hdeg c₀ hc₀L hc₀_ne
              hc₀_uniq h_v1_uniq
          have hu₁_d : G.dist v u₁ = 1 := dist_eq_one_iff_adj.mpr hvu₁
          have hu₁_v2 : u₁ ≠ v₂ := fun h ↦ by have := fp.dist_v2; rw [← h] at *; omega
          have hu₁_v3 : u₁ ≠ v₃ := fun h ↦ by have := fp.dist_v3; rw [← h] at *; omega
          have hu₁_v4 : u₁ ≠ v₄ := fun h ↦ by have := fp.hdist4; rw [← h] at *; omega
          have hau₁_3 : ¬ G.Adj u₁ v₃ := fun h ↦ by
            have := adj_dist_add_one hvu₁.reachable h; have := fp.dist_v3; omega
          have hau₁_4 : ¬ G.Adj u₁ v₄ := fun h ↦ by
            have := adj_dist_add_one hvu₁.reachable h; have := fp.hdist4; omega
          have htouch_u1 : ∀ w, Touch4 G v v₂ v₃ w → w ≠ u₁ := fun w hw h ↦ hw.2.1 (h ▸ hvu₁)
          by_cases hu₁_unf : IsVertexUnfrozen G L a u₁
          · obtain ⟨b₁, s₁, hs₁, hb₁L, hb₁_ne, hb₁_of_ne, hsupp₁, hl₁⟩ :=
              recolor_step_from_unfrozen ha u₁ hu₁_unf
            have hb1_v_au1 : ∀ z : V, G.Adj v z → b₁ z ≠ a u₁ := fun z hz ↦ by
              by_cases hzu : z = u₁
              · subst hzu; exact hb₁_ne
              · rw [hb₁_of_ne z hzu]; exact hau₁_uniq z hz hzu
            have hb₁_v_u1 : IsVertexUnfrozen G L b₁ v := ⟨a u₁, hau₁L,
              by rw [hb₁_of_ne v hvu₁.ne]; exact hau₁_v, hb1_v_au1⟩
            by_cases hadj_u1_v2 : G.Adj u₁ v₂
            · have hb₁_v2 := isVertexUnfrozen_of_recolor_neighbor (hplus v₂) hadj_u1_v2
                hf₂ hb₁_ne hb₁_of_ne
              obtain ⟨c, s₂, hs₂, hcv, hcv₄, hsupp₂, hl₂⟩ :=
                push_v2_to_v4 hplus fp hb₁L hb₁_v_u1 hb₁_v2
              have h12 := append_preserve hs₁ hs₂
                (fun d hd z hz ↦ hsupp₁ d hd z (htouch_u1 z hz)) hsupp₂
              exact ⟨c, _, h12.1, hcv, hcv₄, h12.2.1, by omega⟩
            · have hf2_b1 := not_unf_of_ne_not_adj hf₂ hb₁_of_ne hu₁_v2.symm hadj_u1_v2
              have hf3_b1 := not_unf_of_ne_not_adj hf₃ hb₁_of_ne hu₁_v3.symm hau₁_3
              have hf4_b1 := not_unf_of_ne_not_adj hf₄ hb₁_of_ne hu₁_v4.symm hau₁_4
              by_cases hb1_c0 : b₁ u₁ = c₀
              · by_cases hadj_u1_v1 : G.Adj u₁ v₁
                · obtain ⟨hau1_L1, hau1_u1⟩ :=
                    mem_list_and_unique_of_frozen_adj (hplus v₁) hadj_u1_v1 hf₁
                  have h_col_nbr : ∀ z : V, G.Adj v₁ z → b₁ z ≠ a u₁ := fun z hz ↦ by
                    by_cases hzu : z = u₁
                    · subst hzu; exact hb₁_ne
                    · rw [hb₁_of_ne z hzu]; exact hau1_u1 z hz hzu
                  obtain ⟨c, s₂, hs₂, hcv, hcv₄, hsupp₂, hl₂⟩ := pullback_from_v1_move hplus fp
                    hb₁L hb₁_v_u1 hf2_b1 hf3_b1 hf4_b1 (a u₁) hau1_L1
                    (by rw [hb₁_of_ne v₁ hu₁_v1.symm]; exact hau₁_v1) h_col_nbr
                    (by rw [hb₁_of_ne v₃ hu₁_v3.symm, ← h_v_v3]; exact hau₁_v)
                  have h12 := append_preserve hs₁ hs₂
                    (fun d hd z hz ↦ hsupp₁ d hd z (htouch_u1 z hz)) hsupp₂
                  exact ⟨c, _, h12.1, hcv, hcv₄, h12.2.1, by omega⟩
                · have hf1_b1 := not_unf_of_ne_not_adj hf₁ hb₁_of_ne hu₁_v1.symm hadj_u1_v1
                  obtain ⟨c, s₂, hs₂, hcv, hcv₄, hsupp₂, hl₂⟩ := miracle_four_steps hplus fp
                    hb₁L hf1_b1 hf2_b1 hf3_b1 hf4_b1 (a u₁) hau₁L
                    (by rw [hb₁_of_ne v hvu₁.ne]; exact hau₁_v) hb1_v_au1
                    (by rw [hb₁_of_ne v₂ hu₁_v2.symm, ← h_c0_v2]; exact hau₁_c0)
                  have h12 := append_preserve hs₁ hs₂
                    (fun d hd z hz ↦ hsupp₁ d hd z (htouch_u1 z hz)) hsupp₂
                  exact ⟨c, _, h12.1, hcv, hcv₄, h12.2.1, by omega⟩
              · have hb1_v_c0 : ∀ z : V, G.Adj v z → b₁ z ≠ c₀ := fun z hz ↦ by
                  by_cases hzu : z = u₁
                  · subst hzu; exact hb1_c0
                  · rw [hb₁_of_ne z hzu]; exact hc₀_nbr z hz
                obtain ⟨c, s₂, hs₂, hcv, hcv₄, hsupp₂, hl₂⟩ :=
                  unfreeze_v_and_v4_of_two_free hplus fp hb₁L hf2_b1 c₀ (a u₁) hc₀L
                    (by rw [hb₁_of_ne v hvu₁.ne]; exact hc₀_ne) hb1_v_c0 hau₁L
                    (by rw [hb₁_of_ne v hvu₁.ne]; exact hau₁_v) hb1_v_au1 hau₁_c0.symm
                have h12 := append_preserve hs₁ hs₂
                  (fun d hd z hz ↦ hsupp₁ d hd z (htouch_u1 z hz)) hsupp₂
                exact ⟨c, _, h12.1, hcv, hcv₄, h12.2.1, by omega⟩
          · obtain ⟨hv_Lu1, hv_uu1⟩ := mem_list_and_unique_of_frozen_adj (hplus u₁) hvu₁ hu₁_unf
            let b₁ := a.recolorVertex v c₀ hc₀_nbr
            obtain ⟨hs₁, _, _, hf2_b1, hf3_b1, hf4_b1, hsupp₁, hl₁⟩ :=
              step_v_to_c0 fp ha hf₂ hf₃ hf₄ c₀ hc₀L hc₀_ne hc₀_nbr
            have h2_nbr : ∀ z : V, G.Adj u₁ z → b₁ z ≠ a v := fun z hz ↦ by
              by_cases hzv : z = v
              · subst hzv; simpa [b₁] using hc₀_ne
              · rw [a.recolorVertex_of_ne v c₀ hc₀_nbr hzv]; exact hv_uu1 z hz hzv
            let b₂ := b₁.recolorVertex u₁ (a v) h2_nbr
            obtain ⟨hs₂, hb₂L, hsupp₂, hl₂⟩ := append_recolor hs₁ hsupp₁
              u₁ (a v) hv_Lu1 h2_nbr (fun h ↦ htouch_u1 _ h rfl)
            have hb₂_v_au1 : ∀ z : V, G.Adj v z → b₂ z ≠ a u₁ := fun z hz ↦ by
              by_cases hzu : z = u₁
              · subst hzu; simpa [b₂] using hau₁_v.symm
              · rw [b₁.recolorVertex_of_ne u₁ (a v) h2_nbr hzu,
                  a.recolorVertex_of_ne v c₀ hc₀_nbr hz.ne.symm]; exact hau₁_uniq z hz hzu
            have hb₂_v_eq : b₂ v = c₀ := by
              rw [b₁.recolorVertex_of_ne u₁ (a v) h2_nbr hvu₁.ne]; simp [b₁]
            have hb₂_v : IsVertexUnfrozen G L b₂ v :=
              ⟨a u₁, hau₁L, by rw [hb₂_v_eq]; exact hau₁_c0, hb₂_v_au1⟩
            by_cases hadj_u1_v2 : G.Adj u₁ v₂
            · have hb₂_v2 := isVertexUnfrozen_of_recolor_neighbor (hplus v₂) hadj_u1_v2 hf2_b1
                (by rw [a.recolorVertex_of_ne v c₀ hc₀_nbr hvu₁.ne.symm]
                    simpa [b₂] using hau₁_v.symm)
                (fun z hz ↦ b₁.recolorVertex_of_ne u₁ (a v) h2_nbr hz)
              obtain ⟨c, s₃, hs₃, hcv, hcv₄, hsupp₃, hl₃⟩ :=
                push_v2_to_v4 hplus fp hb₂L hb₂_v hb₂_v2
              have h123 := append_preserve hs₂ hs₃ hsupp₂ hsupp₃
              exact ⟨c, _, h123.1, hcv, hcv₄, h123.2.1, by rw [h123.2.2, hl₂, hl₁]; omega⟩
            · have hf2_b2 := not_unf_recolor (a v) h2_nbr hf2_b1 hu₁_v2.symm hadj_u1_v2
              have hf3_b2 := not_unf_recolor (a v) h2_nbr hf3_b1 hu₁_v3.symm hau₁_3
              have hf4_b2 := not_unf_recolor (a v) h2_nbr hf4_b1 hu₁_v4.symm hau₁_4
              by_cases hadj_u1_v1 : G.Adj u₁ v₁
              · obtain ⟨hau1_L1, hau1_u1⟩ :=
                  mem_list_and_unique_of_frozen_adj (hplus v₁) hadj_u1_v1 hf₁
                have h_col_nbr : ∀ z : V, G.Adj v₁ z → b₂ z ≠ a u₁ := fun z hz ↦ by
                  by_cases hzu : z = u₁
                  · subst hzu; simpa [b₂] using hau₁_v.symm
                  · by_cases hzv : z = v
                    · subst hzv; rw [hb₂_v_eq]; exact hau₁_c0.symm
                    · rw [b₁.recolorVertex_of_ne u₁ (a v) h2_nbr hzu,
                        a.recolorVertex_of_ne v c₀ hc₀_nbr hzv]; exact hau1_u1 z hz hzu
                have h_col_ne : a u₁ ≠ b₂ v₁ := by
                  rw [b₁.recolorVertex_of_ne u₁ (a v) h2_nbr hu₁_v1.symm,
                    a.recolorVertex_of_ne v c₀ hc₀_nbr fp.h01.ne.symm]; exact hau₁_v1
                have h_col_v3 : a u₁ ≠ b₂ v₃ := by
                  rw [b₁.recolorVertex_of_ne u₁ (a v) h2_nbr hu₁_v3.symm,
                    a.recolorVertex_of_ne v c₀ hc₀_nbr fp.ne03.symm, ← h_v_v3]; exact hau₁_v
                obtain ⟨c, s₃, hs₃, hcv, hcv₄, hsupp₃, hl₃⟩ :=
                  pullback_from_v1_move hplus fp hb₂L hb₂_v hf2_b2 hf3_b2 hf4_b2
                    (a u₁) hau1_L1 h_col_ne h_col_nbr h_col_v3
                have h123 := append_preserve hs₂ hs₃ hsupp₂ hsupp₃
                exact ⟨c, _, h123.1, hcv, hcv₄, h123.2.1, by rw [h123.2.2, hl₂, hl₁]; omega⟩
              · obtain ⟨hv_L1, hv_u1⟩ := mem_list_and_unique_of_frozen_adj (hplus v₁) fp.h01 hf₁
                let b₃ := b₂.recolorVertex v (a u₁) hb₂_v_au1
                obtain ⟨hs₃, _, hsupp₃, hl₃⟩ := append_recolor hs₂ hsupp₂ v (a u₁) hau₁L
                  hb₂_v_au1 (fun h ↦ h.1 rfl)
                have h4_nbr : ∀ z : V, G.Adj v₁ z → b₃ z ≠ a v := fun z hz ↦ by
                  by_cases hzv : z = v
                  · subst hzv; simpa [b₃] using hau₁_v
                  · have hzu : z ≠ u₁ := fun h ↦ hadj_u1_v1 (h ▸ hz.symm)
                    rw [b₂.recolorVertex_of_ne v (a u₁) hb₂_v_au1 hzv,
                      b₁.recolorVertex_of_ne u₁ (a v) h2_nbr hzu,
                      a.recolorVertex_of_ne v c₀ hc₀_nbr hzv]; exact hv_u1 z hz hzv
                let b₄ := b₃.recolorVertex v₁ (a v) h4_nbr
                obtain ⟨hs₄, hb₄L, hsupp₄, hl₄⟩ := append_recolor hs₃ hsupp₃ v₁ (a v) hv_L1 h4_nbr
                  (fun h ↦ (touch4_ne fp h).2.1 rfl)
                have hb₄_v : IsVertexUnfrozen G L b₄ v :=
                  isVertexUnfrozen_of_exists_ne_adj_eq (hplus v) b₄ hu₁_v1 hvu₁ fp.h01 (by
                    rw [b₃.recolorVertex_of_ne v₁ (a v) h4_nbr hu₁_v1,
                      b₂.recolorVertex_of_ne v (a u₁) hb₂_v_au1 hvu₁.ne.symm]; simp [b₂, b₄])
                have hb₄_v2 := isVertexUnfrozen_of_recolor_neighbor (hplus v₂) fp.h12
                  (not_unf_recolor (a u₁) hb₂_v_au1 hf2_b2 fp.ne02.symm fp.na02)
                  (by rw [b₂.recolorVertex_of_ne v (a u₁) hb₂_v_au1 fp.h01.ne.symm,
                        b₁.recolorVertex_of_ne u₁ (a v) h2_nbr hu₁_v1.symm,
                        a.recolorVertex_of_ne v c₀ hc₀_nbr fp.h01.ne.symm]
                      simpa [b₄] using a.valid fp.h01)
                  (fun z hz ↦ b₃.recolorVertex_of_ne v₁ (a v) h4_nbr hz)
                obtain ⟨c, s₅, hs₅, hcv, hcv₄, hsupp₅, hl₅⟩ :=
                  push_v2_to_v4 hplus fp hb₄L hb₄_v hb₄_v2
                have h12345 := append_preserve hs₄ hs₅ hsupp₄ hsupp₅
                exact ⟨c, _, h12345.1, hcv, hcv₄, h12345.2.1,
                  by rw [h12345.2.2, hl₄, hl₃, hl₂, hl₁]; omega⟩

private lemma unfreeze_v_and_v4_aux [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hplus : IsPlusList G L 1)
    {v v₁ v₂ v₃ v₄ : V} (fp : FourPath G v v₁ v₂ v₃ v₄) {a : G.Coloring α}
    (ha : a.RespectsList L) (hv : IsVertexUnfrozen G L a v) (hdeg : 3 ≤ G.degree v) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ IsVertexUnfrozen G L c v ∧
      IsVertexUnfrozen G L c v₄ ∧ (∀ d ∈ seq, ∀ z : V, Touch4 G v v₂ v₃ z → d z = a z) ∧
      seq.length - 1 ≤ 8 := by
  classical
  by_cases hv₄ : IsVertexUnfrozen G L a v₄
  · exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, hv, hv₄,
      fun d hd _ _ ↦ by rw [List.mem_singleton.mp hd], by simp⟩
  · by_cases hv₃ : IsVertexUnfrozen G L a v₃
    · obtain ⟨c, seq, hseq, _, hne, hof_ne, hsupp, hl⟩ := recolor_step_from_unfrozen ha v₃ hv₃
      exact ⟨c, seq, hseq, unf_of_ne_not_adj hv hof_ne fp.ne03 (fun h ↦ fp.na03 h.symm),
        isVertexUnfrozen_of_recolor_neighbor (hplus v₄) fp.h34 hv₄ hne hof_ne,
        fun d hd z hz ↦ hsupp d hd z (touch4_ne fp hz).2.2.2, hl.trans (by omega)⟩
    · by_cases hv₂ : IsVertexUnfrozen G L a v₂
      · obtain ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl⟩ := push_v2_to_v4 hplus fp ha hv hv₂
        exact ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl.trans (by omega)⟩
      · by_cases hv₁ : IsVertexUnfrozen G L a v₁
        · have ⟨c₀, hc₀L, hc₀_ne, hc₀_nbr⟩ := hv
          by_cases htwo : ∃ c₁ ∈ L v, c₁ ≠ a v ∧ (∀ z : V, G.Adj v z → a z ≠ c₁) ∧ c₀ ≠ c₁
          · obtain ⟨c₁, hc₁L, hc₁_ne, hc₁_nbr, hcc⟩ := htwo
            obtain ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl⟩ := unfreeze_v_and_v4_of_two_free hplus fp ha
              hv₂ c₀ c₁ hc₀L hc₀_ne hc₀_nbr hc₁L hc₁_ne hc₁_nbr hcc
            exact ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl.trans (by omega)⟩
          · push Not at htwo
            obtain ⟨col₁, hcol₁L, hcol₁_ne, hcol₁_nbr⟩ := hv₁
            by_cases hcol₁_v3 : col₁ ≠ a v₃
            · obtain ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl⟩ := pullback_from_v1_move hplus fp ha hv
                hv₂ hv₃ hv₄ col₁ hcol₁L hcol₁_ne hcol₁_nbr hcol₁_v3
              exact ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl.trans (by omega)⟩
            · push Not at hcol₁_v3
              by_cases hcol₁_c0 : col₁ ≠ c₀
              · let b₁ := a.recolorVertex v₁ col₁ hcol₁_nbr
                obtain ⟨hs₁, hb₁L, hsupp₁, hl₁⟩ := step_seq ha v₁ col₁ hcol₁L hcol₁_nbr
                have hb₁_v : IsVertexUnfrozen G L b₁ v := ⟨c₀, hc₀L,
                  by rw [a.recolorVertex_of_ne v₁ col₁ hcol₁_nbr fp.h01.ne]; exact hc₀_ne,
                  fun z hz ↦ by
                    by_cases hz1 : z = v₁
                    · subst hz1; simpa [b₁] using hcol₁_c0
                    · rw [a.recolorVertex_of_ne v₁ col₁ hcol₁_nbr hz1]; exact hc₀_nbr z hz⟩
                have hb₁_v2 := isVertexUnfrozen_of_recolor_neighbor (hplus v₂) fp.h12 hv₂
                  (by simpa [b₁] using hcol₁_ne) (fun _ ↦ a.recolorVertex_of_ne v₁ col₁ hcol₁_nbr)
                obtain ⟨c, s₂, hs₂, hcv, hcv₄, hsupp₂, hl₂⟩ :=
                  push_v2_to_v4 hplus fp hb₁L hb₁_v hb₁_v2
                have h12 := append_preserve hs₁ hs₂
                  (fun d hd z hz ↦ hsupp₁ d hd z (touch4_ne fp hz).2.1) hsupp₂
                exact ⟨c, _, h12.1, hcv, hcv₄, h12.2.1, by omega⟩
              · push Not at hcol₁_c0
                let b₁ := a.recolorVertex v c₀ hc₀_nbr
                obtain ⟨hs₁, hb₁L, hb₁_v, hf2_b1, hf3_b1, hf4_b1, hsupp₁, hl₁⟩ :=
                  step_v_to_c0 fp ha hv₂ hv₃ hv₄ c₀ hc₀L hc₀_ne hc₀_nbr
                by_cases hb1_v1 : IsVertexUnfrozen G L b₁ v₁
                · obtain ⟨col₁', hcol₁'L, hcol₁'_ne, hcol₁'_nbr⟩ := hb1_v1
                  have hcol₁'_v3 : col₁' ≠ b₁ v₃ := by
                    have h1 : col₁' ≠ b₁ v := (hcol₁'_nbr v fp.h01.symm).symm
                    have h2 : b₁ v = c₀ := by simp [b₁]
                    have h3 : b₁ v₃ = a v₃ := a.recolorVertex_of_ne v c₀ hc₀_nbr fp.ne03.symm
                    rw [h3, ← hcol₁_v3, hcol₁_c0, ← h2]; exact h1
                  obtain ⟨c, s₂, hs₂, hcv, hcv₄, hsupp₂, hl₂⟩ := pullback_from_v1_move hplus fp
                    hb₁L hb₁_v hf2_b1 hf3_b1 hf4_b1 col₁' hcol₁'L hcol₁'_ne hcol₁'_nbr hcol₁'_v3
                  have h12 := append_preserve hs₁ hs₂ hsupp₁ hsupp₂
                  exact ⟨c, _, h12.1, hcv, hcv₄, h12.2.1, by rw [h12.2.2, hl₁]; omega⟩
                · obtain ⟨c, s₂, hs₂, hcv, hcv₄, hsupp₂, hl₂⟩ := unfreeze_v_and_v4_of_v1_frozen
                    hplus fp hb₁L hb₁_v hdeg hb1_v1 hf2_b1 hf3_b1 hf4_b1
                  have h12 := append_preserve hs₁ hs₂ hsupp₁ hsupp₂
                  exact ⟨c, _, h12.1, hcv, hcv₄, h12.2.1, by rw [h12.2.2, hl₁]; omega⟩
        · obtain ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl⟩ :=
            unfreeze_v_and_v4_of_v1_frozen hplus fp ha hv hdeg hv₁ hv₂ hv₃ hv₄
          exact ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl.trans (by omega)⟩

/-- Stage 1 core local lemma (`unfreeze_v_and_v4`): given an unfrozen vertex `v` of degree `≥ 3`
and a shortest `v, v₄`-path `P` of length `4`, we can recolour in at most `10` steps touching only
`V(P) ∪ N(v)` (in fact excluding `v₄`) so that both `v` and `v₄` become unfrozen. -/
theorem unfreeze_v_and_v4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {a : G.Coloring α} (ha : a.RespectsList L)
    {v v₄ : V} (hv : IsVertexUnfrozen G L a v) (hdeg : 3 ≤ G.degree v)
    (P : G.Walk v v₄) (hP : P.length = G.dist v v₄) (hlen : P.length = 4) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ IsVertexUnfrozen G L c v ∧
      IsVertexUnfrozen G L c v₄ ∧
      (∀ d ∈ seq, ∀ u : V, u ∉ P.support → ¬ G.Adj v u → d u = a u) ∧
      seq.length - 1 ≤ 10 := by
  cases P with
  | nil => simp at hlen
  | cons h01 p1 => cases p1 with
    | nil => simp [Walk.length_cons] at hlen
    | cons h12 p2 => cases p2 with
      | nil => simp [Walk.length_cons] at hlen
      | cons h23 p3 => cases p3 with
        | nil => simp [Walk.length_cons] at hlen
        | cons h34 p4 => cases p4 with
          | cons _ _ => simp [Walk.length_cons] at hlen
          | nil =>
            rename_i v₁ v₂ v₃
            have hdist4 : G.dist v v₄ = 4 := by simpa [Walk.length_cons] using hP.symm
            obtain ⟨c, seq, hseq, hcv, hcv₄, hsupp, hl⟩ :=
              unfreeze_v_and_v4_aux hplus ⟨h01, h12, h23, h34, hdist4⟩ ha hv hdeg
            refine ⟨c, seq, hseq, hcv, hcv₄, fun d hd u huP hvu ↦ ?_, hl.trans (by omega)⟩
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, not_or] at huP
            exact hsupp d hd u ⟨huP.1, hvu, huP.2.2.1, huP.2.2.2.1⟩

private lemma recolor_x_and_w {G : SimpleGraph V} {L : V → Finset α}
    {v w x : V} {b_col : α} (hb_colL : b_col ∈ L w) (hwx : G.Adj w x)
    (hvx : 4 ≤ G.dist v x) (hvw : 5 ≤ G.dist v w)
    {c₀ : G.Coloring α} (hc₀L : c₀.RespectsList L)
    (hc₀_v : IsVertexUnfrozen G L c₀ v) (hc₀_x : IsVertexUnfrozen G L c₀ x)
    (hc₀x : c₀ x = b_col) (hc₀_nbr : ∀ z : V, G.Adj w z → z ≠ x → c₀ z ≠ b_col) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L c₀ c seq ∧ c w = b_col ∧ IsVertexUnfrozen G L c v ∧
      (∀ d ∈ seq, ∀ u : V, u ≠ x → u ≠ w → d u = c₀ u) ∧ seq.length - 1 ≤ 2 := by
  obtain ⟨c₁, s₁, hs₁, hc₁L, hc₁x_ne, hc₁_of_ne, hsupp₁, hl₁⟩ :=
    recolor_step_from_unfrozen hc₀L x hc₀_x
  have hw_free : ∀ z : V, G.Adj w z → c₁ z ≠ b_col := fun z hwz ↦ by
    by_cases hzx : z = x
    · subst hzx; exact hc₀x ▸ hc₁x_ne
    · rw [hc₁_of_ne z hzx]; exact hc₀_nbr z hwz hzx
  let c := c₁.recolorVertex w b_col hw_free
  obtain ⟨hs₂, _, hsupp₂, hl₂⟩ := step_seq hc₁L w b_col hb_colL hw_free
  have hcv := unf_recolor_of_dist_ge_two b_col hw_free
    (unf_of_dist_ge_two hc₀_v hc₁_of_ne (by omega)) (by omega)
  have h12 := append_preserve hs₁ hs₂ (fun d hd u (hu : u ≠ x ∧ u ≠ w) ↦ hsupp₁ d hd u hu.1)
    (fun d hd u (hu : u ≠ x ∧ u ≠ w) ↦ hsupp₂ d hd u hu.2)
  exact ⟨c, _, h12.1, by simp [c], hcv, fun d hd u hux huw ↦ h12.2.1 d hd u ⟨hux, huw⟩, by omega⟩

private lemma finish_xw {G : SimpleGraph V} {L : V → Finset α}
    {a b c₀ : G.Coloring α} {s₀ : List (G.Coloring α)} {v w x : V} {P : G.Walk v w}
    {bound : ℕ} (hwx : G.Adj w x) (hx_bad : G.Adj w x ∧ a x = b w) (hvx : 4 ≤ G.dist v x)
    (hvw : 5 ≤ G.dist v w) (hb : b.RespectsList L) (hs₀ : IsListRecoloringSeqFrom L a c₀ s₀)
    (hp₀ : ∀ d ∈ s₀, ∀ u : V, u ∉ P.support → ¬ G.Adj v u → ¬ (G.Adj w u ∧ a u = b w) →
      d u = a u)
    (hc₀_v : IsVertexUnfrozen G L c₀ v) (hc₀_x : IsVertexUnfrozen G L c₀ x)
    (hc₀x : c₀ x = b w) (hc₀_nbr : ∀ z : V, G.Adj w z → z ≠ x → c₀ z ≠ b w)
    (hlen : s₀.length - 1 + 2 ≤ bound) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ c w = b w ∧ IsVertexUnfrozen G L c v ∧
      (∀ d ∈ seq, ∀ u : V, u ∉ P.support → ¬ G.Adj v u → ¬ (G.Adj w u ∧ a u = b w) →
        d u = a u) ∧
      seq.length - 1 ≤ bound := by
  have hc₀L := hs₀.2 c₀ (List.mem_of_getLast? hs₀.1.2.2)
  obtain ⟨c, s₁, hs₁, hcw, hcv, hsupp₁, hl₁⟩ :=
    recolor_x_and_w (hb w) hwx hvx hvw hc₀L hc₀_v hc₀_x hc₀x hc₀_nbr
  have h := append_preserve (P := fun u ↦ u ∉ P.support ∧ ¬ G.Adj v u ∧ ¬ (G.Adj w u ∧ a u = b w))
    hs₀ hs₁ (fun d hd u hu ↦ hp₀ d hd u hu.1 hu.2.1 hu.2.2)
    (fun d hd u hu ↦ hsupp₁ d hd u (fun e ↦ hu.2.2 (e ▸ hx_bad))
      (fun e ↦ hu.1 (e ▸ P.end_mem_support)))
  exact ⟨c, _, h.1, hcw, hcv, fun d hd u h1 h2 h3 ↦ h.2.1 d hd u ⟨h1, h2, h3⟩,
    h.2.2 ▸ Nat.le_trans (Nat.add_le_add_left hl₁ _) hlen⟩

private lemma fix_bad_penultimate [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1)
    {v v₁ v₂ v₃ v₄ w : V} (fp : FourPath G v v₁ v₂ v₃ v₄)
    (P_tail : G.Walk v₄ w) (hPtail_dist : P_tail.length = G.dist v₄ w)
    (hPtail_notnil : ¬ P_tail.Nil) (hPtail_ge4 : ∀ z ∈ P_tail.support, 4 ≤ G.dist v z)
    (hvw_dist : 5 ≤ G.dist v w) (hdeg : 3 ≤ G.degree v) {b_col : α} (hb_colL : b_col ∈ L w)
    {c₅ : G.Coloring α} (hc₅L : c₅.RespectsList L) (hc₅_v : IsVertexUnfrozen G L c₅ v)
    (hc₅_w_ne : c₅ w ≠ b_col)
    (hc₅_nbr_ne : ∀ z : V, G.Adj w z → z ≠ P_tail.penultimate → c₅ z ≠ b_col) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L c₅ c seq ∧ c w = b_col ∧ IsVertexUnfrozen G L c v ∧
      (∀ d ∈ seq, ∀ u : V, u ∉ P_tail.support → Touch4 G v v₂ v₃ u → u ≠ w → d u = c₅ u) ∧
      seq.length - 1 ≤ P_tail.length + 12 := by
  classical
  have hw'w : G.Adj P_tail.penultimate w := P_tail.adj_penultimate hPtail_notnil
  have hw'_mem : P_tail.penultimate ∈ P_tail.support := penultimate_mem_support hPtail_notnil
  have hw'_ge4 : 4 ≤ G.dist v P_tail.penultimate := hPtail_ge4 P_tail.penultimate hw'_mem
  have hPtail_pos : 1 ≤ P_tail.length := Walk.not_nil_iff_lt_length.mp hPtail_notnil
  by_cases hc₅_pen : c₅ P_tail.penultimate = b_col
  · by_cases hpen_unf : IsVertexUnfrozen G L c₅ P_tail.penultimate
    · obtain ⟨c, seq, hseq, hcw, hcv, hsupp, hl⟩ :=
        recolor_x_and_w hb_colL hw'w.symm hw'_ge4 hvw_dist hc₅L hc₅_v hpen_unf hc₅_pen hc₅_nbr_ne
      exact ⟨c, seq, hseq, hcw, hcv,
        fun d hd u huP _ huw ↦ hsupp d hd u (fun h ↦ huP (h ▸ hw'_mem)) huw, hl.trans (by omega)⟩
    · obtain ⟨c₆, s₆, hs₆, hc₆_v, hc₆_v4, hsupp₆, hl₆⟩ :=
        unfreeze_v_and_v4_aux hplus fp hc₅L hc₅_v hdeg
      have hc₆L : c₆.RespectsList L := hs₆.2 c₆ (List.mem_of_getLast? hs₆.1.2.2)
      have hc₆_Nw : ∀ z : V, (z = w ∨ G.Adj w z) → c₆ z = c₅ z := fun z hz ↦ by
        refine hsupp₆ c₆ (List.mem_of_getLast? hs₆.1.2.2) z (touch4_of_dist_ge_four fp ?_)
        rcases hz with rfl | hadj
        · omega
        · have hr : G.Reachable v z := ((Walk.cons fp.h01 (Walk.cons fp.h12
            (Walk.cons fp.h23 (Walk.cons fp.h34 .nil)))).append P_tail).reachable.trans
            hadj.reachable
          have htri := adj_dist_add_one hr hadj.symm; omega
      have hc₆_pen : c₆ P_tail.penultimate = b_col :=
        (hc₆_Nw P_tail.penultimate (Or.inr hw'w.symm)).trans hc₅_pen
      have hc₆_nbr_ne : ∀ z : V, G.Adj w z → z ≠ P_tail.penultimate → c₆ z ≠ b_col :=
        fun z hwz hzw' ↦ by rw [hc₆_Nw z (Or.inr hwz)]; exact hc₅_nbr_ne z hwz hzw'
      by_cases hpen_unf6 : IsVertexUnfrozen G L c₆ P_tail.penultimate
      · obtain ⟨c, s₇, hs₇, hcw, hcv, hsupp₇, hl₇⟩ := recolor_x_and_w hb_colL hw'w.symm hw'_ge4
          hvw_dist hc₆L hc₆_v hpen_unf6 hc₆_pen hc₆_nbr_ne
        have h67 := append_preserve hs₆ hs₇
          (fun d hd z (hz : z ∉ P_tail.support ∧ Touch4 G v v₂ v₃ z ∧ z ≠ w) ↦ hsupp₆ d hd z hz.2.1)
          (fun d hd z (hz : z ∉ P_tail.support ∧ Touch4 G v v₂ v₃ z ∧ z ≠ w) ↦
            hsupp₇ d hd z (fun h ↦ hz.1 (h ▸ hw'_mem)) hz.2.2)
        exact ⟨c, _, h67.1, hcw, hcv, fun d hd u hu ht huw ↦ h67.2.1 d hd u ⟨hu, ht, huw⟩,
          by rw [h67.2.2]; omega⟩
      · let P₀ := P_tail.dropLast
        have hP₀_len : P₀.length = G.dist v₄ P_tail.penultimate :=
          SimpleGraph.length_eq_dist_of_subwalk hPtail_dist
            (P_tail.isSubwalk_take (P_tail.length - 1))
        have hP₀_supp : ∀ z ∈ P₀.support, z ∈ P_tail.support := fun z hz ↦ by
          rw [← P_tail.support_dropLast_concat hPtail_notnil]; exact List.mem_append_left _ hz
        obtain ⟨c₇, s₇, hs₇, hc₇_unf, hsupp₇, hl₇⟩ :=
          unfreeze_along_path hplus hc₆L P₀ hP₀_len hc₆_v4
        have hc₇L : c₇.RespectsList L := hs₇.2 c₇ (List.mem_of_getLast? hs₇.1.2.2)
        have hc₇_v := unf_v_of_ge4 P₀.support hc₆_v (fun z hz ↦ hPtail_ge4 z (hP₀_supp z hz))
          (fun z hz ↦ hsupp₇ c₇ (List.mem_of_getLast? hs₇.1.2.2) z (Or.inl hz))
        have hc₇_pen : c₇ P_tail.penultimate = b_col := by
          rw [hsupp₇ c₇ (List.mem_of_getLast? hs₇.1.2.2) P_tail.penultimate (Or.inr rfl), hc₆_pen]
        have hc₇_nbr_ne : ∀ z : V, G.Adj w z → z ≠ P_tail.penultimate → c₇ z ≠ b_col :=
          fun z hwz hzw' ↦ by
            have hz_not : z ∉ P₀.support := fun h ↦
              no_adj_end_of_mem_dropLast_ne hPtail_dist hPtail_notnil h hzw' hwz
            rw [hsupp₇ c₇ (List.mem_of_getLast? hs₇.1.2.2) z (Or.inl hz_not)]
            exact hc₆_nbr_ne z hwz hzw'
        obtain ⟨c, s₈, hs₈, hcw, hcv, hsupp₈, hl₈⟩ := recolor_x_and_w hb_colL hw'w.symm hw'_ge4
          hvw_dist hc₇L hc₇_v hc₇_unf hc₇_pen hc₇_nbr_ne
        have h67 := append_preserve hs₆ hs₇
          (fun d hd z (hz : z ∉ P_tail.support ∧ Touch4 G v v₂ v₃ z ∧ z ≠ w) ↦ hsupp₆ d hd z hz.2.1)
          (fun d hd z (hz : z ∉ P_tail.support ∧ Touch4 G v v₂ v₃ z ∧ z ≠ w) ↦
            hsupp₇ d hd z (Or.inl fun h ↦ hz.1 (hP₀_supp z h)))
        have h678 := append_preserve h67.1 hs₈ h67.2.1
          (fun d hd z (hz : z ∉ P_tail.support ∧ Touch4 G v v₂ v₃ z ∧ z ≠ w) ↦
            hsupp₈ d hd z (fun h ↦ hz.1 (h ▸ hw'_mem)) hz.2.2)
        have hlen_p0 : G.dist v₄ P_tail.penultimate ≤ P_tail.length - 1 := by
          rw [← hP₀_len, Walk.length_dropLast]
        exact ⟨c, _, h678.1, hcw, hcv,
          fun d hd u hu ht huw ↦ h678.2.1 d hd u ⟨hu, ht, huw⟩,
          by rw [h678.2.2, h67.2.2]; omega⟩
  · have hw_free : ∀ z : V, G.Adj w z → c₅ z ≠ b_col := fun z hwz ↦ by
      by_cases hzw' : z = P_tail.penultimate
      · subst hzw'; exact hc₅_pen
      · exact hc₅_nbr_ne z hwz hzw'
    let c := c₅.recolorVertex w b_col hw_free
    obtain ⟨hs₆, _, hsupp₆, hl₆⟩ := step_seq hc₅L w b_col hb_colL hw_free
    have hcv := unf_recolor_of_dist_ge_two b_col hw_free hc₅_v (by omega)
    exact ⟨c, _, hs₆, by simp [c], hcv, fun d hd z _ _ hzw ↦ hsupp₆ d hd z hzw, by omega⟩

private lemma finish_via_P0 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1)
    {a b c₂ : G.Coloring α} {s₁₂ : List (G.Coloring α)} {v v₄ w x u : V}
    {P : G.Walk v w} {P_tail : G.Walk v₄ w}
    (hb : b.RespectsList L) (hwx : G.Adj w x) (hx_bad : G.Adj w x ∧ a x = b w)
    (hvx_ge4 : 4 ≤ G.dist v x) (hvw_dist : 5 ≤ G.dist v w)
    (hPtail_dist : P_tail.length = G.dist v₄ w) (hPtail_notnil : ¬ P_tail.Nil)
    (hPtail_supp : ∀ z ∈ P_tail.support, z ∈ P.support)
    (hPtail_ge4 : ∀ z ∈ P_tail.support, 4 ≤ G.dist v z) (hlen_sum : P_tail.length + 4 = P.length)
    (hs₁₂ : IsListRecoloringSeqFrom L a c₂ s₁₂)
    (hp₁₂ : ∀ d ∈ s₁₂, ∀ z : V, (z ∉ P.support ∧ ¬ G.Adj v z ∧ ¬ (G.Adj w z ∧ a z = b w)) →
      d z = a z)
    (hlen₁₂ : s₁₂.length - 1 ≤ G.degree w + 10)
    (hc₂_v : IsVertexUnfrozen G L c₂ v) (hc₂_v4 : IsVertexUnfrozen G L c₂ v₄)
    (hc₂x : c₂ x = b w) (hc₂_nbr_ne : ∀ z : V, G.Adj w z → z ≠ x → c₂ z ≠ b w)
    (hu_supp : u ∈ P_tail.dropLast.support)
    (hux : u = x ∨ (G.Adj x u ∧ x ∉ P_tail.dropLast.support)) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ c w = b w ∧ IsVertexUnfrozen G L c v ∧
      (∀ d ∈ seq, ∀ z : V, z ∉ P.support → ¬ G.Adj v z → ¬ (G.Adj w z ∧ a z = b w) →
        d z = a z) ∧
      seq.length - 1 ≤ 2 * P.length + G.degree w + 25 := by
  classical
  have hc₂L := hs₁₂.2 c₂ (List.mem_of_getLast? hs₁₂.1.2.2)
  have hP₀_supp : ∀ z ∈ P_tail.dropLast.support, z ∈ P_tail.support := fun z hz ↦ by
    rw [← P_tail.support_dropLast_concat hPtail_notnil]; exact List.mem_append_left _ hz
  obtain ⟨hPu_dist, hPu_le, hPu_noadj⟩ :=
    prefix_takeUntil_shortest hPtail_dist hPtail_notnil hu_supp
  let Pu := P_tail.dropLast.takeUntil u hu_supp
  obtain ⟨c₃, seq₃, hseq₃, hc₃u_unf, hsupp₃, hlen₃⟩ :=
    unfreeze_along_path hplus hc₂L Pu hPu_dist hc₂_v4
  have hc₃L := hseq₃.2 c₃ (List.mem_of_getLast? hseq₃.1.2.2)
  have hc₃_v := unf_v_of_ge4 Pu.support hc₂_v
    (fun z hz ↦ hPtail_ge4 z
      (hP₀_supp z (Walk.support_takeUntil_subset_support _ hu_supp hz)))
    (fun z hz ↦ hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) z (Or.inl hz))
  have h123 := append_preserve hs₁₂ hseq₃ hp₁₂ (fun d hd z hz ↦ hsupp₃ d hd z
    (Or.inl fun h ↦ hz.1 (hPtail_supp z (hP₀_supp z
      (Walk.support_takeUntil_subset_support _ hu_supp h)))))
  have hlen_Pu : G.dist v₄ u ≤ P_tail.length - 1 := by rw [← hPu_dist]; exact hPu_le
  rcases hux with rfl | ⟨hxu, hx_supp⟩
  · have hc₃x : c₃ u = b w := by
      rw [hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) u (Or.inr rfl), hc₂x]
    have hc₃_nbr : ∀ z : V, G.Adj w z → z ≠ u → c₃ z ≠ b w := fun z hwz hzx ↦ by
      have hzPu : z ∉ Pu.support := fun h ↦ (hPu_noadj z h hzx).2 hwz
      rw [hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) z (Or.inl hzPu)]; exact hc₂_nbr_ne z hwz hzx
    exact finish_xw hwx hx_bad hvx_ge4 hvw_dist hb h123.1
      (fun d hd z h1 h2 h3 ↦ h123.2.1 d hd z ⟨h1, h2, h3⟩) hc₃_v hc₃u_unf hc₃x hc₃_nbr
      (by rw [h123.2.2]; omega)
  · have hxu_ne : x ≠ u := fun h ↦ hx_supp (h ▸ hu_supp)
    have hx_not_Pu : x ∉ Pu.support := fun h ↦
      hx_supp (Walk.support_takeUntil_subset_support _ hu_supp h)
    have hc₃x : c₃ x = b w := by
      rw [hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) x (Or.inl hx_not_Pu), hc₂x]
    have hc₃_nbr : ∀ z : V, G.Adj w z → z ≠ x → c₃ z ≠ b w := fun z hwz hzx ↦ by
      by_cases hzu : z = u
      · rw [hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) z (Or.inr hzu)]
        exact hc₂_nbr_ne z hwz hzx
      · have hzPu : z ∉ Pu.support := fun h ↦ (hPu_noadj z h hzu).2 hwz
        rw [hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) z (Or.inl hzPu)]
        exact hc₂_nbr_ne z hwz hzx
    by_cases hxf₃ : IsVertexUnfrozen G L c₃ x
    · exact finish_xw hwx hx_bad hvx_ge4 hvw_dist hb h123.1
        (fun d hd z h1 h2 h3 ↦ h123.2.1 d hd z ⟨h1, h2, h3⟩) hc₃_v hxf₃ hc₃x hc₃_nbr
        (by rw [h123.2.2]; omega)
    · obtain ⟨c₄, seq₄, hseq₄, _, hc₄u_ne, hc₄_of_ne, hsupp₄, hlen₄⟩ :=
        recolor_step_from_unfrozen hc₃L u hc₃u_unf
      have hxf₄ := isVertexUnfrozen_of_recolor_neighbor (hplus x) hxu.symm hxf₃ hc₄u_ne hc₄_of_ne
      have hc₄x : c₄ x = b w := by rw [hc₄_of_ne x hxu_ne]; exact hc₃x
      have hc₄_nbr : ∀ z : V, G.Adj w z → z ≠ x → c₄ z ≠ b w := fun z hwz hzx ↦ by
        by_cases hzu : z = u
        · subst hzu; exact fun h ↦ c₄.valid hxu.symm (h.trans hc₄x.symm)
        · rw [hc₄_of_ne z hzu]; exact hc₃_nbr z hwz hzx
      have hu_ge4 : 4 ≤ G.dist v u := hPtail_ge4 u (hP₀_supp u hu_supp)
      have hc₄_v := unf_of_dist_ge_two hc₃_v hc₄_of_ne (by omega)
      have h1234 := append_preserve h123.1 hseq₄ h123.2.1 (fun d hd z hz ↦
        hsupp₄ d hd z (fun h ↦ hz.1 (hPtail_supp z (hP₀_supp z (h ▸ hu_supp)))))
      exact finish_xw hwx hx_bad hvx_ge4 hvw_dist hb h1234.1
        (fun d hd z h1 h2 h3 ↦ h1234.2.1 d hd z ⟨h1, h2, h3⟩) hc₄_v hxf₄ hc₄x hc₄_nbr
        (by rw [h1234.2.2, h123.2.2]; omega)

/-- Stage 1 main theorem (`fixVertex_keep_unfrozen`): given an unfrozen vertex `v` of degree `≥ 3`
and a shortest `v, w`-path `P` of length `≥ 5`, we can recolour `a` to set `w` to `b w` in at most
`2 * P.length + G.degree w + 25` steps touching only `V(P) ∪ N(v) ∪ (N(w) ∩ a⁻¹(b w))`, while
keeping `v` unfrozen. -/
theorem fixVertex_keep_unfrozen [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    {v w : V} (hv : IsVertexUnfrozen G L a v) (hdeg : 3 ≤ G.degree v)
    (P : G.Walk v w) (hP : P.length = G.dist v w) (h5 : 5 ≤ P.length) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧ c w = b w ∧ IsVertexUnfrozen G L c v ∧
      (∀ d ∈ seq, ∀ u : V, u ∉ P.support → ¬ G.Adj v u → ¬ (G.Adj w u ∧ a u = b w) →
        d u = a u) ∧
      seq.length - 1 ≤ 2 * P.length + G.degree w + 25 := by
  classical
  obtain ⟨c₁, seq₁, hseq₁, hres₁, hsupp₁, hlen₁, _, _⟩ :=
    recolouringToUniqueBadNeighbour hplus ha hb w
  have hc₁L : c₁.RespectsList L := hseq₁.2 c₁ (List.mem_of_getLast? hseq₁.1.2.2)
  have hvw_dist : 5 ≤ G.dist v w := hP ▸ h5
  have hN_v_untouched : ∀ d ∈ seq₁, ∀ z : V, (z = v ∨ G.Adj v z) → d z = a z := fun d hd z hz ↦ by
    have hzd := dist_le_one_of_eq_or_adj hz
    have hzw : z ≠ w := fun h ↦ by subst h; omega
    have hnadj : ¬ G.Adj w z := fun hwz ↦ by
      have hrvz : G.Reachable v z := hz.elim (fun h ↦ h ▸ Reachable.refl _) (fun h ↦ h.reachable)
      have htri := adj_dist_add_one hrvz hwz.symm; omega
    exact hsupp₁ d hd z hzw fun h ↦ hnadj h.1
  have hc₁_v := isVertexUnfrozen_of_agree_nbr hv
    (hN_v_untouched c₁ (List.mem_of_getLast? hseq₁.1.2.2))
  have hsupp_seq₁ : ∀ d ∈ seq₁, ∀ u : V,
      u ∉ P.support → ¬ G.Adj v u → ¬ (G.Adj w u ∧ a u = b w) → d u = a u :=
    fun d hd u huP _ hnot ↦ hsupp₁ d hd u (fun h ↦ huP (h ▸ P.end_mem_support)) hnot
  rcases hres₁ with hc₁w | ⟨x, hwx, hc₁x, hwf, hxf, huniq⟩
  · exact ⟨c₁, seq₁, hseq₁, hc₁w, hc₁_v, hsupp_seq₁, hlen₁.trans (by omega)⟩
  · have hx_bad : G.Adj w x ∧ a x = b w := ⟨hwx, by
      by_contra hne
      have heq := hsupp₁ c₁ (List.mem_of_getLast? hseq₁.1.2.2) x hwx.ne' fun h ↦ hne h.2
      exact hne (heq.symm.trans hc₁x)⟩
    have hvx_ge4 : 4 ≤ G.dist v x := by
      have h1 := adj_dist_add_one (P.reachable.trans hwx.reachable) hwx.symm; omega
    obtain ⟨v₁, v₂, v₃, v₄, h01, h12, h23, h34, P_tail,
        hP₄_dist, hPtail_dist, hlen_sum, hP₄_supp, hPtail_supp, hPtail_ge4⟩ :=
      split_walk_four P hP (by omega)
    let P₄ : G.Walk v v₄ := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 .nil)))
    have hdist4 : G.dist v v₄ = 4 := by simpa [P₄, Walk.length_cons] using hP₄_dist.symm
    let fp : FourPath G v v₁ v₂ v₃ v₄ := ⟨h01, h12, h23, h34, hdist4⟩
    have hPtail_pos : 1 ≤ P_tail.length := by omega
    have hPtail_notnil : ¬ P_tail.Nil := Walk.not_nil_iff_lt_length.mpr hPtail_pos
    obtain ⟨c₂, seq₂, hseq₂, hc₂_v, hc₂_v4, hsupp₂, hlen₂⟩ :=
      unfreeze_v_and_v4_aux hplus fp hc₁L hc₁_v hdeg
    have hc₂L : c₂.RespectsList L := hseq₂.2 c₂ (List.mem_of_getLast? hseq₂.1.2.2)
    have hinv₂ : ∀ d ∈ seq₂, ∀ u : V,
        (u ∉ P.support ∧ ¬ G.Adj v u ∧ ¬ (G.Adj w u ∧ a u = b w)) → d u = c₁ u := by
      intro d hd u ⟨huP, hvu, _⟩
      have huP4 : u ∉ P₄.support := fun h ↦ huP (hP₄_supp u h)
      simp only [P₄, Walk.support_cons, Walk.support_nil, List.mem_cons, not_or] at huP4
      exact hsupp₂ d hd u ⟨huP4.1, hvu, huP4.2.2.1, huP4.2.2.2.1⟩
    have h12 := append_preserve hseq₁ hseq₂
      (fun d hd u hu ↦ hsupp_seq₁ d hd u hu.1 hu.2.1 hu.2.2) hinv₂
    have hlen₁₂ : (seq₁ ++ seq₂.tail).length - 1 ≤ G.degree w + 10 := by
      rw [h12.2.2]; omega
    have hc₂_Nw : ∀ z : V, (z = w ∨ G.Adj w z) → c₂ z = c₁ z := fun z hz ↦ by
      refine hsupp₂ c₂ (List.mem_of_getLast? hseq₂.1.2.2) z (touch4_of_dist_ge_four fp ?_)
      rcases hz with rfl | hadj
      · omega
      · have h1 := adj_dist_add_one (P.reachable.trans hadj.reachable) hadj.symm; omega
    have hc₂x : c₂ x = b w := (hc₂_Nw x (Or.inr hwx)).trans hc₁x
    have hc₂_nbr_ne : ∀ z : V, G.Adj w z → z ≠ x → c₂ z ≠ b w := fun z hwz hzx ↦ by
      rw [hc₂_Nw z (Or.inr hwz)]; exact fun h ↦ hzx (huniq z hwz h)
    by_cases hx_unf : IsVertexUnfrozen G L c₂ x
    · exact finish_xw hwx hx_bad hvx_ge4 hvw_dist hb h12.1
        (fun d hd u h1 h2 h3 ↦ h12.2.1 d hd u ⟨h1, h2, h3⟩) hc₂_v hx_unf hc₂x hc₂_nbr_ne (by omega)
    · let P₀ := P_tail.dropLast
      have hP₀_supp : ∀ z ∈ P₀.support, z ∈ P_tail.support := fun z hz ↦ by
        rw [← P_tail.support_dropLast_concat hPtail_notnil]; exact List.mem_append_left _ hz
      by_cases hx_supp : x ∈ P₀.support
      · exact finish_via_P0 hplus hb hwx hx_bad hvx_ge4 hvw_dist hPtail_dist hPtail_notnil
          hPtail_supp hPtail_ge4 hlen_sum h12.1 h12.2.1 hlen₁₂ hc₂_v hc₂_v4 hc₂x hc₂_nbr_ne
          hx_supp (Or.inl rfl)
      · by_cases hex : ∃ u ∈ P₀.support, G.Adj x u
        · obtain ⟨u, hu_supp, hxu⟩ := hex
          exact finish_via_P0 hplus hb hwx hx_bad hvx_ge4 hvw_dist hPtail_dist hPtail_notnil
            hPtail_supp hPtail_ge4 hlen_sum h12.1 h12.2.1 hlen₁₂ hc₂_v hc₂_v4 hc₂x hc₂_nbr_ne
            hu_supp (Or.inr ⟨hxu, hx_supp⟩)
        · push Not at hex
          have hx_not_Ptail : x ∉ P_tail.support := by
            rw [← P_tail.support_dropLast_concat hPtail_notnil, List.mem_append, List.mem_singleton]
            exact fun h ↦ h.elim hx_supp (fun hxw ↦ hwx.ne' hxw)
          obtain ⟨c₃, seq₃, hseq₃, hc₃w_unf, hsupp₃, hlen₃⟩ :=
            unfreeze_along_path hplus hc₂L P_tail hPtail_dist hc₂_v4
          have hc₃L : c₃.RespectsList L := hseq₃.2 c₃ (List.mem_of_getLast? hseq₃.1.2.2)
          have hc₃_v := unf_v_of_ge4 P_tail.support hc₂_v hPtail_ge4
            (fun z hz ↦ hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) z (Or.inl hz))
          have hc₃_x : c₃ x = b w := by
            rw [hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) x (Or.inl hx_not_Ptail), hc₂x]
          have hxf₃ : ¬ IsVertexUnfrozen G L c₃ x := by
            refine not_isVertexUnfrozen_of_agree_nbr hx_unf fun z hz ↦
              hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) z ?_
            rcases hz with rfl | hxz
            · exact Or.inl hx_not_Ptail
            · by_cases hzw : z = w
              · exact Or.inr hzw
              · refine Or.inl fun hzP ↦ ?_
                rw [← P_tail.support_dropLast_concat hPtail_notnil, List.mem_append,
                  List.mem_singleton] at hzP
                exact hzP.elim (fun h ↦ hex z h hxz) hzw
          obtain ⟨c₄, seq₄, hseq₄, hc₄L, hc₄w_ne, hc₄_of_ne, hsupp₄, hlen₄⟩ :=
            recolor_step_from_unfrozen hc₃L w hc₃w_unf
          have hxf₄ := isVertexUnfrozen_of_recolor_neighbor (hplus x) hwx hxf₃ hc₄w_ne hc₄_of_ne
          have hc₄_x : c₄ x = b w := by rw [hc₄_of_ne x hwx.ne']; exact hc₃_x
          have hc₄_v := unf_of_dist_ge_two hc₃_v hc₄_of_ne (by omega)
          obtain ⟨c₅, seq₅, hseq₅, hc₅L, hc₅x_ne, hc₅_of_ne, hsupp₅, hlen₅⟩ :=
            recolor_step_from_unfrozen hc₄L x hxf₄
          have hc₅_v := unf_of_dist_ge_two hc₄_v hc₅_of_ne (by omega)
          have hc₅_w_ne : c₅ w ≠ b w := by
            rw [hc₅_of_ne w hwx.ne]; exact fun h ↦ c₄.valid hwx (h.trans hc₄_x.symm)
          have hc₅_nbr_ne : ∀ z : V, G.Adj w z → z ≠ P_tail.penultimate → c₅ z ≠ b w := by
            intro z hwz hzpen
            by_cases hzx : z = x
            · subst hzx; exact hc₄_x ▸ hc₅x_ne
            · have hz_not_P₀ : z ∉ P₀.support := fun h ↦
                no_adj_end_of_mem_dropLast_ne hPtail_dist hPtail_notnil h hzpen hwz
              have hz_not_Ptail : z ∉ P_tail.support := by
                rw [← P_tail.support_dropLast_concat hPtail_notnil, List.mem_append,
                  List.mem_singleton]
                exact fun h ↦ h.elim hz_not_P₀ (fun hzw ↦ hwz.ne hzw.symm)
              rw [hc₅_of_ne z hzx, hc₄_of_ne z hwz.ne',
                hsupp₃ c₃ (List.mem_of_getLast? hseq₃.1.2.2) z (Or.inl hz_not_Ptail)]
              exact hc₂_nbr_ne z hwz hzx
          obtain ⟨c, s₆, hs₆, hcw, hcv, hsupp₆, hl₆⟩ := fix_bad_penultimate hplus fp P_tail
            hPtail_dist hPtail_notnil hPtail_ge4 hvw_dist hdeg (hb w) hc₅L hc₅_v hc₅_w_ne hc₅_nbr_ne
          have h123 := append_preserve h12.1 hseq₃ h12.2.1
            (fun d hd z hz ↦ hsupp₃ d hd z (Or.inl fun h ↦ hz.1 (hPtail_supp z h)))
          have h1234 := append_preserve h123.1 hseq₄ h123.2.1
            (fun d hd z hz ↦ hsupp₄ d hd z (fun h ↦ hz.1 (h ▸ P.end_mem_support)))
          have h12345 := append_preserve h1234.1 hseq₅ h1234.2.1
            (fun d hd z hz ↦ hsupp₅ d hd z (fun h ↦ hz.2.2 (h ▸ hx_bad)))
          have h123456 := append_preserve h12345.1 hs₆ h12345.2.1 (fun d hd z hz ↦ by
            refine hsupp₆ d hd z (fun h ↦ hz.1 (hPtail_supp z h)) ?_
              (fun h ↦ hz.1 (h ▸ P.end_mem_support))
            have hP4 : z ∉ P₄.support := fun h ↦ hz.1 (hP₄_supp z h)
            simp only [P₄, Walk.support_cons, Walk.support_nil, List.mem_cons, not_or] at hP4
            exact ⟨hP4.1, hz.2.1, hP4.2.2.1, hP4.2.2.2.1⟩)
          have hlen_all : ((seq₁ ++ seq₂.tail) ++ seq₃.tail ++ seq₄.tail ++ seq₅.tail ++
              s₆.tail).length - 1 ≤ 2 * P.length + G.degree w + 25 := by
            rw [h123456.2.2, h12345.2.2, h1234.2.2, h123.2.2]
            have : G.dist v₄ w = P_tail.length := hPtail_dist.symm
            omega
          exact ⟨c, _, h123456.1, hcw, hcv,
            fun d hd z hzP hzv hnot ↦ h123456.2.1 d hd z ⟨hzP, hzv, hnot⟩, hlen_all⟩

end Stage1

end Papers.arxiv_2505_08020
