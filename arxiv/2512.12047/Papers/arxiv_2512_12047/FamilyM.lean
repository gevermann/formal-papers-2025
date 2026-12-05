module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martín Matamala and Luciano
Villarroel-Sepúlveda, "Chen-Chvátal Conjecture for Graphs of Diameter 3",
arXiv:2512.12047 (v1), https://arxiv.org/abs/2512.12047v1. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2512_12047.SporadicGraphs

/-!
# Graph Family $M_{p, p_1, \dots, p_q}$

This module defines the infinite graph family $M_{p, p_1, \dots, p_q}$ from Section 2
of `arXiv:2512.12047v1`, proves its exact diameter and line count $\binom{p}{2} + 1$,
characterizes the members having fewer lines than vertices, and
establishes the general clique-matching recognition lemma `iso_graphM_of_clique_matching`.

## Main declarations

* `OuterVertex`, `MVertex`, `outerIndex`, `graphM`: the graph $M_{p, p_1, \dots, p_q}$
  obtained by joining $K_p$ to $K_{p_1}, \dots, K_{p_q}$ by a matching of size
  $\sum_{i=1}^q p_i$.
* `graphM_diam_eq_three`, `graphM_lineCount`, `graphM_lineCount_lt_card_iff_iso`:
  diameter 3, line count $\binom{p}{2} + 1$, and classification of members with fewer
  lines than vertices.
* `graphM211_lineCount`: proof that $M_{2, 1, 1}$ has a single line.
* `iso_graphM_of_clique_matching`: structural recognition lemma producing an isomorphism
  `G ≃g graphM p ps`.

## Source correspondence

* Section 2 (`main.tex:146-160, 180`): `graphM_diam_eq_three`, `graphM_lineCount`,
  `graphM_lineCount_lt_card_iff_iso`, `graphM211_lineCount`.

-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

/-! ### Partial-sum indexing and the family $M_{p, p_1, \dots, p_q}$ -/

/-- The outer-clique vertex type $\bigsqcup_{i=1}^q K_{p_i}$ parameterized by a list
`ps` of clique sizes. -/
abbrev OuterVertex (ps : List ℕ) : Type :=
  Σ i : Fin ps.length, Fin (ps.get i)

/-- The vertex type of $M_{p, p_1, \dots, p_q}$, disjointly uniting `Fin p` ($K_p$) with
`OuterVertex ps` ($\bigsqcup_{i=1}^q K_{p_i}$). -/
abbrev MVertex (p : ℕ) (ps : List ℕ) : Type :=
  Fin p ⊕ OuterVertex ps

/-- Canonical partial-sum index assigning each outer vertex `⟨i, j⟩` to
`(ps.take i).sum + j`. -/
@[expose]
def outerIndex {ps : List ℕ} (w : OuterVertex ps) : ℕ :=
  (ps.take w.1.1).sum + w.2.1

private lemma list_take_succ_sum :
    ∀ (ps : List ℕ) (i : Fin ps.length),
      (ps.take (i.1 + 1)).sum = (ps.take i.1).sum + ps.get i
  | [], i => i.elim0
  | _ :: _, ⟨0, _⟩ => by simp
  | a :: tl, ⟨k + 1, hk⟩ => by
    have ih := list_take_succ_sum tl ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    simp only [List.take_succ_cons, List.sum_cons, List.get_eq_getElem,
      List.getElem_cons_succ] at ih ⊢
    omega

private lemma list_take_sum_le : ∀ (ps : List ℕ) (k : ℕ), (ps.take k).sum ≤ ps.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: tl, k + 1 => by
    have ih := list_take_sum_le tl k
    simp only [List.take_succ_cons, List.sum_cons]
    omega

private lemma list_take_sum_mono :
    ∀ (ps : List ℕ) {a b : ℕ}, a ≤ b → (ps.take a).sum ≤ (ps.take b).sum
  | [], _, _, _ => by simp
  | _ :: _, 0, _, _ => by simp
  | _ :: _, _ + 1, 0, h => by omega
  | _ :: tl, a + 1, b + 1, h => by
    have ih := list_take_sum_mono tl (Nat.le_of_succ_le_succ h)
    simp only [List.take_succ_cons, List.sum_cons]
    omega

/-- Every outer vertex has `outerIndex w < ps.sum`. -/
lemma outerIndex_lt_sum {ps : List ℕ} (w : OuterVertex ps) :
    outerIndex w < ps.sum := by
  have h1 : outerIndex w < (ps.take (w.1.1 + 1)).sum := by
    rw [outerIndex, list_take_succ_sum]
    exact Nat.add_lt_add_left w.2.2 _
  exact lt_of_lt_of_le h1 (list_take_sum_le ps (w.1.1 + 1))

/-- The canonical index `outerIndex` is injective on `OuterVertex ps`. -/
lemma outerIndex_injective (ps : List ℕ) :
    Function.Injective (@outerIndex ps) := by
  intro w₁ w₂ heq
  rcases lt_trichotomy w₁.1.1 w₂.1.1 with hlt | heq_i | hgt
  · exfalso
    have h1 : outerIndex w₁ < (ps.take (w₁.1.1 + 1)).sum := by
      rw [outerIndex, list_take_succ_sum]
      exact Nat.add_lt_add_left w₁.2.2 _
    have h2 : (ps.take (w₁.1.1 + 1)).sum ≤ (ps.take w₂.1.1).sum :=
      list_take_sum_mono ps hlt
    have h3 : (ps.take w₂.1.1).sum ≤ outerIndex w₂ := Nat.le_add_right _ _
    omega
  · rcases w₁ with ⟨i₁, j₁⟩
    rcases w₂ with ⟨i₂, j₂⟩
    have hi : i₁ = i₂ := Fin.ext heq_i
    subst hi
    simp only [outerIndex] at heq
    have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj
    rfl
  · exfalso
    have h1 : outerIndex w₂ < (ps.take (w₂.1.1 + 1)).sum := by
      rw [outerIndex, list_take_succ_sum]
      exact Nat.add_lt_add_left w₂.2.2 _
    have h2 : (ps.take (w₂.1.1 + 1)).sum ≤ (ps.take w₁.1.1).sum :=
      list_take_sum_mono ps hgt
    have h3 : (ps.take w₁.1.1).sum ≤ outerIndex w₁ := Nat.le_add_right _ _
    omega

private lemma outerIndex_surjective (ps : List ℕ) :
    ∀ m < ps.sum, ∃ w : OuterVertex ps, outerIndex w = m := by
  induction ps with
  | nil =>
    intro m hm
    simp at hm
  | cons a tl ih =>
    intro m hm
    simp only [List.sum_cons] at hm
    by_cases hma : m < a
    · refine ⟨⟨⟨0, by simp⟩, ⟨m, hma⟩⟩, ?_⟩
      simp [outerIndex]
    · obtain ⟨w, hw⟩ := ih (m - a) (by omega)
      refine ⟨⟨⟨w.1.1 + 1, Nat.succ_lt_succ w.1.2⟩, w.2⟩, ?_⟩
      simp only [outerIndex, List.take_succ_cons, List.sum_cons] at hw ⊢
      omega

/-- Equivalence `OuterVertex ps ≃ Fin ps.sum` induced by `outerIndex`. -/
@[expose]
noncomputable def outerVertexEquivFin (ps : List ℕ) : OuterVertex ps ≃ Fin ps.sum :=
  Equiv.ofBijective (fun w ↦ ⟨outerIndex w, outerIndex_lt_sum w⟩)
    ⟨fun w₁ w₂ h ↦ outerIndex_injective ps (congr_arg Fin.val h),
     fun k ↦ by
       obtain ⟨w, hw⟩ := outerIndex_surjective ps k.1 k.2
       exact ⟨w, Fin.ext hw⟩⟩

/-- Cardinality of `OuterVertex ps` is `ps.sum`. -/
lemma card_outerVertex (ps : List ℕ) :
    Fintype.card (OuterVertex ps) = ps.sum := by
  rw [Fintype.card_congr (outerVertexEquivFin ps), Fintype.card_fin]

/-- Cardinality of `MVertex p ps` is `p + ps.sum`. -/
lemma card_mVertex (p : ℕ) (ps : List ℕ) :
    Fintype.card (MVertex p ps) = p + ps.sum := by
  rw [Fintype.card_sum, Fintype.card_fin, card_outerVertex]

/-- The matched central vertex in `Fin p` corresponding to an outer vertex `w` when
`ps.sum ≤ p`. -/
@[expose]
def matchFin {p : ℕ} {ps : List ℕ} (hsum : ps.sum ≤ p) (w : OuterVertex ps) : Fin p :=
  ⟨outerIndex w, lt_of_lt_of_le (outerIndex_lt_sum w) hsum⟩

lemma matchFin_injective {p : ℕ} {ps : List ℕ} (hsum : ps.sum ≤ p) :
    Function.Injective (matchFin hsum) := by
  intro w₁ w₂ h
  exact outerIndex_injective ps (congr_arg Fin.val h)

/-- The graph $M_{p, p_1, \dots, p_q}$ joining $K_p$ to $K_{p_1}, \dots, K_{p_q}$ by a
matching of size $\sum_{i=1}^q p_i$. -/
@[expose]
def graphM (p : ℕ) (ps : List ℕ) : SimpleGraph (MVertex p ps) where
  Adj x y :=
    match x, y with
    | Sum.inl v, Sum.inl v' => v ≠ v'
    | Sum.inr w, Sum.inr w' => w.1 = w'.1 ∧ w ≠ w'
    | Sum.inl v, Sum.inr w => v.1 = outerIndex w
    | Sum.inr w, Sum.inl v => v.1 = outerIndex w
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl v =>
      cases y with
      | inl v' => exact h.symm
      | inr w => exact h
    | inr w =>
      cases y with
      | inl v => exact h
      | inr w' => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl v => exact h rfl
    | inr w => exact h.2 rfl⟩

/-! ### Exact distance formula and Proposition 2.1 -/

section GraphMProps

variable {p : ℕ} {ps : List ℕ}

/-- Explicit pairwise distance function on `graphM p ps` when `ps.sum ≤ p`. -/
@[expose]
def distM (hsum : ps.sum ≤ p) (x y : MVertex p ps) : ℕ :=
  match x, y with
  | Sum.inl v, Sum.inl v' => if v = v' then 0 else 1
  | Sum.inl v, Sum.inr w => if v = matchFin hsum w then 1 else 2
  | Sum.inr w, Sum.inl v => if v = matchFin hsum w then 1 else 2
  | Sum.inr w, Sum.inr w' => if w = w' then 0 else if w.1 = w'.1 then 1 else 3

private lemma distM_self (hsum : ps.sum ≤ p) (x : MVertex p ps) :
    distM hsum x x = 0 := by
  cases x with
  | inl v => simp [distM]
  | inr w => simp [distM]

private lemma graphM_adj_inr_iff {w w' : OuterVertex ps} :
    (graphM p ps).Adj (Sum.inr w) (Sum.inr w') ↔ w.1 = w'.1 ∧ w ≠ w' :=
  Iff.rfl

private lemma graphM_adj_inl_inr_iff (hsum : ps.sum ≤ p)
    {v : Fin p} {w : OuterVertex ps} :
    (graphM p ps).Adj (Sum.inl v) (Sum.inr w) ↔ v = matchFin hsum w := by
  simp only [graphM, matchFin, Fin.ext_iff]

private lemma exists_walk_distM (hsum : ps.sum ≤ p) (x y : MVertex p ps) :
    ∃ q : (graphM p ps).Walk x y, q.length = distM hsum x y := by
  cases x with
  | inl v =>
    cases y with
    | inl v' =>
      by_cases hvv : v = v'
      · subst hvv
        exact ⟨Walk.nil, by simp [distM]⟩
      · have hadj : (graphM p ps).Adj (Sum.inl v) (Sum.inl v') := hvv
        exact ⟨Walk.cons hadj Walk.nil, by simp [distM, hvv]⟩
    | inr w =>
      by_cases hvm : v = matchFin hsum w
      · have hadj : (graphM p ps).Adj (Sum.inl v) (Sum.inr w) :=
          (graphM_adj_inl_inr_iff hsum).mpr hvm
        exact ⟨Walk.cons hadj Walk.nil, by simp [distM, hvm]⟩
      · have h1 : (graphM p ps).Adj (Sum.inl v) (Sum.inl (matchFin hsum w)) := hvm
        have h2 : (graphM p ps).Adj (Sum.inl (matchFin hsum w)) (Sum.inr w) :=
          (graphM_adj_inl_inr_iff hsum).mpr rfl
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp [distM, hvm]⟩
  | inr w =>
    cases y with
    | inl v =>
      by_cases hvm : v = matchFin hsum w
      · have hadj : (graphM p ps).Adj (Sum.inr w) (Sum.inl v) :=
          (graphM_adj_inl_inr_iff hsum).mpr hvm
        exact ⟨Walk.cons hadj Walk.nil, by simp [distM, hvm]⟩
      · have h1 : (graphM p ps).Adj (Sum.inr w) (Sum.inl (matchFin hsum w)) :=
          (graphM_adj_inl_inr_iff hsum).mpr rfl
        have h2 : (graphM p ps).Adj (Sum.inl (matchFin hsum w)) (Sum.inl v) :=
          Ne.symm hvm
        exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), by simp [distM, hvm]⟩
    | inr w' =>
      by_cases hww : w = w'
      · subst hww
        exact ⟨Walk.nil, by simp [distM]⟩
      · by_cases hi : w.1 = w'.1
        · have hadj : (graphM p ps).Adj (Sum.inr w) (Sum.inr w') :=
            graphM_adj_inr_iff.mpr ⟨hi, hww⟩
          exact ⟨Walk.cons hadj Walk.nil, by simp [distM, hww, hi]⟩
        · have h1 : (graphM p ps).Adj (Sum.inr w) (Sum.inl (matchFin hsum w)) :=
            (graphM_adj_inl_inr_iff hsum).mpr rfl
          have h2 :
              (graphM p ps).Adj (Sum.inl (matchFin hsum w)) (Sum.inl (matchFin hsum w')) :=
            fun hm ↦ hww (matchFin_injective hsum hm)
          have h3 : (graphM p ps).Adj (Sum.inl (matchFin hsum w')) (Sum.inr w') :=
            (graphM_adj_inl_inr_iff hsum).mpr rfl
          exact ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)),
            by simp [distM, hww, hi]⟩

private lemma distM_lip_adj (hsum : ps.sum ≤ p) {x z : MVertex p ps}
    (hadj : (graphM p ps).Adj x z) (y : MVertex p ps) :
    distM hsum x y ≤ distM hsum z y + 1 := by
  cases x with
  | inl vx =>
    cases z with
    | inl vz =>
      have hvxz : vx ≠ vz := hadj
      cases y with
      | inl vy =>
        simp only [distM]
        split_ifs
        all_goals omega
      | inr wy =>
        simp only [distM]
        by_cases h1 : vx = matchFin hsum wy
        · by_cases h2 : vz = matchFin hsum wy
          · exact absurd (h1.trans h2.symm) hvxz
          · simp [h1, h2]
        · simp [h1]
          split_ifs
          all_goals omega
    | inr wz =>
      have hvxm : vx = matchFin hsum wz := (graphM_adj_inl_inr_iff hsum).mp hadj
      cases y with
      | inl vy =>
        simp only [distM]
        split_ifs
        all_goals omega
      | inr wy =>
        simp only [distM]
        by_cases h1 : vx = matchFin hsum wy
        · simp [h1]
        · by_cases h2 : wz = wy
          · subst h2
            exact absurd hvxm h1
          · simp [h1, h2]
            split_ifs
            all_goals omega
  | inr wx =>
    cases z with
    | inl vz =>
      have hvzm : vz = matchFin hsum wx := (graphM_adj_inl_inr_iff hsum).mp hadj
      cases y with
      | inl vy =>
        simp only [distM]
        by_cases h2 : vz = vy
        · subst h2
          simp [hvzm]
        · simp [h2]
          split_ifs
          all_goals omega
      | inr wy =>
        simp only [distM]
        by_cases h1 : wx = wy
        · simp [h1]
        · by_cases h3 : vz = matchFin hsum wy
          · exfalso
            exact h1 (matchFin_injective hsum (hvzm.symm.trans h3))
          · simp [h1, h3]
            split_ifs
            all_goals omega
    | inr wz =>
      obtain ⟨h_idx, hne_wxz⟩ := graphM_adj_inr_iff.mp hadj
      cases y with
      | inl vy =>
        simp only [distM]
        by_cases h1 : vy = matchFin hsum wx
        · by_cases h2 : vy = matchFin hsum wz
          · exact absurd (matchFin_injective hsum (h1.symm.trans h2)) hne_wxz
          · simp [h1]
        · simp [h1]
          split_ifs
          all_goals omega
      | inr wy =>
        simp only [distM]
        by_cases h1 : wx = wy
        · simp [h1]
        · by_cases h2 : wz = wy
          · subst h2
            simp [h1, h_idx]
          · by_cases h3 : wx.1 = wy.1
            · simp [h1, h3]
            · have h4 : wz.1 ≠ wy.1 := fun hh ↦ h3 (h_idx.trans hh)
              simp [h1, h2, h3, h4]

private lemma distM_le_walk_length (hsum : ps.sum ≤ p) :
    ∀ {x y : MVertex p ps} (q : (graphM p ps).Walk x y), distM hsum x y ≤ q.length
  | _, _, Walk.nil => by simp [distM_self]
  | _, y, Walk.cons hadj q => by
    have ih := distM_le_walk_length hsum q
    have hl := distM_lip_adj hsum hadj y
    simp only [Walk.length_cons]
    omega

/-- Connectivity and exact pairwise distance formula on `graphM p ps` when `1 ≤ p` and
`ps.sum ≤ p`. -/
theorem graphM_connected_and_dist (hp : 1 ≤ p) (hsum : ps.sum ≤ p) :
    (graphM p ps).Connected ∧
      ∀ x y : MVertex p ps, (graphM p ps).dist x y = distM hsum x y := by
  have _ : Nonempty (MVertex p ps) := ⟨Sum.inl ⟨0, hp⟩⟩
  have hconn : (graphM p ps).Connected := by
    refine Connected.mk ?_
    intro x y
    obtain ⟨q, _⟩ := exists_walk_distM hsum x y
    exact ⟨q⟩
  refine ⟨hconn, fun x y ↦ ?_⟩
  obtain ⟨q, hq⟩ := exists_walk_distM hsum x y
  have hle : (graphM p ps).dist x y ≤ distM hsum x y := hq ▸ dist_le q
  obtain ⟨r, hr⟩ := hconn.exists_walk_length_eq_dist x y
  have hge : distM hsum x y ≤ (graphM p ps).dist x y := hr ▸ distM_le_walk_length hsum r
  omega

/-- Given `q ≥ 2` positive clique sizes `p₁, ..., p_q` with `∑ p_i ≤ p`, the graph
$M_{p, p_1, \dots, p_q}$ has diameter 3. -/
theorem graphM_diam_eq_three (hq : 2 ≤ ps.length) (hpos : ∀ r ∈ ps, 0 < r)
    (hsum : ps.sum ≤ p) : (graphM p ps).diam = 3 := by
  have hi0 : 0 < ps.length := by omega
  have hi1 : 1 < ps.length := by omega
  have hp0 : 0 < ps.get ⟨0, hi0⟩ := hpos _ (List.get_mem ps ⟨0, hi0⟩)
  have hp1 : 0 < ps.get ⟨1, hi1⟩ := hpos _ (List.get_mem ps ⟨1, hi1⟩)
  let w0 : OuterVertex ps := ⟨⟨0, hi0⟩, ⟨0, hp0⟩⟩
  let w1 : OuterVertex ps := ⟨⟨1, hi1⟩, ⟨0, hp1⟩⟩
  have hp_ge1 : 1 ≤ p := by
    have hlt := outerIndex_lt_sum w1
    omega
  obtain ⟨hconn, hdist⟩ := graphM_connected_and_dist hp_ge1 hsum
  refine diam_eq_three_of_dist_bounds hconn (fun x y ↦ ?_) ⟨Sum.inr w0, Sum.inr w1, ?_⟩
  · rw [hdist x y]
    cases x with
    | inl _ =>
      cases y with
      | inl _ =>
        simp only [distM]
        split_ifs
        all_goals omega
      | inr _ =>
        simp only [distM]
        split_ifs
        all_goals omega
    | inr _ =>
      cases y with
      | inl _ =>
        simp only [distM]
        split_ifs
        all_goals omega
      | inr _ =>
        simp only [distM]
        split_ifs
        all_goals omega
  · rw [hdist]
    have hne_i : w0.1 ≠ w1.1 := by
      intro hi
      have hv : (0 : ℕ) = 1 := congr_arg Fin.val hi
      omega
    have hne : w0 ≠ w1 := fun h ↦ hne_i (congr_arg Sigma.fst h)
    simp [distM, hne, hne_i]

/-- Every matching edge in $M_{p, p_1, \dots, p_q}$ generates the universal line
`Set.univ`. -/
theorem graphM_matching_line_univ (hq : 1 ≤ ps.length) (hpos : ∀ r ∈ ps, 0 < r)
    (hsum : ps.sum ≤ p) (w : OuterVertex ps) :
    line (graphM p ps) (Sum.inl (matchFin hsum w)) (Sum.inr w) = Set.univ := by
  have hp_ge1 : 1 ≤ p := by
    have hp0 : 0 < ps.get ⟨0, hq⟩ := hpos _ (List.get_mem ps ⟨0, hq⟩)
    have hlt := outerIndex_lt_sum ⟨⟨0, hq⟩, ⟨0, hp0⟩⟩
    omega
  obtain ⟨_, hdist⟩ := graphM_connected_and_dist hp_ge1 hsum
  have hne : (Sum.inl (matchFin hsum w) : MVertex p ps) ≠ Sum.inr w := by simp
  ext z
  simp only [Set.mem_univ, iff_true]
  by_cases hzx : z = Sum.inl (matchFin hsum w)
  · subst hzx
    exact left_mem_line _ _
  · by_cases hzy : z = Sum.inr w
    · subst hzy
      exact right_mem_line _ _
    · rw [mem_line_iff_dist hne]
      cases z with
      | inl v =>
        have hvm : v ≠ matchFin hsum w := fun hh ↦ hzx (congr_arg Sum.inl hh)
        left
        rw [hdist, hdist, hdist]
        simp [distM, hvm]
      | inr w' =>
        have hww : w' ≠ w := fun hh ↦ hzy (congr_arg Sum.inr hh)
        have hvm : matchFin hsum w ≠ matchFin hsum w' :=
          fun hh ↦ hww (matchFin_injective hsum hh.symm)
        by_cases hi : w'.1 = w.1
        · right
          right
          rw [hdist, hdist, hdist]
          simp [distM, hvm, Ne.symm hww, hi.symm]
        · left
          rw [hdist, hdist, hdist]
          simp [distM, hvm, hww, hi]

/-- Every graph $M_{p, p_1, \dots, p_q}$ with `q ≥ 1` positive outer cliques and
`∑ p_i ≤ p` has a universal line. -/
theorem graphM_hasUniversalLine (hq : 1 ≤ ps.length) (hpos : ∀ r ∈ ps, 0 < r)
    (hsum : ps.sum ≤ p) : HasUniversalLine (graphM p ps) := by
  have hp0 : 0 < ps.get ⟨0, hq⟩ := hpos _ (List.get_mem ps ⟨0, hq⟩)
  let w0 : OuterVertex ps := ⟨⟨0, hq⟩, ⟨0, hp0⟩⟩
  exact ⟨Sum.inl (matchFin hsum w0), Sum.inr w0, by simp,
    (graphM_matching_line_univ hq hpos hsum w0).symm⟩

/-- Non-universal line slice in `graphM p ps` associated to a subset `s ⊆ Fin p`. -/
@[expose]
def sliceM (hsum : ps.sum ≤ p) (s : Finset (Fin p)) : Set (MVertex p ps) :=
  {z : MVertex p ps |
    match z with
    | Sum.inl v => v ∈ s
    | Sum.inr w => matchFin hsum w ∈ s}

private lemma line_graphM_inl_inl (hp : 1 ≤ p) (hsum : ps.sum ≤ p)
    {u u' : Fin p} (huu : u ≠ u') :
    line (graphM p ps) (Sum.inl u) (Sum.inl u') = sliceM hsum ({u, u'} : Finset (Fin p)) := by
  obtain ⟨_, hdist⟩ := graphM_connected_and_dist hp hsum
  have hne : (Sum.inl u : MVertex p ps) ≠ Sum.inl u' := fun h ↦ huu (Sum.inl.inj h)
  ext z
  rw [mem_line_iff_dist hne]
  cases z with
  | inl v =>
    simp only [sliceM, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, hdist,
      distM, huu, ↓reduceIte]
    by_cases hvu : v = u
    · subst hvu
      simp [huu, Ne.symm huu]
    · by_cases hvu' : v = u'
      · subst hvu'
        simp [huu, Ne.symm huu]
      · simp [hvu, hvu', Ne.symm hvu, Ne.symm hvu']
  | inr w =>
    simp only [sliceM, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, hdist,
      distM, huu, ↓reduceIte]
    by_cases hmu : matchFin hsum w = u
    · rw [hmu]
      simp [huu, Ne.symm huu]
    · by_cases hmu' : matchFin hsum w = u'
      · rw [hmu']
        simp [huu, Ne.symm huu]
      · simp [hmu, hmu', Ne.symm hmu, Ne.symm hmu']

private lemma line_graphM_inl_inr_ne (hp : 1 ≤ p) (hsum : ps.sum ≤ p)
    {v : Fin p} {w : OuterVertex ps} (hvm : v ≠ matchFin hsum w) :
    line (graphM p ps) (Sum.inl v) (Sum.inr w) =
      sliceM hsum ({v, matchFin hsum w} : Finset (Fin p)) := by
  obtain ⟨_, hdist⟩ := graphM_connected_and_dist hp hsum
  have hne : (Sum.inl v : MVertex p ps) ≠ Sum.inr w := by simp
  ext z
  rw [mem_line_iff_dist hne]
  cases z with
  | inl u =>
    simp only [sliceM, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, hdist,
      distM, hvm, ↓reduceIte]
    by_cases huv : u = v
    · subst huv
      simp [hvm]
    · by_cases hum : u = matchFin hsum w
      · rw [hum]
        simp [hvm, Ne.symm hvm]
      · simp [huv, hum, Ne.symm huv]
  | inr w' =>
    simp only [sliceM, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, hdist,
      distM, hvm, ↓reduceIte]
    by_cases hmwv : matchFin hsum w' = v
    · have hww : w' ≠ w := fun h ↦ hvm (hmwv.symm.trans (congr_arg (matchFin hsum) h))
      rw [hmwv]
      by_cases hi : w'.1 = w.1
      · rw [hi]
        simp [hvm, hww, Ne.symm hww]
      · simp [hvm, hww, Ne.symm hww, hi, Ne.symm hi]
    · by_cases hww : w' = w
      · subst hww
        simp [hvm, Ne.symm hvm]
      · have hm_ne : matchFin hsum w' ≠ matchFin hsum w :=
          fun h ↦ hww (matchFin_injective hsum h)
        by_cases hi : w'.1 = w.1
        · rw [hi]
          simp [hmwv, Ne.symm hmwv, hm_ne, hww, Ne.symm hww]
        · simp [hmwv, Ne.symm hmwv, hm_ne, hww, Ne.symm hww, hi, Ne.symm hi]

private lemma line_graphM_inr_inr (hp : 1 ≤ p) (hsum : ps.sum ≤ p)
    {w w' : OuterVertex ps} (hww : w ≠ w') :
    line (graphM p ps) (Sum.inr w) (Sum.inr w') =
      sliceM hsum ({matchFin hsum w, matchFin hsum w'} : Finset (Fin p)) := by
  obtain ⟨_, hdist⟩ := graphM_connected_and_dist hp hsum
  have hne : (Sum.inr w : MVertex p ps) ≠ Sum.inr w' := fun h ↦ hww (Sum.inr.inj h)
  have hm_ne : matchFin hsum w ≠ matchFin hsum w' :=
    fun h ↦ hww (matchFin_injective hsum h)
  ext z
  rw [mem_line_iff_dist hne]
  cases z with
  | inl v =>
    simp only [sliceM, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, hdist,
      distM, hww, ↓reduceIte]
    by_cases hvw : v = matchFin hsum w
    · subst hvw
      by_cases hi : w.1 = w'.1
      · rw [hi]
        simp [hm_ne]
      · simp [hm_ne, hi]
    · by_cases hvw' : v = matchFin hsum w'
      · subst hvw'
        by_cases hi : w.1 = w'.1
        · rw [hi]
          simp [Ne.symm hm_ne]
        · simp [Ne.symm hm_ne, hi]
      · by_cases hi : w.1 = w'.1
        · rw [hi]
          simp [hvw, hvw']
        · simp [hvw, hvw', hi]
  | inr w'' =>
    simp only [sliceM, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, hdist,
      distM, hww, ↓reduceIte]
    by_cases hz1 : w'' = w
    · subst hz1
      simp [hww, Ne.symm hww, hm_ne]
    · by_cases hz2 : w'' = w'
      · subst hz2
        simp [hww, Ne.symm hww, Ne.symm hm_ne]
      · have hm1 : matchFin hsum w'' ≠ matchFin hsum w :=
          fun h ↦ hz1 (matchFin_injective hsum h)
        have hm2 : matchFin hsum w'' ≠ matchFin hsum w' :=
          fun h ↦ hz2 (matchFin_injective hsum h)
        simp only [hm1, hm2, hz1, hz2, Ne.symm hz1, Ne.symm hz2, ↓reduceIte, or_self,
          iff_false]
        split_ifs
        all_goals omega

/-- Exact line count $\ell(M_{p, p_1, \dots, p_q}) = \binom{p}{2} + 1$ for $p \ge 3$ and
$q \ge 2$ positive clique sizes with $\sum p_i \le p$. -/
theorem graphM_lineCount (hp : 3 ≤ p) (hq : 2 ≤ ps.length) (hpos : ∀ r ∈ ps, 0 < r)
    (hsum : ps.sum ≤ p) :
    lineCount (graphM p ps) = Nat.choose p 2 + 1 := by
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ ps.length := by omega
  let P2 : Set (Finset (Fin p)) := ((Finset.univ : Finset (Fin p)).powersetCard 2 : Set _)
  have hlines_eq :
      graphLines (graphM p ps) = insert Set.univ (sliceM hsum '' P2) := by
    ext l
    constructor
    · rintro ⟨x, y, hne, rfl⟩
      cases x with
      | inl u =>
        cases y with
        | inl u' =>
          have huu : u ≠ u' := fun h ↦ hne (congr_arg Sum.inl h)
          right
          refine ⟨{u, u'}, ?_, (line_graphM_inl_inl hp1 hsum huu).symm⟩
          simp [P2, Finset.mem_powersetCard, Finset.card_pair huu]
        | inr w =>
          by_cases hvm : u = matchFin hsum w
          · subst hvm
            left
            exact graphM_matching_line_univ hq1 hpos hsum w
          · right
            refine ⟨{u, matchFin hsum w}, ?_, (line_graphM_inl_inr_ne hp1 hsum hvm).symm⟩
            simp [P2, Finset.mem_powersetCard, Finset.card_pair hvm]
      | inr w =>
        cases y with
        | inl u =>
          rw [line_comm]
          by_cases hvm : u = matchFin hsum w
          · subst hvm
            left
            exact graphM_matching_line_univ hq1 hpos hsum w
          · right
            refine ⟨{u, matchFin hsum w}, ?_, (line_graphM_inl_inr_ne hp1 hsum hvm).symm⟩
            simp [P2, Finset.mem_powersetCard, Finset.card_pair hvm]
        | inr w' =>
          have hww : w ≠ w' := fun h ↦ hne (congr_arg Sum.inr h)
          have hm_ne : matchFin hsum w ≠ matchFin hsum w' :=
            fun h ↦ hww (matchFin_injective hsum h)
          right
          refine ⟨{matchFin hsum w, matchFin hsum w'}, ?_,
            (line_graphM_inr_inr hp1 hsum hww).symm⟩
          simp [P2, Finset.mem_powersetCard, Finset.card_pair hm_ne]
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact graphM_hasUniversalLine hq1 hpos hsum
      · simp only [P2, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hs
        obtain ⟨u, u', huu, rfl⟩ := Finset.card_eq_two.mp hs
        exact ⟨Sum.inl u, Sum.inl u', fun h ↦ huu (Sum.inl.inj h),
          (line_graphM_inl_inl hp1 hsum huu).symm⟩
  have huniv_not : (Set.univ : Set (MVertex p ps)) ∉ sliceM hsum '' P2 := by
    rintro ⟨s, hs, hs_eq⟩
    simp only [P2, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hs
    have hs_univ : s = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      have hmem : (Sum.inl v : MVertex p ps) ∈ sliceM hsum s := by
        rw [hs_eq]
        trivial
      exact hmem
    have hcard_s : s.card = p := by
      rw [hs_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hinj : Function.Injective (sliceM hsum) := by
    intro s₁ s₂ heq
    ext v
    have h1 : (Sum.inl v ∈ sliceM hsum s₁) ↔ (Sum.inl v ∈ sliceM hsum s₂) := by
      rw [heq]
    exact h1
  rw [lineCount_def, hlines_eq, Set.ncard_insert_of_notMem huniv_not]
  rw [Set.ncard_image_of_injective P2 hinj]
  have hp2_card : P2.ncard = Nat.choose p 2 := by
    rw [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  omega

/-- Line count of $M_{2, 1, 1}$ (the path of length 3) is `1`. -/
theorem graphM211_lineCount :
    lineCount (graphM 2 [1, 1]) = 1 := by
  have hsum : ([1, 1] : List ℕ).sum ≤ 2 := by decide
  have hpos : ∀ r ∈ ([1, 1] : List ℕ), 0 < r := by decide
  have hlines : graphLines (graphM 2 [1, 1]) = {Set.univ} := by
    ext l
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hne, rfl⟩
      have hpair : ∀ u u' : Fin 2, u ≠ u' → ({u, u'} : Finset (Fin 2)) = Finset.univ := by
        intro u u' huu
        revert u u' huu
        decide
      have hslice_univ : sliceM hsum Finset.univ = Set.univ := by
        ext z
        cases z with
        | inl _ => simp [sliceM, Set.mem_univ]
        | inr _ => simp [sliceM, Set.mem_univ]
      cases x with
      | inl u =>
        cases y with
        | inl u' =>
          have huu : u ≠ u' := fun h ↦ hne (congr_arg Sum.inl h)
          rw [line_graphM_inl_inl (by decide) hsum huu, hpair u u' huu, hslice_univ]
        | inr w =>
          by_cases hvm : u = matchFin hsum w
          · subst hvm
            exact graphM_matching_line_univ (by decide) hpos hsum w
          · rw [line_graphM_inl_inr_ne (by decide) hsum hvm,
              hpair u (matchFin hsum w) hvm, hslice_univ]
      | inr w =>
        cases y with
        | inl u =>
          rw [line_comm]
          by_cases hvm : u = matchFin hsum w
          · subst hvm
            exact graphM_matching_line_univ (by decide) hpos hsum w
          · rw [line_graphM_inl_inr_ne (by decide) hsum hvm,
              hpair u (matchFin hsum w) hvm, hslice_univ]
        | inr w' =>
          have hww : w ≠ w' := fun h ↦ hne (congr_arg Sum.inr h)
          have hm_ne : matchFin hsum w ≠ matchFin hsum w' :=
            fun h ↦ hww (matchFin_injective hsum h)
          rw [line_graphM_inr_inr (by decide) hsum hww,
            hpair (matchFin hsum w) (matchFin hsum w') hm_ne, hslice_univ]
    · rintro rfl
      exact graphM_hasUniversalLine (by decide) hpos hsum
  rw [lineCount_def, hlines, Set.ncard_singleton]

end GraphMProps

/-! ### Structural recognition lemma for `graphM p ps` and permutation invariance -/

/-- General clique-matching recognition lemma: if `V = K ∪ ⋃ i, C i` where `K` is a
clique of size `p`, `C i` are pairwise disjoint cliques of sizes `ps.get i` disjoint
from `K` with no edges between distinct `C i` and `C j`, and `g : V → V` maps
`⋃ i, C i` injectively into `K` so that `v ∈ K` and `w ∈ ⋃ i, C i` are adjacent iff
`v = g w`, then `G` is isomorphic to `graphM p ps`. -/
theorem iso_graphM_of_clique_matching {V : Type*} [Finite V] {G : SimpleGraph V}
    (p : ℕ) (ps : List ℕ) (hsum : ps.sum ≤ p)
    (K : Set V) (C : Fin ps.length → Set V)
    (hK_clique : G.IsClique K) (hK_card : K.ncard = p)
    (hC_clique : ∀ i, G.IsClique (C i))
    (hC_card : ∀ i : Fin ps.length, (C i).ncard = ps.get i)
    (hKC_disj : ∀ i, Disjoint K (C i))
    (hCC_disj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hCC_no_edge : ∀ i j, i ≠ j → ∀ w₁ ∈ C i, ∀ w₂ ∈ C j, ¬ G.Adj w₁ w₂)
    (hcov : ∀ z : V, z ∈ K ∨ ∃ i, z ∈ C i)
    (g : V → V)
    (hg_mem : ∀ i, ∀ w ∈ C i, g w ∈ K)
    (hg_inj : Set.InjOn g (⋃ i, C i))
    (hg_adj : ∀ v ∈ K, ∀ i, ∀ w ∈ C i, G.Adj v w ↔ v = g w) :
    Nonempty (G ≃g graphM p ps) := by
  classical
  let _ := Fintype.ofFinite V
  have heC_exists : ∀ i : Fin ps.length, Nonempty (Fin (ps.get i) ≃ C i) := by
    intro i
    have hcard_ci : Fintype.card (C i) = ps.get i := by
      rw [← Nat.card_eq_fintype_card]
      exact (Set.ncard_def (C i)).symm.trans (hC_card i)
    exact ⟨(Fintype.equivFinOfCardEq hcard_ci).symm⟩
  let φC : ∀ i : Fin ps.length, Fin (ps.get i) ≃ C i :=
    fun i ↦ (heC_exists i).some
  let toOuterV : OuterVertex ps → V := fun w ↦ (φC w.1 w.2).1
  have htoOuter_mem : ∀ w : OuterVertex ps, toOuterV w ∈ C w.1 :=
    fun w ↦ (φC w.1 w.2).2
  have htoOuter_inj : Function.Injective toOuterV := by
    intro w₁ w₂ heq
    by_cases hi : w₁.1 = w₂.1
    · rcases w₁ with ⟨i₁, j₁⟩
      rcases w₂ with ⟨i₂, j₂⟩
      dsimp at hi
      subst hi
      have hsub : φC i₁ j₁ = φC i₁ j₂ := Subtype.ext heq
      have hj : j₁ = j₂ := (φC i₁).injective hsub
      subst hj
      rfl
    · exfalso
      have hm1 := htoOuter_mem w₁
      have hm2 : toOuterV w₁ ∈ C w₂.1 := heq ▸ htoOuter_mem w₂
      exact Set.disjoint_left.mp (hCC_disj w₁.1 w₂.1 hi) hm1 hm2
  let matchedK : OuterVertex ps → K := fun w ↦
    ⟨g (toOuterV w), hg_mem w.1 (toOuterV w) (htoOuter_mem w)⟩
  have hmatchedK_inj : Function.Injective matchedK := by
    intro w₁ w₂ heq
    have hg_eq : g (toOuterV w₁) = g (toOuterV w₂) := congr_arg Subtype.val heq
    have hw1 : toOuterV w₁ ∈ ⋃ i, C i := Set.mem_iUnion.mpr ⟨w₁.1, htoOuter_mem w₁⟩
    have hw2 : toOuterV w₂ ∈ ⋃ i, C i := Set.mem_iUnion.mpr ⟨w₂.1, htoOuter_mem w₂⟩
    exact htoOuter_inj (hg_inj hw1 hw2 hg_eq)
  let RestIdx : Set (Fin p) := {idx : Fin p | ps.sum ≤ idx.1}
  let ImK : Set K := Set.range matchedK
  have hcard_K : Fintype.card K = p := by
    rw [← Nat.card_eq_fintype_card]
    exact (Set.ncard_def K).symm.trans hK_card
  have hcard_ImK : Fintype.card ImK = ps.sum := by
    rw [Fintype.card_congr (Equiv.ofInjective matchedK hmatchedK_inj).symm, card_outerVertex]
  have hcard_compl_K : Fintype.card (ImKᶜ : Set K) = p - ps.sum := by
    have hc := Fintype.card_compl_set ImK
    omega
  have hcard_restIdx : Fintype.card RestIdx = p - ps.sum := by
    let eRest : Fin (p - ps.sum) ≃ RestIdx :=
      { toFun := fun k ↦ ⟨⟨ps.sum + k.1, by omega⟩, by simp [RestIdx]⟩
        invFun := fun ⟨idx, hidx⟩ ↦ ⟨idx.1 - ps.sum, by
          simp only [RestIdx, Set.mem_ofPred_eq] at hidx
          omega⟩
        left_inv := fun k ↦ by
          ext
          dsimp
          omega
        right_inv := fun ⟨idx, hidx⟩ ↦ by
          simp only [RestIdx, Set.mem_ofPred_eq] at hidx
          ext
          dsimp
          omega }
    rw [← Fintype.card_congr eRest, Fintype.card_fin]
  let ψRest : RestIdx ≃ (ImKᶜ : Set K) :=
    Fintype.equivOfCardEq (hcard_restIdx.trans hcard_compl_K.symm)
  let φK : Fin p → K := fun idx ↦
    if hlt : idx.1 < ps.sum then
      matchedK ((outerVertexEquivFin ps).symm ⟨idx.1, hlt⟩)
    else
      (ψRest ⟨idx, by
        simp only [RestIdx, Set.mem_ofPred_eq]
        omega⟩).1
  have hφK_bij : Function.Bijective φK := by
    refine (Fintype.bijective_iff_injective_and_card φK).mpr ⟨?_, ?_⟩
    · intro i₁ i₂ heq
      dsimp only [φK] at heq
      split_ifs at heq with h1 h2 h2
      · have hw := hmatchedK_inj heq
        have hf := (outerVertexEquivFin ps).symm.injective hw
        have hval : i₁.1 = i₂.1 := congr_arg (@Fin.val ps.sum) hf
        exact Fin.ext hval
      · exfalso
        have hmem1 : matchedK ((outerVertexEquivFin ps).symm ⟨i₁.1, h1⟩) ∈ ImK := ⟨_, rfl⟩
        have hi₂_rest : i₂ ∈ RestIdx := Nat.le_of_not_lt h2
        have hmem2 : (ψRest ⟨i₂, hi₂_rest⟩).1 ∉ ImK := (ψRest ⟨i₂, hi₂_rest⟩).2
        exact hmem2 (heq ▸ hmem1)
      · exfalso
        have hmem2 : matchedK ((outerVertexEquivFin ps).symm ⟨i₂.1, h2⟩) ∈ ImK := ⟨_, rfl⟩
        have hi₁_rest : i₁ ∈ RestIdx := Nat.le_of_not_lt h1
        have hmem1 : (ψRest ⟨i₁, hi₁_rest⟩).1 ∉ ImK := (ψRest ⟨i₁, hi₁_rest⟩).2
        exact hmem1 (heq.symm ▸ hmem2)
      · have hi₁_rest : i₁ ∈ RestIdx := Nat.le_of_not_lt h1
        have hi₂_rest : i₂ ∈ RestIdx := Nat.le_of_not_lt h2
        have hsub : ψRest ⟨i₁, hi₁_rest⟩ = ψRest ⟨i₂, hi₂_rest⟩ := Subtype.ext heq
        have hinj_r := ψRest.injective hsub
        exact congr_arg Subtype.val hinj_r
    · rw [Fintype.card_fin, hcard_K]
  let toV : MVertex p ps → V := fun x ↦
    match x with
    | Sum.inl idx => (φK idx).1
    | Sum.inr w => toOuterV w
  have htoV_bij : Function.Bijective toV := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ heq
      cases x₁ with
      | inl i₁ =>
        cases x₂ with
        | inl i₂ =>
          exact congr_arg Sum.inl (hφK_bij.1 (Subtype.ext heq))
        | inr w₂ =>
          exfalso
          dsimp [toV] at heq
          have hk : (φK i₁).1 ∈ K := (φK i₁).2
          have hc : (φK i₁).1 ∈ C w₂.1 := heq ▸ htoOuter_mem w₂
          exact Set.disjoint_left.mp (hKC_disj w₂.1) hk hc
      | inr w₁ =>
        cases x₂ with
        | inl i₂ =>
          exfalso
          dsimp [toV] at heq
          have hc : (φK i₂).1 ∈ C w₁.1 := heq.symm ▸ htoOuter_mem w₁
          exact Set.disjoint_left.mp (hKC_disj w₁.1) (φK i₂).2 hc
        | inr w₂ =>
          exact congr_arg Sum.inr (htoOuter_inj heq)
    · intro z
      rcases hcov z with hzK | ⟨i, hzC⟩
      · obtain ⟨idx, hidx⟩ := hφK_bij.2 ⟨z, hzK⟩
        exact ⟨Sum.inl idx, congr_arg Subtype.val hidx⟩
      · let j : Fin (ps.get i) := (φC i).symm ⟨z, hzC⟩
        refine ⟨Sum.inr ⟨i, j⟩, ?_⟩
        dsimp [toV, toOuterV, j]
        exact congr_arg Subtype.val ((φC i).apply_symm_apply ⟨z, hzC⟩)
  let eqv : MVertex p ps ≃ V := Equiv.ofBijective toV htoV_bij
  have hφK_match : ∀ w : OuterVertex ps,
      (φK (matchFin hsum w)).1 = g (toOuterV w) := by
    intro w
    have hlt : (matchFin hsum w).1 < ps.sum := outerIndex_lt_sum w
    dsimp [φK]
    simp only [hlt, ↓reduceDIte]
    have hsymm :
        (outerVertexEquivFin ps).symm ⟨(matchFin hsum w).1, hlt⟩ = w := by
      apply (outerVertexEquivFin ps).injective
      rw [(outerVertexEquivFin ps).apply_symm_apply]
      rfl
    rw [hsymm]
  refine ⟨({
    toEquiv := eqv.symm
    map_rel_iff' := ?_
  } : G ≃g graphM p ps)⟩
  intro a b
  obtain ⟨x, rfl⟩ := eqv.surjective a
  obtain ⟨y, rfl⟩ := eqv.surjective b
  rw [eqv.symm_apply_apply, eqv.symm_apply_apply]
  change (graphM p ps).Adj x y ↔ G.Adj (toV x) (toV y)
  cases x with
  | inl i₁ =>
    cases y with
    | inl i₂ =>
      simp only [graphM, toV]
      constructor
      · intro hne
        have hne_v : (φK i₁).1 ≠ (φK i₂).1 :=
          fun hv ↦ hne (hφK_bij.1 (Subtype.ext hv))
        exact hK_clique (φK i₁).2 (φK i₂).2 hne_v
      · intro hadj h_eq
        subst h_eq
        exact G.loopless.irrefl _ hadj
    | inr w₂ =>
      rw [graphM_adj_inl_inr_iff hsum]
      simp only [toV]
      rw [hg_adj (φK i₁).1 (φK i₁).2 w₂.1 (toOuterV w₂) (htoOuter_mem w₂)]
      rw [← hφK_match w₂]
      exact ⟨fun h ↦ congr_arg (fun k ↦ (φK k).1) h,
        fun h ↦ hφK_bij.1 (Subtype.ext h)⟩
  | inr w₁ =>
    cases y with
    | inl i₂ =>
      have hsymm_m : (graphM p ps).Adj (Sum.inr w₁) (Sum.inl i₂) ↔ i₂ = matchFin hsum w₁ :=
        graphM_adj_inl_inr_iff hsum
      rw [hsymm_m, adj_comm]
      simp only [toV]
      rw [hg_adj (φK i₂).1 (φK i₂).2 w₁.1 (toOuterV w₁) (htoOuter_mem w₁)]
      rw [← hφK_match w₁]
      exact ⟨fun h ↦ congr_arg (fun k ↦ (φK k).1) h,
        fun h ↦ hφK_bij.1 (Subtype.ext h)⟩
    | inr w₂ =>
      rw [graphM_adj_inr_iff]
      simp only [toV]
      constructor
      · rintro ⟨hi, hne⟩
        have hm1 : toOuterV w₁ ∈ C w₁.1 := htoOuter_mem w₁
        have hm2 : toOuterV w₂ ∈ C w₁.1 := hi ▸ htoOuter_mem w₂
        exact hC_clique w₁.1 hm1 hm2 (fun hv ↦ hne (htoOuter_inj hv))
      · intro hadj
        by_cases hi : w₁.1 = w₂.1
        · exact ⟨hi, fun h_eq ↦ G.loopless.irrefl _ (h_eq ▸ hadj)⟩
        · exfalso
          exact hCC_no_edge w₁.1 w₂.1 hi _ (htoOuter_mem w₁) _ (htoOuter_mem w₂) hadj

/-- Reordering the outer clique sizes `ps ~ ps'` yields an isomorphic graph
`graphM p ps ≃g graphM p ps'`. -/
lemma iso_graphM_of_perm {p : ℕ} {ps ps' : List ℕ} (hperm : ps.Perm ps')
    (hsum : ps.sum ≤ p) : Nonempty (graphM p ps ≃g graphM p ps') := by
  have hsum' : ps'.sum ≤ p := hperm.sum_eq ▸ hsum
  have hex_bij : ∃ σ : Fin ps'.length ≃ Fin ps.length,
      ∀ i : Fin ps'.length, ps.get (σ i) = ps'.get i := by
    clear hsum hsum'
    induction hperm with
    | nil =>
      exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
    | @cons x l₁ l₂ _ ih =>
      rcases ih with ⟨σ, hσ⟩
      refine ⟨{
        toFun := Fin.cases ⟨0, by simp⟩ (fun j ↦ (σ j).succ)
        invFun := Fin.cases ⟨0, by simp⟩ (fun j ↦ (σ.symm j).succ)
        left_inv := fun i ↦ by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp [σ.symm_apply_apply]
        right_inv := fun i ↦ by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp [σ.apply_symm_apply]
      }, fun i ↦ ?_⟩
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simpa using hσ j
    | @swap x y l =>
      let swapFn : ∀ {m : ℕ}, Fin (m + 2) → Fin (m + 2) := fun i ↦
        match i with
        | ⟨0, _⟩ => ⟨1, by omega⟩
        | ⟨1, _⟩ => ⟨0, by omega⟩
        | ⟨k + 2, hk⟩ => ⟨k + 2, hk⟩
      refine ⟨{
        toFun := swapFn
        invFun := swapFn
        left_inv := fun i ↦ by
          rcases i with ⟨_ | _ | k, hk⟩
          · rfl
          · rfl
          · rfl
        right_inv := fun i ↦ by
          rcases i with ⟨_ | _ | k, hk⟩
          · rfl
          · rfl
          · rfl
      }, fun i ↦ ?_⟩
      rcases i with ⟨_ | _ | k, hk⟩
      · rfl
      · rfl
      · rfl
    | trans _ _ ih1 ih2 =>
      rcases ih1 with ⟨σ₁, hσ₁⟩
      rcases ih2 with ⟨σ₂, hσ₂⟩
      exact ⟨σ₂.trans σ₁, fun i ↦ (hσ₁ (σ₂ i)).trans (hσ₂ i)⟩
  rcases hex_bij with ⟨σ, hσ⟩
  let K : Set (MVertex p ps) := Set.range Sum.inl
  let C : Fin ps'.length → Set (MVertex p ps) :=
    fun i ↦ {z | ∃ j : Fin (ps.get (σ i)), z = Sum.inr ⟨σ i, j⟩}
  let g : MVertex p ps → MVertex p ps := fun z ↦
    match z with
    | Sum.inl v => Sum.inl v
    | Sum.inr w => Sum.inl (matchFin hsum w)
  refine iso_graphM_of_clique_matching p ps' hsum' K C ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ g ?_ ?_ ?_
  · rintro _ ⟨v₁, rfl⟩ _ ⟨v₂, rfl⟩ hne
    exact fun h ↦ hne (congr_arg Sum.inl h)
  · have heq : K = Sum.inl '' (Set.univ : Set (Fin p)) := by simp [K]
    rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro i _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
    exact ⟨rfl, fun h ↦ hne (congr_arg Sum.inr h)⟩
  · intro i
    let f_i : Fin (ps.get (σ i)) → MVertex p ps := fun j ↦ Sum.inr ⟨σ i, j⟩
    have hc_eq : C i = f_i '' Set.univ := by
      ext z
      simp [C, f_i, eq_comm]
    have hf_inj : Function.Injective f_i := fun j₁ j₂ h ↦ by
      injection h with h'
      injection h' with _ hj
    rw [hc_eq, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin, hσ i]
  · intro i
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨j, hj⟩
    simp at hj
  · intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    injection hj with hs
    injection hs with hσ_eq _
    exact hne (σ.injective hσ_eq)
  · rintro i₁ i₂ hne _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hadj
    exact hne (σ.injective hadj.1)
  · intro z
    cases z with
    | inl v => exact Or.inl ⟨v, rfl⟩
    | inr w =>
      right
      obtain ⟨i', hi'⟩ : ∃ i', σ i' = w.1 := ⟨σ.symm w.1, σ.apply_symm_apply w.1⟩
      rcases w with ⟨i₀, j₀⟩
      dsimp at hi'
      subst hi'
      exact ⟨i', j₀, rfl⟩
  · rintro i _ ⟨j, rfl⟩
    exact ⟨matchFin hsum ⟨σ i, j⟩, rfl⟩
  · rintro _ ⟨_, ⟨i₁, rfl⟩, ⟨j₁, rfl⟩⟩ _ ⟨_, ⟨i₂, rfl⟩, ⟨j₂, rfl⟩⟩ heq
    dsimp [g] at heq
    have hm := matchFin_injective hsum (Sum.inl.inj heq)
    rw [hm]
  · rintro _ ⟨v, rfl⟩ i _ ⟨j, rfl⟩
    rw [graphM_adj_inl_inr_iff hsum]
    dsimp [g]
    exact ⟨fun h ↦ congr_arg Sum.inl h, Sum.inl.inj⟩

/-! ### Characterization of `lineCount < card` in Proposition 2.1 -/

private lemma list_pos_len_sum_cases {ps : List ℕ} (hq : 2 ≤ ps.length)
    (hpos : ∀ r ∈ ps, 0 < r) :
    (ps.sum = 2 → ps = [1, 1]) ∧
    (ps.sum = 3 → ps.Perm [1, 1, 1] ∨ ps.Perm [2, 1]) ∧
    (ps.sum = 4 →
      ps.Perm [1, 1, 1, 1] ∨ ps.Perm [2, 1, 1] ∨ ps.Perm [2, 2] ∨ ps.Perm [3, 1]) := by
  rcases ps with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · simp at hq
  · simp at hq
  · have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    rcases tl with _ | ⟨c, tl2⟩
    · refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
      · simp only [List.sum_cons, List.sum_nil] at hs
        have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        subst ha1 hb1
        rfl
      · simp only [List.sum_cons, List.sum_nil] at hs
        right
        rcases (by omega : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact List.Perm.refl _
        · exact List.Perm.swap 2 1 []
      · simp only [List.sum_cons, List.sum_nil] at hs
        rcases (by omega : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 3)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (List.Perm.refl _)))
        · exact Or.inr (Or.inr (Or.inl (List.Perm.refl _)))
        · exact Or.inr (Or.inr (Or.inr (List.Perm.swap 3 1 [])))
    · have hc : 0 < c := hpos c (by simp)
      rcases tl2 with _ | ⟨d, tl3⟩
      · refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
        · simp only [List.sum_cons, List.sum_nil] at hs
          omega
        · simp only [List.sum_cons, List.sum_nil] at hs
          left
          have h1 : a = 1 ∧ b = 1 ∧ c = 1 := by omega
          rcases h1 with ⟨rfl, rfl, rfl⟩
          exact List.Perm.refl _
        · simp only [List.sum_cons, List.sum_nil] at hs
          right
          left
          rcases (by omega :
            (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2)) with
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact List.Perm.refl _
          · exact List.Perm.swap 2 1 [1]
          · exact (List.Perm.cons 1 (List.Perm.swap 2 1 [])).trans (List.Perm.swap 2 1 [1])
      · have hd : 0 < d := hpos d (by simp)
        rcases tl3 with _ | ⟨e, tl4⟩
        · refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
          · simp only [List.sum_cons, List.sum_nil] at hs
            omega
          · simp only [List.sum_cons, List.sum_nil] at hs
            omega
          · simp only [List.sum_cons, List.sum_nil] at hs
            left
            have h1 : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
            rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
            exact List.Perm.refl _
        · have he : 0 < e := hpos e (by simp)
          have htl4 : 0 ≤ tl4.sum := Nat.zero_le _
          refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
          · simp only [List.sum_cons] at hs
            omega
          · simp only [List.sum_cons] at hs
            omega
          · simp only [List.sum_cons] at hs
            omega

/-- For $p \ge 3$ and $q \ge 2$ positive outer clique sizes $p_1, \dots, p_q$ with
$\sum_{i=1}^q p_i \le p$, $\ell(M_{p, p_1, \dots, p_q}) < |V(M_{p, p_1, \dots, p_q})|$
holds if and only if $M_{p, p_1, \dots, p_q}$ is isomorphic to one of the seven graphs
$M_{3,1,1}, M_{3,1,1,1}, M_{3,2,1}, M_{4,1,1,1,1}, M_{4,2,1,1}, M_{4,2,2}, M_{4,3,1}$. -/
theorem graphM_lineCount_lt_card_iff_iso {p : ℕ} {ps : List ℕ}
    (hp : 3 ≤ p) (hq : 2 ≤ ps.length)
    (hpos : ∀ r ∈ ps, 0 < r) (hsum : ps.sum ≤ p) :
    lineCount (graphM p ps) < Fintype.card (MVertex p ps) ↔
      Nonempty (graphM p ps ≃g graphM 3 [1, 1]) ∨
      Nonempty (graphM p ps ≃g graphM 3 [1, 1, 1]) ∨
      Nonempty (graphM p ps ≃g graphM 3 [2, 1]) ∨
      Nonempty (graphM p ps ≃g graphM 4 [1, 1, 1, 1]) ∨
      Nonempty (graphM p ps ≃g graphM 4 [2, 1, 1]) ∨
      Nonempty (graphM p ps ≃g graphM 4 [2, 2]) ∨
      Nonempty (graphM p ps ≃g graphM 4 [3, 1]) := by
  rw [graphM_lineCount hp hq hpos hsum, card_mVertex]
  constructor
  · intro hlt
    have hp_le4 : p ≤ 4 := by
      by_contra hgt
      have hp5 : 5 ≤ p := by omega
      have hch : 2 * p ≤ Nat.choose p 2 := by
        rw [Nat.choose_two_right]
        have hp4 : 4 ≤ p - 1 := by omega
        have hmul : p * 4 ≤ p * (p - 1) := Nat.mul_le_mul_left p hp4
        omega
      omega
    have hge2 : 2 ≤ ps.sum := by
      rcases ps with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at hq
      · simp at hq
      · have ha : 0 < a := hpos a (by simp)
        have hb : 0 < b := hpos b (by simp)
        simp only [List.sum_cons]
        omega
    obtain ⟨hc2, hc3, hc4⟩ := list_pos_len_sum_cases hq hpos
    rcases (by omega : p = 3 ∨ p = 4) with rfl | rfl
    · have hch3 : Nat.choose 3 2 = 3 := by decide
      rcases (by omega : ps.sum = 2 ∨ ps.sum = 3) with hs2 | hs3
      · have hps_eq := hc2 hs2
        subst hps_eq
        exact Or.inl ⟨SimpleGraph.Iso.refl⟩
      · rcases hc3 hs3 with hp111 | hp21
        · exact Or.inr (Or.inl (iso_graphM_of_perm hp111 hsum))
        · exact Or.inr (Or.inr (Or.inl (iso_graphM_of_perm hp21 hsum)))
    · have hch4 : Nat.choose 4 2 = 6 := by decide
      have hs4 : ps.sum = 4 := by omega
      rcases hc4 hs4 with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inr (Or.inr (Or.inl (iso_graphM_of_perm h1 hsum))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (iso_graphM_of_perm h2 hsum)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (iso_graphM_of_perm h3 hsum))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (iso_graphM_of_perm h4 hsum))))))
  · intro h_iso
    rw [← graphM_lineCount hp hq hpos hsum, ← card_mVertex]
    have h_from_iso {p' : ℕ} {ps' : List ℕ}
        (h : Nonempty (graphM p ps ≃g graphM p' ps'))
        (hp' : 3 ≤ p') (hq' : 2 ≤ ps'.length)
        (hpos' : ∀ r ∈ ps', 0 < r) (hsum' : ps'.sum ≤ p')
        (hlt' : Nat.choose p' 2 + 1 < p' + ps'.sum) :
        lineCount (graphM p ps) < Fintype.card (MVertex p ps) := by
      rcases h with ⟨φ⟩
      rw [iso_lineCount_eq φ, Fintype.card_congr φ.toEquiv,
        graphM_lineCount hp' hq' hpos' hsum', card_mVertex]
      exact hlt'
    rcases h_iso with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact h_from_iso h1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h_from_iso h2 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h_from_iso h3 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h_from_iso h4 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h_from_iso h5 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h_from_iso h6 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h_from_iso h7 (by decide) (by decide) (by decide) (by decide) (by decide)

end

end Papers.arxiv_2512_12047
