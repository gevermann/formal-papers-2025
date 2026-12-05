module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich, Songyu
   Liu, "Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and Graph Drawing",
   arXiv:2505.10789, https://arxiv.org/abs/2505.10789. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10789.LowerBound

import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Section 3 (Part 2): Minimum BFS Width Lower Bound and BFS-Width Ratio Theorem

This module completes Section 3 of `arXiv:2505.10789` (`main.tex:660-693`):

* `doubleLevelTree`, `exists_tree_bounded_bandwidth_polylog_minBfsWidth`
  (`theorem:lower-bfsw-min`, `main.tex:660-673`): joining two reflected copies of `levelTree k j`
  at their roots produces trees of bounded bandwidth and minimum BFS width $\Omega(\log^k n)$.
* `levelTree_one_maxDegree_le_three`, `bfsWidthFrom_levelTree_one_right_le_two`,
  `exists_binary_tree_bfsWidth_ratio_log` (`theorem:ratio`, `main.tex:675-693`): the level-2
  binary tree `levelTree 1 j` has maximum degree at most `3`, minimum BFS width at most `2`, and
  maximum BFS width at least `j = Ω(log n)`, yielding $\mathbf{bfsw}(T) / \mathbf{bfsw}_{\min}(T)
  = \Omega(\log n)$.
-/

public section

namespace Papers.arxiv_2505_10789

open SimpleGraph

section DoubleLevelTreeAndMinBfsWidth

/-- Two copies of `levelTree ℓ j` joined by a single bridge edge connecting their roots
(`main.tex:672-673`). -/
def doubleLevelTree (ℓ j : ℕ) : SimpleGraph (LevelVert ℓ j ⊕ LevelVert ℓ j) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => (levelTree ℓ j).Adj u v
    | Sum.inr u, Sum.inr v => (levelTree ℓ j).Adj u v
    | Sum.inl u, Sum.inr v => u = levelRoot ℓ j ∧ v = levelRoot ℓ j
    | Sum.inr u, Sum.inl v => u = levelRoot ℓ j ∧ v = levelRoot ℓ j
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | u) h <;> exact (levelTree ℓ j).ne_of_adj h rfl⟩

private def doubleLeftHom (ℓ j : ℕ) : levelTree ℓ j →g doubleLevelTree ℓ j where
  toFun := Sum.inl
  map_rel' h := h

private def doubleRightHom (ℓ j : ℕ) : levelTree ℓ j →g doubleLevelTree ℓ j where
  toFun := Sum.inr
  map_rel' h := h

/-- `doubleLevelTree ℓ j` is a tree. -/
theorem doubleLevelTree_isTree (ℓ j : ℕ) : (doubleLevelTree ℓ j).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hbridge : (doubleLevelTree ℓ j).Adj (Sum.inl (levelRoot ℓ j)) (Sum.inr (levelRoot ℓ j)) :=
    ⟨rfl, rfl⟩
  have hconn : (doubleLevelTree ℓ j).Connected := by
    have hreach : ∀ x : LevelVert ℓ j ⊕ LevelVert ℓ j,
        (doubleLevelTree ℓ j).Reachable (Sum.inl (levelRoot ℓ j)) x := by
      rintro (u | u)
      · obtain ⟨p⟩ := (levelTree_connected ℓ j) (levelRoot ℓ j) u
        exact ⟨p.map (doubleLeftHom ℓ j)⟩
      · obtain ⟨p⟩ := (levelTree_connected ℓ j) (levelRoot ℓ j) u
        exact ⟨Walk.cons hbridge (p.map (doubleRightHom ℓ j))⟩
    exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
  refine ⟨hconn, ?_⟩
  let E := (doubleLevelTree ℓ j).edgeSet
  let EL : Set (Sym2 (LevelVert ℓ j ⊕ LevelVert ℓ j)) :=
    (fun e ↦ Sym2.map Sum.inl e) '' (levelTree ℓ j).edgeSet
  let ER : Set (Sym2 (LevelVert ℓ j ⊕ LevelVert ℓ j)) :=
    (fun e ↦ Sym2.map Sum.inr e) '' (levelTree ℓ j).edgeSet
  let Eb : Set (Sym2 (LevelVert ℓ j ⊕ LevelVert ℓ j)) :=
    {s(Sum.inl (levelRoot ℓ j), Sum.inr (levelRoot ℓ j))}
  have hE_eq : E = EL ∪ ER ∪ Eb := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [E, EL, ER, Eb, SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_image,
        Set.mem_singleton_iff]
      match x, y with
      | Sum.inl u, Sum.inl v =>
        constructor
        · intro h; exact Or.inl (Or.inl ⟨s(u, v), h, rfl⟩)
        · rintro ((⟨e', he', hmap⟩ | ⟨e', _, hmap⟩) | hbr)
          · induction e' using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff, Sum.inl.injEq] at hmap
              rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he'
              · exact he'.symm
          · induction e' using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
              rcases hmap with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          · simp only [Sym2.eq_iff] at hbr
            rcases hbr with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
      | Sum.inr u, Sum.inr v =>
        constructor
        · intro h; exact Or.inl (Or.inr ⟨s(u, v), h, rfl⟩)
        · rintro ((⟨e', _, hmap⟩ | ⟨e', he', hmap⟩) | hbr)
          · induction e' using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
              rcases hmap with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          · induction e' using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff, Sum.inr.injEq] at hmap
              rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he'
              · exact he'.symm
          · simp only [Sym2.eq_iff] at hbr
            rcases hbr with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
      | Sum.inl u, Sum.inr v =>
        constructor
        · rintro ⟨rfl, rfl⟩; exact Or.inr rfl
        · rintro ((⟨e', _, hmap⟩ | ⟨e', _, hmap⟩) | hbr)
          · induction e' using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
              rcases hmap with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          · induction e' using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
              rcases hmap with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
          · simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq] at hbr
            rcases hbr with ⟨rfl, rfl⟩ | ⟨h, _⟩
            · exact ⟨rfl, rfl⟩
            · cases h
      | Sum.inr u, Sum.inl v =>
        constructor
        · rintro ⟨rfl, rfl⟩; exact Or.inr Sym2.eq_swap
        · rintro ((⟨e', _, hmap⟩ | ⟨e', _, hmap⟩) | hbr)
          · induction e' using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
              rcases hmap with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
          · induction e' using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
              rcases hmap with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
          · simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq] at hbr
            rcases hbr with ⟨h, _⟩ | ⟨rfl, rfl⟩
            · cases h
            · exact ⟨rfl, rfl⟩
  have hdisj_LR : Disjoint EL ER := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, _, hmap⟩
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        rcases hmap with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hdisj_Lb : Disjoint EL Eb := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₁, _, rfl⟩ hbr
    rw [Set.mem_singleton_iff] at hbr
    induction e₁ using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hbr
      rcases hbr with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
  have hdisj_Rb : Disjoint ER Eb := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₁, _, rfl⟩ hbr
    rw [Set.mem_singleton_iff] at hbr
    induction e₁ using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hbr
      rcases hbr with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
  have htree := (SimpleGraph.isTree_iff_connected_and_card.mp (levelTree_isTree ℓ j)).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at htree
  have hEL : EL.ncard = (levelTree ℓ j).edgeSet.ncard := by
    dsimp only [EL]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective)
  have hER : ER.ncard = (levelTree ℓ j).edgeSet.ncard := by
    dsimp only [ER]
    exact Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)
  have hEb : Eb.ncard = 1 := Set.ncard_singleton _
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_sum]
  change E.ncard + 1 = Fintype.card (LevelVert ℓ j) + Fintype.card (LevelVert ℓ j)
  rw [hE_eq, Set.ncard_union_eq (Disjoint.union_left hdisj_Lb hdisj_Rb) (Set.toFinite _)
    (Set.toFinite _), Set.ncard_union_eq hdisj_LR (Set.toFinite _) (Set.toFinite _),
    hEL, hER, hEb]
  omega

/-- Reflected linear layout of `doubleLevelTree ℓ j` placing left root at `m - 1` and right root
at `m`, where `m = (ℓ + 1) * 2 ^ j`. -/
noncomputable def doubleLevelLayout (ℓ j : ℕ) :
    (LevelVert ℓ j ⊕ LevelVert ℓ j) ≃ Fin (2 * ((ℓ + 1) * 2 ^ j)) := by
  let m := (ℓ + 1) * 2 ^ j
  let eL : LevelVert ℓ j ≃ Fin m := (levelLayout ℓ j).trans Fin.revPerm
  let eR : LevelVert ℓ j ≃ Fin m := levelLayout ℓ j
  let eAdd : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let e2 : Fin (m + m) ≃ Fin (2 * m) := finCongr (two_mul m).symm
  exact (Equiv.sumCongr eL eR).trans (eAdd.trans e2)

/-- `bandwidth (doubleLevelTree ℓ j) ≤ levelBwBound ℓ`. -/
theorem doubleLevelTree_bandwidth_le (ℓ j : ℕ) :
    bandwidth (doubleLevelTree ℓ j) ≤ levelBwBound ℓ := by
  have hbw_pos : 1 ≤ levelBwBound ℓ := by
    induction ℓ with
    | zero => exact le_rfl
    | succ ℓ _ => exact (by omega : 1 ≤ ℓ + 2).trans (le_max_left _ _)
  refine (bandwidth_le_layoutBandwidth _ (doubleLevelLayout ℓ j)).trans ?_
  rw [layoutBandwidth_le_iff]
  intro x y hadj
  set m := (ℓ + 1) * 2 ^ j
  have hm_pos : 1 ≤ m := Nat.mul_pos (Nat.succ_pos ℓ) (Nat.two_pow_pos j)
  have hval_inl : ∀ u : LevelVert ℓ j,
      (doubleLevelLayout ℓ j (Sum.inl u)).val = m - 1 - levelPosVal ℓ j u := by
    intro u
    simp [doubleLevelLayout, m, levelLayout_val, Fin.revPerm_apply, Fin.val_rev]
    omega
  have hval_inr : ∀ u : LevelVert ℓ j,
      (doubleLevelLayout ℓ j (Sum.inr u)).val = m + levelPosVal ℓ j u := by
    intro u
    simp [doubleLevelLayout, m, levelLayout_val]
    omega
  match x, y with
  | Sum.inl u, Sum.inl v =>
    rw [hval_inl u, hval_inl v]
    have h := layoutBandwidth_le_iff.mp (levelTree_layoutBandwidth_le ℓ j) hadj
    simp only [levelLayout_val] at h
    have hu := levelPosVal_lt ℓ j u
    have hv := levelPosVal_lt ℓ j v
    omega
  | Sum.inr u, Sum.inr v =>
    rw [hval_inr u, hval_inr v]
    have h := layoutBandwidth_le_iff.mp (levelTree_layoutBandwidth_le ℓ j) hadj
    simp only [levelLayout_val] at h
    omega
  | Sum.inl u, Sum.inr v =>
    rcases hadj with ⟨rfl, rfl⟩
    rw [hval_inl, hval_inr, levelPosVal_root]
    omega
  | Sum.inr u, Sum.inl v =>
    rcases hadj with ⟨rfl, rfl⟩
    rw [hval_inr, hval_inl, levelPosVal_root]
    omega

/-- Every root of `doubleLevelTree ℓ j` achieves BFS width at least `Nat.choose j ℓ`. -/
theorem choose_le_minBfsWidth_doubleLevelTree (ℓ j : ℕ) :
    Nat.choose j ℓ ≤ minBfsWidth (doubleLevelTree ℓ j) := by
  rw [le_minBfsWidth_iff]
  intro v
  have hT := doubleLevelTree_isTree ℓ j
  have hbridge : (doubleLevelTree ℓ j).Adj (doubleLeftHom ℓ j (levelRoot ℓ j))
      (doubleRightHom ℓ j (levelRoot ℓ j)) := ⟨rfl, rfl⟩
  let H := 2 ^ j + ℓ - 1
  rcases v with a | a
  · obtain ⟨p1, hp1_path, _⟩ := (levelTree_isTree ℓ j).existsUnique_path a (levelRoot ℓ j)
    let d0 := p1.length
    let f : LevelVert ℓ j → LevelVert ℓ j ⊕ LevelVert ℓ j := Sum.inr
    have hmaps : Set.MapsTo f (bfsLayer (levelTree ℓ j) (levelRoot ℓ j) H)
        (bfsLayer (doubleLevelTree ℓ j) (Sum.inl a) (d0 + 1 + H)) := by
      intro u hu
      rw [mem_bfsLayer_iff] at hu ⊢
      obtain ⟨p2, hp2_path, _⟩ := (levelTree_isTree ℓ j).existsUnique_path (levelRoot ℓ j) u
      have hp2_len : p2.length = H := by
        have hed := edist_eq_length_of_isPath_of_isTree (levelTree_isTree ℓ j) hp2_path
        rw [hu] at hed
        exact (Nat.cast_injective hed).symm
      have hp1_map : (p1.map (doubleLeftHom ℓ j)).IsPath := hp1_path.map Sum.inl_injective
      have hp2_map : (p2.map (doubleRightHom ℓ j)).IsPath := hp2_path.map Sum.inr_injective
      have hcons : (Walk.cons hbridge (p2.map (doubleRightHom ℓ j))).IsPath := by
        refine hp2_map.cons ?_
        intro hmem
        rw [Walk.support_map] at hmem
        rcases List.mem_map.mp hmem with ⟨w, _, hw⟩
        cases hw
      have happ : ((p1.map (doubleLeftHom ℓ j)).append
          (Walk.cons hbridge (p2.map (doubleRightHom ℓ j)))).IsPath := by
        rw [Walk.isPath_append]
        refine ⟨hp1_map, hcons.tail, fun z hz1 hz2 ↦ ?_⟩
        rw [Walk.support_map] at hz1
        rcases List.mem_map.mp hz1 with ⟨w1, _, rfl⟩
        rw [Walk.support_cons, List.tail_cons, Walk.support_map] at hz2
        rcases List.mem_map.mp hz2 with ⟨w2, _, hw2⟩
        cases hw2
      have hed := edist_eq_length_of_isPath_of_isTree hT happ
      change (doubleLevelTree ℓ j).edist (doubleLeftHom ℓ j a) (doubleRightHom ℓ j u) = _
      rw [hed]
      simp only [Walk.length_append, Walk.length_cons, Walk.length_map, hp2_len, d0]
      norm_cast
      omega
    have hle := Set.ncard_le_ncard_of_injOn f hmaps Sum.inr_injective.injOn (Set.toFinite _)
    exact (choose_le_ncard_bfsLayer_levelTree ℓ j).trans
      (hle.trans (ncard_bfsLayer_le_bfsWidthFrom _ _ _))
  · obtain ⟨p1, hp1_path, _⟩ := (levelTree_isTree ℓ j).existsUnique_path a (levelRoot ℓ j)
    let d0 := p1.length
    let f : LevelVert ℓ j → LevelVert ℓ j ⊕ LevelVert ℓ j := Sum.inl
    have hmaps : Set.MapsTo f (bfsLayer (levelTree ℓ j) (levelRoot ℓ j) H)
        (bfsLayer (doubleLevelTree ℓ j) (Sum.inr a) (d0 + 1 + H)) := by
      intro u hu
      rw [mem_bfsLayer_iff] at hu ⊢
      obtain ⟨p2, hp2_path, _⟩ := (levelTree_isTree ℓ j).existsUnique_path (levelRoot ℓ j) u
      have hp2_len : p2.length = H := by
        have hed := edist_eq_length_of_isPath_of_isTree (levelTree_isTree ℓ j) hp2_path
        rw [hu] at hed
        exact (Nat.cast_injective hed).symm
      have hp1_map : (p1.map (doubleRightHom ℓ j)).IsPath := hp1_path.map Sum.inr_injective
      have hp2_map : (p2.map (doubleLeftHom ℓ j)).IsPath := hp2_path.map Sum.inl_injective
      have hcons : (Walk.cons hbridge.symm (p2.map (doubleLeftHom ℓ j))).IsPath := by
        refine hp2_map.cons ?_
        intro hmem
        rw [Walk.support_map] at hmem
        rcases List.mem_map.mp hmem with ⟨w, _, hw⟩
        cases hw
      have happ : ((p1.map (doubleRightHom ℓ j)).append
          (Walk.cons hbridge.symm (p2.map (doubleLeftHom ℓ j)))).IsPath := by
        rw [Walk.isPath_append]
        refine ⟨hp1_map, hcons.tail, fun z hz1 hz2 ↦ ?_⟩
        rw [Walk.support_map] at hz1
        rcases List.mem_map.mp hz1 with ⟨w1, _, rfl⟩
        rw [Walk.support_cons, List.tail_cons, Walk.support_map] at hz2
        rcases List.mem_map.mp hz2 with ⟨w2, _, hw2⟩
        cases hw2
      have hed := edist_eq_length_of_isPath_of_isTree hT happ
      change (doubleLevelTree ℓ j).edist (doubleRightHom ℓ j a) (doubleLeftHom ℓ j u) = _
      rw [hed]
      simp only [Walk.length_append, Walk.length_cons, Walk.length_map, hp2_len, d0]
      norm_cast
      omega
    have hle := Set.ncard_le_ncard_of_injOn f hmaps Sum.inl_injective.injOn (Set.toFinite _)
    exact (choose_le_ncard_bfsLayer_levelTree ℓ j).trans
      (hle.trans (ncard_bfsLayer_le_bfsWidthFrom _ _ _))

/-- **Theorem `theorem:lower-bfsw-min` (Lower bound on minimum BFS width, `main.tex:660-673`)**:
For every non-negative integer `k`, there exist constants `B : ℕ` and `c > 0` such that for
arbitrarily large `n`, there exists an `n`-vertex tree `T` with `bandwidth T ≤ B` and
`c * (Real.log n) ^ k ≤ minBfsWidth T`. -/
theorem exists_tree_bounded_bandwidth_polylog_minBfsWidth (k : ℕ) :
    ∃ (B : ℕ) (c : ℝ), 0 < c ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ T : SimpleGraph (Fin n),
        T.IsTree ∧ bandwidth T ≤ B ∧ c * (Real.log (n : ℝ)) ^ k ≤ (minBfsWidth T : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨levelBwBound k, (1 / (4 * Real.log 2)) ^ k / (Nat.factorial k : ℝ), by positivity,
    fun N ↦ ?_⟩
  let j := max (max (2 * k) (2 * (k + 1))) N
  let n := (2 * (k + 1)) * 2 ^ j
  have hn_eq : 2 * ((k + 1) * 2 ^ j) = n := by ring
  have hn_ge : N ≤ n := by
    have h1 : N ≤ j := le_max_right _ _
    have h2 : j < 2 ^ j := Nat.lt_two_pow_self
    have h3 : 2 ^ j ≤ n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hjm : 2 * (k + 1) ≤ 2 ^ j := by
    have h1 : 2 * (k + 1) ≤ j := le_trans (le_max_right _ _) (le_max_left _ _)
    exact h1.trans Nat.lt_two_pow_self.le
  have hjk : 2 * k ≤ j := le_trans (le_max_left _ _) (le_max_left _ _)
  let e : (LevelVert k j ⊕ LevelVert k j) ≃ Fin n :=
    (doubleLevelLayout k j).trans (finCongr hn_eq)
  let T : SimpleGraph (Fin n) := (doubleLevelTree k j).comap e.symm
  let hiso : doubleLevelTree k j ≃g T :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [T] }
  have hT_tree : T.IsTree := by
    have hconn : T.Connected := hiso.connected_iff.mp (doubleLevelTree_isTree k j).1
    have hacyc : T.IsAcyclic := by
      intro v c hc
      exact (doubleLevelTree_isTree k j).isAcyclic _
        (hc.map (f := hiso.symm.toHom) hiso.symm.injective)
    exact ⟨hconn, hacyc⟩
  have hT_bw : bandwidth T ≤ levelBwBound k := by
    rw [← bandwidth_iso hiso]
    exact doubleLevelTree_bandwidth_le k j
  have hT_min : Nat.choose j k ≤ minBfsWidth T := by
    rw [← minBfsWidth_iso hiso]
    exact choose_le_minBfsWidth_doubleLevelTree k j
  refine ⟨n, hn_ge, T, hT_tree, hT_bw, ?_⟩
  exact (polylog_le_choose_of_large (by omega : 1 ≤ 2 * (k + 1)) hjk hjm).trans
    (by exact_mod_cast hT_min)

end DoubleLevelTreeAndMinBfsWidth

section RatioTheorem

/-- Every vertex of the level-2 tree `levelTree 1 j` has degree at most `3` (it is a binary
tree, `main.tex:678`). -/
theorem levelTree_one_maxDegree_le_three (j : ℕ) [DecidableRel (levelTree 1 j).Adj] :
    (levelTree 1 j).maxDegree ≤ 3 := by
  classical
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 3 fun v ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  match v with
  | .spine s =>
    let Sspine : Finset (LevelVert 1 j) :=
      (Finset.univ.filter fun t : Fin (2 ^ j + 0 + 1) ↦
        (pathGraph (2 ^ j + 0 + 1)).Adj s t).image LevelVert.spine
    let Ssub : Finset (LevelVert 1 j) :=
      (Finset.univ.filter fun i : Fin j ↦ s.val = 2 ^ j - 2 ^ i.val).image
        (fun i ↦ LevelVert.sub i (levelRoot 0 i.val))
    have hsub : (levelTree 1 j).neighborFinset (.spine s) ⊆ Sspine ∪ Ssub := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_union]
      match w with
      | .spine t =>
        exact Or.inl (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
      | .sub i u =>
        rcases hw with ⟨hs, rfl⟩
        exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
    have hcard_sp : Sspine.card ≤ 2 := by
      refine (Finset.card_image_le).trans ?_
      let Fsp : Finset (Fin (2 ^ j + 0 + 1)) :=
        Finset.univ.filter fun t : Fin (2 ^ j + 0 + 1) ↦ (pathGraph (2 ^ j + 0 + 1)).Adj s t
      let pair : Finset ℕ := {s.val + 1, s.val - 1}
      have hinj : Set.InjOn Fin.val (Fsp : Set (Fin (2 ^ j + 0 + 1))) := Fin.val_injective.injOn
      have hmaps : Set.MapsTo Fin.val (Fsp : Set (Fin (2 ^ j + 0 + 1))) (pair : Set ℕ) := by
        intro t ht
        have hadj := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
        rw [pathGraph_adj] at hadj
        simp only [Finset.mem_coe, pair, Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans Finset.card_le_two
    have hcard_sub : Ssub.card ≤ 1 := by
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_le_one]
      intro i₁ hi₁ i₂ hi₂
      have h1 : s.val = 2 ^ j - 2 ^ i₁.val := (Finset.mem_filter.mp hi₁).2
      have h2 : s.val = 2 ^ j - 2 ^ i₂.val := (Finset.mem_filter.mp hi₂).2
      have hp1 : 2 ^ i₁.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i₁.isLt.le
      have hp2 : 2 ^ i₂.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i₂.isLt.le
      have heq : 2 ^ i₁.val = 2 ^ i₂.val := by omega
      exact Fin.ext (Nat.pow_right_injective (by omega : 1 < 2) heq)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
  | .sub i (.base t) =>
    have hpow_le : 2 ^ i.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt.le
    have hi_pos : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
    let Spath : Finset (LevelVert 1 j) :=
      (Finset.univ.filter fun t' : Fin (2 ^ i.val) ↦ (pathGraph (2 ^ i.val)).Adj t t').image
        (fun t' ↦ LevelVert.sub i (.base t'))
    let Ssp : Finset (LevelVert 1 j) :=
      {LevelVert.spine ⟨2 ^ j - 2 ^ i.val, by omega⟩}
    have hsub : (levelTree 1 j).neighborFinset (.sub i (.base t)) ⊆ Spath ∪ Ssp := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_union]
      match w with
      | .spine s =>
        rcases hw with ⟨hs, _⟩
        refine Or.inr (Finset.mem_singleton.mpr (congrArg LevelVert.spine (Fin.ext hs)))
      | .sub i' (.base t') =>
        rcases hw with ⟨rfl, hadj⟩
        exact Or.inl (Finset.mem_image.mpr
          ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
    have hcard_p : Spath.card ≤ 2 := by
      refine (Finset.card_image_le).trans ?_
      let Fp : Finset (Fin (2 ^ i.val)) :=
        Finset.univ.filter fun t' : Fin (2 ^ i.val) ↦ (pathGraph (2 ^ i.val)).Adj t t'
      let pair : Finset ℕ := {t.val + 1, t.val - 1}
      have hinj : Set.InjOn Fin.val (Fp : Set (Fin (2 ^ i.val))) := Fin.val_injective.injOn
      have hmaps : Set.MapsTo Fin.val (Fp : Set (Fin (2 ^ i.val))) (pair : Set ℕ) := by
        intro t' ht'
        have hadj := (Finset.mem_filter.mp (Finset.mem_coe.mp ht')).2
        rw [pathGraph_adj] at hadj
        simp only [Finset.mem_coe, pair, Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans Finset.card_le_two
    have hcard_sp : Ssp.card ≤ 1 := by simp [Ssp]
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)

/-- From the rightmost spine vertex `v_s = .spine ⟨2 ^ j, ...⟩`, `levelTree 1 j` has BFS width
at most `2` (`main.tex:683-686`). -/
theorem bfsWidthFrom_levelTree_one_right_le_two (j : ℕ) :
    bfsWidthFrom (levelTree 1 j) (.spine ⟨2 ^ j, by omega⟩) ≤ 2 := by
  classical
  let vs : Fin (2 ^ j + 0 + 1) := ⟨2 ^ j, by omega⟩
  have hT := levelTree_isTree 1 j
  have hsp_inj : Function.Injective (levelSpineHom 0 j) := fun _ _ h ↦ by cases h; rfl
  have hed_spine : ∀ s : Fin (2 ^ j + 0 + 1),
      (levelTree 1 j).edist (.spine vs) (.spine s) = ((2 ^ j - s.val : ℕ) : ℕ∞) := by
    intro s
    obtain ⟨p, hp_path, hp_len, _⟩ := pathGraph_walk_of_le (2 ^ j + 0 + 1)
      (a := s) (b := vs) (by dsimp [vs]; have := s.isLt; omega)
    have hp_map : (p.map (levelSpineHom 0 j)).reverse.IsPath :=
      (hp_path.map hsp_inj).reverse
    have hed := edist_eq_length_of_isPath_of_isTree hT hp_map
    change (levelTree 1 j).edist (levelSpineHom 0 j vs) (levelSpineHom 0 j s) = _
    rw [hed, Walk.length_reverse, Walk.length_map, hp_len]
  have hed_sub : ∀ (i : Fin j) (t : Fin (2 ^ i.val)),
      (levelTree 1 j).edist (.spine vs) (.sub i (.base t)) =
        ((2 ^ i.val + 1 + t.val : ℕ) : ℕ∞) := by
    intro i t
    have hpow_le : 2 ^ i.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt.le
    have hi_pos : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
    let vi : Fin (2 ^ j + 0 + 1) := ⟨2 ^ j - 2 ^ i.val, by omega⟩
    obtain ⟨p1, hp1_path, hp1_len, _⟩ := pathGraph_walk_of_le (2 ^ j + 0 + 1)
      (a := vi) (b := vs) (by dsimp [vi, vs]; omega)
    obtain ⟨p2, hp2_path, hp2_len, _⟩ := pathGraph_walk_of_le (2 ^ i.val)
      (a := ⟨0, Nat.two_pow_pos i.val⟩) (b := t) (Nat.zero_le _)
    let p2' : (levelTree 0 i.val).Walk (levelRoot 0 i.val) (.base t) :=
      p2.map (levelTreeZeroIso i.val).symm.toHom
    have hp2'_len : p2'.length = p2.length := Walk.length_map _ _
    have hp2'_path : p2'.IsPath := hp2_path.map (levelTreeZeroIso i.val).symm.injective
    have hbridge : (levelTree 1 j).Adj (levelSpineHom 0 j vi)
        (levelSubHom 0 j i (levelRoot 0 i.val)) := ⟨rfl, rfl⟩
    have hsub_inj : Function.Injective (levelSubHom 0 j i) := fun _ _ h ↦ by cases h; rfl
    have hp1_rev : (p1.map (levelSpineHom 0 j)).reverse.IsPath :=
      (hp1_path.map hsp_inj).reverse
    have hp2_map : (p2'.map (levelSubHom 0 j i)).IsPath := hp2'_path.map hsub_inj
    have hcons : (Walk.cons hbridge (p2'.map (levelSubHom 0 j i))).IsPath := by
      refine hp2_map.cons ?_
      intro hmem
      rw [Walk.support_map] at hmem
      rcases List.mem_map.mp hmem with ⟨w, _, hw⟩
      cases hw
    have happ : ((p1.map (levelSpineHom 0 j)).reverse.append
        (Walk.cons hbridge (p2'.map (levelSubHom 0 j i)))).IsPath := by
      rw [Walk.isPath_append]
      refine ⟨hp1_rev, hcons.tail, fun z hz1 hz2 ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_map] at hz1
      rcases List.mem_map.mp hz1 with ⟨s, _, rfl⟩
      rw [Walk.support_cons, List.tail_cons, Walk.support_map] at hz2
      rcases List.mem_map.mp hz2 with ⟨w, _, hw⟩
      cases hw
    have hed := edist_eq_length_of_isPath_of_isTree hT happ
    change (levelTree 1 j).edist (levelSpineHom 0 j vs) (levelSubHom 0 j i (.base t)) = _
    rw [hed, Walk.length_append, Walk.length_reverse, Walk.length_cons, Walk.length_map,
      Walk.length_map, hp1_len, hp2'_len, hp2_len]
    dsimp [vs, vi]
    congr 1
    omega
  rw [bfsWidthFrom_le_iff]
  intro d
  let Lsp : Set (LevelVert 1 j) := {x ∈ bfsLayer (levelTree 1 j) (.spine vs) d | ∃ s, x = .spine s}
  let Lsub : Set (LevelVert 1 j) :=
    {x ∈ bfsLayer (levelTree 1 j) (.spine vs) d | ∃ i t, x = .sub i (.base t)}
  have hcov : bfsLayer (levelTree 1 j) (.spine vs) d ⊆ Lsp ∪ Lsub := by
    intro x hx
    cases x with
    | spine s => exact Or.inl ⟨hx, s, rfl⟩
    | sub i t =>
      cases t with
      | base t => exact Or.inr ⟨hx, i, t, rfl⟩
  have hLsp : Lsp.ncard ≤ 1 := by
    rw [Set.ncard_le_one_iff]
    rintro _ _ ⟨hx, s₁, rfl⟩ ⟨hy, s₂, rfl⟩
    rw [mem_bfsLayer_iff, hed_spine, Nat.cast_inj] at hx hy
    have h1 : s₁.val ≤ 2 ^ j := by have := s₁.isLt; omega
    have h2 : s₂.val ≤ 2 ^ j := by have := s₂.isLt; omega
    exact congrArg LevelVert.spine (Fin.ext (by omega))
  have hLsub : Lsub.ncard ≤ 1 := by
    rw [Set.ncard_le_one_iff]
    rintro _ _ ⟨hx, i₁, t₁, rfl⟩ ⟨hy, i₂, t₂, rfl⟩
    rw [mem_bfsLayer_iff, hed_sub, Nat.cast_inj] at hx hy
    have ht1 : t₁.val < 2 ^ i₁.val := t₁.isLt
    have ht2 : t₂.val < 2 ^ i₂.val := t₂.isLt
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hpow : 2 ^ (i₁.val + 1) ≤ 2 ^ i₂.val := Nat.pow_le_pow_right (by omega) hlt
        have hpow2 : 2 ^ (i₁.val + 1) = 2 ^ i₁.val + 2 ^ i₁.val := by ring
        omega
      · have hpow : 2 ^ (i₂.val + 1) ≤ 2 ^ i₁.val := Nat.pow_le_pow_right (by omega) hgt
        have hpow2 : 2 ^ (i₂.val + 1) = 2 ^ i₂.val + 2 ^ i₂.val := by ring
        omega
    subst hi_eq
    have ht_eq : t₁ = t₂ := Fin.ext (by omega)
    subst ht_eq
    rfl
  calc (bfsLayer (levelTree 1 j) (.spine vs) d).ncard
      ≤ (Lsp ∪ Lsub).ncard := Set.ncard_le_ncard hcov
    _ ≤ Lsp.ncard + Lsub.ncard := Set.ncard_union_le Lsp Lsub
    _ ≤ 1 + 1 := Nat.add_le_add hLsp hLsub

/-- **Theorem `theorem:ratio` (`main.tex:675-693`)**: For arbitrarily large `n`, there exists an
`n`-vertex binary tree `T` (max degree `≤ 3`) satisfying
$\mathbf{bfsw}(T) / \mathbf{bfsw}_{\min}(T) = \Omega(\log n)$. -/
theorem exists_binary_tree_bfsWidth_ratio_log :
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ T : SimpleGraph (Fin n),
        T.IsTree ∧
        (∀ v : Fin n, (T.neighborSet v).ncard ≤ 3) ∧
        c * Real.log (n : ℝ) ≤ (bfsWidth T : ℝ) / (minBfsWidth T : ℝ) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (4 * Real.log 2), by positivity, fun N ↦ ?_⟩
  let j := max N 2
  let n := 2 * 2 ^ j
  have hn_ge : N ≤ n := by
    have h1 : N ≤ j := le_max_left _ _
    have h2 : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  let e : LevelVert 1 j ≃ Fin n := levelLayout 1 j
  let T : SimpleGraph (Fin n) := (levelTree 1 j).comap e.symm
  let hiso : levelTree 1 j ≃g T :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [T] }
  have hT_tree : T.IsTree := by
    have hconn : T.Connected := hiso.connected_iff.mp (levelTree_isTree 1 j).1
    have hacyc : T.IsAcyclic := by
      intro v c hc
      exact (levelTree_isTree 1 j).isAcyclic _
        (hc.map (f := hiso.symm.toHom) hiso.symm.injective)
    exact ⟨hconn, hacyc⟩
  have hT_deg : ∀ v : Fin n, (T.neighborSet v).ncard ≤ 3 := by
    intro v
    have h1 : (T.neighborSet v).ncard = ((levelTree 1 j).neighborSet (e.symm v)).ncard := by
      have himg : hiso '' ((levelTree 1 j).neighborSet (e.symm v)) = T.neighborSet v := by
        simpa [hiso] using hiso.image_neighborSet (v := e.symm v)
      rw [← himg, Set.ncard_image_of_injective _ hiso.injective]
    rw [h1, ncard_neighborSet]
    exact ((levelTree 1 j).degree_le_maxDegree _).trans (levelTree_one_maxDegree_le_three j)
  have hbfsw_ge : j ≤ bfsWidth T := by
    rw [← bfsWidth_iso hiso]
    have hch := choose_le_ncard_bfsLayer_levelTree 1 j
    rw [Nat.choose_one_right] at hch
    exact hch.trans (ncard_bfsLayer_le_bfsWidth _ _ _)
  have hmin_le : minBfsWidth T ≤ 2 := by
    rw [← minBfsWidth_iso hiso]
    exact (minBfsWidth_le_bfsWidthFrom _ (.spine ⟨2 ^ j, by omega⟩)).trans
      (bfsWidthFrom_levelTree_one_right_le_two j)
  have hmin_pos : 1 ≤ minBfsWidth T := by
    have : Nonempty (Fin n) := ⟨⟨0, by positivity⟩⟩
    exact one_le_minBfsWidth T
  refine ⟨n, hn_ge, T, hT_tree, hT_deg, ?_⟩
  have hlog_le : Real.log (n : ℝ) ≤ 2 * (j : ℝ) * Real.log 2 := by
    have hle_nat : n ≤ 2 ^ (2 * j) := by
      have h1 : 2 ≤ 2 ^ j := by
        have : 2 ≤ j := le_max_right _ _
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      calc n = 2 * 2 ^ j := rfl
        _ ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (2 * j) := by rw [← pow_add, two_mul]
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle_r : (n : ℝ) ≤ (2 : ℝ) ^ (2 * j) := by exact_mod_cast hle_nat
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * j)) := Real.log_le_log hpos hle_r
      _ = ((2 * j : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * j)
      _ = 2 * (j : ℝ) * Real.log 2 := by push_cast; ring
  have hmin_pos_r : (0 : ℝ) < (minBfsWidth T : ℝ) := by exact_mod_cast hmin_pos
  have hmin_le_r : (minBfsWidth T : ℝ) ≤ 2 := by exact_mod_cast hmin_le
  have hbfsw_r : (j : ℝ) ≤ (bfsWidth T : ℝ) := by exact_mod_cast hbfsw_ge
  rw [le_div_iff₀ hmin_pos_r]
  calc (1 / (4 * Real.log 2)) * Real.log (n : ℝ) * (minBfsWidth T : ℝ)
      ≤ (1 / (4 * Real.log 2)) * (2 * (j : ℝ) * Real.log 2) * 2 := by
        have h1 : (1 / (4 * Real.log 2)) * Real.log (n : ℝ) ≤
            (1 / (4 * Real.log 2)) * (2 * (j : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        have h2 : 0 ≤ (1 / (4 * Real.log 2)) * (2 * (j : ℝ) * Real.log 2) := by positivity
        exact mul_le_mul h1 hmin_le_r hmin_pos_r.le h2
    _ = (j : ℝ) := by field_simp; ring
    _ ≤ (bfsWidth T : ℝ) := hbfsw_r

end RatioTheorem

end Papers.arxiv_2505_10789
