module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04920.AttachedFamilies
public import Papers.arxiv_2505_04920.ExtremalForcing

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Extremal $3$-Sudoku Classification for Three-Non-Leaf Bipartite Graphs and Spine Isomorphisms

Formalization under standard Lean axioms of Case II (`n(G) - 3` pendant vertices, i.e., `3`
non-leaf vertices) of Theorem 3.3 of Manju S Nair, Aparna Lakshmanan S., and S Arumugam,
*The $k$-Sudoku Number of Graphs* (`arXiv:2505.04920v1`,
`k-sudoku_number.tex`, lines 270--285), together with spine
isomorphism builders for $5$- and $6$-vertex paths, $6$-cycles, and pendant-attached paths.

## Main declarations

- `iso_six_vertex_spine`, `iso_cycleGraph_six_of_spine`: spine isomorphism builders for
  `pathGraph 6` and `cycleGraph (2 * 3)`.
- `char_of_ncard_isNonLeaf_eq_three`: any finite connected bipartite graph with exactly `3`
  non-leaf vertices and `G.kSudokuNumber 3 = Fintype.card V - 2` is isomorphic either to
  `pathGraph 5`, to `attachGraph (pathGraph 4) i Set.univ (⊥ : SimpleGraph (Fin l))` (`i ∈ {0, 3}`,
  `1 < l`), or to `attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)`.

## Source correspondence

Corresponds to Theorem 3.3, Case II (`k-sudoku_number.tex`, `arXiv:2505.04920v1`, lines 270--285),
plus the `P_6` and `C_6` spine identifications used in Case III Subcase II(3) (line 300).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

section ThreeNonLeafCase

private lemma eq_of_adj_of_isLeaf {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hx : G.IsLeaf x) (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  obtain ⟨w, -, huniq⟩ := isLeaf_iff.mp hx
  exact (huniq y hxy).trans (huniq z hxz).symm

private lemma iso_pathGraph_five_of_spine {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u₀ u v w w₀ : V}
    (hu₀u : u₀ ≠ u) (hu₀v : u₀ ≠ v) (hu₀w : u₀ ≠ w) (hu₀w₀ : u₀ ≠ w₀)
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (huw₀ : u ≠ w₀)
    (hvw_ne : v ≠ w) (hvw₀ : v ≠ w₀) (hww₀_ne : w ≠ w₀)
    (hadj_u₀u : G.Adj u₀ u) (hadj_uv : G.Adj u v) (hadj_vw : G.Adj v w) (hadj_ww₀ : G.Adj w w₀)
    (hleaf_u₀ : G.IsLeaf u₀) (hleaf_w₀ : G.IsLeaf w₀)
    (hnot_uw : ¬ G.Adj u w)
    (hcard5 : Fintype.card V = 5) : Nonempty (G ≃g pathGraph 5) := by
  have huniq_u₀ : ∀ z, G.Adj u₀ z → z = u := fun z hz ↦ eq_of_adj_of_isLeaf hleaf_u₀ hz hadj_u₀u
  have huniq_w₀ : ∀ z, G.Adj w₀ z → z = w := fun z hz ↦
    eq_of_adj_of_isLeaf hleaf_w₀ hz hadj_ww₀.symm
  let f : Fin 5 → V := fun i ↦
    if i.1 = 0 then u₀
    else if i.1 = 1 then u
    else if i.1 = 2 then v
    else if i.1 = 3 then w
    else w₀
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f, Nat.reduceEqDiff, ↓reduceIte] at hij
    all_goals first | rfl | exact absurd hij hu₀u | exact absurd hij hu₀v |
      exact absurd hij hu₀w | exact absurd hij hu₀w₀ | exact absurd hij hu₀u.symm |
      exact absurd hij huv_ne | exact absurd hij huw_ne | exact absurd hij huw₀ |
      exact absurd hij hu₀v.symm | exact absurd hij huv_ne.symm | exact absurd hij hvw_ne |
      exact absurd hij hvw₀ | exact absurd hij hu₀w.symm | exact absurd hij huw_ne.symm |
      exact absurd hij hvw_ne.symm | exact absurd hij hww₀_ne | exact absurd hij hu₀w₀.symm |
      exact absurd hij huw₀.symm | exact absurd hij hvw₀.symm | exact absurd hij hww₀_ne.symm
  let eEquiv : Fin 5 ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard5]⟩)
  let e : pathGraph 5 ≃g G :=
    { toEquiv := eEquiv
      map_rel_iff' := @fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [eEquiv, Equiv.ofBijective_apply, f, Nat.reduceEqDiff, ↓reduceIte]
        all_goals first
          | exact iff_of_false G.irrefl (by decide)
          | exact iff_of_true hadj_u₀u (by decide)
          | exact iff_of_true hadj_u₀u.symm (by decide)
          | exact iff_of_true hadj_uv (by decide)
          | exact iff_of_true hadj_uv.symm (by decide)
          | exact iff_of_true hadj_vw (by decide)
          | exact iff_of_true hadj_vw.symm (by decide)
          | exact iff_of_true hadj_ww₀ (by decide)
          | exact iff_of_true hadj_ww₀.symm (by decide)
          | (refine iff_of_false (fun h ↦ ?_) (by decide)
             first
               | exact huv_ne.symm (huniq_u₀ v h)
               | exact huw_ne.symm (huniq_u₀ w h)
               | exact huw₀.symm (huniq_u₀ w₀ h)
               | exact huv_ne.symm (huniq_u₀ v h.symm)
               | exact hnot_uw h
               | exact huw_ne (huniq_w₀ u h.symm)
               | exact huw_ne.symm (huniq_u₀ w h.symm)
               | exact hnot_uw h.symm
               | exact hvw_ne (huniq_w₀ v h.symm)
               | exact huw₀.symm (huniq_u₀ w₀ h.symm)
               | exact huw_ne (huniq_w₀ u h)
               | exact hvw_ne (huniq_w₀ v h)) }
  exact ⟨e.symm⟩

private lemma iso_attach_pathGraph_four_three_of_spine {V : Type*} {G : SimpleGraph V}
    {u₀ u v w : V} {l : ℕ} (eL : Fin l ≃ G.leafNeighbors w)
    (hu₀u : u₀ ≠ u) (hu₀v : u₀ ≠ v) (hu₀w : u₀ ≠ w)
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hvw_ne : v ≠ w)
    (hadj_u₀u : G.Adj u₀ u) (hadj_uv : G.Adj u v) (hadj_vw : G.Adj v w)
    (hleaf_u₀ : G.IsLeaf u₀) (hnot_uw : ¬ G.Adj u w)
    (hrest : ∀ z : V, z ≠ u₀ → z ≠ u → z ≠ v → z ≠ w → z ∈ G.leafNeighbors w) :
    Nonempty (G ≃g attachGraph (pathGraph 4) 3 Set.univ (⊥ : SimpleGraph (Fin l))) := by
  classical
  have huniq_u₀ : ∀ z, G.Adj u₀ z → z = u := fun z hz ↦ eq_of_adj_of_isLeaf hleaf_u₀ hz hadj_u₀u
  have hleaf_w : ∀ j : Fin l, G.Adj w (eL j).1 ∧ G.IsLeaf (eL j).1 := fun j ↦
    mem_leafNeighbors_iff.mp (eL j).2
  have hne_u₀ : ∀ j : Fin l, (eL j).1 ≠ u₀ := fun j h ↦
    huw_ne.symm (huniq_u₀ w (h ▸ (hleaf_w j).1.symm))
  have hne_u : ∀ j : Fin l, (eL j).1 ≠ u := fun j h ↦
    hu₀v (eq_of_adj_of_isLeaf (hleaf_w j).2 (h ▸ hadj_u₀u.symm) (h ▸ hadj_uv))
  have hne_v : ∀ j : Fin l, (eL j).1 ≠ v := fun j h ↦
    huw_ne (eq_of_adj_of_isLeaf (hleaf_w j).2 (h ▸ hadj_uv.symm) (h ▸ hadj_vw))
  have hne_w : ∀ j : Fin l, (eL j).1 ≠ w := fun j ↦
    (G.ne_of_adj (hleaf_w j).1).symm
  let invF : Fin 4 ⊕ Fin l → V
    | Sum.inl i => if i.1 = 0 then u₀ else if i.1 = 1 then u else if i.1 = 2 then v else w
    | Sum.inr j => (eL j).1
  let toF : V → Fin 4 ⊕ Fin l := fun z ↦
    if z = u₀ then Sum.inl 0
    else if z = u then Sum.inl 1
    else if z = v then Sum.inl 2
    else if z = w then Sum.inl 3
    else if hz : z ∈ G.leafNeighbors w then Sum.inr (eL.symm ⟨z, hz⟩)
    else Sum.inl 0
  have hleft : Function.LeftInverse invF toF := fun z ↦ by
    dsimp only [toF]
    split_ifs with h1 h2 h3 h4 h5
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
    · exact h4.symm
    · dsimp only [invF]
      exact congrArg Subtype.val (eL.apply_symm_apply ⟨z, h5⟩)
    · exact False.elim (h5 (hrest z h1 h2 h3 h4))
  have hright : Function.RightInverse invF toF := fun x ↦ by
    rcases x with i | j
    · fin_cases i <;> simp only [invF, toF, hu₀u.symm, hu₀v.symm, hu₀w.symm, huv_ne.symm,
        huw_ne.symm, hvw_ne.symm, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
    · simp only [invF, toF, hne_u₀ j, hne_u j, hne_v j, hne_w j, ↓reduceIte]
      split_ifs with hmem
      · simp only [Subtype.coe_eta, eL.symm_apply_apply]
      · exact False.elim (hmem (eL j).2)
  let e : attachGraph (pathGraph 4) 3 Set.univ (⊥ : SimpleGraph (Fin l)) ≃g G :=
    { toFun := invF
      invFun := toF
      left_inv := hright
      right_inv := hleft
      map_rel_iff' := @fun a b ↦ by
        rcases a with i | i <;> rcases b with j | j
        · simp only [attachGraph_adj_inl_inl]
          fin_cases i <;> fin_cases j <;> simp only [invF]
          all_goals first
            | exact iff_of_false G.irrefl (by decide)
            | exact iff_of_true hadj_u₀u (by decide)
            | exact iff_of_true hadj_u₀u.symm (by decide)
            | exact iff_of_true hadj_uv (by decide)
            | exact iff_of_true hadj_uv.symm (by decide)
            | exact iff_of_true hadj_vw (by decide)
            | exact iff_of_true hadj_vw.symm (by decide)
            | (refine iff_of_false (fun h ↦ ?_) (by decide)
               first
                 | exact huv_ne.symm (huniq_u₀ v h)
                 | exact huw_ne.symm (huniq_u₀ w h)
                 | exact huv_ne.symm (huniq_u₀ v h.symm)
                 | exact hnot_uw h
                 | exact huw_ne.symm (huniq_u₀ w h.symm)
                 | exact hnot_uw h.symm)
        · simp only [attachGraph_adj_inl_inr, Set.mem_univ, and_true]
          fin_cases i <;> simp only [invF]
          · exact iff_of_false (fun h ↦ (hne_u j) (huniq_u₀ _ h)) (by decide)
          · exact iff_of_false
              (fun h ↦ huw_ne (eq_of_adj_of_isLeaf (hleaf_w j).2 h.symm (hleaf_w j).1.symm))
              (by decide)
          · exact iff_of_false
              (fun h ↦ hvw_ne (eq_of_adj_of_isLeaf (hleaf_w j).2 h.symm (hleaf_w j).1.symm))
              (by decide)
          · exact iff_of_true (hleaf_w j).1 rfl
        · simp only [attachGraph_adj_inr_inl, Set.mem_univ, and_true]
          fin_cases j <;> simp only [invF]
          · exact iff_of_false (fun h ↦ (hne_u i) (huniq_u₀ _ h.symm)) (by decide)
          · exact iff_of_false
              (fun h ↦ huw_ne (eq_of_adj_of_isLeaf (hleaf_w i).2 h (hleaf_w i).1.symm))
              (by decide)
          · exact iff_of_false
              (fun h ↦ hvw_ne (eq_of_adj_of_isLeaf (hleaf_w i).2 h (hleaf_w i).1.symm))
              (by decide)
          · exact iff_of_true (hleaf_w i).1.symm rfl
        · simp only [attachGraph_adj_inr_inr, bot_adj]
          exact iff_of_false (fun h ↦ hne_w j
            (eq_of_adj_of_isLeaf (hleaf_w i).2 h (hleaf_w i).1.symm)) not_false }
  exact ⟨e.symm⟩

private lemma iso_attach_pathGraph_five_center_of_spine {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u₀ u v v₀ w w₀ : V}
    (hu₀u : u₀ ≠ u) (hu₀v : u₀ ≠ v) (hu₀v₀ : u₀ ≠ v₀) (hu₀w : u₀ ≠ w) (hu₀w₀ : u₀ ≠ w₀)
    (huv_ne : u ≠ v) (huv₀ : u ≠ v₀) (huw_ne : u ≠ w) (huw₀ : u ≠ w₀)
    (hvv₀_ne : v ≠ v₀) (hvw_ne : v ≠ w) (hvw₀ : v ≠ w₀)
    (hv₀w : v₀ ≠ w) (hv₀w₀ : v₀ ≠ w₀) (hww₀_ne : w ≠ w₀)
    (hadj_u₀u : G.Adj u₀ u) (hadj_uv : G.Adj u v) (hadj_vw : G.Adj v w)
    (hadj_ww₀ : G.Adj w w₀) (hadj_vv₀ : G.Adj v v₀)
    (hleaf_u₀ : G.IsLeaf u₀) (hleaf_v₀ : G.IsLeaf v₀) (hleaf_w₀ : G.IsLeaf w₀)
    (hnot_uw : ¬ G.Adj u w) (hcard6 : Fintype.card V = 6) :
    Nonempty (G ≃g attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)) := by
  have huniq_u₀ : ∀ z, G.Adj u₀ z → z = u := fun z hz ↦ eq_of_adj_of_isLeaf hleaf_u₀ hz hadj_u₀u
  have huniq_v₀ : ∀ z, G.Adj v₀ z → z = v := fun z hz ↦
    eq_of_adj_of_isLeaf hleaf_v₀ hz hadj_vv₀.symm
  have huniq_w₀ : ∀ z, G.Adj w₀ z → z = w := fun z hz ↦
    eq_of_adj_of_isLeaf hleaf_w₀ hz hadj_ww₀.symm
  let f : Fin 5 ⊕ Unit → V
    | Sum.inl i =>
        if i.1 = 0 then u₀ else if i.1 = 1 then u
        else if i.1 = 2 then v else if i.1 = 3 then w else w₀
    | Sum.inr () => v₀
  have hinj : Function.Injective f := by
    intro a b hab
    rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
    · fin_cases i <;> fin_cases j <;> simp only [f, Nat.reduceEqDiff, ↓reduceIte] at hab
      all_goals first | rfl | exact absurd hab hu₀u | exact absurd hab hu₀v |
        exact absurd hab hu₀w | exact absurd hab hu₀w₀ | exact absurd hab hu₀u.symm |
        exact absurd hab huv_ne | exact absurd hab huw_ne | exact absurd hab huw₀ |
        exact absurd hab hu₀v.symm | exact absurd hab huv_ne.symm | exact absurd hab hvw_ne |
        exact absurd hab hvw₀ | exact absurd hab hu₀w.symm | exact absurd hab huw_ne.symm |
        exact absurd hab hvw_ne.symm | exact absurd hab hww₀_ne | exact absurd hab hu₀w₀.symm |
        exact absurd hab huw₀.symm | exact absurd hab hvw₀.symm | exact absurd hab hww₀_ne.symm
    · fin_cases i <;> simp only [f, Nat.reduceEqDiff, ↓reduceIte] at hab
      all_goals first | exact absurd hab hu₀v₀ | exact absurd hab huv₀ |
        exact absurd hab hvv₀_ne | exact absurd hab hv₀w.symm | exact absurd hab hv₀w₀.symm
    · fin_cases j <;> simp only [f, Nat.reduceEqDiff, ↓reduceIte] at hab
      all_goals first | exact absurd hab hu₀v₀.symm | exact absurd hab huv₀.symm |
        exact absurd hab hvv₀_ne.symm | exact absurd hab hv₀w | exact absurd hab hv₀w₀
    · rfl
  let eEquiv : Fin 5 ⊕ Unit ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard6]⟩)
  let e : attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit) ≃g G :=
    { toEquiv := eEquiv
      map_rel_iff' := @fun a b ↦ by
        rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
        · simp only [attachGraph_adj_inl_inl]
          fin_cases i <;> fin_cases j <;>
            simp only [eEquiv, Equiv.ofBijective_apply, f, Nat.reduceEqDiff, ↓reduceIte]
          all_goals first
            | exact iff_of_false G.irrefl (by decide)
            | exact iff_of_true hadj_u₀u (by decide)
            | exact iff_of_true hadj_u₀u.symm (by decide)
            | exact iff_of_true hadj_uv (by decide)
            | exact iff_of_true hadj_uv.symm (by decide)
            | exact iff_of_true hadj_vw (by decide)
            | exact iff_of_true hadj_vw.symm (by decide)
            | exact iff_of_true hadj_ww₀ (by decide)
            | exact iff_of_true hadj_ww₀.symm (by decide)
            | (refine iff_of_false (fun h ↦ ?_) (by decide)
               first
                 | exact huv_ne.symm (huniq_u₀ v h)
                 | exact huw_ne.symm (huniq_u₀ w h)
                 | exact huw₀.symm (huniq_u₀ w₀ h)
                 | exact huv_ne.symm (huniq_u₀ v h.symm)
                 | exact hnot_uw h
                 | exact huw_ne (huniq_w₀ u h.symm)
                 | exact huw_ne.symm (huniq_u₀ w h.symm)
                 | exact hnot_uw h.symm
                 | exact hvw_ne (huniq_w₀ v h.symm)
                 | exact huw₀.symm (huniq_u₀ w₀ h.symm)
                 | exact huw_ne (huniq_w₀ u h)
                 | exact hvw_ne (huniq_w₀ v h))
        · simp only [attachGraph_adj_inl_inr, Set.mem_univ, and_true]
          fin_cases i <;>
            simp only [eEquiv, Equiv.ofBijective_apply, f, Nat.reduceEqDiff, ↓reduceIte]
          all_goals first
            | exact iff_of_true hadj_vv₀ rfl
            | (refine iff_of_false (fun h ↦ ?_) (by decide)
               first
                 | exact hu₀v (huniq_v₀ u₀ h.symm)
                 | exact huv_ne (huniq_v₀ u h.symm)
                 | exact hvw_ne.symm (huniq_v₀ w h.symm)
                 | exact hvw₀.symm (huniq_v₀ w₀ h.symm))
        · simp only [attachGraph_adj_inr_inl, Set.mem_univ, and_true]
          fin_cases j <;>
            simp only [eEquiv, Equiv.ofBijective_apply, f, Nat.reduceEqDiff, ↓reduceIte]
          all_goals first
            | exact iff_of_true hadj_vv₀.symm rfl
            | (refine iff_of_false (fun h ↦ ?_) (by decide)
               first
                 | exact hu₀v (huniq_v₀ u₀ h)
                 | exact huv_ne (huniq_v₀ u h)
                 | exact hvw_ne.symm (huniq_v₀ w h)
                 | exact hvw₀.symm (huniq_v₀ w₀ h))
        · exact iff_of_false G.irrefl (by simp) }
  exact ⟨e.symm⟩

/-- Spine isomorphism builder identifying a $6$-vertex path `x₁ - x - u - v - w - w₁` with
`pathGraph 6`. -/
lemma iso_six_vertex_spine {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x₁ x u v w w₁ : V}
    (hx₁x : x₁ ≠ x) (hx₁u : x₁ ≠ u) (hx₁v : x₁ ≠ v) (hx₁w : x₁ ≠ w) (hx₁w₁ : x₁ ≠ w₁)
    (hxu_ne : x ≠ u) (hxv_ne : x ≠ v) (hxw_ne : x ≠ w) (hxw₁ : x ≠ w₁)
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (huw₁ : u ≠ w₁)
    (hvw_ne : v ≠ w) (hvw₁ : v ≠ w₁) (hww₁_ne : w ≠ w₁)
    (hadj_x₁x : G.Adj x₁ x) (hadj_xu : G.Adj x u) (hadj_uv : G.Adj u v)
    (hadj_vw : G.Adj v w) (hadj_ww₁ : G.Adj w w₁)
    (hnei_x₁ : ∀ z, G.Adj x₁ z → z = x)
    (hnei_x : ∀ z, G.Adj x z → z = x₁ ∨ z = u)
    (hnei_u : ∀ z, G.Adj u z → z = x ∨ z = v)
    (hnei_v : ∀ z, G.Adj v z → z = u ∨ z = w)
    (hnei_w₁ : ∀ z, G.Adj w₁ z → z = w)
    (hcard6 : Fintype.card V = 6) :
    Nonempty (G ≃g pathGraph 6) := by
  let f : Fin 6 → V := fun i ↦
    if i.1 = 0 then x₁
    else if i.1 = 1 then x
    else if i.1 = 2 then u
    else if i.1 = 3 then v
    else if i.1 = 4 then w
    else w₁
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f, Nat.reduceEqDiff, ↓reduceIte] at hij
    all_goals first | rfl | exact absurd hij hx₁x | exact absurd hij hx₁u |
      exact absurd hij hx₁v | exact absurd hij hx₁w | exact absurd hij hx₁w₁ |
      exact absurd hij hx₁x.symm | exact absurd hij hxu_ne | exact absurd hij hxv_ne |
      exact absurd hij hxw_ne | exact absurd hij hxw₁ | exact absurd hij hx₁u.symm |
      exact absurd hij hxu_ne.symm | exact absurd hij huv_ne | exact absurd hij huw_ne |
      exact absurd hij huw₁ | exact absurd hij hx₁v.symm | exact absurd hij hxv_ne.symm |
      exact absurd hij huv_ne.symm | exact absurd hij hvw_ne | exact absurd hij hvw₁ |
      exact absurd hij hx₁w.symm | exact absurd hij hxw_ne.symm | exact absurd hij huw_ne.symm |
      exact absurd hij hvw_ne.symm | exact absurd hij hww₁_ne | exact absurd hij hx₁w₁.symm |
      exact absurd hij hxw₁.symm | exact absurd hij huw₁.symm | exact absurd hij hvw₁.symm |
      exact absurd hij hww₁_ne.symm
  let eEquiv : Fin 6 ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard6]⟩)
  let e : pathGraph 6 ≃g G :=
    { toEquiv := eEquiv
      map_rel_iff' := @fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [eEquiv, Equiv.ofBijective_apply, f, Nat.reduceEqDiff, ↓reduceIte]
        all_goals first
          | exact iff_of_false G.irrefl (by decide)
          | exact iff_of_true hadj_x₁x (by decide)
          | exact iff_of_true hadj_x₁x.symm (by decide)
          | exact iff_of_true hadj_xu (by decide)
          | exact iff_of_true hadj_xu.symm (by decide)
          | exact iff_of_true hadj_uv (by decide)
          | exact iff_of_true hadj_uv.symm (by decide)
          | exact iff_of_true hadj_vw (by decide)
          | exact iff_of_true hadj_vw.symm (by decide)
          | exact iff_of_true hadj_ww₁ (by decide)
          | exact iff_of_true hadj_ww₁.symm (by decide)
          | (refine iff_of_false (fun h ↦ ?_) (by decide)
             first
               | exact hxu_ne.symm (hnei_x₁ u h)
               | exact hxv_ne.symm (hnei_x₁ v h)
               | exact hxw_ne.symm (hnei_x₁ w h)
               | exact hxw₁.symm (hnei_x₁ w₁ h)
               | exact hxu_ne.symm (hnei_x₁ u h.symm)
               | exact hxv_ne (by rcases hnei_x v h with rfl | rfl <;> contradiction)
               | exact hxw_ne (by rcases hnei_x w h with rfl | rfl <;> contradiction)
               | exact hxw₁ (by rcases hnei_x w₁ h with rfl | rfl <;> contradiction)
               | exact hxv_ne.symm (hnei_x₁ v h.symm)
               | exact hxv_ne (by rcases hnei_x v h.symm with rfl | rfl <;> contradiction)
               | exact huw_ne (by rcases hnei_u w h with rfl | rfl <;> contradiction)
               | exact huw₁ (by rcases hnei_u w₁ h with rfl | rfl <;> contradiction)
               | exact hxw_ne.symm (hnei_x₁ w h.symm)
               | exact hxw_ne (by rcases hnei_x w h.symm with rfl | rfl <;> contradiction)
               | exact huw_ne (by rcases hnei_u w h.symm with rfl | rfl <;> contradiction)
               | exact hvw₁ (by rcases hnei_v w₁ h with rfl | rfl <;> contradiction)
               | exact hxw₁.symm (hnei_x₁ w₁ h.symm)
               | exact hxw_ne (hnei_w₁ x h)
               | exact huw_ne (hnei_w₁ u h)
               | exact hvw_ne (hnei_w₁ v h)) }
  exact ⟨e.symm⟩

/-- Spine isomorphism builder identifying a $6$-vertex cycle `x₁ - x - u - v - w - w₁ - x₁` with
`cycleGraph (2 * 3)`. -/
lemma iso_cycleGraph_six_of_spine {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x₁ x u v w w₁ : V}
    (hx₁x : x₁ ≠ x) (hx₁u : x₁ ≠ u) (hx₁v : x₁ ≠ v) (hx₁w : x₁ ≠ w) (hx₁w₁ : x₁ ≠ w₁)
    (hxu_ne : x ≠ u) (hxv_ne : x ≠ v) (hxw_ne : x ≠ w) (hxw₁ : x ≠ w₁)
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (huw₁ : u ≠ w₁)
    (hvw_ne : v ≠ w) (hvw₁ : v ≠ w₁) (hww₁_ne : w ≠ w₁)
    (hadj_x₁x : G.Adj x₁ x) (hadj_xu : G.Adj x u) (hadj_uv : G.Adj u v)
    (hadj_vw : G.Adj v w) (hadj_ww₁ : G.Adj w w₁) (hadj_w₁x₁ : G.Adj w₁ x₁)
    (hnei_x₁ : ∀ z, G.Adj x₁ z → z = x ∨ z = w₁)
    (hnei_x : ∀ z, G.Adj x z → z = x₁ ∨ z = u)
    (hnei_u : ∀ z, G.Adj u z → z = x ∨ z = v)
    (hnei_v : ∀ z, G.Adj v z → z = u ∨ z = w)
    (hcard6 : Fintype.card V = 6) :
    Nonempty (G ≃g cycleGraph (2 * 3)) := by
  let f : Fin (2 * 3) → V
    | 0 => x₁
    | 1 => x
    | 2 => u
    | 3 => v
    | 4 => w
    | 5 => w₁
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals first | rfl | exact absurd hij hx₁x | exact absurd hij hx₁u |
      exact absurd hij hx₁v | exact absurd hij hx₁w | exact absurd hij hx₁w₁ |
      exact absurd hij hx₁x.symm | exact absurd hij hxu_ne | exact absurd hij hxv_ne |
      exact absurd hij hxw_ne | exact absurd hij hxw₁ | exact absurd hij hx₁u.symm |
      exact absurd hij hxu_ne.symm | exact absurd hij huv_ne | exact absurd hij huw_ne |
      exact absurd hij huw₁ | exact absurd hij hx₁v.symm | exact absurd hij hxv_ne.symm |
      exact absurd hij huv_ne.symm | exact absurd hij hvw_ne | exact absurd hij hvw₁ |
      exact absurd hij hx₁w.symm | exact absurd hij hxw_ne.symm | exact absurd hij huw_ne.symm |
      exact absurd hij hvw_ne.symm | exact absurd hij hww₁_ne | exact absurd hij hx₁w₁.symm |
      exact absurd hij hxw₁.symm | exact absurd hij huw₁.symm | exact absurd hij hvw₁.symm |
      exact absurd hij hww₁_ne.symm
  let eEquiv : Fin (2 * 3) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard6]⟩)
  let e : cycleGraph (2 * 3) ≃g G :=
    { toEquiv := eEquiv
      map_rel_iff' := @fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp only [eEquiv, Equiv.ofBijective_apply, f]
        all_goals first
          | exact iff_of_false G.irrefl (by decide)
          | exact iff_of_true hadj_x₁x (by decide)
          | exact iff_of_true hadj_x₁x.symm (by decide)
          | exact iff_of_true hadj_xu (by decide)
          | exact iff_of_true hadj_xu.symm (by decide)
          | exact iff_of_true hadj_uv (by decide)
          | exact iff_of_true hadj_uv.symm (by decide)
          | exact iff_of_true hadj_vw (by decide)
          | exact iff_of_true hadj_vw.symm (by decide)
          | exact iff_of_true hadj_ww₁ (by decide)
          | exact iff_of_true hadj_ww₁.symm (by decide)
          | exact iff_of_true hadj_w₁x₁ (by decide)
          | exact iff_of_true hadj_w₁x₁.symm (by decide)
          | (refine iff_of_false (fun h ↦ ?_) (by decide)
             first
               | exact hx₁u (by rcases hnei_x₁ u h with rfl | rfl <;> contradiction)
               | exact hx₁v (by rcases hnei_x₁ v h with rfl | rfl <;> contradiction)
               | exact hx₁w (by rcases hnei_x₁ w h with rfl | rfl <;> contradiction)
               | exact hx₁u (by rcases hnei_x₁ u h.symm with rfl | rfl <;> contradiction)
               | exact hxv_ne (by rcases hnei_x v h with rfl | rfl <;> contradiction)
               | exact hxw_ne (by rcases hnei_x w h with rfl | rfl <;> contradiction)
               | exact hxw₁ (by rcases hnei_x w₁ h with rfl | rfl <;> contradiction)
               | exact hx₁v (by rcases hnei_x₁ v h.symm with rfl | rfl <;> contradiction)
               | exact hxv_ne (by rcases hnei_x v h.symm with rfl | rfl <;> contradiction)
               | exact huw_ne (by rcases hnei_u w h with rfl | rfl <;> contradiction)
               | exact huw₁ (by rcases hnei_u w₁ h with rfl | rfl <;> contradiction)
               | exact hx₁w (by rcases hnei_x₁ w h.symm with rfl | rfl <;> contradiction)
               | exact hxw_ne (by rcases hnei_x w h.symm with rfl | rfl <;> contradiction)
               | exact huw_ne (by rcases hnei_u w h.symm with rfl | rfl <;> contradiction)
               | exact hvw₁ (by rcases hnei_v w₁ h with rfl | rfl <;> contradiction)
               | exact hxw₁ (by rcases hnei_x w₁ h.symm with rfl | rfl <;> contradiction)
               | exact huw₁ (by rcases hnei_u w₁ h.symm with rfl | rfl <;> contradiction)
               | exact hvw₁ (by rcases hnei_v w₁ h.symm with rfl | rfl <;> contradiction)) }
  exact ⟨e.symm⟩

/-- Classification of finite connected bipartite graphs with `3` non-leaf vertices and
`G.kSudokuNumber 3 = Fintype.card V - 2`. -/
theorem char_of_ncard_isNonLeaf_eq_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite)
    (hr3 : {x : V | G.IsNonLeaf x}.ncard = 3)
    (hsn : G.kSudokuNumber 3 = Fintype.card V - 2) :
    Nonempty (G ≃g pathGraph 5) ∨
      (∃ (i : Fin 4) (l : ℕ), (i = 0 ∨ i = 3) ∧ 1 < l ∧
        Nonempty (G ≃g attachGraph (pathGraph 4) i Set.univ (⊥ : SimpleGraph (Fin l)))) ∨
      Nonempty (G ≃g attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)) := by
  classical
  obtain ⟨u, v, w, hu_nl, hv_nl, hw_nl, huw, huv, hvw, hnot_uw⟩ :=
    exists_isNonLeaf_induced_path_three hconn hbip (by omega)
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  have h3V : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hv_nl
  have : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  have hleaf_not_nl : ∀ {z y : V}, G.IsLeaf z → G.IsNonLeaf y → z ≠ y :=
    fun hzl hynl heq ↦ (isNonLeaf_iff_not_isLeaf hconn).mp (heq ▸ hynl) hzl
  have hnl_set : {x : V | G.IsNonLeaf x} = {u, v, w} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact hu_nl
      · exact hv_nl
      · exact hw_nl
    · rw [hr3, Set.ncard_insert_of_notMem (by simp [huv_ne, huw]), Set.ncard_pair hvw_ne]
  have hleaf_of_not : ∀ z : V, z ≠ u → z ≠ v → z ≠ w → G.IsLeaf z := by
    intro z hzu hzv hzw
    by_contra hnl
    have hmem : z ∈ ({x : V | G.IsNonLeaf x} : Set V) :=
      (isNonLeaf_iff_not_isLeaf hconn).mpr hnl
    rw [hnl_set] at hmem
    simp [hzu, hzv, hzw] at hmem
  have hpart_leaf : ∀ z : V, z ≠ u → z ≠ v → z ≠ w →
      z ∈ G.leafNeighbors u ∨ z ∈ G.leafNeighbors v ∨ z ∈ G.leafNeighbors w := by
    intro z hzu hzv hzw
    have hzl := hleaf_of_not z hzu hzv hzw
    obtain ⟨y, hyz, _⟩ := isLeaf_iff.mp hzl
    have hynl : y ∈ ({x : V | G.IsNonLeaf x} : Set V) :=
      hconn.isNonLeaf_of_adj_isLeaf h3V hyz.symm hzl
    rw [hnl_set] at hynl
    rcases hynl with rfl | rfl | rfl
    · exact Or.inl (mem_leafNeighbors_iff.mpr ⟨hyz.symm, hzl⟩)
    · exact Or.inr (Or.inl (mem_leafNeighbors_iff.mpr ⟨hyz.symm, hzl⟩))
    · exact Or.inr (Or.inr (mem_leafNeighbors_iff.mpr ⟨hyz.symm, hzl⟩))
  have hu_pos : 1 ≤ (G.leafNeighbors u).ncard := by
    obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_iff.mp hu_nl
    obtain ⟨u', huu', hu'v⟩ : ∃ u', G.Adj u u' ∧ u' ≠ v := by
      by_cases hav : a = v
      · exact ⟨b, hb, fun hbv ↦ hab (hav.trans hbv.symm)⟩
      · exact ⟨a, ha, hav⟩
    have hu'u : u' ≠ u := (G.ne_of_adj huu').symm
    have hu'w : u' ≠ w := fun h ↦ hnot_uw (h ▸ huu')
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨u', mem_leafNeighbors_iff.mpr ⟨huu', hleaf_of_not u' hu'u hu'v hu'w⟩⟩
  have hw_pos : 1 ≤ (G.leafNeighbors w).ncard := by
    obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_iff.mp hw_nl
    obtain ⟨w', hww', hw'v⟩ : ∃ w', G.Adj w w' ∧ w' ≠ v := by
      by_cases hav : a = v
      · exact ⟨b, hb, fun hbv ↦ hab (hav.trans hbv.symm)⟩
      · exact ⟨a, ha, hav⟩
    have hw'w : w' ≠ w := (G.ne_of_adj hww').symm
    have hw'u : w' ≠ u := fun h ↦ hnot_uw (h ▸ hww').symm
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨w', mem_leafNeighbors_iff.mpr ⟨hww', hleaf_of_not w' hw'u hw'v hw'w⟩⟩
  have hcard_sum : (G.leafNeighbors u).ncard + (G.leafNeighbors v).ncard +
      (G.leafNeighbors w).ncard + 3 = Fintype.card V := by
    have hcompl : G.leafSetᶜ = {x : V | G.IsNonLeaf x} :=
      Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hconn).symm
    have hleaf_eq : G.leafSet = G.leafNeighbors u ∪ (G.leafNeighbors v ∪ G.leafNeighbors w) := by
      ext z
      simp only [Set.mem_union]
      refine ⟨fun hzl ↦ ?_, fun h ↦ ?_⟩
      · have hnot_nl : z ∉ ({x : V | G.IsNonLeaf x} : Set V) := by
          rw [← hcompl]; exact Set.notMem_compl_iff.mpr hzl
        rw [hnl_set] at hnot_nl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot_nl
        rcases hpart_leaf z hnot_nl.1 hnot_nl.2.1 hnot_nl.2.2 with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · rcases h with h1 | h2 | h3
        · exact (mem_leafNeighbors_iff.mp h1).2
        · exact (mem_leafNeighbors_iff.mp h2).2
        · exact (mem_leafNeighbors_iff.mp h3).2
    have hdisj1 : Disjoint (G.leafNeighbors u) (G.leafNeighbors v ∪ G.leafNeighbors w) :=
      Disjoint.union_right (disjoint_leafNeighbors_of_ne huv_ne) (disjoint_leafNeighbors_of_ne huw)
    have hdisj2 : Disjoint (G.leafNeighbors v) (G.leafNeighbors w) :=
      disjoint_leafNeighbors_of_ne hvw_ne
    have hnc_leaf : G.leafSet.ncard = (G.leafNeighbors u).ncard +
        (G.leafNeighbors v).ncard + (G.leafNeighbors w).ncard := by
      rw [hleaf_eq, Set.ncard_union_eq hdisj1 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hdisj2 (Set.toFinite _) (Set.toFinite _)]
      omega
    have htot := Set.ncard_add_ncard_compl G.leafSet
    rw [hcompl, hr3, Nat.card_eq_fintype_card, hnc_leaf] at htot
    omega
  by_cases hv0 : (G.leafNeighbors v).ncard = 0
  · by_cases hu2 : 2 ≤ (G.leafNeighbors u).ncard
    · by_cases hw2 : 2 ≤ (G.leafNeighbors w).ncard
      · exfalso
        obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ :=
          Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (G.leafNeighbors u).ncard)
        obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ :=
          Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (G.leafNeighbors w).ncard)
        let col : V → Fin 3 := fun z ↦
          if z = u then 2
          else if z = v then 0
          else if z = w then 1
          else if z ∈ G.leafNeighbors u then (if z = u₂ then 1 else 0)
          else if z ∈ G.leafNeighbors w then (if z = w₂ then 2 else 0)
          else 0
        have hvalid : ∀ a b : V, G.Adj a b → col a ≠ col b := by
          have hsym : ∀ a b : V, G.Adj a b →
              (a = u ∨ a = v ∨ a = w) → col a ≠ col b := by
            intro a b hab ha
            rcases ha with ha | ha | ha
            · rw [ha] at hab ⊢
              have hbu : b ≠ u := (G.ne_of_adj hab).symm
              have hbw : b ≠ w := fun h ↦ hnot_uw (h ▸ hab)
              by_cases hbv : b = v
              · rw [hbv]; simp only [col, huv_ne.symm, ↓reduceIte]; decide
              · have hbl : b ∈ G.leafNeighbors u :=
                  mem_leafNeighbors_iff.mpr ⟨hab, hleaf_of_not b hbu hbv hbw⟩
                simp only [col, hbu, hbv, hbw, hbl, ↓reduceIte]
                split_ifs <;> decide
            · rw [ha] at hab ⊢
              by_cases hbu : b = u
              · rw [hbu]; simp only [col, huv_ne.symm, ↓reduceIte]; decide
              · by_cases hbw : b = w
                · rw [hbw]; simp only [col, huv_ne.symm, huw.symm, hvw_ne.symm, ↓reduceIte]; decide
                · have hbv : b ≠ v := (G.ne_of_adj hab).symm
                  have hbl : b ∈ G.leafNeighbors v :=
                    mem_leafNeighbors_iff.mpr ⟨hab, hleaf_of_not b hbu hbv hbw⟩
                  have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨b, hbl⟩
                  omega
            · rw [ha] at hab ⊢
              have hbw : b ≠ w := (G.ne_of_adj hab).symm
              have hbu : b ≠ u := fun h ↦ hnot_uw (h ▸ hab.symm)
              by_cases hbv : b = v
              · rw [hbv]; simp only [col, huv_ne.symm, huw.symm, hvw_ne.symm, ↓reduceIte]; decide
              · have hbl : b ∈ G.leafNeighbors w :=
                  mem_leafNeighbors_iff.mpr ⟨hab, hleaf_of_not b hbu hbv hbw⟩
                have hb_not_u : b ∉ G.leafNeighbors u := fun hmem ↦
                  Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne huw) hmem hbl
                simp only [col, huw.symm, hvw_ne.symm, hbu, hbv, hbw, hb_not_u, hbl, ↓reduceIte]
                split_ifs <;> decide
          intro a b hab
          by_cases ha : a = u ∨ a = v ∨ a = w
          · exact hsym a b hab ha
          · push Not at ha
            rcases hpart_leaf a ha.1 ha.2.1 ha.2.2 with h1 | h2 | h3
            · obtain ⟨hau, hleaf_a⟩ := mem_leafNeighbors_iff.mp h1
              have hbu : b = u := eq_of_adj_of_isLeaf hleaf_a hab hau.symm
              exact (hsym b a hab.symm (Or.inl hbu)).symm
            · have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, h2⟩
              omega
            · obtain ⟨haw, hleaf_a⟩ := mem_leafNeighbors_iff.mp h3
              have hbw : b = w := eq_of_adj_of_isLeaf hleaf_a hab haw.symm
              exact (hsym b a hab.symm (Or.inr (Or.inr hbw))).symm
        let c : G.Coloring (Fin 3) := Coloring.mk col fun {a b} hab ↦ hvalid a b hab
        have hu₁_ne : u₁ ≠ u ∧ u₁ ≠ v ∧ u₁ ≠ w :=
          ⟨(G.ne_of_adj (mem_leafNeighbors_iff.mp hu₁).1).symm,
            hleaf_not_nl (mem_leafNeighbors_iff.mp hu₁).2 hv_nl,
            hleaf_not_nl (mem_leafNeighbors_iff.mp hu₁).2 hw_nl⟩
        have hu₂_ne : u₂ ≠ u ∧ u₂ ≠ v ∧ u₂ ≠ w :=
          ⟨(G.ne_of_adj (mem_leafNeighbors_iff.mp hu₂).1).symm,
            hleaf_not_nl (mem_leafNeighbors_iff.mp hu₂).2 hv_nl,
            hleaf_not_nl (mem_leafNeighbors_iff.mp hu₂).2 hw_nl⟩
        have hw₁_ne : w₁ ≠ u ∧ w₁ ≠ v ∧ w₁ ≠ w :=
          ⟨hleaf_not_nl (mem_leafNeighbors_iff.mp hw₁).2 hu_nl,
            hleaf_not_nl (mem_leafNeighbors_iff.mp hw₁).2 hv_nl,
            (G.ne_of_adj (mem_leafNeighbors_iff.mp hw₁).1).symm⟩
        have hw₂_ne : w₂ ≠ u ∧ w₂ ≠ v ∧ w₂ ≠ w :=
          ⟨hleaf_not_nl (mem_leafNeighbors_iff.mp hw₂).2 hu_nl,
            hleaf_not_nl (mem_leafNeighbors_iff.mp hw₂).2 hv_nl,
            (G.ne_of_adj (mem_leafNeighbors_iff.mp hw₂).1).symm⟩
        have hw₁_not_u : w₁ ∉ G.leafNeighbors u :=
          Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne huw) hw₁
        have hw₂_not_u : w₂ ∉ G.leafNeighbors u :=
          Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne huw) hw₂
        have hcol_u : c u₁ ≠ c u₂ := by
          change col u₁ ≠ col u₂
          simp only [col, hu₁_ne.1, hu₁_ne.2.1, hu₁_ne.2.2, hu₂_ne.1, hu₂_ne.2.1, hu₂_ne.2.2,
            hu₁, hu₂, hu₁₂, ↓reduceIte]; decide
        have hcol_w : c w₁ ≠ c w₂ := by
          change col w₁ ≠ col w₂
          simp only [col, hw₁_ne.1, hw₁_ne.2.1, hw₁_ne.2.2, hw₂_ne.1, hw₂_ne.2.1, hw₂_ne.2.2,
            hw₁_not_u, hw₂_not_u, hw₁, hw₂, hw₁₂, ↓reduceIte]; decide
        have hcol_v : c u ≠ c w := by
          change col u ≠ col w
          simp only [col, huw.symm, hvw_ne.symm, ↓reduceIte]; decide
        have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c huw huv_ne hvw_ne.symm
          (mem_leafNeighbors_iff.mp hu₁).1 (mem_leafNeighbors_iff.mp hu₂).1
          hu₁_ne.2.2 hu₁_ne.2.1 hu₂_ne.2.2 hu₂_ne.2.1 hcol_u
          (mem_leafNeighbors_iff.mp hw₁).1 (mem_leafNeighbors_iff.mp hw₂).1
          hw₁_ne.2.1 hw₂_ne.2.1 hcol_w huv.symm hvw hcol_v
        omega
      · have hw1 : (G.leafNeighbors w).ncard = 1 := by omega
        let l := (G.leafNeighbors u).ncard
        let eL : Fin l ≃ G.leafNeighbors u :=
          (Fintype.equivFinOfCardEq (by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
        obtain ⟨w₀, hw₀_eq⟩ := Set.ncard_eq_one.mp hw1
        have hw₀ : w₀ ∈ G.leafNeighbors w := by rw [hw₀_eq]; exact rfl
        have hw₀_adj : G.Adj w w₀ := (mem_leafNeighbors_iff.mp hw₀).1
        have hw₀_leaf : G.IsLeaf w₀ := (mem_leafNeighbors_iff.mp hw₀).2
        have hw₀w : w₀ ≠ w := (G.ne_of_adj hw₀_adj).symm
        have hw₀v : w₀ ≠ v := hleaf_not_nl hw₀_leaf hv_nl
        have hw₀u : w₀ ≠ u := hleaf_not_nl hw₀_leaf hu_nl
        obtain ⟨e₃⟩ := iso_attach_pathGraph_four_three_of_spine eL hw₀w hw₀v hw₀u
          hvw_ne.symm huw.symm huv_ne.symm hw₀_adj.symm hvw.symm huv.symm hw₀_leaf
          (fun h ↦ hnot_uw h.symm) fun z hzw₀ hzw hzv hzu ↦ by
            rcases hpart_leaf z hzu hzv hzw with h1 | h2 | h3
            · exact h1
            · have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, h2⟩; omega
            · rw [hw₀_eq] at h3; exact False.elim (hzw₀ h3)
        exact Or.inr (Or.inl ⟨0, l, Or.inl rfl, by omega,
          ⟨e₃.trans (attachGraph_pathGraph_four_zero_iso_three l).symm⟩⟩)
    · have hu1 : (G.leafNeighbors u).ncard = 1 := by omega
      obtain ⟨u₀, hu₀_eq⟩ := Set.ncard_eq_one.mp hu1
      have hu₀ : u₀ ∈ G.leafNeighbors u := by rw [hu₀_eq]; exact rfl
      have hu₀_adj : G.Adj u u₀ := (mem_leafNeighbors_iff.mp hu₀).1
      have hu₀_leaf : G.IsLeaf u₀ := (mem_leafNeighbors_iff.mp hu₀).2
      have hu₀u : u₀ ≠ u := (G.ne_of_adj hu₀_adj).symm
      have hu₀v : u₀ ≠ v := hleaf_not_nl hu₀_leaf hv_nl
      have hu₀w : u₀ ≠ w := hleaf_not_nl hu₀_leaf hw_nl
      by_cases hw2 : 2 ≤ (G.leafNeighbors w).ncard
      · let l := (G.leafNeighbors w).ncard
        let eL : Fin l ≃ G.leafNeighbors w :=
          (Fintype.equivFinOfCardEq (by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
        obtain ⟨e₃⟩ := iso_attach_pathGraph_four_three_of_spine eL hu₀u hu₀v hu₀w
          huv_ne huw hvw_ne hu₀_adj.symm huv hvw hu₀_leaf hnot_uw
          fun z hzu₀ hzu hzv hzw ↦ by
            rcases hpart_leaf z hzu hzv hzw with h1 | h2 | h3
            · rw [hu₀_eq] at h1; exact False.elim (hzu₀ h1)
            · have hpos := (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, h2⟩; omega
            · exact h3
        exact Or.inr (Or.inl ⟨3, l, Or.inr rfl, by omega, ⟨e₃⟩⟩)
      · have hw1 : (G.leafNeighbors w).ncard = 1 := by omega
        obtain ⟨w₀, hw₀_eq⟩ := Set.ncard_eq_one.mp hw1
        have hw₀ : w₀ ∈ G.leafNeighbors w := by rw [hw₀_eq]; exact rfl
        have hw₀_adj : G.Adj w w₀ := (mem_leafNeighbors_iff.mp hw₀).1
        have hw₀_leaf : G.IsLeaf w₀ := (mem_leafNeighbors_iff.mp hw₀).2
        have hw₀w : w₀ ≠ w := (G.ne_of_adj hw₀_adj).symm
        have hw₀v : w₀ ≠ v := hleaf_not_nl hw₀_leaf hv_nl
        have hw₀u : w₀ ≠ u := hleaf_not_nl hw₀_leaf hu_nl
        have hu₀w₀ : u₀ ≠ w₀ := fun h ↦
          Set.disjoint_iff.mp (disjoint_leafNeighbors_of_ne huw) ⟨hu₀, h ▸ hw₀⟩
        exact Or.inl (iso_pathGraph_five_of_spine hu₀u hu₀v hu₀w hu₀w₀ huv_ne huw hw₀u.symm
          hvw_ne hw₀v.symm hw₀w.symm hu₀_adj.symm huv hvw hw₀_adj hu₀_leaf hw₀_leaf
          hnot_uw (by omega))
  · have hv_pos : 1 ≤ (G.leafNeighbors v).ncard := by omega
    have hside_false : ∀ {x y : V}, G.IsNonLeaf x → G.IsNonLeaf y →
        x ≠ y → G.Adj x v → G.Adj v y → ¬ G.Adj x y →
        2 ≤ (G.leafNeighbors x).ncard → 1 ≤ (G.leafNeighbors y).ncard →
        (∀ z : V, z ≠ x → z ≠ v → z ≠ y →
          z ∈ G.leafNeighbors x ∨ z ∈ G.leafNeighbors v ∨ z ∈ G.leafNeighbors y) →
        False := by
      intro x y hx_nl hy_nl hxy_ne hxv hvy hnot_xy hx2 hy1 hpart'
      have hxv_ne : x ≠ v := G.ne_of_adj hxv
      have hvy_ne : v ≠ y := G.ne_of_adj hvy
      have hxu_or_w : x = u ∨ x = w := by
        have hmem : x ∈ ({u, v, w} : Set V) := hnl_set ▸ hx_nl
        simpa [hxv_ne] using hmem
      have hyu_or_w : y = u ∨ y = w := by
        have hmem : y ∈ ({u, v, w} : Set V) := hnl_set ▸ hy_nl
        simpa [hvy_ne.symm] using hmem
      have hleaf_b : ∀ b : V, b ≠ x → b ≠ v → b ≠ y → G.IsLeaf b := fun b hbx hbv hby ↦
        hleaf_of_not b
          (by rcases hxu_or_w with rfl | rfl <;> rcases hyu_or_w with rfl | rfl <;>
            first | exact absurd rfl hxy_ne | assumption)
          hbv
          (by rcases hxu_or_w with rfl | rfl <;> rcases hyu_or_w with rfl | rfl <;>
            first | exact absurd rfl hxy_ne | assumption)
      obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ :=
        Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (G.leafNeighbors x).ncard)
      obtain ⟨v₁, hv₁⟩ := (Set.ncard_pos (Set.toFinite _)).mp hv_pos
      obtain ⟨y₁, hy₁⟩ := (Set.ncard_pos (Set.toFinite _)).mp hy1
      let col : V → Fin 3 := fun z ↦
        if z = x then 0
        else if z = v then 1
        else if z = y then 2
        else if z ∈ G.leafNeighbors x then (if z = x₂ then 2 else 1)
        else if z ∈ G.leafNeighbors v then 2
        else 0
      have hvalid : ∀ a b : V, G.Adj a b → col a ≠ col b := by
        have hsym : ∀ a b : V, G.Adj a b →
            (a = x ∨ a = v ∨ a = y) → col a ≠ col b := by
          intro a b hab ha
          rcases ha with ha | ha | ha
          · rw [ha] at hab ⊢
            have hbx : b ≠ x := (G.ne_of_adj hab).symm
            have hby : b ≠ y := fun h ↦ hnot_xy (h ▸ hab)
            by_cases hbv : b = v
            · rw [hbv]; simp only [col, hxv_ne.symm, ↓reduceIte]; decide
            · have hbl : b ∈ G.leafNeighbors x :=
                mem_leafNeighbors_iff.mpr ⟨hab, hleaf_b b hbx hbv hby⟩
              simp only [col, hbx, hbv, hby, hbl, ↓reduceIte]
              split_ifs <;> decide
          · rw [ha] at hab ⊢
            have hbv : b ≠ v := (G.ne_of_adj hab).symm
            by_cases hbx : b = x
            · rw [hbx]; simp only [col, hxv_ne.symm, ↓reduceIte]; decide
            · by_cases hby : b = y
              · rw [hby]; simp only [col, hxv_ne.symm, hxy_ne.symm, hvy_ne.symm, ↓reduceIte]; decide
              · have hbl : b ∈ G.leafNeighbors v :=
                  mem_leafNeighbors_iff.mpr ⟨hab, hleaf_b b hbx hbv hby⟩
                have hb_not_x : b ∉ G.leafNeighbors x :=
                  Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne hxv_ne) hbl
                simp only [col, hxv_ne.symm, hbx, hbv, hby, hb_not_x, hbl, ↓reduceIte]; decide
          · rw [ha] at hab ⊢
            have hby : b ≠ y := (G.ne_of_adj hab).symm
            have hbx : b ≠ x := fun h ↦ hnot_xy (h ▸ hab.symm)
            by_cases hbv : b = v
            · rw [hbv]; simp only [col, hxv_ne.symm, hxy_ne.symm, hvy_ne.symm, ↓reduceIte]; decide
            · have hbl : b ∈ G.leafNeighbors y :=
                mem_leafNeighbors_iff.mpr ⟨hab, hleaf_b b hbx hbv hby⟩
              have hb_not_x : b ∉ G.leafNeighbors x :=
                Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne hxy_ne) hbl
              have hb_not_v : b ∉ G.leafNeighbors v :=
                Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne hvy_ne) hbl
              simp only [col, hxy_ne.symm, hvy_ne.symm, hbx, hbv, hby, hb_not_x, hb_not_v,
                ↓reduceIte]; decide
        intro a b hab
        by_cases ha : a = x ∨ a = v ∨ a = y
        · exact hsym a b hab ha
        · push Not at ha
          rcases hpart' a ha.1 ha.2.1 ha.2.2 with h1 | h2 | h3
          · obtain ⟨hax, hleaf_a⟩ := mem_leafNeighbors_iff.mp h1
            have hbx : b = x := eq_of_adj_of_isLeaf hleaf_a hab hax.symm
            exact (hsym b a hab.symm (Or.inl hbx)).symm
          · obtain ⟨hav, hleaf_a⟩ := mem_leafNeighbors_iff.mp h2
            have hbv : b = v := eq_of_adj_of_isLeaf hleaf_a hab hav.symm
            exact (hsym b a hab.symm (Or.inr (Or.inl hbv))).symm
          · obtain ⟨hay, hleaf_a⟩ := mem_leafNeighbors_iff.mp h3
            have hby : b = y := eq_of_adj_of_isLeaf hleaf_a hab hay.symm
            exact (hsym b a hab.symm (Or.inr (Or.inr hby))).symm
      let c : G.Coloring (Fin 3) := Coloring.mk col fun {a b} hab ↦ hvalid a b hab
      have hx₁_ne : x₁ ≠ x ∧ x₁ ≠ v ∧ x₁ ≠ y :=
        ⟨(G.ne_of_adj (mem_leafNeighbors_iff.mp hx₁).1).symm,
          hleaf_not_nl (mem_leafNeighbors_iff.mp hx₁).2 hv_nl,
          hleaf_not_nl (mem_leafNeighbors_iff.mp hx₁).2 hy_nl⟩
      have hx₂_ne : x₂ ≠ x ∧ x₂ ≠ v ∧ x₂ ≠ y :=
        ⟨(G.ne_of_adj (mem_leafNeighbors_iff.mp hx₂).1).symm,
          hleaf_not_nl (mem_leafNeighbors_iff.mp hx₂).2 hv_nl,
          hleaf_not_nl (mem_leafNeighbors_iff.mp hx₂).2 hy_nl⟩
      have hv₁_ne : v₁ ≠ x ∧ v₁ ≠ v ∧ v₁ ≠ y :=
        ⟨hleaf_not_nl (mem_leafNeighbors_iff.mp hv₁).2 hx_nl,
          (G.ne_of_adj (mem_leafNeighbors_iff.mp hv₁).1).symm,
          hleaf_not_nl (mem_leafNeighbors_iff.mp hv₁).2 hy_nl⟩
      have hy₁_ne : y₁ ≠ x ∧ y₁ ≠ v ∧ y₁ ≠ y :=
        ⟨hleaf_not_nl (mem_leafNeighbors_iff.mp hy₁).2 hx_nl,
          hleaf_not_nl (mem_leafNeighbors_iff.mp hy₁).2 hv_nl,
          (G.ne_of_adj (mem_leafNeighbors_iff.mp hy₁).1).symm⟩
      have hv₁_not_x : v₁ ∉ G.leafNeighbors x :=
        Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne hxv_ne) hv₁
      have hy₁_not_x : y₁ ∉ G.leafNeighbors x :=
        Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne hxy_ne) hy₁
      have hy₁_not_v : y₁ ∉ G.leafNeighbors v :=
        Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne hvy_ne) hy₁
      have hcol_x : c x₁ ≠ c x₂ := by
        change col x₁ ≠ col x₂
        simp only [col, hx₁_ne.1, hx₁_ne.2.1, hx₁_ne.2.2, hx₂_ne.1, hx₂_ne.2.1, hx₂_ne.2.2,
          hx₁, hx₂, hx₁₂, ↓reduceIte]; decide
      have hcol_v : c x ≠ c v₁ := by
        change col x ≠ col v₁
        simp only [col, hv₁_ne.1, hv₁_ne.2.1, hv₁_ne.2.2, hv₁_not_x, hv₁, ↓reduceIte]; decide
      have hcol_y : c v ≠ c y₁ := by
        change col v ≠ col y₁
        simp only [col, hxv_ne.symm, hy₁_ne.1, hy₁_ne.2.1, hy₁_ne.2.2, hy₁_not_x, hy₁_not_v,
          ↓reduceIte]; decide
      have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c hxv_ne hxy_ne hvy_ne
        (mem_leafNeighbors_iff.mp hx₁).1 (mem_leafNeighbors_iff.mp hx₂).1
        hx₁_ne.2.1 hx₁_ne.2.2 hx₂_ne.2.1 hx₂_ne.2.2 hcol_x
        hxv.symm (mem_leafNeighbors_iff.mp hv₁).1
        hxy_ne hv₁_ne.2.2 hcol_v hvy.symm (mem_leafNeighbors_iff.mp hy₁).1 hcol_y
      omega
    by_cases hu2 : 2 ≤ (G.leafNeighbors u).ncard
    · exact False.elim (hside_false hu_nl hw_nl huw huv hvw hnot_uw hu2 hw_pos hpart_leaf)
    · by_cases hw2 : 2 ≤ (G.leafNeighbors w).ncard
      · exact False.elim (hside_false hw_nl hu_nl huw.symm hvw.symm huv.symm
          (fun h ↦ hnot_uw h.symm)
          hw2 hu_pos fun z hzw hzv hzu ↦ by
            rcases hpart_leaf z hzu hzv hzw with h1 | h2 | h3
            · exact Or.inr (Or.inr h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inl h3)
      · have hu1 : (G.leafNeighbors u).ncard = 1 := by omega
        have hw1 : (G.leafNeighbors w).ncard = 1 := by omega
        by_cases hv2 : 2 ≤ (G.leafNeighbors v).ncard
        · exfalso
          obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ :=
            Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (G.leafNeighbors v).ncard)
          obtain ⟨u₁, hu₁⟩ := (Set.ncard_pos (Set.toFinite _)).mp hu_pos
          obtain ⟨w₁, hw₁⟩ := (Set.ncard_pos (Set.toFinite _)).mp hw_pos
          let col : V → Fin 3 := fun z ↦
            if z = v then 0
            else if z = u ∨ z = w then 1
            else if z ∈ G.leafNeighbors v then (if z = v₂ then 2 else 1)
            else 2
          have hvalid : ∀ a b : V, G.Adj a b → col a ≠ col b := by
            have hsym : ∀ a b : V, G.Adj a b →
                (a = u ∨ a = v ∨ a = w) → col a ≠ col b := by
              intro a b hab ha
              rcases ha with ha | ha | ha
              · rw [ha] at hab ⊢
                have hbu : b ≠ u := (G.ne_of_adj hab).symm
                have hbw : b ≠ w := fun h ↦ hnot_uw (h ▸ hab)
                by_cases hbv : b = v
                · rw [hbv]; simp only [col, huv_ne, true_or, ↓reduceIte]; decide
                · have hbl : b ∈ G.leafNeighbors u :=
                    mem_leafNeighbors_iff.mpr ⟨hab, hleaf_of_not b hbu hbv hbw⟩
                  have hb_not_v : b ∉ G.leafNeighbors v :=
                    Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne huv_ne.symm) hbl
                  simp only [col, huv_ne, true_or, hbu, hbv, hbw, hb_not_v, ↓reduceIte]; decide
              · rw [ha] at hab ⊢
                have hbv : b ≠ v := (G.ne_of_adj hab).symm
                by_cases hbuw : b = u ∨ b = w
                · simp only [col, hbv, hbuw, ↓reduceIte]; decide
                · push Not at hbuw
                  have hbl : b ∈ G.leafNeighbors v :=
                    mem_leafNeighbors_iff.mpr ⟨hab, hleaf_of_not b hbuw.1 hbv hbuw.2⟩
                  simp only [col, hbv, hbuw.1, hbuw.2, hbl, ↓reduceIte]
                  split_ifs <;> decide
              · rw [ha] at hab ⊢
                have hbw : b ≠ w := (G.ne_of_adj hab).symm
                have hbu : b ≠ u := fun h ↦ hnot_uw (h ▸ hab.symm)
                by_cases hbv : b = v
                · rw [hbv]; simp only [col, hvw_ne.symm, or_true, ↓reduceIte]; decide
                · have hbl : b ∈ G.leafNeighbors w :=
                    mem_leafNeighbors_iff.mpr ⟨hab, hleaf_of_not b hbu hbv hbw⟩
                  have hb_not_v : b ∉ G.leafNeighbors v :=
                    Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne hvw_ne) hbl
                  simp only [col, hvw_ne.symm, or_true, hbu, hbv, hbw, hb_not_v, ↓reduceIte]; decide
            intro a b hab
            by_cases ha : a = u ∨ a = v ∨ a = w
            · exact hsym a b hab ha
            · push Not at ha
              rcases hpart_leaf a ha.1 ha.2.1 ha.2.2 with h1 | h2 | h3
              · obtain ⟨hau, hleaf_a⟩ := mem_leafNeighbors_iff.mp h1
                have hbu : b = u := eq_of_adj_of_isLeaf hleaf_a hab hau.symm
                exact (hsym b a hab.symm (Or.inl hbu)).symm
              · obtain ⟨hav, hleaf_a⟩ := mem_leafNeighbors_iff.mp h2
                have hbv : b = v := eq_of_adj_of_isLeaf hleaf_a hab hav.symm
                exact (hsym b a hab.symm (Or.inr (Or.inl hbv))).symm
              · obtain ⟨haw, hleaf_a⟩ := mem_leafNeighbors_iff.mp h3
                have hbw : b = w := eq_of_adj_of_isLeaf hleaf_a hab haw.symm
                exact (hsym b a hab.symm (Or.inr (Or.inr hbw))).symm
          let c : G.Coloring (Fin 3) := Coloring.mk col fun {a b} hab ↦ hvalid a b hab
          have hv₁_ne : v₁ ≠ u ∧ v₁ ≠ v ∧ v₁ ≠ w :=
            ⟨hleaf_not_nl (mem_leafNeighbors_iff.mp hv₁).2 hu_nl,
              (G.ne_of_adj (mem_leafNeighbors_iff.mp hv₁).1).symm,
              hleaf_not_nl (mem_leafNeighbors_iff.mp hv₁).2 hw_nl⟩
          have hv₂_ne : v₂ ≠ u ∧ v₂ ≠ v ∧ v₂ ≠ w :=
            ⟨hleaf_not_nl (mem_leafNeighbors_iff.mp hv₂).2 hu_nl,
              (G.ne_of_adj (mem_leafNeighbors_iff.mp hv₂).1).symm,
              hleaf_not_nl (mem_leafNeighbors_iff.mp hv₂).2 hw_nl⟩
          have hu₁_ne : u₁ ≠ u ∧ u₁ ≠ v ∧ u₁ ≠ w :=
            ⟨(G.ne_of_adj (mem_leafNeighbors_iff.mp hu₁).1).symm,
              hleaf_not_nl (mem_leafNeighbors_iff.mp hu₁).2 hv_nl,
              hleaf_not_nl (mem_leafNeighbors_iff.mp hu₁).2 hw_nl⟩
          have hw₁_ne : w₁ ≠ u ∧ w₁ ≠ v ∧ w₁ ≠ w :=
            ⟨hleaf_not_nl (mem_leafNeighbors_iff.mp hw₁).2 hu_nl,
              hleaf_not_nl (mem_leafNeighbors_iff.mp hw₁).2 hv_nl,
              (G.ne_of_adj (mem_leafNeighbors_iff.mp hw₁).1).symm⟩
          have hu₁_not_v : u₁ ∉ G.leafNeighbors v :=
            Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne huv_ne.symm) hu₁
          have hw₁_not_v : w₁ ∉ G.leafNeighbors v :=
            Set.disjoint_right.mp (disjoint_leafNeighbors_of_ne hvw_ne) hw₁
          have hcol_v : c v₁ ≠ c v₂ := by
            change col v₁ ≠ col v₂
            simp only [col, hv₁_ne.1, hv₁_ne.2.1, hv₁_ne.2.2, hv₂_ne.1, hv₂_ne.2.1, hv₂_ne.2.2,
              hv₁, hv₂, hv₁₂, ↓reduceIte]; decide
          have hcol_u : c v ≠ c u₁ := by
            change col v ≠ col u₁
            simp only [col, hu₁_ne.1, hu₁_ne.2.1, hu₁_ne.2.2, hu₁_not_v, ↓reduceIte]; decide
          have hcol_w : c v ≠ c w₁ := by
            change col v ≠ col w₁
            simp only [col, hw₁_ne.1, hw₁_ne.2.1, hw₁_ne.2.2, hw₁_not_v, ↓reduceIte]; decide
          have hle := kSudokuNumber_three_le_card_sub_three_of_forced_triple c
            huv_ne.symm hvw_ne huw
            (mem_leafNeighbors_iff.mp hv₁).1 (mem_leafNeighbors_iff.mp hv₂).1
            hv₁_ne.1 hv₁_ne.2.2 hv₂_ne.1 hv₂_ne.2.2 hcol_v
            huv (mem_leafNeighbors_iff.mp hu₁).1 hvw_ne hu₁_ne.2.2 hcol_u
            hvw.symm (mem_leafNeighbors_iff.mp hw₁).1 hcol_w
          omega
        · have hv1 : (G.leafNeighbors v).ncard = 1 := by omega
          obtain ⟨u₀, hu₀_eq⟩ := Set.ncard_eq_one.mp hu1
          obtain ⟨v₀, hv₀_eq⟩ := Set.ncard_eq_one.mp hv1
          obtain ⟨w₀, hw₀_eq⟩ := Set.ncard_eq_one.mp hw1
          have hu₀ : u₀ ∈ G.leafNeighbors u := by rw [hu₀_eq]; exact rfl
          have hv₀ : v₀ ∈ G.leafNeighbors v := by rw [hv₀_eq]; exact rfl
          have hw₀ : w₀ ∈ G.leafNeighbors w := by rw [hw₀_eq]; exact rfl
          have hu₀_adj : G.Adj u u₀ := (mem_leafNeighbors_iff.mp hu₀).1
          have hv₀_adj : G.Adj v v₀ := (mem_leafNeighbors_iff.mp hv₀).1
          have hw₀_adj : G.Adj w w₀ := (mem_leafNeighbors_iff.mp hw₀).1
          have hu₀_leaf : G.IsLeaf u₀ := (mem_leafNeighbors_iff.mp hu₀).2
          have hv₀_leaf : G.IsLeaf v₀ := (mem_leafNeighbors_iff.mp hv₀).2
          have hw₀_leaf : G.IsLeaf w₀ := (mem_leafNeighbors_iff.mp hw₀).2
          have hu₀u : u₀ ≠ u := (G.ne_of_adj hu₀_adj).symm
          have hu₀v : u₀ ≠ v := hleaf_not_nl hu₀_leaf hv_nl
          have hu₀w : u₀ ≠ w := hleaf_not_nl hu₀_leaf hw_nl
          have hv₀u : v₀ ≠ u := hleaf_not_nl hv₀_leaf hu_nl
          have hv₀v : v₀ ≠ v := (G.ne_of_adj hv₀_adj).symm
          have hv₀w : v₀ ≠ w := hleaf_not_nl hv₀_leaf hw_nl
          have hw₀u : w₀ ≠ u := hleaf_not_nl hw₀_leaf hu_nl
          have hw₀v : w₀ ≠ v := hleaf_not_nl hw₀_leaf hv_nl
          have hw₀w : w₀ ≠ w := (G.ne_of_adj hw₀_adj).symm
          have hu₀v₀ : u₀ ≠ v₀ := fun h ↦
            Set.disjoint_iff.mp (disjoint_leafNeighbors_of_ne huv_ne) ⟨hu₀, h ▸ hv₀⟩
          have hu₀w₀ : u₀ ≠ w₀ := fun h ↦
            Set.disjoint_iff.mp (disjoint_leafNeighbors_of_ne huw) ⟨hu₀, h ▸ hw₀⟩
          have hv₀w₀ : v₀ ≠ w₀ := fun h ↦
            Set.disjoint_iff.mp (disjoint_leafNeighbors_of_ne hvw_ne) ⟨hv₀, h ▸ hw₀⟩
          exact Or.inr (Or.inr (iso_attach_pathGraph_five_center_of_spine
            hu₀u hu₀v hu₀v₀ hu₀w hu₀w₀ huv_ne hv₀u.symm huw hw₀u.symm hv₀v.symm hvw_ne
            hw₀v.symm hv₀w hv₀w₀ hw₀w.symm hu₀_adj.symm huv hvw hw₀_adj hv₀_adj
            hu₀_leaf hv₀_leaf hw₀_leaf hnot_uw (by omega)))

end ThreeNonLeafCase

end Papers.arxiv_2505_04920
