module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kalinowski, Monika Pilśniak,
   Magdalena Prorok, "Distinguishing symmetric digraphs by proper arc-colourings of type I",
   arXiv:2506.13979, https://arxiv.org/abs/2506.13979, DOI:
   https://doi.org/10.1016/j.disc.2025.114816. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2506_13979.ListFramework

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Distinguishing Type I Arc-Colourings for `K_{4, 4}` and Maximum Degree `3`

This module formalizes Figure 2 (`K_{4, 4}`) showing that the complete bipartite symmetric digraph
`(completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph` has distinguishing type I arc-chromatic index
`3`, establishes `4`-colourability when a degree-`4` root has three true twins in a connected graph
of maximum degree `4`, and proves `4`-colourability for all connected graphs of maximum degree `3`,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_13979.figureTwoK44Coloring`,
  `Papers.arxiv_2506_13979.isTypeIArcColoring_figureTwoK44Coloring`,
  `Papers.arxiv_2506_13979.isDistinguishingArcColoring_figureTwoK44Coloring`
- `Papers.arxiv_2506_13979.distTypeIArcChromaticIndex_completeBipartiteGraph_four_four`
- `Papers.arxiv_2506_13979.distTypeIArcColorable_four_of_three_twins`
- `Papers.arxiv_2506_13979.exists_distinct_freeList_assignment`
- `Papers.arxiv_2506_13979.distTypeIArcColorable_four_of_maxDegree_eq_three`
- `Papers.arxiv_2506_13979.fin4_card_valid_pairs`,
  `Papers.arxiv_2506_13979.sdiff_pair_nonempty4`,
  `Papers.arxiv_2506_13979.card_compl_prod_four`
- `Papers.arxiv_2506_13979.BFSState4`
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2506_13979

/-! ### Complete bipartite graph `K_{4, 4}` (Figure 2) -/

/-- The `3`-arc-colouring of `(completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph` from Figure 2:
the ten downward arcs `(Sum.inl i, Sum.inr j)` with `i.1 ≤ j.1` receive colour `2`, the remaining
six downward arcs `(Sum.inl i, Sum.inr j)` with `j.1 < i.1` receive colour `0`, and all sixteen
upward arcs `(Sum.inr j, Sum.inl i)` receive colour `1`. -/
def figureTwoK44Coloring
    (e : (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.arcSet) : Fin 3 :=
  match e.1 with
  | (Sum.inl i, Sum.inr j) => if i.1 ≤ j.1 then 2 else 0
  | (Sum.inr _, Sum.inl _) => 1
  | _ => 0

/-- Definitional equation for `figureTwoK44Coloring`. -/
theorem figureTwoK44Coloring_def :
    figureTwoK44Coloring = fun e ↦
      match e.1 with
      | (Sum.inl i, Sum.inr j) => if i.1 ≤ j.1 then 2 else 0
      | (Sum.inr _, Sum.inl _) => 1
      | _ => 0 := by rfl

/-- Evaluation of `figureTwoK44Coloring` on a downward arc `(Sum.inl i, Sum.inr j)`. -/
@[simp] theorem figureTwoK44Coloring_inl_inr (i j : Fin 4)
    (h : (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.Adj (Sum.inl i) (Sum.inr j)) :
    figureTwoK44Coloring ⟨(Sum.inl i, Sum.inr j), h⟩ = if i.1 ≤ j.1 then 2 else 0 := by rfl

/-- Evaluation of `figureTwoK44Coloring` on an upward arc `(Sum.inr j, Sum.inl i)`. -/
@[simp] theorem figureTwoK44Coloring_inr_inl (j i : Fin 4)
    (h : (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.Adj (Sum.inr j) (Sum.inl i)) :
    figureTwoK44Coloring ⟨(Sum.inr j, Sum.inl i), h⟩ = 1 := by rfl

/-- The Figure 2 `3`-colouring `figureTwoK44Coloring` is a proper arc-colouring of type I. -/
theorem isTypeIArcColoring_figureTwoK44Coloring :
    (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.IsTypeIArcColoring
      figureTwoK44Coloring := by
  rw [Digraph.isTypeIArcColoring_iff]
  intro u v w huv hvw
  have huv' : (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := huv
  have hvw' : (v.isLeft ∧ w.isRight) ∨ (v.isRight ∧ w.isLeft) := hvw
  cases u with
  | inl i =>
    cases v with
    | inl _ => simp at huv'
    | inr j =>
      cases w with
      | inr _ => simp at hvw'
      | inl _ =>
        change (if i.1 ≤ j.1 then (2 : Fin 3) else 0) ≠ 1
        split_ifs <;> decide
  | inr _ =>
    cases v with
    | inr _ => simp at huv'
    | inl i =>
      cases w with
      | inl _ => simp at hvw'
      | inr j' =>
        change (1 : Fin 3) ≠ if i.1 ≤ j'.1 then 2 else 0
        split_ifs <;> decide

private lemma figureTwoK44Coloring_has_out_one_iff (x : Fin 4 ⊕ Fin 4) :
    (∃ y : Fin 4 ⊕ Fin 4, ∃ hxy : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj x y,
      figureTwoK44Coloring ⟨(x, y), hxy⟩ = 1) ↔ x.isRight := by
  cases x with
  | inl i =>
    simp only [Sum.isRight_inl, Bool.false_eq_true, iff_false]
    rintro ⟨y, hxy, hc⟩
    cases y with
    | inl _ => simp [completeBipartiteGraph] at hxy
    | inr j =>
      change (if i.1 ≤ j.1 then (2 : Fin 3) else 0) = 1 at hc
      split_ifs at hc <;> exact absurd hc (by decide)
  | inr _ =>
    simp only [Sum.isRight_inr, iff_true]
    exact ⟨Sum.inl 0, by simp [completeBipartiteGraph], rfl⟩

private lemma figureTwoK44_out_two_card (i : Fin 4) :
    #(Finset.univ.filter fun j : Fin 4 ↦
      figureTwoK44Coloring ⟨(Sum.inl i, Sum.inr j), by simp [completeBipartiteGraph]⟩ = 2) =
      4 - i.1 := by
  fin_cases i <;> decide

/-- The Figure 2 `3`-colouring `figureTwoK44Coloring` is distinguishing on
`(completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph`. -/
theorem isDistinguishingArcColoring_figureTwoK44Coloring :
    (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.IsDistinguishingArcColoring
      figureTwoK44Coloring := by
  rw [Digraph.isDistinguishingArcColoring_iff_forall_fixed]
  intro v
  rw [Digraph.isFixedByArcColoring_iff]
  intro φ hφ
  rw [Digraph.arcColoringPreservedBy_iff] at hφ
  have hside : ∀ x : Fin 4 ⊕ Fin 4, (φ x).isRight ↔ x.isRight := by
    intro x
    rw [← figureTwoK44Coloring_has_out_one_iff, ← figureTwoK44Coloring_has_out_one_iff]
    refine ⟨fun ⟨y, hxy, hc⟩ ↦ ?_, fun ⟨y, hxy, hc⟩ ↦ ?_⟩
    · have h' : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj x (φ.symm y) := by
        simpa using (φ.symm.map_rel_iff.mpr hxy :
          (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (φ.symm (φ x)) (φ.symm y))
      refine ⟨φ.symm y, h', ?_⟩
      have heq : figureTwoK44Coloring ⟨(φ x, φ (φ.symm y)), φ.map_rel_iff.mpr h'⟩ =
          figureTwoK44Coloring ⟨(φ x, y), hxy⟩ :=
        congrArg figureTwoK44Coloring (Subtype.ext (Prod.ext rfl (φ.apply_symm_apply y)))
      exact (hφ h').symm.trans (heq.trans hc)
    · exact ⟨φ y, φ.map_rel_iff.mpr hxy, (hφ hxy).trans hc⟩
  have hinl_map : ∀ i : Fin 4, ∃ i' : Fin 4, φ (Sum.inl i) = Sum.inl i' := by
    intro i
    have hnr : ¬ (φ (Sum.inl i)).isRight := by simp [hside]
    rcases hx : φ (Sum.inl i) with i' | j'
    · exact ⟨i', rfl⟩
    · rw [hx] at hnr; simp at hnr
  have hinr_map : ∀ j : Fin 4, ∃ j' : Fin 4, φ (Sum.inr j) = Sum.inr j' := by
    intro j
    have hr : (φ (Sum.inr j)).isRight := by simp [hside]
    rcases hx : φ (Sum.inr j) with i' | j'
    · rw [hx] at hr; simp at hr
    · exact ⟨j', rfl⟩
  have hfix_inl : ∀ i : Fin 4, φ (Sum.inl i) = Sum.inl i := by
    intro i
    obtain ⟨i', hi'⟩ := hinl_map i
    suffices i = i' by rw [hi', this]
    let g : Fin 4 → Fin 4 := fun j ↦ (hinr_map j).choose
    have hg : ∀ j : Fin 4, φ (Sum.inr j) = Sum.inr (g j) := fun j ↦ (hinr_map j).choose_spec
    have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦
      Sum.inr.inj (φ.injective (by rw [hg j₁, hg j₂, heq]))
    have hcard_eq :
        #(Finset.univ.filter fun j : Fin 4 ↦
          figureTwoK44Coloring ⟨(Sum.inl i, Sum.inr j), by simp [completeBipartiteGraph]⟩ = 2) =
        #(Finset.univ.filter fun j' : Fin 4 ↦
          figureTwoK44Coloring ⟨(Sum.inl i', Sum.inr j'),
            by simp [completeBipartiteGraph]⟩ = 2) := by
      refine Finset.card_bij (fun j _ ↦ g j) ?_ (fun _ _ _ _ heq ↦ hg_inj heq) ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hadj : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (Sum.inl i) (Sum.inr j) := by
          simp [completeBipartiteGraph]
        have hsub : figureTwoK44Coloring ⟨(φ (Sum.inl i), φ (Sum.inr j)), φ.map_rel_iff.mpr hadj⟩ =
            figureTwoK44Coloring ⟨(Sum.inl i', Sum.inr (g j)),
              by simp [completeBipartiteGraph]⟩ :=
          congrArg figureTwoK44Coloring (Subtype.ext (Prod.ext hi' (hg j)))
        exact hsub.symm.trans ((hφ hadj).trans hj.2)
      · intro j' hj'
        obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hg_inj j'
        rw [Finset.mem_filter] at hj'
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hadj : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (Sum.inl i) (Sum.inr j) := by
          simp [completeBipartiteGraph]
        have hsub : figureTwoK44Coloring ⟨(φ (Sum.inl i), φ (Sum.inr j)), φ.map_rel_iff.mpr hadj⟩ =
            figureTwoK44Coloring ⟨(Sum.inl i', Sum.inr (g j)),
              by simp [completeBipartiteGraph]⟩ :=
          congrArg figureTwoK44Coloring (Subtype.ext (Prod.ext hi' (hg j)))
        exact (hφ hadj).symm.trans (hsub.trans hj'.2)
    rw [figureTwoK44_out_two_card i, figureTwoK44_out_two_card i'] at hcard_eq
    exact Fin.ext (by omega)
  cases v with
  | inl i => exact hfix_inl i
  | inr j =>
    obtain ⟨j', hj'⟩ := hinr_map j
    suffices j' = j by rw [hj', this]
    have hprof : ∀ i : Fin 4,
        (if i.1 ≤ j'.1 then (2 : Fin 3) else 0) = if i.1 ≤ j.1 then 2 else 0 := by
      intro i
      have hadj : (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (Sum.inl i) (Sum.inr j) := by
        simp [completeBipartiteGraph]
      have hsub : figureTwoK44Coloring ⟨(φ (Sum.inl i), φ (Sum.inr j)), φ.map_rel_iff.mpr hadj⟩ =
          figureTwoK44Coloring ⟨(Sum.inl i, Sum.inr j'), by simp [completeBipartiteGraph]⟩ :=
        congrArg figureTwoK44Coloring (Subtype.ext (Prod.ext (hfix_inl i) hj'))
      exact hsub.symm.trans (hφ hadj)
    have hm := hprof (max j j')
    clear hprof hinr_map hinl_map hfix_inl hside hj' hφ φ
    fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd hm (by decide)

private lemma not_distTypeIArcColorable_two_k44 :
    ¬ (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.DistTypeIArcColorable 2 := by
  rw [Digraph.distTypeIArcColorable_iff]
  rintro ⟨c, hc, hd⟩
  rw [Digraph.isTypeIArcColoring_iff] at hc
  rw [Digraph.isDistinguishingArcColoring_iff] at hd
  have hadj_lr : ∀ (i j : Fin 4),
      (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.Adj (Sum.inl i) (Sum.inr j) := by
    intro i j; simp [completeBipartiteGraph]
  have hadj_rl : ∀ (j i : Fin 4),
      (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.Adj (Sum.inr j) (Sum.inl i) := by
    intro j i; simp [completeBipartiteGraph]
  have fin2_eq_of_ne {a b x : Fin 2} (ha : a ≠ x) (hb : b ≠ x) : a = b := by
    fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all
  let α : Fin 2 := c ⟨(Sum.inl 0, Sum.inr 0), hadj_lr 0 0⟩
  have h_rl0 : ∀ i : Fin 4, c ⟨(Sum.inr 0, Sum.inl i), hadj_rl 0 i⟩ ≠ α :=
    fun i ↦ (hc (hadj_lr 0 0) (hadj_rl 0 i)).symm
  have h_lr_const : ∀ i j : Fin 4, c ⟨(Sum.inl i, Sum.inr j), hadj_lr i j⟩ = α := fun i j ↦
    fin2_eq_of_ne (hc (hadj_rl 0 i) (hadj_lr i j)).symm (hc (hadj_lr 0 0) (hadj_rl 0 i))
  let β : Fin 2 := c ⟨(Sum.inr 0, Sum.inl 0), hadj_rl 0 0⟩
  have hβ_ne : β ≠ α := h_rl0 0
  have h_rl_const : ∀ j i : Fin 4, c ⟨(Sum.inr j, Sum.inl i), hadj_rl j i⟩ = β := fun j i ↦
    fin2_eq_of_ne (by rw [← h_lr_const 0 j]; exact (hc (hadj_lr 0 j) (hadj_rl j i)).symm) hβ_ne
  let ψ := completeBipartiteGraphCongr (Equiv.swap (0 : Fin 4) 1) (Equiv.refl (Fin 4))
  let φ : (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.Iso
      (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph :=
    { toEquiv := ψ.toEquiv, map_rel_iff' := ψ.map_rel_iff' }
  have hpres : (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.ArcColoringPreservedBy c φ := by
    rw [Digraph.arcColoringPreservedBy_iff]
    intro u v huv
    have huv' : (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := huv
    cases u with
    | inl i =>
      cases v with
      | inl _ => simp at huv'
      | inr j => exact (h_lr_const (Equiv.swap 0 1 i) j).trans (h_lr_const i j).symm
    | inr j =>
      cases v with
      | inr _ => simp at huv'
      | inl i => exact (h_rl_const j (Equiv.swap 0 1 i)).trans (h_rl_const j i).symm
  have hid := congrArg (fun f : (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.Iso _ ↦
    f (Sum.inl 0)) (hd φ hpres)
  simp [φ, ψ, completeBipartiteGraphCongr] at hid

/-- The distinguishing type I arc-chromatic index of the complete bipartite symmetric digraph
`(completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph` is `3`. -/
theorem distTypeIArcChromaticIndex_completeBipartiteGraph_four_four :
    (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.distTypeIArcChromaticIndex = 3 := by
  have hconn : (completeBipartiteGraph (Fin 4) (Fin 4)).Connected :=
    connected_completeBipartiteGraph
  rw [Digraph.distTypeIArcChromaticIndex_eq_iff hconn.exists_distTypeIArcColorable_toDigraph]
  refine ⟨Digraph.distTypeIArcColorable_iff.mpr ⟨figureTwoK44Coloring,
    isTypeIArcColoring_figureTwoK44Coloring,
    isDistinguishingArcColoring_figureTwoK44Coloring⟩, fun m hm hm_col ↦ ?_⟩
  exact not_distTypeIArcColorable_two_k44 (hm_col.mono (by omega))

private lemma walk_step_out {V : Type*} {G : SimpleGraph V} {S : Finset V} :
    ∀ {x z : V} (_ : G.Walk x z), x ∈ S → z ∉ S → ∃ a ∈ S, ∃ b ∉ S, G.Adj a b
  | _, _, .nil, hx, hz => absurd hx hz
  | x, _, .cons (v := y) hxy q, hx, hz => by
    by_cases hy : y ∈ S
    · exact walk_step_out q hy hz
    · exact ⟨x, hx, y, hy, hxy⟩

/-- If a connected graph `G` of maximum degree `4` contains a vertex `w` of degree `4` with three
true twins, then `G` is isomorphic to `completeBipartiteGraph (Fin 4) (Fin 4)` and therefore its
associated symmetric digraph is `4`-colourable by a distinguishing proper type I arc-colouring. -/
theorem distTypeIArcColorable_four_of_three_twins {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree = 4)
    {w : V} (hw : G.degree w = 4)
    (hT3 : #(Finset.univ.filter (fun u ↦ u ≠ w ∧ G.neighborFinset u = G.neighborFinset w)) = 3) :
    G.toDigraph.DistTypeIArcColorable 4 := by
  let T := Finset.univ.filter (fun u ↦ u ≠ w ∧ G.neighborFinset u = G.neighborFinset w)
  let Left := insert w T
  let Right := G.neighborFinset w
  have hw_notT : w ∉ T := by simp [T]
  have hcardL : #Left = 4 := by rw [Finset.card_insert_of_notMem hw_notT, hT3]
  have hcardR : #Right = 4 := by rw [G.card_neighborFinset_eq_degree, hw]
  have hdisj : Disjoint Left Right := by
    rw [Finset.disjoint_left]
    intro u huL huR
    rcases Finset.mem_insert.mp huL with rfl | huT
    · exact G.notMem_neighborFinset_self _ huR
    · exact G.notMem_neighborFinset_self u ((Finset.mem_filter.mp huT).2.2.symm ▸ huR)
  have hnbr_L : ∀ u ∈ Left, G.neighborFinset u = Right := by
    intro u huL
    rcases Finset.mem_insert.mp huL with rfl | huT
    · rfl
    · exact (Finset.mem_filter.mp huT).2.2
  have hnbr_R : ∀ x ∈ Right, G.neighborFinset x = Left := by
    intro x hxR
    have hsub : Left ⊆ G.neighborFinset x := fun u huL ↦
      (G.mem_neighborFinset x u).mpr ((G.mem_neighborFinset u x).mp (hnbr_L u huL ▸ hxR)).symm
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [G.card_neighborFinset_eq_degree, hcardL]
    exact (G.degree_le_maxDegree x).trans hΔ.le
  have huniv : Left ∪ Right = Finset.univ := by
    refine Finset.eq_univ_of_forall fun z ↦ ?_
    by_contra hz
    obtain ⟨p⟩ := hG w z
    have hwLR : w ∈ Left ∪ Right := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    obtain ⟨a, haLR, b, hbLR, hab⟩ := walk_step_out p hwLR hz
    rcases Finset.mem_union.mp haLR with haL | haR
    · exact hbLR (Finset.mem_union_right _ (hnbr_L a haL ▸ (G.mem_neighborFinset a b).mpr hab))
    · exact hbLR (Finset.mem_union_left _ (hnbr_R a haR ▸ (G.mem_neighborFinset a b).mpr hab))
  have memR_of_notL : ∀ v : V, v ∉ Left → v ∈ Right := fun v hv ↦
    (Finset.mem_union.mp (huniv ▸ Finset.mem_univ v)).resolve_left hv
  let eL : Left ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hcardL)
  let eR : Right ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hcardR)
  let toK : V → Fin 4 ⊕ Fin 4 := fun v ↦
    if hv : v ∈ Left then Sum.inl (eL ⟨v, hv⟩) else Sum.inr (eR ⟨v, memR_of_notL v hv⟩)
  let invK : Fin 4 ⊕ Fin 4 → V := Sum.elim (fun i ↦ (eL.symm i).1) (fun j ↦ (eR.symm j).1)
  have hleft_inv : Function.LeftInverse invK toK := fun v ↦ by
    by_cases hv : v ∈ Left <;> simp [toK, invK, hv]
  have hright_inv : Function.RightInverse invK toK := fun s ↦ by
    cases s with
    | inl i => simp [toK, invK, (eL.symm i).2]
    | inr j => simp [toK, invK, Finset.disjoint_right.mp hdisj (eR.symm j).2]
  let ψ : G.toDigraph.Iso (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph :=
    { toEquiv := ⟨toK, invK, hleft_inv, hright_inv⟩
      map_rel_iff' := by
        intro u v
        change (completeBipartiteGraph (Fin 4) (Fin 4)).Adj (toK u) (toK v) ↔ G.Adj u v
        by_cases hu : u ∈ Left <;> by_cases hv : v ∈ Left
        · simpa [toK, hu, hv, completeBipartiteGraph] using fun hadj ↦
            Finset.disjoint_left.mp hdisj hv (hnbr_L u hu ▸ (G.mem_neighborFinset u v).mpr hadj)
        · simpa [toK, hu, hv, completeBipartiteGraph] using
            (G.mem_neighborFinset u v).mp (hnbr_L u hu ▸ memR_of_notL v hv)
        · simpa [toK, hu, hv, completeBipartiteGraph] using
            (G.mem_neighborFinset u v).mp (hnbr_R u (memR_of_notL u hu) ▸ hv)
        · simpa [toK, hu, hv, completeBipartiteGraph] using fun hadj ↦
            hv (hnbr_R u (memR_of_notL u hu) ▸ (G.mem_neighborFinset u v).mpr hadj) }
  have hk44 : (completeBipartiteGraph (Fin 4) (Fin 4)).toDigraph.DistTypeIArcColorable 3 := by
    have hconn : (completeBipartiteGraph (Fin 4) (Fin 4)).Connected :=
      connected_completeBipartiteGraph
    rw [← Digraph.distTypeIArcChromaticIndex_le_iff hconn.exists_distTypeIArcColorable_toDigraph,
      distTypeIArcChromaticIndex_completeBipartiteGraph_four_four]
  exact ψ.distTypeIArcColorable_iff.mpr (hk44.mono (by omega))

/-! ### Finite `Fin 4` list combinatorics and the `Δ = 3` case -/

/-- For `Δ ∈ {3, 4}`, `⌈2 * √Δ⌉₊ = 4`. -/
theorem ceil_two_sqrt_eq_four {Δ : ℕ} (hΔ3 : 3 ≤ Δ) (hΔ4 : Δ ≤ 4) :
    ⌈2 * Real.sqrt Δ⌉₊ = 4 := by
  rw [ceil_two_sqrt_eq_iff (by omega)]
  omega

/-- Explicit `2`-element form of the canonical root list `rootList 4 = {2, 3}`. -/
theorem rootList_four_eq : rootList 4 = {2, 3} := by
  rw [rootList_def]
  decide

/-- The five `2`-element colour lists of `Fin 4` distinct from `rootList 4`. -/
def nonRootLists4 : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Fin 4)).powersetCard 2 \ {rootList 4}

theorem nonRootLists4_def :
    nonRootLists4 = (Finset.univ : Finset (Fin 4)).powersetCard 2 \ {rootList 4} := by rfl

@[simp] theorem mem_nonRootLists4_iff {L : Finset (Fin 4)} :
    L ∈ nonRootLists4 ↔ #L = 2 ∧ L ≠ rootList 4 := by
  simp [nonRootLists4, Finset.mem_powersetCard]

theorem card_nonRootLists4 : #nonRootLists4 = 5 := by
  rw [nonRootLists4_def, rootList_four_eq]
  decide

private lemma dite_eq_left {P : Prop} [Decidable P] {α : Sort*} {t : P → α} {e : ¬ P → α}
    (h : P) : dite P t e = t h := by
  split
  · rfl
  · contradiction

private lemma sdiff_singleton_inj_on_noncompl :
    ∀ M ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
    ∀ L₁ ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
    ∀ L₂ ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      L₁ ≠ M → L₂ ≠ M → L₁ ≠ Finset.univ \ M → L₂ ≠ Finset.univ \ M →
      ∀ p : Fin 4 × Fin 4,
        p.1 ∈ L₁ \ M → p.2 ∈ M \ L₁ → p.1 ∈ L₂ \ M → p.2 ∈ M \ L₂ → L₁ = L₂ := by
  decide

private lemma sdiff_pair_nonempty_of_ne :
    ∀ M ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
    ∀ L ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      L ≠ M → ((L \ M) ×ˢ (M \ L)).Nonempty := by
  decide

private lemma card_compl_product_eq_four :
    ∀ M ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      #((Finset.univ \ M) ×ˢ M) = 4 := by
  decide

/-- Pure `Fin 4` free-list assignment lemma: whenever `#A ≤ 3` and at least `#A` lists in
`nonRootLists4` lie outside `NL.image L`, `A` admits pairwise distinct lists in
`nonRootLists4 \ NL.image L` together with valid `(*)` arc colours to `NL` whose opposite pairs at
`v ∈ NL` are pairwise distinct. -/
theorem exists_distinct_freeList_assignment {V : Type*}
    {A NL : Finset V} {v : V} (hv : v ∈ NL) {L : V → Finset (Fin 4)}
    (hLz_pow : ∀ z ∈ NL, L z ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2)
    (hA3 : #A ≤ 3) (hfree : #A ≤ #(nonRootLists4 \ NL.image L)) :
    ∃ (L_A : V → Finset (Fin 4)) (c_out c_in : V → V → Fin 4),
      (∀ u ∈ A, #(L_A u) = 2) ∧
      (∀ u ∈ A, L_A u ≠ rootList 4) ∧
      (∀ u₁ ∈ A, ∀ u₂ ∈ A, L_A u₁ = L_A u₂ → u₁ = u₂) ∧
      (∀ z ∈ NL, ∀ u ∈ A, c_out z u ∈ L_A u \ L z) ∧
      (∀ z ∈ NL, ∀ u ∈ A, c_in u z ∈ L z \ L_A u) ∧
      (∀ u₁ ∈ A, ∀ u₂ ∈ A, c_out v u₁ = c_out v u₂ → c_in u₁ v = c_in u₂ v → u₁ = u₂) := by
  classical
  let F := nonRootLists4 \ NL.image L
  let emb := (finsetInjOfCardLe hfree).1
  have hemb_inj : Function.Injective emb := (finsetInjOfCardLe hfree).2
  let L_A : V → Finset (Fin 4) := fun u ↦ if hu : u ∈ A then (emb ⟨u, hu⟩).1 else ∅
  have hLA_eq : ∀ u (hu : u ∈ A), L_A u = (emb ⟨u, hu⟩).1 := fun u hu ↦ dite_eq_left hu
  have hLA_mem_F : ∀ u ∈ A, L_A u ∈ F := fun u hu ↦ by rw [hLA_eq u hu]; exact (emb ⟨u, hu⟩).2
  have hLA_nonRoot : ∀ u ∈ A, L_A u ∈ nonRootLists4 :=
    fun u hu ↦ (Finset.mem_sdiff.mp (hLA_mem_F u hu)).1
  have hLA_card : ∀ u ∈ A, #(L_A u) = 2 :=
    fun u hu ↦ (mem_nonRootLists4_iff.mp (hLA_nonRoot u hu)).1
  have hLA_pow : ∀ u ∈ A, L_A u ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    fun u hu ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hLA_card u hu⟩
  have hLA_ne_root : ∀ u ∈ A, L_A u ≠ rootList 4 :=
    fun u hu ↦ (mem_nonRootLists4_iff.mp (hLA_nonRoot u hu)).2
  have hLA_inj : ∀ u₁ ∈ A, ∀ u₂ ∈ A, L_A u₁ = L_A u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [hLA_eq u₁ hu₁, hLA_eq u₂ hu₂] at heq
    exact congrArg Subtype.val (hemb_inj (Subtype.ext heq))
  have hLA_ne_Lz : ∀ z ∈ NL, ∀ u ∈ A, L_A u ≠ L z := fun z hz u hu heq ↦
    (Finset.mem_sdiff.mp (hLA_mem_F u hu)).2 (heq ▸ Finset.mem_image_of_mem L hz)
  let Mv := L v
  have hMv_pow : Mv ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 := hLz_pow v hv
  let basePair : V → Fin 4 × Fin 4 := fun u ↦
    if hu : u ∈ A then
      (sdiff_pair_nonempty_of_ne Mv hMv_pow (L_A u) (hLA_pow u hu)
        (hLA_ne_Lz v hv u hu)).choose
    else (0, 0)
  have hbase_mem : ∀ u ∈ A, basePair u ∈ (L_A u \ Mv) ×ˢ (Mv \ L_A u) := by
    intro u hu
    have heq : basePair u = (sdiff_pair_nonempty_of_ne Mv hMv_pow (L_A u) (hLA_pow u hu)
        (hLA_ne_Lz v hv u hu)).choose := dite_eq_left hu
    exact heq ▸ (sdiff_pair_nonempty_of_ne Mv hMv_pow (L_A u) (hLA_pow u hu)
      (hLA_ne_Lz v hv u hu)).choose_spec
  let nonComplA := A.filter (fun u ↦ L_A u ≠ Finset.univ \ Mv)
  let usedPairs := nonComplA.image basePair
  have hcompl_free : ∀ u₀ ∈ A, L_A u₀ = Finset.univ \ Mv →
      (((Finset.univ \ Mv) ×ˢ Mv) \ usedPairs).Nonempty := by
    intro u₀ hu₀ hLu₀
    have hu₀_not : u₀ ∉ nonComplA := by simp [nonComplA, hLu₀]
    have hcard_nc : #nonComplA ≤ 2 := by
      have hsub : insert u₀ nonComplA ⊆ A :=
        Finset.insert_subset hu₀ (Finset.filter_subset _ _)
      have hle := (Finset.card_le_card hsub).trans hA3
      rw [Finset.card_insert_of_notMem hu₀_not] at hle
      omega
    have hcard_used : #usedPairs ≤ 2 := Finset.card_image_le.trans hcard_nc
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [card_compl_product_eq_four Mv hMv_pow] at hle
    omega
  let pairAtV : V → Fin 4 × Fin 4 := fun u ↦
    if hu : u ∈ A then
      if hcompl : L_A u = Finset.univ \ Mv then (hcompl_free u hu hcompl).choose else basePair u
    else (0, 0)
  have hpairV_mem : ∀ u ∈ A, pairAtV u ∈ (L_A u \ Mv) ×ˢ (Mv \ L_A u) := by
    intro u hu
    by_cases hcompl : L_A u = Finset.univ \ Mv
    · have heq : pairAtV u = (hcompl_free u hu hcompl).choose := by simp [pairAtV, hu, hcompl]
      have hspec := (Finset.mem_sdiff.mp (hcompl_free u hu hcompl).choose_spec).1
      rw [heq, hcompl]
      have hs1 : (Finset.univ \ Mv) \ Mv = Finset.univ \ Mv := by ext x; simp
      have hs2 : Mv \ (Finset.univ \ Mv) = Mv := by ext x; simp
      rwa [hs1, hs2]
    · have heq : pairAtV u = basePair u := by simp [pairAtV, hu, hcompl]
      exact heq ▸ hbase_mem u hu
  have hpairV_inj : ∀ u₁ ∈ A, ∀ u₂ ∈ A, pairAtV u₁ = pairAtV u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_cases hc₁ : L_A u₁ = Finset.univ \ Mv <;> by_cases hc₂ : L_A u₂ = Finset.univ \ Mv
    · exact hLA_inj u₁ hu₁ u₂ hu₂ (hc₁.trans hc₂.symm)
    · exfalso
      have hp₁ : pairAtV u₁ ∈ ((Finset.univ \ Mv) ×ˢ Mv) \ usedPairs := by
        have h1 : pairAtV u₁ = (hcompl_free u₁ hu₁ hc₁).choose := by simp [pairAtV, hu₁, hc₁]
        exact h1 ▸ (hcompl_free u₁ hu₁ hc₁).choose_spec
      have hp₂ : pairAtV u₂ ∈ usedPairs := by
        have h2 : pairAtV u₂ = basePair u₂ := by simp [pairAtV, hu₂, hc₂]
        exact h2 ▸ Finset.mem_image_of_mem basePair (Finset.mem_filter.mpr ⟨hu₂, hc₂⟩)
      exact (Finset.mem_sdiff.mp hp₁).2 (heq ▸ hp₂)
    · exfalso
      have hp₂ : pairAtV u₂ ∈ ((Finset.univ \ Mv) ×ˢ Mv) \ usedPairs := by
        have h2 : pairAtV u₂ = (hcompl_free u₂ hu₂ hc₂).choose := by simp [pairAtV, hu₂, hc₂]
        exact h2 ▸ (hcompl_free u₂ hu₂ hc₂).choose_spec
      have hp₁ : pairAtV u₁ ∈ usedPairs := by
        have h1 : pairAtV u₁ = basePair u₁ := by simp [pairAtV, hu₁, hc₁]
        exact h1 ▸ Finset.mem_image_of_mem basePair (Finset.mem_filter.mpr ⟨hu₁, hc₁⟩)
      exact (Finset.mem_sdiff.mp hp₂).2 (heq.symm ▸ hp₁)
    · have h1 : pairAtV u₁ = basePair u₁ := by simp [pairAtV, hu₁, hc₁]
      have h2 : pairAtV u₂ = basePair u₂ := by simp [pairAtV, hu₂, hc₂]
      have hm₁ := Finset.mem_product.mp (hbase_mem u₁ hu₁)
      have hm₂ := Finset.mem_product.mp (hbase_mem u₂ hu₂)
      have hb_eq : basePair u₁ = basePair u₂ := h1.symm.trans (heq.trans h2)
      exact hLA_inj u₁ hu₁ u₂ hu₂ (sdiff_singleton_inj_on_noncompl Mv hMv_pow
        (L_A u₁) (hLA_pow u₁ hu₁) (L_A u₂) (hLA_pow u₂ hu₂)
        (hLA_ne_Lz v hv u₁ hu₁) (hLA_ne_Lz v hv u₂ hu₂) hc₁ hc₂
        (basePair u₁) hm₁.1 hm₁.2 (hb_eq ▸ hm₂.1) (hb_eq ▸ hm₂.2))
  let otherPair : V → V → Fin 4 × Fin 4 := fun z u ↦
    if hz : z ∈ NL then
      if hu : u ∈ A then
        (sdiff_pair_nonempty_of_ne (L z) (hLz_pow z hz) (L_A u) (hLA_pow u hu)
          (hLA_ne_Lz z hz u hu)).choose
      else (0, 0)
    else (0, 0)
  let c_out : V → V → Fin 4 := fun z u ↦ if z = v then (pairAtV u).1 else (otherPair z u).1
  let c_in : V → V → Fin 4 := fun u z ↦ if z = v then (pairAtV u).2 else (otherPair z u).2
  refine ⟨L_A, c_out, c_in, hLA_card, hLA_ne_root, hLA_inj, ?_, ?_, ?_⟩
  · intro z hz u hu
    by_cases hzv : z = v
    · subst hzv; simpa [c_out] using (Finset.mem_product.mp (hpairV_mem u hu)).1
    · have ho : otherPair z u =
          (sdiff_pair_nonempty_of_ne (L z) (hLz_pow z hz) (L_A u) (hLA_pow u hu)
            (hLA_ne_Lz z hz u hu)).choose := by simp [otherPair, hz, hu]
      have hspec := (sdiff_pair_nonempty_of_ne (L z) (hLz_pow z hz) (L_A u) (hLA_pow u hu)
        (hLA_ne_Lz z hz u hu)).choose_spec
      simp only [c_out, hzv, ↓reduceIte, ho]
      exact (Finset.mem_product.mp hspec).1
  · intro z hz u hu
    by_cases hzv : z = v
    · subst hzv; simpa [c_in] using (Finset.mem_product.mp (hpairV_mem u hu)).2
    · have ho : otherPair z u =
          (sdiff_pair_nonempty_of_ne (L z) (hLz_pow z hz) (L_A u) (hLA_pow u hu)
            (hLA_ne_Lz z hz u hu)).choose := by simp [otherPair, hz, hu]
      have hspec := (sdiff_pair_nonempty_of_ne (L z) (hLz_pow z hz) (L_A u) (hLA_pow u hu)
        (hLA_ne_Lz z hz u hu)).choose_spec
      simp only [c_in, hzv, ↓reduceIte, ho]
      exact (Finset.mem_product.mp hspec).2
  · intro u₁ hu₁ u₂ hu₂ ho hi
    simp only [c_out, c_in, ↓reduceIte] at ho hi
    exact hpairV_inj u₁ hu₁ u₂ hu₂ (Prod.ext ho hi)

private lemma image_NL_subset_nonRootLists4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState G 4 w) (slice : BFSStageSlice G w st.S) :
    slice.NL.image st.L ⊆ nonRootLists4 := by
  intro M hM
  obtain ⟨z, hzNL, rfl⟩ := Finset.mem_image.mp hM
  have hzS : z ∈ st.S := slice.NL_subset_S hzNL
  have hzw : z ≠ w := fun h ↦ slice.w_notMem_NL (h ▸ hzNL)
  obtain ⟨u₀, hu₀A⟩ := slice.A_nonempty
  have hu₀_notS : u₀ ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S hu₀A
  have hzu₀ : u₀ ∈ G.neighborFinset z := by
    have hz_in : z ∈ G.neighborFinset u₀ ∩ st.S :=
      (slice.neighbors_inter_S_eq u₀ hu₀A).symm ▸ hzNL
    exact (G.mem_neighborFinset z u₀).mpr
      ((G.mem_neighborFinset u₀ z).mp (Finset.mem_inter.mp hz_in).1).symm
  have hne_root : st.L z ≠ rootList 4 := fun hroot ↦
    hu₀_notS ((st.root_unique z hzS hzw hroot).1 hzu₀)
  exact mem_nonRootLists4_iff.mpr ⟨st.card_L z hzS, hne_root⟩

/-- Every nonempty finite simple graph contains a vertex of maximum degree. -/
theorem exists_vertex_degree_eq_maxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ w : V, G.degree w = G.maxDegree := by
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ (fun v ↦ G.degree v)
    Finset.univ_nonempty
  refine ⟨w, le_antisymm (G.degree_le_maxDegree w) ?_⟩
  exact G.maxDegree_le_of_forall_degree_le _ fun v ↦ hw v (Finset.mem_univ v)

/-- Every connected symmetric digraph of maximum degree `3` admits a distinguishing proper arc-
colouring of type I with `4` colours. -/
theorem distTypeIArcColorable_four_of_maxDegree_eq_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree = 3) :
    G.toDigraph.DistTypeIArcColorable 4 := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨w, hw⟩ := exists_vertex_degree_eq_maxDegree G
  let st₀ : BFSState G 4 w :=
    BFSState.init G hw (by omega) (by omega) (by omega)
  refine BFSState.distTypeIArcColorable_of_step st₀ fun st hS ↦ ?_
  let slice := st.nextSlice hG hS
  have hA2 : #slice.A ≤ 2 := by have := slice.card_A_le; omega
  obtain ⟨u₀, hu₀A⟩ := slice.A_nonempty
  have hNL3 : #slice.NL ≤ 3 := by
    have h1 := slice.card_NL_add_card_inter_A_le u₀ hu₀A
    have h2 := G.degree_le_maxDegree u₀
    omega
  have hsub := image_NL_subset_nonRootLists4 st slice
  have hcard_free : 2 ≤ #(nonRootLists4 \ slice.NL.image st.L) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_nonRootLists4]
    have himg : #(slice.NL.image st.L) ≤ 3 := Finset.card_image_le.trans hNL3
    omega
  have hLz_pow : ∀ z ∈ slice.NL, st.L z ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    fun z hz ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, st.card_L z (slice.NL_subset_S hz)⟩
  obtain ⟨L_A, c_out, c_in, hcard_A, hne_root, hLA_inj, hc_out, hc_in, hfixV⟩ :=
    exists_distinct_freeList_assignment slice.v_mem_NL hLz_pow (by omega) (hA2.trans hcard_free)
  let st' := st.extendSimple slice (by omega) L_A c_out c_in hcard_A hne_root hc_out hc_in
    (fun u₁ hu₁ u₂ hu₂ hadj heq ↦ hadj.ne (hLA_inj u₁ hu₁ u₂ hu₂ heq))
    (fun u₁ hu₁ u₂ hu₂ hprof ↦
      hfixV u₁ hu₁ u₂ hu₂ (hprof slice.v slice.v_mem_NL).1 (hprof slice.v slice.v_mem_NL).2)
  refine ⟨st', ?_⟩
  change #st.S < #(st.extendSimple slice _ _ _ _ _ _ _ _ _ _).S
  rw [st.extendSimple_S]
  exact st.lt_card_extend_S slice

/-! ### Reusable `Fin 4` recolouring, matching, and BFS slice helpers -/

/-- Classification of subsets `S_lists ⊆ nonRootLists4` of size `3` or `4` having no complement in
`nonRootLists4 \ S_lists`. -/
theorem fin4_classify_no_free_compl :
    ∀ S_lists ∈ nonRootLists4.powerset,
      3 ≤ #S_lists → #S_lists ≤ 4 →
      (∀ M ∈ S_lists, Finset.univ \ M ∉ nonRootLists4 \ S_lists) →
      (#S_lists = 4 ∧ ({0, 1} : Finset (Fin 4)) ∉ S_lists ∧
        ∀ M ∈ S_lists, Finset.univ \ M ∈ S_lists) ∨
      (#S_lists = 3 ∧
        ∃ M ∈ S_lists, M ≠ ({0, 1} : Finset (Fin 4)) ∧
          Finset.univ \ M ∈ S_lists ∧ S_lists = {{0, 1}, M, Finset.univ \ M}) := by
  rw [nonRootLists4_def, rootList_four_eq]
  decide

/-- For any `Lv₁ ∈ nonRootLists4` with `Lv₁ ≠ {0, 1}` and valid pair
`p ∈ (Lv₁ \ Lx) ×ˢ (Lx \ Lv₁)`, there is a second `2`-element list `L_alt ≠ Lv₁` compatible with
`p`; moreover `L_alt = rootList 4` implies `Lx ≠ rootList 4`. -/
theorem fin4_alt_list_of_pair :
    ∀ Lv₁ ∈ nonRootLists4, ∀ Lx ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
    ∀ p ∈ (Lv₁ \ Lx) ×ˢ (Lx \ Lv₁),
      Lv₁ ≠ ({0, 1} : Finset (Fin 4)) →
      ∃ L_alt ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        L_alt ≠ Lv₁ ∧ p.1 ∈ L_alt \ Lx ∧ p.2 ∈ Lx \ L_alt ∧
        (L_alt = rootList 4 → Lx ≠ rootList 4) := by
  rw [nonRootLists4_def, rootList_four_eq]
  decide

/-- Single-parent recolouring lemma on `Fin 4`: when both `Lv₁` and `rootList 4` are compatible
with `p₀` at `Lx ∈ nonRootLists4`, any pair `p₁ ∈ (univ \ Lx) ×ˢ Lx` distinct from `p₀` admits a
compatible list `L_new ∈ nonRootLists4` distinct from `Lv₁`. -/
theorem fin4_recolor_one_parent :
    ∀ Lv₁ ∈ nonRootLists4, ∀ Lx ∈ nonRootLists4,
      ∀ p₀ ∈ (Finset.univ \ Lx) ×ˢ Lx, ∀ p₁ ∈ (Finset.univ \ Lx) ×ˢ Lx,
        p₀ ≠ p₁ →
        p₀.1 ∈ Lv₁ → p₀.2 ∉ Lv₁ →
        p₀.1 ∈ rootList 4 → p₀.2 ∉ rootList 4 →
        ∃ L_new ∈ nonRootLists4, L_new ≠ Lv₁ ∧ p₁.1 ∈ L_new \ Lx ∧ p₁.2 ∈ Lx \ L_new := by
  rw [nonRootLists4_def, rootList_four_eq]
  decide

private lemma fin4_three_le_card_two_pair_lists :
    ∀ Lx ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
    ∀ p₁ ∈ (Finset.univ \ Lx) ×ˢ Lx, ∀ p₂ ∈ (Finset.univ \ Lx) ×ˢ Lx,
      p₁ ≠ p₂ →
      3 ≤ #(((Finset.univ : Finset (Fin 4)).powersetCard 2).filter
        fun L ↦ (p₁.1 ∈ L \ Lx ∧ p₁.2 ∈ Lx \ L) ∨ (p₂.1 ∈ L \ Lx ∧ p₂.2 ∈ Lx \ L)) := by
  decide

/-- Two-parent recolouring lemma on `Fin 4`: for any two distinct pairs `p₁ ≠ p₂` in
`(univ \ Lx) ×ˢ Lx`, at least one of `p₁, p₂` admits a compatible `2`-element list `L_new`
avoiding any two forbidden lists `Lv₁` and `Lq`. -/
theorem fin4_recolor_two_parents
    {Lv₁ Lx Lq : Finset (Fin 4)}
    (hLx : Lx ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2)
    {p₁ p₂ : Fin 4 × Fin 4} (hp₁ : p₁ ∈ (Finset.univ \ Lx) ×ˢ Lx)
    (hp₂ : p₂ ∈ (Finset.univ \ Lx) ×ˢ Lx) (hne : p₁ ≠ p₂) :
    (∃ L_new ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      L_new ≠ Lv₁ ∧ L_new ≠ Lq ∧ p₁.1 ∈ L_new \ Lx ∧ p₁.2 ∈ Lx \ L_new) ∨
    (∃ L_new ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      L_new ≠ Lv₁ ∧ L_new ≠ Lq ∧ p₂.1 ∈ L_new \ Lx ∧ p₂.2 ∈ Lx \ L_new) := by
  let U := ((Finset.univ : Finset (Fin 4)).powersetCard 2).filter
    fun L ↦ (p₁.1 ∈ L \ Lx ∧ p₁.2 ∈ Lx \ L) ∨ (p₂.1 ∈ L \ Lx ∧ p₂.2 ∈ Lx \ L)
  have hU3 : 3 ≤ #U := fin4_three_le_card_two_pair_lists Lx hLx p₁ hp₁ p₂ hp₂ hne
  have hne_sdiff : (U \ {Lv₁, Lq}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hpair : #({Lv₁, Lq} : Finset (Finset (Fin 4))) ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨L_new, hmem⟩ := hne_sdiff
  have hU_mem := Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1
  have hnot := (Finset.mem_sdiff.mp hmem).2
  have hne1 : L_new ≠ Lv₁ := fun h ↦ hnot (by simp [h])
  have hne2 : L_new ≠ Lq := fun h ↦ hnot (by simp [h])
  rcases hU_mem.2 with h1 | h2
  · exact Or.inl ⟨L_new, hU_mem.1, hne1, hne2, h1.1, h1.2⟩
  · exact Or.inr ⟨L_new, hU_mem.1, hne1, hne2, h2.1, h2.2⟩

private lemma fin4_card_four_pair_lists :
    ∀ Lx ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
    ∀ p₁ ∈ (Finset.univ \ Lx) ×ˢ Lx, ∀ p₂ ∈ (Finset.univ \ Lx) ×ˢ Lx,
    ∀ p₃ ∈ (Finset.univ \ Lx) ×ˢ Lx,
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      4 ≤ #(((Finset.univ : Finset (Fin 4)).powersetCard 2).filter
        fun L ↦ (p₁.1 ∈ L \ Lx ∧ p₁.2 ∈ Lx \ L) ∨ (p₂.1 ∈ L \ Lx ∧ p₂.2 ∈ Lx \ L) ∨
          (p₃.1 ∈ L \ Lx ∧ p₃.2 ∈ Lx \ L)) := by
  decide

/-- Given three distinct pairs `p₁, p₂, p₃` in `(univ \ Lx) ×ˢ Lx`, at least one admits a
compatible `2`-element list `L_new` avoiding any three forbidden lists `Lv₁, Lq, Lr`. -/
theorem fin4_recolor_three_pairs_avoid_three
    {Lv₁ Lx Lq Lr : Finset (Fin 4)}
    (hLx : Lx ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2)
    {p₁ p₂ p₃ : Fin 4 × Fin 4}
    (hp₁ : p₁ ∈ (Finset.univ \ Lx) ×ˢ Lx) (hp₂ : p₂ ∈ (Finset.univ \ Lx) ×ˢ Lx)
    (hp₃ : p₃ ∈ (Finset.univ \ Lx) ×ˢ Lx) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (∃ L_new ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      L_new ≠ Lv₁ ∧ L_new ≠ Lq ∧ L_new ≠ Lr ∧ p₁.1 ∈ L_new \ Lx ∧ p₁.2 ∈ Lx \ L_new) ∨
    (∃ L_new ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      L_new ≠ Lv₁ ∧ L_new ≠ Lq ∧ L_new ≠ Lr ∧ p₂.1 ∈ L_new \ Lx ∧ p₂.2 ∈ Lx \ L_new) ∨
    (∃ L_new ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      L_new ≠ Lv₁ ∧ L_new ≠ Lq ∧ L_new ≠ Lr ∧ p₃.1 ∈ L_new \ Lx ∧ p₃.2 ∈ Lx \ L_new) := by
  let U := ((Finset.univ : Finset (Fin 4)).powersetCard 2).filter
    fun L ↦ (p₁.1 ∈ L \ Lx ∧ p₁.2 ∈ Lx \ L) ∨ (p₂.1 ∈ L \ Lx ∧ p₂.2 ∈ Lx \ L) ∨
      (p₃.1 ∈ L \ Lx ∧ p₃.2 ∈ Lx \ L)
  have hU4 : 4 ≤ #U := fin4_card_four_pair_lists Lx hLx p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23
  have hne_sdiff : (U \ {Lv₁, Lq, Lr}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have h3 : #({Lv₁, Lq, Lr} : Finset (Finset (Fin 4))) ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    omega
  obtain ⟨L_new, hmem⟩ := hne_sdiff
  have hU_mem := Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1
  have hnot := (Finset.mem_sdiff.mp hmem).2
  have hne1 : L_new ≠ Lv₁ := fun h ↦ hnot (by simp [h])
  have hne2 : L_new ≠ Lq := fun h ↦ hnot (by simp [h])
  have hne3 : L_new ≠ Lr := fun h ↦ hnot (by simp [h])
  rcases hU_mem.2 with h1 | h2 | h3
  · exact Or.inl ⟨L_new, hU_mem.1, hne1, hne2, hne3, h1.1, h1.2⟩
  · exact Or.inr (Or.inl ⟨L_new, hU_mem.1, hne1, hne2, hne3, h2.1, h2.2⟩)
  · exact Or.inr (Or.inr ⟨L_new, hU_mem.1, hne1, hne2, hne3, h3.1, h3.2⟩)

/-- Given `Lx ∈ nonRootLists4`, there are `4` valid pairs in `(univ \ Lx) ×ˢ Lx`. -/
theorem fin4_card_valid_pairs :
    ∀ Lx ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      #((Finset.univ \ Lx) ×ˢ Lx) = 4 := by
  decide

/-- Any `4`-vertex set `R` whose induced subgraph has maximum degree at most `1` admits an
indexing `Fin 4 ≃ R` under which every edge of `G[R]` is `{0, 1}` or `{2, 3}`, with `{0, 1}`
present whenever `{2, 3}` is present. -/
theorem order_neighbors_matching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {R : Finset V} (hR : #R = 4)
    (hdeg : ∀ x ∈ R, #(G.neighborFinset x ∩ R) ≤ 1) :
    ∃ e : Fin 4 ≃ R,
      (∀ i j : Fin 4, G.Adj (e i).1 (e j).1 →
        ({i, j} : Finset (Fin 4)) = {0, 1} ∨ ({i, j} : Finset (Fin 4)) = {2, 3}) ∧
      (G.Adj (e 2).1 (e 3).1 → G.Adj (e 0).1 (e 1).1) := by
  by_cases hex : ∃ a ∈ R, ∃ b ∈ R, G.Adj a b
  · obtain ⟨a, haR, b, hbR, hab⟩ := hex
    have hab_ne : a ≠ b := hab.ne
    have hcard_rem : #(R \ {a, b}) = 2 := by
      have hsub : ({a, b} : Finset V) ⊆ R := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨haR, hbR⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hR, Finset.card_pair hab_ne]
    obtain ⟨c, d, _, hrem_eq⟩ := Finset.card_eq_two.mp hcard_rem
    have hc_mem : c ∈ R \ {a, b} := hrem_eq ▸ Finset.mem_insert_self _ _
    have hd_mem : d ∈ R \ {a, b} :=
      hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hcR : c ∈ R := (Finset.mem_sdiff.mp hc_mem).1
    have hdR : d ∈ R := (Finset.mem_sdiff.mp hd_mem).1
    let f : Fin 4 → R := fun i ↦
      match i with | 0 => ⟨a, haR⟩ | 1 => ⟨b, hbR⟩ | 2 => ⟨c, hcR⟩ | 3 => ⟨d, hdR⟩
    have hf_surj : Function.Surjective f := by
      intro ⟨x, hxR⟩
      by_cases hxa : x = a
      · subst hxa; exact ⟨0, rfl⟩
      · by_cases hxb : x = b
        · subst hxb; exact ⟨1, rfl⟩
        · have hx_rem : x ∈ R \ {a, b} := by simp [hxR, hxa, hxb]
          rw [hrem_eq] at hx_rem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_rem
          rcases hx_rem with rfl | rfl
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
    have hf_bij : Function.Bijective f := by
      have hcard_eq : Fintype.card (Fin 4) = Fintype.card R := by simpa using hR.symm
      exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard_eq⟩
    let e : Fin 4 ≃ R := Equiv.ofBijective f hf_bij
    have hna : ∀ z ∈ R, G.Adj a z → z = b := fun z hzR haz ↦
      Finset.card_le_one.mp (hdeg a haR) z
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr haz, hzR⟩) b
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hbR⟩)
    have hnb : ∀ z ∈ R, G.Adj b z → z = a := fun z hzR hbz ↦
      Finset.card_le_one.mp (hdeg b hbR) z
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b z).mpr hbz, hzR⟩) a
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haR⟩)
    refine ⟨e, ?_, fun _ ↦ hab⟩
    intro i j hij
    have hij_ne : i ≠ j := fun h ↦ G.loopless.irrefl _ (h ▸ hij)
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij_ne
    · left; decide
    · exfalso; have := hna c hcR hij; simp [Finset.mem_sdiff] at hc_mem; tauto
    · exfalso; have := hna d hdR hij; simp [Finset.mem_sdiff] at hd_mem; tauto
    · left; decide
    · exfalso; have := hnb c hcR hij; simp [Finset.mem_sdiff] at hc_mem; tauto
    · exfalso; have := hnb d hdR hij; simp [Finset.mem_sdiff] at hd_mem; tauto
    · exfalso; have := hna c hcR hij.symm; simp [Finset.mem_sdiff] at hc_mem; tauto
    · exfalso; have := hnb c hcR hij.symm; simp [Finset.mem_sdiff] at hc_mem; tauto
    · right; decide
    · exfalso; have := hna d hdR hij.symm; simp [Finset.mem_sdiff] at hd_mem; tauto
    · exfalso; have := hnb d hdR hij.symm; simp [Finset.mem_sdiff] at hd_mem; tauto
    · right; decide
  · push Not at hex
    let e : Fin 4 ≃ R := (Fintype.equivFinOfCardEq (by simpa using hR)).symm
    exact ⟨e, fun i j hij ↦ absurd hij (hex (e i).1 (e i).2 (e j).1 (e j).2),
      fun hij ↦ absurd hij (hex (e 2).1 (e 2).2 (e 3).1 (e 3).2)⟩

/-- In a `3`-vertex subset `A` of induced maximum degree at most `1` containing an edge `u₁ — u₂`,
the remaining vertex `u₃` is non-adjacent to both `u₁` and `u₂`. -/
theorem exists_edge_isolated_of_card_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} (hA3 : #A = 3)
    (hmaxA : ∀ u ∈ A, #(G.neighborFinset u ∩ A) ≤ 1)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A) (hadj : G.Adj u₁ u₂) :
    ∃ u₃ : V, A = {u₁, u₂, u₃} ∧ ¬ G.Adj u₁ u₃ ∧ ¬ G.Adj u₂ u₃ := by
  have hrem1 : #(A \ {u₁, u₂}) = 1 := by
    have hsub : ({u₁, u₂} : Finset V) ⊆ A := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hu₁, hu₂⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hA3, Finset.card_pair hadj.ne]
  obtain ⟨u₃, hu₃_eq⟩ := Finset.card_eq_one.mp hrem1
  have hu₃_mem : u₃ ∈ A \ {u₁, u₂} := hu₃_eq ▸ Finset.mem_singleton_self u₃
  have hu₃A : u₃ ∈ A := (Finset.mem_sdiff.mp hu₃_mem).1
  have hu₃_not12 : u₃ ∉ ({u₁, u₂} : Finset V) := (Finset.mem_sdiff.mp hu₃_mem).2
  have hA_triple : A = {u₁, u₂, u₃} := by
    ext x
    by_cases hx1 : x = u₁
    · subst hx1; simp [hu₁]
    · by_cases hx2 : x = u₂
      · subst hx2; simp [hu₂]
      · refine ⟨fun hxA ↦ ?_, fun hx ↦ ?_⟩
        · have hx_sd : x ∈ A \ {u₁, u₂} := by simp [hxA, hx1, hx2]
          rw [hu₃_eq, Finset.mem_singleton] at hx_sd; simp [hx_sd]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
  have hu₂_inter : u₂ ∈ G.neighborFinset u₁ ∩ A :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr hadj, hu₂⟩
  have hu₁_inter : u₁ ∈ G.neighborFinset u₂ ∩ A :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr hadj.symm, hu₁⟩
  refine ⟨u₃, hA_triple, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h3 : u₃ ∈ G.neighborFinset u₁ ∩ A :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ u₃).mpr h, hu₃A⟩
    have heq := Finset.card_le_one.mp (hmaxA u₁ hu₁) u₃ h3 u₂ hu₂_inter
    exact hu₃_not12 (by simp [heq])
  · have h3 : u₃ ∈ G.neighborFinset u₂ ∩ A :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ u₃).mpr h, hu₃A⟩
    have heq := Finset.card_le_one.mp (hmaxA u₂ hu₂) u₃ h3 u₁ hu₁_inter
    exact hu₃_not12 (by simp [heq])

private lemma exists_adj_dist_lt_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {w z : V} (hd : 1 ≤ G.dist w z) : ∃ x : V, G.Adj z x ∧ G.dist w x < G.dist w z := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist z w
  rw [SimpleGraph.dist_comm] at hp
  cases p with
  | nil => rw [SimpleGraph.dist_self] at hd; omega
  | cons hzx q =>
    refine ⟨_, hzx, ?_⟩
    have hq : G.dist _ w ≤ q.length := G.dist_le q
    rw [SimpleGraph.dist_comm] at hq
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

/-- Constructs a `BFSStageSlice G w S` directly from any proper vertex subset `S` containing `w`
and `G.neighborFinset w` in a connected finite graph `G`. -/
noncomputable def BFSStageSlice.ofFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V} {S : Finset V}
    (hw_mem : w ∈ S) (hnbr_w : G.neighborFinset w ⊆ S)
    (hG : G.Connected) (hS : S ≠ Finset.univ) :
    BFSStageSlice G w S := by
  let frontier := S.filter (fun x ↦ ¬ G.neighborFinset x ⊆ S)
  have hfront : frontier.Nonempty := by
    have hcompl : (Finset.univ \ S).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
        hS (Finset.eq_univ_of_forall fun z ↦ by
          by_contra hz
          exact Finset.notMem_empty z (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩))
    obtain ⟨z, hz⟩ := hcompl
    obtain ⟨p⟩ := hG w z
    obtain ⟨a, haS, b, hbS, hab⟩ := walk_step_out p hw_mem (Finset.mem_sdiff.mp hz).2
    exact ⟨a, Finset.mem_filter.mpr
      ⟨haS, fun hsub ↦ hbS (hsub ((G.mem_neighborFinset a b).mpr hab))⟩⟩
  have hmin := Finset.exists_min_image frontier (G.dist w) hfront
  let v := hmin.choose
  have hv_front : v ∈ frontier := hmin.choose_spec.1
  have hv_min : ∀ x ∈ frontier, G.dist w v ≤ G.dist w x := hmin.choose_spec.2
  have hv_mem : v ∈ S := (Finset.mem_filter.mp hv_front).1
  have hv_nsub : ¬ G.neighborFinset v ⊆ S := (Finset.mem_filter.mp hv_front).2
  have hv_ne_w : v ≠ w := fun h ↦ hv_nsub (by rw [h]; exact hnbr_w)
  have hball : ∀ d : ℕ, ∀ z : V, G.dist w z = d → d < G.dist w v → z ∈ S := fun d ↦
    Nat.strongRecOn (motive := fun m ↦ ∀ z : V, G.dist w z = m → m < G.dist w v → z ∈ S) d
      fun m ih z hdz hm ↦ by
        by_cases hm0 : m = 0
        · exact (hG.dist_eq_zero_iff.mp (hdz.trans hm0)) ▸ hw_mem
        · obtain ⟨x, hzx, hdx⟩ := exists_adj_dist_lt_of_connected hG (by omega : 1 ≤ G.dist w z)
          have hxS : x ∈ S := ih (G.dist w x) (by omega) x rfl (by omega)
          have hx_sub : G.neighborFinset x ⊆ S := by
            by_contra hx_nsub
            have := hv_min x (Finset.mem_filter.mpr ⟨hxS, hx_nsub⟩)
            omega
          exact hx_sub ((G.mem_neighborFinset x z).mpr hzx.symm)
  have hdist_lt : ∀ z : V, G.dist w z < G.dist w v → z ∈ S := fun z hz ↦ hball _ z rfl hz
  have hsdiff_le : #(G.neighborFinset v \ S) ≤ G.degree v - 1 := by
    have hdv_pos : 1 ≤ G.dist w v :=
      Nat.pos_of_ne_zero fun h0 ↦ hv_ne_w (hG.dist_eq_zero_iff.mp h0).symm
    obtain ⟨p_pred, hvp, hdp⟩ := exists_adj_dist_lt_of_connected hG hdv_pos
    have hp_mem : p_pred ∈ S := hdist_lt p_pred hdp
    have hsub : G.neighborFinset v \ S ⊆ G.neighborFinset v \ {p_pred} := fun y hy ↦
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
        Finset.mem_singleton.not.mpr fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hp_mem)⟩
    calc
      #(G.neighborFinset v \ S) ≤ #(G.neighborFinset v \ {p_pred}) := Finset.card_le_card hsub
      _ = G.degree v - 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
          (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v p_pred).mpr hvp)),
          G.card_neighborFinset_eq_degree, Finset.card_singleton]
  have hsdiff_ne : (G.neighborFinset v \ S).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hv_nsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
  let u₀ := hsdiff_ne.choose
  have hu₀ : u₀ ∈ G.neighborFinset v \ S := hsdiff_ne.choose_spec
  let NL := G.neighborFinset u₀ ∩ S
  let A := (G.neighborFinset v \ S).filter
    (fun u ↦ G.degree u = G.degree u₀ ∧ G.neighborFinset u ∩ S = NL)
  have hu₀A : u₀ ∈ A := Finset.mem_filter.mpr ⟨hu₀, rfl, rfl⟩
  have hA_sub : A ⊆ G.neighborFinset v \ S := Finset.filter_subset _ _
  have hdisj : Disjoint A S :=
    Finset.disjoint_left.mpr fun u huA huS ↦ (Finset.mem_sdiff.mp (hA_sub huA)).2 huS
  refine
    { v := v, A := A, NL := NL, v_mem := hv_mem, v_ne_w := hv_ne_w,
      not_neighbors_v_subset := hv_nsub, dist_lt_mem_S := hdist_lt,
      A_nonempty := ⟨u₀, hu₀A⟩, A_subset := hA_sub, disjoint_A_S := hdisj,
      card_sdiff_neighbors_v_le := hsdiff_le,
      card_A_le := by
        have h1 := (Finset.card_le_card hA_sub).trans hsdiff_le
        have h2 := G.degree_le_maxDegree v
        omega
      v_mem_NL := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u₀ v).mpr
          ((G.mem_neighborFinset v u₀).mp (Finset.mem_sdiff.mp hu₀).1).symm, hv_mem⟩
      NL_subset_S := Finset.inter_subset_right
      w_notMem_NL := fun hwNL ↦ (Finset.mem_sdiff.mp hu₀).2
        (hnbr_w ((G.mem_neighborFinset w u₀).mpr
          ((G.mem_neighborFinset u₀ w).mp (Finset.mem_inter.mp hwNL).1).symm))
      neighbors_inter_S_eq := fun u hu ↦ (Finset.mem_filter.mp hu).2.2
      degree_eq := fun u₁ hu₁ u₂ hu₂ ↦
        (Finset.mem_filter.mp hu₁).2.1.trans (Finset.mem_filter.mp hu₂).2.1.symm
      card_NL_add_card_inter_A_le := fun u hu ↦ by
        have hNLeq : NL = G.neighborFinset u ∩ S := ((Finset.mem_filter.mp hu).2.2).symm
        have hdisj_i : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset u ∩ A) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 ↦
            Finset.disjoint_left.mp hdisj
              (Finset.mem_inter.mp hz2).2 (Finset.mem_inter.mp hz1).2
        have hle := Finset.card_le_card
          (Finset.union_subset (s := G.neighborFinset u ∩ S)
            (t := G.neighborFinset u ∩ A) Finset.inter_subset_left Finset.inter_subset_left)
        rwa [Finset.card_union_of_disjoint hdisj_i, ← hNLeq,
          G.card_neighborFinset_eq_degree] at hle
      map_mem_A := fun φ hfixS u hu ↦ by
        have hu_mem := Finset.mem_filter.mp hu
        have hu_sdiff := Finset.mem_sdiff.mp hu_mem.1
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu_sdiff.1
        have hvφu : G.Adj v (φ u) := (hfixS v hv_mem) ▸ (φ.map_rel_iff.mpr hvu)
        have hφu_notS : φ u ∉ S :=
          fun hmem ↦ hu_sdiff.2 (φ.injective (hfixS (φ u) hmem) ▸ hmem)
        have hdeg_eq : G.degree (φ u) = G.degree u := by
          rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ ↦ φ.symm y) ?_
            (fun _ _ _ _ heq ↦ φ.symm.injective heq) ?_
          · intro y hy; rw [G.mem_neighborFinset] at hy ⊢
            simpa using (φ.symm.map_rel_iff.mpr hy : G.Adj (φ.symm (φ u)) (φ.symm y))
          · intro z hz; refine ⟨φ z, ?_, φ.symm_apply_apply z⟩
            rw [G.mem_neighborFinset] at hz ⊢; exact φ.map_rel_iff.mpr hz
        have hinter_eq : G.neighborFinset (φ u) ∩ S = NL := by
          rw [← hu_mem.2.2]; ext z; simp only [Finset.mem_inter, G.mem_neighborFinset]
          exact ⟨fun ⟨hadj, hzS⟩ ↦ ⟨φ.map_rel_iff.mp (by simpa [hfixS z hzS] using hadj), hzS⟩,
            fun ⟨hadj, hzS⟩ ↦ ⟨by simpa [hfixS z hzS] using φ.map_rel_iff.mpr hadj, hzS⟩⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v (φ u)).mpr hvφu, hφu_notS⟩,
            hdeg_eq.trans hu_mem.2.1, hinter_eq⟩ }

/-- List assignment `L(e i)` on the four neighbours of `w` when `w` has two true twins. -/
def twinsRList (b₀₁ b₂₃ : Bool) (i : Fin 4) : Finset (Fin 4) :=
  match i with
  | 0 => {0, 1}
  | 1 => if b₀₁ then {1, 3} else {0, 1}
  | 2 => {0, 1}
  | 3 => if b₂₃ then {1, 2} else {0, 1}

/-- Outgoing arc colour from `w` to neighbour `e i` in the two-twin Stage-0 construction. -/
def twinsWOut (i : Fin 4) : Fin 4 :=
  match i with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1

/-- Incoming arc colour from neighbour `e i` to `w` in the two-twin Stage-0 construction. -/
def twinsWIn (i : Fin 4) : Fin 4 :=
  match i with | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 3

/-- Outgoing arc colour from twin `t₁` (`isT2 = false`) or `t₂` (`isT2 = true`) to `e i`. -/
def twinsTOut (b₀₁ isT2 : Bool) (i : Fin 4) : Fin 4 :=
  if isT2 ∧ i = 1 then (if b₀₁ then 3 else 0) else 1

/-- Incoming arc colour from neighbour `e i` to either twin `t₁, t₂`. -/
def twinsTIn (b₂₃ : Bool) (i : Fin 4) : Fin 4 :=
  if i = 3 ∧ b₂₃ then 0 else 2

/-- Arc colour between neighbours `e i` and `e j` in the two-twin Stage-0 construction. -/
def twinsRArc (i j : Fin 4) : Fin 4 :=
  match i, j with
  | 0, 1 => 3
  | 1, 0 => 0
  | 2, 3 => 2
  | 3, 2 => 0
  | _, _ => 0

theorem twins_card_rList : ∀ (b₀₁ b₂₃ : Bool) (i : Fin 4), #(twinsRList b₀₁ b₂₃ i) = 2 := by
  decide

theorem twins_rList_ne_root :
    ∀ (b₀₁ b₂₃ : Bool) (i : Fin 4), twinsRList b₀₁ b₂₃ i ≠ {2, 3} := by
  decide

theorem twins_w_pairs_inj :
    ∀ i₁ i₂ : Fin 4, twinsWOut i₁ = twinsWOut i₂ → twinsWIn i₁ = twinsWIn i₂ → i₁ = i₂ := by
  decide

theorem twins_wOut_mem :
    ∀ (b₀₁ b₂₃ : Bool) (j : Fin 4), twinsWOut j ∈ twinsRList b₀₁ b₂₃ j \ {2, 3} := by
  decide

theorem twins_wIn_mem :
    ∀ (b₀₁ b₂₃ : Bool) (i : Fin 4),
      twinsWIn i ∈ ({2, 3} : Finset (Fin 4)) \ twinsRList b₀₁ b₂₃ i := by
  decide

theorem twins_rArc_01 :
    ∀ (b₂₃ : Bool) (i j : Fin 4), i ≠ j → ({i, j} : Finset (Fin 4)) = {0, 1} →
      twinsRArc i j ∈ twinsRList true b₂₃ j \ twinsRList true b₂₃ i := by
  decide

theorem twins_rArc_23 :
    ∀ i j : Fin 4, i ≠ j → ({i, j} : Finset (Fin 4)) = {2, 3} →
      twinsRArc i j ∈ twinsRList true true j \ twinsRList true true i := by
  decide

theorem twins_T_sdiff :
    ∀ (b₀₁ b₂₃ bt : Bool) (j : Fin 4), (b₂₃ = true → b₀₁ = true) →
      twinsTOut b₀₁ bt j ∈ twinsRList b₀₁ b₂₃ j ∧ twinsTIn b₂₃ j ∉ twinsRList b₀₁ b₂₃ j := by
  decide

theorem twins_T_disjoint :
    ∀ (b₀₁ b₂₃ bt : Bool) (i j : Fin 4), (b₂₃ = true → b₀₁ = true) →
      twinsTIn b₂₃ i ≠ twinsTOut b₀₁ bt j := by
  decide

theorem twins_TIn_ne_three : ∀ (b₂₃ : Bool) (i : Fin 4), twinsTIn b₂₃ i ≠ 3 := by
  decide

@[simp] theorem twinsWIn_zero : twinsWIn 0 = 2 := by decide

@[simp] theorem twinsWIn_two : twinsWIn 2 = 3 := by decide

theorem twins_tOut_diff : ∀ b₀₁ : Bool, twinsTOut b₀₁ false 1 ≠ twinsTOut b₀₁ true 1 := by
  decide

/-! ### Stage-tracked partial colouring state `BFSState4` -/

/-- Stage-tracked partial colouring state for `Δ = 4` (`k = 4`), recording vertex discovery
stages, optional Stage-0 true-twin vertices `T_init`, and per-stage fixing certificates. -/
structure BFSState4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) where
  /-- Number of completed BFS stages beyond Stage `0`. -/
  numStages : ℕ
  /-- Current partial vertex set `S ⊆ V`. -/
  S : Finset V
  /-- Stage-`0` true-twin vertices of `w` (`∅` when `#T ≤ 1`, two vertices when `#T = 2`). -/
  T_init : Finset V
  /-- Discovery stage index `0..numStages` for vertices in `S`. -/
  stageOf : V → ℕ
  /-- Assigned `2`-element colour list in `Fin 4` for each vertex in `S \ T_init`. -/
  L : V → Finset (Fin 4)
  /-- Partial proper arc-colouring on arcs of `G.toDigraph`. -/
  c : G.toDigraph.arcSet → Fin 4
  stageOf_le : ∀ x ∈ S, stageOf x ≤ numStages
  w_mem : w ∈ S
  w_stage : stageOf w = 0
  neighbors_w_S₀ : ∀ z ∈ G.neighborFinset w, z ∈ S ∧ stageOf z = 0
  T_init_sub : T_init ⊆ S
  w_notMem_T : w ∉ T_init
  T_init_card : T_init = ∅ ∨ #T_init = 2
  T_init_S₀ : ∀ t ∈ T_init, stageOf t = 0 ∧ G.neighborFinset t = G.neighborFinset w
  stageOf_zero : ∀ z ∈ S, stageOf z = 0 → z = w ∨ z ∈ T_init ∨ z ∈ G.neighborFinset w
  twins_handled :
    #(Finset.univ.filter (fun u ↦ u ≠ w ∧ G.neighborFinset u = G.neighborFinset w)) ≤ 1 ∨
    ∀ u, u ≠ w → G.neighborFinset u = G.neighborFinset w → u ∈ S
  card_L : ∀ x ∈ S \ T_init, #(L x) = 2
  mem_sdiff_nonT : ∀ ⦃x y : V⦄, x ∈ S \ T_init → y ∈ S \ T_init → (hxy : G.Adj x y) →
    c ⟨(x, y), hxy⟩ ∈ L y \ L x
  mem_T_sdiff : ∀ ⦃t y : V⦄, t ∈ T_init → y ∈ S \ T_init → (hty : G.Adj t y) →
    c ⟨(t, y), hty⟩ ∈ L y ∧ c ⟨(y, t), hty.symm⟩ ∉ L y
  disjoint_T_colors : ∀ t ∈ T_init, ∀ ⦃x y : V⦄ (hxt : G.Adj x t) (hty : G.Adj t y),
    c ⟨(x, t), hxt⟩ ≠ c ⟨(t, y), hty⟩
  not_T_in_root : ∀ t ∈ T_init, ∃ col ∈ rootList 4, ∀ x (hxt : G.Adj x t), c ⟨(x, t), hxt⟩ ≠ col
  w_list : L w = rootList 4
  w_incoming : ∀ col ∈ rootList 4, ∃ u, ∃ hwu : G.Adj w u, c ⟨(u, w), hwu.symm⟩ = col
  w_pairs_inj : ∀ ⦃u₁ u₂ : V⦄ (h₁ : G.Adj w u₁) (h₂ : G.Adj w u₂),
    c ⟨(w, u₁), h₁⟩ = c ⟨(w, u₂), h₂⟩ →
    c ⟨(u₁, w), h₁.symm⟩ = c ⟨(u₂, w), h₂.symm⟩ → u₁ = u₂
  root_unique : ∀ x ∈ S \ T_init, x ≠ w → L x = rootList 4 →
    G.neighborFinset x ⊆ S ∧
    ∃ y₁ ∈ S \ T_init, ∃ y₂ ∈ S \ T_init, ∃ h₁ : G.Adj x y₁, ∃ h₂ : G.Adj x y₂,
      y₁ ≠ y₂ ∧ 3 ≤ #(G.neighborFinset y₁ ∩ S) ∧ 3 ≤ #(G.neighborFinset y₂ ∩ S) ∧
      c ⟨(x, y₁), h₁⟩ = c ⟨(x, y₂), h₂⟩ ∧
      c ⟨(y₁, x), h₁.symm⟩ = c ⟨(y₂, x), h₂.symm⟩
  fixes_S₀ : ∀ φ : G.toDigraph.Iso G.toDigraph, φ w = w →
    (∀ ⦃x y : V⦄, x ∈ S.filter (fun z ↦ stageOf z = 0) →
      y ∈ S.filter (fun z ↦ stageOf z = 0) →
      φ x ∈ S.filter (fun z ↦ stageOf z = 0) →
      φ y ∈ S.filter (fun z ↦ stageOf z = 0) → (hxy : G.Adj x y) →
      c ⟨(φ x, φ y), φ.map_rel_iff.mpr hxy⟩ = c ⟨(x, y), hxy⟩) →
    ∀ x ∈ S.filter (fun z ↦ stageOf z = 0), φ x = x
  stage_card_le : ∀ m, 1 ≤ m → m ≤ numStages →
    #(S.filter (fun z ↦ stageOf z = m)) ≤ 3
  stage_has_prev_nbr : ∀ z ∈ S, 1 ≤ stageOf z →
    (G.neighborFinset z ∩ S.filter (fun y ↦ stageOf y < stageOf z)).Nonempty
  stage_map_mem : ∀ m, 1 ≤ m → m ≤ numStages → ∀ φ : G.toDigraph.Iso G.toDigraph,
    (∀ z ∈ S.filter (fun y ↦ stageOf y < m), φ z = z) →
    ∀ u ∈ S.filter (fun y ↦ stageOf y = m), φ u ∈ S.filter (fun y ↦ stageOf y = m)
  stage_fix : ∀ m, 1 ≤ m → m ≤ numStages →
    #(S.filter (fun y ↦ stageOf y = m)) ≤ 1 ∨
    (∃ u₁ u₂ u₃ : V, S.filter (fun y ↦ stageOf y = m) = {u₁, u₂, u₃} ∧
      G.Adj u₁ u₂ ∧ ¬ G.Adj u₁ u₃ ∧ ¬ G.Adj u₂ u₃) ∨
    (∃ p ∈ S.filter (fun y ↦ stageOf y < m), p ∉ T_init ∧
      (∀ u ∈ S.filter (fun y ↦ stageOf y = m), G.Adj p u) ∧
      ∀ u₁ ∈ S.filter (fun y ↦ stageOf y = m), ∀ u₂ ∈ S.filter (fun y ↦ stageOf y = m),
        ∀ h₁ : G.Adj p u₁, ∀ h₂ : G.Adj p u₂,
          c ⟨(p, u₁), h₁⟩ = c ⟨(p, u₂), h₂⟩ →
          c ⟨(u₁, p), h₁.symm⟩ = c ⟨(u₂, p), h₂.symm⟩ → u₁ = u₂)

private lemma BFSState4.in_mem_L {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) {a x : V} (ha : a ∈ st.S) (hx : x ∈ st.S \ st.T_init)
    (hax : G.Adj a x) : st.c ⟨(a, x), hax⟩ ∈ st.L x := by
  by_cases haT : a ∈ st.T_init
  · exact (st.mem_T_sdiff haT hx hax).1
  · exact (Finset.mem_sdiff.mp (st.mem_sdiff_nonT (Finset.mem_sdiff.mpr ⟨ha, haT⟩) hx hax)).1

private lemma BFSState4.out_notMem_L {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) {x b : V} (hx : x ∈ st.S \ st.T_init) (hb : b ∈ st.S)
    (hxb : G.Adj x b) : st.c ⟨(x, b), hxb⟩ ∉ st.L x := by
  by_cases hbT : b ∈ st.T_init
  · exact (st.mem_T_sdiff hbT hx hxb.symm).2
  · exact (Finset.mem_sdiff.mp (st.mem_sdiff_nonT hx (Finset.mem_sdiff.mpr ⟨hb, hbT⟩) hxb)).2

theorem BFSState4.distTypeIArcColorable_of_univ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (hS : st.S = Finset.univ) :
    G.toDigraph.DistTypeIArcColorable 4 := by
  rw [Digraph.distTypeIArcColorable_iff]
  have memS : ∀ v : V, v ∈ st.S := fun v ↦ hS ▸ Finset.mem_univ v
  refine ⟨st.c, ?_, ?_⟩
  · rw [Digraph.isTypeIArcColoring_iff]
    intro u v z huv hvz heq
    by_cases hvT : v ∈ st.T_init
    · exact st.disjoint_T_colors v hvT huv hvz heq
    · have hv_nonT : v ∈ st.S \ st.T_init := Finset.mem_sdiff.mpr ⟨memS v, hvT⟩
      exact st.out_notMem_L hv_nonT (memS z) hvz (heq ▸ st.in_mem_L (memS u) hv_nonT huv)
  · rw [Digraph.isDistinguishingArcColoring_iff_forall_fixed]
    intro z; rw [Digraph.isFixedByArcColoring_iff]; intro φ hφ
    rw [Digraph.arcColoringPreservedBy_iff] at hφ
    have hφw : φ w = w := by
      by_contra hne
      set x := φ w
      have hx_in : ∀ col ∈ rootList 4, ∃ a, ∃ hax : G.Adj a x, st.c ⟨(a, x), hax⟩ = col := by
        intro col hcol; obtain ⟨u, hwu, hc_eq⟩ := st.w_incoming col hcol
        exact ⟨φ u, φ.map_rel_iff.mpr hwu.symm, (hφ hwu.symm).trans hc_eq⟩
      by_cases hxT : x ∈ st.T_init
      · obtain ⟨col, hcol, hno⟩ := st.not_T_in_root x hxT
        obtain ⟨a, hax, hc_eq⟩ := hx_in col hcol; exact hno a hax hc_eq
      · have hx_nonT : x ∈ st.S \ st.T_init := Finset.mem_sdiff.mpr ⟨memS x, hxT⟩
        have hsub : rootList 4 ⊆ st.L x := fun col hcol ↦ by
          obtain ⟨a, hax, hc_eq⟩ := hx_in col hcol
          exact hc_eq ▸ st.in_mem_L (memS a) hx_nonT hax
        have hLx : st.L x = rootList 4 :=
          (Finset.eq_of_subset_of_card_le hsub
            (by rw [st.card_L x hx_nonT, card_rootList])).symm
        obtain ⟨_, y₁, _, y₂, _, h₁, h₂, hy_ne, _, _, ho, hi⟩ :=
          st.root_unique x hx_nonT hne hLx
        have hw₁ : G.Adj w (φ.symm y₁) := by
          simpa [x] using (φ.symm.map_rel_iff.mpr h₁ : G.Adj (φ.symm x) (φ.symm y₁))
        have hw₂ : G.Adj w (φ.symm y₂) := by
          simpa [x] using (φ.symm.map_rel_iff.mpr h₂ : G.Adj (φ.symm x) (φ.symm y₂))
        have hc_out₁ : st.c ⟨(w, φ.symm y₁), hw₁⟩ = st.c ⟨(x, y₁), h₁⟩ :=
          (hφ hw₁).symm.trans (congrArg st.c (Subtype.ext (Prod.ext rfl (φ.apply_symm_apply y₁))))
        have hc_out₂ : st.c ⟨(w, φ.symm y₂), hw₂⟩ = st.c ⟨(x, y₂), h₂⟩ :=
          (hφ hw₂).symm.trans (congrArg st.c (Subtype.ext (Prod.ext rfl (φ.apply_symm_apply y₂))))
        have hc_in₁ : st.c ⟨(φ.symm y₁, w), hw₁.symm⟩ = st.c ⟨(y₁, x), h₁.symm⟩ :=
          (hφ hw₁.symm).symm.trans
            (congrArg st.c (Subtype.ext (Prod.ext (φ.apply_symm_apply y₁) rfl)))
        have hc_in₂ : st.c ⟨(φ.symm y₂, w), hw₂.symm⟩ = st.c ⟨(y₂, x), h₂.symm⟩ :=
          (hφ hw₂.symm).symm.trans
            (congrArg st.c (Subtype.ext (Prod.ext (φ.apply_symm_apply y₂) rfl)))
        exact hy_ne (φ.symm.injective (st.w_pairs_inj hw₁ hw₂
          (hc_out₁.trans (ho.trans hc_out₂.symm))
          (hc_in₁.trans (hi.trans hc_in₂.symm))))
    have hstage_ind : ∀ m ≤ st.numStages,
        ∀ y ∈ st.S.filter (fun q ↦ st.stageOf q ≤ m), φ y = y := by
      intro m
      induction m with
      | zero =>
        intro _ y hy
        have hfilt : st.S.filter (fun q ↦ st.stageOf q ≤ 0) =
            st.S.filter (fun q ↦ st.stageOf q = 0) := by ext q; simp
        exact st.fixes_S₀ φ hφw (fun _ _ _ _ _ _ hxy ↦ hφ hxy) y (hfilt ▸ hy)
      | succ m ih =>
        intro hm y hy
        have hy_mem := Finset.mem_filter.mp hy
        by_cases hlt : st.stageOf y ≤ m
        · exact ih (by omega) y (Finset.mem_filter.mpr ⟨hy_mem.1, hlt⟩)
        · have heq_m : st.stageOf y = m + 1 := by omega
          set Am := st.S.filter (fun q ↦ st.stageOf q = m + 1)
          have hyAm : y ∈ Am := Finset.mem_filter.mpr ⟨hy_mem.1, heq_m⟩
          have hfix_prev : ∀ q ∈ st.S.filter (fun r ↦ st.stageOf r < m + 1), φ q = q :=
            fun q hq ↦ ih (by omega) q (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, by
              have := (Finset.mem_filter.mp hq).2; omega⟩)
          have hmapAm : ∀ u ∈ Am, φ u ∈ Am := st.stage_map_mem (m + 1) (by omega) hm φ hfix_prev
          rcases st.stage_fix (m + 1) (by omega) hm with hcard1 | hedge | hstar
          · exact Finset.card_le_one.mp hcard1 (φ y) (hmapAm y hyAm) y hyAm
          · obtain ⟨u₁, u₂, u₃, hAm_eq, hu₁₂, hnu₁₃, hnu₂₃⟩ := hedge
            change Am = {u₁, u₂, u₃} at hAm_eq
            have hu_nonT : ∀ u ∈ Am, u ∈ st.S \ st.T_init := fun u hu ↦
              Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, fun huT ↦ by
                have := (st.T_init_S₀ u huT).1; have := (Finset.mem_filter.mp hu).2; omega⟩
            have hu₃_no_adj : ∀ q ∈ Am, ¬ G.Adj u₃ q := fun q hq hadj ↦ by
              rw [hAm_eq] at hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl
              · exact hnu₁₃ hadj.symm
              · exact hnu₂₃ hadj.symm
              · exact G.loopless.irrefl _ hadj
            let fAm : Am → Am := fun q ↦ ⟨φ q.1, hmapAm q.1 q.2⟩
            have hfAm_surj : Function.Surjective fAm := Finite.surjective_of_injective
              fun _ _ hab ↦ Subtype.ext (φ.injective (congrArg Subtype.val hab))
            have hu₃_mem : u₃ ∈ Am := by rw [hAm_eq]; simp
            have hu₁_mem : u₁ ∈ Am := by rw [hAm_eq]; simp
            have hu₂_mem : u₂ ∈ Am := by rw [hAm_eq]; simp
            have hφu₃ : φ u₃ = u₃ := by
              have hmem := hmapAm u₃ hu₃_mem; rw [hAm_eq] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2 | h3
              · obtain ⟨q, hq⟩ := hfAm_surj ⟨u₂, hu₂_mem⟩
                have hφq : φ q.1 = u₂ := congrArg Subtype.val hq
                have hadj : G.Adj (φ u₃) (φ q.1) := by rw [h1, hφq]; exact hu₁₂
                exact absurd (φ.map_rel_iff.mp hadj) (hu₃_no_adj q.1 q.2)
              · obtain ⟨q, hq⟩ := hfAm_surj ⟨u₁, hu₁_mem⟩
                have hφq : φ q.1 = u₁ := congrArg Subtype.val hq
                have hadj : G.Adj (φ u₃) (φ q.1) := by rw [h2, hφq]; exact hu₁₂.symm
                exact absurd (φ.map_rel_iff.mp hadj) (hu₃_no_adj q.1 q.2)
              · exact h3
            have hφu₁ : φ u₁ = u₁ := by
              have hmem := hmapAm u₁ hu₁_mem; rw [hAm_eq] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h1 | h2 | h3
              · exact h1
              · exfalso
                have hφu₂ : φ u₂ = u₁ := by
                  have hm2 := hmapAm u₂ hu₂_mem; rw [hAm_eq] at hm2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
                  rcases hm2 with hm2a | hm2b | hm2c
                  · exact hm2a
                  · exact absurd (φ.injective (hm2b.trans h2.symm)) hu₁₂.ne.symm
                  · exact absurd (φ.injective (hm2c.trans hφu₃.symm))
                      fun h ↦ hnu₁₃ (by rwa [← h])
                have hsub : st.c ⟨(φ u₁, φ u₂), φ.map_rel_iff.mpr hu₁₂⟩ =
                    st.c ⟨(u₂, u₁), hu₁₂.symm⟩ :=
                  congrArg st.c (Subtype.ext (Prod.ext h2 hφu₂))
                have hc12 := st.mem_sdiff_nonT (hu_nonT u₁ hu₁_mem) (hu_nonT u₂ hu₂_mem) hu₁₂
                have hc21 :=
                  st.mem_sdiff_nonT (hu_nonT u₂ hu₂_mem) (hu_nonT u₁ hu₁_mem) hu₁₂.symm
                exact (Finset.mem_sdiff.mp hc12).2
                  ((hsub.symm.trans (hφ hu₁₂)) ▸ (Finset.mem_sdiff.mp hc21).1)
              · exact absurd (φ.injective (h3.trans hφu₃.symm))
                  fun h ↦ hnu₂₃ (by rw [← h]; exact hu₁₂.symm)
            have hφu₂ : φ u₂ = u₂ := by
              have hm2 := hmapAm u₂ hu₂_mem; rw [hAm_eq] at hm2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
              rcases hm2 with hm2a | hm2b | hm2c
              · exact absurd (φ.injective (hm2a.trans hφu₁.symm)) hu₁₂.ne.symm
              · exact hm2b
              · exact absurd (φ.injective (hm2c.trans hφu₃.symm)) fun h ↦ hnu₁₃ (by rwa [← h])
            rw [hAm_eq] at hyAm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyAm
            rcases hyAm with rfl | rfl | rfl <;> assumption
          · obtain ⟨p, hp_prev, _, hp_adj, hp_inj⟩ := hstar
            have hp_fix : φ p = p := hfix_prev p hp_prev
            have hφyAm : φ y ∈ Am := hmapAm y hyAm
            have h₁ : G.Adj p (φ y) := hp_adj (φ y) hφyAm
            have h₂ : G.Adj p y := hp_adj y hyAm
            have ho : st.c ⟨(p, φ y), h₁⟩ = st.c ⟨(p, y), h₂⟩ := by
              refine Eq.trans ?_ (hφ h₂)
              exact congrArg st.c (Subtype.ext (Prod.ext hp_fix.symm rfl))
            have hi : st.c ⟨(φ y, p), h₁.symm⟩ = st.c ⟨(y, p), h₂.symm⟩ := by
              refine Eq.trans ?_ (hφ h₂.symm)
              exact congrArg st.c (Subtype.ext (Prod.ext rfl hp_fix.symm))
            exact hp_inj (φ y) hφyAm y hyAm h₁ h₂ ho hi
    exact hstage_ind st.numStages le_rfl z
      (Finset.mem_filter.mpr ⟨memS z, st.stageOf_le z (memS z)⟩)

theorem BFSState4.distTypeIArcColorable_of_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st₀ : BFSState4 G w)
    (hstep : ∀ st : BFSState4 G w, st.S ≠ Finset.univ →
      ∃ st' : BFSState4 G w, #st.S < #st'.S) :
    G.toDigraph.DistTypeIArcColorable 4 := by
  have hind : ∀ rem : ℕ, ∀ st : BFSState4 G w, Fintype.card V - #st.S ≤ rem →
      ∃ st_f : BFSState4 G w, st_f.S = Finset.univ := by
    intro rem
    induction rem with
    | zero =>
      intro st hrem
      have hle := st.S.card_le_univ
      exact ⟨st, Finset.eq_univ_of_card st.S (by omega)⟩
    | succ rem ih =>
      intro st hrem
      by_cases hS : st.S = Finset.univ
      · exact ⟨st, hS⟩
      · obtain ⟨st', hlt⟩ := hstep st hS
        have hle := st'.S.card_le_univ
        exact ih st' (by omega)
  obtain ⟨st_f, hS⟩ := hind (Fintype.card V - #st₀.S) st₀ le_rfl
  exact st_f.distTypeIArcColorable_of_univ hS

/-- Construct the next BFS stage slice `(NL, A)` for `st` when `st.S ≠ Finset.univ`. -/
noncomputable def BFSState4.nextSlice {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (hG : G.Connected) (hS : st.S ≠ Finset.univ) :
    BFSStageSlice G w st.S :=
  BFSStageSlice.ofFinset st.w_mem (fun z hz ↦ (st.neighbors_w_S₀ z hz).1) hG hS

theorem sdiff_pair_nonempty4 :
    ∀ M ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
    ∀ L ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      L ≠ M → ((L \ M) ×ˢ (M \ L)).Nonempty := by
  decide

theorem card_compl_prod_four :
    ∀ M ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      #((Finset.univ \ M) ×ˢ M) = 4 := by
  decide

theorem BFSState4.T_nbr_mem_S {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) {t x : V} (ht : t ∈ st.T_init) (htx : G.Adj t x) : x ∈ st.S := by
  have hxN : x ∈ G.neighborFinset w := by
    rw [← (st.T_init_S₀ t ht).2]; exact (G.mem_neighborFinset t x).mpr htx
  exact (st.neighbors_w_S₀ x hxN).1

theorem BFSState4.NL_notMem_T_init {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (slice : BFSStageSlice G w st.S) {z : V} (hz : z ∈ slice.NL) :
    z ∉ st.T_init := by
  intro hzT
  obtain ⟨u₀, hu₀A⟩ := slice.A_nonempty
  have hu₀_notS : u₀ ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S hu₀A
  have hz_in : z ∈ G.neighborFinset u₀ ∩ st.S :=
    (slice.neighbors_inter_S_eq u₀ hu₀A).symm ▸ hz
  exact hu₀_notS
    (st.T_nbr_mem_S hzT ((G.mem_neighborFinset u₀ z).mp (Finset.mem_inter.mp hz_in).1).symm)

theorem BFSState4.image_NL_subset_nonRootLists4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (slice : BFSStageSlice G w st.S) :
    slice.NL.image st.L ⊆ nonRootLists4 := by
  intro M hM
  obtain ⟨z, hzNL, rfl⟩ := Finset.mem_image.mp hM
  have hzS : z ∈ st.S := slice.NL_subset_S hzNL
  have hz_nonT : z ∈ st.S \ st.T_init :=
    Finset.mem_sdiff.mpr ⟨hzS, st.NL_notMem_T_init slice hzNL⟩
  have hzw : z ≠ w := fun h ↦ slice.w_notMem_NL (h ▸ hzNL)
  obtain ⟨u₀, hu₀A⟩ := slice.A_nonempty
  have hu₀_notS : u₀ ∉ st.S := Finset.disjoint_left.mp slice.disjoint_A_S hu₀A
  have hzu₀ : u₀ ∈ G.neighborFinset z := by
    have hz_in : z ∈ G.neighborFinset u₀ ∩ st.S :=
      (slice.neighbors_inter_S_eq u₀ hu₀A).symm ▸ hzNL
    exact (G.mem_neighborFinset z u₀).mpr
      ((G.mem_neighborFinset u₀ z).mp (Finset.mem_inter.mp hz_in).1).symm
  have hne_root : st.L z ≠ rootList 4 := fun hroot ↦
    hu₀_notS ((st.root_unique z hz_nonT hzw hroot).1 hzu₀)
  exact mem_nonRootLists4_iff.mpr ⟨st.card_L z hz_nonT, hne_root⟩

theorem BFSState4.lt_card_union_A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (slice : BFSStageSlice G w st.S) :
    #st.S < #(st.S ∪ slice.A) := by
  rw [Finset.card_union_of_disjoint slice.disjoint_A_S.symm]
  have hpos : 0 < #slice.A := Finset.card_pos.mpr slice.A_nonempty
  omega

end Papers.arxiv_2506_13979
