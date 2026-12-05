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
public import Papers.arxiv_2506_13979.DegreeThree

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Distinguishing Type I Arc-Colourings for Maximum Degree `4`

This module completes the `Δ ∈ {3, 4}` (`k = 4`) regime by proving that every connected symmetric
digraph of maximum degree `4` admits a distinguishing proper arc-colouring of type I with `4`
colours, combining Stage-0 true-twin classification with the stage-tracked arc-recolouring engine
for `Δ = 4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_13979.distTypeIArcColorable_four_of_maxDegree_eq_four`
- `Papers.arxiv_2506_13979.distTypeIArcColorable_four_of_maxDegree_three_or_four`
- `Papers.arxiv_2506_13979.distTypeIArcChromaticIndex_le_of_maxDegree_three_or_four`
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2506_13979

/-! ### Stage-0 initialization for `#T ≤ 1` and `#T = 2` -/

private noncomputable def initTwinsLeOne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree = 4) {w : V}
    (hw : G.degree w = 4)
    (hT1 : #(Finset.univ.filter (fun u ↦ u ≠ w ∧ G.neighborFinset u = G.neighborFinset w)) ≤ 1) :
    BFSState4 G w := by
  let st₀ : BFSState G 4 w :=
    BFSState.init G (hw.trans hΔ.symm) (by omega) (by omega) (by omega)
  have hS₀ : st₀.S = insert w (G.neighborFinset w) := BFSState.init_S G _ _ _ _
  refine
    { numStages := 0, S := st₀.S, T_init := ∅, stageOf := fun _ ↦ 0, L := st₀.L, c := st₀.c,
      stageOf_le := fun _ _ ↦ le_rfl, w_mem := st₀.w_mem, w_stage := rfl,
      neighbors_w_S₀ := fun z hz ↦ ⟨st₀.neighbors_w_subset hz, rfl⟩,
      T_init_sub := Finset.empty_subset _, w_notMem_T := Finset.notMem_empty _,
      T_init_card := Or.inl rfl, T_init_S₀ := fun _ ht ↦ absurd ht (Finset.notMem_empty _),
      stageOf_zero := fun z hz _ ↦
        (Finset.mem_insert.mp (hS₀ ▸ hz)).elim (Or.inl ·) (Or.inr ∘ Or.inr),
      twins_handled := Or.inl hT1,
      card_L := fun x hx ↦ st₀.card_L x (Finset.mem_sdiff.mp hx).1,
      mem_sdiff_nonT := fun x y hx hy hxy ↦ st₀.mem_sdiff
        (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy,
      mem_T_sdiff := fun _ _ ht ↦ absurd ht (Finset.notMem_empty _),
      disjoint_T_colors := fun _ ht ↦ absurd ht (Finset.notMem_empty _),
      not_T_in_root := fun _ ht ↦ absurd ht (Finset.notMem_empty _),
      w_list := st₀.w_list, w_incoming := st₀.w_incoming, w_pairs_inj := st₀.w_pairs_inj,
      root_unique := fun x hx hxw hLx ↦ by
        exfalso
        have hxN : x ∈ G.neighborFinset w :=
          (Finset.mem_insert.mp (hS₀ ▸ (Finset.mem_sdiff.mp hx).1)).resolve_left hxw
        have hmem := st₀.mem_sdiff st₀.w_mem (Finset.mem_sdiff.mp hx).1
          ((G.mem_neighborFinset w x).mp hxN)
        rw [hLx, st₀.w_list, Finset.sdiff_self] at hmem; exact Finset.notMem_empty _ hmem,
      fixes_S₀ := fun φ hφw hpres x hx ↦ by
        have hfilt : st₀.S.filter (fun _ ↦ (0 : ℕ) = 0) = st₀.S := by ext q; simp
        rw [hfilt] at hx hpres; exact st₀.fixes_S φ hφw hpres x hx,
      stage_card_le := fun _ h1 h2 ↦ by omega, stage_has_prev_nbr := fun _ _ h1 ↦ by omega,
      stage_map_mem := fun _ h1 h2 ↦ by omega, stage_fix := fun _ h1 h2 ↦ by omega }

private abbrev StageFixExcept {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S T_init : Finset V) (stageOf : V → ℕ) (c : G.toDigraph.arcSet → Fin 4)
    (m : ℕ) (bad : Option V) : Prop :=
  #(S.filter (fun y ↦ stageOf y = m)) ≤ 1 ∨
  (∃ u₁ u₂ u₃ : V, S.filter (fun y ↦ stageOf y = m) = {u₁, u₂, u₃} ∧
    G.Adj u₁ u₂ ∧ ¬ G.Adj u₁ u₃ ∧ ¬ G.Adj u₂ u₃) ∨
  (∃ p ∈ S.filter (fun y ↦ stageOf y < m), p ∉ T_init ∧ (bad.elim True (p ≠ ·)) ∧
    (∀ u ∈ S.filter (fun y ↦ stageOf y = m), G.Adj p u) ∧
    ∀ u₁ ∈ S.filter (fun y ↦ stageOf y = m), ∀ u₂ ∈ S.filter (fun y ↦ stageOf y = m),
      ∀ h₁ : G.Adj p u₁, ∀ h₂ : G.Adj p u₂,
        c ⟨(p, u₁), h₁⟩ = c ⟨(p, u₂), h₂⟩ →
        c ⟨(u₁, p), h₁.symm⟩ = c ⟨(u₂, p), h₂.symm⟩ → u₁ = u₂)

private lemma exists_initTwinsTwo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree = 4) {w : V}
    (hw : G.degree w = 4)
    (hT2 : #(Finset.univ.filter (fun u ↦ u ≠ w ∧ G.neighborFinset u = G.neighborFinset w)) = 2) :
    Nonempty (BFSState4 G w) := by
  set Right := G.neighborFinset w
  set T := Finset.univ.filter (fun u ↦ u ≠ w ∧ G.neighborFinset u = Right)
  have hw_notT : w ∉ T := by simp [T]
  obtain ⟨t₁, t₂, ht_ne, hT_eq⟩ := Finset.card_eq_two.mp hT2
  have hcardR : #Right = 4 := by rw [G.card_neighborFinset_eq_degree, hw]
  set Left := insert w T
  have hcardL : #Left = 3 := by rw [Finset.card_insert_of_notMem hw_notT, hT2]
  have hdisj : Disjoint Left Right := Finset.disjoint_left.mpr fun u huL huR ↦ by
    rcases Finset.mem_insert.mp huL with rfl | huT
    · exact G.notMem_neighborFinset_self _ huR
    · exact G.notMem_neighborFinset_self u ((Finset.mem_filter.mp huT).2.2.symm ▸ huR)
  have hdegR : ∀ x ∈ Right, #(G.neighborFinset x ∩ Right) ≤ 1 := fun x hxR ↦ by
    have hLsub : Left ⊆ G.neighborFinset x := fun u huL ↦ (G.mem_neighborFinset x u).mpr <| by
      rcases Finset.mem_insert.mp huL with rfl | huT
      · exact ((G.mem_neighborFinset _ x).mp hxR).symm
      · exact ((G.mem_neighborFinset u x).mp ((Finset.mem_filter.mp huT).2.2 ▸ hxR)).symm
    have hle := Finset.card_le_card (Finset.union_subset (s := Left)
      (t := G.neighborFinset x ∩ Right) hLsub Finset.inter_subset_left)
    rw [Finset.card_union_of_disjoint (hdisj.mono_right Finset.inter_subset_right),
      hcardL, G.card_neighborFinset_eq_degree] at hle
    have hdx := (G.degree_le_maxDegree x).trans hΔ.le; omega
  obtain ⟨e, he_edges, he_imp⟩ := order_neighbors_matching hcardR hdegR
  let b₀₁ : Bool := decide (G.Adj (e 0).1 (e 1).1)
  let b₂₃ : Bool := decide (G.Adj (e 2).1 (e 3).1)
  have hb_imp : b₂₃ = true → b₀₁ = true := by
    simp only [b₀₁, b₂₃, decide_eq_true_eq]; exact he_imp
  let S₀ := Left ∪ Right
  let L₀ : V → Finset (Fin 4) := fun v ↦
    if v = w then rootList 4
    else if hv : v ∈ Right then twinsRList b₀₁ b₂₃ (e.symm ⟨v, hv⟩) else ∅
  have hL₀_w : L₀ w = rootList 4 := by simp [L₀]
  have hR_not_w : ∀ v ∈ Right, v ≠ w := fun v hv h ↦ G.notMem_neighborFinset_self v (h ▸ hv)
  have hL₀_R : ∀ v (hv : v ∈ Right), L₀ v = twinsRList b₀₁ b₂₃ (e.symm ⟨v, hv⟩) :=
    fun v hv ↦ by simp [L₀, hR_not_w v hv, hv]
  let c₀ : G.toDigraph.arcSet → Fin 4 := fun a ↦
    if a.1.1 = w then if hv : a.1.2 ∈ Right then twinsWOut (e.symm ⟨a.1.2, hv⟩) else 0
    else if a.1.2 = w then if hu : a.1.1 ∈ Right then twinsWIn (e.symm ⟨a.1.1, hu⟩) else 0
    else if a.1.1 ∈ T then
      if hv : a.1.2 ∈ Right then twinsTOut b₀₁ (decide (a.1.1 = t₂)) (e.symm ⟨a.1.2, hv⟩) else 0
    else if a.1.2 ∈ T then if hu : a.1.1 ∈ Right then twinsTIn b₂₃ (e.symm ⟨a.1.1, hu⟩) else 0
    else if hu : a.1.1 ∈ Right then
      if hv : a.1.2 ∈ Right then twinsRArc (e.symm ⟨a.1.1, hu⟩) (e.symm ⟨a.1.2, hv⟩) else 0
    else 0
  have hT_not_w : ∀ t ∈ T, t ≠ w := fun t ht ↦ (Finset.mem_filter.mp ht).2.1
  have hR_not_T : ∀ v ∈ Right, v ∉ T := fun v hv hvT ↦
    Finset.disjoint_right.mp hdisj hv (Finset.mem_insert_of_mem hvT)
  have hS₀_sdiff_T : S₀ \ T = insert w Right := by
    ext v; simp only [S₀, Left, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
    exact ⟨fun ⟨h, hnT⟩ ↦ h.elim (fun h' ↦ h'.elim Or.inl (fun hvT ↦ absurd hvT hnT)) Or.inr,
      fun h ↦ h.elim (fun hvw ↦ ⟨Or.inl (Or.inl hvw), hvw ▸ hw_notT⟩)
        fun hvR ↦ ⟨Or.inr hvR, hR_not_T v hvR⟩⟩
  have hc₀_w_out : ∀ v (hv : G.Adj w v), c₀ ⟨(w, v), hv⟩ =
      twinsWOut (e.symm ⟨v, (G.mem_neighborFinset w v).mpr hv⟩) := fun v hv ↦ by
    have hvR : v ∈ Right := (G.mem_neighborFinset w v).mpr hv; simp [c₀, hvR]
  have hc₀_w_in : ∀ u (hu : G.Adj u w), c₀ ⟨(u, w), hu⟩ =
      twinsWIn (e.symm ⟨u, (G.mem_neighborFinset w u).mpr hu.symm⟩) := fun u hu ↦ by
    have huR : u ∈ Right := (G.mem_neighborFinset w u).mpr hu.symm; simp [c₀, hu.ne, huR]
  have hc₀_T_out : ∀ t ∈ T, ∀ v (hv : v ∈ Right) (htv : G.Adj t v),
      c₀ ⟨(t, v), htv⟩ = twinsTOut b₀₁ (decide (t = t₂)) (e.symm ⟨v, hv⟩) :=
    fun t ht v hv _ ↦ by simp [c₀, hT_not_w t ht, hR_not_w v hv, ht, hv]
  have hc₀_T_in : ∀ t ∈ T, ∀ u (hu : u ∈ Right) (hut : G.Adj u t),
      c₀ ⟨(u, t), hut⟩ = twinsTIn b₂₃ (e.symm ⟨u, hu⟩) :=
    fun t ht u hu _ ↦ by simp [c₀, hR_not_w u hu, hT_not_w t ht, hR_not_T u hu, ht, hu]
  have hw_pairs : ∀ ⦃u₁ u₂ : V⦄ (h₁ : G.Adj w u₁) (h₂ : G.Adj w u₂),
      c₀ ⟨(w, u₁), h₁⟩ = c₀ ⟨(w, u₂), h₂⟩ →
      c₀ ⟨(u₁, w), h₁.symm⟩ = c₀ ⟨(u₂, w), h₂.symm⟩ → u₁ = u₂ := fun u₁ u₂ h₁ h₂ ho hi ↦ by
    rw [hc₀_w_out u₁ h₁, hc₀_w_out u₂ h₂] at ho
    rw [hc₀_w_in u₁ h₁.symm, hc₀_w_in u₂ h₂.symm] at hi
    exact congrArg Subtype.val (e.symm.injective (twins_w_pairs_inj _ _ ho hi))
  refine ⟨{
    numStages := 0, S := S₀, T_init := T, stageOf := fun _ ↦ 0, L := L₀, c := c₀,
    stageOf_le := fun _ _ ↦ le_rfl,
    w_mem := Finset.mem_union_left _ (Finset.mem_insert_self _ _), w_stage := rfl,
    neighbors_w_S₀ := fun z hz ↦ ⟨Finset.mem_union_right _ hz, rfl⟩,
    T_init_sub := fun t ht ↦ Finset.mem_union_left _ (Finset.mem_insert_of_mem ht),
    w_notMem_T := hw_notT, T_init_card := Or.inr hT2,
    T_init_S₀ := fun t ht ↦ ⟨rfl, (Finset.mem_filter.mp ht).2.2⟩,
    stageOf_zero := fun z hz _ ↦ (Finset.mem_union.mp hz).elim
      (fun hzL ↦ (Finset.mem_insert.mp hzL).elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
    twins_handled := Or.inr fun u huw huN ↦ Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, huN⟩)),
    card_L := fun x hx ↦ by
      rcases Finset.mem_insert.mp (hS₀_sdiff_T ▸ hx) with rfl | hxR
      · rw [hL₀_w, card_rootList]
      · rw [hL₀_R x hxR]; exact twins_card_rList b₀₁ b₂₃ _,
    mem_sdiff_nonT := fun x y hx hy hxy ↦ by
      rw [hS₀_sdiff_T] at hx hy
      rcases Finset.mem_insert.mp hx with rfl | hxR <;>
      rcases Finset.mem_insert.mp hy with rfl | hyR
      · exact absurd hxy (G.loopless.irrefl _)
      · rw [hc₀_w_out y hxy, hL₀_w, hL₀_R y hyR, rootList_four_eq]; exact twins_wOut_mem b₀₁ b₂₃ _
      · rw [hc₀_w_in x hxy, hL₀_w, hL₀_R x hxR, rootList_four_eq]; exact twins_wIn_mem b₀₁ b₂₃ _
      · have hc_eq : c₀ ⟨(x, y), hxy⟩ = twinsRArc (e.symm ⟨x, hxR⟩) (e.symm ⟨y, hyR⟩) := by
          simp [c₀, hR_not_w x hxR, hR_not_w y hyR, hR_not_T x hxR, hR_not_T y hyR, hxR, hyR]
        rw [hc_eq, hL₀_R x hxR, hL₀_R y hyR]
        set i := e.symm ⟨x, hxR⟩; set j := e.symm ⟨y, hyR⟩
        have he_ij : G.Adj (e i).1 (e j).1 := by simp [i, j, hxy]
        have hne_ij : i ≠ j := fun h ↦ G.loopless.irrefl _ (h ▸ he_ij)
        rcases he_edges i j he_ij with hp01 | hp23
        · have hb1 : b₀₁ = true := by
            simp only [b₀₁, decide_eq_true_eq]; clear_value i j
            fin_cases i <;> fin_cases j <;>
              first | exact he_ij | exact he_ij.symm | exact absurd hp01 (by decide)
          rw [hb1]; exact twins_rArc_01 b₂₃ i j hne_ij hp01
        · have hb2 : b₂₃ = true := by
            simp only [b₂₃, decide_eq_true_eq]; clear_value i j
            fin_cases i <;> fin_cases j <;>
              first | exact he_ij | exact he_ij.symm | exact absurd hp23 (by decide)
          rw [hb_imp hb2, hb2]; exact twins_rArc_23 i j hne_ij hp23,
    mem_T_sdiff := fun t y ht _ hty ↦ by
      have hyR : y ∈ Right := (Finset.mem_filter.mp ht).2.2 ▸ (G.mem_neighborFinset t y).mpr hty
      rw [hc₀_T_out t ht y hyR hty, hc₀_T_in t ht y hyR hty.symm, hL₀_R y hyR]
      exact twins_T_sdiff b₀₁ b₂₃ _ _ hb_imp,
    disjoint_T_colors := fun t ht x y hxt hty ↦ by
      have hxR := (Finset.mem_filter.mp ht).2.2 ▸ (G.mem_neighborFinset t x).mpr hxt.symm
      have hyR := (Finset.mem_filter.mp ht).2.2 ▸ (G.mem_neighborFinset t y).mpr hty
      rw [hc₀_T_in t ht x hxR hxt, hc₀_T_out t ht y hyR hty]
      exact twins_T_disjoint b₀₁ b₂₃ _ _ _ hb_imp,
    not_T_in_root := fun t ht ↦ ⟨3, by rw [rootList_four_eq]; decide, fun x hxt ↦ by
      rw [hc₀_T_in t ht x ((Finset.mem_filter.mp ht).2.2 ▸
        (G.mem_neighborFinset t x).mpr hxt.symm) hxt]
      exact twins_TIn_ne_three b₂₃ _⟩,
    w_list := hL₀_w,
    w_incoming := fun col hcol ↦ by
      rw [rootList_four_eq] at hcol; rcases Finset.mem_insert.mp hcol with rfl | hcol
      · have h0 : G.Adj w (e 0).1 := (G.mem_neighborFinset w (e 0).1).mp (e 0).2
        refine ⟨(e 0).1, h0, ?_⟩
        rw [hc₀_w_in (e 0).1 h0.symm]; change twinsWIn (e.symm (e 0)) = 2
        rw [e.symm_apply_apply]; exact twinsWIn_zero
      · rcases Finset.mem_singleton.mp hcol with rfl
        have h2 : G.Adj w (e 2).1 := (G.mem_neighborFinset w (e 2).1).mp (e 2).2
        refine ⟨(e 2).1, h2, ?_⟩
        rw [hc₀_w_in (e 2).1 h2.symm]; change twinsWIn (e.symm (e 2)) = 3
        rw [e.symm_apply_apply]; exact twinsWIn_two,
    w_pairs_inj := hw_pairs,
    root_unique := fun x hx hxw hLx ↦ by
      exfalso; rw [hS₀_sdiff_T] at hx
      rw [hL₀_R x ((Finset.mem_insert.mp hx).resolve_left hxw), rootList_four_eq] at hLx
      exact twins_rList_ne_root b₀₁ b₂₃ _ hLx,
    fixes_S₀ := fun φ hφw hpres x hx ↦ by
      have hfilt : S₀.filter (fun _ ↦ (0 : ℕ) = 0) = S₀ := by ext q; simp
      rw [hfilt] at hx hpres
      have hwS₀ : w ∈ S₀ := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      have hφwS₀ : φ w ∈ S₀ := by rwa [hφw]
      have hfixR : ∀ z ∈ Right, φ z = z := fun z hzR ↦ by
        have hwz := (G.mem_neighborFinset w z).mp hzR
        have hwφz : G.Adj w (φ z) := hφw ▸ φ.map_rel_iff.mpr hwz
        have hzS₀ : z ∈ S₀ := Finset.mem_union_right _ hzR
        have hφzS₀ : φ z ∈ S₀ := Finset.mem_union_right _ ((G.mem_neighborFinset w _).mpr hwφz)
        have ho_eq : c₀ ⟨(w, φ z), hwφz⟩ = c₀ ⟨(w, z), hwz⟩ :=
          (Subtype.ext (Prod.ext hφw.symm rfl) :
            (⟨(w, φ z), hwφz⟩ : G.toDigraph.arcSet) = ⟨(φ w, φ z), φ.map_rel_iff.mpr hwz⟩) ▸
              hpres hwS₀ hzS₀ hφwS₀ hφzS₀ hwz
        have hi_eq : c₀ ⟨(φ z, w), hwφz.symm⟩ = c₀ ⟨(z, w), hwz.symm⟩ :=
          (Subtype.ext (Prod.ext rfl hφw.symm) :
            (⟨(φ z, w), hwφz.symm⟩ : G.toDigraph.arcSet) =
              ⟨(φ z, φ w), φ.map_rel_iff.mpr hwz.symm⟩) ▸ hpres hzS₀ hwS₀ hφzS₀ hφwS₀ hwz.symm
        exact hw_pairs hwφz hwz ho_eq hi_eq
      rcases Finset.mem_union.mp hx with hxL | hxR
      · rcases Finset.mem_insert.mp hxL with rfl | hxT
        · exact hφw
        · have hφx_ne_w : φ x ≠ w := fun h ↦
            (Finset.mem_filter.mp hxT).2.1 (φ.injective (h.trans hφw.symm))
          have hφx_nbr : G.neighborFinset (φ x) = Right := by
            ext z; rw [G.mem_neighborFinset]; refine ⟨fun hadj ↦ ?_, fun hzR ↦ ?_⟩
            · have hzR : φ.symm z ∈ Right := by
                rw [← (Finset.mem_filter.mp hxT).2.2, G.mem_neighborFinset]
                simpa using (φ.symm.map_rel_iff.mpr hadj : G.Adj (φ.symm (φ x)) (φ.symm z))
              rwa [(φ.apply_symm_apply z).symm.trans (hfixR (φ.symm z) hzR)]
            · simpa [hfixR z hzR] using φ.map_rel_iff.mpr
                ((G.mem_neighborFinset x z).mp ((Finset.mem_filter.mp hxT).2.2.symm ▸ hzR))
          have hφxT : φ x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφx_ne_w, hφx_nbr⟩
          have hx1R : (e 1).1 ∈ Right := (e 1).2
          have hx_adj1 : G.Adj x (e 1).1 :=
            (G.mem_neighborFinset x _).mp ((Finset.mem_filter.mp hxT).2.2.symm ▸ hx1R)
          have hφx_adj1 : G.Adj (φ x) (e 1).1 :=
            (G.mem_neighborFinset (φ x) _).mp (hφx_nbr.symm ▸ hx1R)
          have hc_pres : c₀ ⟨(φ x, (e 1).1), hφx_adj1⟩ = c₀ ⟨(x, (e 1).1), hx_adj1⟩ := by
            have hφ1S₀ : φ (e 1).1 ∈ S₀ := by
              rw [hfixR (e 1).1 hx1R]; exact Finset.mem_union_right _ hx1R
            exact (Subtype.ext (Prod.ext rfl (hfixR (e 1).1 hx1R).symm) :
              (⟨(φ x, (e 1).1), hφx_adj1⟩ : G.toDigraph.arcSet) =
                ⟨(φ x, φ (e 1).1), φ.map_rel_iff.mpr hx_adj1⟩) ▸
                hpres (Finset.mem_union_left _ (Finset.mem_insert_of_mem hxT))
                  (Finset.mem_union_right _ hx1R)
                  (Finset.mem_union_left _ (Finset.mem_insert_of_mem hφxT)) hφ1S₀ hx_adj1
          rw [hc₀_T_out (φ x) hφxT (e 1).1 hx1R hφx_adj1,
            hc₀_T_out x hxT (e 1).1 hx1R hx_adj1, e.symm_apply_apply 1] at hc_pres
          rw [hT_eq] at hxT hφxT; simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hφxT
          rcases hxT with rfl | rfl <;> rcases hφxT with h1 | h2
          · exact h1
          · exfalso; rw [h2] at hc_pres; simp only [ht_ne, decide_false, decide_true] at hc_pres
            exact twins_tOut_diff b₀₁ hc_pres.symm
          · exfalso; rw [h1] at hc_pres; simp only [ht_ne, decide_false, decide_true] at hc_pres
            exact twins_tOut_diff b₀₁ hc_pres
          · exact h2
      · exact hfixR x hxR,
    stage_card_le := fun _ h1 h2 ↦ by omega, stage_has_prev_nbr := fun _ _ h1 ↦ by omega,
    stage_map_mem := fun _ h1 h2 ↦ by omega, stage_fix := fun _ h1 h2 ↦ by omega }⟩

/-! ### Stage extension without modifying `S` (`extendKeepS`) and easy cases -/

private noncomputable def BFSState4.extendCore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (slice : BFSStageSlice G w st.S) (hA3 : #slice.A ≤ 3)
    (L_mid L_A : V → Finset (Fin 4))
    (c_mid : G.toDigraph.arcSet → Fin 4) (c_out c_in : V → V → Fin 4)
    (hcard_mid : ∀ x ∈ st.S \ st.T_init, #(L_mid x) = 2)
    (hcard_A : ∀ u ∈ slice.A, #(L_A u) = 2)
    (hne_root_A : ∀ u ∈ slice.A, L_A u ≠ rootList 4)
    (hcmid_sdiff : ∀ ⦃x y : V⦄, x ∈ st.S \ st.T_init → y ∈ st.S \ st.T_init → (hxy : G.Adj x y) →
      c_mid ⟨(x, y), hxy⟩ ∈ L_mid y \ L_mid x)
    (hcmid_T_sdiff : ∀ ⦃t y : V⦄, t ∈ st.T_init → y ∈ st.S \ st.T_init → (hty : G.Adj t y) →
      c_mid ⟨(t, y), hty⟩ ∈ L_mid y ∧ c_mid ⟨(y, t), hty.symm⟩ ∉ L_mid y)
    (hcmid_T_disj : ∀ t ∈ st.T_init, ∀ ⦃x y : V⦄ (hxt : G.Adj x t) (hty : G.Adj t y),
      c_mid ⟨(x, t), hxt⟩ ≠ c_mid ⟨(t, y), hty⟩)
    (hcmid_T_nroot : ∀ t ∈ st.T_init, ∃ col ∈ rootList 4, ∀ x (hxt : G.Adj x t),
      c_mid ⟨(x, t), hxt⟩ ≠ col)
    (hw_list : L_mid w = rootList 4)
    (hcmid_w_in : ∀ col ∈ rootList 4, ∃ u, ∃ hwu : G.Adj w u, c_mid ⟨(u, w), hwu.symm⟩ = col)
    (hcmid_w_inj : ∀ ⦃u₁ u₂ : V⦄ (h₁ : G.Adj w u₁) (h₂ : G.Adj w u₂),
      c_mid ⟨(w, u₁), h₁⟩ = c_mid ⟨(w, u₂), h₂⟩ →
      c_mid ⟨(u₁, w), h₁.symm⟩ = c_mid ⟨(u₂, w), h₂.symm⟩ → u₁ = u₂)
    (hc_out : ∀ z ∈ slice.NL, ∀ u ∈ slice.A, c_out z u ∈ L_A u \ L_mid z)
    (hc_in : ∀ z ∈ slice.NL, ∀ u ∈ slice.A, c_in u z ∈ L_mid z \ L_A u)
    (hadj_A : ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A, G.Adj u₁ u₂ → L_A u₁ ≠ L_A u₂)
    (hcmid_S₀ : ∀ ⦃x y : V⦄, x ∈ st.S.filter (fun z ↦ st.stageOf z = 0) →
      y ∈ st.S.filter (fun z ↦ st.stageOf z = 0) → (hxy : G.Adj x y) →
      c_mid ⟨(x, y), hxy⟩ = st.c ⟨(x, y), hxy⟩)
    (hcmid_stage_fix : ∀ m, 1 ≤ m → m ≤ st.numStages →
      StageFixExcept G st.S st.T_init st.stageOf c_mid m none)
    (hfix_mode :
      #slice.A ≤ 1 ∨
      (∃ u₁ u₂ u₃ : V, slice.A = {u₁, u₂, u₃} ∧
        G.Adj u₁ u₂ ∧ ¬ G.Adj u₁ u₃ ∧ ¬ G.Adj u₂ u₃) ∨
      (∃ p ∈ slice.NL, ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A,
        c_out p u₁ = c_out p u₂ → c_in u₁ p = c_in u₂ p → u₁ = u₂))
    (hroot_mid : ∀ x ∈ st.S \ st.T_init, x ≠ w → L_mid x = rootList 4 →
      G.neighborFinset x ⊆ st.S ∪ slice.A ∧
      ((∃ y₁ ∈ st.S \ st.T_init, ∃ y₂ ∈ st.S \ st.T_init, ∃ h₁ : G.Adj x y₁, ∃ h₂ : G.Adj x y₂,
          y₁ ≠ y₂ ∧ 3 ≤ #(G.neighborFinset y₁ ∩ st.S) ∧ 3 ≤ #(G.neighborFinset y₂ ∩ st.S) ∧
          c_mid ⟨(x, y₁), h₁⟩ = c_mid ⟨(x, y₂), h₂⟩ ∧
          c_mid ⟨(y₁, x), h₁.symm⟩ = c_mid ⟨(y₂, x), h₂.symm⟩) ∨
       (x ∈ slice.NL ∧ 2 ≤ #slice.A ∧ 3 ≤ #slice.NL ∧
          ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A, c_out x u₁ = c_out x u₂ ∧ c_in u₁ x = c_in u₂ x))) :
    BFSState4 G w := by
  let S' := st.S ∪ slice.A
  let stageOf' : V → ℕ := fun x ↦ if x ∈ st.S then st.stageOf x else st.numStages + 1
  let L' : V → Finset (Fin 4) := fun x ↦ if x ∈ st.S then L_mid x else L_A x
  let c' : G.toDigraph.arcSet → Fin 4 := fun e ↦
    if e.1.1 ∈ st.S ∧ e.1.2 ∈ st.S then c_mid e
    else if e.1.1 ∈ slice.NL ∧ e.1.2 ∈ slice.A then c_out e.1.1 e.1.2
    else if e.1.1 ∈ slice.A ∧ e.1.2 ∈ slice.NL then c_in e.1.1 e.1.2
    else if hne : (L' e.1.2 \ L' e.1.1).Nonempty then hne.choose else 0
  have hA_notS : ∀ u ∈ slice.A, u ∉ st.S :=
    fun u hu ↦ Finset.disjoint_left.mp slice.disjoint_A_S hu
  have hT_no_adj_A : ∀ t ∈ st.T_init, ∀ u ∈ slice.A, ¬ G.Adj t u :=
    fun t ht u hu htu ↦ hA_notS u hu (st.T_nbr_mem_S ht htu)
  have hc'_SS : ∀ ⦃x y : V⦄, x ∈ st.S → y ∈ st.S → (hxy : G.Adj x y) →
      c' ⟨(x, y), hxy⟩ = c_mid ⟨(x, y), hxy⟩ := fun x y hx hy hxy ↦ by simp [c', hx, hy]
  have hfilt_eq : ∀ m ≤ st.numStages,
      S'.filter (fun z ↦ stageOf' z = m) = st.S.filter (fun z ↦ st.stageOf z = m) := fun m hm ↦ by
    ext z; by_cases hzS : z ∈ st.S <;> simp [S', stageOf', hzS]; omega
  have hfilt_lt : ∀ m ≤ st.numStages,
      S'.filter (fun z ↦ stageOf' z < m) = st.S.filter (fun z ↦ st.stageOf z < m) := fun m hm ↦ by
    ext z; by_cases hzS : z ∈ st.S <;> simp [S', stageOf', hzS]; omega
  have hfilt_top : S'.filter (fun z ↦ stageOf' z = st.numStages + 1) = slice.A := by
    ext z; simp only [S', stageOf', Finset.mem_filter, Finset.mem_union]
    by_cases hzS : z ∈ st.S
    · have := st.stageOf_le z hzS; have hnzA : z ∉ slice.A := fun h ↦ hA_notS z h hzS
      simp [hzS, hnzA]; omega
    · simp [hzS]
  have hfilt_lt_top : S'.filter (fun z ↦ stageOf' z < st.numStages + 1) = st.S := by
    ext z; by_cases hzS : z ∈ st.S
    · have := st.stageOf_le z hzS; simp [S', stageOf', hzS]; omega
    · simp [S', stageOf', hzS]
  refine
    { numStages := st.numStages + 1, S := S', T_init := st.T_init, stageOf := stageOf',
      L := L', c := c',
      stageOf_le := fun x _ ↦ by
        by_cases hxS : x ∈ st.S
        · have := st.stageOf_le x hxS; simp [stageOf', hxS]; omega
        · simp [stageOf', hxS],
      w_mem := Finset.mem_union_left _ st.w_mem,
      w_stage := by simp [stageOf', st.w_mem, st.w_stage],
      neighbors_w_S₀ := fun z hz ↦
        let ⟨hzS, hz0⟩ := st.neighbors_w_S₀ z hz
        ⟨Finset.mem_union_left _ hzS, by simp [stageOf', hzS, hz0]⟩,
      T_init_sub := fun t ht ↦ Finset.mem_union_left _ (st.T_init_sub ht),
      w_notMem_T := st.w_notMem_T, T_init_card := st.T_init_card,
      T_init_S₀ := fun t ht ↦
        ⟨by simp [stageOf', st.T_init_sub ht, (st.T_init_S₀ t ht).1], (st.T_init_S₀ t ht).2⟩,
      stageOf_zero := fun z _ hz0 ↦ by
        by_cases hzS : z ∈ st.S
        · simp only [stageOf', hzS, ↓reduceIte] at hz0; exact st.stageOf_zero z hzS hz0
        · simp [stageOf', hzS] at hz0,
      twins_handled := st.twins_handled.imp id fun h u huw huN ↦
        Finset.mem_union_left _ (h u huw huN),
      card_L := fun x hx ↦ by
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with hxS | hxA
        · simp [L', hxS, hcard_mid x (Finset.mem_sdiff.mpr ⟨hxS, (Finset.mem_sdiff.mp hx).2⟩)]
        · simp [L', hA_notS x hxA, hcard_A x hxA],
      mem_sdiff_nonT := fun x y hx hy hxy ↦ by
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with hxS | hxA <;>
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hy).1 with hyS | hyA
        · simp only [L', hxS, hyS, ↓reduceIte, hc'_SS hxS hyS hxy]
          exact hcmid_sdiff (Finset.mem_sdiff.mpr ⟨hxS, (Finset.mem_sdiff.mp hx).2⟩)
            (Finset.mem_sdiff.mpr ⟨hyS, (Finset.mem_sdiff.mp hy).2⟩) hxy
        · have hxNL : x ∈ slice.NL := (slice.neighbors_inter_S_eq y hyA).symm ▸
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxS⟩
          simp [L', c', hxS, hA_notS y hyA, hxNL, hyA, hc_out x hxNL y hyA]
        · have hyNL : y ∈ slice.NL := (slice.neighbors_inter_S_eq x hxA).symm ▸
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyS⟩
          have hx_notNL : x ∉ slice.NL := fun h ↦ hA_notS x hxA (slice.NL_subset_S h)
          simp [L', c', hA_notS x hxA, hyS, hx_notNL, hxA, hyNL, hc_in y hyNL x hxA]
        · have hne_sd : (L' y \ L' x).Nonempty := by
            simp only [L', hA_notS x hxA, hA_notS y hyA, ↓reduceIte, Finset.nonempty_iff_ne_empty]
            intro hemp; exact (hadj_A x hxA y hyA hxy).symm (Finset.eq_of_subset_of_card_le
              (Finset.sdiff_eq_empty_iff_subset.mp hemp) (by rw [hcard_A x hxA, hcard_A y hyA]))
          have hx_notNL : x ∉ slice.NL := fun h ↦ hA_notS x hxA (slice.NL_subset_S h)
          have hy_notNL : y ∉ slice.NL := fun h ↦ hA_notS y hyA (slice.NL_subset_S h)
          have hc_eq : c' ⟨(x, y), hxy⟩ = hne_sd.choose := by
            simp [c', hA_notS x hxA, hA_notS y hyA, hx_notNL, hy_notNL, hne_sd]
          exact hc_eq ▸ hne_sd.choose_spec,
      mem_T_sdiff := fun t y ht hy hty ↦ by
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hy).1 with hyS | hyA
        · simp only [L', hyS, ↓reduceIte, hc'_SS (st.T_init_sub ht) hyS hty,
            hc'_SS hyS (st.T_init_sub ht) hty.symm]
          exact hcmid_T_sdiff ht (Finset.mem_sdiff.mpr ⟨hyS, (Finset.mem_sdiff.mp hy).2⟩) hty
        · exact absurd hty (hT_no_adj_A t ht y hyA),
      disjoint_T_colors := fun t ht x y hxt hty ↦ by
        rw [hc'_SS (st.T_nbr_mem_S ht hxt.symm) (st.T_init_sub ht) hxt,
          hc'_SS (st.T_init_sub ht) (st.T_nbr_mem_S ht hty) hty]
        exact hcmid_T_disj t ht hxt hty,
      not_T_in_root := fun t ht ↦ by
        obtain ⟨col, hcol, hno⟩ := hcmid_T_nroot t ht
        refine ⟨col, hcol, fun x hxt ↦ ?_⟩
        rw [hc'_SS (st.T_nbr_mem_S ht hxt.symm) (st.T_init_sub ht) hxt]; exact hno x hxt,
      w_list := by simp [L', st.w_mem, hw_list],
      w_incoming := fun col hcol ↦ by
        obtain ⟨u, hwu, hc_eq⟩ := hcmid_w_in col hcol
        exact ⟨u, hwu, (hc'_SS (st.neighbors_w_S₀ u
          ((G.mem_neighborFinset w u).mpr hwu)).1 st.w_mem hwu.symm).trans hc_eq⟩,
      w_pairs_inj := fun u₁ u₂ h₁ h₂ ho hi ↦ by
        have hu₁S := (st.neighbors_w_S₀ u₁ ((G.mem_neighborFinset w u₁).mpr h₁)).1
        have hu₂S := (st.neighbors_w_S₀ u₂ ((G.mem_neighborFinset w u₂).mpr h₂)).1
        rw [hc'_SS st.w_mem hu₁S h₁, hc'_SS st.w_mem hu₂S h₂] at ho
        rw [hc'_SS hu₁S st.w_mem h₁.symm, hc'_SS hu₂S st.w_mem h₂.symm] at hi
        exact hcmid_w_inj h₁ h₂ ho hi,
      root_unique := fun x hx hxw hLx ↦ by
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with hxS | hxA
        · simp only [L', hxS, ↓reduceIte] at hLx
          obtain ⟨hsub, hcases⟩ :=
            hroot_mid x (Finset.mem_sdiff.mpr ⟨hxS, (Finset.mem_sdiff.mp hx).2⟩) hxw hLx
          rcases hcases with ⟨y₁, hy₁, y₂, hy₂, h₁, h₂, hne, hcard₁, hcard₂, ho, hi⟩ |
            ⟨hxNL, hA2, hNL3, hconst⟩
          · have hy₁S := (Finset.mem_sdiff.mp hy₁).1; have hy₂S := (Finset.mem_sdiff.mp hy₂).1
            refine ⟨hsub,
              y₁, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hy₁S,
                (Finset.mem_sdiff.mp hy₁).2⟩,
              y₂, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hy₂S,
                (Finset.mem_sdiff.mp hy₂).2⟩, h₁, h₂, hne,
              hcard₁.trans (Finset.card_le_card
                (Finset.inter_subset_inter_left Finset.subset_union_left)),
              hcard₂.trans (Finset.card_le_card
                (Finset.inter_subset_inter_left Finset.subset_union_left)), ?_, ?_⟩
            · rw [hc'_SS hxS hy₁S h₁, hc'_SS hxS hy₂S h₂]; exact ho
            · rw [hc'_SS hy₁S hxS h₁.symm, hc'_SS hy₂S hxS h₂.symm]; exact hi
          · obtain ⟨A₂, hA₂_sub, hA₂_card⟩ := Finset.exists_subset_card_eq hA2
            obtain ⟨u₁, u₂, hu_ne, hA₂_eq⟩ := Finset.card_eq_two.mp hA₂_card
            have hu₁A : u₁ ∈ slice.A := hA₂_sub (by rw [hA₂_eq]; simp)
            have hu₂A : u₂ ∈ slice.A := hA₂_sub (by rw [hA₂_eq]; simp)
            have hx_adj : ∀ u ∈ slice.A, G.Adj x u := fun u hu ↦
              ((G.mem_neighborFinset u x).mp (Finset.mem_inter.mp
                ((slice.neighbors_inter_S_eq u hu).symm ▸ hxNL)).1).symm
            have hu_deg3 : ∀ u ∈ slice.A, 3 ≤ #(G.neighborFinset u ∩ S') := fun u hu ↦
              hNL3.trans (Finset.card_le_card <| (slice.neighbors_inter_S_eq u hu) ▸
                Finset.inter_subset_inter_left Finset.subset_union_left)
            have hnNL_A : ∀ u ∈ slice.A, u ∉ slice.NL :=
              fun u hu h ↦ hA_notS u hu (slice.NL_subset_S h)
            obtain ⟨ho_eq, hi_eq⟩ := hconst u₁ hu₁A u₂ hu₂A
            refine ⟨hsub,
              u₁, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hu₁A,
                fun ht ↦ hA_notS u₁ hu₁A (st.T_init_sub ht)⟩,
              u₂, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hu₂A,
                fun ht ↦ hA_notS u₂ hu₂A (st.T_init_sub ht)⟩,
              hx_adj u₁ hu₁A, hx_adj u₂ hu₂A, hu_ne, hu_deg3 u₁ hu₁A, hu_deg3 u₂ hu₂A, ?_, ?_⟩
            · simp [c', hxS, hA_notS u₁ hu₁A, hA_notS u₂ hu₂A, hxNL, hu₁A, hu₂A, ho_eq]
            · simp [c', hxS, hA_notS u₁ hu₁A, hA_notS u₂ hu₂A, hxNL, hu₁A, hu₂A,
                hnNL_A u₁ hu₁A, hnNL_A u₂ hu₂A, hi_eq]
        · simp only [L', hA_notS x hxA, ↓reduceIte] at hLx
          exact absurd hLx (hne_root_A x hxA),
      fixes_S₀ := fun φ hφw hpres x hx ↦ by
        rw [hfilt_eq 0 (Nat.zero_le _)] at hx hpres
        exact st.fixes_S₀ φ hφw (fun a b ha hb hφa hφb hab ↦
          (hcmid_S₀ hφa hφb (φ.map_rel_iff.mpr hab)).symm.trans
            ((hc'_SS (Finset.mem_filter.mp hφa).1 (Finset.mem_filter.mp hφb).1
              (φ.map_rel_iff.mpr hab)).symm.trans ((hpres ha hb hφa hφb hab).trans
                ((hc'_SS (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab).trans
                  (hcmid_S₀ ha hb hab))))) x hx,
      stage_card_le := fun m hm1 hm2 ↦ by
        by_cases hlt : m ≤ st.numStages
        · rw [hfilt_eq m hlt]; exact st.stage_card_le m hm1 hlt
        · have hm_eq : m = st.numStages + 1 := by omega
          subst hm_eq; rw [hfilt_top]; exact hA3,
      stage_has_prev_nbr := fun z hz hz1 ↦ by
        rcases Finset.mem_union.mp hz with hzS | hzA
        · have hz_eq : stageOf' z = st.stageOf z := by simp [stageOf', hzS]
          rw [hz_eq] at hz1 ⊢; rw [hfilt_lt (st.stageOf z) (st.stageOf_le z hzS)]
          exact st.stage_has_prev_nbr z hzS hz1
        · have hz_eq : stageOf' z = st.numStages + 1 := by simp [stageOf', hA_notS z hzA]
          rw [hz_eq, hfilt_lt_top, slice.neighbors_inter_S_eq z hzA]
          exact ⟨slice.v, slice.v_mem_NL⟩,
      stage_map_mem := fun m hm1 hm2 φ hfix u hu ↦ by
        by_cases hlt : m ≤ st.numStages
        · rw [hfilt_eq m hlt] at hu ⊢; rw [hfilt_lt m hlt] at hfix
          exact st.stage_map_mem m hm1 hlt φ hfix u hu
        · have hm_eq : m = st.numStages + 1 := by omega
          subst hm_eq; rw [hfilt_top] at hu ⊢; rw [hfilt_lt_top] at hfix
          exact slice.map_mem_A φ hfix u hu,
      stage_fix := fun m hm1 hm2 ↦ by
        by_cases hlt : m ≤ st.numStages
        · rw [hfilt_eq m hlt, hfilt_lt m hlt]
          rcases hcmid_stage_fix m hm1 hlt with h1 | h2 | ⟨p, hp_prev, hp_nT, _, hp_adj, hp_inj⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · refine Or.inr (Or.inr ⟨p, hp_prev, hp_nT, hp_adj, fun u₁ hu₁ u₂ hu₂ h₁ h₂ ho hi ↦ ?_⟩)
            have hpS := (Finset.mem_filter.mp hp_prev).1
            have hu₁S := (Finset.mem_filter.mp hu₁).1; have hu₂S := (Finset.mem_filter.mp hu₂).1
            rw [hc'_SS hpS hu₁S h₁, hc'_SS hpS hu₂S h₂] at ho
            rw [hc'_SS hu₁S hpS h₁.symm, hc'_SS hu₂S hpS h₂.symm] at hi
            exact hp_inj u₁ hu₁ u₂ hu₂ h₁ h₂ ho hi
        · have hm_eq : m = st.numStages + 1 := by omega
          subst hm_eq; rw [hfilt_top, hfilt_lt_top]
          rcases hfix_mode with h1 | h2 | ⟨p, hpNL, hp_inj⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · have hpS : p ∈ st.S := slice.NL_subset_S hpNL
            refine Or.inr (Or.inr ⟨p, hpS, st.NL_notMem_T_init slice hpNL, fun u hu ↦ ?_, ?_⟩)
            · exact ((G.mem_neighborFinset u p).mp (Finset.mem_inter.mp
                ((slice.neighbors_inter_S_eq u hu).symm ▸ hpNL)).1).symm
            · intro u₁ hu₁ u₂ hu₂ h₁ h₂ ho hi
              have hn₁ : u₁ ∉ slice.NL := fun h ↦ hA_notS u₁ hu₁ (slice.NL_subset_S h)
              have hn₂ : u₂ ∉ slice.NL := fun h ↦ hA_notS u₂ hu₂ (slice.NL_subset_S h)
              simp only [c', hpS, hA_notS u₁ hu₁, hA_notS u₂ hu₂, hpNL, hu₁, hu₂, hn₁, hn₂,
                ↓reduceIte, and_true, and_false, false_and] at ho hi
              exact hp_inj u₁ hu₁ u₂ hu₂ ho hi }

private noncomputable def BFSState4.extendKeepS {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (slice : BFSStageSlice G w st.S) (hA3 : #slice.A ≤ 3)
    (L_A : V → Finset (Fin 4)) (c_out c_in : V → V → Fin 4)
    (hcard_A : ∀ u ∈ slice.A, #(L_A u) = 2)
    (hne_root_A : ∀ u ∈ slice.A, L_A u ≠ rootList 4)
    (hc_out : ∀ z ∈ slice.NL, ∀ u ∈ slice.A, c_out z u ∈ L_A u \ st.L z)
    (hc_in : ∀ z ∈ slice.NL, ∀ u ∈ slice.A, c_in u z ∈ st.L z \ L_A u)
    (hadj_A : ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A, G.Adj u₁ u₂ → L_A u₁ ≠ L_A u₂)
    (hfix_mode :
      #slice.A ≤ 1 ∨
      (∃ u₁ u₂ u₃ : V, slice.A = {u₁, u₂, u₃} ∧
        G.Adj u₁ u₂ ∧ ¬ G.Adj u₁ u₃ ∧ ¬ G.Adj u₂ u₃) ∨
      (∃ p ∈ slice.NL, ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A,
        c_out p u₁ = c_out p u₂ → c_in u₁ p = c_in u₂ p → u₁ = u₂)) :
    BFSState4 G w :=
  st.extendCore slice hA3 st.L L_A st.c c_out c_in
    st.card_L hcard_A hne_root_A st.mem_sdiff_nonT st.mem_T_sdiff st.disjoint_T_colors
    st.not_T_in_root st.w_list st.w_incoming st.w_pairs_inj hc_out hc_in hadj_A
    (fun _ _ _ _ _ ↦ rfl)
    (fun m hm1 hm2 ↦ by
      rcases st.stage_fix m hm1 hm2 with h1 | h2 | ⟨p, hp1, hp2, hp3, hp4⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨p, hp1, hp2, trivial, hp3, hp4⟩))
    hfix_mode fun x hx hxw hLx ↦
      let ⟨hsub, hex⟩ := st.root_unique x hx hxw hLx
      ⟨hsub.trans Finset.subset_union_left, Or.inl hex⟩

private lemma BFSState4.step_of_free_lists {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (slice : BFSStageSlice G w st.S) (hA3 : #slice.A ≤ 3)
    (hfree : #slice.A ≤ #(nonRootLists4 \ slice.NL.image st.L)) :
    ∃ st' : BFSState4 G w, #st.S < #st'.S := by
  have hLz_pow : ∀ z ∈ slice.NL, st.L z ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    fun z hz ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      st.card_L z (Finset.mem_sdiff.mpr ⟨slice.NL_subset_S hz, st.NL_notMem_T_init slice hz⟩)⟩
  obtain ⟨L_A, c_out, c_in, hcard_A, hne_root, hLA_inj, hc_out, hc_in, hfixV⟩ :=
    exists_distinct_freeList_assignment slice.v_mem_NL hLz_pow hA3 hfree
  exact ⟨st.extendKeepS slice hA3 L_A c_out c_in hcard_A hne_root hc_out hc_in
    (fun u₁ hu₁ u₂ hu₂ hadj heq ↦ hadj.ne (hLA_inj u₁ hu₁ u₂ hu₂ heq))
    (Or.inr (Or.inr ⟨slice.v, slice.v_mem_NL, hfixV⟩)), st.lt_card_union_A slice⟩

private lemma BFSState4.step_of_edge_in_A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V} (hΔ : G.maxDegree = 4)
    (st : BFSState4 G w) (slice : BFSStageSlice G w st.S) (hA3 : #slice.A ≤ 3)
    (hgt : #(nonRootLists4 \ slice.NL.image st.L) < #slice.A)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ slice.A) (hu₂ : u₂ ∈ slice.A) (hadj₁₂ : G.Adj u₁ u₂) :
    ∃ st' : BFSState4 G w, #st.S < #st'.S := by
  have hu₁₂_ne : u₁ ≠ u₂ := hadj₁₂.ne
  have hdeg_le : ∀ u ∈ slice.A, #slice.NL + #(G.neighborFinset u ∩ slice.A) ≤ 4 := fun u hu ↦
    (slice.card_NL_add_card_inter_A_le u hu).trans ((G.degree_le_maxDegree u).trans hΔ.le)
  have hpos₁ : 1 ≤ #(G.neighborFinset u₁ ∩ slice.A) :=
    Finset.card_pos.mpr ⟨u₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr hadj₁₂, hu₂⟩⟩
  have hNL_le3 : #slice.NL ≤ 3 := by have := hdeg_le u₁ hu₁; omega
  have himg_sub := st.image_NL_subset_nonRootLists4 slice
  have himg_le3 : #(slice.NL.image st.L) ≤ 3 := Finset.card_image_le.trans hNL_le3
  have hF_eq : #(nonRootLists4 \ slice.NL.image st.L) = 5 - #(slice.NL.image st.L) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, card_nonRootLists4]
  have hF_ge2 : 2 ≤ #(nonRootLists4 \ slice.NL.image st.L) := by omega
  have hA_eq3 : #slice.A = 3 := by omega
  have hmaxA : ∀ u ∈ slice.A, #(G.neighborFinset u ∩ slice.A) ≤ 1 := fun u hu ↦ by
    have h1 := hdeg_le u hu
    have himg_ge3 : 3 ≤ #(slice.NL.image st.L) := by omega
    have himg_le_NL : #(slice.NL.image st.L) ≤ #slice.NL := Finset.card_image_le; omega
  obtain ⟨u₃, hA_triple, hnu₁₃, hnu₂₃⟩ :=
    exists_edge_isolated_of_card_three hA_eq3 hmaxA hu₁ hu₂ hadj₁₂
  obtain ⟨F₂, hF₂_sub, hF₂_card⟩ :=
    Finset.exists_subset_card_eq (s := nonRootLists4 \ slice.NL.image st.L) hF_ge2
  obtain ⟨L₁, L₂, hL₁₂_ne, hF₂_eq⟩ := Finset.card_eq_two.mp hF₂_card
  have hL₁_F : L₁ ∈ nonRootLists4 \ slice.NL.image st.L := hF₂_sub (by rw [hF₂_eq]; simp)
  have hL₂_F : L₂ ∈ nonRootLists4 \ slice.NL.image st.L := hF₂_sub (by rw [hF₂_eq]; simp)
  let L_A : V → Finset (Fin 4) := fun u ↦ if u = u₂ then L₂ else L₁
  have hLA_mem : ∀ u ∈ slice.A, L_A u ∈ nonRootLists4 \ slice.NL.image st.L := fun u _ ↦ by
    by_cases hu : u = u₂ <;> simp [L_A, hu, hL₁_F, hL₂_F]
  have hLz_pow : ∀ z ∈ slice.NL, st.L z ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    fun z hz ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      st.card_L z (Finset.mem_sdiff.mpr ⟨slice.NL_subset_S hz, st.NL_notMem_T_init slice hz⟩)⟩
  have hLA_pow : ∀ u ∈ slice.A, L_A u ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    fun u hu ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (mem_nonRootLists4_iff.mp (Finset.mem_sdiff.mp (hLA_mem u hu)).1).1⟩
  have hLA_ne_Lz : ∀ z ∈ slice.NL, ∀ u ∈ slice.A, L_A u ≠ st.L z := fun z hz u hu heq ↦
    (Finset.mem_sdiff.mp (hLA_mem u hu)).2 (heq ▸ Finset.mem_image_of_mem st.L hz)
  let pairZU : V → V → Fin 4 × Fin 4 := fun z u ↦
    if hz : z ∈ slice.NL then if hu : u ∈ slice.A then
      (sdiff_pair_nonempty4 (st.L z) (hLz_pow z hz) (L_A u) (hLA_pow u hu)
        (hLA_ne_Lz z hz u hu)).choose
    else (0, 0) else (0, 0)
  have hp_spec : ∀ z (hz : z ∈ slice.NL) u (hu : u ∈ slice.A),
      pairZU z u ∈ (L_A u \ st.L z) ×ˢ (st.L z \ L_A u) := fun z hz u hu ↦ by
    simpa [pairZU, hz, hu] using (sdiff_pair_nonempty4 (st.L z) (hLz_pow z hz)
      (L_A u) (hLA_pow u hu) (hLA_ne_Lz z hz u hu)).choose_spec
  refine ⟨st.extendKeepS slice hA3 L_A (fun z u ↦ (pairZU z u).1) (fun u z ↦ (pairZU z u).2)
    (fun u hu ↦ (mem_nonRootLists4_iff.mp (Finset.mem_sdiff.mp (hLA_mem u hu)).1).1)
    (fun u hu ↦ (mem_nonRootLists4_iff.mp (Finset.mem_sdiff.mp (hLA_mem u hu)).1).2)
    (fun z hz u hu ↦ (Finset.mem_product.mp (hp_spec z hz u hu)).1)
    (fun z hz u hu ↦ (Finset.mem_product.mp (hp_spec z hz u hu)).2)
    (fun a ha b hb hab ↦ by
      rw [hA_triple] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha_eq | ha_eq | ha_eq <;> rcases hb with hb_eq | hb_eq | hb_eq <;>
        first
        | (rw [ha_eq, hb_eq] at hab; exact absurd hab (G.loopless.irrefl _))
        | (rw [ha_eq, hb_eq] at hab; exact absurd hab hnu₁₃)
        | (rw [ha_eq, hb_eq] at hab; exact absurd hab hnu₂₃)
        | (rw [ha_eq, hb_eq] at hab; exact absurd hab.symm hnu₁₃)
        | (rw [ha_eq, hb_eq] at hab; exact absurd hab.symm hnu₂₃)
        | simp [L_A, ha_eq, hb_eq, hu₁₂_ne, hL₁₂_ne, hL₁₂_ne.symm])
    (Or.inr (Or.inl ⟨u₁, u₂, u₃, hA_triple, hadj₁₂, hnu₁₃, hnu₂₃⟩)), st.lt_card_union_A slice⟩

private lemma BFSState4.step_of_free_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (slice : BFSStageSlice G w st.S) (hA3 : #slice.A ≤ 3)
    (hindep : ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A, ¬ G.Adj u₁ u₂)
    {v' : V} (hv' : v' ∈ slice.NL)
    (hcompl_F : Finset.univ \ st.L v' ∈ nonRootLists4 \ slice.NL.image st.L) :
    ∃ st' : BFSState4 G w, #st.S < #st'.S := by
  set L₀ := Finset.univ \ st.L v'
  have hLz_pow : ∀ z ∈ slice.NL, st.L z ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    fun z hz ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      st.card_L z (Finset.mem_sdiff.mpr ⟨slice.NL_subset_S hz, st.NL_notMem_T_init slice hz⟩)⟩
  have hL₀_nonRoot : L₀ ∈ nonRootLists4 := (Finset.mem_sdiff.mp hcompl_F).1
  have hL₀_pow : L₀ ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_nonRootLists4_iff.mp hL₀_nonRoot).1⟩
  have hL₀_ne : ∀ z ∈ slice.NL, L₀ ≠ st.L z := fun z hz heq ↦
    (Finset.mem_sdiff.mp hcompl_F).2 (heq ▸ Finset.mem_image_of_mem st.L hz)
  have hcard_prod : #slice.A ≤ #(L₀ ×ˢ st.L v') := by
    rw [card_compl_prod_four (st.L v') (hLz_pow v' hv')]; omega
  let emb := (finsetInjOfCardLe hcard_prod).1
  have hemb_inj : Function.Injective emb := (finsetInjOfCardLe hcard_prod).2
  let pairV' : V → Fin 4 × Fin 4 := fun u ↦ if hu : u ∈ slice.A then (emb ⟨u, hu⟩).1 else (0, 0)
  let otherPair : V → Fin 4 × Fin 4 := fun z ↦
    if hz : z ∈ slice.NL then
      (sdiff_pair_nonempty4 (st.L z) (hLz_pow z hz) L₀ hL₀_pow (hL₀_ne z hz)).choose else (0, 0)
  let c_out : V → V → Fin 4 := fun z u ↦ if z = v' then (pairV' u).1 else (otherPair z).1
  let c_in : V → V → Fin 4 := fun u z ↦ if z = v' then (pairV' u).2 else (otherPair z).2
  have ho_spec : ∀ z (hz : z ∈ slice.NL),
      otherPair z ∈ (L₀ \ st.L z) ×ˢ (st.L z \ L₀) := fun z hz ↦ by
    simpa [otherPair, hz] using (sdiff_pair_nonempty4 (st.L z) (hLz_pow z hz)
      L₀ hL₀_pow (hL₀_ne z hz)).choose_spec
  refine ⟨st.extendKeepS slice hA3 (fun _ ↦ L₀) c_out c_in
    (fun _ _ ↦ (mem_nonRootLists4_iff.mp hL₀_nonRoot).1)
    (fun _ _ ↦ (mem_nonRootLists4_iff.mp hL₀_nonRoot).2)
    (fun z hz u hu ↦ by
      by_cases hzv : z = v'
      · subst hzv; have hm := (Finset.mem_product.mp (emb ⟨u, hu⟩).2).1
        simpa [c_out, pairV', hu] using Finset.mem_sdiff.mpr ⟨hm, (Finset.mem_sdiff.mp hm).2⟩
      · simp only [c_out, hzv, ↓reduceIte]; exact (Finset.mem_product.mp (ho_spec z hz)).1)
    (fun z hz u hu ↦ by
      by_cases hzv : z = v'
      · subst hzv; have hm := (Finset.mem_product.mp (emb ⟨u, hu⟩).2).2
        have hn : (emb ⟨u, hu⟩).1.2 ∉ L₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 hm
        simpa [c_in, pairV', hu] using Finset.mem_sdiff.mpr ⟨hm, hn⟩
      · simp only [c_in, hzv, ↓reduceIte]; exact (Finset.mem_product.mp (ho_spec z hz)).2)
    (fun u₁ hu₁ u₂ hu₂ hadj ↦ absurd hadj (hindep u₁ hu₁ u₂ hu₂))
    (Or.inr (Or.inr ⟨v', hv', fun u₁ hu₁ u₂ hu₂ ho hi ↦ by
      simp only [c_out, c_in, ↓reduceIte, pairV', hu₁, hu₂, ↓reduceDIte] at ho hi
      exact congrArg Subtype.val (hemb_inj (Subtype.ext (Prod.ext ho hi)))⟩)),
    st.lt_card_union_A slice⟩

/-! ### Local parent-arc recolouring at `v₁` (`finishModifyV1` & `step_modify_v1`) -/

private lemma BFSState4.finishModifyV1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (slice : BFSStageSlice G w st.S)
    (hA2 : 2 ≤ #slice.A) (hA3 : #slice.A ≤ 3) (hNL3 : 3 ≤ #slice.NL)
    (hindep : ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A, ¬ G.Adj u₁ u₂)
    {v₁ v' : V} (hv₁ : v₁ ∈ slice.NL) (hv' : v' ∈ slice.NL) (hv'_ne : v' ≠ v₁)
    (hv'_compl : st.L v' = Finset.univ \ st.L v₁)
    (hv₁_uniq : ∀ z ∈ slice.NL, z ≠ v₁ → st.L z ≠ st.L v₁)
    (hNS_le2 : #(G.neighborFinset v₁ ∩ st.S) ≤ 2)
    {L_new : Finset (Fin 4)} (hLnew_pow : L_new ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2)
    (hLnew_ne : L_new ≠ st.L v₁)
    {c_mid : G.toDigraph.arcSet → Fin 4}
    (hcmid_sdiff : ∀ ⦃x y : V⦄, x ∈ st.S \ st.T_init → y ∈ st.S \ st.T_init → (hxy : G.Adj x y) →
      c_mid ⟨(x, y), hxy⟩ ∈
        (if y = v₁ then L_new else st.L y) \ (if x = v₁ then L_new else st.L x))
    (hcmid_T_sdiff : ∀ ⦃t y : V⦄, t ∈ st.T_init → y ∈ st.S \ st.T_init → (hty : G.Adj t y) →
      c_mid ⟨(t, y), hty⟩ ∈ (if y = v₁ then L_new else st.L y) ∧
      c_mid ⟨(y, t), hty.symm⟩ ∉ (if y = v₁ then L_new else st.L y))
    (hcmid_T_disj : ∀ t ∈ st.T_init, ∀ ⦃x y : V⦄ (hxt : G.Adj x t) (hty : G.Adj t y),
      c_mid ⟨(x, t), hxt⟩ ≠ c_mid ⟨(t, y), hty⟩)
    (hcmid_T_nroot : ∀ t ∈ st.T_init, ∃ col ∈ rootList 4, ∀ x (hxt : G.Adj x t),
      c_mid ⟨(x, t), hxt⟩ ≠ col)
    (hcmid_w_in : ∀ col ∈ rootList 4, ∃ u, ∃ hwu : G.Adj w u, c_mid ⟨(u, w), hwu.symm⟩ = col)
    (hcmid_w_inj : ∀ ⦃u₁ u₂ : V⦄ (h₁ : G.Adj w u₁) (h₂ : G.Adj w u₂),
      c_mid ⟨(w, u₁), h₁⟩ = c_mid ⟨(w, u₂), h₂⟩ →
      c_mid ⟨(u₁, w), h₁.symm⟩ = c_mid ⟨(u₂, w), h₂.symm⟩ → u₁ = u₂)
    (hcmid_nonV1 : ∀ ⦃x y : V⦄, x ∈ st.S → y ∈ st.S → x ≠ v₁ → y ≠ v₁ → (hxy : G.Adj x y) →
      c_mid ⟨(x, y), hxy⟩ = st.c ⟨(x, y), hxy⟩)
    (hcmid_S₀ : ∀ ⦃x y : V⦄, x ∈ st.S.filter (fun z ↦ st.stageOf z = 0) →
      y ∈ st.S.filter (fun z ↦ st.stageOf z = 0) → (hxy : G.Adj x y) →
      c_mid ⟨(x, y), hxy⟩ = st.c ⟨(x, y), hxy⟩)
    (hcmid_stage_fix : ∀ m, 1 ≤ m → m ≤ st.numStages →
      StageFixExcept G st.S st.T_init st.stageOf c_mid m none)
    (hroot_sub : L_new = rootList 4 → G.neighborFinset v₁ ⊆ st.S ∪ slice.A) :
    ∃ st' : BFSState4 G w, #st.S < #st'.S := by
  set L₀ := st.L v₁
  have hLv₁_nonRoot : L₀ ∈ nonRootLists4 :=
    st.image_NL_subset_nonRootLists4 slice (Finset.mem_image_of_mem st.L hv₁)
  have hL₀_pow : L₀ ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_nonRootLists4_iff.mp hLv₁_nonRoot).1⟩
  have hLz_pow : ∀ z ∈ slice.NL, st.L z ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    fun z hz ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      st.card_L z (Finset.mem_sdiff.mpr ⟨slice.NL_subset_S hz, st.NL_notMem_T_init slice hz⟩)⟩
  have hL₀_eq_compl : L₀ = Finset.univ \ st.L v' := by rw [hv'_compl]; ext c; simp
  have hcard_prod : #slice.A ≤ #(L₀ ×ˢ st.L v') := by
    rw [hL₀_eq_compl, card_compl_prod_four (st.L v') (hLz_pow v' hv')]; omega
  let emb := (finsetInjOfCardLe hcard_prod).1
  have hemb_inj : Function.Injective emb := (finsetInjOfCardLe hcard_prod).2
  let pairV' : V → Fin 4 × Fin 4 := fun u ↦ if hu : u ∈ slice.A then (emb ⟨u, hu⟩).1 else (0, 0)
  let pairV1 : Fin 4 × Fin 4 :=
    (sdiff_pair_nonempty4 L_new hLnew_pow L₀ hL₀_pow hLnew_ne.symm).choose
  have hpV1 : pairV1 ∈ (L₀ \ L_new) ×ˢ (L_new \ L₀) :=
    (sdiff_pair_nonempty4 L_new hLnew_pow L₀ hL₀_pow hLnew_ne.symm).choose_spec
  let otherPair : V → Fin 4 × Fin 4 := fun z ↦
    if hz : z ∈ slice.NL then if hzv₁ : z = v₁ then pairV1
    else (sdiff_pair_nonempty4 (st.L z) (hLz_pow z hz) L₀ hL₀_pow
      (hv₁_uniq z hz hzv₁).symm).choose else (0, 0)
  let c_out : V → V → Fin 4 := fun z u ↦
    if z = v' then (pairV' u).1 else if z = v₁ then pairV1.1 else (otherPair z).1
  let c_in : V → V → Fin 4 := fun u z ↦
    if z = v' then (pairV' u).2 else if z = v₁ then pairV1.2 else (otherPair z).2
  let L_mid : V → Finset (Fin 4) := fun z ↦ if z = v₁ then L_new else st.L z
  have hv₁_ne_w : v₁ ≠ w := fun h ↦ slice.w_notMem_NL (h ▸ hv₁)
  have ho_spec : ∀ z (hz : z ∈ slice.NL) (hzv : z ≠ v₁),
      otherPair z ∈ (L₀ \ st.L z) ×ˢ (st.L z \ L₀) := fun z hz hzv ↦ by
    simpa [otherPair, hz, hzv] using (sdiff_pair_nonempty4 (st.L z) (hLz_pow z hz)
      L₀ hL₀_pow (hv₁_uniq z hz hzv).symm).choose_spec
  refine ⟨st.extendCore slice hA3 L_mid (fun _ ↦ L₀) c_mid c_out c_in
    (fun x hx ↦ by
      by_cases hxv₁ : x = v₁
      · subst x; simp [L_mid, (Finset.mem_powersetCard.mp hLnew_pow).2]
      · simp [L_mid, hxv₁, st.card_L x hx])
    (fun _ _ ↦ (mem_nonRootLists4_iff.mp hLv₁_nonRoot).1)
    (fun _ _ ↦ (mem_nonRootLists4_iff.mp hLv₁_nonRoot).2)
    hcmid_sdiff hcmid_T_sdiff hcmid_T_disj hcmid_T_nroot
    (by simp [L_mid, hv₁_ne_w.symm, st.w_list]) hcmid_w_in hcmid_w_inj
    (fun z hz u hu ↦ by
      by_cases hzv' : z = v'
      · subst z; have hm := (Finset.mem_product.mp (emb ⟨u, hu⟩).2).1
        have hnot : (emb ⟨u, hu⟩).1.1 ∉ st.L v' :=
          fun h ↦ (Finset.mem_sdiff.mp (hL₀_eq_compl ▸ hm :
            (emb ⟨u, hu⟩).1.1 ∈ Finset.univ \ st.L v')).2 h
        simpa [c_out, L_mid, hv'_ne, pairV', hu] using Finset.mem_sdiff.mpr ⟨hm, hnot⟩
      · by_cases hzv₁ : z = v₁
        · subst z; simp only [c_out, L_mid, hzv', ↓reduceIte]
          exact (Finset.mem_product.mp hpV1).1
        · simp only [c_out, L_mid, hzv', hzv₁, ↓reduceIte]
          exact (Finset.mem_product.mp (ho_spec z hz hzv₁)).1)
    (fun z hz u hu ↦ by
      by_cases hzv' : z = v'
      · subst z; have hm := (Finset.mem_product.mp (emb ⟨u, hu⟩).2).2
        have hnot : (emb ⟨u, hu⟩).1.2 ∉ L₀ := fun h ↦
          (Finset.mem_sdiff.mp (hL₀_eq_compl ▸ h :
            (emb ⟨u, hu⟩).1.2 ∈ Finset.univ \ st.L v')).2 hm
        simpa [c_in, L_mid, hv'_ne, pairV', hu] using Finset.mem_sdiff.mpr ⟨hm, hnot⟩
      · by_cases hzv₁ : z = v₁
        · subst z; simp only [c_in, L_mid, hzv', ↓reduceIte]
          exact (Finset.mem_product.mp hpV1).2
        · simp only [c_in, L_mid, hzv', hzv₁, ↓reduceIte]
          exact (Finset.mem_product.mp (ho_spec z hz hzv₁)).2)
    (fun u₁ hu₁ u₂ hu₂ hadj ↦ absurd hadj (hindep u₁ hu₁ u₂ hu₂))
    hcmid_S₀ hcmid_stage_fix
    (Or.inr (Or.inr ⟨v', hv', fun u₁ hu₁ u₂ hu₂ ho hi ↦ by
      simp only [c_out, c_in, ↓reduceIte, pairV', hu₁, hu₂, ↓reduceDIte] at ho hi
      exact congrArg Subtype.val (hemb_inj (Subtype.ext (Prod.ext ho hi)))⟩))
    (fun x hx hxw hLx ↦ by
      by_cases hxv₁ : x = v₁
      · subst x; simp only [L_mid, ↓reduceIte] at hLx
        exact ⟨hroot_sub hLx, Or.inr ⟨hv₁, hA2, hNL3, fun _ _ _ _ ↦ by
          simp [c_out, c_in, hv'_ne.symm]⟩⟩
      · simp only [L_mid, hxv₁, ↓reduceIte] at hLx
        obtain ⟨hsub, y₁, hy₁, y₂, hy₂, h₁, h₂, hne, hcard₁, hcard₂, ho, hi⟩ :=
          st.root_unique x hx hxw hLx
        have hxS := (Finset.mem_sdiff.mp hx).1
        have hy₁S := (Finset.mem_sdiff.mp hy₁).1; have hy₂S := (Finset.mem_sdiff.mp hy₂).1
        have hy₁_ne : y₁ ≠ v₁ := fun h ↦ by subst y₁; omega
        have hy₂_ne : y₂ ≠ v₁ := fun h ↦ by subst y₂; omega
        exact ⟨hsub.trans Finset.subset_union_left, Or.inl ⟨y₁, hy₁, y₂, hy₂, h₁, h₂, hne,
          hcard₁, hcard₂,
          (hcmid_nonV1 hxS hy₁S hxv₁ hy₁_ne h₁).trans
            (ho.trans (hcmid_nonV1 hxS hy₂S hxv₁ hy₂_ne h₂).symm),
          (hcmid_nonV1 hy₁S hxS hy₁_ne hxv₁ h₁.symm).trans
            (hi.trans (hcmid_nonV1 hy₂S hxS hy₂_ne hxv₁ h₂.symm).symm)⟩⟩),
    st.lt_card_union_A slice⟩

private lemma BFSState4.recolorV1OneOrTwo {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V}
    (st : BFSState4 G w) (slice : BFSStageSlice G w st.S)
    (hA2 : 2 ≤ #slice.A) (hA3 : #slice.A ≤ 3) (hNL3 : 3 ≤ #slice.NL)
    (hindep : ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A, ¬ G.Adj u₁ u₂)
    {v₁ v' x y_keep : V} (hv₁ : v₁ ∈ slice.NL) (hv' : v' ∈ slice.NL) (hv'_ne : v' ≠ v₁)
    (hv'_compl : st.L v' = Finset.univ \ st.L v₁)
    (hv₁_uniq : ∀ z ∈ slice.NL, z ≠ v₁ → st.L z ≠ st.L v₁)
    (hNS_le2 : #(G.neighborFinset v₁ ∩ st.S) ≤ 2)
    (hv₁_nT : v₁ ∉ st.T_init) (hv₁_ne_w : v₁ ≠ w)
    (hv₁_nN_w : v₁ ∉ G.neighborFinset w) (hT_no_adj_v₁ : ∀ t ∈ st.T_init, ¬ G.Adj t v₁)
    (hv₁x : G.Adj v₁ x) (hv₁_pos : 1 ≤ st.stageOf v₁)
    {L_new : Finset (Fin 4)} (hLnew_pow : L_new ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2)
    (hLnew_ne : L_new ≠ st.L v₁)
    (hLnew_root : L_new = rootList 4 → G.neighborFinset v₁ ⊆ st.S ∪ slice.A)
    {p_x p_y : Fin 4 × Fin 4}
    (hpx_in : p_x.1 ∈ L_new \ st.L x) (hpx_out : p_x.2 ∈ st.L x \ L_new)
    (hpx_unused : ∀ u ∈ st.S.filter (fun z ↦ st.stageOf z = st.stageOf v₁),
      u ≠ v₁ → ∀ hxu : G.Adj x u,
      st.c ⟨(x, u), hxu⟩ = p_x.1 → st.c ⟨(u, x), hxu.symm⟩ = p_x.2 → False)
    (hpy_spec : y_keep = x ∨
      (y_keep ≠ x ∧ y_keep ∈ st.S \ st.T_init ∧ G.Adj y_keep v₁ ∧
        p_y.1 ∈ L_new \ st.L y_keep ∧ p_y.2 ∈ st.L y_keep \ L_new ∧
        StageFixExcept G st.S st.T_init st.stageOf st.c (st.stageOf v₁) (some y_keep)))
    (hNS_sub : ∀ b ∈ G.neighborFinset v₁ ∩ st.S, b = x ∨ b = y_keep)
    (hno_child_dup : ∀ m, 1 ≤ m → m ≤ st.numStages → st.stageOf v₁ < m →
      (∀ u ∈ st.S.filter (fun y ↦ st.stageOf y = m), G.Adj v₁ u) →
      #({y ∈ st.S | st.stageOf y = m}) ≤ 1 ∨
      (∃ u₁ u₂ u₃ : V, st.S.filter (fun y ↦ st.stageOf y = m) = {u₁, u₂, u₃} ∧
        G.Adj u₁ u₂ ∧ ¬ G.Adj u₁ u₃ ∧ ¬ G.Adj u₂ u₃)) :
    ∃ st' : BFSState4 G w, #st.S < #st'.S := by
  let c_mid : G.toDigraph.arcSet → Fin 4 := fun e ↦
    if e.1 = (x, v₁) then p_x.1 else if e.1 = (v₁, x) then p_x.2
    else if e.1 = (y_keep, v₁) then p_y.1 else if e.1 = (v₁, y_keep) then p_y.2 else st.c e
  have hv₁_ne_x : v₁ ≠ x := hv₁x.ne
  have hy_ne_v₁ : y_keep ≠ v₁ := by
    rcases hpy_spec with rfl | ⟨_, _, hyv₁, _⟩ <;> [exact hv₁_ne_x.symm; exact hyv₁.ne]
  have hcm_nonV1 : ∀ {a b : V} (hab : G.Adj a b), a ≠ v₁ → b ≠ v₁ →
      c_mid ⟨(a, b), hab⟩ = st.c ⟨(a, b), hab⟩ := fun hab ha hb ↦ by simp [c_mid, ha, hb]
  have hcm_vx : ∀ h : G.Adj v₁ x, c_mid ⟨(v₁, x), h⟩ = p_x.2 := fun _ ↦ by simp [c_mid, hv₁_ne_x]
  have hcm_xv : ∀ h : G.Adj x v₁, c_mid ⟨(x, v₁), h⟩ = p_x.1 := fun _ ↦ by simp [c_mid]
  have hcm_vy : y_keep ≠ x → ∀ h : G.Adj v₁ y_keep, c_mid ⟨(v₁, y_keep), h⟩ = p_y.2 :=
    fun hyx _ ↦ by simp [c_mid, hy_ne_v₁, hyx]
  have hcm_yv : y_keep ≠ x → ∀ h : G.Adj y_keep v₁, c_mid ⟨(y_keep, v₁), h⟩ = p_y.1 :=
    fun hyx _ ↦ by simp [c_mid, hy_ne_v₁, hyx]
  have hcm_x_other : ∀ {u : V} (hu : u ≠ v₁) (hxu : G.Adj x u),
      c_mid ⟨(x, u), hxu⟩ = st.c ⟨(x, u), hxu⟩ := fun hu _ ↦ by
    have hxv := hv₁_ne_x.symm; simp [c_mid, hu, hxv]
  have hcm_other_x : ∀ {u : V} (hu : u ≠ v₁) (hux : G.Adj u x),
      c_mid ⟨(u, x), hux⟩ = st.c ⟨(u, x), hux⟩ := fun hu _ ↦ by simp [c_mid, hv₁_ne_x.symm, hu]
  have hcm_p_other : ∀ {p u : V}, p ≠ v₁ → p ≠ x → p ≠ y_keep → (hpu : G.Adj p u) →
      c_mid ⟨(p, u), hpu⟩ = st.c ⟨(p, u), hpu⟩ :=
    fun hpv hpx hpy _ ↦ by simp [c_mid, hpv, hpx, hpy]
  have hcm_other_p : ∀ {p u : V}, p ≠ v₁ → p ≠ x → p ≠ y_keep → (hup : G.Adj u p) →
      c_mid ⟨(u, p), hup⟩ = st.c ⟨(u, p), hup⟩ :=
    fun hpv hpx hpy _ ↦ by simp [c_mid, hpv, hpx, hpy]
  refine st.finishModifyV1 slice hA2 hA3 hNL3 hindep hv₁ hv' hv'_ne hv'_compl hv₁_uniq
    hNS_le2 hLnew_pow hLnew_ne (c_mid := c_mid)
    (fun a b ha hb hab ↦ by
      by_cases hav₁ : a = v₁
      · subst a
        have hb_in : b ∈ G.neighborFinset v₁ ∩ st.S :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ b).mpr hab, (Finset.mem_sdiff.mp hb).1⟩
        rcases hNS_sub b hb_in with rfl | hb_y
        · simp only [hv₁_ne_x.symm, ↓reduceIte, hcm_vx hab]; exact hpx_out
        · subst b; by_cases hyx : y_keep = x
          · subst y_keep; simp only [hv₁_ne_x.symm, ↓reduceIte, hcm_vx hab]; exact hpx_out
          · rcases hpy_spec with heq | ⟨_, _, _, _, hpy_out, _⟩
            · exact absurd heq hyx
            · simp only [hy_ne_v₁, ↓reduceIte, hcm_vy hyx hab]; exact hpy_out
      · by_cases hbv₁ : b = v₁
        · subst b
          have ha_in : a ∈ G.neighborFinset v₁ ∩ st.S := Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset v₁ a).mpr hab.symm, (Finset.mem_sdiff.mp ha).1⟩
          rcases hNS_sub a ha_in with rfl | ha_y
          · simp only [hv₁_ne_x.symm, ↓reduceIte, hcm_xv hab]; exact hpx_in
          · subst a; by_cases hyx : y_keep = x
            · subst y_keep; simp only [hv₁_ne_x.symm, ↓reduceIte, hcm_xv hab]; exact hpx_in
            · rcases hpy_spec with heq | ⟨_, _, _, hpy_in, _, _⟩
              · exact absurd heq hyx
              · simp only [hy_ne_v₁, ↓reduceIte, hcm_yv hyx hab]; exact hpy_in
        · simp only [hav₁, hbv₁, ↓reduceIte, hcm_nonV1 hab hav₁ hbv₁]
          exact st.mem_sdiff_nonT ha hb hab)
    (fun t y ht hy hty ↦ by
      have hyv₁ : y ≠ v₁ := fun h ↦ hT_no_adj_v₁ t ht (h ▸ hty)
      have htv₁ : t ≠ v₁ := fun h ↦ hv₁_nT (h ▸ ht)
      simp only [hyv₁, ↓reduceIte, hcm_nonV1 hty htv₁ hyv₁, hcm_nonV1 hty.symm hyv₁ htv₁]
      exact st.mem_T_sdiff ht hy hty)
    (fun t ht a b hat htb ↦ by
      have htv₁ : t ≠ v₁ := fun h ↦ hv₁_nT (h ▸ ht)
      have hav₁ : a ≠ v₁ := fun h ↦ hT_no_adj_v₁ t ht (h ▸ hat.symm)
      have hbv₁ : b ≠ v₁ := fun h ↦ hT_no_adj_v₁ t ht (h ▸ htb)
      rw [hcm_nonV1 hat hav₁ htv₁, hcm_nonV1 htb htv₁ hbv₁]
      exact st.disjoint_T_colors t ht hat htb)
    (fun t ht ↦ by
      obtain ⟨col, hcol, hno⟩ := st.not_T_in_root t ht
      refine ⟨col, hcol, fun a hat ↦ ?_⟩
      rw [hcm_nonV1 hat (fun h ↦ hT_no_adj_v₁ t ht (h ▸ hat.symm)) (fun h ↦ hv₁_nT (h ▸ ht))]
      exact hno a hat)
    (fun col hcol ↦ by
      obtain ⟨u, hwu, hcw⟩ := st.w_incoming col hcol
      have huv₁ : u ≠ v₁ := fun h ↦ hv₁_nN_w ((G.mem_neighborFinset w v₁).mpr (h ▸ hwu))
      exact ⟨u, hwu, (hcm_nonV1 hwu.symm huv₁ hv₁_ne_w.symm).trans hcw⟩)
    (fun u₁ u₂ h₁ h₂ ho hi ↦ by
      have hu₁v₁ : u₁ ≠ v₁ := fun h ↦ hv₁_nN_w ((G.mem_neighborFinset w v₁).mpr (h ▸ h₁))
      have hu₂v₁ : u₂ ≠ v₁ := fun h ↦ hv₁_nN_w ((G.mem_neighborFinset w v₁).mpr (h ▸ h₂))
      rw [hcm_nonV1 h₁ hv₁_ne_w.symm hu₁v₁, hcm_nonV1 h₂ hv₁_ne_w.symm hu₂v₁] at ho
      rw [hcm_nonV1 h₁.symm hu₁v₁ hv₁_ne_w.symm, hcm_nonV1 h₂.symm hu₂v₁ hv₁_ne_w.symm] at hi
      exact st.w_pairs_inj h₁ h₂ ho hi)
    (fun _ _ _ _ ha hb hab ↦ hcm_nonV1 hab ha hb)
    (fun a b ha hb hab ↦ by
      have hav₁ : a ≠ v₁ := fun h ↦ by have := (Finset.mem_filter.mp ha).2; rw [h] at this; omega
      have hbv₁ : b ≠ v₁ := fun h ↦ by have := (Finset.mem_filter.mp hb).2; rw [h] at this; omega
      exact hcm_nonV1 hab hav₁ hbv₁)
    (fun m hm1 hm2 ↦ by
      have hstar_x : ∀ p ∈ st.S.filter (fun y ↦ st.stageOf y < m), p ∉ st.T_init →
          (∀ u ∈ st.S.filter (fun y ↦ st.stageOf y = m), G.Adj p u) →
          (∀ u₁ ∈ st.S.filter (fun y ↦ st.stageOf y = m),
            ∀ u₂ ∈ st.S.filter (fun y ↦ st.stageOf y = m),
            ∀ h₁ : G.Adj p u₁, ∀ h₂ : G.Adj p u₂,
              st.c ⟨(p, u₁), h₁⟩ = st.c ⟨(p, u₂), h₂⟩ →
              st.c ⟨(u₁, p), h₁.symm⟩ = st.c ⟨(u₂, p), h₂.symm⟩ → u₁ = u₂) →
          m = st.stageOf v₁ → (p ≠ x → p ≠ y_keep) →
          ∃ p' ∈ st.S.filter (fun y ↦ st.stageOf y < m), p' ∉ st.T_init ∧ True ∧
            (∀ u ∈ st.S.filter (fun y ↦ st.stageOf y = m), G.Adj p' u) ∧
            ∀ u₁ ∈ st.S.filter (fun y ↦ st.stageOf y = m),
              ∀ u₂ ∈ st.S.filter (fun y ↦ st.stageOf y = m),
              ∀ h₁ : G.Adj p' u₁, ∀ h₂ : G.Adj p' u₂,
                c_mid ⟨(p', u₁), h₁⟩ = c_mid ⟨(p', u₂), h₂⟩ →
                c_mid ⟨(u₁, p'), h₁.symm⟩ = c_mid ⟨(u₂, p'), h₂.symm⟩ → u₁ = u₂ := by
        intro p hp_prev hp_nT hp_adj hp_inj hmv₁ hpy; subst m
        have hp_lt := (Finset.mem_filter.mp hp_prev).2
        have hpv₁ : p ≠ v₁ := fun h ↦ by rw [h] at hp_lt; omega
        by_cases hpx : p = x
        · refine ⟨p, hp_prev, hp_nT, trivial, hp_adj, fun u₁ hu₁ u₂ hu₂ h₁ h₂ ho hi ↦ ?_⟩
          rw [(Subtype.ext (Prod.ext hpx rfl) :
              (⟨(p, u₁), h₁⟩ : G.toDigraph.arcSet) = ⟨(x, u₁), hpx ▸ h₁⟩),
            (Subtype.ext (Prod.ext hpx rfl) :
              (⟨(p, u₂), h₂⟩ : G.toDigraph.arcSet) = ⟨(x, u₂), hpx ▸ h₂⟩)] at ho
          rw [(Subtype.ext (Prod.ext rfl hpx) :
              (⟨(u₁, p), h₁.symm⟩ : G.toDigraph.arcSet) = ⟨(u₁, x), (hpx ▸ h₁).symm⟩),
            (Subtype.ext (Prod.ext rfl hpx) :
              (⟨(u₂, p), h₂.symm⟩ : G.toDigraph.arcSet) = ⟨(u₂, x), (hpx ▸ h₂).symm⟩)] at hi
          have h₁' : G.Adj x u₁ := hpx ▸ h₁; have h₂' : G.Adj x u₂ := hpx ▸ h₂
          by_cases hu₁v₁ : u₁ = v₁ <;> by_cases hu₂v₁ : u₂ = v₁
          · exact hu₁v₁.trans hu₂v₁.symm
          · exfalso; subst u₁
            rw [hcm_xv h₁', hcm_x_other hu₂v₁ h₂'] at ho
            rw [hcm_vx h₁'.symm, hcm_other_x hu₂v₁ h₂'.symm] at hi
            exact hpx_unused u₂ hu₂ hu₂v₁ h₂' ho.symm hi.symm
          · exfalso; subst u₂
            rw [hcm_x_other hu₁v₁ h₁', hcm_xv h₂'] at ho
            rw [hcm_other_x hu₁v₁ h₁'.symm, hcm_vx h₂'.symm] at hi
            exact hpx_unused u₁ hu₁ hu₁v₁ h₁' ho hi
          · rw [hcm_x_other hu₁v₁ h₁', hcm_x_other hu₂v₁ h₂'] at ho
            rw [hcm_other_x hu₁v₁ h₁'.symm, hcm_other_x hu₂v₁ h₂'.symm] at hi
            rw [(Subtype.ext (Prod.ext hpx.symm rfl) :
                (⟨(x, u₁), h₁'⟩ : G.toDigraph.arcSet) = ⟨(p, u₁), h₁⟩),
              (Subtype.ext (Prod.ext hpx.symm rfl) :
                (⟨(x, u₂), h₂'⟩ : G.toDigraph.arcSet) = ⟨(p, u₂), h₂⟩)] at ho
            rw [(Subtype.ext (Prod.ext rfl hpx.symm) :
                (⟨(u₁, x), h₁'.symm⟩ : G.toDigraph.arcSet) = ⟨(u₁, p), h₁.symm⟩),
              (Subtype.ext (Prod.ext rfl hpx.symm) :
                (⟨(u₂, x), h₂'.symm⟩ : G.toDigraph.arcSet) = ⟨(u₂, p), h₂.symm⟩)] at hi
            exact hp_inj u₁ hu₁ u₂ hu₂ h₁ h₂ ho hi
        · refine ⟨p, hp_prev, hp_nT, trivial, hp_adj, fun u₁ hu₁ u₂ hu₂ h₁ h₂ ho hi ↦ ?_⟩
          rw [hcm_p_other hpv₁ hpx (hpy hpx) h₁, hcm_p_other hpv₁ hpx (hpy hpx) h₂] at ho
          rw [hcm_other_p hpv₁ hpx (hpy hpx) h₁.symm,
            hcm_other_p hpv₁ hpx (hpy hpx) h₂.symm] at hi
          exact hp_inj u₁ hu₁ u₂ hu₂ h₁ h₂ ho hi
      by_cases hmv₁ : m = st.stageOf v₁
      · subst m; rcases hpy_spec with hyx_eq | ⟨_, _, _, _, _, hfix_m⟩
        · rcases st.stage_fix (st.stageOf v₁) hm1 hm2 with
            h1 | h2 | ⟨p, hp_prev, hp_nT, hp_adj, hp_inj⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hstar_x p hp_prev hp_nT hp_adj hp_inj rfl
              (fun hpx h ↦ hpx (h.trans hyx_eq))))
        · rcases hfix_m with h1 | h2 | ⟨p, hp_prev, hp_nT, hpy, hp_adj, hp_inj⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hstar_x p hp_prev hp_nT hp_adj hp_inj rfl (fun _ ↦ hpy)))
      · rcases st.stage_fix m hm1 hm2 with h1 | h2 | ⟨p, hp_prev, hp_nT, hp_adj, hp_inj⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · by_cases hpv₁ : p = v₁
          · subst p; exact (hno_child_dup m hm1 hm2 (Finset.mem_filter.mp hp_prev).2 hp_adj).elim
              Or.inl (Or.inr ∘ Or.inl)
          · refine Or.inr (Or.inr ⟨p, hp_prev, hp_nT, trivial, hp_adj,
              fun u₁ hu₁ u₂ hu₂ h₁ h₂ ho hi ↦ ?_⟩)
            have hu₁v₁ : u₁ ≠ v₁ := fun h ↦ hmv₁ (h ▸ (Finset.mem_filter.mp hu₁).2.symm)
            have hu₂v₁ : u₂ ≠ v₁ := fun h ↦ hmv₁ (h ▸ (Finset.mem_filter.mp hu₂).2.symm)
            rw [hcm_nonV1 h₁ hpv₁ hu₁v₁, hcm_nonV1 h₂ hpv₁ hu₂v₁] at ho
            rw [hcm_nonV1 h₁.symm hu₁v₁ hpv₁, hcm_nonV1 h₂.symm hu₂v₁ hpv₁] at hi
            exact hp_inj u₁ hu₁ u₂ hu₂ h₁ h₂ ho hi)
    hLnew_root

private lemma BFSState4.step_modify_v1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V} (hΔ : G.maxDegree = 4)
    (hwt : G.degree w = 4) (st : BFSState4 G w) (slice : BFSStageSlice G w st.S)
    (hA2 : 2 ≤ #slice.A) (hA3 : #slice.A ≤ 3)
    (hgt : #(nonRootLists4 \ slice.NL.image st.L) < #slice.A)
    (hindep : ∀ u₁ ∈ slice.A, ∀ u₂ ∈ slice.A, ¬ G.Adj u₁ u₂)
    (hno_compl : ∀ v' ∈ slice.NL, Finset.univ \ st.L v' ∉ nonRootLists4 \ slice.NL.image st.L) :
    ∃ st' : BFSState4 G w, #st.S < #st'.S := by
  have himg_sub := st.image_NL_subset_nonRootLists4 slice
  have himg_le_NL : #(slice.NL.image st.L) ≤ #slice.NL := Finset.card_image_le
  have hNL_le4 : #slice.NL ≤ 4 := by
    have h1 := slice.card_NL_add_card_inter_A_le _ slice.A_nonempty.choose_spec
    have h2 := (G.degree_le_maxDegree slice.A_nonempty.choose).trans hΔ.le; omega
  have hF_eq : #(nonRootLists4 \ slice.NL.image st.L) = 5 - #(slice.NL.image st.L) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, card_nonRootLists4]
  have himg_ge3 : 3 ≤ #(slice.NL.image st.L) := by omega
  have himg_le4 : #(slice.NL.image st.L) ≤ 4 := himg_le_NL.trans hNL_le4
  have hNL3 : 3 ≤ #slice.NL := by omega
  have hno_compl_img : ∀ M ∈ slice.NL.image st.L,
      Finset.univ \ M ∉ nonRootLists4 \ slice.NL.image st.L := fun M hM ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hM; exact hno_compl z hz
  have hNL_ne_Nw : slice.NL ≠ G.neighborFinset w := fun heq ↦ by
    have hNL4 : #slice.NL = 4 := by rw [heq, G.card_neighborFinset_eq_degree, hwt]
    have hu_twins : ∀ u ∈ slice.A, u ≠ w ∧ G.neighborFinset u = G.neighborFinset w :=
        fun u hu ↦ by
      have hu_notS := Finset.disjoint_left.mp slice.disjoint_A_S hu
      have hsub : G.neighborFinset w ⊆ G.neighborFinset u := by
        rw [← heq, ← slice.neighbors_inter_S_eq u hu]; exact Finset.inter_subset_left
      refine ⟨fun h ↦ hu_notS (h ▸ st.w_mem), (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
      rw [G.card_neighborFinset_eq_degree, ← heq, hNL4]
      exact (G.degree_le_maxDegree u).trans hΔ.le
    rcases st.twins_handled with hle1 | hall
    · have :=
        Finset.card_le_card (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_twins u hu⟩)
      omega
    · obtain ⟨u, huA⟩ := slice.A_nonempty
      exact Finset.disjoint_left.mp slice.disjoint_A_S huA
        (hall u (hu_twins u huA).1 (hu_twins u huA).2)
  have hpick : ∃ v₁ ∈ slice.NL, ∃ v' ∈ slice.NL, v' ≠ v₁ ∧
      st.L v' = Finset.univ \ st.L v₁ ∧ st.L v₁ ≠ ({0, 1} : Finset (Fin 4)) ∧
      (∀ z ∈ slice.NL, z ≠ v₁ → st.L z ≠ st.L v₁) ∧
      (#(slice.NL.image st.L) = 4 → v₁ ∉ G.neighborFinset w) := by
    rcases fin4_classify_no_free_compl (slice.NL.image st.L)
        (Finset.mem_powerset.mpr himg_sub) himg_ge3 himg_le4 hno_compl_img with
      ⟨hcard4, h01_nmem, hcompl_mem⟩ | ⟨hcard3, M, hM_mem, hM_ne, hMc_mem, hS_eq⟩
    · have hinj : Set.InjOn st.L slice.NL :=
        Finset.injOn_of_card_image_eq (by omega : #(slice.NL.image st.L) = #slice.NL)
      have hex_out : ∃ v₁ ∈ slice.NL, v₁ ∉ G.neighborFinset w := by
        by_contra hall; push Not at hall
        have hdeg_w : #(G.neighborFinset w) ≤ 4 := by
          rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree w).trans hΔ.le
        exact hNL_ne_Nw (Finset.eq_of_subset_of_card_le hall (by omega))
      obtain ⟨v₁, hv₁, hv₁_nNw⟩ := hex_out
      obtain ⟨v', hv', hv'_eq⟩ :=
        Finset.mem_image.mp (hcompl_mem (st.L v₁) (Finset.mem_image_of_mem st.L hv₁))
      have hc2 := st.card_L v₁
        (Finset.mem_sdiff.mpr ⟨slice.NL_subset_S hv₁, st.NL_notMem_T_init slice hv₁⟩)
      have hv'_ne : v' ≠ v₁ := fun h ↦ by
        rw [h] at hv'_eq; obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < #(st.L v₁))
        exact (Finset.mem_sdiff.mp (hv'_eq ▸ hc)).2 hc
      exact ⟨v₁, hv₁, v', hv', hv'_ne, hv'_eq,
        fun h ↦ h01_nmem (h ▸ Finset.mem_image_of_mem st.L hv₁),
        fun z hz hne heq ↦ hne (hinj hz hv₁ heq), fun _ ↦ hv₁_nNw⟩
    · have hMc_ne : Finset.univ \ M ≠ ({0, 1} : Finset (Fin 4)) := fun h ↦ by
        have hM_eq : M = Finset.univ \ ({0, 1} : Finset (Fin 4)) := by ext c; simp [← h]
        exact (mem_nonRootLists4_iff.mp (himg_sub hM_mem)).2
          (by rw [hM_eq, rootList_four_eq]; decide)
      have hdisj1 : Disjoint (slice.NL.filter (fun z ↦ st.L z = M))
          (slice.NL.filter (fun z ↦ st.L z = Finset.univ \ M)) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
          have hM2 := (mem_nonRootLists4_iff.mp (himg_sub hM_mem)).1
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < #M)
          exact (Finset.mem_sdiff.mp
            ((Finset.mem_filter.mp hz2).2 ▸ (Finset.mem_filter.mp hz1).2 ▸ hc)).2 hc
      have hdisj2 : Disjoint (slice.NL.filter (fun z ↦ st.L z = M) ∪
            slice.NL.filter (fun z ↦ st.L z = Finset.univ \ M))
          (slice.NL.filter (fun z ↦ st.L z = ({0, 1} : Finset (Fin 4)))) :=
        Finset.disjoint_left.mpr fun z hz12 hz3 ↦ by
          have hz01 : st.L z = {0, 1} := (Finset.mem_filter.mp hz3).2
          rcases Finset.mem_union.mp hz12 with hz1 | hz2
          · exact hM_ne ((Finset.mem_filter.mp hz1).2.symm.trans hz01)
          · exact hMc_ne ((Finset.mem_filter.mp hz2).2.symm.trans hz01)
      have hpos : ∀ {L : Finset (Fin 4)}, L ∈ slice.NL.image st.L →
          1 ≤ #(slice.NL.filter (fun z ↦ st.L z = L)) := fun hL ↦ by
        obtain ⟨z, hz, hzq⟩ := Finset.mem_image.mp hL
        exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzq⟩⟩
      have h01_pos := hpos (by rw [hS_eq]; simp : ({0, 1} : Finset (Fin 4)) ∈ slice.NL.image st.L)
      have hM_pos := hpos hM_mem; have hMc_pos := hpos hMc_mem
      have hsum_le4 : #(slice.NL.filter (fun z ↦ st.L z = M)) +
          #(slice.NL.filter (fun z ↦ st.L z = Finset.univ \ M)) +
          #(slice.NL.filter (fun z ↦ st.L z = ({0, 1} : Finset (Fin 4)))) ≤ 4 := by
        rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
        exact (Finset.card_le_card (Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _))).trans hNL_le4
      have huniq_pair : ∀ {K K' : Finset (Fin 4)},
          K ∈ slice.NL.image st.L → K' ∈ slice.NL.image st.L → K' = Finset.univ \ K →
          K ≠ ({0, 1} : Finset (Fin 4)) → #(slice.NL.filter (fun z ↦ st.L z = K)) = 1 →
          ∃ v₁ ∈ slice.NL, ∃ v' ∈ slice.NL, v' ≠ v₁ ∧ st.L v' = Finset.univ \ st.L v₁ ∧
            st.L v₁ ≠ ({0, 1} : Finset (Fin 4)) ∧ (∀ z ∈ slice.NL, z ≠ v₁ → st.L z ≠ st.L v₁) ∧
            (#(slice.NL.image st.L) = 4 → v₁ ∉ G.neighborFinset w) :=
          fun {K K'} hKm hK'm hK' hKne hKone ↦ by
        obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hKone
        have hv₁_f := hv₁_eq ▸ Finset.mem_singleton_self v₁
        have hv₁ := (Finset.mem_filter.mp hv₁_f).1; have hv₁_L := (Finset.mem_filter.mp hv₁_f).2
        obtain ⟨v', hv', hv'_L⟩ := Finset.mem_image.mp hK'm
        have hv'_ne : v' ≠ v₁ := fun h ↦ by
          have hK2 := (mem_nonRootLists4_iff.mp (himg_sub hKm)).1
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < #K)
          exact (Finset.mem_sdiff.mp (hK' ▸ hv'_L ▸ (h ▸ hv₁_L) ▸ hc)).2 hc
        refine ⟨v₁, hv₁, v', hv', hv'_ne, by rw [hv₁_L, hv'_L, hK'], hv₁_L ▸ hKne,
          fun z hz hne heq ↦ hne ?_, fun h4 ↦ by omega⟩
        have hz_f : z ∈ slice.NL.filter (fun u ↦ st.L u = K) :=
          Finset.mem_filter.mpr ⟨hz, heq.trans hv₁_L⟩
        rw [hv₁_eq, Finset.mem_singleton] at hz_f; exact hz_f
      by_cases hM_one : #(slice.NL.filter (fun z ↦ st.L z = M)) = 1
      · exact huniq_pair hM_mem hMc_mem rfl hM_ne hM_one
      · exact huniq_pair hMc_mem hM_mem (by ext c; simp) hMc_ne (by omega)
  obtain ⟨v₁, hv₁, v', hv', hv'_ne, hv'_compl, hv₁_ne01, hv₁_uniq, hv₁_nNw_of_4⟩ := hpick
  have hv₁S := slice.NL_subset_S hv₁; have hv₁_nT := st.NL_notMem_T_init slice hv₁
  have hv₁_nonT := Finset.mem_sdiff.mpr ⟨hv₁S, hv₁_nT⟩
  have hv₁_ne_w : v₁ ≠ w := fun h ↦ slice.w_notMem_NL (h ▸ hv₁)
  have hv₁_nonRoot := st.image_NL_subset_nonRootLists4 slice (Finset.mem_image_of_mem st.L hv₁)
  have hNS_le : #(G.neighborFinset v₁ ∩ st.S) + #slice.A ≤ 4 := by
    have hdisj : Disjoint (G.neighborFinset v₁ ∩ st.S) slice.A :=
      Finset.disjoint_left.mpr fun z hzS hzA ↦
        Finset.disjoint_left.mp slice.disjoint_A_S hzA (Finset.mem_inter.mp hzS).2
    have hsub_A : slice.A ⊆ G.neighborFinset v₁ := fun u hu ↦ (G.mem_neighborFinset v₁ u).mpr
      ((G.mem_neighborFinset u v₁).mp
        (Finset.mem_inter.mp ((slice.neighbors_inter_S_eq u hu).symm ▸ hv₁)).1).symm
    have hle := Finset.card_le_card (Finset.union_subset (s := G.neighborFinset v₁ ∩ st.S)
      (t := slice.A) Finset.inter_subset_left hsub_A)
    rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree] at hle
    exact hle.trans ((G.degree_le_maxDegree v₁).trans hΔ.le)
  have hT_no_adj_S₀ : ∀ y ∈ G.neighborFinset v₁ ∩ st.S, y ∉ st.T_init := fun y hy hyT ↦ by
    have hv₁w : v₁ ∈ G.neighborFinset w := (st.T_init_S₀ y hyT).2 ▸
      (G.mem_neighborFinset y v₁).mpr
        ((G.mem_neighborFinset v₁ y).mp (Finset.mem_inter.mp hy).1).symm
    have hsub_T : insert w st.T_init ⊆ G.neighborFinset v₁ ∩ st.S := fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | htT
      · exact Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset v₁ t).mpr ((G.mem_neighborFinset t v₁).mp hv₁w).symm,
            st.w_mem⟩
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ t).mpr
          ((G.mem_neighborFinset t v₁).mp ((st.T_init_S₀ t htT).2.symm ▸ hv₁w)).symm,
          st.T_init_sub htT⟩
    have h1 := Finset.card_le_card hsub_T; rw [Finset.card_insert_of_notMem st.w_notMem_T] at h1
    rcases st.T_init_card with h_emp | hT2
    · rw [h_emp] at hyT; exact absurd hyT (Finset.notMem_empty _)
    · omega
  have hNS_pos : 1 ≤ #(G.neighborFinset v₁ ∩ st.S) := by
    by_cases h0 : st.stageOf v₁ = 0
    · rcases st.stageOf_zero v₁ hv₁S h0 with rfl | hT | hNw
      · exact absurd rfl hv₁_ne_w
      · exact absurd hT hv₁_nT
      · exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset v₁ w).mpr ((G.mem_neighborFinset w v₁).mp hNw).symm, st.w_mem⟩⟩
    · obtain ⟨x, hx⟩ := st.stage_has_prev_nbr v₁ hv₁S (by omega)
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).1⟩⟩
  have hNS_le2 : #(G.neighborFinset v₁ ∩ st.S) ≤ 2 := by omega
  have hpos_of_nNw : v₁ ∉ G.neighborFinset w → 1 ≤ st.stageOf v₁ := fun h ↦ by
    by_contra hlt; rcases st.stageOf_zero v₁ hv₁S (by omega) with rfl | hT | hNw <;>
      [exact hv₁_ne_w rfl; exact hv₁_nT hT; exact h hNw]
  have hT_no_adj_v₁ : ∀ t ∈ st.T_init, ¬ G.Adj t v₁ := fun t ht htv₁ ↦ hT_no_adj_S₀ t
    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ t).mpr htv₁.symm, st.T_init_sub ht⟩) ht
  have hcard_Am_le2 : 1 ≤ st.stageOf v₁ →
      #((st.S.filter (fun z ↦ st.stageOf z = st.stageOf v₁)) \ {v₁}) ≤ 2 := fun hpos ↦ by
    have hv₁_Am : v₁ ∈ st.S.filter (fun z ↦ st.stageOf z = st.stageOf v₁) :=
      Finset.mem_filter.mpr ⟨hv₁S, rfl⟩
    have h3 : #(st.S.filter (fun z ↦ st.stageOf z = st.stageOf v₁)) ≤ 3 :=
      st.stage_card_le (st.stageOf v₁) hpos (st.stageOf_le v₁ hv₁S)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv₁_Am),
      Finset.card_singleton]; omega
  have hno_child_eq : ∀ {y : V} {m : ℕ},
      (∀ z ∈ st.S.filter (fun u ↦ st.stageOf u = m), z = y) →
      #({u ∈ st.S | st.stageOf u = m}) ≤ 1 ∨
      (∃ u₁ u₂ u₃ : V, st.S.filter (fun u ↦ st.stageOf u = m) = {u₁, u₂, u₃} ∧
        G.Adj u₁ u₂ ∧ ¬ G.Adj u₁ u₃ ∧ ¬ G.Adj u₂ u₃) := fun huniq ↦ by
    refine Or.inl ?_; by_contra hgt1
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq (not_le.mp hgt1)
    obtain ⟨y₁, y₂, hy_ne, hU_eq⟩ := Finset.card_eq_two.mp hU_card
    exact hy_ne ((huniq y₁ (hU_sub (by rw [hU_eq]; simp))).trans
      (huniq y₂ (hU_sub (by rw [hU_eq]; simp))).symm)
  by_cases hNS1 : #(G.neighborFinset v₁ ∩ st.S) = 1
  · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hNS1
    have hx_mem : x ∈ G.neighborFinset v₁ ∩ st.S := hx_eq ▸ Finset.mem_singleton_self x
    have hv₁x : G.Adj v₁ x := (G.mem_neighborFinset v₁ x).mp (Finset.mem_inter.mp hx_mem).1
    have hx_nonT := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx_mem).2, hT_no_adj_S₀ x hx_mem⟩
    have hLx_pow : st.L x ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, st.card_L x hx_nonT⟩
    let p₀ : Fin 4 × Fin 4 := (st.c ⟨(x, v₁), hv₁x.symm⟩, st.c ⟨(v₁, x), hv₁x⟩)
    have hp₀_mem : p₀ ∈ (st.L v₁ \ st.L x) ×ˢ (st.L x \ st.L v₁) := Finset.mem_product.mpr
      ⟨st.mem_sdiff_nonT hx_nonT hv₁_nonT hv₁x.symm, st.mem_sdiff_nonT hv₁_nonT hx_nonT hv₁x⟩
    obtain ⟨L_alt, hLalt_pow, hLalt_ne, hp₀_in, hp₀_out, hLalt_root⟩ :=
      fin4_alt_list_of_pair (st.L v₁) hv₁_nonRoot (st.L x) hLx_pow p₀ hp₀_mem hv₁_ne01
    by_cases hLalt_r : L_alt ≠ rootList 4
    · refine st.finishModifyV1 slice hA2 hA3 hNL3 hindep hv₁ hv' hv'_ne hv'_compl hv₁_uniq
        hNS_le2 hLalt_pow hLalt_ne (c_mid := st.c)
        (fun a b ha hb hab ↦ by
          by_cases hav₁ : a = v₁
          · subst a; have hb_eq : b = x := by
              simpa [hx_eq] using Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset v₁ b).mpr hab, (Finset.mem_sdiff.mp hb).1⟩
            subst b; simp only [hv₁x.ne.symm, ↓reduceIte]; exact hp₀_out
          · by_cases hbv₁ : b = v₁
            · subst b; have ha_eq : a = x := by
                simpa [hx_eq] using Finset.mem_inter.mpr
                  ⟨(G.mem_neighborFinset v₁ a).mpr hab.symm, (Finset.mem_sdiff.mp ha).1⟩
              subst a; simp only [hv₁x.ne.symm, ↓reduceIte]; exact hp₀_in
            · simp only [hav₁, hbv₁, ↓reduceIte]; exact st.mem_sdiff_nonT ha hb hab)
        (fun t y ht hy hty ↦ by
          have hyv₁ : y ≠ v₁ := fun h ↦ hT_no_adj_v₁ t ht (h ▸ hty)
          simp only [hyv₁, ↓reduceIte]; exact st.mem_T_sdiff ht hy hty)
        st.disjoint_T_colors st.not_T_in_root st.w_incoming st.w_pairs_inj
        (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
        (fun m hm1 hm2 ↦ by
          rcases st.stage_fix m hm1 hm2 with h1 | h2 | ⟨p, hp1, hp2, hp3, hp4⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨p, hp1, hp2, trivial, hp3, hp4⟩))
        (fun h ↦ absurd h hLalt_r)
    · have hLalt_eq := not_not.mp hLalt_r; have hLx_ne_root := hLalt_root hLalt_eq
      have hx_nonRoot := mem_nonRootLists4_iff.mpr ⟨st.card_L x hx_nonT, hLx_ne_root⟩
      have hv₁_nNw : v₁ ∉ G.neighborFinset w := fun hv₁w ↦ hLx_ne_root (by
        have hmem : w ∈ G.neighborFinset v₁ ∩ st.S := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset v₁ w).mpr ((G.mem_neighborFinset w v₁).mp hv₁w).symm, st.w_mem⟩
        rw [hx_eq, Finset.mem_singleton] at hmem; exact hmem ▸ st.w_list)
      have hv₁_pos := hpos_of_nNw hv₁_nNw
      let m₀ := st.stageOf v₁; let Am := st.S.filter (fun z ↦ st.stageOf z = m₀)
      have hcard_Am_sd : #(Am \ {v₁}) ≤ 2 := hcard_Am_le2 hv₁_pos
      let usedPairs : Finset (Fin 4 × Fin 4) := (Am \ {v₁}).image fun u ↦
        if hxu : G.Adj x u then (st.c ⟨(x, u), hxu⟩, st.c ⟨(u, x), hxu.symm⟩) else (0, 0)
      let avail := ((Finset.univ \ st.L x) ×ˢ st.L x) \ (insert p₀ usedPairs)
      have hcard_avail : 1 ≤ #avail := by
        have hsub_tot : #((Finset.univ \ st.L x) ×ˢ st.L x) = 4 :=
          fin4_card_valid_pairs (st.L x) hLx_pow
        have hcard_ins : #(insert p₀ usedPairs) ≤ 3 := (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ (Finset.card_image_le.trans hcard_Am_sd))
        have hsum : #avail + #(((Finset.univ \ st.L x) ×ˢ st.L x) ∩ insert p₀ usedPairs) = 4 :=
          (Finset.card_sdiff_add_card_inter _ _).trans hsub_tot
        have hinter : #(((Finset.univ \ st.L x) ×ˢ st.L x) ∩ insert p₀ usedPairs) ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans hcard_ins
        omega
      obtain ⟨p₁, hp₁_av⟩ := Finset.card_pos.mp hcard_avail
      have hp₁_val := (Finset.mem_sdiff.mp hp₁_av).1
      have hp₁_not := (Finset.mem_sdiff.mp hp₁_av).2
      have hp₀_val : p₀ ∈ (Finset.univ \ st.L x) ×ˢ st.L x := Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₀_mem).1).2⟩,
          (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₀_mem).2).1⟩
      obtain ⟨L_new, hLnew_nr, hLnew_ne, hp₁_in, hp₁_out⟩ :=
        fin4_recolor_one_parent (st.L v₁) hv₁_nonRoot (st.L x) hx_nonRoot p₀ hp₀_val p₁ hp₁_val
          (fun h ↦ hp₁_not (h ▸ Finset.mem_insert_self _ _))
          (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₀_mem).1).1
          (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₀_mem).2).2
          (hLalt_eq ▸ (Finset.mem_sdiff.mp hp₀_in).1) (hLalt_eq ▸ (Finset.mem_sdiff.mp hp₀_out).2)
      refine st.recolorV1OneOrTwo (p_y := (0, 0)) slice hA2 hA3 hNL3 hindep hv₁ hv' hv'_ne
        hv'_compl hv₁_uniq hNS_le2 hv₁_nT hv₁_ne_w hv₁_nNw hT_no_adj_v₁ hv₁x hv₁_pos
        (Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (mem_nonRootLists4_iff.mp hLnew_nr).1⟩)
        hLnew_ne (fun h ↦ absurd h (mem_nonRootLists4_iff.mp hLnew_nr).2) hp₁_in hp₁_out
        (fun u hu hu_ne hxu ho hi ↦ hp₁_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨u, Finset.mem_sdiff.mpr ⟨hu, Finset.mem_singleton.not.mpr hu_ne⟩,
            by simp [hxu, ho, hi]⟩)))
        (Or.inl rfl) (fun b hb ↦ Or.inl (by simpa [hx_eq] using hb))
        fun m _ _ _ hp_adj ↦ hno_child_eq fun z hz ↦ by
          have hz_in : z ∈ G.neighborFinset v₁ ∩ st.S := Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset v₁ z).mpr (hp_adj z hz), (Finset.mem_filter.mp hz).1⟩
          simpa [hx_eq] using hz_in
  · have hNS2 : #(G.neighborFinset v₁ ∩ st.S) = 2 := by omega
    have hA2_eq : #slice.A = 2 := by omega
    have himg4_eq : #(slice.NL.image st.L) = 4 := by omega
    have hv₁_nNw := hv₁_nNw_of_4 himg4_eq; have hv₁_pos := hpos_of_nNw hv₁_nNw
    have hsub_tot : G.neighborFinset v₁ ⊆ st.S ∪ slice.A := by
      have hdisj : Disjoint (G.neighborFinset v₁ ∩ st.S) slice.A :=
        Finset.disjoint_left.mpr fun z hzS hzA ↦
          Finset.disjoint_left.mp slice.disjoint_A_S hzA (Finset.mem_inter.mp hzS).2
      have hsub_A : slice.A ⊆ G.neighborFinset v₁ := fun u hu ↦ (G.mem_neighborFinset v₁ u).mpr
        ((G.mem_neighborFinset u v₁).mp
          (Finset.mem_inter.mp ((slice.neighbors_inter_S_eq u hu).symm ▸ hv₁)).1).symm
      have hU_sub := Finset.union_subset (Finset.inter_subset_left (s₂ := st.S)) hsub_A
      have hcard_U : #((G.neighborFinset v₁ ∩ st.S) ∪ slice.A) = 4 := by
        rw [Finset.card_union_of_disjoint hdisj, hNS2, hA2_eq]
      have hdeg4 : #(G.neighborFinset v₁) ≤ 4 := by
        rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree v₁).trans hΔ.le
      rw [← Finset.eq_of_subset_of_card_le hU_sub (by omega)]
      exact Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
        Finset.subset_union_right
    obtain ⟨p₀, hp₀_mem⟩ := st.stage_has_prev_nbr v₁ hv₁S hv₁_pos
    have hp₀_NS : p₀ ∈ G.neighborFinset v₁ ∩ st.S := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hp₀_mem).1, (Finset.mem_filter.mp (Finset.mem_inter.mp hp₀_mem).2).1⟩
    have hrem1 : #((G.neighborFinset v₁ ∩ st.S) \ {p₀}) = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hp₀_NS),
        hNS2, Finset.card_singleton]
    obtain ⟨q₀, hq₀_eq⟩ := Finset.card_eq_one.mp hrem1
    have hq₀_NS := (Finset.mem_sdiff.mp (hq₀_eq ▸ Finset.mem_singleton_self q₀)).1
    have hpq_ne : p₀ ≠ q₀ := fun h ↦ (Finset.mem_sdiff.mp
      (hq₀_eq ▸ Finset.mem_singleton_self q₀)).2 (Finset.mem_singleton.mpr h.symm)
    have hp₀q₀_sub : ∀ b ∈ G.neighborFinset v₁ ∩ st.S, b = p₀ ∨ b = q₀ := fun b hb ↦ by
      by_cases hbp : b = p₀
      · exact Or.inl hbp
      · right; have hsd := Finset.mem_sdiff.mpr ⟨hb, Finset.mem_singleton.not.mpr hbp⟩
        rw [hq₀_eq, Finset.mem_singleton] at hsd; exact hsd
    let m₀ := st.stageOf v₁; have hm₀_le := st.stageOf_le v₁ hv₁S
    let Am := st.S.filter (fun z ↦ st.stageOf z = m₀)
    have hstep_xy : ∃ x y_keep : V,
        x ∈ G.neighborFinset v₁ ∩ st.S ∧ y_keep ∈ G.neighborFinset v₁ ∩ st.S ∧
        x ≠ y_keep ∧ st.stageOf x < m₀ ∧ (∀ b ∈ G.neighborFinset v₁ ∩ st.S, b = x ∨ b = y_keep) ∧
        StageFixExcept G st.S st.T_init st.stageOf st.c m₀ (some y_keep) := by
      rcases st.stage_fix m₀ hv₁_pos hm₀_le with
        h1 | h2 | ⟨p_s, hp_s_lt, hp_s_nT, hp_s_adj, hp_s_inj⟩
      · exact ⟨p₀, q₀, hp₀_NS, hq₀_NS, hpq_ne,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hp₀_mem).2).2, hp₀q₀_sub, Or.inl h1⟩
      · exact ⟨p₀, q₀, hp₀_NS, hq₀_NS, hpq_ne,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hp₀_mem).2).2, hp₀q₀_sub, Or.inr (Or.inl h2)⟩
      · by_cases hp_sq : p_s = q₀
        · exact ⟨q₀, p₀, hq₀_NS, hp₀_NS, hpq_ne.symm,
            hp_sq ▸ (Finset.mem_filter.mp hp_s_lt).2, fun b hb ↦ (hp₀q₀_sub b hb).symm,
            Or.inr (Or.inr ⟨p_s, hp_s_lt, hp_s_nT, hp_sq.symm ▸ hpq_ne.symm, hp_s_adj, hp_s_inj⟩)⟩
        · exact ⟨p₀, q₀, hp₀_NS, hq₀_NS, hpq_ne,
            (Finset.mem_filter.mp (Finset.mem_inter.mp hp₀_mem).2).2, hp₀q₀_sub,
            Or.inr (Or.inr ⟨p_s, hp_s_lt, hp_s_nT, hp_sq, hp_s_adj, hp_s_inj⟩)⟩
    obtain ⟨x, y_keep, hx_NS, hy_NS, hxy_ne, _, hNS_xy, hfix_m₀⟩ := hstep_xy
    have hv₁x : G.Adj v₁ x := (G.mem_neighborFinset v₁ x).mp (Finset.mem_inter.mp hx_NS).1
    have hx_nonT := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx_NS).2, hT_no_adj_S₀ x hx_NS⟩
    have hyv₁ : G.Adj y_keep v₁ :=
      ((G.mem_neighborFinset v₁ y_keep).mp (Finset.mem_inter.mp hy_NS).1).symm
    have hy_nonT :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy_NS).2, hT_no_adj_S₀ y_keep hy_NS⟩
    have hLx_pow : st.L x ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, st.card_L x hx_nonT⟩
    have hy_pow : st.L y_keep ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, st.card_L y_keep hy_nonT⟩
    have hcard_Am_sd : #(Am \ {v₁}) ≤ 2 := hcard_Am_le2 hv₁_pos
    let usedPairs : Finset (Fin 4 × Fin 4) := (Am \ {v₁}).image fun u ↦
      if hxu : G.Adj x u then (st.c ⟨(x, u), hxu⟩, st.c ⟨(u, x), hxu.symm⟩) else (0, 0)
    let avail := ((Finset.univ \ st.L x) ×ˢ st.L x) \ usedPairs
    have hcard_avail : 2 ≤ #avail := by
      have hcard_all := fin4_card_valid_pairs (st.L x) hLx_pow
      have hcard_used : #usedPairs ≤ 2 := Finset.card_image_le.trans hcard_Am_sd
      have hsum : #avail + #(((Finset.univ \ st.L x) ×ˢ st.L x) ∩ usedPairs) = 4 :=
        (Finset.card_sdiff_add_card_inter _ _).trans hcard_all
      have hinter : #(((Finset.univ \ st.L x) ×ˢ st.L x) ∩ usedPairs) ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hcard_used
      omega
    obtain ⟨P₂, hP₂_sub, hP₂_card⟩ := Finset.exists_subset_card_eq hcard_avail
    obtain ⟨p₁, p₂, hp₁₂_ne, hP₂_eq⟩ := Finset.card_eq_two.mp hP₂_card
    have hp₁_av : p₁ ∈ avail := hP₂_sub (by rw [hP₂_eq]; simp)
    have hp₂_av : p₂ ∈ avail := hP₂_sub (by rw [hP₂_eq]; simp)
    have hrec2 := fin4_recolor_two_parents (Lv₁ := st.L v₁) (Lq := st.L y_keep) hLx_pow
      (Finset.mem_sdiff.mp hp₁_av).1 (Finset.mem_sdiff.mp hp₂_av).1 hp₁₂_ne
    have hrun_pair : ∀ p_x ∈ avail, ∀ L_new ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        L_new ≠ st.L v₁ → L_new ≠ st.L y_keep → p_x.1 ∈ L_new \ st.L x → p_x.2 ∈ st.L x \ L_new →
        ∃ st' : BFSState4 G w, #st.S < #st'.S := by
      intro p_x hpx_av L_new hLnew_pow hLnew_v₁ hLnew_y hpx_in hpx_out
      have hpy_mem := Finset.mem_product.mp
        (sdiff_pair_nonempty4 (st.L y_keep) hy_pow L_new hLnew_pow hLnew_y).choose_spec
      refine st.recolorV1OneOrTwo slice hA2 hA3 hNL3 hindep hv₁ hv' hv'_ne hv'_compl hv₁_uniq
        hNS_le2 hv₁_nT hv₁_ne_w hv₁_nNw hT_no_adj_v₁ hv₁x hv₁_pos hLnew_pow hLnew_v₁
        (fun _ ↦ hsub_tot) hpx_in hpx_out
        (fun u hu hu_ne hxu ho hi ↦ (Finset.mem_sdiff.mp hpx_av).2 (Finset.mem_image.mpr
          ⟨u, Finset.mem_sdiff.mpr ⟨hu, Finset.mem_singleton.not.mpr hu_ne⟩,
            by simp [hxu, ho, hi]⟩))
        (Or.inr ⟨hxy_ne.symm, hy_nonT, hyv₁, hpy_mem.1, hpy_mem.2, hfix_m₀⟩) hNS_xy
        fun m _ _ hlt hp_adj ↦ hno_child_eq fun z hz ↦ by
          have hz_in : z ∈ G.neighborFinset v₁ ∩ st.S := Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset v₁ z).mpr (hp_adj z hz), (Finset.mem_filter.mp hz).1⟩
          have hzx : z ≠ x := fun h ↦ by
            have := (Finset.mem_filter.mp hz).2; rw [h] at this; omega
          exact (hNS_xy z hz_in).resolve_left hzx
    rcases hrec2 with ⟨L_new, hLnew_pow, hLnew_v₁, hLnew_y, hpx_in, hpx_out⟩ |
        ⟨L_new, hLnew_pow, hLnew_v₁, hLnew_y, hpx_in, hpx_out⟩
    · exact hrun_pair p₁ hp₁_av L_new hLnew_pow hLnew_v₁ hLnew_y hpx_in hpx_out
    · exact hrun_pair p₂ hp₂_av L_new hLnew_pow hLnew_v₁ hLnew_y hpx_in hpx_out

private lemma BFSState4.stepFour {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree = 4)
    {w : V} (hwt : G.degree w = 4) (st : BFSState4 G w) (hS : st.S ≠ Finset.univ) :
    ∃ st' : BFSState4 G w, #st.S < #st'.S := by
  let slice := st.nextSlice hG hS
  have hA3 : #slice.A ≤ 3 := by have := slice.card_A_le; omega
  by_cases hfree : #slice.A ≤ #(nonRootLists4 \ slice.NL.image st.L)
  · exact st.step_of_free_lists slice hA3 hfree
  · push Not at hfree
    by_cases hadj : ∃ u₁ ∈ slice.A, ∃ u₂ ∈ slice.A, G.Adj u₁ u₂
    · obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := hadj
      exact st.step_of_edge_in_A hΔ slice hA3 hfree hu₁ hu₂ h12
    · push Not at hadj
      have hA2 : 2 ≤ #slice.A := by
        have himg_sub := st.image_NL_subset_nonRootLists4 slice
        have hF_eq : #(nonRootLists4 \ slice.NL.image st.L) = 5 - #(slice.NL.image st.L) := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr himg_sub, card_nonRootLists4]
        have hNL4 : #slice.NL ≤ 4 := by
          have h1 := slice.card_NL_add_card_inter_A_le _ slice.A_nonempty.choose_spec
          have h2 := (G.degree_le_maxDegree slice.A_nonempty.choose).trans hΔ.le; omega
        have himg4 : #(slice.NL.image st.L) ≤ 4 := Finset.card_image_le.trans hNL4
        omega
      by_cases hcompl :
          ∃ v' ∈ slice.NL, Finset.univ \ st.L v' ∈ nonRootLists4 \ slice.NL.image st.L
      · obtain ⟨v', hv', hcf⟩ := hcompl
        exact st.step_of_free_compl slice hA3 hadj hv' hcf
      · push Not at hcompl
        exact st.step_modify_v1 hΔ hwt slice hA2 hA3 hfree hadj hcompl

/-- Every connected symmetric digraph of maximum degree `4` admits a distinguishing proper arc-
colouring of type I with `4` colours. -/
theorem distTypeIArcColorable_four_of_maxDegree_eq_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hΔ : G.maxDegree = 4) :
    G.toDigraph.DistTypeIArcColorable 4 := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨w, hw⟩ := exists_vertex_degree_eq_maxDegree G
  have hwt : G.degree w = 4 := hw.trans hΔ
  let T := Finset.univ.filter (fun u ↦ u ≠ w ∧ G.neighborFinset u = G.neighborFinset w)
  have hT_le3 : #T ≤ 3 := by
    have hNw4 : #(G.neighborFinset w) = 4 := by rw [G.card_neighborFinset_eq_degree, hwt]
    obtain ⟨z, hzNw⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset w))
    have hsub : insert w T ⊆ G.neighborFinset z := fun u hu ↦ by
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp hu with hw_eq | huT
      · subst hw_eq; exact ((G.mem_neighborFinset u z).mp hzNw).symm
      · exact ((G.mem_neighborFinset u z).mp ((Finset.mem_filter.mp huT).2.2 ▸ hzNw)).symm
    have hw_nT : w ∉ T := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw_nT, G.card_neighborFinset_eq_degree] at hle
    have hdz := (G.degree_le_maxDegree z).trans hΔ.le; omega
  by_cases hT3 : #T = 3
  · exact distTypeIArcColorable_four_of_three_twins hG hΔ hwt hT3
  · by_cases hT2 : #T = 2
    · obtain ⟨st₀⟩ := exists_initTwinsTwo G hΔ hwt hT2
      exact st₀.distTypeIArcColorable_of_step (BFSState4.stepFour hG hΔ hwt)
    · have hT1 : #T ≤ 1 := by omega
      exact (initTwinsLeOne G hΔ hwt hT1).distTypeIArcColorable_of_step
        (BFSState4.stepFour hG hΔ hwt)

/-- Every connected symmetric digraph of maximum degree `3` or `4` admits a distinguishing proper
arc-colouring of type I with `4` colours. -/
theorem distTypeIArcColorable_four_of_maxDegree_three_or_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hΔ3 : 3 ≤ G.maxDegree) (hΔ4 : G.maxDegree ≤ 4) :
    G.toDigraph.DistTypeIArcColorable 4 := by
  rcases (by omega : G.maxDegree = 3 ∨ G.maxDegree = 4) with h3 | h4
  · exact distTypeIArcColorable_four_of_maxDegree_eq_three G hG h3
  · exact distTypeIArcColorable_four_of_maxDegree_eq_four G hG h4

/-- For every connected graph `G` of maximum degree `3` or `4`,
`G.toDigraph.distTypeIArcChromaticIndex ≤ ⌈2 * √(G.maxDegree)⌉₊`. -/
theorem distTypeIArcChromaticIndex_le_of_maxDegree_three_or_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hΔ3 : 3 ≤ G.maxDegree) (hΔ4 : G.maxDegree ≤ 4) :
    G.toDigraph.distTypeIArcChromaticIndex ≤ ⌈2 * Real.sqrt G.maxDegree⌉₊ := by
  rw [Digraph.distTypeIArcChromaticIndex_le_iff hG.exists_distTypeIArcColorable_toDigraph,
    ceil_two_sqrt_eq_four hΔ3 hΔ4]
  exact distTypeIArcColorable_four_of_maxDegree_three_or_four G hG hΔ3 hΔ4

end Papers.arxiv_2506_13979
