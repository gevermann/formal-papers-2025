module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10136.OuterplanarShadows
public import Papers.arxiv_2502_10136.OuterplanarTreeDecomp
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Blocks
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Outerplanar Graphs: Exact Radius Capture Number and Corollaries

Completes Section 5.1 (`\label{sec:outerplanar}`, `main.tex`,
lines 375–397) and the uniform-face girth sharpness remark (`main.tex:164`) of Tanja Dravec,
Vesna Iršič Chenoweth, and Andrej Taranenko, *The radius capture number* (`arXiv:2502.10136`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_10136.BoundedDiamTreeDecomp.isRadiusCaptureWin`: cop capture strategy with
  capture radius `R - 1` on any connected graph admitting a `BoundedDiamTreeDecomp G R` (`1 ≤ R`).
* `Papers.arxiv_2502_10136.radiusCaptureNumber_of_isOuterplanar_of_isAcyclic`: every finite
  connected acyclic outerplanar graph has `radiusCaptureNumber G = 0`.
* `Papers.arxiv_2502_10136.radiusCaptureNumber_of_isOuterplanar`: Theorem
  (`\label{thm:outerplanar}`, `main.tex:382–384`) proving
  `radiusCaptureNumber G = ((C.card / 2 - 1 : ℕ) : ℕ∞)` for a longest inner face `C` of a finite
  connected outerplanar graph `G`.
* `Papers.arxiv_2502_10136.radiusCaptureNumber_of_isOuterplanar_eq_maxInnerFaceLen`: general
  formula `radiusCaptureNumber G = ((maxInnerFaceLen G / 2 - 1 : ℕ) : ℕ∞)` for every finite
  connected outerplanar graph `G`.
* `Papers.arxiv_2502_10136.radiusCaptureNumber_le_one_iff_innerFaces_le_five`: Dang (2011)
  characterization (`main.tex:380`): `radiusCaptureNumber G ≤ 1` iff every inner face has at most
  `5` vertices.
* `Papers.arxiv_2502_10136.radiusCaptureNumber_of_isOuterplanar_uniform_face_eq_girth`:
  sharpness corollary (`main.tex:164`) for outerplanar graphs whose inner faces all have equal
  length.
* Concrete witnesses: `pathGraph 4` (`rc = 0`), `chordedCycle 5` (non-cycle outerplanar graph with
  `rc = 1`), and `chordedCycle 6` (non-uniform outerplanar graph with `girth = 3 < 5 =
  maxInnerFaceLen` and `rc = 1`).

## Source correspondence

* Section 5.1 (`\label{sec:outerplanar}`, `main.tex:380–395`):
  * Theorem (`\label{thm:outerplanar}`, `main.tex:382–384`):
    `BoundedDiamTreeDecomp.isRadiusCaptureWin`, `radiusCaptureNumber_of_isOuterplanar`,
    `radiusCaptureNumber_of_isOuterplanar_eq_maxInnerFaceLen`,
    `radiusCaptureNumber_of_isOuterplanar_of_isAcyclic`.
  * Dang (2011) characterization (`main.tex:380`):
    `radiusCaptureNumber_le_one_iff_innerFaces_le_five`.
* Section 1 (`main.tex:164`):
  `radiusCaptureNumber_of_isOuterplanar_uniform_face_eq_girth`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2502_10136

/-! ### 1. Cop Capture Strategy on Bounded-Diameter Tree Decompositions -/

section TreeDecompCapture

variable {V : Type*}

private noncomputable def robberTreeComp {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) (t₀ : Fin D.numBags) (r : V) :
    Finset (Fin D.numBags) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun s ↦ ∃ (hs : s ≠ t₀) (t_r : Fin D.numBags),
    r ∈ D.bags t_r ∧ ∃ htr : t_r ≠ t₀,
      (D.tree.induce ({t₀}ᶜ : Set (Fin D.numBags))).Reachable ⟨t_r, htr⟩ ⟨s, hs⟩

private lemma mem_robberTreeComp_iff {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) (t₀ : Fin D.numBags) (r : V) (s : Fin D.numBags) :
    s ∈ robberTreeComp D t₀ r ↔ ∃ (hs : s ≠ t₀) (t_r : Fin D.numBags),
      r ∈ D.bags t_r ∧ ∃ htr : t_r ≠ t₀,
        (D.tree.induce ({t₀}ᶜ : Set (Fin D.numBags))).Reachable ⟨t_r, htr⟩ ⟨s, hs⟩ := by
  classical
  simp [robberTreeComp]

private lemma reachable_induce_compl_of_mem_fiber {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) {t₀ t₁ t₂ : Fin D.numBags} {r : V}
    (hr : r ∉ D.bags t₀) (ht₁ : r ∈ D.bags t₁) (ht₂ : r ∈ D.bags t₂)
    (ht₁_ne : t₁ ≠ t₀) (ht₂_ne : t₂ ≠ t₀) :
    (D.tree.induce ({t₀}ᶜ : Set (Fin D.numBags))).Reachable ⟨t₁, ht₁_ne⟩ ⟨t₂, ht₂_ne⟩ := by
  obtain ⟨p⟩ := D.isTreeDecomp.preconnected_fiber r ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
  let ι : D.tree.induce {t : Fin D.numBags | r ∈ D.bags t} →g
      D.tree.induce ({t₀}ᶜ : Set (Fin D.numBags)) :=
    { toFun := fun z ↦ ⟨z.1, fun h ↦ hr (h ▸ z.2)⟩
      map_rel' := fun h ↦ h }
  exact ⟨(p.map ι).copy rfl rfl⟩

private lemma exists_adj_mem_robberTreeComp {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) {t₀ : Fin D.numBags} {r : V} (hr : r ∉ D.bags t₀) :
    ∃ t_next : Fin D.numBags, D.tree.Adj t₀ t_next ∧ t_next ∈ robberTreeComp D t₀ r := by
  obtain ⟨t_r, htr⟩ := D.isTreeDecomp.exists_mem_of_vertex r
  have hne : t₀ ≠ t_r := fun h ↦ hr (h ▸ htr)
  obtain ⟨p, hp_path, -⟩ := D.isTreeDecomp.isTree.existsUnique_path t₀ t_r
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ t_next _ hadj q =>
    have hq_not : t₀ ∉ q.support := ((Walk.cons_isPath_iff hadj q).mp hp_path).2
    have hq_sub : ∀ z ∈ q.support, z ∈ ({t₀}ᶜ : Set (Fin D.numBags)) :=
      fun z hz heq ↦ hq_not (heq ▸ hz)
    have htn_ne : t_next ≠ t₀ := hadj.ne.symm
    have htr_ne : t_r ≠ t₀ := hne.symm
    let q' : (D.tree.induce ({t₀}ᶜ : Set (Fin D.numBags))).Walk ⟨t_next, htn_ne⟩ ⟨t_r, htr_ne⟩ :=
      q.induce ({t₀}ᶜ) hq_sub
    refine ⟨t_next, hadj, (mem_robberTreeComp_iff D t₀ r t_next).mpr ?_⟩
    exact ⟨htn_ne, t_r, htr, htr_ne, ⟨q'.reverse⟩⟩

private lemma robberTreeComp_eq_of_isStepOrStay {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) {t₀ : Fin D.numBags} {r r' : V}
    (hr : r ∉ D.bags t₀) (hr' : r' ∉ D.bags t₀) (hstep : G.IsStepOrStay r r') :
    robberTreeComp D t₀ r' = robberTreeComp D t₀ r := by
  rcases hstep with rfl | hadj
  · rfl
  · obtain ⟨t_mid, hm₁, hm₂⟩ := D.isTreeDecomp.exists_bag_of_adj hadj
    have hmid : t_mid ≠ t₀ := fun h ↦ hr (h ▸ hm₁)
    ext s
    rw [mem_robberTreeComp_iff, mem_robberTreeComp_iff]
    refine ⟨fun ⟨hs, t_r', ht_r', ht_r'_ne, hreach⟩ ↦ ?_,
      fun ⟨hs, t_r, ht_r, ht_r_ne, hreach⟩ ↦ ?_⟩
    · have hbridge := reachable_induce_compl_of_mem_fiber D hr' hm₂ ht_r' hmid ht_r'_ne
      exact ⟨hs, t_mid, hm₁, hmid, hbridge.trans hreach⟩
    · have hbridge := reachable_induce_compl_of_mem_fiber D hr hm₁ ht_r hmid ht_r_ne
      exact ⟨hs, t_mid, hm₂, hmid, hbridge.trans hreach⟩

private noncomputable def measureComp {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) (t₀ : Fin D.numBags) (r : V) : ℕ :=
  let _ := Classical.propDecidable
  if r ∈ D.bags t₀ then 0 else (robberTreeComp D t₀ r).card

private lemma measureComp_pos_of_not_mem {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) {t₀ : Fin D.numBags} {r : V} (hr : r ∉ D.bags t₀) :
    0 < measureComp D t₀ r := by
  classical
  simp only [measureComp, hr, ↓reduceIte]
  obtain ⟨t_next, _, hmem⟩ := exists_adj_mem_robberTreeComp D hr
  exact Finset.card_pos.mpr ⟨t_next, hmem⟩

private lemma exists_path_induce_compl {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) {a b x : Fin D.numBags}
    {ha : a ∈ ({x}ᶜ : Set (Fin D.numBags))} {hb : b ∈ ({x}ᶜ : Set (Fin D.numBags))}
    (hreach : (D.tree.induce ({x}ᶜ : Set (Fin D.numBags))).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ p : D.tree.Walk a b, p.IsPath ∧ x ∉ p.support := by
  obtain ⟨w⟩ := hreach
  let ι : D.tree.induce ({x}ᶜ : Set (Fin D.numBags)) →g D.tree :=
    { toFun := Subtype.val, map_rel' := fun h ↦ h }
  let p := w.toPath.val.map ι
  refine ⟨p, w.toPath.property.map Subtype.coe_injective, fun hx ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨⟨z, hz⟩, _, hzx⟩ := hx
  exact hz hzx

private lemma measureComp_next_lt {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) {t₀ t_next : Fin D.numBags} {r : V}
    (hr : r ∉ D.bags t₀) (hadj : D.tree.Adj t₀ t_next)
    (hmem : t_next ∈ robberTreeComp D t₀ r) :
    measureComp D t_next r < measureComp D t₀ r := by
  classical
  have h0 : measureComp D t₀ r = (robberTreeComp D t₀ r).card := by
    simp [measureComp, hr]
  rw [h0]
  by_cases hr_next : r ∈ D.bags t_next
  · simp only [measureComp, hr_next, ↓reduceIte]
    exact Finset.card_pos.mpr ⟨t_next, hmem⟩
  · simp only [measureComp, hr_next, ↓reduceIte]
    obtain ⟨t_r₀, htr₀⟩ := D.isTreeDecomp.exists_mem_of_vertex r
    have htr₀_ne₀ : t_r₀ ≠ t₀ := fun h ↦ hr (h ▸ htr₀)
    have htr₀_ne₁ : t_r₀ ≠ t_next := fun h ↦ hr_next (h ▸ htr₀)
    obtain ⟨htn_ne, t_r₁, htr₁, htr₁_ne, hreach₁⟩ :=
      (mem_robberTreeComp_iff D t₀ r t_next).mp hmem
    have hreach_r₀_tn :=
      (reachable_induce_compl_of_mem_fiber D hr htr₀ htr₁ htr₀_ne₀ htr₁_ne).trans hreach₁
    obtain ⟨p, hp_path, hp_not⟩ := exists_path_induce_compl D hreach_r₀_tn
    have hp₀_path : (Walk.cons hadj p.reverse).IsPath := by
      refine (Walk.cons_isPath_iff hadj p.reverse).mpr ⟨hp_path.reverse, fun hmem₀ ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hmem₀
      exact hp_not hmem₀
    have htn_supp : t_next ∈ (Walk.cons hadj p.reverse).support :=
      List.mem_cons_of_mem t₀ p.reverse.start_mem_support
    have hsub : robberTreeComp D t_next r ⊆ (robberTreeComp D t₀ r).erase t_next := by
      intro s hs
      obtain ⟨hs_ne₁, t_r₂, htr₂, htr₂_ne, hreach₂⟩ :=
        (mem_robberTreeComp_iff D t_next r s).mp hs
      have hreach_r₀_s :=
        (reachable_induce_compl_of_mem_fiber D hr_next htr₀ htr₂ htr₀_ne₁ htr₂_ne).trans hreach₂
      obtain ⟨q, hq_path, hq_not⟩ := exists_path_induce_compl D hreach_r₀_s
      have hq_not₀ : t₀ ∉ q.support := by
        intro ht₀q
        have hq₀_path : (q.takeUntil t₀ ht₀q).reverse.IsPath :=
          (hq_path.takeUntil ht₀q).reverse
        have heq := (D.isTreeDecomp.isTree.existsUnique_path t₀ t_r₀).unique hq₀_path hp₀_path
        have hmem_take : t_next ∈ (q.takeUntil t₀ ht₀q).reverse.support := by
          rw [heq]; exact htn_supp
        rw [Walk.support_reverse, List.mem_reverse] at hmem_take
        have hsub_q : (q.takeUntil t₀ ht₀q).support ⊆ q.support := by
          have hspec := congrArg Walk.support (q.take_spec ht₀q)
          intro z hz
          rw [← hspec]
          exact Walk.support_subset_support_append_left _ _ hz
        exact hq_not (hsub_q hmem_take)
      have hs_ne₀ : s ≠ t₀ := fun h ↦ hq_not₀ (h ▸ q.end_mem_support)
      have hq_sub : ∀ z ∈ q.support, z ∈ ({t₀}ᶜ : Set (Fin D.numBags)) :=
        fun z hz heq ↦ hq_not₀ (heq ▸ hz)
      refine Finset.mem_erase.mpr ⟨hs_ne₁, (mem_robberTreeComp_iff D t₀ r s).mpr ?_⟩
      exact ⟨hs_ne₀, t_r₀, htr₀, htr₀_ne₀, ⟨q.induce ({t₀}ᶜ) hq_sub⟩⟩
    exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hmem)

private noncomputable def nextBagFromComp {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) (t₀ : Fin D.numBags) (C : Finset (Fin D.numBags)) :
    Fin D.numBags :=
  let _ := Classical.propDecidable
  if h : ∃ t : Fin D.numBags, D.tree.Adj t₀ t ∧ t ∈ C then h.choose else t₀

private lemma nextBagFromComp_spec {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) {t₀ : Fin D.numBags} {r : V} (hr : r ∉ D.bags t₀) :
    D.tree.Adj t₀ (nextBagFromComp D t₀ (robberTreeComp D t₀ r)) ∧
      nextBagFromComp D t₀ (robberTreeComp D t₀ r) ∈ robberTreeComp D t₀ r := by
  classical
  have hex : ∃ t : Fin D.numBags, D.tree.Adj t₀ t ∧ t ∈ robberTreeComp D t₀ r :=
    exists_adj_mem_robberTreeComp D hr
  simp only [nextBagFromComp, hex, ↓reduceDIte]
  exact hex.choose_spec

private noncomputable def gateDist {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) (t₀ t_next : Fin D.numBags) (c : V) : ℕ :=
  @dite ℕ (c ∈ D.bags t₀ ∧ D.tree.Adj t₀ t_next) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun d ↦ ∃ g : D.bags t₀, g.1 ∈ D.bags t_next ∧
      (G.induce (D.bags t₀)).dist ⟨c, h.1⟩ g = d) (Classical.decPred _)
      (let ⟨g₀, hg₀₀, hg₀₁⟩ := D.adj_inter_nonempty h.2
       ⟨_, ⟨g₀, hg₀₀⟩, hg₀₁, rfl⟩))
    (fun _ ↦ 0)

private lemma gateDist_spec {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) {t₀ t_next : Fin D.numBags} {c : V}
    (hc : c ∈ D.bags t₀) (hadj : D.tree.Adj t₀ t_next) :
    ∃ g : D.bags t₀, g.1 ∈ D.bags t_next ∧
      (G.induce (D.bags t₀)).dist ⟨c, hc⟩ g = gateDist D t₀ t_next c := by
  have h : c ∈ D.bags t₀ ∧ D.tree.Adj t₀ t_next := ⟨hc, hadj⟩
  dsimp only [gateDist]
  split_ifs
  exact @Nat.find_spec (fun d ↦ ∃ g : D.bags t₀, g.1 ∈ D.bags t_next ∧
    (G.induce (D.bags t₀)).dist ⟨c, hc⟩ g = d) (Classical.decPred _) _

private lemma gateDist_le {G : SimpleGraph V} {R : ℕ}
    (D : BoundedDiamTreeDecomp G R) {t₀ t_next : Fin D.numBags} {c : V}
    (hc : c ∈ D.bags t₀) (hadj : D.tree.Adj t₀ t_next)
    {g : D.bags t₀} (hg : g.1 ∈ D.bags t_next) :
    gateDist D t₀ t_next c ≤ (G.induce (D.bags t₀)).dist ⟨c, hc⟩ g := by
  have h : c ∈ D.bags t₀ ∧ D.tree.Adj t₀ t_next := ⟨hc, hadj⟩
  dsimp only [gateDist]
  split_ifs
  exact @Nat.find_min' (fun d ↦ ∃ g' : D.bags t₀, g'.1 ∈ D.bags t_next ∧
    (G.induce (D.bags t₀)).dist ⟨c, hc⟩ g' = d) (Classical.decPred _) _ _ ⟨g, hg, rfl⟩

private lemma copTurnRadiusCaptures_of_boundedDiamTreeDecomp {G : SimpleGraph V} {R : ℕ}
    (hG : G.Connected) (hR : 1 ≤ R) (D : BoundedDiamTreeDecomp G R) :
    ∀ (m₁ m₂ : ℕ) (t₀ : Fin D.numBags) (c r : V),
      c ∈ D.bags t₀ → measureComp D t₀ r = m₁ →
      gateDist D t₀ (nextBagFromComp D t₀ (robberTreeComp D t₀ r)) c = m₂ →
      CopTurnRadiusCaptures G (R - 1) c r := by
  intro m₁
  induction m₁ using Nat.strong_induction_on with
  | ind m₁ ih₁ =>
    intro m₂
    induction m₂ using Nat.strong_induction_on with
    | ind m₂ ih₂ =>
      intro t₀ c r hc hm₁ hm₂
      by_cases hr : r ∈ D.bags t₀
      · have hdist_bag := D.bag_edist_le t₀ ⟨c, hc⟩ ⟨r, hr⟩
        let ι : G.induce (D.bags t₀) →g G := { toFun := Subtype.val, map_rel' := fun h ↦ h }
        have hed : G.edist c r ≤ R := (Hom.edist_le ι ⟨c, hc⟩ ⟨r, hr⟩).trans hdist_bag
        rw [← (hG c r).coe_dist_eq_edist, Nat.cast_le] at hed
        by_cases hd : G.dist c r ≤ R - 1
        · exact .caught (by rw [← (hG c r).coe_dist_eq_edist, Nat.cast_le]; exact hd)
        · have hd_eq : G.dist c r = R := by omega
          obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist c r
          rw [hd_eq] at hp_len
          cases p with
          | nil => simp at hp_len; omega
          | @cons _ c' _ hadj q =>
            have hq_len : q.length = R - 1 := by simp at hp_len; omega
            refine .copWin (Or.inr hadj) ?_
            exact (SimpleGraph.edist_le q).trans (Nat.cast_le.mpr hq_len.le)
      · set t_next := nextBagFromComp D t₀ (robberTreeComp D t₀ r)
        obtain ⟨hadj, hmem⟩ := nextBagFromComp_spec D hr
        by_cases hc_next : c ∈ D.bags t_next
        · have hlt : measureComp D t_next r < m₁ :=
            hm₁ ▸ measureComp_next_lt D hr hadj hmem
          exact ih₁ (measureComp D t_next r) hlt _ t_next c r hc_next rfl rfl
        · obtain ⟨g, hg_next, hdist_g⟩ := gateDist_spec D hc hadj
          have hne_cg : (⟨c, hc⟩ : D.bags t₀) ≠ g := fun heq ↦
            hc_next (by rw [show c = g.1 from congrArg Subtype.val heq]; exact hg_next)
          have hpos_g : 0 < (G.induce (D.bags t₀)).dist ⟨c, hc⟩ g :=
            (D.bag_connected t₀ ⟨c, hc⟩ g).pos_dist_of_ne hne_cg
          obtain ⟨p, hp_len⟩ := (D.bag_connected t₀).exists_walk_length_eq_dist ⟨c, hc⟩ g
          rw [hdist_g, hm₂] at hp_len hpos_g
          have hm₂_pos : 0 < m₂ := hpos_g
          cases p with
          | nil => simp at hp_len; omega
          | @cons _ c' _ hadj_bag q =>
            have hq_len : q.length = m₂ - 1 := by simp at hp_len; omega
            have hdist_c' : (G.induce (D.bags t₀)).dist c' g ≤ m₂ - 1 :=
              (SimpleGraph.dist_le q).trans hq_len.le
            have hgate_c' : gateDist D t₀ t_next c'.1 ≤ m₂ - 1 :=
              (gateDist_le D c'.2 hadj hg_next).trans hdist_c'
            refine .step (Or.inr hadj_bag) fun r' hr' ↦ ?_
            by_cases hr'₀ : r' ∈ D.bags t₀
            · have hm₁_pos : 0 < m₁ := hm₁ ▸ measureComp_pos_of_not_mem D hr
              have hm₁_r' : measureComp D t₀ r' = 0 := by simp [measureComp, hr'₀]
              exact ih₁ 0 hm₁_pos _ t₀ c'.1 r' c'.2 hm₁_r' rfl
            · have hcomp_eq : robberTreeComp D t₀ r' = robberTreeComp D t₀ r :=
                robberTreeComp_eq_of_isStepOrStay D hr hr'₀ hr'
              have hm₁_r' : measureComp D t₀ r' = m₁ := by
                rw [← hm₁]; simp [measureComp, hr, hr'₀, hcomp_eq]
              have ht_next_eq :
                  nextBagFromComp D t₀ (robberTreeComp D t₀ r') = t_next := by
                simp only [t_next, hcomp_eq]
              have hlt₂ :
                  gateDist D t₀ (nextBagFromComp D t₀ (robberTreeComp D t₀ r')) c'.1 < m₂ := by
                rw [ht_next_eq]; omega
              exact ih₂ _ hlt₂ t₀ c'.1 r' c'.2 hm₁_r' rfl

/-- **Bounded-diameter tree-decomposition cop capture**: if `G` is connected, `1 ≤ R`, and `G`
admits a `BoundedDiamTreeDecomp G R`, then `IsRadiusCaptureWin G (R - 1)` holds. -/
theorem BoundedDiamTreeDecomp.isRadiusCaptureWin {G : SimpleGraph V} {R : ℕ}
    (hG : G.Connected) (hR : 1 ≤ R) (D : BoundedDiamTreeDecomp G R) :
    IsRadiusCaptureWin G (R - 1) := by
  let t₀ : Fin D.numBags := ⟨0, D.pos_numBags⟩
  obtain ⟨⟨c₁, hc₁⟩⟩ := (D.bag_connected t₀).nonempty
  refine ⟨c₁, fun r₁ ↦ ?_⟩
  exact copTurnRadiusCaptures_of_boundedDiamTreeDecomp hG hR D _ _ t₀ c₁ r₁ hc₁ rfl rfl

end TreeDecompCapture

/-! ### 2. Main Section 5.1 Outerplanar Theorems and Corollaries -/

section OuterplanarMain

variable {V : Type*}

/-- Every finite connected acyclic outerplanar graph (i.e. finite tree) has
`radiusCaptureNumber G = 0`. -/
theorem radiusCaptureNumber_of_isOuterplanar_of_isAcyclic [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hO : G.IsOuterplanar) (hA : G.IsAcyclic) :
    radiusCaptureNumber G = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨D⟩ := exists_boundedDiamTreeDecomp_of_isOuterplanar hG hO
  rw [maxInnerFaceLen_eq_zero_iff_isAcyclic.mpr hA] at D
  have hwin := D.isRadiusCaptureWin hG le_rfl
  simpa using radiusCaptureNumber_le_of_isRadiusCaptureWin hwin

/-- General outerplanar formula: for every finite connected outerplanar graph `G`,
`radiusCaptureNumber G = ((maxInnerFaceLen G / 2 - 1 : ℕ) : ℕ∞)`. -/
theorem radiusCaptureNumber_of_isOuterplanar_eq_maxInnerFaceLen [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hO : G.IsOuterplanar) :
    radiusCaptureNumber G = ((maxInnerFaceLen G / 2 - 1 : ℕ) : ℕ∞) := by
  classical
  by_cases hA : G.IsAcyclic
  · rw [radiusCaptureNumber_of_isOuterplanar_of_isAcyclic hG hO hA,
      maxInnerFaceLen_eq_zero_iff_isAcyclic.mpr hA]
    simp
  · obtain ⟨C₀, hC₀, _⟩ := exists_isInnerFace_card_eq_girth hA
    let faces := Finset.univ.filter (IsInnerFace G)
    have hfaces_ne : faces.Nonempty := ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ C₀, hC₀⟩⟩
    obtain ⟨C, hC_mem, hC_sup⟩ := faces.exists_mem_eq_sup hfaces_ne Finset.card
    have hC : IsInnerFace G C := (Finset.mem_filter.mp hC_mem).2
    have hmax_eq : maxInnerFaceLen G = C.card := by
      rw [maxInnerFaceLen_def]
      exact hC_sup
    have hC3 : 3 ≤ C.card := hC.three_le_card
    have hR1 : 1 ≤ maxInnerFaceLen G / 2 := by omega
    obtain ⟨D⟩ := exists_boundedDiamTreeDecomp_of_isOuterplanar hG hO
    have hmax_eq' : max 1 (maxInnerFaceLen G / 2) = maxInnerFaceLen G / 2 := max_eq_right hR1
    rw [hmax_eq'] at D
    have hle := radiusCaptureNumber_le_of_isRadiusCaptureWin (D.isRadiusCaptureWin hG hR1)
    have hge := div_two_sub_one_le_radiusCaptureNumber_of_isInnerFace hG hO hC
    rw [← hmax_eq] at hge
    exact le_antisymm hle hge

/-- **Theorem (`\label{thm:outerplanar}`, `main.tex:382–384`)**: for every finite connected
outerplanar graph `G` and longest inner face `C` of `G`,
`radiusCaptureNumber G = ((C.card / 2 - 1 : ℕ) : ℕ∞)`. -/
theorem radiusCaptureNumber_of_isOuterplanar [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hO : G.IsOuterplanar) {C : Finset V} (hC : IsInnerFace G C)
    (hmax : ∀ C' : Finset V, IsInnerFace G C' → C'.card ≤ C.card) :
    radiusCaptureNumber G = ((C.card / 2 - 1 : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hle : C.card ≤ maxInnerFaceLen G := hC.card_le_maxInnerFaceLen
  have hge : maxInnerFaceLen G ≤ C.card := by
    rw [maxInnerFaceLen_def]
    exact Finset.sup_le fun C' hC' ↦ hmax C' (Finset.mem_filter.mp hC').2
  rw [radiusCaptureNumber_of_isOuterplanar_eq_maxInnerFaceLen hG hO, le_antisymm hge hle]

/-- **Dang (2011) characterization (`main.tex:380`)**: a finite connected outerplanar graph `G`
satisfies `radiusCaptureNumber G ≤ 1` if and only if every inner face of `G` has at most `5`
vertices. -/
theorem radiusCaptureNumber_le_one_iff_innerFaces_le_five [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hO : G.IsOuterplanar) :
    radiusCaptureNumber G ≤ 1 ↔ ∀ C : Finset V, IsInnerFace G C → C.card ≤ 5 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun hle C hC ↦ ?_, fun hall ↦ ?_⟩
  · have h := (div_two_sub_one_le_radiusCaptureNumber_of_isInnerFace hG hO hC).trans hle
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Nat.cast_le] at h
    omega
  · rw [radiusCaptureNumber_of_isOuterplanar_eq_maxInnerFaceLen hG hO,
      show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
    have hmax : maxInnerFaceLen G ≤ 5 := by
      rw [maxInnerFaceLen_def]
      exact Finset.sup_le fun C hC ↦ hall C (Finset.mem_filter.mp hC).2
    omega

/-- **Uniform-face outerplanar girth sharpness (`main.tex:164`)**: if `G` is a finite connected
non-acyclic outerplanar graph whose inner faces all have equal cardinality, then
`radiusCaptureNumber G = ((G.girth / 2 - 1 : ℕ) : ℕ∞)`. -/
theorem radiusCaptureNumber_of_isOuterplanar_uniform_face_eq_girth [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hO : G.IsOuterplanar) (hna : ¬ G.IsAcyclic)
    (huni : ∃ L : ℕ, ∀ C : Finset V, IsInnerFace G C → C.card = L) :
    radiusCaptureNumber G = ((G.girth / 2 - 1 : ℕ) : ℕ∞) := by
  obtain ⟨C, hC, hCg⟩ := exists_isInnerFace_card_eq_girth hna
  obtain ⟨L, hL⟩ := huni
  rw [← hCg]
  exact radiusCaptureNumber_of_isOuterplanar hG hO hC fun C' hC' ↦ by rw [hL C' hC', hL C hC]

end OuterplanarMain

/-! ### 3. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma cycleGraph_adj_iff_val {m : ℕ} (hm : 2 ≤ m) {u v : Fin m} :
    (cycleGraph m).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = m) ∨ (v.val = 0 ∧ u.val + 1 = m) := by
  rw [cycleGraph_adj']
  have hsub (a b : Fin m) : (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val + 1 = m) := by
    rw [Fin.val_sub]
    by_cases hba : b.val ≤ a.val
    · rw [show m - b.val + a.val = m + (a.val - b.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun h ↦ Or.inl (by omega), fun h ↦ ?_⟩
      rcases h with h1 | ⟨ha0, hbm⟩ <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun h ↦ Or.inr ⟨by omega, by omega⟩, fun h ↦ ?_⟩
      rcases h with h1 | ⟨ha0, hbm⟩ <;> omega
  rw [hsub u v, hsub v u]
  tauto

/-- `cycleGraph n` with a single added chord `{0, 2}`. Used for concrete non-cycle and non-uniform
outerplanar witnesses (`n = 5, 6`). -/
def chordedCycle (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (cycleGraph n).Adj u v ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0)
  symm := ⟨fun {u v} h ↦ by
    rcases h with h | ⟨h0, h2⟩ | ⟨h2, h0⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h0⟩)
    · exact Or.inr (Or.inl ⟨h0, h2⟩)⟩
  loopless := ⟨fun {u} h ↦ by
    rcases h with h | ⟨h0, h2⟩ | ⟨h2, h0⟩
    · exact (cycleGraph n).ne_of_adj h rfl
    · omega
    · omega⟩

/-- Adjacency characterization for `chordedCycle`. -/
@[simp]
theorem chordedCycle_adj_iff {n : ℕ} {u v : Fin n} :
    (chordedCycle n).Adj u v ↔
      (cycleGraph n).Adj u v ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 0) :=
  Iff.rfl

private lemma connected_chordedCycle {n : ℕ} (hn : 1 ≤ n) : (chordedCycle n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcyc : (cycleGraph (m + 1)).Connected := connected_cycleGraph_add_one
  exact ⟨fun u v ↦ (hcyc u v).map ⟨id, fun h ↦ Or.inl h⟩⟩

private lemma isOuterplanar_chordedCycle {n : ℕ} (hn : 4 ≤ n) :
    (chordedCycle n).IsOuterplanar := by
  refine HasNoncrossingEdges.isOuterplanar ?_
  rw [hasNoncrossingEdges_iff]
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  have hn2 : 2 ≤ n := by omega
  rw [chordedCycle_adj_iff, cycleGraph_adj_iff_val hn2] at hik hjl
  rw [Fin.lt_def] at hij hjk hkl
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt; have hl := l.isLt
  rcases hik with (hik | hik | ⟨hi0, hk1⟩ | ⟨hk0, hi1⟩) | ⟨hi0, hk2⟩ | ⟨hi2, hk0⟩ <;>
    rcases hjl with (hjl | hjl | ⟨hj0, hl1⟩ | ⟨hl0, hj1⟩) | ⟨hj0, hl2⟩ | ⟨hj2, hl0⟩ <;>
    omega

private lemma not_iso_cycleGraph_chordedCycle {n m : ℕ} (hn : 5 ≤ n)
    (φ : chordedCycle n ≃g cycleGraph m) : False := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let vₙ : Fin n := ⟨n - 1, by omega⟩
  have h01 : (chordedCycle n).Adj v₀ v₁ :=
    Or.inl ((cycleGraph_adj_iff_val (by omega)).mpr (Or.inl rfl))
  have h02 : (chordedCycle n).Adj v₀ v₂ := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h0n : (chordedCycle n).Adj v₀ vₙ :=
    Or.inl ((cycleGraph_adj_iff_val (by omega)).mpr
      (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [vₙ]; omega⟩))))
  rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj (φ.map_adj_iff.mpr h01) (φ.map_adj_iff.mpr h02)
      (φ.map_adj_iff.mpr h0n) with h | h | h
  · have := congrArg Fin.val (φ.injective h); change 1 = 2 at this; omega
  · have := congrArg Fin.val (φ.injective h); change 2 = n - 1 at this; omega
  · have := congrArg Fin.val (φ.injective h); change n - 1 = 1 at this; omega

private lemma isInnerFace_tri_chordedCycle {n : ℕ} (hn : 5 ≤ n) :
    IsInnerFace (chordedCycle n)
      ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) := by
  let C : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  have hcard : C.card = 3 := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    simp [C, h01, h02, h12]
  refine ⟨by rw [hcard], ?_⟩
  rw [hcard]
  let f : Fin 3 → C := fun i ↦ match i with
    | ⟨0, _⟩ => ⟨⟨0, by omega⟩, by simp [C]⟩
    | ⟨1, _⟩ => ⟨⟨1, by omega⟩, by simp [C]⟩
    | ⟨2, _⟩ => ⟨⟨2, by omega⟩, by simp [C]⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [f, Fin.ext_iff] at h ⊢
    · simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  let iso : cycleGraph 3 ≃g (chordedCycle n).induce (C : Set (Fin n)) :=
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;>
          simp [f, chordedCycle_adj_iff, cycleGraph_adj_iff_val (by omega : 2 ≤ n),
            cycleGraph_adj_iff_val (by omega : 2 ≤ 3)] }
  exact ⟨iso.symm⟩

private lemma isInnerFace_outer_chordedCycle {n : ℕ} (hn : 5 ≤ n) :
    IsInnerFace (chordedCycle n) (Finset.univ.erase ⟨1, by omega⟩) := by
  let C : Finset (Fin n) := Finset.univ.erase ⟨1, by omega⟩
  have hcard : C.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  refine ⟨by rw [hcard]; omega, ?_⟩
  rw [hcard]
  let f : Fin (n - 1) → C := fun i ↦
    if hi : i.val = 0 then ⟨⟨0, by omega⟩, by simp [C, Fin.ext_iff]⟩
    else ⟨⟨i.val + 1, by omega⟩, by simp [C, Fin.ext_iff]; omega⟩
  have hval (i : Fin (n - 1)) : (f i).1.val = if i.val = 0 then 0 else i.val + 1 := by
    dsimp [f]; split_ifs <;> rfl
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hv := congrArg (fun z : C ↦ z.1.val) h
      rw [hval a, hval b] at hv
      ext; split_ifs at hv <;> omega
    · simp only [C, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      have hx1 : x.val ≠ 1 := fun h ↦ hx (Fin.ext h)
      by_cases hx0 : x.val = 0
      · exact ⟨⟨0, by omega⟩, Subtype.ext (Fin.ext (by simp [hval, hx0]))⟩
      · refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, Subtype.ext (Fin.ext ?_)⟩
        rw [hval]
        change (if x.val - 1 = 0 then 0 else x.val - 1 + 1) = x.val
        split_ifs <;> omega
  let iso : cycleGraph (n - 1) ≃g (chordedCycle n).induce (C : Set (Fin n)) :=
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := fun {a b} ↦ by
        change (chordedCycle n).Adj (f a).1 (f b).1 ↔ (cycleGraph (n - 1)).Adj a b
        rw [chordedCycle_adj_iff, cycleGraph_adj_iff_val (by omega),
          cycleGraph_adj_iff_val (by omega)]
        have ha := hval a; have hb := hval b
        have ha_lt := a.isLt; have hb_lt := b.isLt
        split_ifs at ha hb <;> omega }
  exact ⟨iso.symm⟩

private lemma maxInnerFaceLen_chordedCycle {n : ℕ} (hn : 5 ≤ n) :
    maxInnerFaceLen (chordedCycle n) = n - 1 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [maxInnerFaceLen_def]
    refine Finset.sup_le fun C hC ↦ ?_
    have hCi := (Finset.mem_filter.mp hC).2
    have hle : C.card ≤ n := (Finset.card_le_univ C).trans_eq (Finset.card_fin n)
    by_contra hgt
    have hcard : C.card = n := by omega
    have hC_univ : C = Finset.univ := Finset.eq_univ_of_card C (by simp [hcard])
    obtain ⟨φ⟩ := hCi.2
    let isoU : chordedCycle n ≃g (chordedCycle n).induce (C : Set (Fin n)) :=
      { toEquiv := ⟨fun x ↦ ⟨x, by rw [hC_univ]; simp⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
        map_rel_iff' := Iff.rfl }
    exact not_iso_cycleGraph_chordedCycle hn (isoU.trans φ)
  · have hle := (isInnerFace_outer_chordedCycle hn).card_le_maxInnerFaceLen
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle

/-- **Acyclic outerplanar witness**: `pathGraph 4` is finite, connected, acyclic, outerplanar,
and satisfies `radiusCaptureNumber (pathGraph 4) = 0`. -/
theorem radiusCaptureNumber_pathGraph_four :
    (pathGraph 4).Connected ∧ (pathGraph 4).IsOuterplanar ∧ (pathGraph 4).IsAcyclic ∧
      radiusCaptureNumber (pathGraph 4) = 0 :=
  ⟨connected_pathGraph_add_one 3, (isAcyclic_pathGraph 4).isOuterplanar, isAcyclic_pathGraph 4,
    radiusCaptureNumber_of_isOuterplanar_of_isAcyclic (connected_pathGraph_add_one 3)
      (isAcyclic_pathGraph 4).isOuterplanar (isAcyclic_pathGraph 4)⟩

/-- **Non-cycle outerplanar witness with `rc = 1`**: `chordedCycle 5` is connected, outerplanar, not
isomorphic to any cycle graph, and satisfies `radiusCaptureNumber (chordedCycle 5) = 1`. -/
theorem radiusCaptureNumber_chordedCycle_five :
    (chordedCycle 5).Connected ∧ (chordedCycle 5).IsOuterplanar ∧
      (∀ m : ℕ, IsEmpty (chordedCycle 5 ≃g cycleGraph m)) ∧
      radiusCaptureNumber (chordedCycle 5) = 1 := by
  have hconn := connected_chordedCycle (n := 5) (by omega)
  have hO := isOuterplanar_chordedCycle (n := 5) (by omega)
  refine ⟨hconn, hO, fun m ↦ ⟨fun φ ↦ not_iso_cycleGraph_chordedCycle (by omega) φ⟩, ?_⟩
  rw [radiusCaptureNumber_of_isOuterplanar_eq_maxInnerFaceLen hconn hO,
    maxInnerFaceLen_chordedCycle (n := 5) (by omega)]
  norm_num

/-- **Non-uniform outerplanar witness (`girth < maxInnerFaceLen`)**: `chordedCycle 6` is connected,
outerplanar, has `girth = 3 < 5 = maxInnerFaceLen`, and achieves `radiusCaptureNumber = 1`
while `((girth / 2 - 1 : ℕ) : ℕ∞) = 0`. -/
theorem radiusCaptureNumber_chordedCycle_six :
    (chordedCycle 6).Connected ∧ (chordedCycle 6).IsOuterplanar ∧
      (chordedCycle 6).girth = 3 ∧ maxInnerFaceLen (chordedCycle 6) = 5 ∧
      (chordedCycle 6).girth < maxInnerFaceLen (chordedCycle 6) ∧
      radiusCaptureNumber (chordedCycle 6) = 1 := by
  have hconn := connected_chordedCycle (n := 6) (by omega)
  have hO := isOuterplanar_chordedCycle (n := 6) (by omega)
  have htri := isInnerFace_tri_chordedCycle (n := 6) (by omega)
  have hna : ¬ (chordedCycle 6).IsAcyclic := fun hA ↦
    isAcyclic_iff_forall_not_isInnerFace.mp hA _ htri
  have hg3 : (chordedCycle 6).girth = 3 := by
    refine le_antisymm ?_ (three_le_girth hna)
    have h01 : (chordedCycle 6).Adj 0 1 :=
      Or.inl ((cycleGraph_adj_iff_val (by omega)).mpr (Or.inl rfl))
    have h12 : (chordedCycle 6).Adj 1 2 :=
      Or.inl ((cycleGraph_adj_iff_val (by omega)).mpr (Or.inl rfl))
    have h20 : (chordedCycle 6).Adj 2 0 := Or.inr (Or.inr ⟨rfl, rfl⟩)
    let w : (chordedCycle 6).Walk 0 0 := Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
    have hw : w.IsCycle := by
      refine ⟨⟨⟨?_⟩, fun h ↦ by have hl := congrArg Walk.length h; simp [w] at hl⟩, ?_⟩
      · simp [w]
      · simp [w]
    exact hw.girth_le_length
  have hmax5 := maxInnerFaceLen_chordedCycle (n := 6) (by omega)
  refine ⟨hconn, hO, hg3, hmax5, by omega, ?_⟩
  rw [radiusCaptureNumber_of_isOuterplanar_eq_maxInnerFaceLen hconn hO, hmax5]
  norm_num

end Witnesses

end Papers.arxiv_2502_10136
