module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10679.Decycle

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clique Dissolution (Algorithm 7 and Lemma 3.6)

Formalizes Algorithm 7 (`alg:dissolve`: `dissolveMid`, `dissolve`) and Lemma 3.6 (`lem:dissol`,
`lem_dissol`) from Subsection 3.2 (`sec:peel`) of Peter Keevash and Peleg Michaeli, *"A
generalised Ramsey–Turán problem for matchings"* (`arXiv:2509.10679v1`,
`monomatch.tex:1912-2133`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_10679

open SimpleGraph Finset
open scoped BigOperators

/-! ### 1. Selections and Algorithm 7 (`alg:dissolve`, `monomatch.tex:1912-1934`) -/

/-- Deletes the link vertex $\mathrm{link}(L)$ from `L` when `(cliqueHypergraph G).inc (some (j,
L))` is nonempty; otherwise returns `L`. -/
noncomputable def dissolveEraseLink {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) : Finset V :=
  @dite _ ((cliqueHypergraph G).inc (some (j, L))).Nonempty (Classical.dec _)
    (fun h ↦ L.erase (linkVert (cliqueHypergraph G) (some (j, L)) h)) (fun _ ↦ L)

theorem dissolveEraseLink_def {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) :
    dissolveEraseLink G j L =
      @dite _ ((cliqueHypergraph G).inc (some (j, L))).Nonempty (Classical.dec _)
        (fun h ↦ L.erase (linkVert (cliqueHypergraph G) (some (j, L)) h)) (fun _ ↦ L) := by
  rw [dissolveEraseLink]

theorem dissolveEraseLink_subset {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) :
    dissolveEraseLink G j L ⊆ L := by
  rw [dissolveEraseLink_def]; split_ifs
  · exact erase_subset _ L
  · exact Subset.rfl

theorem dissolveEraseLink_eq_erase_linkVert {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} {j : Fin q} {L : Finset V}
    (h : ((cliqueHypergraph G).inc (some (j, L))).Nonempty) :
    dissolveEraseLink G j L = L.erase (linkVert (cliqueHypergraph G) (some (j, L)) h) := by
  rw [dissolveEraseLink_def]; split_ifs; rfl

/-- Selects a subset $S \subseteq L \setminus \{\mathrm{link}(L)\}$ of size $(|L| - 1)/2$ when
one exists, and $\varnothing$ otherwise (`monomatch.tex:1924`). -/
noncomputable def dissolveS {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) : Finset V :=
  let κ := (L.card - 1) / 2
  let L' := dissolveEraseLink G j L
  @dite _ (∃ S ⊆ L', S.card = κ) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ ∅)

theorem dissolveS_def {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) :
    dissolveS G j L =
      let κ := (L.card - 1) / 2
      let L' := dissolveEraseLink G j L
      @dite _ (∃ S ⊆ L', S.card = κ) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ ∅) := by
  rw [dissolveS]

theorem dissolveS_subset {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) :
    dissolveS G j L ⊆ dissolveEraseLink G j L := by
  rw [dissolveS_def]; dsimp only; split_ifs with h
  · exact h.choose_spec.1
  · exact empty_subset _

theorem dissolveS_subset_left {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L : Finset V) : dissolveS G j L ⊆ L :=
  (dissolveS_subset G j L).trans (dissolveEraseLink_subset G j L)

theorem card_dissolveS {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} {j : Fin q} {L : Finset V}
    (hp : (j, L) ∈ nontrivialComps G) : (dissolveS G j L).card = (L.card - 1) / 2 := by
  obtain ⟨hL_mem, hL2⟩ := mem_nontrivialComps.mp hp
  dsimp only at hL_mem hL2
  have hodd : Odd L.card := odd_card_of_mem_geComps hL_mem
  have hinc : (cliqueHypergraph G).inc (some (j, L)) = L := cliqueHypergraph_inc_some_of_mem hp
  have hne : ((cliqueHypergraph G).inc (some (j, L))).Nonempty := by
    rw [hinc]; exact card_pos.mp (by omega)
  have hw0 := linkVert_mem (cliqueHypergraph G) (some (j, L)) hne
  rw [hinc] at hw0
  have hcardL' : (dissolveEraseLink G j L).card = L.card - 1 := by
    rw [dissolveEraseLink_eq_erase_linkVert hne, card_erase_of_mem hw0]
  have hle : (L.card - 1) / 2 ≤ (dissolveEraseLink G j L).card := by
    rw [hcardL']; obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hle
  rw [dissolveS_def]; dsimp only; split_ifs with h
  · exact h.choose_spec.2
  · exact absurd ⟨S, hSsub, hScard⟩ h

/-- Selects a subset $K' \subseteq K$ of size $2((|L| - 1)/2) + 1$ when one exists, and `K`
otherwise (`monomatch.tex:1923`). -/
noncomputable def dissolveSubset {V : Type*} (L K : Finset V) : Finset V :=
  let k := 2 * ((L.card - 1) / 2) + 1
  @dite _ (∃ K' ⊆ K, K'.card = k) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ K)

theorem dissolveSubset_def {V : Type*} (L K : Finset V) :
    dissolveSubset L K =
      let k := 2 * ((L.card - 1) / 2) + 1
      @dite _ (∃ K' ⊆ K, K'.card = k) (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ K) := by
  rw [dissolveSubset]

theorem dissolveSubset_subset {V : Type*} (L K : Finset V) : dissolveSubset L K ⊆ K := by
  rw [dissolveSubset_def]; dsimp only; split_ifs with h
  · exact h.choose_spec.1
  · exact Subset.rfl

theorem card_dissolveSubset {V : Type*} {L K : Finset V} (hodd : Odd L.card)
    (hLK : L.card ≤ K.card) : (dissolveSubset L K).card = L.card := by
  obtain ⟨κ, hκ⟩ := hodd
  have hk_eq : 2 * ((L.card - 1) / 2) + 1 = L.card := by omega
  obtain ⟨K', hK'sub, hK'card⟩ := exists_subset_card_eq (hk_eq.symm ▸ hLK)
  rw [dissolveSubset_def]; dsimp only; split_ifs with h
  · rw [h.choose_spec.2, hk_eq]
  · exact absurd ⟨K', hK'sub, hK'card⟩ h

/-- The intermediate partial multi-colouring $\mathcal{G}^\circ$ obtained in Algorithm 7 after
$D$-isolating `L` with respect to `S` and `K'` and $CAD$-completing colour `j` on
$V \setminus \Theta(\mathcal{G})$ (`monomatch.tex:1925-1928, 2002-2004`). -/
noncomputable def dissolveMid {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L K : Finset V) : PartialMultiColoring V q :=
  let S := dissolveS G j L
  let K' := dissolveSubset L K
  let G0 := dIsolate (G.color j) L S K'
  let Gcirc := cadCompleteOn G0 (univ \ G.theta)
  { uncolored := G.uncolored, color := Function.update G.color j Gcirc, theta := G.theta }

theorem dissolveMid_def {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L K : Finset V) :
    dissolveMid G j L K = ⟨G.uncolored, Function.update G.color j (cadCompleteOn
      (dIsolate (G.color j) L (dissolveS G j L) (dissolveSubset L K)) (univ \ G.theta)),
      G.theta⟩ := by rw [dissolveMid]

@[simp, grind =] theorem dissolveMid_uncolored {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L K : Finset V) :
    (dissolveMid G j L K).uncolored = G.uncolored := by rw [dissolveMid_def]

@[simp, grind =] theorem dissolveMid_color {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L K : Finset V) :
    (dissolveMid G j L K).color = Function.update G.color j (cadCompleteOn
      (dIsolate (G.color j) L (dissolveS G j L) (dissolveSubset L K)) (univ \ G.theta)) := by
  rw [dissolveMid_def]

@[simp, grind =] theorem dissolveMid_theta {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L K : Finset V) :
    (dissolveMid G j L K).theta = G.theta := by rw [dissolveMid_def]

theorem dissolveMid_color_self {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L K : Finset V) :
    (dissolveMid G j L K).color j = cadCompleteOn
      (dIsolate (G.color j) L (dissolveS G j L) (dissolveSubset L K)) (univ \ G.theta) := by
  rw [dissolveMid_color, Function.update_self]

theorem dissolveMid_color_of_ne {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) {j i : Fin q} (hne : i ≠ j) (L K : Finset V) :
    (dissolveMid G j L K).color i = G.color i := by
  rw [dissolveMid_color, Function.update_of_ne hne]

/-- **Algorithm 7 (`\label{alg:dissolve}`, `monomatch.tex:1912-1934`)**: clique dissolution
$\mathrm{Dissolve}(\mathcal{G}, L, K) = \mathrm{Decycle}(\mathcal{G}^\circ)$. -/
noncomputable def dissolve {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L K : Finset V) :
    PartialMultiColoring V q × Finset V :=
  decycle (dissolveMid G j L K)

theorem dissolve_def {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L K : Finset V) :
    dissolve G j L K = decycle (dissolveMid G j L K) := by rw [dissolve]

@[simp, grind =] theorem dissolve_fst {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L K : Finset V) :
    (dissolve G j L K).1 = (decycle (dissolveMid G j L K)).1 := by rw [dissolve_def]

@[simp, grind =] theorem dissolve_snd {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : PartialMultiColoring V q) (j : Fin q) (L K : Finset V) :
    (dissolve G j L K).2 = (decycle (dissolveMid G j L K)).2 := by rw [dissolve_def]

/-! ### 2. Internal Structural Helpers for `Gmid`, `T = S`, and Clique Copy Counts -/

private lemma adj_mem_sdiff_theta {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (i : Fin q) :
    ∀ ⦃u v : V⦄, (G.color i).Adj u v → u ∈ univ \ G.theta ∧ v ∈ univ \ G.theta :=
  fun _ _ huv ↦ let ⟨hu, hv⟩ := hprop.adj_color_notMem_theta huv
    ⟨mem_sdiff.mpr ⟨mem_univ _, hu⟩, mem_sdiff.mpr ⟨mem_univ _, hv⟩⟩

private lemma mem_geComps_sdiff_theta {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) {i : Fin q} {C : Finset V}
    (hC : C ∈ geComps (G.color i)) (hC2 : 2 ≤ C.card) :
    C ∈ (G.color i).gallaiEdmondsComps (univ \ G.theta) := by
  have hf : C ∈ (geComps (G.color i)).filter (2 ≤ ·.card) := mem_filter.mpr ⟨hC, hC2⟩
  rw [filter_card_ge_two_geComps_eq_of_adj_mem (adj_mem_sdiff_theta hprop i), mem_filter] at hf
  exact hf.1

private lemma subset_sdiff_theta {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) {i : Fin q} {C : Finset V}
    (hC : C ∈ geComps (G.color i)) (hC2 : 2 ≤ C.card) : C ⊆ univ \ G.theta :=
  (((G.color i).gallaiEdmondsComps_props (univ \ G.theta)).1 C
    (mem_geComps_sdiff_theta hprop hC hC2)).2.1.trans
      ((G.color i).gallaiEdmondsD_subset (univ \ G.theta))

private lemma cliqueHypergraph_edges_eq_image {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hne : (nontrivialComps G).Nonempty) :
    (cliqueHypergraph G).edges = (nontrivialComps G).image some := by
  ext e; cases e with
  | none =>
    simp only [mem_cliqueHypergraph_edges_none, hne, not_true_eq_false, false_and, mem_image,
      reduceCtorEq, and_false, exists_false]
  | some p =>
    simp only [mem_cliqueHypergraph_edges_some, mem_image, Option.some.injEq, exists_eq_right]

private lemma disjoint_dissolveEraseLink_of_ne {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} {j : Fin q} {L : Finset V}
    (hpL : (j, L) ∈ nontrivialComps G) (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    {p : Fin q × Finset V} (hp : p ∈ nontrivialComps G) (hne : p ≠ (j, L)) :
    Disjoint (dissolveEraseLink G j L) p.2 := by
  have h2 : 2 ≤ L.card := (mem_nontrivialComps.mp hpL).2
  have hincL : (cliqueHypergraph G).inc (some (j, L)) = L := cliqueHypergraph_inc_some_of_mem hpL
  have hneL : ((cliqueHypergraph G).inc (some (j, L))).Nonempty := by
    rw [hincL]; exact card_pos.mp (by omega)
  have hL' : dissolveEraseLink G j L =
      ((cliqueHypergraph G).inc (some (j, L))).erase
        (linkVert (cliqueHypergraph G) (some (j, L)) hneL) := by
    rw [dissolveEraseLink_eq_erase_linkVert hneL, hincL]
  have hd := disjoint_erase_linkVert_of_ne hneL hleaf (e' := some p)
    (fun h ↦ hne (Option.some.inj h))
  rwa [hL', ← cliqueHypergraph_inc_some_of_mem hp]

private lemma dissolveMid_props {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    {j j' : Fin q} {L K : Finset V} (hL : L ∈ geComps (G.color j)) (hL2 : 2 ≤ L.card)
    (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (hK : K ∈ geComps (G.color j')) (hne : j' ≠ j) (hLK : L.card ≤ K.card) :
    let Gmid := dissolveMid G j L K
    IsProper Gmid ∧ IsThetaComplete Gmid ∧ geA (Gmid.color j) = dissolveS G j L ∧
      (∀ i ≠ j, geA (Gmid.color i) = ∅) ∧ (∀ i : Fin q, geC (Gmid.color i) = ∅) ∧
      (∀ i : Fin q, ∀ ⦃u v : V⦄,
        (Gmid.color i).Adj u v → u ∈ univ \ G.theta ∧ v ∈ univ \ G.theta) ∧
      nontrivialComps Gmid = (nontrivialComps G).erase (j, L) ∧
      (∀ i : Fin q, (Gmid.color i).maxMatchingSize = (G.color i).maxMatchingSize) ∧
      matchingNumSum Gmid = matchingNumSum G ∧ IsHyperforest (cliqueHypergraph Gmid) := by
  intro Gmid
  set V_star : Finset V := univ \ G.theta
  set S : Finset V := dissolveS G j L
  set K' : Finset V := dissolveSubset L K
  set κ : ℕ := (L.card - 1) / 2
  have hDC : ∀ i : Fin q, IsADComplete (G.color i) ∧ geA (G.color i) = ∅ := fun i ↦
    (isDComplete_def _).mp ((isDCompleteMC_iff.mp (isDAcyclic_iff.mp hacyc).1) i)
  have hhf : IsHyperforest (cliqueHypergraph G) := (isDAcyclic_iff.mp hacyc).2
  have hpL : (j, L) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hL, hL2⟩
  have hpK : (j', K) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hK, hL2.trans hLK⟩
  have hoddL : Odd L.card := odd_card_of_mem_geComps hL
  have hLcard : L.card = 2 * κ + 1 := by obtain ⟨k, hk⟩ := hoddL; omega
  have hκ : 1 ≤ κ := by omega
  have hiso : ∀ i : Fin q, ∀ ⦃u v : V⦄, (G.color i).Adj u v → u ∈ V_star ∧ v ∈ V_star :=
    fun i ↦ adj_mem_sdiff_theta hprop i
  have htheta : IsThetaComplete G := hacyc.isThetaComplete hprop
  have hD_on : IsDCompleteOn (G.color j) V_star := by
    rw [isDCompleteOn_def]
    refine ⟨(isThetaComplete_def G).mp htheta j, ?_⟩
    rw [← geA_eq_of_adj_mem (hiso j)]; exact (hDC j).2
  have hL_on : L ∈ (G.color j).gallaiEdmondsComps V_star := mem_geComps_sdiff_theta hprop hL hL2
  have hdisj_L'K : Disjoint (dissolveEraseLink G j L) K :=
    disjoint_dissolveEraseLink_of_ne hpL hleaf hpK (fun h ↦ hne (congrArg Prod.fst h))
  have hKS : Disjoint K' S :=
    (hdisj_L'K.mono (dissolveS_subset G j L) (dissolveSubset_subset L K)).symm
  have hK_Vstar : K' ⊆ V_star :=
    (dissolveSubset_subset L K).trans (subset_sdiff_theta hprop hK (hL2.trans hLK))
  have hKcard : κ < K'.card := by rw [card_dissolveSubset hoddL hLK, hLcard]; omega
  have hscat : ∀ C ∈ (G.color j).gallaiEdmondsComps V_star, (K' ∩ C).card ≤ 1 := fun C hC ↦ by
    by_cases hC2 : 2 ≤ C.card
    · have hCf : C ∈ ((G.color j).gallaiEdmondsComps V_star).filter (2 ≤ ·.card) :=
        mem_filter.mpr ⟨hC, hC2⟩
      rw [← filter_card_ge_two_geComps_eq_of_adj_mem (hiso j), mem_filter] at hCf
      have hpC : (j, C) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hCf.1, hC2⟩
      have hle1 := hhf.card_inter_le_one (e₁ := some (j', K)) (e₂ := some (j, C))
        (fun h ↦ hne (Prod.ext_iff.mp (Option.some.inj h)).1)
      rw [cliqueHypergraph_inc_some_of_mem hpK, cliqueHypergraph_inc_some_of_mem hpC] at hle1
      exact (card_le_card (Finset.inter_subset_inter (dissolveSubset_subset L K)
        Subset.rfl)).trans hle1
    · exact (card_le_card inter_subset_right).trans (by omega)
  have hres := lem_dIsolate_cadCompleteOn (hiso j) hD_on hL_on hLcard hκ
    (dissolveS_subset_left G j L) (card_dissolveS hpL) hKS hK_Vstar hKcard hscat
  set Gcirc := cadCompleteOn (dIsolate (G.color j) L S K') V_star
  have hVstar_mid : ∀ i : Fin q, ∀ ⦃u v : V⦄,
      (Gmid.color i).Adj u v → u ∈ V_star ∧ v ∈ V_star := fun i u v huv ↦ by
    by_cases hij : i = j
    · rw [hij, dissolveMid_color_self] at huv; exact hres.2.2.2.2.2.2.2 huv
    · rw [dissolveMid_color_of_ne G hij] at huv; exact hiso i huv
  have hprop_mid : IsProper Gmid := by
    rw [isProper_iff_uncolored_eq_starGraph]
    refine ⟨by rw [dissolveMid_uncolored, dissolveMid_theta, hprop.uncolored_eq_starGraph],
      fun i u v ⟨h0, hi⟩ ↦ ?_⟩
    rw [dissolveMid_uncolored, hprop.uncolored_eq_starGraph, starGraph_adj] at h0
    obtain ⟨hu, hv⟩ := hVstar_mid i hi
    exact h0.2.elim (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2
  have htheta_mid : IsThetaComplete Gmid := (isThetaComplete_def Gmid).mpr fun i ↦ by
    rw [dissolveMid_theta]; by_cases hij : i = j
    · rw [hij, dissolveMid_color_self]; exact hres.2.1
    · rw [dissolveMid_color_of_ne G hij]; exact (isThetaComplete_def G).mp htheta i
  have hgeA_j : geA (Gmid.color j) = S := by
    rw [dissolveMid_color_self, geA_eq_of_adj_mem hres.2.2.2.2.2.2.2, hres.2.2.2.1]
  have hgeA_ne : ∀ i ≠ j, geA (Gmid.color i) = ∅ := fun i hij ↦ by
    rw [dissolveMid_color_of_ne G hij]; exact (hDC i).2
  have hgeC_mid : ∀ i : Fin q, geC (Gmid.color i) = ∅ := fun i ↦ by
    by_cases hij : i = j
    · rw [hij, dissolveMid_color_self, geC_eq_of_adj_mem hres.2.2.2.2.2.2.2, hres.2.2.1]
    · rw [dissolveMid_color_of_ne G hij]; exact (isADComplete_iff.mp (hDC i).1).1
  have hfilt_j : (geComps Gcirc).filter (2 ≤ ·.card) =
      ((geComps (G.color j)).filter (2 ≤ ·.card)).erase L := by
    rw [filter_card_ge_two_geComps_eq_of_adj_mem hres.2.2.2.2.2.2.2, hres.2.2.2.2.2.1,
      filter_union]
    have hsing : ((L \ S).image (fun v ↦ ({v} : Finset V))).filter (2 ≤ ·.card) = ∅ := by
      rw [filter_eq_empty_iff]; intro C hC; obtain ⟨v, _, rfl⟩ := mem_image.mp hC; simp
    rw [hsing, union_empty, filter_erase, filter_card_ge_two_geComps_eq_of_adj_mem (hiso j)]
  have hnt_mid : nontrivialComps Gmid = (nontrivialComps G).erase (j, L) := by
    ext ⟨i, C⟩; simp only [mem_nontrivialComps, mem_erase]
    by_cases hij : i = j
    · rw [hij, dissolveMid_color_self]
      have hCj : C ∈ (geComps Gcirc).filter (2 ≤ ·.card) ↔
          C ≠ L ∧ C ∈ (geComps (G.color j)).filter (2 ≤ ·.card) := by rw [hfilt_j, mem_erase]
      simp only [mem_filter] at hCj
      rw [show (j, C) ≠ (j, L) ↔ C ≠ L from by simp, hCj]
    · rw [dissolveMid_color_of_ne G hij]
      simp [show (i, C) ≠ (j, L) from fun h ↦ hij (congrArg Prod.fst h)]
  have hmax_mid : ∀ i : Fin q, (Gmid.color i).maxMatchingSize = (G.color i).maxMatchingSize :=
    fun i ↦ by
      by_cases hij : i = j
      · rw [hij, dissolveMid_color_self]
        have hm1 := two_mul_maxMatchingSize_eq_maxMatchedOn_of_adj_mem hres.2.2.2.2.2.2.2
        have hm2 := two_mul_maxMatchingSize_eq_maxMatchedOn_of_adj_mem (hiso j)
        rw [hres.2.2.2.2.2.2.1] at hm1
        exact Nat.eq_of_mul_eq_mul_left Nat.two_pos (hm1.trans hm2.symm)
      · rw [dissolveMid_color_of_ne G hij]
  have hmns_mid : matchingNumSum Gmid = matchingNumSum G := by
    rw [matchingNumSum_def, matchingNumSum_def]; exact sum_congr rfl fun i _ ↦ hmax_mid i
  have hhf_mid : IsHyperforest (cliqueHypergraph Gmid) := by
    have hne_mid : (nontrivialComps Gmid).Nonempty := hnt_mid ▸
      ⟨(j', K), mem_erase.mpr ⟨fun h ↦ hne (congrArg Prod.fst h), hpK⟩⟩
    have hsub_nt : nontrivialComps Gmid ⊆ nontrivialComps G := hnt_mid ▸ erase_subset _ _
    refine hhf.of_injective_inc_subset
      (fun e ↦ ⟨e.1, by
        rcases e with ⟨_ | p, he⟩
        · exact absurd hne_mid (mem_cliqueHypergraph_edges_none.mp he).1
        · exact mem_cliqueHypergraph_edges_some.mpr
            (hsub_nt (mem_cliqueHypergraph_edges_some.mp he))⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (fun x : (cliqueHypergraph G).edges ↦ x.1) h))
      (fun e ↦ by
        rcases e with ⟨_ | p, he⟩
        · exact absurd hne_mid (mem_cliqueHypergraph_edges_none.mp he).1
        · have hp_mid := mem_cliqueHypergraph_edges_some.mp he
          rw [cliqueHypergraph_inc_some_of_mem hp_mid,
            cliqueHypergraph_inc_some_of_mem (hsub_nt hp_mid)])
  exact ⟨hprop_mid, htheta_mid, hgeA_j, hgeA_ne, hgeC_mid, hVstar_mid, hnt_mid, hmax_mid,
    hmns_mid, hhf_mid⟩

private lemma decycleSet_dissolveMid_eq {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    {j j' : Fin q} {L K : Finset V} (hL : L ∈ geComps (G.color j)) (hL2 : 2 ≤ L.card)
    (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (hK : K ∈ geComps (G.color j')) (hne : j' ≠ j) (hLK : L.card ≤ K.card) :
    decycleSet (dissolveMid G j L K) = dissolveS G j L := by
  set Gmid := dissolveMid G j L K
  set S := dissolveS G j L
  set T := decycleSet Gmid
  have hmid := dissolveMid_props hprop hacyc hL hL2 hleaf hK hne hLK
  have hmax : IsSurplusMaximal (cliqueHypergraph Gmid) (aHypergraph Gmid) T :=
    decycleSet_isSurplusMaximal Gmid
  have hST : S ⊆ T := by
    have hsub := (lem_sigma_maximal hmax).1 j (by rw [aHypergraph_edges]; exact mem_univ j)
    rwa [aHypergraph_inc, hmid.2.2.1] at hsub
  set U := T \ S
  have hdisjSU : Disjoint S U := disjoint_sdiff_self_right
  have hTU : T = S ∪ U := (union_sdiff_of_subset hST).symm
  have hpL : (j, L) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hL, hL2⟩
  have hdisjSp : ∀ p ∈ nontrivialComps Gmid, Disjoint S p.2 := fun p hp ↦ by
    rw [hmid.2.2.2.2.2.2.1, mem_erase] at hp
    exact (disjoint_dissolveEraseLink_of_ne hpL hleaf hp.2 hp.1).mono_left
      (dissolveS_subset G j L)
  have hsurp : geSurplus Gmid T =
      (∑ p ∈ nontrivialComps Gmid, (((U ∩ p.2).card / 2 : ℕ) : ℤ)) - (U.card : ℤ) := by
    rw [geSurplus_eq_sum]
    have hsum1 : (∑ p ∈ nontrivialComps Gmid, (((T ∩ p.2).card / 2 : ℕ) : ℤ)) =
        ∑ p ∈ nontrivialComps Gmid, (((U ∩ p.2).card / 2 : ℕ) : ℤ) :=
      sum_congr rfl fun p hp ↦ by
        rw [hTU, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hdisjSp p hp),
          empty_union]
    have hsum2 : (∑ i : Fin q, ((T ∩ geA (Gmid.color i)).card : ℤ)) = (S.card : ℤ) := by
      rw [sum_eq_single j (fun i _ hij ↦ by rw [hmid.2.2.2.1 i hij]; simp)
        (fun hj ↦ absurd (mem_univ j) hj), hmid.2.2.1, inter_eq_right.mpr hST]
    have hTcard : (T.card : ℤ) = (S.card : ℤ) + (U.card : ℤ) := by
      have hadd := card_union_of_disjoint hdisjSU; rw [← hTU] at hadd; exact_mod_cast hadd
    rw [hsum1, hsum2, hTcard]; ring
  have hU_empty : U = ∅ := by
    by_contra hUne
    have hlt := hyperforest_sum_half_lt_card hmid.2.2.2.2.2.2.2.2.2
      (nonempty_iff_ne_empty.mpr hUne)
    have hnt_ne : (nontrivialComps Gmid).Nonempty := hmid.2.2.2.2.2.2.1 ▸
      ⟨(j', K), mem_erase.mpr ⟨fun h ↦ hne (congrArg Prod.fst h),
        mem_nontrivialComps.mpr ⟨hK, hL2.trans hLK⟩⟩⟩
    rw [cliqueHypergraph_edges_eq_image hnt_ne,
      sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h)] at hlt
    have hsum_lt : (∑ p ∈ nontrivialComps Gmid, (U ∩ p.2).card / 2) < U.card := by
      refine (sum_congr rfl fun p hp ↦ ?_).symm.trans_lt hlt
      rw [cliqueHypergraph_inc_some_of_mem hp]
    have hnonneg : (0 : ℤ) ≤ geSurplus Gmid T := by rw [geSurplus_def]; exact hmax.nonneg
    have hsum_ltZ : (∑ p ∈ nontrivialComps Gmid, (((U ∩ p.2).card / 2 : ℕ) : ℤ)) < (U.card : ℤ) :=
      by exact_mod_cast hsum_lt
    linarith
  change T = S; rw [hTU, hU_empty, union_empty]

theorem dissolve_snd_eq {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    {j j' : Fin q} {L K : Finset V} (hL : L ∈ geComps (G.color j)) (hL2 : 2 ≤ L.card)
    (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (hK : K ∈ geComps (G.color j')) (hne : j' ≠ j) (hLK : L.card ≤ K.card) :
    (dissolve G j L K).2 = dissolveS G j L := by
  rw [dissolve_snd, decycle_snd]
  exact decycleSet_dissolveMid_eq hprop hacyc hL hL2 hleaf hK hne hLK

theorem dissolve_nontrivialComps {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    {j j' : Fin q} {L K : Finset V} (hL : L ∈ geComps (G.color j)) (hL2 : 2 ≤ L.card)
    (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (hK : K ∈ geComps (G.color j')) (hne : j' ≠ j) (hLK : L.card ≤ K.card) :
    nontrivialComps (dissolve G j L K).1 = (nontrivialComps G).erase (j, L) := by
  set Gmid := dissolveMid G j L K
  set S := dissolveS G j L
  set G' := (dissolve G j L K).1
  have hmid := dissolveMid_props hprop hacyc hL hL2 hleaf hK hne hLK
  have hT : decycleSet Gmid = S := decycleSet_dissolveMid_eq hprop hacyc hL hL2 hleaf hK hne hLK
  have hG'eq : G' = Gmid.uncolor S := by
    change (dissolve G j L K).1 = _; rw [dissolve_fst, decycle_fst, hT]
  have hdec := lem_decycle hmid.1 hmid.2.1
  have hmax_mid : IsSurplusMaximal (cliqueHypergraph Gmid) (aHypergraph Gmid) S :=
    hT ▸ decycleSet_isSurplusMaximal Gmid
  have hpL : (j, L) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hL, hL2⟩
  have hdisjSp : ∀ p ∈ nontrivialComps Gmid, Disjoint S p.2 := fun p hp ↦ by
    rw [hmid.2.2.2.2.2.2.1, mem_erase] at hp
    exact (disjoint_dissolveEraseLink_of_ne hpL hleaf hp.2 hp.1).mono_left
      (dissolveS_subset G j L)
  rw [← hmid.2.2.2.2.2.2.1]; ext ⟨i, C⟩; constructor
  · intro hp
    obtain ⟨hC', hC2⟩ := mem_nontrivialComps.mp hp
    have hper := hG'eq ▸ maxMatchingSize_uncolor_color_eq_of_isSurplusMaximal
      hmid.1 hmid.2.1 hmax_mid i
    obtain ⟨C₀, hC₀, hC₀2, hCeq⟩ := hper.2.2 C hC' hC2
    have hp₀ : (i, C₀) ∈ nontrivialComps Gmid := mem_nontrivialComps.mpr ⟨hC₀, hC₀2⟩
    exact (hCeq.trans (sdiff_eq_self_of_disjoint (hdisjSp (i, C₀) hp₀).symm)) ▸ hp₀
  · intro hp
    obtain ⟨hC, hC2⟩ := mem_nontrivialComps.mp hp
    have hCpos : 0 < C.card := by change 2 ≤ C.card at hC2; omega
    have hDisj : Disjoint S C := hdisjSp (i, C) hp
    have hD'_eq : geD (G'.color i) = univ :=
      (isDComplete_iff.mp ((isDCompleteMC_iff.mp (isDAcyclic_iff.mp hdec.2.2.2.2.2.2).1) i)).2.2.1
    have hC_on : C ∈ (Gmid.color i).gallaiEdmondsComps (univ \ G.theta) := by
      have hf : C ∈ (geComps (Gmid.color i)).filter (2 ≤ ·.card) := mem_filter.mpr ⟨hC, hC2⟩
      rw [filter_card_ge_two_geComps_eq_of_adj_mem (hmid.2.2.2.2.2.1 i), mem_filter] at hf
      exact hf.1
    have hAD_on := (isThetaComplete_def Gmid).mp hmid.2.1 i
    rw [dissolveMid_theta] at hAD_on
    have hcliq : (Gmid.color i).IsClique (C : Set V) :=
      ((isADCompleteOn_iff.mp hAD_on).2.2.1 C hC_on).1
    obtain ⟨u, huC⟩ := card_pos.mp hCpos
    have huD' : u ∈ geD (G'.color i) := hD'_eq ▸ mem_univ u
    have hadj_iff : ∀ u v : V, (G'.color i).Adj u v ↔ (Gmid.color i).Adj u v ∧ u ∉ S ∧ v ∉ S :=
      fun u v ↦ by rw [hG'eq, uncolor_color, eraseStarGraph_adj]
    have hwalk : ∀ {a b : ↥(geD (G'.color i) : Set V)},
        ((G'.color i).induce (geD (G'.color i) : Set V)).Walk a b → a.1 ∈ C → b.1 ∈ C := by
      intro a b w haC; induction w with
      | nil => exact haC
      | @cons a b _ hab _ ih =>
        have hb_adj := (hadj_iff a.1 b.1).mp hab
        have hbA : b.1 ∉ geA (Gmid.color i) := by
          by_cases hij : i = j
          · subst hij; rw [hmid.2.2.1]; exact hb_adj.2.2
          · rw [hmid.2.2.2.1 i hij]; simp
        have hbC_set : b.1 ∉ geC (Gmid.color i) := by rw [hmid.2.2.2.2.1 i]; simp
        have hbD : b.1 ∈ geD (Gmid.color i) := by
          rcases mem_union.mp (geC_union_geA_union_geD (Gmid.color i) ▸ mem_univ b.1) with h1 | h2
          · exact (mem_union.mp h1).elim (absurd · hbC_set) (absurd · hbA)
          · exact h2
        exact ih ((geComps_props (Gmid.color i)).2.1 C hC a.1 haC b.1 hbD hb_adj.1)
    have hC_mem : C ∈ geComps (G'.color i) := by
      rw [mem_geComps]
      refine ⟨u, huD', fun v ↦ ⟨fun hvC ↦ ⟨huD', hD'_eq ▸ mem_univ v, ?_⟩,
        fun ⟨_, _, ⟨w⟩⟩ ↦ hwalk w huC⟩⟩
      by_cases huv : u = v
      · subst huv; exact .refl _
      · exact Adj.reachable ((hadj_iff u v).mpr
          ⟨hcliq huC hvC huv, disjoint_right.mp hDisj huC, disjoint_right.mp hDisj hvC⟩)
    exact mem_nontrivialComps.mpr ⟨hC_mem, hC2⟩

private lemma insertImage_injOn {V : Type*} [DecidableEq V] {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B) :
    Set.InjOn (fun p : Finset V × V ↦ insert p.2 p.1)
      ((A.powersetCard k ×ˢ B : Finset (Finset V × V)) : Set (Finset V × V)) := by
  rintro ⟨R₁, b₁⟩ h1 ⟨R₂, b₂⟩ h2 heq
  simp only [mem_coe, mem_product, mem_powersetCard] at h1 h2
  have hA1 : (insert b₁ R₁) ∩ A = R₁ := by
    rw [insert_inter_of_notMem (disjoint_right.mp hdisj h1.2), inter_eq_left.mpr h1.1.1]
  have hA2 : (insert b₂ R₂) ∩ A = R₂ := by
    rw [insert_inter_of_notMem (disjoint_right.mp hdisj h2.2), inter_eq_left.mpr h2.1.1]
  have hB1 : (insert b₁ R₁) ∩ B = {b₁} := by
    rw [insert_inter_of_mem h1.2, disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h1.1.1),
      insert_empty_eq]
  have hB2 : (insert b₂ R₂) ∩ B = {b₂} := by
    rw [insert_inter_of_mem h2.2, disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h2.1.1),
      insert_empty_eq]
  exact Prod.ext (hA1.symm.trans (congrArg (· ∩ A) heq |>.trans hA2))
    (singleton_injective (hB1.symm.trans (congrArg (· ∩ B) heq |>.trans hB2)))

private lemma card_insertImage {V : Type*} [DecidableEq V] {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B) :
    ((A.powersetCard k ×ˢ B).image (fun p ↦ insert p.2 p.1)).card = B.card * A.card.choose k := by
  rw [card_image_of_injOn (insertImage_injOn hdisj), card_product, card_powersetCard, mul_comm]

private lemma mem_insertImage_iff {V : Type*} [DecidableEq V] {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B) {R : Finset V} :
    R ∈ (A.powersetCard k ×ˢ B).image (fun p ↦ insert p.2 p.1) ↔
      R ⊆ A ∪ B ∧ R.card = k + 1 ∧ (R ∩ B).card = 1 := by
  simp only [mem_image, mem_product, mem_powersetCard]; constructor
  · rintro ⟨⟨R₀, b⟩, ⟨⟨hR₀A, hR₀k⟩, hbB⟩, rfl⟩
    have hbR₀ : b ∉ R₀ := fun h ↦ disjoint_left.mp hdisj (hR₀A h) hbB
    refine ⟨insert_subset_iff.mpr ⟨mem_union_right _ hbB, hR₀A.trans subset_union_left⟩,
      by rw [card_insert_of_notMem hbR₀, hR₀k], ?_⟩
    rw [insert_inter_of_mem hbB, disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hR₀A),
      insert_empty_eq, card_singleton]
  · rintro ⟨hRAB, hRk, hRB1⟩
    obtain ⟨b, hb⟩ := card_eq_one.mp hRB1
    have hbR : b ∈ R := (mem_inter.mp (hb ▸ mem_singleton_self b)).1
    have hbB : b ∈ B := (mem_inter.mp (hb ▸ mem_singleton_self b)).2
    refine ⟨(R.erase b, b), ⟨⟨fun x hx ↦ ?_, by rw [card_erase_of_mem hbR, hRk]; simp⟩, hbB⟩,
      insert_erase hbR⟩
    obtain ⟨hxb, hxR⟩ := mem_erase.mp hx
    exact (mem_union.mp (hRAB hxR)).resolve_right fun hxB ↦
      hxb (mem_singleton.mp (hb ▸ mem_inter.mpr ⟨hxR, hxB⟩))

private lemma card_sdiff_powersetCard_insertImage {V : Type*} [DecidableEq V]
    {X W Z : Finset V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hXW : Disjoint X W) (hXZ : Disjoint X Z)
    (hWZ : Disjoint W Z) :
    ((X ∪ Z ∪ W).powersetCard ℓ \ ((X ∪ W).powersetCard ℓ ∪
      (X.powersetCard (ℓ - 1) ×ˢ Z).image (fun p ↦ insert p.2 p.1))).card +
      (X.card + W.card).choose ℓ + Z.card * X.card.choose (ℓ - 1) =
      (X.card + Z.card + W.card).choose ℓ := by
  have hPQ_sub : (X ∪ W).powersetCard ℓ ∪
      (X.powersetCard (ℓ - 1) ×ˢ Z).image (fun p ↦ insert p.2 p.1) ⊆
      (X ∪ Z ∪ W).powersetCard ℓ := union_subset
    (powersetCard_mono (fun _ hx ↦ (mem_union.mp hx).elim
      (fun h ↦ mem_union_left _ (mem_union_left _ h)) (fun h ↦ mem_union_right _ h)))
    (fun R hR ↦ by
      obtain ⟨hsub, hcard, _⟩ := (mem_insertImage_iff hXZ).mp hR
      exact mem_powersetCard.mpr ⟨hsub.trans subset_union_left, by omega⟩)
  have hPQ_disj : Disjoint ((X ∪ W).powersetCard ℓ)
      ((X.powersetCard (ℓ - 1) ×ˢ Z).image (fun p ↦ insert p.2 p.1)) :=
    disjoint_left.mpr fun R hP hQ ↦ by
      have hRS := ((mem_insertImage_iff hXZ).mp hQ).2.2
      have hdisj := disjoint_union_left.mpr ⟨hXZ, hWZ⟩
      rw [disjoint_iff_inter_eq_empty.mp (hdisj.mono_left (mem_powersetCard.mp hP).1),
        card_empty] at hRS
      omega
  have h_eq := card_sdiff_add_card_eq_card hPQ_sub
  have hXZW : (X ∪ Z ∪ W).card = X.card + Z.card + W.card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hXW, hWZ.symm⟩),
      card_union_of_disjoint hXZ]
  rw [card_union_of_disjoint hPQ_disj, card_powersetCard, card_powersetCard, hXZW,
    card_union_of_disjoint hXW, card_insertImage hXZ] at h_eq
  omega

private lemma dissolve_copyCount_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    {j j' : Fin q} {L K : Finset V} (hL : L ∈ geComps (G.color j)) (hL2 : 2 ≤ L.card)
    (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (hK : K ∈ geComps (G.color j')) (hne : j' ≠ j) (hLK : L.card ≤ K.card) (ℓ : ℕ) :
    G.copyCount ℓ ≤ (dissolve G j L K).1.copyCount ℓ := by
  classical
  set G' := (dissolve G j L K).1; set H := underlyingGraph G; set H' := underlyingGraph G'
  rw [PartialMultiColoring.copyCount_def, PartialMultiColoring.copyCount_def,
    copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset]
  rcases Nat.lt_or_ge ℓ 2 with hlt2 | hℓ2
  · interval_cases ℓ
    · have h0 : ∀ F : SimpleGraph V, F.cliqueFinset 0 = {∅} := fun F ↦ by
        ext s; simp only [mem_cliqueFinset_iff, isNClique_iff, mem_singleton]
        exact ⟨fun h ↦ card_eq_zero.mp h.2, fun h ↦ by subst h; simp⟩
      rw [h0 H, h0 H']
    · have h1 : ∀ F : SimpleGraph V, F.cliqueFinset 1 = univ.image (fun v ↦ ({v} : Finset V)) :=
        fun F ↦ by
          ext s; simp only [mem_cliqueFinset_iff, isNClique_iff, mem_image, mem_univ, true_and]
          exact ⟨fun h ↦ let ⟨v, hv⟩ := card_eq_one.mp h.2; ⟨v, hv.symm⟩,
            fun ⟨v, hv⟩ ↦ by subst hv; simp⟩
      rw [h1 H, h1 H']
  set Y := G.theta; set y := Y.card; set κ := (L.card - 1) / 2
  set S := dissolveS G j L; set K' := dissolveSubset L K
  set Gmid := dissolveMid G j L K; set L' := dissolveEraseLink G j L
  have hmid := dissolveMid_props hprop hacyc hL hL2 hleaf hK hne hLK
  have hT : decycleSet Gmid = S := decycleSet_dissolveMid_eq hprop hacyc hL hL2 hleaf hK hne hLK
  have hG'eq : G' = Gmid.uncolor S := by
    change (dissolve G j L K).1 = _; rw [dissolve_fst, decycle_fst, hT]
  have hdec := lem_decycle hmid.1 hmid.2.1
  have hG'prop : IsProper G' := hdec.2.2.2.2.2.1
  have hG'theta : G'.theta = Y ∪ S := by
    change (dissolve G j L K).1.theta = _
    rw [dissolve_fst, hdec.2.2.2.2.1, dissolveMid_theta, decycle_snd, hT]
  have hoddL : Odd L.card := odd_card_of_mem_geComps hL
  have hLcard : L.card = 2 * κ + 1 := by obtain ⟨k, hk⟩ := hoddL; omega
  have hκ : 1 ≤ κ := by omega
  have hpL : (j, L) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hL, hL2⟩
  have hpK : (j', K) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hK, hL2.trans hLK⟩
  have hScard : S.card = κ := card_dissolveS hpL
  have hK'card : K'.card = 2 * κ + 1 := by rw [card_dissolveSubset hoddL hLK, hLcard]
  have hincL : (cliqueHypergraph G).inc (some (j, L)) = L := cliqueHypergraph_inc_some_of_mem hpL
  have hincL_ne : ((cliqueHypergraph G).inc (some (j, L))).Nonempty := by
    rw [hincL]; exact card_pos.mp (by omega)
  set w := linkVert (cliqueHypergraph G) (some (j, L)) hincL_ne
  have hwL : w ∈ L := by
    have hw0 := linkVert_mem (cliqueHypergraph G) (some (j, L)) hincL_ne; rwa [hincL] at hw0
  have hL'eq : L' = L.erase w := dissolveEraseLink_eq_erase_linkVert hincL_ne
  have hSL' : S ⊆ L' := dissolveS_subset G j L
  have hL'sdiff_card : (L' \ S).card = κ := by
    have hL'c : L'.card = 2 * κ := by rw [hL'eq, card_erase_of_mem hwL, hLcard]; omega
    have := card_sdiff_add_card_eq_card hSL'; omega
  have hL_Vstar : L ⊆ univ \ Y := subset_sdiff_theta hprop hL hL2
  have hK_Vstar : K ⊆ univ \ Y := subset_sdiff_theta hprop hK (hL2.trans hLK)
  have hdisjYL : Disjoint Y L :=
    disjoint_left.mpr fun _ hvY hvL ↦ (mem_sdiff.mp (hL_Vstar hvL)).2 hvY
  have hdisjYS : Disjoint Y S := hdisjYL.mono_right (dissolveS_subset_left G j L)
  have hdisjYK : Disjoint Y K' := disjoint_left.mpr fun _ hvY hvK ↦
    (mem_sdiff.mp (hK_Vstar (dissolveSubset_subset L K hvK))).2 hvY
  have hdisj_L'K : Disjoint L' K :=
    disjoint_dissolveEraseLink_of_ne hpL hleaf hpK (fun h ↦ hne (congrArg Prod.fst h))
  have hdisjSK' : Disjoint S K' := hdisj_L'K.mono hSL' (dissolveSubset_subset L K)
  have hdisjM : Disjoint (L' \ S) K' := hdisj_L'K.mono sdiff_subset (dissolveSubset_subset L K)
  have hdisjYM : Disjoint Y (L' \ S) :=
    hdisjYL.mono_right (sdiff_subset.trans (dissolveEraseLink_subset G j L))
  have hdisjSM : Disjoint S (L' \ S) := disjoint_sdiff_self_right
  let Hstar : SimpleGraph V :=
    { Adj := fun u v ↦ H.Adj u v ∧ ¬ (u ∈ L ∧ v ∈ L)
      symm := ⟨fun _ _ ⟨h, hn⟩ ↦ ⟨h.symm, fun ⟨a, b⟩ ↦ hn ⟨b, a⟩⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ H.loopless.irrefl _ h⟩ }
  have hHstar_le_H : Hstar ≤ H := fun _ _ h ↦ h.1
  have hHstar_le_H' : Hstar ≤ H' := fun u v ⟨huv, hnL⟩ ↦ by
    change (underlyingGraph G').Adj u v; rw [underlyingGraph_adj]
    rcases underlyingGraph_adj.mp huv with h0 | ⟨i, hi⟩
    · exact Or.inl (by
        rw [hG'eq, uncolor_uncolored, dissolveMid_uncolored, sup_adj]; exact Or.inl h0)
    · by_cases hS : u ∈ S ∨ v ∈ S
      · exact Or.inl (by
          rw [hG'eq, uncolor_uncolored, sup_adj, starGraph_adj]; exact Or.inr ⟨hi.ne, hS⟩)
      · push Not at hS; refine Or.inr ⟨i, ?_⟩
        rw [hG'eq, uncolor_color, eraseStarGraph_adj]; refine ⟨?_, hS.1, hS.2⟩
        by_cases hij : i = j
        · subst hij; rw [dissolveMid_color_self]
          exact le_cadCompleteOn _ _
            (dIsolate_adj.mpr ⟨hi.ne, Or.inr (Or.inr (Or.inr ⟨hi, hnL⟩))⟩)
        · rw [dissolveMid_color_of_ne G hij]; exact hi
  have hHstar_sub_H : Hstar.cliqueFinset ℓ ⊆ H.cliqueFinset ℓ := fun _ hR ↦
    mem_cliqueFinset_iff.mpr ⟨(mem_cliqueFinset_iff.mp hR).1.mono hHstar_le_H,
      (mem_cliqueFinset_iff.mp hR).2⟩
  have hHstar_sub_H' : Hstar.cliqueFinset ℓ ⊆ H'.cliqueFinset ℓ := fun _ hR ↦
    mem_cliqueFinset_iff.mpr ⟨(mem_cliqueFinset_iff.mp hR).1.mono hHstar_le_H',
      (mem_cliqueFinset_iff.mp hR).2⟩
  have hnb_L' : ∀ x ∈ L', ∀ z : V, H.Adj x z → z ∈ Y ∪ L := fun x hxL' z hxz ↦ by
    have hxL : x ∈ L := dissolveEraseLink_subset G j L hxL'
    rcases underlyingGraph_adj.mp hxz with h0 | ⟨i, hi⟩
    · rw [hprop.uncolored_eq_starGraph, starGraph_adj] at h0
      exact mem_union_left _ (h0.2.resolve_left fun hxY ↦ disjoint_left.mp hdisjYL hxY hxL)
    · have hDi : geD (G.color i) = univ :=
        (isDComplete_iff.mp ((isDCompleteMC_iff.mp (isDAcyclic_iff.mp hacyc).1) i)).2.2.1
      obtain ⟨C, hC, hxC⟩ :=
        mem_biUnion.mp ((geComps_props (G.color i)).2.2.2 ▸ hDi ▸ mem_univ x)
      have hzC : z ∈ C := (geComps_props (G.color i)).2.1 C hC x hxC z (hDi ▸ mem_univ z) hi
      have hpC : (i, C) ∈ nontrivialComps G :=
        mem_nontrivialComps.mpr ⟨hC, one_lt_card.mpr ⟨x, hxC, z, hzC, hi.ne⟩⟩
      have hCeqL : C = L := by
        by_contra hCL
        exact disjoint_left.mp (disjoint_dissolveEraseLink_of_ne hpL hleaf hpC
          (fun h ↦ hCL (congrArg Prod.snd h))) hxL' hxC
      exact mem_union_right _ (hCeqL ▸ hzC)
  have hnb_Hstar : ∀ x ∈ L', ∀ z : V, Hstar.Adj x z → z ∈ Y := fun x hxL' z ⟨hxz, hnL⟩ ↦
    (mem_union.mp (hnb_L' x hxL' z hxz)).resolve_right
      fun hzL ↦ hnL ⟨dissolveEraseLink_subset G j L hxL', hzL⟩
  let Lost := H.cliqueFinset ℓ \ Hstar.cliqueFinset ℓ
  let P₀ := Y.powersetCard ℓ
  let Q₀ := (Y.powersetCard (ℓ - 1) ×ˢ L).image (fun p ↦ insert p.2 p.1)
  let A₁ := (Y ∪ L).powersetCard ℓ \ (P₀ ∪ Q₀)
  have hLost_sub : Lost ⊆ A₁ := fun R hR ↦ by
    obtain ⟨hRH, hRnot⟩ := mem_sdiff.mp hR; rw [mem_cliqueFinset_iff, isNClique_iff] at hRH
    have hnotCliq : ¬ Hstar.IsClique (R : Set V) := fun hc ↦
      hRnot (mem_cliqueFinset_iff.mpr ⟨hc, hRH.2⟩)
    simp only [IsClique, Set.Pairwise, mem_coe, not_forall] at hnotCliq
    obtain ⟨u, huR, v, hvR, huv, hnHstar⟩ := hnotCliq
    have huvL : u ∈ L ∧ v ∈ L := by
      have hadjH := hRH.1 huR hvR huv; by_contra hnot; exact hnHstar ⟨hadjH, hnot⟩
    have hRL2 : 2 ≤ (R ∩ L).card :=
      one_lt_card.mpr ⟨u, mem_inter.mpr ⟨huR, huvL.1⟩, v, mem_inter.mpr ⟨hvR, huvL.2⟩, huv⟩
    obtain ⟨x, hx⟩ := (card_pos.mp <| by
      by_cases hw : w ∈ R ∩ L <;> [rw [card_erase_of_mem hw]; rw [erase_eq_of_notMem hw]] <;>
        omega : ((R ∩ L).erase w).Nonempty)
    obtain ⟨hxw, hxRL⟩ := mem_erase.mp hx; obtain ⟨hxR, hxL⟩ := mem_inter.mp hxRL
    have hRYL : R ⊆ Y ∪ L := fun z hzR ↦ by
      by_cases hzx : x = z
      · exact hzx ▸ mem_union_right _ hxL
      · exact hnb_L' x (hL'eq ▸ mem_erase.mpr ⟨hxw, hxL⟩) z (hRH.1 hxR hzR hzx)
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hRYL, hRH.2⟩, fun hPQ ↦ ?_⟩
    rcases mem_union.mp hPQ with hP | hQ
    · exact disjoint_left.mp hdisjYL ((mem_powersetCard.mp hP).1 huR) huvL.1
    · have h1 := ((mem_insertImage_iff hdisjYL).mp hQ).2.2; omega
  have hA₁_card : A₁.card + y.choose ℓ + (2 * κ + 1) * y.choose (ℓ - 1) =
      (y + 2 * κ + 1).choose ℓ := by
    have h := card_sdiff_powersetCard_insertImage (by omega : 1 ≤ ℓ) (disjoint_empty_right Y)
      hdisjYL (disjoint_empty_left L)
    rw [union_empty, union_empty, card_empty, add_zero, add_zero, hLcard] at h
    dsimp only [A₁, P₀, Q₀, y] at h ⊢; rw [← add_assoc] at h; exact h
  let P₁ := (Y ∪ K').powersetCard ℓ
  let Q₁ := (Y.powersetCard (ℓ - 1) ×ˢ S).image (fun p ↦ insert p.2 p.1)
  let B₁ := (Y ∪ S ∪ K').powersetCard ℓ \ (P₁ ∪ Q₁)
  let M := L' \ S
  let C₂ := ((Y ∪ S).powersetCard (ℓ - 1) ×ˢ M).image (fun p ↦ insert p.2 p.1)
  let D₂ := (Y.powersetCard (ℓ - 1) ×ˢ M).image (fun p ↦ insert p.2 p.1)
  let B₂ := ((Y ∪ L').powersetCard ℓ).filter (fun R ↦ (R ∩ M).card = 1 ∧ (R ∩ S).Nonempty)
  have hYS_adj : ∀ ⦃u v : V⦄, u ≠ v → u ∈ Y ∪ S ∨ v ∈ Y ∪ S → H'.Adj u v := fun u v huv hYS ↦ by
    change (underlyingGraph G').Adj u v; rw [underlyingGraph_adj]
    exact Or.inl (by
      rw [hG'prop.uncolored_eq_starGraph, starGraph_adj, hG'theta]; exact ⟨huv, hYS⟩)
  have hB₁_sub : B₁ ⊆ H'.cliqueFinset ℓ := fun R hR ↦ by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (mem_sdiff.mp hR).1
    refine mem_cliqueFinset_iff.mpr ⟨fun u hu v hv huv ↦ ?_, hcard⟩
    by_cases hYS : u ∈ Y ∪ S ∨ v ∈ Y ∪ S
    · exact hYS_adj huv hYS
    · push Not at hYS
      change (underlyingGraph G').Adj u v; rw [underlyingGraph_adj]; refine Or.inr ⟨j', ?_⟩
      rw [hG'eq, uncolor_color, eraseStarGraph_adj, dissolveMid_color_of_ne G hne]
      have hK_cliq : (G.color j').IsClique (K : Set V) :=
        ((isADComplete_iff.mp ((isDComplete_def _).mp
          ((isDCompleteMC_iff.mp (isDAcyclic_iff.mp hacyc).1) j')).1).2.2.1 K hK).1
      exact ⟨hK_cliq (dissolveSubset_subset L K ((mem_union.mp (hsub hu)).resolve_left hYS.1))
        (dissolveSubset_subset L K ((mem_union.mp (hsub hv)).resolve_left hYS.2)) huv,
        fun h ↦ hYS.1 (mem_union_right _ h), fun h ↦ hYS.2 (mem_union_right _ h)⟩
  have hB₁_disj : Disjoint (Hstar.cliqueFinset ℓ) B₁ := disjoint_right.mpr fun R hR hRH ↦ by
    obtain ⟨hRY, hnot⟩ := mem_sdiff.mp hR; obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hRY
    rw [mem_union, not_or] at hnot
    obtain ⟨s, hsR, hs_not⟩ := not_subset.mp fun hs ↦ hnot.1 (mem_powersetCard.mpr ⟨hs, hcard⟩)
    have hsS : s ∈ S := by
      rcases mem_union.mp (hsub hsR) with h1 | hsK
      · exact (mem_union.mp h1).resolve_left fun hsY ↦ hs_not (mem_union_left _ hsY)
      · exact absurd (mem_union_right _ hsK) hs_not
    obtain ⟨z, hz_er, hzY⟩ := not_subset.mp fun hsY ↦ hnot.2 (mem_image.mpr
      ⟨(R.erase s, s), mem_product.mpr ⟨mem_powersetCard.mpr ⟨hsY, by
        rw [card_erase_of_mem hsR, hcard]⟩, hsS⟩, insert_erase hsR⟩)
    obtain ⟨hzs, hzR⟩ := mem_erase.mp hz_er
    exact hzY (hnb_Hstar s (hSL' hsS) z ((mem_cliqueFinset_iff.mp hRH).1 hsR hzR hzs.symm))
  have hB₂_sub : B₂ ⊆ H'.cliqueFinset ℓ := fun R hR ↦ by
    obtain ⟨hRY, hM1, _⟩ := mem_filter.mp hR; obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hRY
    refine mem_cliqueFinset_iff.mpr ⟨fun u hu v hv huv ↦ ?_, hcard⟩
    by_cases hYS : u ∈ Y ∪ S ∨ v ∈ Y ∪ S
    · exact hYS_adj huv hYS
    · push Not at hYS
      have hM : ∀ x ∈ R, ¬ x ∈ Y ∪ S → x ∈ M := fun x hx hn ↦ mem_sdiff.mpr
        ⟨(mem_union.mp (hsub hx)).resolve_left fun h ↦ hn (mem_union_left _ h),
          fun h ↦ hn (mem_union_right _ h)⟩
      exact absurd (card_le_one.mp (by omega : (R ∩ M).card ≤ 1)
        u (mem_inter.mpr ⟨hu, hM u hu hYS.1⟩) v (mem_inter.mpr ⟨hv, hM v hv hYS.2⟩)) huv
  have hB₂_disj : Disjoint (Hstar.cliqueFinset ℓ) B₂ := disjoint_right.mpr fun R hR hRH ↦ by
    obtain ⟨_, hM1, s, hsRS⟩ := mem_filter.mp hR; obtain ⟨hsR, hsS⟩ := mem_inter.mp hsRS
    obtain ⟨z, hzRM⟩ := card_pos.mp (by omega : 0 < (R ∩ M).card)
    obtain ⟨hzR, hzM⟩ := mem_inter.mp hzRM
    have hsz : s ≠ z := fun h ↦ (mem_sdiff.mp hzM).2 (h ▸ hsS)
    exact disjoint_right.mp hdisjYM hzM
      (hnb_Hstar s (hSL' hsS) z ((mem_cliqueFinset_iff.mp hRH).1 hsR hzR hsz))
  have hB₁B₂_disj : Disjoint B₁ B₂ := disjoint_left.mpr fun R h1 h2 ↦ by
    have hsub1 := (mem_powersetCard.mp (mem_sdiff.mp h1).1).1
    have hM1 := (mem_filter.mp h2).2.1
    obtain ⟨z, hzRM⟩ := card_pos.mp (by omega : 0 < (R ∩ M).card)
    obtain ⟨hzR, hzM⟩ := mem_inter.mp hzRM
    rcases mem_union.mp (hsub1 hzR) with hYS | hzK
    · exact (mem_union.mp hYS).elim (fun hzY ↦ disjoint_left.mp hdisjYM hzY hzM)
        (fun hzS ↦ disjoint_left.mp hdisjSM hzS hzM)
    · exact disjoint_left.mp hdisjM hzM hzK
  have hB₁_card : B₁.card + (y + 2 * κ + 1).choose ℓ + κ * y.choose (ℓ - 1) =
      (y + 3 * κ + 1).choose ℓ := by
    have h := card_sdiff_powersetCard_insertImage (by omega : 1 ≤ ℓ) hdisjYK hdisjYS hdisjSK'.symm
    rw [hScard, hK'card] at h
    rw [show Y.card + (2 * κ + 1) = y + 2 * κ + 1 from by dsimp only [y]; omega,
      show Y.card + κ + (2 * κ + 1) = y + 3 * κ + 1 from by dsimp only [y]; omega] at h
    exact h
  have hB₂_eq : B₂ = C₂ \ D₂ := by
    have hdisjYSM : Disjoint (Y ∪ S) M := disjoint_union_left.mpr ⟨hdisjYM, hdisjSM⟩
    have hYSL' : (Y ∪ S) ∪ M = Y ∪ L' := by ext v; simp only [mem_union, mem_sdiff, M]; tauto
    ext R; rw [mem_sdiff, mem_filter, mem_powersetCard, mem_insertImage_iff hdisjYSM,
      mem_insertImage_iff hdisjYM, hYSL']; constructor
    · rintro ⟨⟨hsub, hcard⟩, hM1, s, hsRS⟩
      refine ⟨⟨hsub, by omega, hM1⟩, fun ⟨hRYM, _⟩ ↦ ?_⟩
      obtain ⟨hsR, hsS⟩ := mem_inter.mp hsRS
      exact (mem_union.mp (hRYM hsR)).elim (fun hsY ↦ disjoint_left.mp hdisjYS hsY hsS)
        (fun hsM ↦ disjoint_left.mp hdisjSM hsS hsM)
    · rintro ⟨⟨hsub, hcard, hM1⟩, hnotD⟩; refine ⟨⟨hsub, by omega⟩, hM1, ?_⟩
      by_contra hnone; rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnone
      refine hnotD ⟨fun x hxR ↦ (mem_union.mp (hsub hxR)).elim (mem_union_left _)
        (fun hxL' ↦ mem_union_right _ (mem_sdiff.mpr ⟨hxL', disjoint_left.mp hnone hxR⟩)),
        hcard, hM1⟩
  have hB₂_card : B₂.card + κ * y.choose (ℓ - 1) = κ * (y + κ).choose (ℓ - 1) := by
    have hdisjYSM : Disjoint (Y ∪ S) M := disjoint_union_left.mpr ⟨hdisjYM, hdisjSM⟩
    have hB_eq := card_sdiff_add_card_eq_card (Finset.image_subset_image
      (product_subset_product_left (powersetCard_mono subset_union_left)) : D₂ ⊆ C₂)
    rw [← hB₂_eq, card_insertImage hdisjYSM, card_insertImage hdisjYM,
      card_union_of_disjoint hdisjYS, hScard, hL'sdiff_card] at hB_eq
    exact hB_eq
  have hH_le : (H.cliqueFinset ℓ).card ≤ (Hstar.cliqueFinset ℓ).card + A₁.card := by
    have hsum := card_sdiff_add_card_eq_card hHstar_sub_H
    have := card_le_card hLost_sub; dsimp only [Lost] at this; omega
  have hH'_ge : (Hstar.cliqueFinset ℓ).card + B₁.card + B₂.card ≤ (H'.cliqueFinset ℓ).card := by
    have hcard := card_le_card (union_subset (union_subset hHstar_sub_H' hB₁_sub) hB₂_sub)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hB₂_disj, hB₁B₂_disj⟩),
      card_union_of_disjoint hB₁_disj] at hcard
    omega
  have hgam := two_mul_choose_le_of_dissolveGamma (κ := κ) (y := y) (ℓ := ℓ) (by omega)
  have hpas : (y + 1).choose ℓ = y.choose ℓ + y.choose (ℓ - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [show m + 1 - 1 = m from rfl, Nat.choose_succ_succ']; omega
  have hmul : (2 * κ + 1) * y.choose (ℓ - 1) = 2 * (κ * y.choose (ℓ - 1)) + y.choose (ℓ - 1) := by
    ring
  rw [hmul] at hA₁_card; change (H.cliqueFinset ℓ).card ≤ (H'.cliqueFinset ℓ).card; omega

/-! ### 3. Main Theorem: Lemma 3.6 (`lem:dissol`, `monomatch.tex:1937-2133`) -/

/-- **Lemma 3.6 (`\label{lem:dissol}`, `monomatch.tex:1937-2133`)**: Clique dissolution preserves
properness and $D$-acyclicity, decreases `matchingNumSum` by at least `T.card = (L.card - 1) / 2`,
strictly reduces $|\mathcal{K}(\mathcal{G})|$, does not increase any colour's matching number,
makes $T$ disjoint from $\Theta(\mathcal{G})$ with $\Theta(\mathcal{G}') = \Theta(\mathcal{G})
\cup T$, and does not decrease $m_\ell(\mathcal{G})$ for any $\ell$. -/
theorem lem_dissol {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    {j j' : Fin q} {L K : Finset V} (hL : L ∈ geComps (G.color j)) (hL2 : 2 ≤ L.card)
    (hleaf : IsLeafEdge (cliqueHypergraph G) (some (j, L)))
    (hK : K ∈ geComps (G.color j')) (hne : j' ≠ j) (hLK : L.card ≤ K.card) :
    let G' := (dissolve G j L K).1
    let T := (dissolve G j L K).2
    IsProper G' ∧ IsDAcyclic G' ∧
      matchingNumSum G' + T.card ≤ matchingNumSum G ∧
      (cliqueHypergraph G').edges.card < (cliqueHypergraph G).edges.card ∧
      (∀ i : Fin q, (G'.color i).maxMatchingSize ≤ (G.color i).maxMatchingSize) ∧
      Disjoint G.theta T ∧
      G'.theta = G.theta ∪ T ∧
      (∀ ℓ : ℕ, G.copyCount ℓ ≤ G'.copyCount ℓ) ∧
      T = dissolveS G j L ∧
      T.card = (L.card - 1) / 2 ∧
      (nontrivialComps G').card < (nontrivialComps G).card := by
  intro G' T
  set Gmid := dissolveMid G j L K
  have hmid := dissolveMid_props hprop hacyc hL hL2 hleaf hK hne hLK
  have hdec := lem_decycle hmid.1 hmid.2.1
  have hT_eq : T = dissolveS G j L := dissolve_snd_eq hprop hacyc hL hL2 hleaf hK hne hLK
  have hpL : (j, L) ∈ nontrivialComps G := mem_nontrivialComps.mpr ⟨hL, hL2⟩
  have hnt_eq : nontrivialComps G' = (nontrivialComps G).erase (j, L) :=
    dissolve_nontrivialComps hprop hacyc hL hL2 hleaf hK hne hLK
  have hnt_lt : (nontrivialComps G').card < (nontrivialComps G).card := by
    rw [hnt_eq, card_erase_of_mem hpL]
    exact Nat.sub_lt (card_pos.mpr ⟨(j, L), hpL⟩) Nat.one_pos
  have hedges_lt : (cliqueHypergraph G').edges.card < (cliqueHypergraph G).edges.card := by
    have hneG' : (nontrivialComps G').Nonempty := hnt_eq ▸
      ⟨(j', K), mem_erase.mpr ⟨fun h ↦ hne (congrArg Prod.fst h),
        mem_nontrivialComps.mpr ⟨hK, hL2.trans hLK⟩⟩⟩
    rw [cliqueHypergraph_edges_eq_image ⟨(j, L), hpL⟩, cliqueHypergraph_edges_eq_image hneG',
      card_image_of_injective _ (Option.some_injective _),
      card_image_of_injective _ (Option.some_injective _)]
    exact hnt_lt
  refine ⟨hdec.2.2.2.2.2.1, hdec.2.2.2.2.2.2, ?_, hedges_lt, ?_, ?_, ?_, ?_, hT_eq,
    by rw [hT_eq, card_dissolveS hpL], hnt_lt⟩
  · have hmns := hdec.2.2.1; rw [hmid.2.2.2.2.2.2.2.2.1] at hmns; exact hmns
  · exact fun i ↦ (hdec.2.1 i).trans_eq (hmid.2.2.2.2.2.2.2.1 i)
  · simpa [G', T, dissolve_snd, Gmid, dissolveMid_theta] using hdec.2.2.2.1
  · simpa [G', T, dissolve_fst, dissolve_snd, Gmid, dissolveMid_theta] using hdec.2.2.2.2.1
  · exact fun ℓ ↦ dissolve_copyCount_le hprop hacyc hL hL2 hleaf hK hne hLK ℓ

end Papers.arxiv_2509_10679
