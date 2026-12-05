module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hamrick, Gary Hu, "Lower Bounds on
   Intersection Families for Certain Graphs", arXiv:2510.18064 (v2),
   https://arxiv.org/abs/2510.18064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.IntersectingFamily
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multipartite Constructions and Lower Bounds for `H`-Intersecting Graph Families

Formalization of Sections 2 and 4 of Paul Hamrick and Gary Hu, *Lower Bounds on Intersection
Families for Certain Graphs* (`arXiv:2510.18064v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). We formalize the disjoint-complement host construction, exact
edge counts for `SimpleGraph.completeMultipartiteGraphFin`, the general lower bound for
`K_{s_1, ..., s_{k-1}, t}` (`t ≥ 2 ^ (∑ i, s i)`), its complete-bipartite specialization, and all
explicit dyadic bipartite and multipartite bounds.

## Main declarations
- Host construction: `disjointComplSlice`, `disjointComplHostFamily`, `card_disjointComplSlice`,
  `isSubgraphIntersecting_disjointComplHostFamily`, `card_disjointComplHostFamily`,
  `exists_isSubgraphIntersecting_of_disjoint_compl`.
- Multipartite bounds: `two_mul_card_edgeFinset_completeMultipartiteGraphFin`,
  `card_edgeFinset_completeMultipartiteGraphFin_snoc`, `completeMultipartite_bound_gt_trivial`,
  `exists_completeMultipartite_intersecting_lower_bound`.
- Bipartite bounds: `completeMultipartiteTwoIsoBipartite`,
  `card_edgeFinset_completeBipartiteGraph_fin`,
  `exists_completeBipartite_intersecting_lower_bound`, `exists_completeBipartite_two_four`,
  `exists_completeBipartite_three_eight`, `exists_completeBipartite_four_sixteen`,
  `exists_completeBipartite_five_thirtyTwo`.
- Multipartite corollaries & `K_{1,1,4}`: `card_edgeFinset_completeMultipartite_one_one_four`,
  `card_edgeFinset_completeMultipartite_one_one_six`, `exists_completeMultipartite_one_one_four`,
  `exists_completeMultipartite_one_two_eight`, `exists_completeMultipartite_two_two_sixteen`,
  `exists_completeMultipartite_one_one_one_eight`.

## Source correspondence
In `main3.tex` (`arXiv:2510.18064v2`): Section 2
(`main3.tex:88-146`: Theorem 2.1 `\label{thm:main_construction}`, Corollary 2.2, Proposition 2.3)
and Section 4 (`main3.tex:209-249`: Corollary 4.1, Corollary 4.2).
-/

public section

namespace Papers.arxiv_2510_18064

open Finset SimpleGraph
open scoped BigOperators

/-! ### 1. Disjoint-Complement Host Construction -/
section DisjointComplementHost

/-- Proper subgraphs of `G` containing `H₀`: `{F : SimpleGraph U | H₀ ≤ F ∧ F ≤ G ∧ F ≠ G}`. -/
noncomputable def disjointComplSlice {U : Type*} [Fintype U] (G H₀ : SimpleGraph U) :
    Finset (SimpleGraph U) := by
  classical exact Finset.univ.filter fun F : SimpleGraph U ↦ H₀ ≤ F ∧ F ≤ G ∧ F ≠ G
/-- Definitional unfolding of `disjointComplSlice`. -/
lemma disjointComplSlice_def {U : Type*} [Fintype U] (G H₀ : SimpleGraph U) :
    disjointComplSlice G H₀ =
      by classical exact Finset.univ.filter fun F : SimpleGraph U ↦ H₀ ≤ F ∧ F ≤ G ∧ F ≠ G := by
  rfl
/-- Membership characterization for `disjointComplSlice`. -/
@[simp, grind =] theorem mem_disjointComplSlice {U : Type*} [Fintype U] {G H₀ F : SimpleGraph U} :
    F ∈ disjointComplSlice G H₀ ↔ H₀ ≤ F ∧ F ≤ G ∧ F ≠ G := by
  classical simp [disjointComplSlice_def]
/-- When `H₀ ≤ G`, `disjointComplSlice G H₀` has size `2 ^ (#G.edgeFinset - #H₀.edgeFinset) - 1`. -/
theorem card_disjointComplSlice {U : Type*} [Fintype U] {G H₀ : SimpleGraph U}
    [DecidableRel G.Adj] [DecidableRel H₀.Adj] (hle : H₀ ≤ G) :
    #(disjointComplSlice G H₀) = 2 ^ (#G.edgeFinset - #H₀.edgeFinset) - 1 := by
  classical
  let interval : Finset (SimpleGraph U) := Finset.univ.filter fun F ↦ H₀ ≤ F ∧ F ≤ G
  have hG_mem : G ∈ interval := by simp [interval, hle]
  have herase : disjointComplSlice G H₀ = interval.erase G := by
    ext F; simp only [mem_disjointComplSlice, mem_erase, mem_filter, mem_univ, true_and, interval]
    tauto
  let E_diff : Finset (Sym2 U) := G.edgeFinset \ H₀.edgeFinset
  have hbij : #interval = #(E_diff.powerset) := by
    symm; refine Finset.card_bij (fun S _ ↦ H₀ ⊔ fromEdgeSet (S : Set (Sym2 U))) ?_ ?_ ?_
    · intro S hS; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_sup_left, sup_le hle ?_⟩
      rw [← edgeSet_subset_edgeSet, edgeSet_fromEdgeSet]
      exact fun _ he ↦ mem_edgeFinset.mp (Finset.mem_sdiff.mp (mem_powerset.mp hS he.1)).1
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hsdiff : ∀ {S : Finset (Sym2 U)}, S ⊆ E_diff →
          ((H₀ ⊔ fromEdgeSet (S : Set (Sym2 U))).edgeSet \ H₀.edgeSet) = (S : Set (Sym2 U)) := by
        intro S hS; ext e
        simp only [edgeSet_sup, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_union, mem_coe]
        refine ⟨fun h ↦ h.1.elim (fun heH ↦ False.elim (h.2 heH)) And.left, fun heS ↦ ?_⟩
        have heD := Finset.mem_sdiff.mp (hS heS)
        exact ⟨Or.inr ⟨heS, not_isDiag_of_mem_edgeFinset heD.1⟩,
          fun heH ↦ heD.2 (mem_edgeFinset.mpr heH)⟩
      exact coe_inj.mp (by rw [← hsdiff (mem_powerset.mp hS₁), hEq, hsdiff (mem_powerset.mp hS₂)])
    · intro F hF; obtain ⟨-, hHF, hFG⟩ := Finset.mem_filter.mp hF
      refine ⟨F.edgeFinset \ H₀.edgeFinset,
        mem_powerset.mpr (sdiff_subset_sdiff (edgeFinset_mono hFG) Subset.rfl), ?_⟩
      rw [← edgeSet_inj]; ext e
      simp only [edgeSet_sup, edgeSet_fromEdgeSet, coe_sdiff, coe_edgeFinset, Set.mem_union,
        Set.mem_sdiff]
      refine ⟨fun h ↦ h.elim (fun he ↦ edgeSet_mono hHF he) (And.left ∘ And.left), fun heF ↦ ?_⟩
      exact if heH : e ∈ H₀.edgeSet then Or.inl heH
        else Or.inr ⟨⟨heF, heH⟩, not_isDiag_of_mem_edgeSet F heF⟩
  rw [herase, card_erase_of_mem hG_mem, hbij, card_powerset, card_sdiff,
    inter_eq_left.mpr (edgeFinset_mono hle)]
/-- Host subgraph family `{G} ∪ ⋃ i, disjointComplSlice G (sub i)` on a finite vertex type `U`. -/
noncomputable def disjointComplHostFamily {U : Type*} [Fintype U] (G : SimpleGraph U) {N : ℕ}
    (sub : Fin N → SimpleGraph U) : Finset (SimpleGraph U) := by
  classical exact insert G (Finset.univ.biUnion fun i : Fin N ↦ disjointComplSlice G (sub i))
/-- Definitional unfolding of `disjointComplHostFamily`. -/
lemma disjointComplHostFamily_def {U : Type*} [Fintype U] (G : SimpleGraph U) {N : ℕ}
    (sub : Fin N → SimpleGraph U) : disjointComplHostFamily G sub = by
  classical
  exact insert G (Finset.univ.biUnion fun i : Fin N ↦ disjointComplSlice G (sub i)) := by rfl
/-- Membership characterization for `disjointComplHostFamily`. -/
@[simp, grind =] theorem mem_disjointComplHostFamily {U : Type*} [Fintype U] {G : SimpleGraph U}
    {N : ℕ} {sub : Fin N → SimpleGraph U} {F : SimpleGraph U} :
    F ∈ disjointComplHostFamily G sub ↔ F = G ∨ ∃ i : Fin N, sub i ≤ F ∧ F ≤ G ∧ F ≠ G := by
  classical simp [disjointComplHostFamily_def]
private lemma le_of_mem_disjointComplHostFamily {U : Type*} [Fintype U] {G : SimpleGraph U}
    {N : ℕ} {sub : Fin N → SimpleGraph U} {F : SimpleGraph U}
    (hF : F ∈ disjointComplHostFamily G sub) : F ≤ G :=
  (mem_disjointComplHostFamily.mp hF).elim (·.le) fun ⟨_, _, hFG, _⟩ ↦ hFG
private lemma pairwiseDisjoint_disjointComplSlice {U : Type*} [Fintype U] {G : SimpleGraph U}
    {N : ℕ} {sub : Fin N → SimpleGraph U}
    (hunion : ∀ ⦃i j : Fin N⦄, i ≠ j → (sub i).edgeSet ∪ (sub j).edgeSet = G.edgeSet) :
    ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun i ↦ disjointComplSlice G (sub i)) := by
  intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro F hFi hFj
  obtain ⟨hiF, hFG, hFne⟩ := mem_disjointComplSlice.mp hFi
  obtain ⟨hjF, -, -⟩ := mem_disjointComplSlice.mp hFj
  exact hFne <| edgeSet_inj.mp <| Set.Subset.antisymm (edgeSet_mono hFG) <|
    hunion hij ▸ Set.union_subset (edgeSet_mono hiF) (edgeSet_mono hjF)
/-- When `1 ≤ N`, `sub i ≤ G`, and every `sub i ⊓ sub j` contains `H`, `disjointComplHostFamily`
is `H`-intersecting. -/
theorem isSubgraphIntersecting_disjointComplHostFamily {W U : Type*} [Fintype U]
    {H : SimpleGraph W} {G : SimpleGraph U} {N : ℕ} (hN : 1 ≤ N) {sub : Fin N → SimpleGraph U}
    (hle : ∀ i, sub i ≤ G) (hinter : ∀ i j : Fin N, H ⊑ sub i ⊓ sub j) :
    H.IsSubgraphIntersecting (disjointComplHostFamily G sub : Set (SimpleGraph U)) := by
  have hex : ∀ {F}, F ∈ disjointComplHostFamily G sub → ∃ i : Fin N, sub i ≤ F := fun hF ↦
    (mem_disjointComplHostFamily.mp hF).elim (fun h ↦ ⟨⟨0, by omega⟩, h ▸ hle _⟩)
      fun ⟨i, hiF, _, _⟩ ↦ ⟨i, hiF⟩
  rw [isSubgraphIntersecting_iff]; intro F₁ h₁ F₂ h₂
  obtain ⟨i₁, hi₁⟩ := hex (mem_coe.mp h₁); obtain ⟨i₂, hi₂⟩ := hex (mem_coe.mp h₂)
  exact (hinter i₁ i₂).mono_right (inf_le_inf hi₁ hi₂)
/-- Under `(sub i).edgeSet ∪ (sub j).edgeSet = G.edgeSet` for `i ≠ j`, `disjointComplHostFamily`
has cardinality `1 + ∑ i, (2 ^ (#G.edgeFinset - #(sub i).edgeFinset) - 1)`. -/
theorem card_disjointComplHostFamily {U : Type*} [Fintype U] (G : SimpleGraph U)
    [DecidableRel G.Adj] {N : ℕ} (sub : Fin N → SimpleGraph U) [∀ i, DecidableRel (sub i).Adj]
    (hle : ∀ i, sub i ≤ G)
    (hunion : ∀ ⦃i j : Fin N⦄, i ≠ j → (sub i).edgeSet ∪ (sub j).edgeSet = G.edgeSet) :
    #(disjointComplHostFamily G sub) =
      1 + ∑ i : Fin N, (2 ^ (#G.edgeFinset - #(sub i).edgeFinset) - 1) := by
  classical
  have hEq : disjointComplHostFamily G sub =
      insert G (Finset.univ.biUnion fun i : Fin N ↦ disjointComplSlice G (sub i)) := by ext F; simp
  rw [hEq, Finset.card_insert_of_notMem (by simp),
    Finset.card_biUnion (pairwiseDisjoint_disjointComplSlice hunion), add_comm]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ card_disjointComplSlice (hle i))
/-- General disjoint-complement host bound: for `1 ≤ N` and `n ≥ Fintype.card U`, there exists an
`H`-intersecting family on `Fin n` of size
`(1 + ∑ i, (2 ^ (#G.edgeFinset - #(sub i).edgeFinset) - 1)) * 2 ^ (n.choose 2 - #G.edgeFinset)`. -/
theorem exists_isSubgraphIntersecting_of_disjoint_compl
    {W U : Type*} [Fintype U] (H : SimpleGraph W) (G : SimpleGraph U) [DecidableRel G.Adj]
    {N : ℕ} (hN : 1 ≤ N) (sub : Fin N → SimpleGraph U) [∀ i, DecidableRel (sub i).Adj]
    (hle : ∀ i, sub i ≤ G) (hinter : ∀ i j : Fin N, H ⊑ sub i ⊓ sub j)
    (hunion : ∀ ⦃i j : Fin N⦄, i ≠ j → (sub i).edgeSet ∪ (sub j).edgeSet = G.edgeSet)
    {n : ℕ} (hn : Fintype.card U ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)), H.IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) ∧
      #ℱ = (1 + ∑ i : Fin N, (2 ^ (#G.edgeFinset - #(sub i).edgeFinset) - 1)) *
        2 ^ (n.choose 2 - #G.edgeFinset) := by
  let ι : U ↪ Fin n := (Fintype.equivFin U).toEmbedding.trans (Fin.castLEEmb hn)
  refine ⟨hostSupergraphFamily G ι (disjointComplHostFamily G sub),
    (isSubgraphIntersecting_disjointComplHostFamily hN hle hinter).hostSupergraphFamily, ?_⟩
  rw [card_hostSupergraphFamily (fun _ hF ↦ le_of_mem_disjointComplHostFamily hF),
    Fintype.card_fin, card_disjointComplHostFamily G sub hle hunion]

end DisjointComplementHost

/-! ### 2. Complete Multipartite Edge Counts and Main Lower Bound -/
section MultipartiteConstruction

/-- Twice the edge count of `completeMultipartiteGraphFin p` is `(∑ i, p i) ^ 2 - ∑ i, p i ^ 2`. -/
theorem two_mul_card_edgeFinset_completeMultipartiteGraphFin {k : ℕ} (p : Fin k → ℕ) :
    2 * #(completeMultipartiteGraphFin p).edgeFinset = (∑ i, p i) ^ 2 - ∑ i, p i ^ 2 := by
  have hdeg : 2 * #(completeMultipartiteGraphFin p).edgeFinset =
      ∑ i : Fin k, p i * ((∑ j, p j) - p i) := by
    rw [← sum_degrees_eq_twice_card_edges]; simp_rw [degree_completeMultipartiteGraphFin]
    rw [Fintype.sum_sigma]; simp [Finset.sum_const, smul_eq_mul]
  have hadd : (∑ i : Fin k, p i * ((∑ j, p j) - p i)) + ∑ i : Fin k, p i ^ 2 =
      (∑ i : Fin k, p i) ^ 2 := by
    rw [← Finset.sum_add_distrib, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, ← mul_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))]
  omega
/-- Appending a part of size `t` to `s` adds `(∑ i, s i) * t` edges to
`completeMultipartiteGraphFin`. -/
theorem card_edgeFinset_completeMultipartiteGraphFin_snoc {m : ℕ} (s : Fin m → ℕ) (t : ℕ) :
    #(completeMultipartiteGraphFin (Fin.snoc s t)).edgeFinset =
      #(completeMultipartiteGraphFin s).edgeFinset + (∑ i, s i) * t := by
  have h1 := two_mul_card_edgeFinset_completeMultipartiteGraphFin s
  have h2 := two_mul_card_edgeFinset_completeMultipartiteGraphFin (Fin.snoc s t)
  have hsum : ∑ i : Fin (m + 1), (Fin.snoc (α := fun _ ↦ ℕ) s t i) = (∑ i, s i) + t := by
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp [Fin.snoc_castSucc]
  have hsum_sq : ∑ i : Fin (m + 1), (Fin.snoc (α := fun _ ↦ ℕ) s t i) ^ 2 =
      (∑ i, s i ^ 2) + t ^ 2 := by
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp [Fin.snoc_castSucc]
  have hsq_le : ∑ i, s i ^ 2 ≤ (∑ i, s i) ^ 2 := by
    rw [sq, Finset.sum_mul]; gcongr with i; rw [sq]
    exact Nat.mul_le_mul_left (s i) (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  rw [hsum, hsum_sq] at h2
  have hexpand : ((∑ i, s i) + t) ^ 2 = (∑ i, s i) ^ 2 + 2 * ((∑ i, s i) * t) + t ^ 2 := by ring
  omega
private def multipartiteDeletedSubgraph {m : ℕ} (s : Fin m → ℕ) (t : ℕ) (w : Fin (t + 2)) :
    SimpleGraph (Σ i : Fin (m + 1), Fin (Fin.snoc (α := fun _ ↦ ℕ) s (t + 2) i)) where
  Adj u v := u.1 ≠ v.1 ∧
    ¬ (u.1 = Fin.last m ∧ u.2.val = w.val) ∧ ¬ (v.1 = Fin.last m ∧ v.2.val = w.val)
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1 rfl
private instance instDecidableRelMultipartiteDeletedSubgraphAdj {m : ℕ} (s : Fin m → ℕ) (t : ℕ)
    (w : Fin (t + 2)) : DecidableRel (multipartiteDeletedSubgraph s t w).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable <| u.1 ≠ v.1 ∧
    ¬ (u.1 = Fin.last m ∧ u.2.val = w.val) ∧ ¬ (v.1 = Fin.last m ∧ v.2.val = w.val)
private lemma multipartiteDeletedSubgraph_le {m : ℕ} (s : Fin m → ℕ) (t : ℕ) (w : Fin (t + 2)) :
    multipartiteDeletedSubgraph s t w ≤ completeMultipartiteGraphFin (Fin.snoc s (t + 2)) :=
  fun _ _ h ↦ h.1
private lemma multipartiteDeletedSubgraph_edgeSet_union {m : ℕ} (s : Fin m → ℕ) (t : ℕ)
    {w₁ w₂ : Fin (t + 2)} (hne : w₁ ≠ w₂) :
    (multipartiteDeletedSubgraph s t w₁).edgeSet ∪ (multipartiteDeletedSubgraph s t w₂).edgeSet =
      (completeMultipartiteGraphFin (Fin.snoc s (t + 2))).edgeSet := by
  refine Set.Subset.antisymm (Set.union_subset
    (edgeSet_mono (multipartiteDeletedSubgraph_le s t w₁))
    (edgeSet_mono (multipartiteDeletedSubgraph_le s t w₂))) fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, completeMultipartiteGraphFin_adj] at he
  rw [Set.mem_union, mem_edgeSet, mem_edgeSet]
  by_cases h1 : ¬ (u.1 = Fin.last m ∧ u.2.val = w₁.val) ∧ ¬ (v.1 = Fin.last m ∧ v.2.val = w₁.val)
  · exact Or.inl ⟨he, h1.1, h1.2⟩
  · refine Or.inr ⟨he, fun ⟨hu1, hu2⟩ ↦ h1 ⟨fun ⟨_, h⟩ ↦ hne (Fin.ext (h.symm.trans hu2)),
      fun ⟨hv1, _⟩ ↦ he (hu1.trans hv1.symm)⟩, fun ⟨hv1, hv2⟩ ↦ h1
      ⟨fun ⟨hu1, _⟩ ↦ he (hu1.trans hv1.symm), fun ⟨_, h⟩ ↦ hne (Fin.ext (h.symm.trans hv2))⟩⟩
private noncomputable def avoidTwoEmb {t : ℕ} (w₁ w₂ : Fin (t + 2)) : Fin t ↪ Fin (t + 2) :=
  if h : ∃ u : Fin (t + 1), w₁.succAbove u = w₂ then
    (Classical.choose h).succAboveEmb.trans w₁.succAboveEmb
  else Fin.castSuccEmb.trans w₁.succAboveEmb
private lemma avoidTwoEmb_ne {t : ℕ} (w₁ w₂ : Fin (t + 2)) (x : Fin t) :
    avoidTwoEmb w₁ w₂ x ≠ w₁ ∧ avoidTwoEmb w₁ w₂ x ≠ w₂ := by
  dsimp only [avoidTwoEmb]; split_ifs with h
  · exact ⟨Fin.succAbove_ne w₁ _, fun hEq ↦ Fin.succAbove_ne (Classical.choose h) x
      (w₁.succAboveEmb.injective (hEq.trans (Classical.choose_spec h).symm))⟩
  · exact ⟨Fin.succAbove_ne w₁ _, fun hEq ↦ h ⟨x.castSucc, hEq⟩⟩
private lemma isContained_multipartiteDeletedSubgraph_inf {m : ℕ} (s : Fin m → ℕ) (t : ℕ)
    (w₁ w₂ : Fin (t + 2)) : completeMultipartiteGraphFin (Fin.snoc s t) ⊑
      multipartiteDeletedSubgraph s t w₁ ⊓ multipartiteDeletedSubgraph s t w₂ := by
  let pH : Fin (m + 1) → ℕ := Fin.snoc s t; let pG : Fin (m + 1) → ℕ := Fin.snoc s (t + 2)
  let emb : ∀ i : Fin (m + 1), Fin (pH i) ↪ Fin (pG i) := Fin.lastCases
    ((Fin.castOrderIso (Fin.snoc_last (α := fun _ ↦ ℕ) t s)).toEquiv.toEmbedding.trans
      ((avoidTwoEmb w₁ w₂).trans (Fin.castOrderIso
        (Fin.snoc_last (α := fun _ ↦ ℕ) (t + 2) s).symm).toEquiv.toEmbedding))
    (fun j ↦ (Fin.castOrderIso ((Fin.snoc_castSucc (α := fun _ ↦ ℕ) t s j).trans
      (Fin.snoc_castSucc (α := fun _ ↦ ℕ) (t + 2) s j).symm)).toEquiv.toEmbedding)
  let f : (Σ i, Fin (pH i)) → (Σ i, Fin (pG i)) := fun u ↦ ⟨u.1, emb u.1 u.2⟩
  have hf_inj : Function.Injective f := fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h ↦ by
    have hi : i₁ = i₂ := congrArg Sigma.fst h; subst hi
    exact Sigma.ext rfl (heq_of_eq ((emb i₁).injective (eq_of_heq (Sigma.mk.inj h).2)))
  have hf_not_w : ∀ (u : Σ i, Fin (pH i)) (w : Fin (t + 2)), (w = w₁ ∨ w = w₂) →
      ¬ ((f u).1 = Fin.last m ∧ (f u).2.val = w.val) := by
    rintro ⟨i, x⟩ w hw ⟨hi, hval⟩; dsimp only [f] at hi hval; subst hi
    simp only [emb, Fin.lastCases_last, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      OrderIso.coe_toEquiv, Fin.castOrderIso_apply, Fin.val_cast] at hval
    have hne := avoidTwoEmb_ne w₁ w₂ (x.cast (Fin.snoc_last (α := fun _ ↦ ℕ) t s))
    exact hw.elim (fun h ↦ hne.1 (Fin.ext (h ▸ hval))) (fun h ↦ hne.2 (Fin.ext (h ▸ hval)))
  refine ⟨⟨⟨f, fun {u v} hadj ↦ ?_⟩, hf_inj⟩⟩; rw [completeMultipartiteGraphFin_adj] at hadj
  exact ⟨⟨hadj, hf_not_w u w₁ (Or.inl rfl), hf_not_w v w₁ (Or.inl rfl)⟩,
    ⟨hadj, hf_not_w u w₂ (Or.inr rfl), hf_not_w v w₂ (Or.inr rfl)⟩⟩
private lemma card_edgeFinset_sub_multipartiteDeletedSubgraph {m : ℕ} (s : Fin m → ℕ) (t : ℕ)
    (w : Fin (t + 2)) : #(completeMultipartiteGraphFin (Fin.snoc s (t + 2))).edgeFinset -
      #(multipartiteDeletedSubgraph s t w).edgeFinset = ∑ i, s i := by
  let pG : Fin (m + 1) → ℕ := Fin.snoc s (t + 2)
  let G := completeMultipartiteGraphFin pG; let G_w := multipartiteDeletedSubgraph s t w
  let w₀ : Σ i, Fin (pG i) := ⟨Fin.last m, w.cast (Fin.snoc_last (α := fun _ ↦ ℕ) (t + 2) s).symm⟩
  have hw₀_iff : ∀ u : Σ i, Fin (pG i), (u.1 = Fin.last m ∧ u.2.val = w.val) ↔ u = w₀ := fun u ↦
    ⟨by rcases u with ⟨i, x⟩; rintro ⟨rfl, hx⟩
        exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr (by simpa [w₀] using hx)),
     by rintro rfl; simp [w₀]⟩
  have hsdiff : #G.edgeFinset - #G_w.edgeFinset = #(G.edgeFinset \ G_w.edgeFinset) := by
    rw [card_sdiff, inter_eq_left.mpr (edgeFinset_mono (multipartiteDeletedSubgraph_le s t w))]
  have hbij : #(G.neighborFinset w₀) = #(G.edgeFinset \ G_w.edgeFinset) := by
    refine Finset.card_bij (fun v _ ↦ s(w₀, v)) ?_ ?_ ?_
    · intro v hv; have hadj := (mem_neighborFinset G w₀ v).mp hv
      exact Finset.mem_sdiff.mpr
        ⟨mem_edgeFinset.mpr hadj, fun hGw ↦ (mem_edgeFinset.mp hGw).2.1 ((hw₀_iff w₀).mpr rfl)⟩
    · intro v₁ hv₁ v₂ _ hEq; have hne : w₀ ≠ v₁ := ((mem_neighborFinset G w₀ v₁).mp hv₁).ne
      exact (Sym2.eq_iff.mp hEq).elim And.right fun h ↦ False.elim (hne h.2.symm)
    · intro e he; obtain ⟨heG, heGw⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset] at heG heGw
      have hnot : u = w₀ ∨ v = w₀ := by
        by_contra! h; exact heGw ⟨heG, mt (hw₀_iff u).mp h.1, mt (hw₀_iff v).mp h.2⟩
      exact hnot.elim (fun h ↦ ⟨v, (mem_neighborFinset G w₀ v).mpr (h ▸ heG), h ▸ rfl⟩)
        fun h ↦ ⟨u, (mem_neighborFinset G w₀ u).mpr (h ▸ heG.symm), h ▸ Sym2.eq_swap⟩
  have hdeg : G.degree w₀ = ∑ i, s i := by
    rw [degree_completeMultipartiteGraphFin, Fin.sum_univ_castSucc]
    simp [pG, w₀, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsdiff, ← hbij, card_neighborFinset_eq_degree, hdeg]
/-- For `k ≥ 2`, positive `s`, and `t ≥ 2 ^ (∑ i, s i)`, the host density on
`K_{s_1, ..., s_{k-1}, t + 2}` strictly exceeds the trivial baseline density of
`K_{s_1, ..., s_{k-1}, t}`. -/
theorem completeMultipartite_bound_gt_trivial {k : ℕ} (hk : 2 ≤ k) (s : Fin (k - 1) → ℕ)
    (hs : ∀ i, 0 < s i) {t : ℕ} (ht : 2 ^ (∑ i, s i) ≤ t) (n : ℕ) :
    let H := completeMultipartiteGraphFin (Fin.snoc s t)
    let G := completeMultipartiteGraphFin (Fin.snoc s (t + 2))
    ((t + 2 : ℝ) * ((2 : ℝ) ^ (∑ i, s i) - 1) + 1) / (2 : ℝ) ^ #G.edgeFinset *
        (2 : ℝ) ^ n.choose 2 > 1 / (2 : ℝ) ^ #H.edgeFinset * (2 : ℝ) ^ n.choose 2 := by
  intro H G; set m : ℕ := ∑ i, s i; let i₀ : Fin (k - 1) := ⟨0, by omega⟩
  have hm_pos : 1 ≤ m :=
    le_trans (hs i₀) (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀))
  have h2m_gt : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have ht_real : (2 : ℝ) ^ m ≤ (t : ℝ) := by exact_mod_cast ht
  have hedge : #G.edgeFinset = #H.edgeFinset + 2 * m := by
    rw [card_edgeFinset_completeMultipartiteGraphFin_snoc s (t + 2),
      card_edgeFinset_completeMultipartiteGraphFin_snoc s t]
    change #(completeMultipartiteGraphFin s).edgeFinset + m * (t + 2) =
      #(completeMultipartiteGraphFin s).edgeFinset + m * t + 2 * m; ring
  have hnum : (2 : ℝ) ^ (2 * m) < ((t + 2 : ℝ) * ((2 : ℝ) ^ m - 1) + 1) := by
    have hpow2 : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by rw [pow_mul', sq]
    nlinarith
  have h1 : 1 / (2 : ℝ) ^ #H.edgeFinset = (2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ #G.edgeFinset := by
    rw [hedge, pow_add, div_mul_eq_div_div_swap, div_self (by positivity)]
  exact h1 ▸ mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hnum (by positivity)) (by positivity)
/-- For `k ≥ 2`, positive `s`, `t ≥ 2 ^ (∑ i, s i)`, and `n ≥ (∑ i, s i) + t + 2`, there exists a
`K_{s_1, ..., s_{k-1}, t}`-intersecting family on `Fin n` strictly beating the trivial bound. -/
theorem exists_completeMultipartite_intersecting_lower_bound {k : ℕ} (hk : 2 ≤ k)
    (s : Fin (k - 1) → ℕ) (hs : ∀ i, 0 < s i) {t : ℕ} (ht : 2 ^ (∑ i, s i) ≤ t)
    {n : ℕ} (hn : (∑ i, s i) + t + 2 ≤ n) :
    let H := completeMultipartiteGraphFin (Fin.snoc s t)
    let G := completeMultipartiteGraphFin (Fin.snoc s (t + 2))
    ∃ ℱ : Finset (SimpleGraph (Fin n)), H.IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ ((t + 2 : ℝ) * ((2 : ℝ) ^ (∑ i, s i) - 1) + 1) / (2 : ℝ) ^ #G.edgeFinset *
        (2 : ℝ) ^ n.choose 2 ∧
      ((t + 2 : ℝ) * ((2 : ℝ) ^ (∑ i, s i) - 1) + 1) / (2 : ℝ) ^ #G.edgeFinset *
        (2 : ℝ) ^ n.choose 2 > 1 / (2 : ℝ) ^ #H.edgeFinset * (2 : ℝ) ^ n.choose 2 := by
  intro H G; set m : ℕ := ∑ i, s i; let pG : Fin (k - 1 + 1) → ℕ := Fin.snoc s (t + 2)
  have hU_card : Fintype.card (Σ i : Fin (k - 1 + 1), Fin (pG i)) ≤ n := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin, pG]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simpa only [Fin.snoc_castSucc, add_assoc] using hn
  obtain ⟨ℱ, hℱ_int, hℱ_card⟩ := exists_isSubgraphIntersecting_of_disjoint_compl H G
    (N := t + 2) (by omega) (multipartiteDeletedSubgraph s t)
    (multipartiteDeletedSubgraph_le s t) (isContained_multipartiteDeletedSubgraph_inf s t)
    (fun _ _ hne ↦ multipartiteDeletedSubgraph_edgeSet_union s t hne) hU_card
  refine ⟨ℱ, hℱ_int, ?_, completeMultipartite_bound_gt_trivial hk s hs ht n⟩
  have hsum_nat : 1 + ∑ w : Fin (t + 2),
      (2 ^ (#G.edgeFinset - #(multipartiteDeletedSubgraph s t w).edgeFinset) - 1) =
        (t + 2) * (2 ^ m - 1) + 1 := by
    dsimp only [G]; simp_rw [card_edgeFinset_sub_multipartiteDeletedSubgraph]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_comm]
  have hedge_le : #G.edgeFinset ≤ n.choose 2 :=
    card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_choose 2 hU_card)
  have hcast_num : (((t + 2) * (2 ^ m - 1) + 1 : ℕ) : ℝ) =
      (t + 2 : ℝ) * ((2 : ℝ) ^ m - 1) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add,
      Nat.cast_sub (Nat.one_le_pow m 2 (by decide))]; norm_num
  have hpow_split : (2 : ℝ) ^ (n.choose 2 - #G.edgeFinset) * (2 : ℝ) ^ #G.edgeFinset =
      (2 : ℝ) ^ n.choose 2 := by rw [← pow_add, Nat.sub_add_cancel hedge_le]
  rw [hsum_nat] at hℱ_card
  refine le_of_eq ?_; symm
  rw [hℱ_card, Nat.cast_mul, hcast_num, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div,
    eq_div_iff (by positivity), mul_assoc, hpow_split]

end MultipartiteConstruction

/-! ### 3. Complete Bipartite Specialization -/
section BipartiteSpecialization

/-- Scoped decidable-adjacency instance for `completeBipartiteGraph V W`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w ↦ inferInstanceAs <| Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft)
/-- Canonical graph isomorphism `completeMultipartiteGraphFin ![s, t] ≃g K_{s, t}`. -/
def completeMultipartiteTwoIsoBipartite (s t : ℕ) :
    completeMultipartiteGraphFin ![s, t] ≃g completeBipartiteGraph (Fin s) (Fin t) where
  toFun | ⟨⟨0, _⟩, x⟩ => Sum.inl x | ⟨⟨1, _⟩, y⟩ => Sum.inr y | ⟨⟨_ + 2, h⟩, _⟩ => (by omega)
  invFun | Sum.inl x => ⟨0, x⟩ | Sum.inr y => ⟨1, y⟩
  left_inv := by rintro ⟨⟨_ | _ | k, hk⟩, x⟩ <;> first | rfl | omega
  right_inv := by rintro (x | y) <;> rfl
  map_rel_iff' := by
    rintro ⟨⟨_ | _ | k₁, hk₁⟩, x⟩ ⟨⟨_ | _ | k₂, hk₂⟩, y⟩ <;>
      first | omega | simp [Sum.isLeft, Sum.isRight]
/-- Evaluation of `completeMultipartiteTwoIsoBipartite` on part `0`. -/
@[simp] theorem completeMultipartiteTwoIsoBipartite_zero (s t : ℕ) (x : Fin s) :
    completeMultipartiteTwoIsoBipartite s t ⟨0, x⟩ = Sum.inl x := by rfl
/-- Evaluation of `completeMultipartiteTwoIsoBipartite` on part `1`. -/
@[simp] theorem completeMultipartiteTwoIsoBipartite_one (s t : ℕ) (y : Fin t) :
    completeMultipartiteTwoIsoBipartite s t ⟨1, y⟩ = Sum.inr y := by rfl
/-- Evaluation of `(completeMultipartiteTwoIsoBipartite s t).symm` on `Sum.inl`. -/
@[simp] theorem completeMultipartiteTwoIsoBipartite_symm_inl (s t : ℕ) (x : Fin s) :
    (completeMultipartiteTwoIsoBipartite s t).symm (Sum.inl x) = ⟨0, x⟩ := by rfl
/-- Evaluation of `(completeMultipartiteTwoIsoBipartite s t).symm` on `Sum.inr`. -/
@[simp] theorem completeMultipartiteTwoIsoBipartite_symm_inr (s t : ℕ) (y : Fin t) :
    (completeMultipartiteTwoIsoBipartite s t).symm (Sum.inr y) = ⟨1, y⟩ := by rfl
private lemma card_edgeFinset_snoc_singleton (s t : ℕ) :
    #(completeMultipartiteGraphFin (Fin.snoc ![s] t)).edgeFinset = s * t := by
  have h2 := two_mul_card_edgeFinset_completeMultipartiteGraphFin ![s]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, tsub_self] at h2
  rw [card_edgeFinset_completeMultipartiteGraphFin_snoc, show #_ = 0 by omega]; simp
/-- The complete bipartite graph `completeBipartiteGraph (Fin s) (Fin t)` has `s * t` edges. -/
theorem card_edgeFinset_completeBipartiteGraph_fin (s t : ℕ) :
    #(completeBipartiteGraph (Fin s) (Fin t)).edgeFinset = s * t := by
  have hiso : #(completeMultipartiteGraphFin ![s, t]).edgeFinset =
      #(completeBipartiteGraph (Fin s) (Fin t)).edgeFinset := by
    simpa [SimpleGraph.edgeFinset] using
      Fintype.card_congr (completeMultipartiteTwoIsoBipartite s t).mapEdgeSet
  have hsnoc : (Fin.snoc ![s] t : Fin 2 → ℕ) = ![s, t] := by ext i; fin_cases i <;> rfl
  rw [← hiso, ← hsnoc, card_edgeFinset_snoc_singleton]
/-- For `s > 0`, `t ≥ 2 ^ s`, and `n ≥ s + t + 2`, there exists a `K_{s, t}`-intersecting family
on `Fin n` strictly improving upon `(1 / 2 ^ (s * t)) * 2 ^ n.choose 2`. -/
theorem exists_completeBipartite_intersecting_lower_bound {s t n : ℕ} (hs : 0 < s)
    (ht : 2 ^ s ≤ t) (hn : s + t + 2 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin s) (Fin t)).IsSubgraphIntersecting
        (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ ((t + 2 : ℝ) * ((2 : ℝ) ^ s - 1) + 1) / (2 : ℝ) ^ (s * (t + 2)) *
        (2 : ℝ) ^ n.choose 2 ∧
      ((t + 2 : ℝ) * ((2 : ℝ) ^ s - 1) + 1) / (2 : ℝ) ^ (s * (t + 2)) *
        (2 : ℝ) ^ n.choose 2 > 1 / (2 : ℝ) ^ (s * t) * (2 : ℝ) ^ n.choose 2 := by
  have hs_vec : ∀ i : Fin (2 - 1), 0 < (![s] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; exact hs
  have hsum_s : ∑ i : Fin (2 - 1), (![s] : Fin 1 → ℕ) i = s := by simp
  obtain ⟨ℱ, hℱ_int, hℱ_ge, hℱ_gt⟩ := exists_completeMultipartite_intersecting_lower_bound
    (k := 2) (by decide) ![s] hs_vec (by simpa [hsum_s] using ht) (by simpa [hsum_s] using hn)
  have hsnoc_t : (Fin.snoc ![s] t : Fin 2 → ℕ) = ![s, t] := by ext i; fin_cases i <;> rfl
  change (completeMultipartiteGraphFin (Fin.snoc ![s] t)).IsSubgraphIntersecting _ at hℱ_int
  rw [hsnoc_t] at hℱ_int; rw [hsum_s, card_edgeFinset_snoc_singleton] at hℱ_ge
  rw [hsum_s, card_edgeFinset_snoc_singleton, card_edgeFinset_snoc_singleton] at hℱ_gt
  exact ⟨ℱ, (completeMultipartiteTwoIsoBipartite s t).isSubgraphIntersecting_iff.mp hℱ_int,
    hℱ_ge, hℱ_gt⟩

end BipartiteSpecialization

/-! ### 4. Explicit Dyadic Bipartite Bounds (`K_{s, 2^s}`) -/
section DyadicBipartiteBounds

private abbrev GraphSet (n : ℕ) := Set (SimpleGraph (Fin n))
private lemma exists_completeBipartite_dyadic_aux {s t eG num triv n : ℕ} (hs : 0 < s)
    (ht : 2 ^ s = t) (heG : s * (t + 2) = eG) (hnum : (t + 2) * (2 ^ s - 1) + 1 = num)
    (htriv : 2 ^ (2 * s) = triv) (hn : s + t + 2 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin s) (Fin t)).IsSubgraphIntersecting (ℱ : GraphSet n) ∧
      (#ℱ : ℝ) ≥ (num / 2 ^ eG : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (num / 2 ^ eG : ℝ) * (2 : ℝ) ^ n.choose 2 > (triv / 2 ^ eG : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (triv / 2 ^ eG : ℝ) = 1 / (2 : ℝ) ^ #(completeBipartiteGraph (Fin s) (Fin t)).edgeFinset := by
  obtain ⟨ℱ, hℱ_int, hℱ_ge, hℱ_gt⟩ :=
    exists_completeBipartite_intersecting_lower_bound hs ht.le hn
  have hnum_real : ((t + 2 : ℝ) * ((2 : ℝ) ^ s - 1) + 1) = (num : ℝ) := by
    have hcast : (((t + 2) * (2 ^ s - 1) + 1 : ℕ) : ℝ) = (num : ℝ) := by exact_mod_cast hnum
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add,
      Nat.cast_sub (Nat.one_le_pow s 2 (by decide))] at hcast; simpa using hcast
  have htriv_eq : (triv : ℝ) / (2 : ℝ) ^ eG = 1 / (2 : ℝ) ^ (s * t) := by
    have heG' : eG = s * t + 2 * s := by rw [← heG]; ring
    have htriv_real : (triv : ℝ) = (2 : ℝ) ^ (2 * s) := by exact_mod_cast htriv.symm
    rw [heG', pow_add, htriv_real, div_mul_eq_div_div_swap, div_self (by positivity)]
  rw [hnum_real, heG] at hℱ_ge hℱ_gt; rw [← htriv_eq] at hℱ_gt
  exact ⟨ℱ, hℱ_int, hℱ_ge, hℱ_gt, by rw [card_edgeFinset_completeBipartiteGraph_fin, htriv_eq]⟩
/-- Lower bound `(19 / 2 ^ 12) * 2 ^ n.choose 2 > (16 / 2 ^ 12) * 2 ^ n.choose 2` for `K_{2, 4}`. -/
theorem exists_completeBipartite_two_four {n : ℕ} (hn : 8 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin 2) (Fin 4)).IsSubgraphIntersecting
        (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ (19 / 2 ^ 12 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (19 / 2 ^ 12 : ℝ) * (2 : ℝ) ^ n.choose 2 > (16 / 2 ^ 12 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (16 / 2 ^ 12 : ℝ) = 1 / (2 : ℝ) ^ #(completeBipartiteGraph (Fin 2) (Fin 4)).edgeFinset := by
  simpa only [Nat.cast_ofNat] using exists_completeBipartite_dyadic_aux (s := 2) (t := 4)
    (eG := 12) (num := 19) (triv := 16) (by decide) (by decide) (by decide) (by decide) (by decide)
    hn
/-- Lower bound `(71 / 2 ^ 30) * 2 ^ n.choose 2 > (64 / 2 ^ 30) * 2 ^ n.choose 2` for `K_{3, 8}`. -/
theorem exists_completeBipartite_three_eight {n : ℕ} (hn : 13 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin 3) (Fin 8)).IsSubgraphIntersecting
        (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ (71 / 2 ^ 30 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (71 / 2 ^ 30 : ℝ) * (2 : ℝ) ^ n.choose 2 > (64 / 2 ^ 30 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (64 / 2 ^ 30 : ℝ) = 1 / (2 : ℝ) ^ #(completeBipartiteGraph (Fin 3) (Fin 8)).edgeFinset := by
  simpa only [Nat.cast_ofNat] using exists_completeBipartite_dyadic_aux (s := 3) (t := 8)
    (eG := 30) (num := 71) (triv := 64) (by decide) (by decide) (by decide) (by decide) (by decide)
    hn
/-- Lower bound `(271 / 2 ^ 72) * 2 ^ n.choose 2 > (256 / 2 ^ 72) * 2 ^ n.choose 2` for `K_{4, 16}`.
-/
theorem exists_completeBipartite_four_sixteen {n : ℕ} (hn : 22 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin 4) (Fin 16)).IsSubgraphIntersecting
        (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ (271 / 2 ^ 72 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (271 / 2 ^ 72 : ℝ) * (2 : ℝ) ^ n.choose 2 > (256 / 2 ^ 72 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (256 / 2 ^ 72 : ℝ) = 1 / (2 : ℝ) ^ #(completeBipartiteGraph (Fin 4) (Fin 16)).edgeFinset := by
  simpa only [Nat.cast_ofNat] using exists_completeBipartite_dyadic_aux (s := 4) (t := 16)
    (eG := 72) (num := 271) (triv := 256) (by decide) (by decide) (by decide) (by decide)
    (by decide) hn
/-- Lower bound `(1055 / 2 ^ 170) * 2 ^ n.choose 2 > (1024 / 2 ^ 170) * 2 ^ n.choose 2` for
`K_{5, 32}`. -/
theorem exists_completeBipartite_five_thirtyTwo {n : ℕ} (hn : 39 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin 5) (Fin 32)).IsSubgraphIntersecting
        (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ (1055 / 2 ^ 170 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (1055 / 2 ^ 170 : ℝ) * (2 : ℝ) ^ n.choose 2 >
        (1024 / 2 ^ 170 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (1024 / 2 ^ 170 : ℝ) =
        1 / (2 : ℝ) ^ #(completeBipartiteGraph (Fin 5) (Fin 32)).edgeFinset := by
  simpa only [Nat.cast_ofNat] using exists_completeBipartite_dyadic_aux (s := 5) (t := 32)
    (eG := 170) (num := 1055) (triv := 1024) (by decide) (by decide) (by decide) (by decide)
    (by decide) hn

end DyadicBipartiteBounds

/-! ### 5. Explicit Multipartite Bounds and `K_{1, 1, 4}` Sharp Analysis -/
section ExplicitMultipartiteBounds

private lemma card_edgeFinset_completeMultipartite_three (a b c : ℕ) :
    #(completeMultipartiteGraphFin ![a, b, c]).edgeFinset = a * b + a * c + b * c := by
  have h := two_mul_card_edgeFinset_completeMultipartiteGraphFin ![a, b, c]
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  change 2 * #_ = (a + b + c) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) at h
  have hid : (a + b + c) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) + 2 * (a * b + a * c + b * c) := by ring
  omega
private lemma card_edgeFinset_completeMultipartite_four (a b c d : ℕ) :
    #(completeMultipartiteGraphFin ![a, b, c, d]).edgeFinset =
      a * b + a * c + a * d + b * c + b * d + c * d := by
  have h := two_mul_card_edgeFinset_completeMultipartiteGraphFin ![a, b, c, d]
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h
  change 2 * #_ = (a + b + c + d) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) at h
  have hid : (a + b + c + d) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) +
      2 * (a * b + a * c + a * d + b * c + b * d + c * d) := by ring
  omega
/-- The complete tripartite graph `K_{1, 1, 4}` has `9` edges (`1 * 1 + 1 * 4 + 1 * 4 = 9`). -/
theorem card_edgeFinset_completeMultipartite_one_one_four :
    #(completeMultipartiteGraphFin ![1, 1, 4]).edgeFinset = 9 := by
  rw [card_edgeFinset_completeMultipartite_three]
/-- The complete tripartite host graph `K_{1, 1, 6}` has `13` edges (`1 * 1 + 1 * 6 + 1 * 6`). -/
theorem card_edgeFinset_completeMultipartite_one_one_six :
    #(completeMultipartiteGraphFin ![1, 1, 6]).edgeFinset = 13 := by
  rw [card_edgeFinset_completeMultipartite_three]
private lemma exists_completeMultipartite_dyadic_aux {k : ℕ} (hk : 2 ≤ k)
    (s : Fin (k - 1) → ℕ) (hs : ∀ i, 0 < s i) {m t eH eG num triv n : ℕ}
    (pH pG : Fin (k - 1 + 1) → ℕ) (hpH : Fin.snoc s t = pH) (hpG : Fin.snoc s (t + 2) = pG)
    (hm : ∑ i, s i = m) (ht : 2 ^ m = t)
    (heH : #(completeMultipartiteGraphFin pH).edgeFinset = eH)
    (heG : #(completeMultipartiteGraphFin pG).edgeFinset = eG)
    (he_diff : eG = eH + 2 * m) (hnum : (t + 2) * (2 ^ m - 1) + 1 = num)
    (htriv : 2 ^ (2 * m) = triv) (hn : m + t + 2 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeMultipartiteGraphFin pH).IsSubgraphIntersecting (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ (num / 2 ^ eG : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (num / 2 ^ eG : ℝ) * (2 : ℝ) ^ n.choose 2 > (triv / 2 ^ eG : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (triv / 2 ^ eG : ℝ) = 1 / (2 : ℝ) ^ #(completeMultipartiteGraphFin pH).edgeFinset := by
  obtain ⟨ℱ, hℱ_int, hℱ_ge, hℱ_gt⟩ := exists_completeMultipartite_intersecting_lower_bound hk s hs
    (t := t) (by simpa [hm] using ht.le) (n := n) (by simpa [hm] using hn)
  have hnum_real : ((t + 2 : ℝ) * ((2 : ℝ) ^ m - 1) + 1) = (num : ℝ) := by
    have hcast : (((t + 2) * (2 ^ m - 1) + 1 : ℕ) : ℝ) = (num : ℝ) := by exact_mod_cast hnum
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add,
      Nat.cast_sub (Nat.one_le_pow m 2 (by decide))] at hcast; simpa using hcast
  have htriv_eq : (triv : ℝ) / (2 : ℝ) ^ eG = 1 / (2 : ℝ) ^ eH := by
    have htriv_real : (triv : ℝ) = (2 : ℝ) ^ (2 * m) := by exact_mod_cast htriv.symm
    rw [he_diff, pow_add, htriv_real, div_mul_eq_div_div_swap, div_self (by positivity)]
  change (completeMultipartiteGraphFin (Fin.snoc s t)).IsSubgraphIntersecting _ at hℱ_int
  rw [hpH] at hℱ_int; rw [hm, hnum_real, hpG, heG] at hℱ_ge hℱ_gt
  rw [hpH, heH, ← htriv_eq] at hℱ_gt
  exact ⟨ℱ, hℱ_int, hℱ_ge, hℱ_gt, by rw [heH, htriv_eq]⟩
/-- Lower bound `(19 / 2 ^ 13) * 2 ^ n.choose 2 > (16 / 2 ^ 13) * 2 ^ n.choose 2` for
`K_{1, 1, 4}` (`n ≥ 8`). -/
theorem exists_completeMultipartite_one_one_four {n : ℕ} (hn : 8 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeMultipartiteGraphFin ![1, 1, 4]).IsSubgraphIntersecting
        (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ (19 / 2 ^ 13 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (19 / 2 ^ 13 : ℝ) * (2 : ℝ) ^ n.choose 2 > (16 / 2 ^ 13 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (16 / 2 ^ 13 : ℝ) = 1 / (2 : ℝ) ^ #(completeMultipartiteGraphFin ![1, 1, 4]).edgeFinset := by
  simpa only [Nat.cast_ofNat] using exists_completeMultipartite_dyadic_aux (k := 3) (by decide)
    ![1, 1] (fun i ↦ by fin_cases i <;> decide) (m := 2) (t := 4) (eH := 9) (eG := 13)
    (num := 19) (triv := 16) ![1, 1, 4] ![1, 1, 6] (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by decide) (by decide)
    card_edgeFinset_completeMultipartite_one_one_four
    card_edgeFinset_completeMultipartite_one_one_six (by decide) (by decide) (by decide) hn
/-- Lower bound `(71 / 2 ^ 32) * 2 ^ n.choose 2 > (64 / 2 ^ 32) * 2 ^ n.choose 2` for
`K_{1, 2, 8}`. -/
theorem exists_completeMultipartite_one_two_eight {n : ℕ} (hn : 13 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeMultipartiteGraphFin ![1, 2, 8]).IsSubgraphIntersecting
        (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ (71 / 2 ^ 32 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (71 / 2 ^ 32 : ℝ) * (2 : ℝ) ^ n.choose 2 > (64 / 2 ^ 32 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (64 / 2 ^ 32 : ℝ) = 1 / (2 : ℝ) ^ #(completeMultipartiteGraphFin ![1, 2, 8]).edgeFinset := by
  simpa only [Nat.cast_ofNat] using exists_completeMultipartite_dyadic_aux (k := 3) (by decide)
    ![1, 2] (fun i ↦ by fin_cases i <;> decide) (m := 3) (t := 8) (eH := 26) (eG := 32)
    (num := 71) (triv := 64) ![1, 2, 8] ![1, 2, 10] (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by decide) (by decide)
    (card_edgeFinset_completeMultipartite_three 1 2 8)
    (card_edgeFinset_completeMultipartite_three 1 2 10) (by decide) (by decide) (by decide) hn
/-- Lower bound `(271 / 2 ^ 76) * 2 ^ n.choose 2 > (256 / 2 ^ 76) * 2 ^ n.choose 2` for
`K_{2, 2, 16}`. -/
theorem exists_completeMultipartite_two_two_sixteen {n : ℕ} (hn : 22 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeMultipartiteGraphFin ![2, 2, 16]).IsSubgraphIntersecting
        (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ (271 / 2 ^ 76 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (271 / 2 ^ 76 : ℝ) * (2 : ℝ) ^ n.choose 2 > (256 / 2 ^ 76 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (256 / 2 ^ 76 : ℝ) =
        1 / (2 : ℝ) ^ #(completeMultipartiteGraphFin ![2, 2, 16]).edgeFinset := by
  simpa only [Nat.cast_ofNat] using exists_completeMultipartite_dyadic_aux (k := 3) (by decide)
    ![2, 2] (fun i ↦ by fin_cases i <;> decide) (m := 4) (t := 16) (eH := 68) (eG := 76)
    (num := 271) (triv := 256) ![2, 2, 16] ![2, 2, 18] (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by decide) (by decide)
    (card_edgeFinset_completeMultipartite_three 2 2 16)
    (card_edgeFinset_completeMultipartite_three 2 2 18) (by decide) (by decide) (by decide) hn
/-- Lower bound `(71 / 2 ^ 33) * 2 ^ n.choose 2 > (64 / 2 ^ 33) * 2 ^ n.choose 2` for
`K_{1, 1, 1, 8}`. -/
theorem exists_completeMultipartite_one_one_one_eight {n : ℕ} (hn : 13 ≤ n) :
    ∃ ℱ : Finset (SimpleGraph (Fin n)),
      (completeMultipartiteGraphFin ![1, 1, 1, 8]).IsSubgraphIntersecting
        (ℱ : Set (SimpleGraph (Fin n))) ∧
      (#ℱ : ℝ) ≥ (71 / 2 ^ 33 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (71 / 2 ^ 33 : ℝ) * (2 : ℝ) ^ n.choose 2 > (64 / 2 ^ 33 : ℝ) * (2 : ℝ) ^ n.choose 2 ∧
      (64 / 2 ^ 33 : ℝ) =
        1 / (2 : ℝ) ^ #(completeMultipartiteGraphFin ![1, 1, 1, 8]).edgeFinset := by
  simpa only [Nat.cast_ofNat] using exists_completeMultipartite_dyadic_aux (k := 4) (by decide)
    ![1, 1, 1] (fun i ↦ by fin_cases i <;> decide) (m := 3) (t := 8) (eH := 27) (eG := 33)
    (num := 71) (triv := 64) ![1, 1, 1, 8] ![1, 1, 1, 10] (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) (by decide) (by decide)
    (card_edgeFinset_completeMultipartite_four 1 1 1 8)
    (card_edgeFinset_completeMultipartite_four 1 1 1 10) (by decide) (by decide) (by decide) hn

end ExplicitMultipartiteBounds

end Papers.arxiv_2510_18064
