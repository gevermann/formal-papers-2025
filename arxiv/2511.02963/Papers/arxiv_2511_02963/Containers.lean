module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walner Mendonça, Meysam Miralaei,
   Guilherme O. Mota, "Graphs with asymmetric Ramsey properties", arXiv:2511.02963v1,
   https://arxiv.org/abs/2511.02963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_02963/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Density
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.HypergraphRegularity.MultiContainers
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Graph Container Lemma and Copy-Count Bridges

Graph Container Lemma and subgraph copy-count bridges proved under standard Lean axioms for
Section 2.1 of Walner Mendonça, Meysam Miralaei, and Guilherme O. Mota, *Graphs with asymmetric
Ramsey properties* (`arXiv:2511.02963v1`), derived unconditionally for every finite simple graph
`F` from `TauCeti.UniformHypergraph.bms_hypergraph_container`.

## Main declarations

- `ncard_induce_isContained_le_copyCount`, `ncard_induce_isContained_le_labelledCopyCount`,
  `card_cliqueFinset_le_labelledCopyCount_top`
- `exists_graph_containers`, `exists_graph_containers_copyCount`,
  `exists_graph_containers_induce_ncard`, `exists_graph_edgeFinset_containers`

## Source correspondence

`main.tex` (`\label{containers}`, lines 328–340).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02963

open SimpleGraph TauCeti
open scoped Finset SimpleGraph

/-- The number of `|W|`-element vertex subsets of `V` inducing a supergraph of `F` is at most the
unlabelled subgraph copy count `G.copyCount F`. -/
theorem ncard_induce_isContained_le_copyCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (F : SimpleGraph W) :
    {U : Finset V | #U = Fintype.card W ∧ F ⊑ G.induce (U : Set V)}.ncard ≤ G.copyCount F := by
  classical
  set S : Set (Finset V) := {U : Finset V | #U = Fintype.card W ∧ F ⊑ G.induce (U : Set V)}
  rw [← Nat.card_coe_set_eq, copyCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let toSub : ↥S → {G' : G.Subgraph // Nonempty (F ≃g G'.coe)} := fun ⟨U, _, hcont⟩ ↦
    let f : Copy F G := (Copy.induce G (U : Set V)).comp (Classical.choice hcont)
    ⟨f.toSubgraph, ⟨Copy.isoToSubgraph f⟩⟩
  refine Nat.card_le_card_of_injective toSub fun ⟨U₁, hc₁, h₁⟩ ⟨U₂, hc₂, h₂⟩ hEq ↦ ?_
  have hverts := congrArg (fun x ↦ x.1.verts) hEq
  have himg (U : Finset V) (hc : #U = Fintype.card W) (h : F ⊑ G.induce (U : Set V)) :
      ((Copy.induce G (U : Set V)).comp (Classical.choice h)).toSubgraph.verts = (U : Set V) := by
    set f' := (Copy.induce G (U : Set V)).comp (Classical.choice h)
    have hMU : Finset.univ.map f'.toEmbedding = U := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩; exact (Classical.choice h w).2)
      (by rw [Finset.card_map, Finset.card_univ, hc])
    ext x; rw [← hMU, Finset.mem_coe, Finset.mem_map, Subgraph.map_verts, Subgraph.verts_top,
      Set.image_univ, Set.mem_range]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_univ w, hw⟩, fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩
  dsimp only [toSub] at hverts; rw [himg U₁ hc₁ h₁, himg U₂ hc₂ h₂] at hverts
  exact Subtype.ext (Finset.coe_injective hverts)

/-- The number of `|W|`-element vertex subsets of `V` inducing a supergraph of `F` is at most the
labelled copy count `G.labelledCopyCount F`. -/
theorem ncard_induce_isContained_le_labelledCopyCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (F : SimpleGraph W) :
    {U : Finset V | #U = Fintype.card W ∧ F ⊑ G.induce (U : Set V)}.ncard ≤
      G.labelledCopyCount F :=
  (ncard_induce_isContained_le_copyCount G F).trans copyCount_le_labelledCopyCount

/-- The number of `m`-cliques `#(G.cliqueFinset m)` is at most the labelled clique copy count
`G.labelledCopyCount (⊤ : SimpleGraph (Fin m))`. -/
theorem card_cliqueFinset_le_labelledCopyCount_top {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    #(G.cliqueFinset m) ≤ G.labelledCopyCount (⊤ : SimpleGraph (Fin m)) := by
  have heq := G.labelledCopyCount_top (V := Fin m)
  rw [Fintype.card_fin] at heq
  exact heq ▸ Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)

private lemma pow_le_two_pow_mul_factorial_mul_choose {v n : ℕ} (hvn : 2 * v ≤ n) :
    (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * (v.factorial : ℝ) * (n.choose v : ℝ) := by
  have hnat : n ^ v ≤ 2 ^ v * (v.factorial * n.choose v) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc n ^ v = ∏ _i ∈ Finset.range v, n := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range v, (2 * (n - i)) :=
          Finset.prod_le_prod fun i hi ↦ by have := Finset.mem_range.mp hi; omega
      _ = 2 ^ v * ∏ i ∈ Finset.range v, (n - i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have : (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * ((v.factorial : ℝ) * (n.choose v : ℝ)) := by
    exact_mod_cast hnat
  linarith

private lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose n k).symm.trans_le (Nat.descFactorial_le_pow n k))

private lemma three_le_card_of_two_le_edges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h2 : 2 ≤ G.edgeSet.ncard) : 3 ≤ Fintype.card V := by
  classical
  have hch : G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := G.coe_edgeFinset ▸
    (Set.ncard_coe_finset _).trans_le (by simpa using G.card_edgeFinset_le_card_choose_two)
  by_contra! hlt
  have : (Fintype.card V).choose 2 ≤ 1 := by
    generalize Fintype.card V = k at hlt; interval_cases k <;> decide
  omega

private lemma fintype_embedding_of_card_le {α β : Type*} [Fintype α] [Fintype β]
    (h : Fintype.card α ≤ Fintype.card β) : Nonempty (α ↪ β) :=
  ⟨(Fintype.equivFin α).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin β).symm.toEmbedding)⟩

private lemma isContained_of_ncard_edgeSet_eq_zero {W : Type*} [Fintype W] {F : SimpleGraph W}
    (h0 : F.edgeSet.ncard = 0) {n : ℕ} (hn : Fintype.card W ≤ n) (G : SimpleGraph (Fin n)) :
    F ⊑ G := by
  have hempty : F.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
  let emb : W ↪ Fin n := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb hn)
  refine ⟨⟨⟨emb, fun {u v} hab ↦ False.elim ?_⟩, emb.injective⟩⟩
  have hmem : s(u, v) ∈ F.edgeSet := F.mem_edgeSet.mpr hab; rwa [hempty] at hmem

private lemma isContained_iff_induce_support {W : Type*} [Fintype W] (F : SimpleGraph W)
    {n : ℕ} (hn : Fintype.card W ≤ n) (G : SimpleGraph (Fin n)) :
    F ⊑ G ↔ F.induce F.support ⊑ G := by
  classical
  refine ⟨fun h ↦ (Copy.induce F F.support).isContained.trans h, fun ⟨f'⟩ ↦ ?_⟩
  let IW : Finset W := Finset.univ.filter (· ∉ F.support)
  let Used : Finset (Fin n) := Finset.univ.map f'.toEmbedding
  have hpart : Fintype.card F.support + #IW = Fintype.card W := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (p := (· ∈ F.support))
    rwa [Finset.card_univ, ← Fintype.card_subtype] at h
  obtain ⟨isoEmb⟩ := fintype_embedding_of_card_le (α := ↥IW) (β := ↥(Finset.univ \ Used)) (by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_map, Finset.card_univ]; omega)
  let φ : W → Fin n := fun w ↦ if hw : w ∈ F.support then f' ⟨w, hw⟩
    else (isoEmb ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩).1
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    by_cases hx : x ∈ F.support <;> by_cases hy : y ∈ F.support <;>
      simp only [φ, hx, hy, ↓reduceDIte] at hxy
    · exact congrArg Subtype.val (f'.injective hxy)
    · exact ((Finset.mem_sdiff.mp (isoEmb ⟨y, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hy⟩⟩).2).2
        (hxy ▸ Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)).elim
    · exact ((Finset.mem_sdiff.mp (isoEmb ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hx⟩⟩).2).2
        (hxy.symm ▸ Finset.mem_map.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩)).elim
    · exact congrArg Subtype.val (isoEmb.injective (Subtype.ext hxy))
  refine ⟨⟨⟨φ, fun {x y} hxy ↦ ?_⟩, hφ_inj⟩⟩
  have hxy' : (F.induce F.support).Adj ⟨x, ⟨y, hxy⟩⟩ ⟨y, ⟨x, hxy.symm⟩⟩ := hxy
  simp only [φ, show x ∈ F.support from ⟨y, hxy⟩, show y ∈ F.support from ⟨x, hxy.symm⟩,
    ↓reduceDIte]
  exact f'.toHom.map_adj hxy'

private lemma eq_bot_of_not_isContained_of_ncard_edgeSet_eq_one {W : Type*} [Fintype W]
    {F : SimpleGraph W} (h1 : F.edgeSet.ncard = 1) {n : ℕ} (hn : Fintype.card W ≤ n)
    {G : SimpleGraph (Fin n)} (hfree : ¬ (F ⊑ G)) : G = ⊥ := by
  classical
  obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp h1
  induction e₀ using Sym2.ind with | _ w₀ w₁ =>
  have hwne : w₀ ≠ w₁ := F.ne_of_adj (F.mem_edgeSet.mp (he₀ ▸ Set.mem_singleton _))
  ext u v; simp only [bot_adj, iff_false]; intro hadjG
  have huv : u ≠ v := G.ne_of_adj hadjG
  have hsupp : ∀ x : F.support, x.1 = w₀ ∨ x.1 = w₁ := fun ⟨x, y, hxy⟩ ↦ by
    have hm : s(x, y) ∈ ({s(w₀, w₁)} : Set (Sym2 W)) := he₀ ▸ F.mem_edgeSet.mpr hxy
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  let φ : F.support → Fin n := fun x ↦ if x.1 = w₀ then u else v
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ Subtype.ext <| by
    rcases hsupp x with hx | hx <;> rcases hsupp y with hy | hy
    · exact hx.trans hy.symm
    · simp only [φ, hx, hy, ↓reduceIte, hwne.symm] at hxy; exact (huv hxy).elim
    · simp only [φ, hx, hy, ↓reduceIte, hwne.symm] at hxy; exact (huv hxy.symm).elim
    · exact hx.trans hy.symm
  refine hfree ((isContained_iff_induce_support F hn G).mpr ⟨⟨⟨φ, fun {x y} hxy ↦ ?_⟩, hφ_inj⟩⟩)
  have hm : s(x.1, y.1) ∈ ({s(w₀, w₁)} : Set (Sym2 W)) := he₀ ▸ F.mem_edgeSet.mpr hxy
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    simp only [φ, hx, hy, ↓reduceIte, hwne.symm]
  exacts [hadjG, hadjG.symm]

private lemma ncard_edgeSet_eq_of_adj_iff {A B : Type*} [Finite A] [Finite B]
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (f : A ↪ B)
    (hiff : ∀ x y, G₁.Adj x y ↔ G₂.Adj (f x) (f y))
    (hsurj : ∀ u v, G₂.Adj u v → u ∈ Set.range f ∧ v ∈ Set.range f) :
    G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B; classical
  rw [← G₁.coe_edgeFinset, Set.ncard_coe_finset, ← G₂.coe_edgeFinset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun e _ ↦ Sym2.map f e) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective f.injective h) (fun e he ↦ ?_)
  · induction e using Sym2.ind with | _ x y =>
    rw [Sym2.map_mk, mem_edgeFinset, mem_edgeSet, ← hiff]; exact mem_edgeFinset.mp he
  · induction e using Sym2.ind with | _ u v =>
    have huv : G₂.Adj u v := mem_edgeFinset.mp he
    rcases hsurj u v huv with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    exact ⟨s(x, y), mem_edgeFinset.mpr ((hiff x y).mpr huv), rfl⟩

private lemma ncard_edgeSet_induce_support {W : Type*} [Finite W] (F : SimpleGraph W) :
    (F.induce F.support).edgeSet.ncard = F.edgeSet.ncard := by
  let _ := Fintype.ofFinite W; classical
  exact ncard_edgeSet_eq_of_adj_iff (Function.Embedding.subtype _) (fun _ _ ↦ Iff.rfl)
    fun u v huv ↦ ⟨⟨⟨u, v, huv⟩, rfl⟩, ⟨⟨v, u, huv.symm⟩, rfl⟩⟩

private lemma ncard_edgeSet_induce_filter_support {W : Type*} [Fintype W] (F : SimpleGraph W)
    [DecidablePred (· ∈ F.support)] [DecidableEq W] (S : Finset W) :
    (F.induce (S : Set W)).edgeSet.ncard =
      ((F.induce F.support).induce
        ((Finset.univ.filter fun u : F.support ↦ u.1 ∈ S : Finset F.support) :
          Set F.support)).edgeSet.ncard :=
  (ncard_edgeSet_eq_of_adj_iff
    ⟨fun z ↦ ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
    (fun _ _ ↦ Iff.rfl) fun a b hab ↦
      ⟨⟨⟨⟨a.1, b.1, hab⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)⟩,
          rfl⟩,
        ⟨⟨⟨b.1, a.1, hab.symm⟩, Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)⟩, rfl⟩⟩).symm

private lemma maximalTwoDensity_induce_support {W : Type*} [Finite W] (F : SimpleGraph W) :
    (F.induce F.support).maximalTwoDensity = F.maximalTwoDensity := by
  let _ := Fintype.ofFinite W; classical
  have hsupp := ncard_edgeSet_induce_support F
  by_cases h2 : 2 ≤ F.edgeSet.ncard
  · refine le_antisymm (F.maximalTwoDensity_induce_le F.support) ?_
    obtain ⟨S, hS, hSeq⟩ := F.exists_induced_twoDensity_eq_maximalTwoDensity h2
    let F' := F.induce F.support
    let S₀ : Finset F.support := Finset.univ.filter fun u : F.support ↦ u.1 ∈ S
    have hcard_le : #S₀ ≤ #S := (Finset.card_map (Function.Embedding.subtype _)).symm.trans_le <|
      Finset.card_le_card fun _ hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨_, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2
    have hedges := ncard_edgeSet_induce_filter_support F S
    have hS_den : (0 : ℝ) < (#S : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS; linarith
    have hnum_pos : 0 < (((F'.induce (S₀ : Set F.support)).edgeSet.ncard : ℝ) - 1) := by
      rw [← hedges]; exact (div_pos_iff_of_pos_right hS_den).mp
        (hSeq.symm ▸ maximalTwoDensity_pos_iff.mpr (by omega))
    have he2 : 2 ≤ (F'.induce (S₀ : Set F.support)).edgeSet.ncard := by
      by_contra! hlt
      have : ((F'.induce (S₀ : Set F.support)).edgeSet.ncard : ℝ) ≤ 1 := by
        exact_mod_cast Nat.lt_succ_iff.mp hlt
      linarith
    have hS₀3 : 3 ≤ #S₀ := by simpa using three_le_card_of_two_le_edges he2
    have hS₀_den : (0 : ℝ) < (#S₀ : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (#S₀ : ℝ) := Nat.ofNat_le_cast.mpr hS₀3; linarith
    have hden_le : (#S₀ : ℝ) - 2 ≤ (#S : ℝ) - 2 := by
      have : (#S₀ : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr hcard_le; linarith
    rw [← hSeq, hedges]
    exact (div_le_div_of_nonneg_left hnum_pos.le hS₀_den hden_le).trans
      (F'.induced_twoDensity_le_maximalTwoDensity hS₀3)
  · push Not at h2; interval_cases he : F.edgeSet.ncard
    · rw [maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero hsupp,
        maximalTwoDensity_eq_zero_of_ncard_edgeSet_eq_zero he]
    · rw [maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one hsupp,
        maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one he]

private lemma labelledCopyCount_le_induce_support_mul_pow {W : Type*} [Fintype W]
    (F : SimpleGraph W) [DecidablePred (· ∈ F.support)] {n : ℕ} (H : SimpleGraph (Fin n)) :
    H.labelledCopyCount F ≤
      H.labelledCopyCount (F.induce F.support) *
        n ^ (Fintype.card W - Fintype.card F.support) := by
  classical
  let IW := {w : W // w ∉ F.support}
  have hcardIW : Fintype.card IW = Fintype.card W - Fintype.card F.support := by
    have := Fintype.card_subtype_compl (· ∈ F.support); omega
  rw [← hcardIW, labelledCopyCount, Fintype.card_eq_nat_card,
    labelledCopyCount, Fintype.card_eq_nat_card]
  have : Finite (Copy (F.induce F.support) H) :=
    Finite.of_injective (fun f ↦ (f : F.support → Fin n)) DFunLike.coe_injective
  refine (Nat.card_le_card_of_injective
    (fun f : Copy F H ↦ (f.comp (Copy.induce F F.support), fun w : IW ↦ f w.1))
    fun f₁ f₂ hEq ↦ Copy.ext fun w ↦ ?_).trans_eq ?_
  · by_cases hw : w ∈ F.support
    · exact DFunLike.congr_fun (congrArg Prod.fst hEq) ⟨w, hw⟩
    · exact congrFun (congrArg Prod.snd hEq) ⟨w, hw⟩
  · rw [Nat.card_prod, Nat.card_eq_fintype_card (α := IW → Fin n), Fintype.card_fun,
      Fintype.card_fin]

private abbrev PairEdge (n : ℕ) : Type := ↥(⊤ : SimpleGraph (Fin n)).edgeFinset

private lemma card_pairEdge_le_pow (n : ℕ) : Fintype.card (PairEdge n) ≤ n ^ 2 :=
  (Fintype.card_coe _).trans_le <|
    ((by simpa using (⊤ : SimpleGraph (Fin n)).card_edgeFinset_le_card_choose_two) :
      #(⊤ : SimpleGraph (Fin n)).edgeFinset ≤ n.choose 2).trans (choose_le_pow_self n 2)

private def graphOfEdges {n : ℕ} (X : Finset (PairEdge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (X : Set (PairEdge n)))

private lemma edgeSet_graphOfEdges {n : ℕ} (X : Finset (PairEdge n)) :
    (graphOfEdges X).edgeSet = Subtype.val '' (X : Set (PairEdge n)) := by
  rw [graphOfEdges, edgeSet_fromEdgeSet]; ext s
  refine ⟨fun h ↦ h.1, fun hs ↦ ⟨hs, ?_⟩⟩
  rcases hs with ⟨p, _, rfl⟩
  exact (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp p.2)

private lemma ncard_edgeSet_graphOfEdges {n : ℕ} (X : Finset (PairEdge n)) :
    (graphOfEdges X).edgeSet.ncard = #X := by
  rw [edgeSet_graphOfEdges, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset]

private lemma graphOfEdges_injective (n : ℕ) : Function.Injective (graphOfEdges (n := n)) := by
  intro X Y hEq; have h := congrArg SimpleGraph.edgeSet hEq
  rw [edgeSet_graphOfEdges, edgeSet_graphOfEdges] at h
  exact Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective h)

private def edgesOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (PairEdge n) := Finset.univ.filter fun e ↦ e.1 ∈ G.edgeFinset

private lemma graphOfEdges_edgesOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphOfEdges (edgesOfGraph G) = G := by
  rw [← SimpleGraph.edgeSet_inj, edgeSet_graphOfEdges]
  ext s; simp only [edgesOfGraph, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_edgeFinset]
  exact ⟨fun ⟨p, hp, hps⟩ ↦ hps ▸ hp,
    fun hs ↦ ⟨⟨s, mem_edgeFinset.mpr (edgeSet_mono le_top hs)⟩, hs, rfl⟩⟩

private def edgeSpan {α : Type*} [Fintype α] [DecidableEq α] (E : Finset (Sym2 α)) : Finset α :=
  Finset.univ.filter fun x ↦ ∃ e ∈ E, x ∈ e

private lemma edgeSpan_image {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (E : Finset (Sym2 α)) (φ : α ↪ β) :
    edgeSpan (E.image (Sym2.map φ)) = (edgeSpan E).image φ := by
  ext y; simp only [edgeSpan, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, hy⟩; induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hy with rfl | rfl
    exacts [⟨a, ⟨s(a, b), he, Sym2.mem_mk_left _ _⟩, rfl⟩,
      ⟨b, ⟨s(a, b), he, Sym2.mem_mk_right _ _⟩, rfl⟩]
  · rintro ⟨x, ⟨e, he, hxe⟩, rfl⟩; refine ⟨Sym2.map φ e, ⟨e, he, rfl⟩, ?_⟩
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]

private def graphCopyEdges {U : Type*} [Fintype U] (F' : SimpleGraph U)
    [DecidableRel F'.Adj] (n : ℕ) (φ : U ↪ Fin n) : Finset (PairEdge n) :=
  F'.edgeFinset.attach.image fun ⟨e, he⟩ ↦ ⟨Sym2.map φ e, by
    induction e using Sym2.ind with | _ a b =>
    exact mem_edgeFinset.mpr ((top_adj _ _).mpr
      (φ.injective.ne (F'.ne_of_adj (mem_edgeFinset.mp he))))⟩

private noncomputable def graphCopyHypergraph {U : Type*} [Fintype U]
    (F' : SimpleGraph U) [DecidableRel F'.Adj] (n : ℕ) :
    UniformHypergraph (#F'.edgeFinset) (PairEdge n) where
  edges := (Finset.univ : Finset (U ↪ Fin n)).image (graphCopyEdges F' n)
  edge_card E hE := by
    rcases Finset.mem_image.mp hE with ⟨φ, _, rfl⟩; unfold graphCopyEdges
    rw [Finset.card_image_of_injective, Finset.card_attach]
    exact fun _ _ hEq ↦ Subtype.ext (Sym2.map.injective φ.injective (congrArg Subtype.val hEq))

private lemma edgeSpan_graphCopyEdges_eq {U : Type*} [Fintype U] [DecidableEq U]
    {F' : SimpleGraph U} [DecidableRel F'.Adj] (hact : edgeSpan F'.edgeFinset = Finset.univ)
    (n : ℕ) (φ : U ↪ Fin n) :
    edgeSpan ((graphCopyEdges F' n φ).image Subtype.val) = Finset.univ.image φ := by
  have himg : (graphCopyEdges F' n φ).image Subtype.val = F'.edgeFinset.image (Sym2.map φ) := by
    ext s; refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨⟨e, he⟩, _, rfl⟩
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    · rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
      exact Finset.mem_image.mpr
        ⟨_, Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  rw [himg, edgeSpan_image, hact]

private lemma choose_le_card_edges_graphCopyHypergraph {U : Type*} [Fintype U] [DecidableEq U]
    {F' : SimpleGraph U} [DecidableRel F'.Adj] (hact : edgeSpan F'.edgeFinset = Finset.univ)
    (n : ℕ) : n.choose (Fintype.card U) ≤ #(graphCopyHypergraph F' n).edges := by
  have hsurj : (Finset.univ : Finset (Fin n)).powersetCard (Fintype.card U) ⊆
      (graphCopyHypergraph F' n).edges.image (fun E ↦ edgeSpan (E.image Subtype.val)) :=
    fun W hW ↦ by
      let eW : U ≃ ↥W := (Fintype.equivFin U).trans (Fintype.equivFinOfCardEq
        (by rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hW).2])).symm
      let φ : U ↪ Fin n := eW.toEmbedding.trans (Function.Embedding.subtype _)
      refine Finset.mem_image.mpr ⟨graphCopyEdges F' n φ,
        Finset.mem_image.mpr ⟨φ, Finset.mem_univ φ, rfl⟩, ?_⟩
      rw [edgeSpan_graphCopyEdges_eq hact n φ]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, φ, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eW i).2, fun hx ↦ ⟨eW.symm ⟨x, hx⟩, by simp⟩⟩
  calc n.choose (Fintype.card U)
      = #((Finset.univ : Finset (Fin n)).powersetCard (Fintype.card U)) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ #((graphCopyHypergraph F' n).edges.image (fun E ↦ edgeSpan (E.image Subtype.val))) :=
        Finset.card_le_card hsurj
    _ ≤ #(graphCopyHypergraph F' n).edges := Finset.card_image_le

private lemma maxTwoDensity_ge_of_subset_edgeFinset {U : Type*} [Fintype U] [DecidableEq U]
    (F' : SimpleGraph U) [DecidableRel F'.Adj] {E' : Finset (Sym2 U)}
    (hE'sub : E' ⊆ F'.edgeFinset) (hE'2 : 2 ≤ #E') :
    3 ≤ #(edgeSpan E') ∧
      ((#E' : ℝ) - 1) / ((#(edgeSpan E') : ℝ) - 2) ≤ F'.maximalTwoDensity := by
  let S := edgeSpan E'
  have hEdges_le : #E' ≤ (F'.induce (S : Set U)).edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    refine (Finset.card_le_card
      (t := (F'.induce (S : Set U)).edgeFinset.image (Sym2.map (Function.Embedding.subtype _)))
      fun e he ↦ ?_).trans Finset.card_image_le
    induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, s(a, b), he, Sym2.mem_mk_left a b⟩
    have hb : b ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, s(a, b), he, Sym2.mem_mk_right a b⟩
    have hab : F'.Adj a b := F'.mem_edgeFinset.mp (hE'sub he)
    exact Finset.mem_image.mpr
      ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mem_edgeFinset.mpr (show (F'.induce (S : Set U)).Adj _ _ from hab),
        rfl⟩
  have hS3 : 3 ≤ #S := by simpa using three_le_card_of_two_le_edges (hE'2.trans hEdges_le)
  have hS_den : (0 : ℝ) < (#S : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (#S : ℝ) := Nat.ofNat_le_cast.mpr hS3; linarith
  have hnum_le : (#E' : ℝ) - 1 ≤ ((F'.induce (S : Set U)).edgeSet.ncard : ℝ) - 1 := by
    have : (#E' : ℝ) ≤ ((F'.induce (S : Set U)).edgeSet.ncard : ℝ) := Nat.cast_le.mpr hEdges_le
    linarith
  exact ⟨hS3, (div_le_div_of_nonneg_right hnum_le hS_den.le).trans
    (F'.induced_twoDensity_le_maximalTwoDensity hS3)⟩

private lemma codegree_graphCopyHypergraph_bound {U : Type*} [Fintype U] [DecidableEq U]
    {F' : SimpleGraph U} [DecidableRel F'.Adj] (hact : edgeSpan F'.edgeFinset = Finset.univ)
    (hv : 3 ≤ Fintype.card U) {n : ℕ} (hvn : 2 * Fintype.card U ≤ n)
    (hm_pos : 0 < F'.maximalTwoDensity)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ #F'.edgeFinset) (T : Finset (PairEdge n)) (hT : #T = ℓ) :
    ((graphCopyHypergraph F' n).codegree T : ℝ) * (Fintype.card (PairEdge n) : ℝ) ≤
      ((2 : ℝ) ^ (#F'.edgeFinset) * (Fintype.card U : ℝ) ^ Fintype.card U *
        (2 : ℝ) ^ Fintype.card U * ((Fintype.card U).factorial : ℝ)) *
        ((n : ℝ) ^ (-(1 / F'.maximalTwoDensity))) ^ (ℓ - 1) *
        (#(graphCopyHypergraph F' n).edges : ℝ) := by
  classical
  let v := Fintype.card U; let m := F'.maximalTwoDensity; let τ : ℝ := (n : ℝ) ^ (-(1 / m))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hcardE : (Fintype.card (PairEdge n) : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast card_pairEdge_le_pow n
  have hnv : (n : ℝ) ^ v ≤
      (2 : ℝ) ^ v * (v.factorial : ℝ) * (#(graphCopyHypergraph F' n).edges : ℝ) := by
    have h2 : (n.choose v : ℝ) ≤ (#(graphCopyHypergraph F' n).edges : ℝ) := by
      exact_mod_cast choose_le_card_edges_graphCopyHypergraph hact n
    exact (pow_le_two_pow_mul_factorial_mul_choose hvn).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hcodeg_nat : (graphCopyHypergraph F' n).codegree T ≤
      ∑ E' ∈ F'.edgeFinset.powersetCard ℓ, v ^ v * n ^ (v - #(edgeSpan E')) := by
    rw [UniformHypergraph.codegree_def]
    let Φ := (Finset.univ : Finset (U ↪ Fin n)).filter fun φ ↦ T ⊆ graphCopyEdges F' n φ
    let W := edgeSpan (T.image Subtype.val)
    let Fiber (E' : Finset (Sym2 U)) : Finset (U ↪ Fin n) :=
      Φ.filter fun φ ↦ (edgeSpan E').image φ = W
    have hsub_img : (graphCopyHypergraph F' n).edges.filter (T ⊆ ·) ⊆
        Φ.image (graphCopyEdges F' n) := fun E hE ↦ by
      rcases Finset.mem_filter.mp hE with ⟨hEmem, hTE⟩
      rcases Finset.mem_image.mp hEmem with ⟨φ, _, rfl⟩
      exact Finset.mem_image.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hTE⟩, rfl⟩
    have hΦ_sub : Φ ⊆ (F'.edgeFinset.powersetCard ℓ).biUnion Fiber := fun φ hφ ↦ by
      have hTφ : T ⊆ graphCopyEdges F' n φ := (Finset.mem_filter.mp hφ).2
      let E' := F'.edgeFinset.filter fun e ↦ Sym2.map φ e ∈ T.image Subtype.val
      have hE'img : E'.image (Sym2.map φ) = T.image Subtype.val := by
        ext s; refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
        · rcases Finset.mem_image.mp hs with ⟨e, heE', rfl⟩; exact (Finset.mem_filter.mp heE').2
        · rcases Finset.mem_image.mp hs with ⟨t, htT, rfl⟩
          rcases Finset.mem_image.mp (hTφ htT) with ⟨⟨e, he⟩, _, heEq⟩
          have hval : Sym2.map φ e = t.1 := congrArg Subtype.val heEq
          exact Finset.mem_image.mpr ⟨e,
            Finset.mem_filter.mpr ⟨he, hval.symm ▸ Finset.mem_image_of_mem Subtype.val htT⟩, hval⟩
      have hE'card : #E' = ℓ := by
        rw [← Finset.card_image_of_injective _ (Sym2.map.injective φ.injective), hE'img,
          Finset.card_image_of_injective _ Subtype.val_injective, hT]
      exact Finset.mem_biUnion.mpr ⟨E', Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
        hE'card⟩, Finset.mem_filter.mpr ⟨hφ, by rw [← edgeSpan_image, hE'img]⟩⟩
    have hfiber_le : ∀ E' ∈ F'.edgeFinset.powersetCard ℓ,
        #(Fiber E') ≤ v ^ v * n ^ (v - #(edgeSpan E')) := fun E' _ ↦ by
      let S := edgeSpan E'; by_cases hne : (Fiber E').Nonempty
      · obtain ⟨φ₀, hφ₀⟩ := hne
        have hcardW : #W = #S := by
          rw [← (Finset.mem_filter.mp hφ₀).2, Finset.card_image_of_injective _ φ₀.injective]
        have hle_univ : #(Fiber E') ≤
            Fintype.card ((↥S → ↥W) × (↥((Finset.univ : Finset U) \ S) → Fin n)) := by
          rw [← Fintype.card_coe]; refine Fintype.card_le_of_injective
            (fun φ : ↥(Fiber E') ↦ (fun u ↦ ⟨φ.1 u.1, by
              rw [← (Finset.mem_filter.mp φ.2).2]; exact Finset.mem_image_of_mem φ.1 u.2⟩,
              fun u ↦ φ.1 u.1))
            fun φ₁ φ₂ hEq ↦ Subtype.ext <| DFunLike.ext _ _ fun u ↦ ?_
          by_cases hu : u ∈ S
          · exact Subtype.mk.inj (congrFun (congrArg Prod.fst hEq) ⟨u, hu⟩)
          · exact congrFun (congrArg Prod.snd hEq)
              ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
        have hS_le : #S ≤ v := Finset.card_le_univ S
        refine hle_univ.trans ?_
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, hcardW,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
        exact Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left hS_le #S).trans (Nat.pow_le_pow_right (by omega) hS_le))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    exact (Finset.card_le_card hsub_img).trans <| Finset.card_image_le.trans <|
      (Finset.card_le_card hΦ_sub).trans <|
        Finset.card_biUnion_le.trans (Finset.sum_le_sum hfiber_le)
  have hterm : ∀ E' ∈ F'.edgeFinset.powersetCard ℓ,
      ((v ^ v * n ^ (v - #(edgeSpan E')) : ℕ) : ℝ) * (Fintype.card (PairEdge n) : ℝ) ≤
        (v : ℝ) ^ v * τ ^ (ℓ - 1) * (n : ℝ) ^ v := fun E' hE' ↦ by
    rcases Finset.mem_powersetCard.mp hE' with ⟨hE'sub, hE'card⟩
    set s := #(edgeSpan E'); have hsv : s ≤ v := Finset.card_le_univ (edgeSpan E')
    have hexp_le : ((ℓ - 1 : ℕ) : ℝ) / m ≤ (s : ℝ) - 2 := by
      by_cases hℓeq : ℓ = 1
      · subst hℓeq; simp only [Nat.sub_self, Nat.cast_zero, zero_div]
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #E')
        induction e using Sym2.ind with | _ a b =>
        have h2s : 2 ≤ s := Finset.one_lt_card.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, s(a, b), he, Sym2.mem_mk_left a b⟩,
           b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, s(a, b), he, Sym2.mem_mk_right a b⟩,
           F'.ne_of_adj (mem_edgeFinset.mp (hE'sub he))⟩
        have : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr h2s; linarith
      · obtain ⟨h3s, hm'⟩ := maxTwoDensity_ge_of_subset_edgeFinset F' hE'sub (by omega)
        have hden_pos : (0 : ℝ) < (s : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr h3s; linarith
        rw [hE'card] at hm'; rw [Nat.cast_sub hℓ1, Nat.cast_one, div_le_iff₀ hm_pos]
        linarith [(div_le_iff₀ hden_pos).mp hm']
    have hpow_n : (n : ℝ) ^ (v - s) * (n : ℝ) ^ 2 ≤ τ ^ (ℓ - 1) * (n : ℝ) ^ v := by
      rw [← pow_add, ← Real.rpow_natCast (n : ℝ) (v - s + 2)]
      have hrhs : τ ^ (ℓ - 1) * (n : ℝ) ^ v =
          (n : ℝ) ^ (-(((ℓ - 1 : ℕ) : ℝ) / m) + (v : ℝ)) := by
        dsimp only [τ]; rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / m))), ← Real.rpow_mul hn0.le,
          ← Real.rpow_natCast (n : ℝ) v, ← Real.rpow_add hn0]; congr 1; ring
      rw [hrhs]; refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      have : ((v - s + 2 : ℕ) : ℝ) = (v : ℝ) - ((s : ℝ) - 2) := by
        rw [Nat.cast_add, Nat.cast_sub hsv]; ring
      linarith
    calc ((v ^ v * n ^ (v - s) : ℕ) : ℝ) * (Fintype.card (PairEdge n) : ℝ)
        ≤ ((v ^ v * n ^ (v - s) : ℕ) : ℝ) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcardE (Nat.cast_nonneg _)
      _ = (v : ℝ) ^ v * ((n : ℝ) ^ (v - s) * (n : ℝ) ^ 2) := by push_cast; ring
      _ ≤ (v : ℝ) ^ v * (τ ^ (ℓ - 1) * (n : ℝ) ^ v) :=
          mul_le_mul_of_nonneg_left hpow_n (by positivity)
      _ = (v : ℝ) ^ v * τ ^ (ℓ - 1) * (n : ℝ) ^ v := by ring
  have hcodeg_R : ((graphCopyHypergraph F' n).codegree T : ℝ) ≤
      ∑ E' ∈ F'.edgeFinset.powersetCard ℓ, ((v ^ v * n ^ (v - #(edgeSpan E')) : ℕ) : ℝ) := by
    exact_mod_cast hcodeg_nat
  have hcard_pc : (#(F'.edgeFinset.powersetCard ℓ) : ℝ) ≤ (2 : ℝ) ^ (#F'.edgeFinset) := by
    have hnat : #(F'.edgeFinset.powersetCard ℓ) ≤ 2 ^ (#F'.edgeFinset) := by
      rw [Finset.card_powersetCard, ← Nat.sum_range_choose (#F'.edgeFinset)]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    exact_mod_cast hnat
  calc ((graphCopyHypergraph F' n).codegree T : ℝ) * (Fintype.card (PairEdge n) : ℝ)
      ≤ ∑ E' ∈ F'.edgeFinset.powersetCard ℓ,
          ((v ^ v * n ^ (v - #(edgeSpan E')) : ℕ) : ℝ) * (Fintype.card (PairEdge n) : ℝ) :=
        (mul_le_mul_of_nonneg_right hcodeg_R (Nat.cast_nonneg _)).trans_eq (Finset.sum_mul _ _ _)
    _ ≤ (#(F'.edgeFinset.powersetCard ℓ) : ℝ) * ((v : ℝ) ^ v * τ ^ (ℓ - 1) * (n : ℝ) ^ v) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ (2 : ℝ) ^ (#F'.edgeFinset) * ((v : ℝ) ^ v * τ ^ (ℓ - 1) *
          ((2 : ℝ) ^ v * (v.factorial : ℝ) * (#(graphCopyHypergraph F' n).edges : ℝ))) :=
        (mul_le_mul_of_nonneg_right hcard_pc (by positivity)).trans <|
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnv (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ (#F'.edgeFinset) * (v : ℝ) ^ v * (2 : ℝ) ^ v * (v.factorial : ℝ)) *
          τ ^ (ℓ - 1) * (#(graphCopyHypergraph F' n).edges : ℝ) := by ring

private lemma isStrongIndep_graphCopyHypergraph_of_free {U : Type*} [Fintype U]
    (F' : SimpleGraph U) [DecidableRel F'.Adj] {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hfree : ¬ (F' ⊑ G)) :
    (graphCopyHypergraph F' n).IsStrongIndep (edgesOfGraph G) := by
  rw [UniformHypergraph.isStrongIndep_iff]; intro E hE hsub
  rcases Finset.mem_image.mp hE with ⟨φ, _, rfl⟩
  refine hfree ⟨⟨⟨φ, fun {u w} hadj ↦ ?_⟩, φ.injective⟩⟩
  have hmem : (⟨s(φ u, φ w), mem_edgeFinset.mpr
      ((top_adj _ _).mpr (φ.injective.ne (F'.ne_of_adj hadj)))⟩ : PairEdge n) ∈
      graphCopyEdges F' n φ :=
    Finset.mem_image.mpr ⟨⟨s(u, w), mem_edgeFinset.mpr hadj⟩, Finset.mem_attach _ _, rfl⟩
  exact mem_edgeFinset.mp (Finset.mem_filter.mp (hsub hmem)).2

private lemma labelledCopyCount_graphOfEdges_le {U : Type*} [Fintype U] [DecidableEq U]
    (F' : SimpleGraph U) [DecidableRel F'.Adj] (hact : edgeSpan F'.edgeFinset = Finset.univ)
    {n : ℕ} (X : Finset (PairEdge n)) :
    (graphOfEdges X).labelledCopyCount F' ≤
      (Fintype.card U).factorial * #((graphCopyHypergraph F' n).induce X).edges := by
  classical
  let Ind := ((graphCopyHypergraph F' n).induce X).edges
  let Copies := (Finset.univ : Finset (U ↪ Fin n)).filter fun φ ↦ graphCopyEdges F' n φ ⊆ X
  have hcopy_le : (graphOfEdges X).labelledCopyCount F' ≤ #Copies := by
    rw [labelledCopyCount, Fintype.card_eq_nat_card, ← Fintype.card_coe Copies,
      Fintype.card_eq_nat_card]
    refine Nat.card_le_card_of_injective
      (fun c : Copy F' (graphOfEdges X) ↦ (⟨c.toEmbedding,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp ↦ ?_⟩⟩ : ↥Copies))
      fun _ _ hEq ↦ Copy.ext fun i ↦ DFunLike.congr_fun (Subtype.mk.inj hEq) i
    rcases Finset.mem_image.mp hp with ⟨⟨e, he⟩, _, hpEq⟩
    have hpval : p.1 = Sym2.map c.toEmbedding e := (congrArg Subtype.val hpEq).symm
    induction e using Sym2.ind with | _ u w =>
    have hadjX : (graphOfEdges X).Adj (c u) (c w) := c.toHom.map_adj (mem_edgeFinset.mp he)
    have hmem_img : p.1 ∈ Subtype.val '' (X : Set (PairEdge n)) := by
      rw [hpval, ← edgeSet_graphOfEdges]; exact (graphOfEdges X).mem_edgeSet.mpr hadjX
    rcases hmem_img with ⟨q, hqX, hqp⟩
    exact (Subtype.ext hqp : q = p) ▸ Finset.mem_coe.mp hqX
  let Fib (E : Finset (PairEdge n)) : Finset (U ↪ Fin n) :=
    (Finset.univ : Finset (U ↪ Fin n)).filter fun φ ↦
      (Finset.univ : Finset U).image φ = edgeSpan (E.image Subtype.val)
  have hsub : Copies ⊆ Ind.biUnion Fib := fun φ hφ ↦
    Finset.mem_biUnion.mpr ⟨graphCopyEdges F' n φ,
      UniformHypergraph.mem_induce_edges_iff.mpr
        ⟨Finset.mem_image.mpr ⟨φ, Finset.mem_univ φ, rfl⟩, (Finset.mem_filter.mp hφ).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ φ, (edgeSpan_graphCopyEdges_eq hact n φ).symm⟩⟩
  have hfib : ∀ E ∈ Ind, #(Fib E) ≤ (Fintype.card U).factorial := fun E hE ↦ by
    rcases Finset.mem_image.mp (UniformHypergraph.mem_induce_edges_iff.mp hE).1 with
      ⟨φ₀, _, hEeq⟩
    let W_E := edgeSpan (E.image Subtype.val)
    have hcard : #W_E = Fintype.card U := by
      dsimp only [W_E]; rw [← hEeq, edgeSpan_graphCopyEdges_eq hact n φ₀,
        Finset.card_image_of_injective _ φ₀.injective, Finset.card_univ]
    rw [← Fintype.card_coe]
    refine (Fintype.card_le_of_injective (β := U ↪ ↥W_E)
      (fun φ ↦ ⟨fun i ↦ ⟨φ.1 i, by
        have hmem := Finset.mem_image_of_mem φ.1 (Finset.mem_univ i)
        have hEq : (Finset.univ : Finset U).image φ.1 = W_E := (Finset.mem_filter.mp φ.2).2
        rwa [hEq] at hmem⟩, fun _ _ h ↦ φ.1.injective (Subtype.mk.inj h)⟩)
      fun _ _ hEq ↦ Subtype.ext <|
        DFunLike.ext _ _ fun i ↦ Subtype.mk.inj (DFunLike.congr_fun hEq i)).trans_eq ?_
    rw [Fintype.card_embedding_eq, Fintype.card_coe, hcard, Nat.descFactorial_self]
  exact hcopy_le.trans <| (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

/-- **Graph Container Theorem**: for every finite simple graph `F` on `W` and every `δ > 0`, there
exist `n₀ : ℕ` and `D > 0` such that for every `n ≥ n₀`, there exist `t : ℕ`, pairwise distinct
source graphs `S : Fin t → SimpleGraph (Fin n)`, and container graphs
`C : Fin t → SimpleGraph (Fin n)` satisfying `e(S i) ≤ D * n ^ (2 - 1 / m₂(F))`,
`(C i).labelledCopyCount F ≤ δ * n ^ |W|`, and `S i ≤ G ≤ C i` for every `F`-free `G`. -/
theorem exists_graph_containers {W : Type*} [Fintype W] (F : SimpleGraph W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ n ≥ n₀,
      ∃ (t : ℕ) (S C : Fin t → SimpleGraph (Fin n)),
        Function.Injective S ∧
        (∀ i : Fin t,
          ((S i).edgeSet.ncard : ℝ) ≤ D * (n : ℝ) ^ (2 - 1 / F.maximalTwoDensity)) ∧
        (∀ i : Fin t, ((C i).labelledCopyCount F : ℝ) ≤ δ * (n : ℝ) ^ Fintype.card W) ∧
        (∀ G : SimpleGraph (Fin n), ¬ (F ⊑ G) → ∃ i : Fin t, S i ≤ G ∧ G ≤ C i) := by
  by_cases h2 : 2 ≤ F.edgeSet.ncard
  · classical
    let F' := F.induce F.support; let v := Fintype.card F.support
    have hv_le_W : v ≤ Fintype.card W := Fintype.card_subtype_le _
    have hF'_edges : #F'.edgeFinset = F.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, F'.coe_edgeFinset, ncard_edgeSet_induce_support]
    have hv3 : 3 ≤ v := three_le_card_of_two_le_edges ((ncard_edgeSet_induce_support F).symm ▸ h2)
    have hm2_eq : F'.maximalTwoDensity = F.maximalTwoDensity := maximalTwoDensity_induce_support F
    have hm2_pos : 0 < F'.maximalTwoDensity := hm2_eq ▸ maximalTwoDensity_pos_iff.mpr (by omega)
    have hact : edgeSpan F'.edgeFinset = Finset.univ := by
      ext x; simp only [edgeSpan, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨y, hy⟩ := x.2
      exact ⟨s(x, ⟨y, x.1, hy.symm⟩), mem_edgeFinset.mpr hy, Sym2.mem_mk_left _ _⟩
    let K : ℝ := (2 : ℝ) ^ (#F'.edgeFinset) * (v : ℝ) ^ v * (2 : ℝ) ^ v * (v.factorial : ℝ)
    let ε : ℝ := δ / (v.factorial : ℝ)
    obtain ⟨D, hD, hbms⟩ := UniformHypergraph.bms_hypergraph_container.{0}
      (by omega : 1 ≤ #F'.edgeFinset) (by positivity : 0 < K) (by positivity : 0 < ε)
    refine ⟨max (Fintype.card W) (2 * v), D, hD, fun n hn ↦ ?_⟩
    have hnW : Fintype.card W ≤ n := (le_max_left _ _).trans hn
    have hvn : 2 * v ≤ n := (le_max_right _ _).trans hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    let ℋ := graphCopyHypergraph F' n; let τ : ℝ := (n : ℝ) ^ (-(1 / F'.maximalTwoDensity))
    have hτ1 : τ ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [div_pos zero_lt_one hm2_pos])).trans_eq
        (Real.rpow_zero _)
    obtain ⟨f, g, hfg⟩ := hbms ℋ (Real.rpow_pos_of_pos hn0 _) hτ1 fun ℓ hℓ1 hℓ2 T hT ↦
      codegree_graphCopyHypergraph_bound hact hv3 hvn hm2_pos hℓ1 hℓ2 T hT
    let Sources : Finset (Finset (PairEdge n)) :=
      (Finset.univ.filter fun I ↦ ℋ.IsStrongIndep I).image f
    let enum : Fin #Sources ≃ ↥Sources :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Sources)).symm
    refine ⟨#Sources, fun i ↦ graphOfEdges (enum i).1, fun i ↦ graphOfEdges (g (enum i).1),
      fun i j hij ↦ enum.injective (Subtype.ext (graphOfEdges_injective n hij)), ?_, ?_, ?_⟩
    · intro i; rcases Finset.mem_image.mp (enum i).2 with ⟨I, hI, hfI⟩
      rcases hfg I (Finset.mem_filter.mp hI).2 with ⟨_, hcard_fI, _, _⟩
      rw [ncard_edgeSet_graphOfEdges, ← hfI, ← hm2_eq]
      have hpow_eq : τ * (n : ℝ) ^ 2 = (n : ℝ) ^ (2 - 1 / F'.maximalTwoDensity) := by
        dsimp only [τ]
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn0]; congr 1; push_cast; ring
      have hcardE : (Fintype.card (PairEdge n) : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast card_pairEdge_le_pow n
      exact hcard_fI.trans <| (mul_le_mul_of_nonneg_left hcardE (by positivity)).trans_eq
        (by rw [mul_assoc, hpow_eq])
    · intro i; rcases Finset.mem_image.mp (enum i).2 with ⟨I, hI, hfI⟩
      rcases hfg I (Finset.mem_filter.mp hI).2 with ⟨_, _, _, hind_le⟩
      let Ci := graphOfEdges (g (enum i).1)
      have hF'_bound : (Ci.labelledCopyCount F' : ℝ) ≤ δ * (n : ℝ) ^ v := by
        have h1 : (Ci.labelledCopyCount F' : ℝ) ≤
            (v.factorial : ℝ) * (#(ℋ.induce (g (enum i).1)).edges : ℝ) := by
          exact_mod_cast labelledCopyCount_graphOfEdges_le F' hact (g (enum i).1)
        have h3_nat : #ℋ.edges ≤ n ^ v :=
          (Finset.card_image_le.trans_eq Finset.card_univ).trans <| by
            rw [Fintype.card_embedding_eq, Fintype.card_fin]; exact Nat.descFactorial_le_pow n v
        have h3 : (#ℋ.edges : ℝ) ≤ (n : ℝ) ^ v := by exact_mod_cast h3_nat
        have hv_ne : (v.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos v).ne'
        exact h1.trans <| (mul_le_mul_of_nonneg_left (by simpa only [hfI] using hind_le)
          (Nat.cast_nonneg _)).trans <| (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (by positivity)) (Nat.cast_nonneg _)).trans_eq
              (by dsimp only [ε]; field_simp [hv_ne])
      have hsupp_R : (Ci.labelledCopyCount F : ℝ) ≤
          (Ci.labelledCopyCount F' : ℝ) * (n : ℝ) ^ (Fintype.card W - v) := by
        exact_mod_cast labelledCopyCount_le_induce_support_mul_pow F Ci
      exact hsupp_R.trans <| (mul_le_mul_of_nonneg_right hF'_bound (by positivity)).trans_eq
        (by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hv_le_W])
    · intro G hfree
      have hindep : ℋ.IsStrongIndep (edgesOfGraph G) :=
        isStrongIndep_graphCopyHypergraph_of_free F'
          fun h ↦ hfree ((isContained_iff_induce_support F hnW G).mpr h)
      have hf_mem : f (edgesOfGraph G) ∈ Sources := Finset.mem_image.mpr
        ⟨edgesOfGraph G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hindep⟩, rfl⟩
      let i : Fin #Sources := enum.symm ⟨f (edgesOfGraph G), hf_mem⟩
      have henum_i : (enum i).1 = f (edgesOfGraph G) :=
        congrArg Subtype.val (enum.apply_symm_apply _)
      rcases hfg (edgesOfGraph G) hindep with ⟨hf_sub, _, hg_sup, _⟩
      refine ⟨i, ?_, ?_⟩
      · dsimp only; rw [henum_i, graphOfEdges]
        exact (fromEdgeSet_mono (Set.image_mono (Finset.coe_subset.mpr hf_sub))).trans_eq
          (graphOfEdges_edgesOfGraph G)
      · dsimp only; rw [henum_i, graphOfEdges]
        exact (graphOfEdges_edgesOfGraph G).symm.le.trans
          (fromEdgeSet_mono (Set.image_mono (Finset.coe_subset.mpr hg_sup)))
  · push Not at h2; interval_cases he : F.edgeSet.ncard
    · refine ⟨Fintype.card W, 1, zero_lt_one, fun n hn ↦
        ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          fun i ↦ Fin.elim0 i, fun G hfree ↦ ?_⟩⟩
      exact (hfree (isContained_of_ncard_edgeSet_eq_zero he hn G)).elim
    · refine ⟨Fintype.card W, 1, zero_lt_one, fun n hn ↦
        ⟨1, fun _ ↦ ⊥, fun _ ↦ ⊥, fun i j _ ↦ Subsingleton.elim i j,
          fun _ ↦ ?_, fun _ ↦ ?_, fun G hfree ↦ ?_⟩⟩
      · simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero, one_mul]
        exact Real.rpow_nonneg (Nat.cast_nonneg n) _
      · have hne_bot : F ≠ ⊥ := fun hbot ↦ by
          rw [hbot, edgeSet_bot, Set.ncard_empty] at he; exact Nat.zero_ne_one he
        rw [labelledCopyCount_eq_zero.mpr (free_bot hne_bot), Nat.cast_zero]; positivity
      · exact ⟨⟨0, Nat.zero_lt_one⟩, bot_le,
          (eq_bot_of_not_isContained_of_ncard_edgeSet_eq_one he hn hfree).le⟩

/-- Unlabelled subgraph-copy corollary of `exists_graph_containers`: each container `C i` contains
at most `δ * n ^ |W|` unlabelled copies `(C i).copyCount F` of `F`. -/
theorem exists_graph_containers_copyCount {W : Type*} [Fintype W] (F : SimpleGraph W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ n ≥ n₀,
      ∃ (t : ℕ) (S C : Fin t → SimpleGraph (Fin n)),
        Function.Injective S ∧
        (∀ i : Fin t,
          ((S i).edgeSet.ncard : ℝ) ≤ D * (n : ℝ) ^ (2 - 1 / F.maximalTwoDensity)) ∧
        (∀ i : Fin t, ((C i).copyCount F : ℝ) ≤ δ * (n : ℝ) ^ Fintype.card W) ∧
        (∀ G : SimpleGraph (Fin n), ¬ (F ⊑ G) → ∃ i : Fin t, S i ≤ G ∧ G ≤ C i) := by
  obtain ⟨n₀, D, hD, hcont⟩ := exists_graph_containers F hδ
  refine ⟨n₀, D, hD, fun n hn ↦ ?_⟩
  obtain ⟨t, S, C, hinj, hS, hC, hcov⟩ := hcont n hn
  exact ⟨t, S, C, hinj, hS, fun i ↦ (Nat.cast_le.mpr copyCount_le_labelledCopyCount).trans (hC i),
    hcov⟩

/-- Unlabelled vertex-subset corollary of `exists_graph_containers`: each container `C i` has at
most `δ * n ^ |W|` vertex subsets of cardinality `|W|` inducing a supergraph of `F`. -/
theorem exists_graph_containers_induce_ncard {W : Type*} [Fintype W] (F : SimpleGraph W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ n ≥ n₀,
      ∃ (t : ℕ) (S C : Fin t → SimpleGraph (Fin n)),
        Function.Injective S ∧
        (∀ i : Fin t,
          ((S i).edgeSet.ncard : ℝ) ≤ D * (n : ℝ) ^ (2 - 1 / F.maximalTwoDensity)) ∧
        (∀ i : Fin t,
          ({U : Finset (Fin n) | #U = Fintype.card W ∧
            F ⊑ (C i).induce (U : Set (Fin n))}.ncard : ℝ) ≤
            δ * (n : ℝ) ^ Fintype.card W) ∧
        (∀ G : SimpleGraph (Fin n), ¬ (F ⊑ G) → ∃ i : Fin t, S i ≤ G ∧ G ≤ C i) := by
  obtain ⟨n₀, D, hD, hcont⟩ := exists_graph_containers_copyCount F hδ
  refine ⟨n₀, D, hD, fun n hn ↦ ?_⟩
  obtain ⟨t, S, C, hinj, hS, hC, hcov⟩ := hcont n hn
  exact ⟨t, S, C, hinj, hS,
    fun i ↦ (Nat.cast_le.mpr (ncard_induce_isContained_le_copyCount (C i) F)).trans (hC i), hcov⟩

/-- Edge-finset formulation of `exists_graph_containers` on `(⊤ : SimpleGraph (Fin n)).edgeFinset`
with source size bound, container copy bound, and `S i ⊆ G.edgeSet ⊆ C i` for every `F`-free
graph `G`. -/
theorem exists_graph_edgeFinset_containers {W : Type*} [Fintype W] (F : SimpleGraph W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ n ≥ n₀,
      ∃ (t : ℕ) (S C : Fin t → Finset (Sym2 (Fin n))),
        Function.Injective S ∧
        (∀ i : Fin t, S i ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset) ∧
        (∀ i : Fin t, C i ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset) ∧
        (∀ i : Fin t, (#(S i) : ℝ) ≤ D * (n : ℝ) ^ (2 - 1 / F.maximalTwoDensity)) ∧
        (∀ i : Fin t,
          ((SimpleGraph.fromEdgeSet (C i : Set (Sym2 (Fin n)))).labelledCopyCount F : ℝ) ≤
            δ * (n : ℝ) ^ Fintype.card W) ∧
        (∀ G : SimpleGraph (Fin n), ¬ (F ⊑ G) → ∃ i : Fin t,
          (S i : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ G.edgeSet ⊆ (C i : Set (Sym2 (Fin n)))) := by
  obtain ⟨n₀, D, hD, hcont⟩ := exists_graph_containers F hδ
  refine ⟨n₀, D, hD, fun n hn ↦ ?_⟩
  obtain ⟨t, Sg, Cg, hinj, hS, hC, hcov⟩ := hcont n hn; classical
  refine ⟨t, fun i ↦ (Sg i).edgeFinset, fun i ↦ (Cg i).edgeFinset,
    fun i j h ↦ hinj (edgeSet_inj.mp
      (by simpa only [coe_edgeFinset] using congrArg SetLike.coe h)),
    fun i ↦ Finset.coe_subset.mp (by simpa only [coe_edgeFinset] using edgeSet_mono le_top),
    fun i ↦ Finset.coe_subset.mp (by simpa only [coe_edgeFinset] using edgeSet_mono le_top),
    fun i ↦ by simpa only [← Set.ncard_coe_finset, coe_edgeFinset] using hS i,
    fun i ↦ by simpa only [coe_edgeFinset, fromEdgeSet_edgeSet] using hC i, fun G hfree ↦ ?_⟩
  obtain ⟨i, hSi, hCi⟩ := hcov G hfree
  exact ⟨i, by simpa only [coe_edgeFinset] using edgeSet_mono hSi,
    by simpa only [coe_edgeFinset] using edgeSet_mono hCi⟩

end Papers.arxiv_2511_02963
