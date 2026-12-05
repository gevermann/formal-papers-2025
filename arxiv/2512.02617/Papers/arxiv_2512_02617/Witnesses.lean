module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.BijoinDecomp
public import Papers.arxiv_2512_02617.CountingQuantifiers
public import Papers.arxiv_2512_02617.StarLowerBound
import Mathlib.Tactic

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, unconditional, non-degenerate finite witnesses on `Fin 4`
demonstrating joint satisfiability and nontriviality of every main theorem and corollary
formalized for `arXiv:2512.02617`:

- `witnessLaminar4`: a 7-node, height-2 binary laminar set system on `Fin 4` witnessing
  `thm_main`, `thm_main_overlay`, `lem_backwardsDirection`, `thm_simulateCounting` (both even and
  odd leaf subsets), and `thm_bounded_d_counting`.
- `witnessK4`: the complete graph `K₄` on `Fin 4`, whose module system is a genuinely non-laminar
  weakly-partitive system (with overlapping modules `{0, 1}` and `{1, 2}`) witnessing
  `cor_partitive`, and whose split system is a genuinely crossing weakly-bipartitive system
  witnessing `cor_biPartitive`.
- `witnessC4`: the 4-cycle `C₄` on `Fin 4`, a nontrivial 4-vertex cograph (`K₂ᶜ ⋈ K₂ᶜ`) with
  genuinely crossing bi-joins `{0, 1}` and `{1, 2}`, witnessing `cor_graphDecompositions_cotree`,
  `cor_graphDecompositions_cotree_simple`, and `cor_graphDecompositions_bijoin`.
- `witnessP4`: the 4-path `P₄` on `Fin 4`, strongly connected with nontrivial split `{0, 1}` and
  proved **not** to be a cograph (`witnessP4_not_cograph_and_decompositions`), witnessing
  `cor_graphDecompositions_modular`, `cor_graphDecompositions_split`, `cor_graphDecompositions`, and
  nontriviality of the cograph hypothesis in Item 2.
-/

public section

namespace Papers.arxiv_2512_02617

/-! ### 1. Binary Laminar System on `Fin 4` -/

/-- The 7-set, height-2 binary laminar set system on `Fin 4`:
`{{0, 1, 2, 3}, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}`. -/
def witnessLaminar4 : LaminarSystem (Fin 4) where
  family := {Finset.univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}
  univ_mem := by decide
  nonempty_of_mem F hF := by
    fin_cases hF <;> decide
  singleton_mem u := by
    fin_cases u <;> decide
  laminar F₁ hF₁ F₂ hF₂ := by
    rw [Finset.nestedOrDisjoint_def]
    fin_cases hF₁ <;> fin_cases hF₂ <;> decide

/-- `witnessLaminar4` has down-degree bounded by `2`. -/
theorem witnessLaminar4_hasBoundedDownDegree :
    witnessLaminar4.laminarTree.HasBoundedDownDegree 2 := by
  let T := witnessLaminar4.laminarTree
  rw [T.hasBoundedDownDegree_iff]
  intro x
  rw [T.downDegree_eq_card_children]
  rcases x with ⟨F, hF⟩
  have hsub : ∀ c : witnessLaminar4.Node,
      T.IsChild c ⟨F, hF⟩ →
      c.1 ∈ (if F = Finset.univ then ({({0, 1} : Finset (Fin 4)), {2, 3}} : Finset (Finset (Fin 4)))
        else if F = {0, 1} then {{0}, {1}}
        else if F = {2, 3} then {{2}, {3}}
        else ∅) := by
    rintro ⟨G, hG⟩ hch
    have hdesc : G ⊆ F := hch.desc
    have hne : G ≠ F := fun h ↦ hch.ne (Subtype.ext h)
    have hbet : ∀ H : Finset (Fin 4), H ∈ witnessLaminar4.family → G ⊆ H → H ⊆ F →
        H = G ∨ H = F := fun H hH h1 h2 ↦ by
      have h1' : T.desc ⟨G, hG⟩ ⟨H, hH⟩ := h1
      have h2' : T.desc ⟨H, hH⟩ ⟨F, hF⟩ := h2
      rcases hch.between h1' h2' with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    fin_cases hF <;> fin_cases hG
    all_goals
      first
      | exact (hne rfl).elim
      | (exfalso; revert hdesc; decide)
      | decide
      | (exfalso; have := hbet {0, 1} (by decide) (by decide) (by decide); revert this; decide)
      | (exfalso; have := hbet {2, 3} (by decide) (by decide) (by decide); revert this; decide)
  have hcard_img : (T.children ⟨F, hF⟩).card ≤
      ((T.children ⟨F, hF⟩).image Subtype.val).card := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
  refine hcard_img.trans ?_
  have hsub_fin : (T.children ⟨F, hF⟩).image Subtype.val ⊆
      (if F = Finset.univ then ({({0, 1} : Finset (Fin 4)), {2, 3}} : Finset (Finset (Fin 4)))
        else if F = {0, 1} then {{0}, {1}}
        else if F = {2, 3} then {{2}, {3}}
        else ∅) := by
    intro G hG
    rcases Finset.mem_image.1 hG with ⟨c, hc, rfl⟩
    exact hsub c (T.mem_children.1 hc)
  refine (Finset.card_le_card hsub_fin).trans ?_
  fin_cases hF <;> decide

/-- Joint non-vacuity witness for `thm_main`, `thm_main_overlay`, and `lem_backwardsDirection` on
the 7-node height-2 laminar system `witnessLaminar4`. -/
theorem witness_main_and_backwards :
    (∃ B, mainTransduction.Relates witnessLaminar4.toExtStructure B ∧
      Nonempty (ExtIso witnessLaminar4.laminarTree.toExtStructure B)) ∧
    (∃ B, mainOverlayTransduction.Relates witnessLaminar4.toExtStructure B ∧
      Nonempty (ExtIso (witnessLaminar4.toExtStructure.overlay
        witnessLaminar4.laminarTree.toExtStructure witnessLaminar4.leafEmb) B)) ∧
    (∃ τ : MSOTransduction descVocab setVocab,
      ∃ B, τ.Relates witnessLaminar4.laminarTree.toExtStructure B ∧
        Nonempty (ExtIso witnessLaminar4.toExtStructure B)) := by
  have hm := (thm_main.{0}).1 (Fin 4) witnessLaminar4
  have hov := (thm_main_overlay.{0}).2.1 (Fin 4) witnessLaminar4
  rcases hm.1 with ⟨Bm, hBm⟩
  rcases hov.1 with ⟨Bov, hBov⟩
  rcases lem_backwardsDirection.{0} with ⟨τb, hτb⟩
  rcases (hτb witnessLaminar4).1 with ⟨Bb, hBb⟩
  exact ⟨⟨Bm, hBm, hm.2 Bm hBm⟩, ⟨Bov, hBov, hov.2 Bov hBov⟩,
    ⟨τb, Bb, hBb, (hτb witnessLaminar4).2 Bb hBb⟩⟩

/-- Joint non-vacuity witness for `thm_simulateCounting` and `thm_bounded_d_counting` on
`witnessLaminar4`, verifying both a positive (even cardinality `2`) and negative (odd cardinality
`3`) subset of leaves. -/
theorem witness_counting_even_and_odd :
    (evenLeafFormula 2).Realize witnessLaminar4.laminarTree.toExtStructure Fin.elim0
      ![witnessLaminar4.leafEmb '' ({0, 2} : Set (Fin 4))] ∧
    ¬ (evenLeafFormula 2).Realize witnessLaminar4.laminarTree.toExtStructure Fin.elim0
      ![witnessLaminar4.leafEmb '' ({0, 1, 2} : Set (Fin 4))] ∧
    (∃ φ : MSOFormula setVocab 0 1,
      φ.Realize witnessLaminar4.toExtStructure Fin.elim0 ![({0, 2} : Set (Fin 4))] ∧
      ¬ φ.Realize witnessLaminar4.toExtStructure Fin.elim0 ![({0, 1, 2} : Set (Fin 4))]) := by
  have hdeg := witnessLaminar4_hasBoundedDownDegree
  have hleaf2 : ∀ x ∈ witnessLaminar4.leafEmb '' ({0, 2} : Set (Fin 4)),
      witnessLaminar4.laminarTree.IsLeaf x := by
    rintro _ ⟨u, _, rfl⟩; exact witnessLaminar4.isLeaf_leafEmb u
  have hleaf3 : ∀ x ∈ witnessLaminar4.leafEmb '' ({0, 1, 2} : Set (Fin 4)),
      witnessLaminar4.laminarTree.IsLeaf x := by
    rintro _ ⟨u, _, rfl⟩; exact witnessLaminar4.isLeaf_leafEmb u
  have hev2 : Even ({0, 2} : Set (Fin 4)).ncard := by
    have hcard : ({0, 2} : Set (Fin 4)).ncard = 2 := by
      have hfin : ({0, 2} : Set (Fin 4)) = (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        ext x; simp
      rw [hfin, Set.ncard_coe_finset]; decide
    rw [hcard]; exact ⟨1, rfl⟩
  have hodd3 : ¬ Even ({0, 1, 2} : Set (Fin 4)).ncard := by
    have hcard : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
      have hfin : ({0, 1, 2} : Set (Fin 4)) = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        ext x; simp
      rw [hfin, Set.ncard_coe_finset]; decide
    rw [hcard]; decide
  rcases thm_bounded_d_counting.{0} 2 with ⟨φ, hφ⟩
  refine ⟨?_, ?_, φ, (hφ witnessLaminar4 hdeg _).2 hev2,
    fun h ↦ hodd3 ((hφ witnessLaminar4 hdeg _).1 h)⟩
  · refine (thm_simulateCounting 2 witnessLaminar4.laminarTree hdeg _ hleaf2).2 ?_
    rwa [Set.ncard_image_of_injective _ witnessLaminar4.leafEmb.injective]
  · intro h
    have he := (thm_simulateCounting 2 witnessLaminar4.laminarTree hdeg _ hleaf3).1 h
    rw [Set.ncard_image_of_injective _ witnessLaminar4.leafEmb.injective] at he
    exact hodd3 he

/-! ### 2. Concrete 4-Vertex Graphs (`K₄`, `C₄`, `P₄`) for Partitive, Bipartitive, and Graph
Decompositions -/

/-- The complete graph `K₄` on `Fin 4`. -/
abbrev witnessK4 : SimpleGraph (Fin 4) := ⊤

/-- Boolean adjacency predicate for the 4-cycle `C₄` (`0—1—2—3—0`) on `Fin 4`. -/
@[expose] def witnessC4Adj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 0) || (u == 0 && v == 3)

/-- The 4-cycle `C₄` (`0—1—2—3—0`) on `Fin 4`. -/
@[expose] def witnessC4 : SimpleGraph (Fin 4) where
  Adj u v := witnessC4Adj u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

private local instance instDecWitnessC4 : DecidableRel witnessC4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (witnessC4Adj u v = true))

/-- Boolean adjacency predicate for the 4-path `P₄` (`0—1—2—3`) on `Fin 4`. -/
@[expose] def witnessP4Adj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2)

/-- The 4-path `P₄` (`0—1—2—3`) on `Fin 4`. -/
@[expose] def witnessP4 : SimpleGraph (Fin 4) where
  Adj u v := witnessP4Adj u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

/-- `witnessK4` is strongly connected, and `{0, 1}` and `{1, 2}` are genuinely overlapping modules
and genuinely crossing splits of `witnessK4`. -/
theorem witnessK4_partitive_and_bipartitive :
    let D := Digraph.ofSimpleGraph witnessK4
    have hcard : 2 ≤ Fintype.card (Fin 4) := by decide
    have hconn : D.IsStronglyConnected :=
      D.isStronglyConnected_iff.2 fun u v ↦ by
        by_cases huv : u = v
        · subst huv; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single huv
    Overlaps ({0, 1} : Finset (Fin 4)) {1, 2} ∧
    ({0, 1} : Finset (Fin 4)) ∈ D.moduleSystem.family ∧
    ({1, 2} : Finset (Fin 4)) ∈ D.moduleSystem.family ∧
    Finset.Crosses ({0, 1} : Finset (Fin 4)) {1, 2} ∧
    ({0, 1} : Finset (Fin 4)) ∈ (D.splitSystem hcard hconn).sides ∧
    ({1, 2} : Finset (Fin 4)) ∈ (D.splitSystem hcard hconn).sides ∧
    (∃ B, partitiveTransduction.Relates D.moduleSystem.toExtStructure B) ∧
    (∃ B, bipartitiveTransduction.Relates (D.splitSystem hcard hconn).toExtStructure B) := by
  intro D hcard hconn
  have hmod : ∀ S : Finset (Fin 4), S.Nonempty → S ∈ D.moduleSystem.family := fun S hne ↦ by
    rw [D.mem_moduleSystem_iff]
    refine ⟨Finset.coe_nonempty.2 hne, (D.isModule_iff _).2 fun v hv u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    have h1 : u₁ ≠ v := fun h ↦ hv (h ▸ hu₁)
    have h2 : u₂ ≠ v := fun h ↦ hv (h ▸ hu₂)
    exact ⟨iff_of_true h1.symm h2.symm, iff_of_true h1 h2⟩
  have hsp : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ Finset.univ →
      S ∈ (D.splitSystem hcard hconn).sides := fun S hne hneU ↦ by
    rw [D.mem_splitSystem_iff, D.isSplit_iff]
    refine ⟨Finset.coe_nonempty.2 hne, fun hU ↦ hneU (by
        ext x; simpa using congr_fun (congrArg Membership.mem hU) x),
      fun u₁ u₂ hu₁ _ v₁ v₂ _ hv₂ _ _ ↦ fun h ↦ hv₂ (h ▸ hu₁),
      fun u₁ u₂ hu₁ _ v₁ v₂ _ hv₂ _ _ ↦ fun h ↦ hv₂ (h.symm ▸ hu₁)⟩
  refine ⟨overlaps_iff.2 ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩⟩,
    hmod {0, 1} ⟨0, by decide⟩, hmod {1, 2} ⟨1, by decide⟩,
    Finset.crosses_def.2 ⟨⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩,
      ⟨2, by decide, by decide⟩, ⟨3, by decide, by decide⟩⟩,
    hsp {0, 1} ⟨0, by decide⟩ (by decide),
    hsp {1, 2} ⟨1, by decide⟩ (by decide),
    (cor_partitive D.moduleSystem).1,
    (cor_biPartitive (D.splitSystem hcard hconn)).1⟩

/-- `witnessC4` is a genuine 4-vertex cograph (`K₂ᶜ ⋈ K₂ᶜ`) with genuinely crossing bi-joins
`{0, 1}` and `{1, 2}`. -/
theorem witnessC4_cograph_and_bijoin :
    witnessC4.IsCograph ∧
    (Digraph.ofSimpleGraph witnessC4).IsDirectedCograph ∧
    Finset.Crosses ({0, 1} : Finset (Fin 4)) {1, 2} ∧
    IsBijoin witnessC4 (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∧
    IsBijoin witnessC4 (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
    (∃ B, cotreeTransduction.Relates (simpleGraphExtStructure witnessC4) B) ∧
    (∃ B, bijoinDecompTransduction.Relates (simpleGraphExtStructure witnessC4) B) := by
  have hc4_dir : (Digraph.ofSimpleGraph witnessC4).IsDirectedCograph := by
    let G0 : Digraph (Fin 1) := Digraph.ofSimpleGraph (⊥ : SimpleGraph (Fin 1))
    have h1 : G0.IsDirectedCograph := Digraph.IsDirectedCograph.of_subsingleton G0
    let E2 : Digraph (Fin 1 ⊕ Fin 1) := Digraph.disjointUnion G0 G0
    have hE2 : E2.IsDirectedCograph := Digraph.IsDirectedCograph.disjointUnion h1 h1
    let J4 : Digraph ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) := Digraph.seriesJoin E2 E2
    have hJ4 : J4.IsDirectedCograph := Digraph.IsDirectedCograph.seriesJoin hE2 hE2
    let e : ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ≃ Fin 4 :=
      { toFun
          | .inl (.inl _) => 0
          | .inl (.inr _) => 2
          | .inr (.inl _) => 1
          | .inr (.inr _) => 3
        invFun
          | 0 => .inl (.inl 0)
          | 1 => .inr (.inl 0)
          | 2 => .inl (.inr 0)
          | 3 => .inr (.inr 0)
        left_inv := fun x ↦ by
          rcases x with (a | a) | (a | a) <;> fin_cases a <;> rfl
        right_inv := fun x ↦ by fin_cases x <;> rfl }
    refine Digraph.IsDirectedCograph.of_iso ⟨e, fun x y ↦ ?_⟩ hJ4
    rcases x with (a | a) | (a | a) <;> rcases y with (b | b) | (b | b) <;>
      fin_cases a <;> fin_cases b <;>
      simp [e, J4, E2, G0, witnessC4, witnessC4Adj]
  have hc4_undir : witnessC4.IsCograph :=
    (isCograph_iff_ofSimpleGraph_isDirectedCograph witnessC4).2 hc4_dir
  have hbj01 : IsBijoin witnessC4 (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [isBijoin_iff_forall_two]
    refine ⟨⟨0, by decide⟩, fun hU ↦ by
        have : (2 : Fin 4) ∈ (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := hU ▸ Set.mem_univ 2
        revert this; decide,
      fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    fin_cases u₁ <;> fin_cases u₂
    all_goals
      first
      | (exfalso; revert hu₁; decide)
      | (exfalso; revert hu₂; decide)
      | (left; intro v hv; fin_cases v <;> first | (exfalso; revert hv; decide) | decide)
      | (right; intro v hv; fin_cases v <;> first | (exfalso; revert hv; decide) | decide)
  have hbj12 : IsBijoin witnessC4 (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [isBijoin_iff_forall_two]
    refine ⟨⟨1, by decide⟩, fun hU ↦ by
        have : (0 : Fin 4) ∈ (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := hU ▸ Set.mem_univ 0
        revert this; decide,
      fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    fin_cases u₁ <;> fin_cases u₂
    all_goals
      first
      | (exfalso; revert hu₁; decide)
      | (exfalso; revert hu₂; decide)
      | (left; intro v hv; fin_cases v <;> first | (exfalso; revert hv; decide) | decide)
      | (right; intro v hv; fin_cases v <;> first | (exfalso; revert hv; decide) | decide)
  exact ⟨hc4_undir, hc4_dir,
    Finset.crosses_def.2 ⟨⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩,
      ⟨2, by decide, by decide⟩, ⟨3, by decide, by decide⟩⟩,
    hbj01, hbj12,
    (cor_graphDecompositions_cotree_simple witnessC4 hc4_undir).2.1,
    (cor_graphDecompositions_bijoin witnessC4).1⟩

/-- Helper: `witnessP4` has no module of cardinality `2` or `3`. -/
private theorem witnessP4_no_nontrivial_module (S : Finset (Fin 4))
    (hcard2 : 2 ≤ S.card) (hcard3 : S.card ≤ 3) :
    ¬ (Digraph.ofSimpleGraph witnessP4).IsModule (S : Set (Fin 4)) := by
  intro hmod
  rw [(Digraph.ofSimpleGraph witnessP4).isModule_iff] at hmod
  have hnot_all : ¬ (∀ x : Fin 4, x ∈ S) := fun h ↦ by
    have hU : S = Finset.univ := Finset.eq_univ_iff_forall.2 h
    have : S.card = 4 := by rw [hU]; decide
    omega
  have hcard_ne1 : ∀ u : Fin 4, S ≠ {u} := fun u h ↦ by
    have : S.card = 1 := by rw [h, Finset.card_singleton]
    omega
  by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S
  · exact hnot_all fun x ↦ by fin_cases x <;> assumption
  · exact absurd ((hmod h3 h0 h2).1.2 (by decide : witnessP4Adj 3 2 = true))
      (by decide : ¬ witnessP4Adj 3 0 = true)
  · exact absurd ((hmod h2 h0 h1).1.2 (by decide : witnessP4Adj 2 1 = true))
      (by decide : ¬ witnessP4Adj 2 0 = true)
  · exact absurd ((hmod h2 h0 h1).1.2 (by decide : witnessP4Adj 2 1 = true))
      (by decide : ¬ witnessP4Adj 2 0 = true)
  · exact absurd ((hmod h1 h0 h3).1.1 (by decide : witnessP4Adj 1 0 = true))
      (by decide : ¬ witnessP4Adj 1 3 = true)
  · exact absurd ((hmod h3 h0 h2).1.2 (by decide : witnessP4Adj 3 2 = true))
      (by decide : ¬ witnessP4Adj 3 0 = true)
  · exact absurd ((hmod h1 h0 h3).1.1 (by decide : witnessP4Adj 1 0 = true))
      (by decide : ¬ witnessP4Adj 1 3 = true)
  · exact hcard_ne1 0 (by ext x; fin_cases x <;> simp [h0, h1, h2, h3])
  · exact absurd ((hmod h0 h1 h3).1.1 (by decide : witnessP4Adj 0 1 = true))
      (by decide : ¬ witnessP4Adj 0 3 = true)
  · exact absurd ((hmod h0 h1 h2).1.1 (by decide : witnessP4Adj 0 1 = true))
      (by decide : ¬ witnessP4Adj 0 2 = true)
  · exact absurd ((hmod h0 h1 h3).1.1 (by decide : witnessP4Adj 0 1 = true))
      (by decide : ¬ witnessP4Adj 0 3 = true)
  · exact hcard_ne1 1 (by ext x; fin_cases x <;> simp [h0, h1, h2, h3])
  · exact absurd ((hmod h1 h2 h3).1.1 (by decide : witnessP4Adj 1 2 = true))
      (by decide : ¬ witnessP4Adj 1 3 = true)
  · exact hcard_ne1 2 (by ext x; fin_cases x <;> simp [h0, h1, h2, h3])
  · exact hcard_ne1 3 (by ext x; fin_cases x <;> simp [h0, h1, h2, h3])
  · have hE : S = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hE] at hcard2; simp at hcard2

/-- `witnessP4` is strongly connected, has a nontrivial split `{0, 1}`, and is **not** a cograph
(demonstrating nontriviality of the cograph hypothesis in `cor_graphDecompositions_cotree` and
`cor_graphDecompositions`). -/
theorem witnessP4_not_cograph_and_decompositions :
    ¬ witnessP4.IsCograph ∧
    ¬ (Digraph.ofSimpleGraph witnessP4).IsDirectedCograph ∧
    (Digraph.ofSimpleGraph witnessP4).IsStronglyConnected ∧
    (Digraph.ofSimpleGraph witnessP4).IsSplit (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∧
    (∃ B, modularDecompTransduction.Relates (simpleGraphExtStructure witnessP4) B) ∧
    (∃ B, splitDecompTransduction.Relates (simpleGraphExtStructure witnessP4) B) := by
  let D := Digraph.ofSimpleGraph witnessP4
  have hnot_dir : ¬ D.IsDirectedCograph := by
    intro hdir
    have hnt : Nontrivial (Fin 4) := ⟨0, 1, by decide⟩
    obtain ⟨M, hM, hMne, hMneU, hMc⟩ := hdir.exists_module_split hnt
    classical
    let F : Finset (Fin 4) := Finset.univ.filter (· ∈ M)
    have hFM : (F : Set (Fin 4)) = M := by ext x; simp [F]
    have hFcM : ((Fᶜ : Finset (Fin 4)) : Set (Fin 4)) = Mᶜ := by rw [Finset.coe_compl, hFM]
    have hFpos : 1 ≤ F.card := Finset.card_pos.2 (Finset.coe_nonempty.1 (hFM.symm ▸ hMne))
    have hFlt : F.card ≤ 3 := by
      have hneU : F ≠ Finset.univ := fun h ↦ hMneU (by rw [← hFM, h, Finset.coe_univ])
      have hlt : F.card < (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.2 hneU)
      have : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      omega
    by_cases hF2 : 2 ≤ F.card
    · exact witnessP4_no_nontrivial_module F hF2 hFlt (hFM ▸ hM)
    · have hFc_card : Fᶜ.card = 3 := by
        have hsum := Finset.card_add_card_compl F
        have h4 : Fintype.card (Fin 4) = 4 := by decide
        omega
      exact witnessP4_no_nontrivial_module Fᶜ (by omega) (by omega) (hFcM ▸ hMc)
  have hnot_undir : ¬ witnessP4.IsCograph := fun h ↦
    hnot_dir ((isCograph_iff_ofSimpleGraph_isDirectedCograph witnessP4).1 h)
  have hconn : D.IsStronglyConnected := D.isStronglyConnected_iff.2 (by
    have h01 : Relation.ReflTransGen D.edge 0 1 :=
      Relation.ReflTransGen.single (by decide : witnessP4Adj 0 1 = true)
    have h10 : Relation.ReflTransGen D.edge 1 0 :=
      Relation.ReflTransGen.single (by decide : witnessP4Adj 1 0 = true)
    have h12 : Relation.ReflTransGen D.edge 1 2 :=
      Relation.ReflTransGen.single (by decide : witnessP4Adj 1 2 = true)
    have h21 : Relation.ReflTransGen D.edge 2 1 :=
      Relation.ReflTransGen.single (by decide : witnessP4Adj 2 1 = true)
    have h23 : Relation.ReflTransGen D.edge 2 3 :=
      Relation.ReflTransGen.single (by decide : witnessP4Adj 2 3 = true)
    have h32 : Relation.ReflTransGen D.edge 3 2 :=
      Relation.ReflTransGen.single (by decide : witnessP4Adj 3 2 = true)
    intro u v
    fin_cases u <;> fin_cases v
    · exact .refl
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
    · exact h10
    · exact .refl
    · exact h12
    · exact h12.trans h23
    · exact h21.trans h10
    · exact h21
    · exact .refl
    · exact h23
    · exact (h32.trans h21).trans h10
    · exact h32.trans h21
    · exact h32
    · exact .refl)
  have hsp01 : D.IsSplit (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [D.isSplit_iff]
    refine ⟨⟨0, by decide⟩, fun hU ↦ by
        have : (2 : Fin 4) ∈ (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := hU ▸ Set.mem_univ 2
        revert this; decide,
      fun u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂ h1 h2 ↦ ?_,
      fun u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂ h1 h2 ↦ ?_⟩
    · change witnessP4Adj u₁ v₁ = true at h1
      change witnessP4Adj u₂ v₂ = true at h2
      change witnessP4Adj u₁ v₂ = true
      fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;>
        first
        | (exfalso; revert hu₁; decide) | (exfalso; revert hu₂; decide)
        | (exfalso; revert hv₁; decide) | (exfalso; revert hv₂; decide)
        | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
        | decide
    · change witnessP4Adj v₁ u₁ = true at h1
      change witnessP4Adj v₂ u₂ = true at h2
      change witnessP4Adj v₂ u₁ = true
      fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;>
        first
        | (exfalso; revert hu₁; decide) | (exfalso; revert hu₂; decide)
        | (exfalso; revert hv₁; decide) | (exfalso; revert hv₂; decide)
        | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
        | decide
  exact ⟨hnot_undir, hnot_dir, hconn, hsp01,
    (cor_graphDecompositions_modular_simple witnessP4).1,
    (cor_graphDecompositions_split_simple witnessP4).1⟩

end Papers.arxiv_2512_02617
