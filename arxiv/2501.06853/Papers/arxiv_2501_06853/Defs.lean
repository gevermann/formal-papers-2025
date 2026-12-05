module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Marcelo
   Sales, Mathias Schacht, "Relative Tur\'an densities of ordered graphs", arXiv:2501.06853,
   https://arxiv.org/abs/2501.06853v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrderedGraph.TuranDensity
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.MetricSpace.Basic

/-!
# Relative Turán Densities of Ordered Graphs: Definitions, Bounds, and Ordered Blow-Ups

Foundational definitions and introductory bounds from `arXiv:2501.06853v1` (Christian Reiher,
Vojtěch Rödl, Marcelo Sales, and Mathias Schacht, *Relative Turán densities of ordered graphs*),
formalized on canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Unordered host-graph averaging**: every finite graph `G` admits an `F`-free spanning subgraph
   retaining at least `F.turanDensity * G.edgeSet.ncard` edges
   (`exists_free_subgraph_ge_turanDensity`), and no strictly larger constant holds across all
   complete host graphs (`exists_top_not_free_subgraph_ge_of_gt_turanDensity`).
2. **Relative Turán density of ordered graphs**: the predicate `IsRelativeTuranLowerBound` and its
   supremum `orderedRelativeTuranDensity`, attainment of the maximum for non-edgeless `F`
   (`isGreatest_orderedRelativeTuranDensity`), host-graph witness and upper-bound criteria, and
   monotonicity under ordered containment `⊑ₒ`.
3. **Comparison with ordered Turán density and ordered cliques**: the general upper bound
   `orderedRelativeTuranDensity F ≤ F.orderedTuranDensity` and equality `(r - 2) / (r - 1)` for
   complete ordered graphs on `r ≥ 2` vertices (`orderedRelativeTuranDensity_top`,
   `orderedRelativeTuranDensity_top_eq`).
4. **Longest monotone paths and layer-averaging lower bound**: maximum monotone-path edge length
   `maxMonotonePathEdges`, layered spanning subgraphs `orderedLayerSubgraph`, exact uniform
   averaging over vertex labelings into `Fin L`, and the universal lower bound
   `((maxMonotonePathEdges F : ℝ) - 1) / (2 * maxMonotonePathEdges F) ≤
   orderedRelativeTuranDensity F`.
5. **Ordered blow-ups**: the lexicographic blow-up `orderedBlowup F t` on `W ×ₗ Fin t`, canonical
   ordered containment `F ⊑ₒ orderedBlowup F t` for `t ≥ 1`, and exact edge count
   `t ^ 2 * F.edgeSet.ncard`.

## Main declarations

- **Unordered relative Turán property**: `exists_free_subgraph_ge_turanDensity`,
  `exists_top_not_free_subgraph_ge_of_gt_turanDensity`.
- **Ordered relative Turán density**: `IsRelativeTuranLowerBound`,
  `isRelativeTuranLowerBound_def`, `isRelativeTuranLowerBound_iff`,
  `isRelativeTuranLowerBound_iff_forall_linearOrder`, `orderedRelativeTuranDensity`,
  `orderedRelativeTuranDensity_def`, `isGreatest_orderedRelativeTuranDensity`,
  `orderedRelativeTuranDensity_nonneg`, `orderedRelativeTuranDensity_le_one`,
  `exists_orderedFree_subgraph_ge_orderedRelativeTuranDensity`,
  `orderedRelativeTuranDensity_le_of_host`, `orderedRelativeTuranDensity_mono`.
- **Ordered Turán comparison and cliques**:
  `orderedRelativeTuranDensity_le_orderedTuranDensity`, `orderedRelativeTuranDensity_top`,
  `orderedRelativeTuranDensity_top_eq`.
- **Monotone-path lower bound**: `maxMonotonePathEdges`, `maxMonotonePathEdges_def`,
  `one_le_maxMonotonePathEdges_of_ne_bot`, `pathGraph_isOrderedContained_maxMonotonePathEdges`,
  `maxMonotonePathEdges_pathGraph`, `orderedLayerSubgraph`, `orderedLayerSubgraph_def`,
  `orderedLayerSubgraph_adj`, `orderedLayerSubgraph_le`,
  `orderedFree_pathGraph_orderedLayerSubgraph`,
  `two_mul_sum_ncard_edgeSet_orderedLayerSubgraph`,
  `sum_ncard_edgeSet_orderedLayerSubgraph_div`, `exists_orderedLayerSubgraph_ncard_ge`,
  `div_two_mul_maxMonotonePathEdges_le_orderedRelativeTuranDensity`.
- **Ordered blow-ups**: `orderedBlowup`, `orderedBlowup_def`, `orderedBlowup_adj`,
  `isOrderedContained_orderedBlowup`, `ncard_edgeSet_orderedBlowup`.

## Source correspondence

Source file: `main.tex`:
- `\eqref{eq:1654}` (`main.tex` lines 315–322): `exists_free_subgraph_ge_turanDensity`,
  `exists_top_not_free_subgraph_ge_of_gt_turanDensity`.
- Definition 1.1 (`\label{dfn:pim}`, `main.tex` lines 352–357): `IsRelativeTuranLowerBound`,
  `isRelativeTuranLowerBound_iff_forall_linearOrder`, `orderedRelativeTuranDensity`,
  `isGreatest_orderedRelativeTuranDensity`,
  `exists_orderedFree_subgraph_ge_orderedRelativeTuranDensity`,
  `orderedRelativeTuranDensity_le_of_host`, `orderedRelativeTuranDensity_mono`.
- `\eqref{eq:ub}` and clique equality (`main.tex` lines 358–362):
  `orderedRelativeTuranDensity_le_orderedTuranDensity`, `orderedRelativeTuranDensity_top`,
  `orderedRelativeTuranDensity_top_eq`.
- `\eqref{eq:lb}` (`main.tex` lines 363–378): `maxMonotonePathEdges`, `orderedLayerSubgraph`,
  `orderedFree_pathGraph_orderedLayerSubgraph`, `sum_ncard_edgeSet_orderedLayerSubgraph_div`,
  `div_two_mul_maxMonotonePathEdges_le_orderedRelativeTuranDensity`.
- Ordered blow-up construction (`main.tex` lines 390–395): `orderedBlowup`,
  `isOrderedContained_orderedBlowup`, `ncard_edgeSet_orderedBlowup`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2501_06853

/-! ### 0. Internal edge-counting and order-transport helpers -/

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma two_mul_ncard_edgeSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = Nat.card { p : V × V // G.Adj p.1 p.2 } := by
  classical
  have := Fintype.ofFinite V
  rw [ncard_edgeSet_eq_card_edgeFinset, ← G.dart_card_eq_twice_card_edges,
    Nat.card_eq_fintype_card]
  exact Fintype.card_congr
    { toFun := fun (d : G.Dart) ↦ (⟨d.toProd, d.adj⟩ : { p : V × V // G.Adj p.1 p.2 })
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun d ↦ by cases d; rfl
      right_inv := fun p ↦ by cases p; rfl }

private lemma two_mul_ncard_edgeSet_eq_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = #(Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2) := by
  rw [two_mul_ncard_edgeSet, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma ncard_edgeSet_map_equiv {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G : SimpleGraph V₁) (e : V₁ ≃ V₂) :
    (G.map e).edgeSet.ncard = G.edgeSet.ncard := by
  have h2 : 2 * (G.map e).edgeSet.ncard = 2 * G.edgeSet.ncard := by
    rw [two_mul_ncard_edgeSet, two_mul_ncard_edgeSet]
    refine Nat.card_congr
      { toFun := fun p ↦ ⟨(e.symm p.1.1, e.symm p.1.2), ?_⟩
        invFun := fun q ↦ ⟨(e q.1.1, e q.1.2), ?_⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))
        right_inv := fun q ↦
          Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)) }
    · obtain ⟨_, a, b, hab, ha, hb⟩ := p.2
      rw [← ha, ← hb, e.symm_apply_apply, e.symm_apply_apply]
      exact hab
    · exact ⟨e.injective.ne q.2.ne, q.1.1, q.1.2, q.2, rfl, rfl⟩
  omega

private lemma free_bot_of_ne_bot {W V : Type*} {F : SimpleGraph W} (hF : F ≠ ⊥) :
    F.Free (⊥ : SimpleGraph V) := by
  rintro ⟨f⟩
  have hex : ∃ u v : W, F.Adj u v := by
    by_contra! hno
    exact hF (SimpleGraph.ext (funext₂ fun u v ↦ propext ⟨fun h ↦ (hno u v h).elim, False.elim⟩))
  obtain ⟨u, v, huv⟩ := hex
  exact f.toHom.map_adj huv

/-! ### 1. Unordered relative Turán property -/

private lemma exists_perm_apply_pair {α : Type*} {x y a b : α} (hxy : x ≠ y) (hab : a ≠ b) :
    ∃ τ : Equiv.Perm α, τ x = a ∧ τ y = b := by
  classical
  let τ₁ : Equiv.Perm α := Equiv.swap x a
  have hy' : τ₁ y ≠ a := by
    intro hEq
    apply hxy
    exact τ₁.injective (by simpa [τ₁] using hEq.symm)
  let τ₂ : Equiv.Perm α := Equiv.swap (τ₁ y) b
  refine ⟨τ₁.trans τ₂, ?_, ?_⟩
  · simp [τ₁, τ₂, Equiv.swap_apply_of_ne_of_ne hy'.symm hab]
  · simp [τ₂]

private lemma card_perm_adj_mul_choose_two {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {x y : Fin n} (hxy : x ≠ y) :
    n.choose 2 * #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ H.Adj (σ x) (σ y)) =
      #H.edgeFinset * Fintype.card (Equiv.Perm (Fin n)) := by
  let fiber (p : Fin n × Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦ σ x = p.1 ∧ σ y = p.2
  let K : ℕ := #(fiber (x, y))
  have hfib_card {p : Fin n × Fin n} (hp : p.1 ≠ p.2) : #(fiber p) = K := by
    obtain ⟨τ, hτx, hτy⟩ := exists_perm_apply_pair hxy hp
    refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨_, hxEq, hyEq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [Equiv.Perm.mul_apply, hxEq, ← hτx],
        by simp [Equiv.Perm.mul_apply, hyEq, ← hτy]⟩
    · intro σ₁ _ σ₂ _ hEq
      exact mul_left_cancel hEq
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨_, hxEq, hyEq⟩
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, inv_mul_cancel_left τ σ⟩
      · simp [Equiv.Perm.mul_apply, hxEq, hτx]
      · simp [Equiv.Perm.mul_apply, hyEq, hτy]
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n × Fin n))) fiber := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ hne ?_
    rcases Finset.mem_filter.mp h₁ with ⟨_, hx₁, hy₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨_, hx₂, hy₂⟩
    exact Prod.ext (hx₁.symm.trans hx₂) (hy₁.symm.trans hy₂)
  let topPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have htop_card : #topPairs = 2 * n.choose 2 := by
    have hEq := two_mul_ncard_edgeSet_eq_filter (⊤ : SimpleGraph (Fin n))
    have htop_e : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
      rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin]
    rw [htop_e] at hEq
    simpa only [topPairs, top_adj] using hEq.symm
  have huniv_eq : (Finset.univ : Finset (Equiv.Perm (Fin n))) = topPairs.biUnion fiber := by
    ext σ
    simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, topPairs, fiber, Finset.mem_filter]
    exact ⟨(σ x, σ y), ⟨trivial, σ.injective.ne hxy⟩, trivial, rfl, rfl⟩
  have hperm_card : Fintype.card (Equiv.Perm (Fin n)) = 2 * n.choose 2 * K := by
    rw [← Finset.card_univ, huniv_eq,
      Finset.card_biUnion (hdisj.subset (Finset.subset_univ _)),
      Finset.sum_congr rfl (fun p hp ↦ hfib_card (Finset.mem_filter.mp hp).2),
      Finset.sum_const, smul_eq_mul, htop_card]
  let hPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ H.Adj p.1 p.2
  have hh_card : #hPairs = 2 * #H.edgeFinset := by
    have hEq := two_mul_ncard_edgeSet_eq_filter H
    rw [ncard_edgeSet_eq_card_edgeFinset] at hEq
    exact hEq.symm
  have hfilt_eq :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ H.Adj (σ x) (σ y)) =
        hPairs.biUnion fiber := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hPairs, fiber]
    exact ⟨fun h ↦ ⟨(σ x, σ y), h, rfl, rfl⟩,
      fun ⟨p, hp, hxEq, hyEq⟩ ↦ hxEq.symm ▸ hyEq.symm ▸ hp⟩
  have hfilt_card :
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ H.Adj (σ x) (σ y)) =
        2 * #H.edgeFinset * K := by
    rw [hfilt_eq, Finset.card_biUnion (hdisj.subset (Finset.subset_univ _)),
      Finset.sum_congr rfl (fun p hp ↦ hfib_card (Finset.mem_filter.mp hp).2.ne),
      Finset.sum_const, smul_eq_mul, hh_card]
  rw [hfilt_card, hperm_card]
  ring

/-- For every non-edgeless simple graph `F` and every finite host graph `G`, there exists an
`F`-free spanning subgraph `G' ≤ G` retaining at least `F.turanDensity * G.edgeSet.ncard`
edges. -/
theorem exists_free_subgraph_ge_turanDensity {W V : Type*} [Finite V] (F : SimpleGraph W)
    (hF : F ≠ ⊥) (G : SimpleGraph V) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ F.Free G' ∧
      F.turanDensity * (G.edgeSet.ncard : ℝ) ≤ (G'.edgeSet.ncard : ℝ) := by
  classical
  have := Fintype.ofFinite V
  set n : ℕ := Fintype.card V
  by_cases hn : 2 ≤ n
  · have hFreeSet :
        ({ H : SimpleGraph (Fin n) | F.Free H }.toFinset :
          Finset (SimpleGraph (Fin n))).Nonempty :=
      ⟨⊥, Set.mem_toFinset.mpr (free_bot_of_ne_bot hF)⟩
    obtain ⟨H, hH_mem, hH_max⟩ :=
      Finset.exists_max_image _ (fun H : SimpleGraph (Fin n) ↦ #H.edgeFinset) hFreeSet
    have hH_free : F.Free H := Set.mem_toFinset.mp hH_mem
    have hH_ext : extremalNumber n F = #H.edgeFinset := by
      apply le_antisymm
      · have hle : (extremalNumber (Fintype.card (Fin n)) F : ℤ) ≤ (#H.edgeFinset : ℤ) := by
          rw [extremalNumber_le_iff_of_nonneg F (Int.natCast_nonneg #H.edgeFinset)]
          intro H' _ hfree'
          exact Int.ofNat_le.mpr (by convert hH_max H' (Set.mem_toFinset.mpr hfree'))
        simpa using Int.ofNat_le.mp hle
      · simpa using card_edgeFinset_le_extremalNumber hH_free
    let e₀ : V ≃ Fin n := Fintype.equivFin V
    let Gσ (σ : Equiv.Perm (Fin n)) : SimpleGraph V := G ⊓ H.comap (σ ∘ e₀)
    have hsum_twice :
        n.choose 2 * (2 * ∑ σ : Equiv.Perm (Fin n), #(Gσ σ).edgeFinset) =
          2 * (#G.edgeFinset * #H.edgeFinset * Fintype.card (Equiv.Perm (Fin n))) := by
      have h1 : 2 * ∑ σ : Equiv.Perm (Fin n), #(Gσ σ).edgeFinset =
          ∑ σ : Equiv.Perm (Fin n),
            #(Finset.univ.filter fun p : V × V ↦
              G.Adj p.1 p.2 ∧ H.Adj (σ (e₀ p.1)) (σ (e₀ p.2))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← ncard_edgeSet_eq_card_edgeFinset, two_mul_ncard_edgeSet_eq_filter]
        rfl
      have hswap :
          (∑ σ : Equiv.Perm (Fin n),
              #(Finset.univ.filter fun p : V × V ↦
                G.Adj p.1 p.2 ∧ H.Adj (σ (e₀ p.1)) (σ (e₀ p.2)))) =
            ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
              #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
                H.Adj (σ (e₀ p.1)) (σ (e₀ p.2))) := by
        simp_rw [Finset.card_filter, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : G.Adj p.1 p.2 <;> simp [hp]
      rw [h1, hswap, Finset.mul_sum]
      have heach :
          (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
              n.choose 2 * #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
                H.Adj (σ (e₀ p.1)) (σ (e₀ p.2)))) =
            (∑ _p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
              #H.edgeFinset * Fintype.card (Equiv.Perm (Fin n))) :=
        Finset.sum_congr rfl fun p hp ↦
          card_perm_adj_mul_choose_two H (e₀.injective.ne (Finset.mem_filter.mp hp).2.ne)
      rw [heach, Finset.sum_const, smul_eq_mul]
      have hGpairs : #(Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2) = 2 * #G.edgeFinset := by
        rw [← two_mul_ncard_edgeSet_eq_filter G, ncard_edgeSet_eq_card_edgeFinset]
      rw [hGpairs]
      ring
    have hsum :
        ∑ _σ : Equiv.Perm (Fin n), (#G.edgeFinset * #H.edgeFinset) ≤
          ∑ σ : Equiv.Perm (Fin n), n.choose 2 * #(Gσ σ).edgeFinset := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Finset.mul_sum]
      have hlin :
          2 * (Fintype.card (Equiv.Perm (Fin n)) * (#G.edgeFinset * #H.edgeFinset)) =
            2 * (n.choose 2 * ∑ σ : Equiv.Perm (Fin n), #(Gσ σ).edgeFinset) := by
        calc 2 * (Fintype.card (Equiv.Perm (Fin n)) * (#G.edgeFinset * #H.edgeFinset))
            = 2 * (#G.edgeFinset * #H.edgeFinset * Fintype.card (Equiv.Perm (Fin n))) := by ring
          _ = n.choose 2 * (2 * ∑ σ : Equiv.Perm (Fin n), #(Gσ σ).edgeFinset) := hsum_twice.symm
          _ = 2 * (n.choose 2 * ∑ σ : Equiv.Perm (Fin n), #(Gσ σ).edgeFinset) := by ring
      omega
    obtain ⟨σ, _, hσ_ge⟩ :=
      Finset.exists_le_of_sum_le ⟨Equiv.refl (Fin n), Finset.mem_univ _⟩ hsum
    refine ⟨Gσ σ, inf_le_left, ?_, ?_⟩
    · rintro ⟨f⟩
      refine hH_free ⟨⟨⟨fun w ↦ σ (e₀ (f w)), fun {u v} huv ↦ (f.toHom.map_adj huv).2⟩,
        fun u v hEq ↦ f.injective (e₀.injective (σ.injective hEq))⟩⟩
    · rw [ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset]
      have htd : F.turanDensity ≤ (extremalNumber n F : ℝ) / (n.choose 2 : ℝ) :=
        (isGLB_turanDensity F).1 ⟨n, hn, rfl⟩
      have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
        exact_mod_cast Nat.choose_pos hn
      have hσ_real :
          (#G.edgeFinset : ℝ) * (extremalNumber n F : ℝ) ≤
            (n.choose 2 : ℝ) * (#(Gσ σ).edgeFinset : ℝ) := by
        rw [hH_ext]
        exact_mod_cast hσ_ge
      calc F.turanDensity * (#G.edgeFinset : ℝ)
          ≤ ((extremalNumber n F : ℝ) / (n.choose 2 : ℝ)) * (#G.edgeFinset : ℝ) := by gcongr
        _ = ((#G.edgeFinset : ℝ) * (extremalNumber n F : ℝ)) / (n.choose 2 : ℝ) := by ring
        _ ≤ #(Gσ σ).edgeFinset := (div_le_iff₀ hch_pos).mpr (by linarith)
  · have hG_zero : G.edgeSet.ncard = 0 := by
      have h2 := two_mul_ncard_edgeSet G
      have hempty : IsEmpty { p : V × V // G.Adj p.1 p.2 } :=
        ⟨fun p ↦ by
          have hcard : 2 ≤ Fintype.card V :=
            Fintype.card_le_of_injective (fun i : Fin 2 ↦ if i.1 = 0 then p.1.1 else p.1.2)
              fun i j hij ↦ by
                fin_cases i <;> fin_cases j <;> simp_all [p.2.ne, p.2.ne.symm]
          omega⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hempty)] at h2
      omega
    exact ⟨⊥, bot_le, free_bot_of_ne_bot hF, by simp [hG_zero]⟩

/-- For any simple graph `F` and any constant `c > F.turanDensity`, some complete graph on
`n ≥ 2` vertices admits no `F`-free spanning subgraph with at least `c * n.choose 2` edges. -/
theorem exists_top_not_free_subgraph_ge_of_gt_turanDensity {W : Type*} (F : SimpleGraph W)
    {c : ℝ} (hc : F.turanDensity < c) :
    ∃ n : ℕ, 2 ≤ n ∧ ¬ ∃ G' : SimpleGraph (Fin n),
      G' ≤ ⊤ ∧ F.Free G' ∧
        c * ((⊤ : SimpleGraph (Fin n)).edgeSet.ncard : ℝ) ≤ (G'.edgeSet.ncard : ℝ) := by
  classical
  have hnot_lb :
      c ∉ lowerBounds
        { x : ℝ | ∃ n ∈ Set.Ici 2, (extremalNumber n F : ℝ) / (n.choose 2 : ℝ) = x } :=
    fun hlb ↦ not_le_of_gt hc ((isGLB_turanDensity F).2 hlb)
  rw [mem_lowerBounds] at hnot_lb
  push Not at hnot_lb
  obtain ⟨_, ⟨n, hn, rfl⟩, hlt⟩ := hnot_lb
  refine ⟨n, hn, ?_⟩
  rintro ⟨G', _, hfree, hge⟩
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  have htop : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
    rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  have hG' : G'.edgeSet.ncard ≤ extremalNumber n F := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    simpa using card_edgeFinset_le_extremalNumber hfree
  have h1 : (extremalNumber n F : ℝ) < c * (n.choose 2 : ℝ) := (div_lt_iff₀ hch_pos).mp hlt
  have h2 : (G'.edgeSet.ncard : ℝ) ≤ (extremalNumber n F : ℝ) := by exact_mod_cast hG'
  rw [htop] at hge
  linarith

/-! ### 2. Relative Turán density of ordered graphs -/

/-- A real number `varsigma ∈ [0, 1]` is a **relative Turán lower bound** for an ordered graph `F`
if every ordered graph `G` on `Fin n` contains an ordered `F`-free spanning subgraph `G' ≤ G`
with `varsigma * G.edgeSet.ncard ≤ G'.edgeSet.ncard`. -/
def IsRelativeTuranLowerBound {W : Type*} [Preorder W] (F : SimpleGraph W)
    (varsigma : ℝ) : Prop :=
  varsigma ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ G' : SimpleGraph (Fin n),
      G' ≤ G ∧ F.OrderedFree G' ∧ varsigma * (G.edgeSet.ncard : ℝ) ≤ (G'.edgeSet.ncard : ℝ)

/-- Definitional expansion of `IsRelativeTuranLowerBound`. -/
theorem isRelativeTuranLowerBound_def {W : Type*} [Preorder W] (F : SimpleGraph W)
    (varsigma : ℝ) :
    IsRelativeTuranLowerBound F varsigma =
      (varsigma ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ G' : SimpleGraph (Fin n),
          G' ≤ G ∧ F.OrderedFree G' ∧
            varsigma * (G.edgeSet.ncard : ℝ) ≤ (G'.edgeSet.ncard : ℝ)) := by
  rfl

/-- Unfolding equivalence for `IsRelativeTuranLowerBound`. -/
@[simp]
theorem isRelativeTuranLowerBound_iff {W : Type*} [Preorder W] {F : SimpleGraph W}
    {varsigma : ℝ} :
    IsRelativeTuranLowerBound F varsigma ↔
      varsigma ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ G' : SimpleGraph (Fin n),
          G' ≤ G ∧ F.OrderedFree G' ∧
            varsigma * (G.edgeSet.ncard : ℝ) ≤ (G'.edgeSet.ncard : ℝ) := by
  rfl

private lemma exists_orderedFree_subgraph_of_orderIso {W V₁ V₂ : Type*} [Preorder W]
    [Finite V₁] [Preorder V₁] [Finite V₂] [Preorder V₂] (F : SimpleGraph W) (e : V₁ ≃o V₂)
    (varsigma : ℝ) (G : SimpleGraph V₁)
    (h : ∃ G₂' : SimpleGraph V₂, G₂' ≤ G.map e.toEquiv ∧ F.OrderedFree G₂' ∧
      varsigma * ((G.map e.toEquiv).edgeSet.ncard : ℝ) ≤ (G₂'.edgeSet.ncard : ℝ)) :
    ∃ G₁' : SimpleGraph V₁, G₁' ≤ G ∧ F.OrderedFree G₁' ∧
      varsigma * (G.edgeSet.ncard : ℝ) ≤ (G₁'.edgeSet.ncard : ℝ) := by
  obtain ⟨G₂', hle₂, hfree₂, hcard₂⟩ := h
  refine ⟨G₂'.map e.symm.toEquiv, ?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := huv
    obtain ⟨_, a, b, hab, ha, hb⟩ := hle₂ hxy
    rw [← ha, ← hb]
    simpa using hab
  · exact (orderedFree_map_orderIso_iff e.symm).mpr hfree₂
  · rw [ncard_edgeSet_map_equiv G e.toEquiv] at hcard₂
    rw [ncard_edgeSet_map_equiv G₂' e.symm.toEquiv]
    exact hcard₂

/-- Quantifying over `Fin n` in `IsRelativeTuranLowerBound` is equivalent to quantifying over
all finite linearly ordered vertex types `V`. -/
theorem isRelativeTuranLowerBound_iff_forall_linearOrder.{u, v} {W : Type u} [Preorder W]
    (F : SimpleGraph W) (varsigma : ℝ) :
    IsRelativeTuranLowerBound F varsigma ↔
      varsigma ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ {V : Type v} [Finite V] [LinearOrder V] (G : SimpleGraph V),
          ∃ G' : SimpleGraph V, G' ≤ G ∧ F.OrderedFree G' ∧
            varsigma * (G.edgeSet.ncard : ℝ) ≤ (G'.edgeSet.ncard : ℝ) := by
  rw [isRelativeTuranLowerBound_iff]
  refine and_congr_right fun _ ↦ ⟨fun hfin V _ _ G ↦ ?_, fun hall n G ↦ ?_⟩
  · have := Fintype.ofFinite V
    let e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
    exact exists_orderedFree_subgraph_of_orderIso F e varsigma G (hfin _ (G.map e.toEquiv))
  · let instLO : LinearOrder (ULift.{v} (Fin n)) :=
      LinearOrder.lift' ULift.down ULift.down_injective
    let e : Fin n ≃o ULift.{v} (Fin n) :=
      { toEquiv := Equiv.ulift.symm
        map_rel_iff' := Iff.rfl }
    exact exists_orderedFree_subgraph_of_orderIso F e varsigma G (hall (G.map e.toEquiv))

/-- The **relative Turán density** `ρ(F)` of an ordered graph `F`: the supremum of all real
numbers `varsigma ∈ [0, 1]` such that every finite ordered graph `G` has an ordered `F`-free
spanning subgraph with at least `varsigma * G.edgeSet.ncard` edges. -/
noncomputable def orderedRelativeTuranDensity {W : Type*} [Preorder W]
    (F : SimpleGraph W) : ℝ :=
  sSup { varsigma : ℝ | IsRelativeTuranLowerBound F varsigma }

/-- Definitional expansion of `orderedRelativeTuranDensity`. -/
theorem orderedRelativeTuranDensity_def {W : Type*} [Preorder W] (F : SimpleGraph W) :
    orderedRelativeTuranDensity F =
      sSup { varsigma : ℝ | IsRelativeTuranLowerBound F varsigma } := by
  rfl

/-- For every non-edgeless ordered graph `F`, `orderedRelativeTuranDensity F` is the greatest
element of `{ varsigma | IsRelativeTuranLowerBound F varsigma }`. -/
theorem isGreatest_orderedRelativeTuranDensity {W : Type*} [Preorder W] {F : SimpleGraph W}
    (hF : F ≠ ⊥) :
    IsGreatest { varsigma : ℝ | IsRelativeTuranLowerBound F varsigma }
      (orderedRelativeTuranDensity F) := by
  classical
  set S : Set ℝ := { varsigma : ℝ | IsRelativeTuranLowerBound F varsigma }
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun n G ↦ ⟨⊥, bot_le, orderedFree_bot hF, ?_⟩⟩
    simp
  have hbdd : BddAbove S := ⟨1, fun _ hς ↦ hς.1.2⟩
  refine ⟨⟨⟨le_csSup hbdd h0S, csSup_le ⟨0, h0S⟩ fun _ hς ↦ hς.1.2⟩, fun n G ↦ ?_⟩,
    fun _ hς ↦ le_csSup hbdd hς⟩
  set M : Set ℕ :=
    { m : ℕ | ∃ (G' : SimpleGraph (Fin n)) (_ : Fintype G'.edgeSet),
      G' ≤ G ∧ F.OrderedFree G' ∧ #G'.edgeFinset = m }
  have hM_ne : M.Nonempty := ⟨0, ⊥, inferInstance, bot_le, orderedFree_bot hF, by simp⟩
  have hM_bdd : BddAbove M := ⟨n.choose 2, fun _ ⟨G', _, _, _, hm⟩ ↦ by
    subst hm
    have hle := Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr (le_top : G' ≤ ⊤))
    have htop : #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hEq : (@edgeFinset _ G' _).card = #G'.edgeFinset :=
      congrArg Finset.card (congrArg (@edgeFinset _ G') (Subsingleton.elim _ _))
    omega⟩
  obtain ⟨G₀, _, hG₀_le, hG₀_free, hG₀_card⟩ := Nat.sSup_mem hM_ne hM_bdd
  have hG₀_ext : G₀.edgeSet.ncard = orderedRelativeExtremalNumber G F := by
    have hEq : (@edgeFinset _ G₀ _).card = #G₀.edgeFinset :=
      congrArg Finset.card (congrArg (@edgeFinset _ G₀) (Subsingleton.elim _ _))
    rw [ncard_edgeSet_eq_card_edgeFinset, ← hEq, hG₀_card, orderedRelativeExtremalNumber_def]
  refine ⟨G₀, hG₀_le, hG₀_free, ?_⟩
  rw [orderedRelativeTuranDensity_def]
  rcases Nat.eq_zero_or_pos G.edgeSet.ncard with hG0 | hG_pos
  · simp [hG0]
  · have hpos_real : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by exact_mod_cast hG_pos
    rw [← le_div_iff₀ hpos_real]
    refine csSup_le ⟨0, h0S⟩ fun ς hς ↦ (le_div_iff₀ hpos_real).mpr ?_
    obtain ⟨G', hle', hfree', hcard'⟩ := hς.2 n G
    have hle_ext : G'.edgeSet.ncard ≤ orderedRelativeExtremalNumber G F := by
      rw [ncard_edgeSet_eq_card_edgeFinset]
      exact card_edgeFinset_le_orderedRelativeExtremalNumber hle' hfree'
    calc ς * (G.edgeSet.ncard : ℝ)
        ≤ (G'.edgeSet.ncard : ℝ) := hcard'
      _ ≤ (orderedRelativeExtremalNumber G F : ℝ) := by exact_mod_cast hle_ext
      _ = (G₀.edgeSet.ncard : ℝ) := by exact_mod_cast hG₀_ext.symm

/-- Relative Turán density is nonnegative for every ordered graph `F`. -/
theorem orderedRelativeTuranDensity_nonneg {W : Type*} [Preorder W] (F : SimpleGraph W) :
    0 ≤ orderedRelativeTuranDensity F :=
  Real.sSup_nonneg fun _ hς ↦ hς.1.1

/-- Relative Turán density is at most `1` for every ordered graph `F`. -/
theorem orderedRelativeTuranDensity_le_one {W : Type*} [Preorder W] (F : SimpleGraph W) :
    orderedRelativeTuranDensity F ≤ 1 :=
  Real.sSup_le (fun _ hς ↦ hς.1.2) zero_le_one

/-- Every finite linearly ordered host graph `G` admits an ordered `F`-free spanning subgraph
`G' ≤ G` retaining at least `orderedRelativeTuranDensity F * G.edgeSet.ncard` edges whenever
`F ≠ ⊥`. -/
theorem exists_orderedFree_subgraph_ge_orderedRelativeTuranDensity
    {W V : Type*} [Preorder W] [Finite V] [LinearOrder V] {F : SimpleGraph W} (hF : F ≠ ⊥)
    (G : SimpleGraph V) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ F.OrderedFree G' ∧
      orderedRelativeTuranDensity F * (G.edgeSet.ncard : ℝ) ≤ (G'.edgeSet.ncard : ℝ) :=
  ((isRelativeTuranLowerBound_iff_forall_linearOrder F _).mp
    (isGreatest_orderedRelativeTuranDensity hF).1).2 G

/-- Host-graph upper-bound principle: if `G` has at least one edge and every ordered `F`-free
spanning subgraph `G' ≤ G` has at most `c * G.edgeSet.ncard` edges (`c ≥ 0`), then
`orderedRelativeTuranDensity F ≤ c`. -/
theorem orderedRelativeTuranDensity_le_of_host
    {W V : Type*} [Preorder W] [Finite V] [LinearOrder V] (F : SimpleGraph W)
    (G : SimpleGraph V) (hG : 0 < G.edgeSet.ncard) {c : ℝ} (hc : 0 ≤ c)
    (hub : ∀ G' : SimpleGraph V, G' ≤ G → F.OrderedFree G' →
      (G'.edgeSet.ncard : ℝ) ≤ c * (G.edgeSet.ncard : ℝ)) :
    orderedRelativeTuranDensity F ≤ c := by
  refine Real.sSup_le (fun ς hς ↦ ?_) hc
  obtain ⟨G', hle', hfree', hge'⟩ :=
    ((isRelativeTuranLowerBound_iff_forall_linearOrder F ς).mp hς).2 G
  have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by exact_mod_cast hG
  exact le_of_mul_le_mul_right (hge'.trans (hub G' hle' hfree')) hpos

/-- Relative Turán density is monotone under ordered containment `F₁ ⊑ₒ F₂`. -/
theorem orderedRelativeTuranDensity_mono {W₁ W₂ : Type*} [Preorder W₁] [Preorder W₂]
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (h : F₁ ⊑ₒ F₂) :
    orderedRelativeTuranDensity F₁ ≤ orderedRelativeTuranDensity F₂ := by
  refine Real.sSup_le (fun ς hς ↦ ?_) (orderedRelativeTuranDensity_nonneg F₂)
  refine le_csSup ⟨1, fun _ h₂ ↦ h₂.1.2⟩ ⟨hς.1, fun n G ↦ ?_⟩
  obtain ⟨G', hle, hfree, hcard⟩ := hς.2 n G
  exact ⟨G', hle, h.orderedFree hfree, hcard⟩

/-! ### 3. Comparison with ordered Turán density and ordered cliques -/

/-- The relative Turán density never exceeds the ordered Turán density:
`orderedRelativeTuranDensity F ≤ F.orderedTuranDensity`. -/
theorem orderedRelativeTuranDensity_le_orderedTuranDensity {W : Type*} [Preorder W]
    (F : SimpleGraph W) :
    orderedRelativeTuranDensity F ≤ F.orderedTuranDensity := by
  classical
  refine (isGLB_orderedTuranDensity F).2 ?_
  rintro x ⟨n, hn, rfl⟩
  have htop : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
    rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  refine orderedRelativeTuranDensity_le_of_host F (⊤ : SimpleGraph (Fin n))
    (htop ▸ Nat.choose_pos hn) (by positivity) fun G' _ hfree ↦ ?_
  have hle : G'.edgeSet.ncard ≤ orderedTuranNumber n F := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    exact card_edgeFinset_le_orderedTuranNumber hfree
  have hch_ne : (n.choose 2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hn).ne'
  rw [htop, div_mul_cancel₀ _ hch_ne]
  exact_mod_cast hle

/-- For every `r ≥ 2`, the complete ordered graph `⊤` on `Fin r` has relative Turán density equal
to its ordered Turán density. -/
theorem orderedRelativeTuranDensity_top {r : ℕ} (hr : 2 ≤ r) :
    orderedRelativeTuranDensity (⊤ : SimpleGraph (Fin r)) =
      (⊤ : SimpleGraph (Fin r)).orderedTuranDensity := by
  set F : SimpleGraph (Fin r) := ⊤
  apply le_antisymm (orderedRelativeTuranDensity_le_orderedTuranDensity F)
  have hF_ne : F ≠ ⊥ := fun hbot ↦ by
    have hadj : F.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp [F, Fin.ext_iff]
    rw [hbot] at hadj
    exact hadj
  have heq_td : F.orderedTuranDensity = F.turanDensity :=
    tendsto_nhds_unique F.tendsto_orderedTuranDensity
      (by simpa only [F, orderedTuranNumber_top_eq_extremalNumber] using tendsto_turanDensity F)
  refine (isGreatest_orderedRelativeTuranDensity hF_ne).2 ?_
  refine ⟨⟨F.orderedTuranDensity_nonneg, F.orderedTuranDensity_le_one⟩, fun n G ↦ ?_⟩
  rw [heq_td]
  obtain ⟨G', hle, hfree, hcard⟩ := exists_free_subgraph_ge_turanDensity F hF_ne G
  exact ⟨G', hle, hfree.orderedFree, hcard⟩

/-- For every `r ≥ 2`, the complete ordered graph `⊤` on `Fin r` has relative Turán density
`(r - 2) / (r - 1)`. -/
theorem orderedRelativeTuranDensity_top_eq {r : ℕ} (hr : 2 ≤ r) :
    orderedRelativeTuranDensity (⊤ : SimpleGraph (Fin r)) = ((r : ℝ) - 2) / ((r : ℝ) - 1) := by
  rw [orderedRelativeTuranDensity_top hr, SimpleGraph.orderedTuranDensity_top hr]

/-! ### 4. Longest monotone path `maxMonotonePathEdges` and layer-averaging lower bound -/

/-- The maximum number of edges `ℓ(F)` of a monotone path `pathGraph (k + 1)` contained as an
ordered subgraph in `F` (`0` if none exists). -/
noncomputable def maxMonotonePathEdges {W : Type*} [Preorder W] (F : SimpleGraph W) : ℕ :=
  sSup { k : ℕ | SimpleGraph.pathGraph (k + 1) ⊑ₒ F }

/-- Definitional expansion of `maxMonotonePathEdges`. -/
theorem maxMonotonePathEdges_def {W : Type*} [Preorder W] (F : SimpleGraph W) :
    maxMonotonePathEdges F = sSup { k : ℕ | SimpleGraph.pathGraph (k + 1) ⊑ₒ F } := by
  rfl

private lemma bddAbove_monotonePathSet {W : Type*} [Finite W] [Preorder W] (F : SimpleGraph W) :
    BddAbove { k : ℕ | SimpleGraph.pathGraph (k + 1) ⊑ₒ F } := by
  have := Fintype.ofFinite W
  refine ⟨Fintype.card W, fun k ⟨f⟩ ↦ ?_⟩
  have hle := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_fin] at hle
  omega

private lemma one_mem_monotonePathSet_of_ne_bot {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (hF : F ≠ ⊥) : 1 ∈ { k : ℕ | SimpleGraph.pathGraph (k + 1) ⊑ₒ F } := by
  have hex : ∃ u v : W, F.Adj u v := by
    by_contra! hno
    exact hF (SimpleGraph.ext (funext₂ fun u v ↦ propext ⟨fun h ↦ (hno u v h).elim, False.elim⟩))
  obtain ⟨u, v, huv⟩ := hex
  have hlt_pair : ∃ a b : W, a < b ∧ F.Adj a b := by
    rcases lt_or_gt_of_ne huv.ne with hlt | hgt
    · exact ⟨u, v, hlt, huv⟩
    · exact ⟨v, u, hgt, huv.symm⟩
  obtain ⟨a, b, hab, hadj⟩ := hlt_pair
  refine ⟨OrderedCopy.ofStrictMono (fun i : Fin 2 ↦ if i.1 = 0 then a else b) ?_ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hadj.symm]

/-- Every finite linearly ordered non-edgeless graph `F` contains a monotone path of length at
least `1` edge. -/
theorem one_le_maxMonotonePathEdges_of_ne_bot {W : Type*} [Finite W] [LinearOrder W]
    {F : SimpleGraph W} (hF : F ≠ ⊥) : 1 ≤ maxMonotonePathEdges F :=
  le_csSup (bddAbove_monotonePathSet F) (one_mem_monotonePathSet_of_ne_bot hF)

/-- Every finite linearly ordered non-edgeless graph `F` contains an ordered copy of the monotone
path with `maxMonotonePathEdges F` edges. -/
theorem pathGraph_isOrderedContained_maxMonotonePathEdges {W : Type*} [Finite W] [LinearOrder W]
    {F : SimpleGraph W} (hF : F ≠ ⊥) :
    SimpleGraph.pathGraph (maxMonotonePathEdges F + 1) ⊑ₒ F :=
  Nat.sSup_mem ⟨1, one_mem_monotonePathSet_of_ne_bot hF⟩ (bddAbove_monotonePathSet F)

/-- The monotone path `pathGraph (k + 1)` has `maxMonotonePathEdges` equal to `k`. -/
@[simp]
theorem maxMonotonePathEdges_pathGraph (k : ℕ) :
    maxMonotonePathEdges (SimpleGraph.pathGraph (k + 1)) = k := by
  have hk_mem : k ∈ { m : ℕ | pathGraph (m + 1) ⊑ₒ pathGraph (k + 1) } :=
    IsOrderedContained.refl _
  apply le_antisymm
  · refine csSup_le ⟨k, hk_mem⟩ fun m ⟨f⟩ ↦ ?_
    have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hle
    omega
  · exact le_csSup (bddAbove_monotonePathSet _) hk_mem

/-- The layered spanning subgraph `G_φ` determined by a vertex labeling `φ : V → Fin L`, retaining
those edges `{x, y}` of `G` whose vertex order agrees strictly with the layer order under `φ`. -/
def orderedLayerSubgraph {V : Type*} [Preorder V] (G : SimpleGraph V) {L : ℕ}
    (φ : V → Fin L) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x < y ∧ φ x < φ y) ∨ (y < x ∧ φ y < φ x))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional expansion of `orderedLayerSubgraph`. -/
theorem orderedLayerSubgraph_def {V : Type*} [Preorder V] (G : SimpleGraph V) {L : ℕ}
    (φ : V → Fin L) :
    orderedLayerSubgraph G φ =
      { Adj := fun x y ↦ G.Adj x y ∧ ((x < y ∧ φ x < φ y) ∨ (y < x ∧ φ y < φ x))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := by
  rfl

/-- Adjacency characterization for `orderedLayerSubgraph`. -/
@[simp]
theorem orderedLayerSubgraph_adj {V : Type*} [Preorder V] (G : SimpleGraph V) {L : ℕ}
    (φ : V → Fin L) {x y : V} :
    (orderedLayerSubgraph G φ).Adj x y ↔
      G.Adj x y ∧ ((x < y ∧ φ x < φ y) ∨ (y < x ∧ φ y < φ x)) := by
  rfl

/-- Every layered subgraph `orderedLayerSubgraph G φ` is a spanning subgraph of `G`. -/
theorem orderedLayerSubgraph_le {V : Type*} [Preorder V] (G : SimpleGraph V) {L : ℕ}
    (φ : V → Fin L) : orderedLayerSubgraph G φ ≤ G :=
  fun _ _ h ↦ h.1

/-- For every `φ : V → Fin L`, the layered subgraph `orderedLayerSubgraph G φ` contains no
ordered copy of `pathGraph (L + 1)`. -/
theorem orderedFree_pathGraph_orderedLayerSubgraph {V : Type*} [Preorder V] (G : SimpleGraph V)
    {L : ℕ} (φ : V → Fin L) :
    (SimpleGraph.pathGraph (L + 1)).OrderedFree (orderedLayerSubgraph G φ) := by
  rintro ⟨f⟩
  let g : Fin (L + 1) → Fin L := fun i ↦ φ (f i)
  have hstep : ∀ (i : Fin (L + 1)) (hi : i.1 + 1 < L + 1), g i < g ⟨i.1 + 1, hi⟩ := by
    intro i hi
    let j : Fin (L + 1) := ⟨i.1 + 1, hi⟩
    have hij : i < j := by change i.1 < i.1 + 1; omega
    have hfij : f i < f j := f.strictMono hij
    have hadj : (orderedLayerSubgraph G φ).Adj (f i) (f j) :=
      f.map_adj (pathGraph_adj.mpr (Or.inl rfl))
    rcases hadj.2 with ⟨_, hφ⟩ | ⟨hji, _⟩
    · exact hφ
    · exact (lt_asymm hfij hji).elim
  have hg_mono : StrictMono g := by
    intro i j hij
    have hij_val : i.1 < j.1 := hij
    suffices h : ∀ d : ℕ, ∀ y : Fin (L + 1), y.1 = i.1 + d + 1 → g i < g y from
      h (j.1 - i.1 - 1) j (by omega)
    intro d
    induction d with
    | zero =>
      intro y hy
      rw [show y = ⟨i.1 + 1, by omega⟩ from Fin.ext hy]
      exact hstep i (by omega)
    | succ d ih =>
      intro y hy
      let y' : Fin (L + 1) := ⟨i.1 + d + 1, by omega⟩
      have hy'_val : y'.1 = i.1 + d + 1 := rfl
      have hEq : y = ⟨y'.1 + 1, by omega⟩ := Fin.ext (by omega)
      exact (ih y' rfl).trans (hEq ▸ hstep y' (by omega))
  have hcard := Fintype.card_le_of_injective g hg_mono.injective
  simp only [Fintype.card_fin] at hcard
  omega

private lemma two_mul_card_fin_lt (L : ℕ) :
    2 * #(Finset.univ.filter fun p : Fin L × Fin L ↦ p.1 < p.2) = L * (L - 1) := by
  let Slt : Finset (Fin L × Fin L) := Finset.univ.filter fun p ↦ p.1 < p.2
  let Sgt : Finset (Fin L × Fin L) := Finset.univ.filter fun p ↦ p.2 < p.1
  let Seq : Finset (Fin L × Fin L) := Finset.univ.filter fun p ↦ p.1 = p.2
  change 2 * #Slt = L * (L - 1)
  have hgt_eq : #Sgt = #Slt :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, p.swap_swap⟩)
  have heq_card : #Seq = L := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      |>.trans (Finset.card_fin L)
    · intro p₁ hp₁ p₂ hp₂ hEq
      exact Prod.ext hEq
        ((Finset.mem_filter.mp hp₁).2.symm.trans (hEq.trans (Finset.mem_filter.mp hp₂).2))
    · intro i _
      exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have huniv : (Finset.univ : Finset (Fin L × Fin L)) = (Slt ∪ Sgt) ∪ Seq := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Slt, Sgt, Seq, Finset.mem_filter, true_and,
      true_iff]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hd₁ : Disjoint Slt Sgt :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have hd₂ : Disjoint (Slt ∪ Sgt) Seq := by
    refine Finset.disjoint_left.mpr fun p hp hEq ↦ ?_
    have he := (Finset.mem_filter.mp hEq).2
    rcases Finset.mem_union.mp hp with h₁ | h₂
    · exact (Finset.mem_filter.mp h₁).2.ne he
    · exact (Finset.mem_filter.mp h₂).2.ne he.symm
  have htot : L * L = (#Slt + #Sgt) + #Seq := by
    have hc : #(Finset.univ : Finset (Fin L × Fin L)) = L * L := by simp
    rw [← hc, huniv, Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁]
  rw [hgt_eq, heq_card] at htot
  rcases L with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

private lemma two_mul_card_fun_apply_lt {V : Type*} [Fintype V] [DecidableEq V] (L : ℕ)
    {x y : V} (hxy : x ≠ y) :
    2 * L * #(Finset.univ.filter fun φ : V → Fin L ↦ φ x < φ y) =
      (L - 1) * L ^ Fintype.card V := by
  let R := { z : V // z ≠ x ∧ z ≠ y } → Fin L
  let splitEquiv : (V → Fin L) ≃ (Fin L × Fin L) × R :=
    { toFun := fun φ ↦ ((φ x, φ y), fun z ↦ φ z.1)
      invFun := fun q z ↦
        if hzx : z = x then q.1.1 else if hzy : z = y then q.1.2 else q.2 ⟨z, hzx, hzy⟩
      left_inv := fun φ ↦ by
        funext z
        by_cases hzx : z = x
        · subst hzx; simp
        · by_cases hzy : z = y
          · subst hzy; simp [hzx]
          · simp [hzx, hzy]
      right_inv := fun ⟨⟨a, b⟩, r⟩ ↦ by
        ext
        · simp
        · simp [hxy.symm]
        · rename_i z; simp [z.2.1, z.2.2] }
  have htot : L ^ Fintype.card V = L * L * Fintype.card R := by
    have hcard := Fintype.card_congr splitEquiv
    simpa [Fintype.card_pi, mul_assoc] using hcard
  let P := { p : Fin L × Fin L // p.1 < p.2 }
  have hfilt :
      #(Finset.univ.filter fun φ : V → Fin L ↦ φ x < φ y) =
        #(Finset.univ.filter fun p : Fin L × Fin L ↦ p.1 < p.2) * Fintype.card R := by
    have hbij : { φ : V → Fin L // φ x < φ y } ≃ P × R :=
      { toFun := fun φ ↦ (⟨(splitEquiv φ.1).1, φ.2⟩, (splitEquiv φ.1).2)
        invFun := fun q ↦
          ⟨splitEquiv.symm (q.1.1, q.2), by
            have h := congrArg Prod.fst (splitEquiv.apply_symm_apply (q.1.1, q.2))
            have hxEq : splitEquiv.symm (q.1.1, q.2) x = q.1.1.1 := congrArg Prod.fst h
            have hyEq : splitEquiv.symm (q.1.1, q.2) y = q.1.1.2 := congrArg Prod.snd h
            rw [hxEq, hyEq]
            exact q.1.2⟩
        left_inv := fun φ ↦ Subtype.ext (splitEquiv.symm_apply_apply φ.1)
        right_inv := fun q ↦ by
          rcases q with ⟨⟨ab, hab⟩, r⟩
          have h := splitEquiv.apply_symm_apply (ab, r)
          have h1 : (splitEquiv (splitEquiv.symm (ab, r))).1 = ab := congrArg Prod.fst h
          have h2 : (splitEquiv (splitEquiv.symm (ab, r))).2 = r := congrArg Prod.snd h
          exact Prod.ext (Subtype.ext h1) h2 }
    have hEq := Fintype.card_congr hbij
    simpa [P, Fintype.card_subtype, Fintype.card_prod] using hEq
  calc 2 * L * #(Finset.univ.filter fun φ : V → Fin L ↦ φ x < φ y)
      = L * (2 * #(Finset.univ.filter fun p : Fin L × Fin L ↦ p.1 < p.2)) * Fintype.card R := by
        rw [hfilt]; ring
    _ = L * (L * (L - 1)) * Fintype.card R := by rw [two_mul_card_fin_lt]
    _ = (L - 1) * (L * L * Fintype.card R) := by ring
    _ = (L - 1) * L ^ Fintype.card V := by rw [← htot]

/-- Exact sum of edge counts of `orderedLayerSubgraph G φ` over all vertex labelings
`φ : V → Fin L`. -/
theorem two_mul_sum_ncard_edgeSet_orderedLayerSubgraph {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (L : ℕ) :
    2 * L * ∑ φ : V → Fin L, (orderedLayerSubgraph G φ).edgeSet.ncard =
      (L - 1) * L ^ Fintype.card V * G.edgeSet.ncard := by
  classical
  have h2 :
      2 * (2 * L * ∑ φ : V → Fin L, (orderedLayerSubgraph G φ).edgeSet.ncard) =
        2 * ((L - 1) * L ^ Fintype.card V * G.edgeSet.ncard) := by
    have hLHS :
        2 * (2 * L * ∑ φ : V → Fin L, (orderedLayerSubgraph G φ).edgeSet.ncard) =
          2 * L * ∑ φ : V → Fin L,
            #(Finset.univ.filter fun p : V × V ↦ (orderedLayerSubgraph G φ).Adj p.1 p.2) := by
      have hsum :
          2 * ∑ φ : V → Fin L, (orderedLayerSubgraph G φ).edgeSet.ncard =
            ∑ φ : V → Fin L,
              #(Finset.univ.filter fun p : V × V ↦ (orderedLayerSubgraph G φ).Adj p.1 p.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun φ _ ↦
          two_mul_ncard_edgeSet_eq_filter (orderedLayerSubgraph G φ)
      calc 2 * (2 * L * ∑ φ : V → Fin L, (orderedLayerSubgraph G φ).edgeSet.ncard)
          = 2 * L * (2 * ∑ φ : V → Fin L, (orderedLayerSubgraph G φ).edgeSet.ncard) := by ring
        _ = _ := by rw [hsum]
    have hswap :
        (∑ φ : V → Fin L,
            #(Finset.univ.filter fun p : V × V ↦ (orderedLayerSubgraph G φ).Adj p.1 p.2)) =
          ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
            #(Finset.univ.filter fun φ : V → Fin L ↦
              (p.1 < p.2 ∧ φ p.1 < φ p.2) ∨ (p.2 < p.1 ∧ φ p.2 < φ p.1)) := by
      simp_rw [Finset.card_filter, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : G.Adj p.1 p.2 <;> simp [orderedLayerSubgraph_adj, hp]
    rw [hLHS, hswap, Finset.mul_sum]
    have heach :
        (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
            2 * L * #(Finset.univ.filter fun φ : V → Fin L ↦
              (p.1 < p.2 ∧ φ p.1 < φ p.2) ∨ (p.2 < p.1 ∧ φ p.2 < φ p.1))) =
          ∑ _p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
            (L - 1) * L ^ Fintype.card V := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      · have hcond :
            (Finset.univ.filter fun φ : V → Fin L ↦
                (p.1 < p.2 ∧ φ p.1 < φ p.2) ∨ (p.2 < p.1 ∧ φ p.2 < φ p.1)) =
              Finset.univ.filter fun φ : V → Fin L ↦ φ p.1 < φ p.2 := by
          ext φ; simp [hlt, not_lt_of_gt hlt]
        rw [hcond, two_mul_card_fun_apply_lt L hadj.ne]
      · have hcond :
            (Finset.univ.filter fun φ : V → Fin L ↦
                (p.1 < p.2 ∧ φ p.1 < φ p.2) ∨ (p.2 < p.1 ∧ φ p.2 < φ p.1)) =
              Finset.univ.filter fun φ : V → Fin L ↦ φ p.2 < φ p.1 := by
          ext φ; simp [hgt, not_lt_of_gt hgt]
        rw [hcond, two_mul_card_fun_apply_lt L hadj.ne.symm]
    rw [heach, Finset.sum_const, smul_eq_mul, ← two_mul_ncard_edgeSet_eq_filter G]
    ring
  omega

/-- Uniform-average edge count of `orderedLayerSubgraph G φ` over all maps `φ : V → Fin L` for
`L ≥ 1`. -/
theorem sum_ncard_edgeSet_orderedLayerSubgraph_div {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) {L : ℕ} (hL : 1 ≤ L) :
    (∑ φ : V → Fin L, ((orderedLayerSubgraph G φ).edgeSet.ncard : ℝ)) /
        ((L : ℝ) ^ Fintype.card V) =
      ((L : ℝ) - 1) / (2 * (L : ℝ)) * (G.edgeSet.ncard : ℝ) := by
  have hId := two_mul_sum_ncard_edgeSet_orderedLayerSubgraph G L
  have hCast :
      (2 : ℝ) * (L : ℝ) * ∑ φ : V → Fin L, ((orderedLayerSubgraph G φ).edgeSet.ncard : ℝ) =
        ((L : ℝ) - 1) * (L : ℝ) ^ Fintype.card V * (G.edgeSet.ncard : ℝ) := by
    have h := (congrArg (Nat.cast (R := ℝ)) hId)
    simpa [Nat.cast_sub hL, mul_assoc] using h
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpow_pos : (0 : ℝ) < (L : ℝ) ^ Fintype.card V := pow_pos hL_pos _
  rw [div_eq_iff hpow_pos.ne']
  have h2L_ne : (2 : ℝ) * (L : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2L_ne
  have hRHS :
      (2 : ℝ) * (L : ℝ) *
          (((L : ℝ) - 1) / (2 * (L : ℝ)) * (G.edgeSet.ncard : ℝ) *
            (L : ℝ) ^ Fintype.card V) =
        ((L : ℝ) - 1) * (L : ℝ) ^ Fintype.card V * (G.edgeSet.ncard : ℝ) := by
    field_simp [hL_pos.ne']
  linarith

/-- For every finite linearly ordered graph `G` and every `L ≥ 1`, some labeling `φ : V → Fin L`
yields a layered subgraph retaining at least `((L - 1) / (2 * L)) * G.edgeSet.ncard` edges. -/
theorem exists_orderedLayerSubgraph_ncard_ge {V : Type*} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) {L : ℕ} (hL : 1 ≤ L) :
    ∃ φ : V → Fin L,
      ((L : ℝ) - 1) / (2 * (L : ℝ)) * (G.edgeSet.ncard : ℝ) ≤
        ((orderedLayerSubgraph G φ).edgeSet.ncard : ℝ) := by
  have := Fintype.ofFinite V
  have hne : (Finset.univ : Finset (V → Fin L)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hL⟩, Finset.mem_univ _⟩
  have havg := sum_ncard_edgeSet_orderedLayerSubgraph_div G hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpow_pos : (0 : ℝ) < (L : ℝ) ^ Fintype.card V := pow_pos hL_pos _
  have hsum :
      ∑ _φ : V → Fin L, (((L : ℝ) - 1) / (2 * (L : ℝ)) * (G.edgeSet.ncard : ℝ)) ≤
        ∑ φ : V → Fin L, ((orderedLayerSubgraph G φ).edgeSet.ncard : ℝ) := by
    have hcard_fun :
        ((Finset.univ : Finset (V → Fin L)).card : ℝ) = (L : ℝ) ^ Fintype.card V := by
      simp [Fintype.card_pi]
    rw [Finset.sum_const, nsmul_eq_mul, hcard_fun]
    linarith [(div_eq_iff hpow_pos.ne').mp havg]
  obtain ⟨φ, _, hφ⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨φ, hφ⟩

/-- Universal monotone-path lower bound: for every finite linearly ordered non-edgeless graph `F`,
`((maxMonotonePathEdges F : ℝ) - 1) / (2 * maxMonotonePathEdges F) ≤
orderedRelativeTuranDensity F`. -/
theorem div_two_mul_maxMonotonePathEdges_le_orderedRelativeTuranDensity
    {W : Type*} [Finite W] [LinearOrder W] (F : SimpleGraph W) (hF : F ≠ ⊥) :
    ((maxMonotonePathEdges F : ℝ) - 1) / (2 * (maxMonotonePathEdges F : ℝ)) ≤
      orderedRelativeTuranDensity F := by
  set L : ℕ := maxMonotonePathEdges F
  have hL : 1 ≤ L := one_le_maxMonotonePathEdges_of_ne_bot hF
  have hsub : SimpleGraph.pathGraph (L + 1) ⊑ₒ F :=
    pathGraph_isOrderedContained_maxMonotonePathEdges hF
  refine (isGreatest_orderedRelativeTuranDensity hF).2 ⟨⟨?_, ?_⟩, fun n G ↦ ?_⟩
  · have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    exact div_nonneg (by linarith) (by positivity)
  · have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · obtain ⟨φ, hφ⟩ := exists_orderedLayerSubgraph_ncard_ge G hL
    exact ⟨orderedLayerSubgraph G φ, orderedLayerSubgraph_le G φ,
      hsub.orderedFree (orderedFree_pathGraph_orderedLayerSubgraph G φ), hφ⟩

/-! ### 5. Ordered blow-up `orderedBlowup` -/

/-- The **ordered `t`-blow-up** `F(t)` of a graph `F` on `W`: the simple graph on the
lexicographic product `W ×ₗ Fin t` in which `p` and `q` are adjacent iff their `W`-projections
are adjacent in `F`. -/
def orderedBlowup {W : Type*} (F : SimpleGraph W) (t : ℕ) : SimpleGraph (W ×ₗ Fin t) where
  Adj p q := F.Adj (ofLex p).1 (ofLex q).1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ F.loopless.irrefl _ h⟩

/-- Definitional expansion of `orderedBlowup`. -/
theorem orderedBlowup_def {W : Type*} (F : SimpleGraph W) (t : ℕ) :
    orderedBlowup F t =
      { Adj := fun p q : W ×ₗ Fin t ↦ F.Adj (ofLex p).1 (ofLex q).1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ F.loopless.irrefl _ h⟩ } := by
  rfl

/-- Adjacency characterization for `orderedBlowup`. -/
@[simp]
theorem orderedBlowup_adj {W : Type*} (F : SimpleGraph W) (t : ℕ) {p q : W ×ₗ Fin t} :
    (orderedBlowup F t).Adj p q ↔ F.Adj (ofLex p).1 (ofLex q).1 := by
  rfl

/-- For every `t ≥ 1`, `F` is contained as an ordered subgraph in `orderedBlowup F t`. -/
theorem isOrderedContained_orderedBlowup {W : Type*} [Preorder W] (F : SimpleGraph W)
    {t : ℕ} (ht : 1 ≤ t) : F ⊑ₒ orderedBlowup F t :=
  ⟨OrderedCopy.mk' (fun w : W ↦ toLex (w, (⟨0, ht⟩ : Fin t)))
    (fun _ _ hw ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inl hw))
    (fun hadj ↦ hadj)
    (fun _ _ hEq ↦ congrArg (fun p ↦ (ofLex p).1) hEq)⟩

/-- For every finite vertex type `W` and every `t : ℕ`, `orderedBlowup F t` has exactly
`t ^ 2 * F.edgeSet.ncard` edges. -/
theorem ncard_edgeSet_orderedBlowup {W : Type*} [Finite W] (F : SimpleGraph W) (t : ℕ) :
    (orderedBlowup F t).edgeSet.ncard = t ^ 2 * F.edgeSet.ncard := by
  have : Finite (W ×ₗ Fin t) := Finite.of_equiv (W × Fin t) toLex
  have h2 : 2 * (orderedBlowup F t).edgeSet.ncard = 2 * (t ^ 2 * F.edgeSet.ncard) := by
    rw [two_mul_ncard_edgeSet]
    let AdjPair := { p : (W ×ₗ Fin t) × (W ×ₗ Fin t) // (orderedBlowup F t).Adj p.1 p.2 }
    have hbij := Nat.card_congr
      { toFun := fun (p : AdjPair) ↦
          ((⟨((ofLex p.1.1).1, (ofLex p.1.2).1), p.2⟩ : { q : W × W // F.Adj q.1 q.2 }),
            (ofLex p.1.1).2, (ofLex p.1.2).2)
        invFun := fun ⟨q, i, j⟩ ↦ ⟨(toLex (q.1.1, i), toLex (q.1.2, j)), q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [hbij, Nat.card_prod, Nat.card_prod, Nat.card_fin, ← two_mul_ncard_edgeSet]
    ring
  omega

end Papers.arxiv_2501_06853
