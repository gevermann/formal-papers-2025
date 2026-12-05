module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu He, Jiaxi Nie, "Generalized
   Erdős-Rogers problems for hypergraphs", arXiv:2504.03138, https://arxiv.org/abs/2504.03138v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03138.ShadowDefs
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SubgraphContainment

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Upper Tail Bound and Polylogarithmic Erdős–Rogers Upper Bound for Non-Homomorphic Hypergraphs

This module formalizes Section 3 (`section:not homomorphic`) and Theorem 1.2
(`theorem:not homomorphic`) of He and Nie (`arXiv:2504.03138` / `arXiv:2504.03138v1`,
*Generalized Erdős–Rogers problems for hypergraphs*):

1. **Janson–Łuczak–Ruciński upper tail bridge (`jlr_subgraphContainment_upper_tail`)**:
   specialization of `SimpleGraph.binomialRandomMeasure_real_not_isContained_le_exp_min`
   corresponding to Theorem 3.1 (`theorem:probability of containment`).
2. **Coloring graphs and Claim 3.2 (`colorGraph`, `exists_edge_coloring_shadow_contained`)**:
   existence of an `l`-edge-coloring of $K_n$ in which every color class contains $\partial_2 F$
   on every subset of size at least $w / 2$, via a finite-counting pushforward to
   `SimpleGraph.binomialRandomMeasure`.
3. **Theorem 1.2 (`erdosRogersNumber_le_log_pow_alphaExp`)**: for $r \ge 3$, every $r$-graph $F$
   (with nonempty vertex set, matching the standing hypergraph convention), and every
   $2$-tightly connected $r$-graph $G$ not homomorphic to $F$,
   $f_{F, G}(n) \le c (\log n)^{\alpha_F}$ for large enough $n$, where $c > 0$ depends only on $F$.
   We also record `erdosRogersNumber_le_log_pow_alphaExp_of_edges_nonempty` (replacing vertex
   nonemptiness of $F$ by $E(G) \ne \emptyset$) and the degenerate empty-vertex/edgeless boundary
   witness `erdosRogersNumber_empty_empty_fin1`.

## Main declarations

- `Papers.arxiv_2504_03138.jlr_subgraphContainment_upper_tail`
- `Papers.arxiv_2504_03138.colorGraph`, `Papers.arxiv_2504_03138.colorGraph_adj_iff`
- `Papers.arxiv_2504_03138.exists_edge_coloring_shadow_contained`
- `Papers.arxiv_2504_03138.erdosRogersNumber_le_log_pow_alphaExp`
- `Papers.arxiv_2504_03138.erdosRogersNumber_le_log_pow_alphaExp_of_edges_nonempty`
- `Papers.arxiv_2504_03138.erdosRogersNumber_empty_empty_fin1`

## Source correspondence

- `main.tex`:
  - Theorem 3.1 (`theorem:probability of containment`, L218–L224):
    `jlr_subgraphContainment_upper_tail`.
  - Claim 3.2 (`claim:partialF containment`, L233–L252):
    `colorGraph`, `exists_edge_coloring_shadow_contained`.
  - Theorem 1.2 (`theorem:not homomorphic`, L125–L134, L227–L267):
    `erdosRogersNumber_le_log_pow_alphaExp`,
    `erdosRogersNumber_le_log_pow_alphaExp_of_edges_nonempty`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2504_03138

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.UniformHypergraph unitInterval
open scoped SimpleGraph

/-! ### 1. Theorem 3.1: JLR subgraph containment upper tail -/

section JLRBridge

/-- Janson–Łuczak–Ruciński upper tail bound for subgraph containment in
`SimpleGraph.binomialRandomMeasure`: for every nonempty-edge graph `F` on a finite vertex type `U`,
there exists `c > 0` depending only on `F` such that for all finite `V` with `|U| ≤ |V|` and
`p ∈ [0, 1]`, avoiding `F` has probability at most
`Real.exp (-c * minSubgraphExpectation F |V| p)`. -/
theorem jlr_subgraphContainment_upper_tail {U : Type*} [Fintype U]
    (F : SimpleGraph U) (hF : F.edgeSet.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V],
      Fintype.card U ≤ Fintype.card V → ∀ p : unitInterval,
        (SimpleGraph.binomialRandomMeasure V p).real {G : SimpleGraph V | ¬ F ⊑ G} ≤
          Real.exp (-c * SimpleGraph.minSubgraphExpectation F (Fintype.card V) p) :=
  SimpleGraph.binomialRandomMeasure_real_not_isContained_le_exp_min F hF

end JLRBridge

/-! ### 2. Coloring graphs and Claim 3.2 -/

section ColoringAndClaim

/-- The subgraph of `K_n` formed by all edges receiving color `t` under `β : Sym2 (Fin n) → Fin l`.
-/
def colorGraph {n l : ℕ} (β : Sym2 (Fin n) → Fin l) (t : Fin l) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | β e = t}

/-- Definitional expansion of `colorGraph`. -/
theorem colorGraph_def {n l : ℕ} (β : Sym2 (Fin n) → Fin l) (t : Fin l) :
    colorGraph β t = SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | β e = t} := by rfl

/-- Adjacency characterization for `colorGraph β t`. -/
@[simp]
theorem colorGraph_adj_iff {n l : ℕ} {β : Sym2 (Fin n) → Fin l} {t : Fin l} {u v : Fin n} :
    (colorGraph β t).Adj u v ↔ β s(u, v) = t ∧ u ≠ v := by
  simp [colorGraph_def, SimpleGraph.fromEdgeSet_adj]

private lemma preimage_fromEdgeSet_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] :
    SimpleGraph.fromEdgeSet ⁻¹' ({G₀} : Set (SimpleGraph V)) =
      {S : Set (Sym2 V) |
        ((G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ S ∧
        Disjoint ((((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)) \
          G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) S} := by
  ext S
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.subset_def,
    Finset.mem_coe, SimpleGraph.mem_edgeFinset, Set.disjoint_left, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl
    refine ⟨fun e he ↦ ?_, fun e he heS ↦ ?_⟩
    · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he
      exact he.1
    · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he
      have hne : u ≠ v := by simpa using he.1
      exact he.2 ⟨heS, hne⟩
  · rintro ⟨hB, hC⟩
    ext u v
    simp only [SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨huv, hne⟩
      by_contra hnot
      have hdiag : ¬ (s(u, v) : Sym2 V).IsDiag := by simpa using hne
      exact hC ⟨hdiag, fun hadj ↦ hnot ((SimpleGraph.mem_edgeSet (G := G₀)).mpr hadj)⟩ huv
    · intro hadj
      exact ⟨hB s(u, v) ((SimpleGraph.mem_edgeSet (G := G₀)).mpr hadj), G₀.ne_of_adj hadj⟩

private lemma binomialRandomMeasure_real_singleton {V : Type*} [Fintype V]
    (p : unitInterval) (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] :
    (SimpleGraph.binomialRandomMeasure V p).real {G₀} =
      (p : ℝ) ^ #G₀.edgeFinset *
        (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - #G₀.edgeFinset) := by
  classical
  let U₀ : Finset (Sym2 V) := Finset.univ.filter (¬ ·.IsDiag)
  have hU₀ : #U₀ = (Fintype.card V).choose 2 := by
    rw [← Fintype.card_of_subtype U₀ (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp [U₀]),
      Sym2.card_subtype_not_diag]
  have hBU₀ : G₀.edgeFinset ⊆ U₀ := fun e he ↦ by
    simpa [U₀] using G₀.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  have hBu : ((G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := fun e he ↦ by
    simpa using G₀.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  have hCu : ((U₀ \ G₀.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    intro e he
    simpa [U₀] using (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hdisj : Disjoint G₀.edgeFinset (U₀ \ G₀.edgeFinset) := disjoint_sdiff_self_right
  have hm : MeasurableSet ({G₀} : Set (SimpleGraph V)) := (Set.toFinite _).measurableSet
  rw [measureReal_def, SimpleGraph.binomialRandomMeasure_apply p hm,
    preimage_fromEdgeSet_singleton G₀, ← measureReal_def,
    setBernoulli_real_subset_inter_disjoint_finset p hBu hCu hdisj,
    Finset.card_sdiff_of_subset hBU₀, hU₀]

private lemma induce_colorGraph_eq_iff {n l : ℕ} (β : Sym2 (Fin n) → Fin l) (t : Fin l)
    (W : Finset (Fin n)) (G₀ : SimpleGraph ↥W) [DecidableRel G₀.Adj] :
    (colorGraph β t).induce W = G₀ ↔
      ∀ e ∈ (Finset.univ : Finset (Sym2 ↥W)).filter (¬ ·.IsDiag),
        (β (Sym2.map Subtype.val e) = t ↔ e ∈ G₀.edgeFinset) := by
  constructor
  · rintro rfl e he
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa using (Finset.mem_filter.mp he).2
    have hval : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    simp [SimpleGraph.mem_edgeFinset, colorGraph_adj_iff, hval]
  · intro h
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have hdiag : s(u, v) ∈ (Finset.univ : Finset (Sym2 ↥W)).filter (¬ ·.IsDiag) := by
        simpa using huv
      have heq := h s(u, v) hdiag
      have hval : u.1 ≠ v.1 := fun h1 ↦ huv (Subtype.ext h1)
      simpa [SimpleGraph.mem_edgeFinset, colorGraph_adj_iff, hval] using heq

private lemma card_filter_colorGraph_induce_singleton {n l : ℕ} (hl : 1 ≤ l)
    (W : Finset (Fin n)) (t : Fin l) (G₀ : SimpleGraph ↥W) [DecidableRel G₀.Adj] :
    (Nat.card {β : Sym2 (Fin n) → Fin l // (colorGraph β t).induce W = G₀} : ℝ) /
      ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) =
      (1 / (l : ℝ)) ^ #G₀.edgeFinset *
        (1 - 1 / (l : ℝ)) ^ ((Fintype.card ↥W).choose 2 - #G₀.edgeFinset) := by
  classical
  let U₀ : Finset (Sym2 ↥W) := Finset.univ.filter (¬ ·.IsDiag)
  let ι : Sym2 ↥W → Sym2 (Fin n) := Sym2.map Subtype.val
  have hι : Function.Injective ι := Sym2.map.injective Subtype.val_injective
  let A : Finset (Sym2 (Fin n)) := U₀.image ι
  have hU₀ : #U₀ = (Fintype.card ↥W).choose 2 := by
    rw [← Fintype.card_of_subtype U₀ (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp [U₀]),
      Sym2.card_subtype_not_diag]
  have hBU₀ : G₀.edgeFinset ⊆ U₀ := fun e he ↦ by
    simpa [U₀] using G₀.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  let GoodSub := {f : ↥U₀ → Fin l // ∀ e : ↥U₀, f e = t ↔ e.1 ∈ G₀.edgeFinset}
  let GoodFull := {β : Sym2 (Fin n) → Fin l // (colorGraph β t).induce W = G₀}
  let equiv1 : GoodFull ≃ GoodSub × (↥Aᶜ → Fin l) :=
    { toFun := fun β ↦
        (⟨fun e ↦ β.1 (ι e.1), fun e ↦
          (induce_colorGraph_eq_iff β.1 t W G₀).mp β.2 e.1 e.2⟩,
         fun x ↦ β.1 x.1)
      invFun := fun ⟨f, g⟩ ↦
        ⟨fun x ↦ if hx : x ∈ A then
            f.1 ⟨Classical.choose (Finset.mem_image.mp hx),
              (Classical.choose_spec (Finset.mem_image.mp hx)).1⟩
          else g ⟨x, Finset.mem_compl.mpr hx⟩,
         (induce_colorGraph_eq_iff _ t W G₀).mpr fun e he ↦ by
          have hxA : ι e ∈ A := Finset.mem_image_of_mem ι he
          rw [dite_eq_left hxA]
          have hspec := Classical.choose_spec (Finset.mem_image.mp hxA)
          have heq : Classical.choose (Finset.mem_image.mp hxA) = e := hι hspec.2
          have hsub : (⟨Classical.choose (Finset.mem_image.mp hxA), hspec.1⟩ : ↥U₀) =
              ⟨e, he⟩ := Subtype.ext heq
          rw [hsub]
          exact f.2 ⟨e, he⟩⟩
      left_inv := fun β ↦ Subtype.ext <| funext fun x ↦ by
        by_cases hx : x ∈ A
        · simp only [hx, ↓reduceDIte]
          exact congrArg β.1 (Classical.choose_spec (Finset.mem_image.mp hx)).2
        · simp [hx]
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext (Subtype.ext <| funext fun e ↦ by
        have hxA : ι e.1 ∈ A := Finset.mem_image_of_mem ι e.2
        dsimp only
        rw [dite_eq_left hxA]
        have heq : Classical.choose (Finset.mem_image.mp hxA) = e.1 :=
          hι (Classical.choose_spec (Finset.mem_image.mp hxA)).2
        exact congrArg f.1 (Subtype.ext heq)) (funext fun x ↦ by
          have hx : x.1 ∉ A := Finset.mem_compl.mp x.2
          simp [hx]) }
  let equiv2 : GoodSub ≃ (↥(U₀ \ G₀.edgeFinset) → {c : Fin l // c ≠ t}) :=
    { toFun := fun f e ↦
        ⟨f.1 ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩, fun h ↦
          (Finset.mem_sdiff.mp e.2).2 ((f.2 ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩).mp h)⟩
      invFun := fun g ↦
        ⟨fun e ↦ if he : e.1 ∈ G₀.edgeFinset then t
          else (g ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, he⟩⟩).1,
         fun e ↦ by
          by_cases he : e.1 ∈ G₀.edgeFinset
          · simp [he]
          · simp [he, (g ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, he⟩⟩).2]⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun e ↦ by
        by_cases he : e.1 ∈ G₀.edgeFinset
        · simp [he, (f.2 e).mpr he]
        · simp [he]
      right_inv := fun g ↦ funext fun e ↦ by
        have hnot : e.1 ∉ G₀.edgeFinset := (Finset.mem_sdiff.mp e.2).2
        simp [hnot] }
  have hcard_filt :
      Nat.card {β : Sym2 (Fin n) → Fin l // (colorGraph β t).induce W = G₀} =
        (l - 1) ^ (#U₀ - #G₀.edgeFinset) * l ^ #(Aᶜ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr equiv1, Fintype.card_prod,
      Fintype.card_congr equiv2, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_subtype_eq t, Fintype.card_fin,
      Finset.card_sdiff_of_subset hBU₀]
  have hsum_card : #U₀ + #(Aᶜ) = Fintype.card (Sym2 (Fin n)) := by
    have hA : #A = #U₀ := Finset.card_image_of_injective U₀ hι
    rw [← hA, Finset.card_add_card_compl]
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hsub_cast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub hl, Nat.cast_one]
  have hcard_le : #G₀.edgeFinset ≤ #U₀ := Finset.card_le_card hBU₀
  have hsplit : #G₀.edgeFinset + (#U₀ - #G₀.edgeFinset) = #U₀ :=
    Nat.add_sub_cancel' hcard_le
  rw [hcard_filt, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hsub_cast, hU₀]
  have h1l : (1 - 1 / (l : ℝ)) = ((l : ℝ) - 1) / (l : ℝ) := by field_simp
  rw [h1l, div_pow, div_pow, one_pow, div_mul_div_comm, one_mul,
    ← pow_add, ← hU₀, hsplit, ← hsum_card, pow_add,
    mul_div_mul_right _ _ (pow_ne_zero _ hl_pos.ne')]

private lemma card_filter_colorGraph_induce_eq {n l : ℕ} (hl : 1 ≤ l)
    (W : Finset (Fin n)) (t : Fin l) (P : SimpleGraph ↥W → Prop) :
    (Nat.card {β : Sym2 (Fin n) → Fin l // P ((colorGraph β t).induce W)} : ℝ) /
      ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) =
      (SimpleGraph.binomialRandomMeasure (↥W)
        ⟨1 / (l : ℝ), by positivity,
          div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)⟩).real
        {G : SimpleGraph ↥W | P G} := by
  classical
  let p : unitInterval := ⟨1 / (l : ℝ), by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)⟩
  let S : Finset (SimpleGraph ↥W) := Finset.univ.filter P
  have hLHS :
      (Nat.card {β : Sym2 (Fin n) → Fin l // P ((colorGraph β t).induce W)} : ℝ) /
        ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) =
        ∑ G₀ ∈ S, (Nat.card {β : Sym2 (Fin n) → Fin l // (colorGraph β t).induce W = G₀} : ℝ) /
          ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) := by
    rw [← Finset.sum_div]
    congr 1
    have hcard_lhs :
        Nat.card {β : Sym2 (Fin n) → Fin l // P ((colorGraph β t).induce W)} =
          #((Finset.univ : Finset (Sym2 (Fin n) → Fin l)).filter
            fun β ↦ P ((colorGraph β t).induce W)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfib : #((Finset.univ : Finset (Sym2 (Fin n) → Fin l)).filter
          fun β ↦ P ((colorGraph β t).induce W)) =
        ∑ G₀ ∈ S, #(((Finset.univ : Finset (Sym2 (Fin n) → Fin l)).filter
          fun β ↦ P ((colorGraph β t).induce W)).filter
            fun β ↦ (colorGraph β t).induce W = G₀) := by
      refine Finset.card_eq_sum_card_fiberwise fun β hβ ↦ ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hβ).2⟩
    rw [hcard_lhs, hfib]
    push_cast
    refine Finset.sum_congr rfl fun G₀ hG₀ ↦ ?_
    congr 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hG₀).2, h⟩⟩
  have hRHS : (SimpleGraph.binomialRandomMeasure (↥W) p).real {G : SimpleGraph ↥W | P G} =
      ∑ G₀ ∈ S, (SimpleGraph.binomialRandomMeasure (↥W) p).real {G₀} := by
    have hset : ({G : SimpleGraph ↥W | P G} : Set (SimpleGraph ↥W)) =
        ⋃ G₀ ∈ S, ({G₀} : Set (SimpleGraph ↥W)) := by
      ext G
      simp [S]
    rw [hset, measureReal_biUnion_finset (fun G₁ _ G₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun G₀ _ ↦ (Set.toFinite _).measurableSet)]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun G₀ _ ↦ ?_
  rw [card_filter_colorGraph_induce_singleton hl W t G₀, binomialRandomMeasure_real_singleton p G₀]

private lemma isContained_induce_of_subset {V : Type*} {G : SimpleGraph V}
    {W' W : Finset V} (hsub : W' ⊆ W) :
    G.induce W' ⊑ G.induce W := by
  let f : G.induce W' →g G.induce W :=
    { toFun := fun x ↦ ⟨x.1, hsub x.2⟩
      map_rel' := fun h ↦ h }
  exact SimpleGraph.Hom.toCopy f
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥W → V) h)) |>.isContained

private lemma union_bound_bad_colorings {r n l w₀ : ℕ} {U_F : Type*} [Fintype U_F]
    (F : UniformHypergraph r U_F) (hF : (shadowGraph F).edgeSet.Nonempty) (hl : 1 ≤ l)
    {c_jlr : ℝ}
    (hJLR : ∀ {V : Type} [Fintype V],
      Fintype.card U_F ≤ Fintype.card V → ∀ p : unitInterval,
        (SimpleGraph.binomialRandomMeasure V p).real {G : SimpleGraph V | ¬ shadowGraph F ⊑ G} ≤
          Real.exp (-c_jlr * SimpleGraph.minSubgraphExpectation (shadowGraph F) (Fintype.card V) p))
    (hw₀ : Fintype.card U_F ≤ w₀)
    (hprod : ∀ H : (shadowGraph F).Subgraph, H.edgeSet.Nonempty →
      (l : ℝ) * (n.choose w₀ : ℝ) *
        Real.exp (-c_jlr * ((w₀ : ℝ) ^ H.verts.ncard * (1 / (l : ℝ)) ^ H.edgeSet.ncard)) < 1) :
    ∃ β : Sym2 (Fin n) → Fin l, ∀ (t : Fin l) (W : Finset (Fin n)),
      w₀ ≤ #W → shadowGraph F ⊑ ((colorGraph β t).induce W) := by
  classical
  by_cases hwn : n < w₀
  · refine ⟨fun _ ↦ ⟨0, hl⟩, fun t W hW ↦ ?_⟩
    exfalso
    have hle : #W ≤ n := (Finset.card_le_univ W).trans_eq (Fintype.card_fin n)
    omega
  · push Not at hwn
    let p : unitInterval := ⟨1 / (l : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)⟩
    let Wset : Finset (Finset (Fin n)) := Finset.univ.powersetCard w₀
    let badPair : Fin l × Finset (Fin n) → Finset (Sym2 (Fin n) → Fin l) := fun ⟨t, W⟩ ↦
      Finset.univ.filter fun β ↦ ¬ shadowGraph F ⊑ ((colorGraph β t).induce W)
    let bad : Finset (Sym2 (Fin n) → Fin l) :=
      ((Finset.univ : Finset (Fin l)) ×ˢ Wset).biUnion badPair
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have htot_pos : (0 : ℝ) < (l : ℝ) ^ Fintype.card (Sym2 (Fin n)) := by positivity
    have hpair_le : ∀ t : Fin l, ∀ W ∈ Wset,
        (#(badPair (t, W)) : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) *
          ((l : ℝ) * (n.choose w₀ : ℝ)) < 1 := by
      intro t W hW
      have hWcard : Fintype.card ↥W = w₀ := by
        rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hW).2]
      have hcard_eq :
          (#(badPair (t, W)) : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) =
            (SimpleGraph.binomialRandomMeasure (↥W) p).real
              {G : SimpleGraph ↥W | ¬ shadowGraph F ⊑ G} := by
        have h1 : #(badPair (t, W)) =
            Nat.card {β : Sym2 (Fin n) → Fin l //
              ¬ shadowGraph F ⊑ ((colorGraph β t).induce (W : Set (Fin n)))} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [h1]
        exact card_filter_colorGraph_induce_eq hl W t (fun G ↦ ¬ shadowGraph F ⊑ G)
      have hj := hJLR (V := ↥W) (hWcard.symm ▸ hw₀) p
      rw [hWcard] at hj
      obtain ⟨H, hH, hmin⟩ := SimpleGraph.exists_subgraph_eq_minSubgraphExpectation
        (shadowGraph F) w₀ p hF
      rw [hmin] at hj
      have hprob_le : (#(badPair (t, W)) : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) ≤
          Real.exp (-c_jlr * ((w₀ : ℝ) ^ H.verts.ncard * (1 / (l : ℝ)) ^ H.edgeSet.ncard)) :=
        hcard_eq.trans_le hj
      have hln_nn : 0 ≤ (l : ℝ) * (n.choose w₀ : ℝ) := by positivity
      have hcomm : (#(badPair (t, W)) : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) *
          ((l : ℝ) * (n.choose w₀ : ℝ)) =
          ((l : ℝ) * (n.choose w₀ : ℝ)) *
            ((#(badPair (t, W)) : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n)))) := mul_comm _ _
      rw [hcomm]
      exact (mul_le_mul_of_nonneg_left hprob_le hln_nn).trans_lt (hprod H hH)
    have hbad_lt : (#bad : ℝ) < (l : ℝ) ^ Fintype.card (Sym2 (Fin n)) := by
      have hcard_le : #bad ≤ ∑ x ∈ (Finset.univ : Finset (Fin l)) ×ˢ Wset, #(badPair x) :=
        Finset.card_biUnion_le
      have hWset_card : #Wset = n.choose w₀ := by
        simp [Wset, Fintype.card_fin]
      by_cases hchoose0 : n.choose w₀ = 0
      · exfalso
        exact Nat.not_lt.mpr hwn (Nat.choose_eq_zero_iff.mp hchoose0)
      · have hln_pos : (0 : ℝ) < (l : ℝ) * (n.choose w₀ : ℝ) := by
          have : 0 < n.choose w₀ := Nat.pos_of_ne_zero hchoose0
          positivity
        have hw₀n : w₀ ≤ #(Finset.univ : Finset (Fin n)) := by simpa using hwn
        have hWset_ne : Wset.Nonempty := by
          obtain ⟨W₀, -, hW₀⟩ := Finset.exists_subset_card_eq hw₀n
          exact ⟨W₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW₀⟩⟩
        have hsum_lt :
            (∑ x ∈ (Finset.univ : Finset (Fin l)) ×ˢ Wset,
              (#(badPair x) : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n)))) < 1 := by
          have hpair_lt' : ∀ x ∈ (Finset.univ : Finset (Fin l)) ×ˢ Wset,
              (#(badPair x) : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n))) <
                1 / ((l : ℝ) * (n.choose w₀ : ℝ)) := by
            rintro ⟨t, W⟩ hx
            rw [lt_div_iff₀ hln_pos]
            exact hpair_le t W (Finset.mem_product.mp hx).2
          obtain ⟨W₀, hW₀⟩ := hWset_ne
          have hne_prod : ((Finset.univ : Finset (Fin l)) ×ˢ Wset).Nonempty :=
            ⟨(⟨0, hl⟩, W₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hW₀⟩⟩
          calc
            (∑ x ∈ (Finset.univ : Finset (Fin l)) ×ˢ Wset,
                (#(badPair x) : ℝ) / ((l : ℝ) ^ Fintype.card (Sym2 (Fin n)))) <
              ∑ _ ∈ (Finset.univ : Finset (Fin l)) ×ˢ Wset,
                (1 / ((l : ℝ) * (n.choose w₀ : ℝ))) :=
                  Finset.sum_lt_sum_of_nonempty hne_prod hpair_lt'
            _ = (((Finset.univ : Finset (Fin l)) ×ˢ Wset).card : ℝ) *
                  (1 / ((l : ℝ) * (n.choose w₀ : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((l : ℝ) * (n.choose w₀ : ℝ)) * (1 / ((l : ℝ) * (n.choose w₀ : ℝ))) := by
                  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hWset_card,
                    Nat.cast_mul]
            _ = 1 := mul_one_div_cancel hln_pos.ne'
        rw [← Finset.sum_div, div_lt_one htot_pos] at hsum_lt
        have hcast : (#bad : ℝ) ≤
            ∑ x ∈ (Finset.univ : Finset (Fin l)) ×ˢ Wset, (#(badPair x) : ℝ) := by
          exact_mod_cast hcard_le
        exact hcast.trans_lt hsum_lt
    have hbad_nat : #bad < #(Finset.univ : Finset (Sym2 (Fin n) → Fin l)) := by
      have huniv : (#(Finset.univ : Finset (Sym2 (Fin n) → Fin l)) : ℝ) =
          (l : ℝ) ^ Fintype.card (Sym2 (Fin n)) := by
        simp [Fintype.card_fin]
      exact_mod_cast (huniv ▸ hbad_lt)
    obtain ⟨β, -, hβ_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_nat
    refine ⟨β, fun t W hW ↦ ?_⟩
    obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hW
    have hW'mem : W' ∈ Wset := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW'card⟩
    have hgood : shadowGraph F ⊑ ((colorGraph β t).induce W') := by
      by_contra hnot
      apply hβ_not_bad
      exact Finset.mem_biUnion.mpr ⟨(t, W'),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hW'mem⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
    exact hgood.trans (isContained_induce_of_subset hW'sub)

private lemma subgraph_two_le_verts_ncard_shadow {r : ℕ} {U_F : Type*} [Finite U_F]
    {F : UniformHypergraph r U_F} {H : (shadowGraph F).Subgraph} (hH : H.edgeSet.Nonempty) :
    2 ≤ H.verts.ncard := by
  obtain ⟨e, he⟩ := hH
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.Subgraph.mem_edgeSet] at he
  have hne : u ≠ v := he.ne
  have hsub : ({u, v} : Set U_F) ⊆ H.verts := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact H.edge_vert he
    · exact H.edge_vert he.symm
  have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [Set.ncard_pair hne] at hnc

private lemma two_le_card_of_shadow_nonempty {r : ℕ} {U_F : Type*} [Fintype U_F]
    {F : UniformHypergraph r U_F} (hF : (shadowGraph F).edgeSet.Nonempty) :
    2 ≤ Fintype.card U_F := by
  have htop : (⊤ : (shadowGraph F).Subgraph).edgeSet.Nonempty := by simpa using hF
  have h2 := subgraph_two_le_verts_ncard_shadow htop
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using h2

private lemma nat_pow_le_exp_of_ge {M : ℕ} {x : ℝ}
    (hx : ((M + 1 : ℕ) : ℝ) ^ (M + 1) ≤ x) :
    x ^ M ≤ Real.exp x := by
  let d : ℝ := ((M + 1 : ℕ) : ℝ)
  have hd_pos : 0 < d := by positivity
  have hx_nn : 0 ≤ x := le_trans (by positivity) hx
  have hpow_le : x ^ M ≤ (x / d) ^ (M + 1) := by
    rw [div_pow, le_div_iff₀ (pow_pos hd_pos _), pow_succ]
    exact mul_le_mul_of_nonneg_left hx (pow_nonneg hx_nn _)
  have hexp_step : (x / d) ^ (M + 1) ≤ Real.exp x := by
    have h1 : x / d ≤ x / d + 1 := le_add_of_nonneg_right zero_le_one
    have h2 : x / d + 1 ≤ Real.exp (x / d) := Real.add_one_le_exp (x / d)
    calc
      (x / d) ^ (M + 1) ≤ (Real.exp (x / d)) ^ (M + 1) :=
        pow_le_pow_left₀ (div_nonneg hx_nn hd_pos.le) (h1.trans h2) _
      _ = Real.exp (((M + 1 : ℕ) : ℝ) * (x / d)) := (Real.exp_nat_mul (x / d) (M + 1)).symm
      _ = Real.exp x := by
        dsimp only [d]
        rw [mul_div_cancel₀ _ hd_pos.ne']
  exact hpow_le.trans hexp_step

/-- Edge-coloring $\partial_2 F$ containment: for every $r$-graph $F$ with nonempty $2$-shadow
and every $c_1 > 0$, there exist $c_2 > 0$ and $N_0$ such that for all $n \ge N_0$, setting
$l = \lceil c_1 \log n \rceil$ and $w = \lceil c_2 (\log n)^{\alpha_F} \rceil$, there exists an
edge coloring $\beta : \binom{[n]}{2} \to [l]$ such that every color class $G_t$ contains
$\partial_2 F$ on every subset $W \subseteq [n]$ with $|W| \ge w / 2$. -/
theorem exists_edge_coloring_shadow_contained
    {r : ℕ} {U_F : Type*} [Finite U_F]
    (F : UniformHypergraph r U_F) (hF : (shadowGraph F).edgeSet.Nonempty)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let l : ℕ := Nat.ceil (c₁ * Real.log n)
      let w : ℕ := Nat.ceil (c₂ * (Real.log n) ^ (alphaExp F))
      ∃ β : Sym2 (Fin n) → Fin l, ∀ (t : Fin l) (W : Finset (Fin n)),
        w / 2 ≤ #W → shadowGraph F ⊑ ((colorGraph β t).induce W) := by
  classical
  let : Fintype U_F := Fintype.ofFinite U_F
  obtain ⟨c_jlr, hc_jlr, hJLR⟩ := jlr_subgraphContainment_upper_tail (shadowGraph F) hF
  let v := Fintype.card U_F
  let m := (shadowGraph F).edgeSet.ncard
  let K₁ : ℝ := max (2 * c₁) 1
  let A : ℝ := c_jlr / (9 * K₁ ^ m)
  let c₂ : ℝ := max 4 (max (3 * (v : ℝ)) ((2 + K₁) / A + 1))
  have hK₁_ge1 : 1 ≤ K₁ := le_max_right _ _
  have hK₁_pos : 0 < K₁ := by linarith
  have hA_pos : 0 < A := by positivity
  have hc₂_ge4 : 4 ≤ c₂ := le_max_left _ _
  have hc₂_pos : 0 < c₂ := by linarith
  have hc₂_ge3v : 3 * (v : ℝ) ≤ c₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hc₂_quad : (2 + K₁) / A + 1 ≤ c₂ := (le_max_right _ _).trans (le_max_right _ _)
  let M : ℕ := Nat.ceil (alphaExp F + 2)
  let Lmin : ℝ := max (max 1 K₁) (max (1 / c₁) (((M + 1 : ℕ) : ℝ) ^ (M + 1)))
  have hev : ∀ᶠ n : ℕ in Filter.atTop, Real.exp Lmin ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp Lmin)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c₂, hc₂_pos, max 3 N₁, fun n hn ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_ge_Lmin : Lmin ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr (hN₁ n hnN₁)
  set L : ℝ := Real.log n
  have hL_ge1 : 1 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL_ge_Lmin)
  have hL_geK₁ : K₁ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL_ge_Lmin)
  have hL_pos : 0 < L := by linarith
  have hc₁L_ge1 : 1 ≤ c₁ * L := by
    have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge_Lmin)
    calc
      1 = c₁ * (1 / c₁) := (mul_one_div_cancel hc₁.ne').symm
      _ ≤ c₁ * L := mul_le_mul_of_nonneg_left h1 hc₁.le
  set l : ℕ := Nat.ceil (c₁ * L)
  set w : ℕ := Nat.ceil (c₂ * L ^ (alphaExp F))
  set w₀ : ℕ := w / 2
  have hl_ge1 : 1 ≤ l := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by linarith))
  have hl_le_2c₁L : (l : ℝ) ≤ 2 * c₁ * L := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ c₁ * L)
    linarith
  have hl_le_K₁L : (l : ℝ) ≤ K₁ * L :=
    hl_le_2c₁L.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le)
  have hα_nn : 0 ≤ alphaExp F := alphaExp_nonneg F
  have hLα_ge1 : 1 ≤ L ^ (alphaExp F) := Real.one_le_rpow hL_ge1 hα_nn
  have hw_real_ge4 : ((4 : ℕ) : ℝ) ≤ (w : ℝ) := by
    have h4 : (4 : ℝ) ≤ c₂ * L ^ (alphaExp F) := by nlinarith
    exact (by norm_num : ((4 : ℕ) : ℝ) ≤ 4).trans (h4.trans (Nat.le_ceil _))
  have hw_ge4 : 4 ≤ w := by exact_mod_cast hw_real_ge4
  have hw₀_ge_third : (c₂ / 3) * L ^ (alphaExp F) ≤ (w₀ : ℝ) := by
    have hcast : (w : ℝ) ≤ 3 * (w₀ : ℝ) := by exact_mod_cast (by omega : w ≤ 3 * (w / 2))
    have hw_ceil : c₂ * L ^ (alphaExp F) ≤ (w : ℝ) := Nat.le_ceil _
    linarith
  have hw₀_le_w : (w₀ : ℝ) ≤ c₂ * L ^ (alphaExp F) + 1 := by
    have hcast : (w₀ : ℝ) ≤ (w : ℝ) := by exact_mod_cast Nat.div_le_self w 2
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ c₂ * L ^ (alphaExp F))
    linarith
  have hv_le_w₀ : v ≤ w₀ := by
    have h1 : (v : ℝ) ≤ (c₂ / 3) * L ^ (alphaExp F) := by nlinarith
    exact_mod_cast h1.trans hw₀_ge_third
  have hLM_le_exp : L ^ M ≤ Real.exp L :=
    nat_pow_le_exp_of_ge ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge_Lmin))
  have hLα2_le_exp : L ^ (alphaExp F + 2) ≤ Real.exp L := by
    have hle : L ^ (alphaExp F + 2) ≤ L ^ (M : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (Nat.le_ceil _)
    rw [Real.rpow_natCast] at hle
    exact hle.trans hLM_le_exp
  have hl_le_n : (l : ℝ) ≤ (n : ℝ) := by
    have hL2 : L ^ (alphaExp F + 2) = L * L * L ^ (alphaExp F) := by
      have h1 : alphaExp F + 2 = 1 + 1 + alphaExp F := by ring
      rw [h1, Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
    calc
      (l : ℝ) ≤ K₁ * L := hl_le_K₁L
      _ ≤ L * L := mul_le_mul_of_nonneg_right hL_geK₁ hL_pos.le
      _ ≤ L * L * L ^ (alphaExp F) := le_mul_of_one_le_right (by positivity) hLα_ge1
      _ = L ^ (alphaExp F + 2) := hL2.symm
      _ ≤ Real.exp L := hLα2_le_exp
      _ = (n : ℝ) := Real.exp_log hn_pos
  refine union_bound_bad_colorings F hF hl_ge1 hJLR hv_le_w₀ fun H hH ↦ ?_
  let v' := H.verts.ncard
  let e' := H.edgeSet.ncard
  have hv'2 : 2 ≤ v' := subgraph_two_le_verts_ncard_shadow hH
  have he'_le_m : e' ≤ m := Set.ncard_le_ncard H.edgeSet_subset (Set.toFinite _)
  have hexp_ge : alphaExp F + 1 ≤ (v' : ℝ) * alphaExp F - (e' : ℝ) := by
    have hle := le_alphaExp_of_subgraph F hH
    have hv'R : (2 : ℝ) ≤ (v' : ℝ) := by exact_mod_cast hv'2
    have hden : (0 : ℝ) < (v' : ℝ) - 1 := by linarith
    have hmul := (div_le_iff₀ hden).mp hle
    linarith
  have hL_pow_ge : L ^ (alphaExp F + 1) ≤ (L ^ (alphaExp F)) ^ v' * (1 / L) ^ e' := by
    have h1 : L ^ (alphaExp F + 1) ≤ L ^ ((v' : ℝ) * alphaExp F - (e' : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 hexp_ge
    rw [Real.rpow_sub hL_pos, mul_comm (v' : ℝ) (alphaExp F), Real.rpow_mul hL_pos.le,
      Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv] at h1
    rw [one_div, inv_pow]
    exact h1
  have hw₀_pow_ge : (c₂ / 3) ^ 2 * (L ^ (alphaExp F)) ^ v' ≤ (w₀ : ℝ) ^ v' := by
    have h1 := pow_le_pow_left₀ (by positivity) hw₀_ge_third v'
    rw [mul_pow] at h1
    have hc3_ge1 : 1 ≤ c₂ / 3 := by linarith
    have h2 : (c₂ / 3) ^ 2 ≤ (c₂ / 3) ^ v' := pow_le_pow_right₀ hc3_ge1 hv'2
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1
  have hl_pow_ge : (1 / K₁) ^ m * (1 / L) ^ e' ≤ (1 / (l : ℝ)) ^ e' := by
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_ge1
    have h1 : 1 / (K₁ * L) ≤ 1 / (l : ℝ) := one_div_le_one_div_of_le hl_pos hl_le_K₁L
    have h2 := pow_le_pow_left₀ (by positivity) h1 e'
    have h1div : 1 / (K₁ * L) = (1 / K₁) * (1 / L) := (one_div_mul_one_div K₁ L).symm
    rw [h1div, mul_pow] at h2
    have h3 : (1 / K₁) ^ m ≤ (1 / K₁) ^ e' :=
      pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hK₁_ge1 (by positivity)) he'_le_m
    exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans h2
  have hneg_ge : A * c₂ ^ 2 * L ^ (alphaExp F + 1) ≤
      c_jlr * ((w₀ : ℝ) ^ v' * (1 / (l : ℝ)) ^ e') := by
    have hmul : ((c₂ / 3) ^ 2 * (1 / K₁) ^ m) * ((L ^ (alphaExp F)) ^ v' * (1 / L) ^ e') ≤
        (w₀ : ℝ) ^ v' * (1 / (l : ℝ)) ^ e' := by
      calc
        ((c₂ / 3) ^ 2 * (1 / K₁) ^ m) * ((L ^ (alphaExp F)) ^ v' * (1 / L) ^ e') =
            ((c₂ / 3) ^ 2 * (L ^ (alphaExp F)) ^ v') * ((1 / K₁) ^ m * (1 / L) ^ e') := by ring
        _ ≤ (w₀ : ℝ) ^ v' * (1 / (l : ℝ)) ^ e' :=
            mul_le_mul hw₀_pow_ge hl_pow_ge (by positivity) (by positivity)
    have hA_eq : A * c₂ ^ 2 = c_jlr * ((c₂ / 3) ^ 2 * (1 / K₁) ^ m) := by
      dsimp only [A]
      rw [one_div, inv_pow]
      ring
    rw [hA_eq, mul_assoc]
    have hstep_le : ((c₂ / 3) ^ 2 * (1 / K₁) ^ m) * L ^ (alphaExp F + 1) ≤
        (w₀ : ℝ) ^ v' * (1 / (l : ℝ)) ^ e' :=
      hmul.trans' (mul_le_mul_of_nonneg_left hL_pow_ge (by positivity))
    exact mul_le_mul_of_nonneg_left hstep_le hc_jlr.le
  have hneg_le : -c_jlr * ((w₀ : ℝ) ^ v' * (1 / (l : ℝ)) ^ e') ≤
      -(A * c₂ ^ 2 * L ^ (alphaExp F + 1)) := by linarith
  have hpos_le :
      (l : ℝ) * (n.choose w₀ : ℝ) ≤ Real.exp ((c₂ + 2) * L ^ (alphaExp F + 1)) := by
    have hchoose : (n.choose w₀ : ℝ) ≤ (n : ℝ) ^ w₀ := by exact_mod_cast Nat.choose_le_pow n w₀
    have hln : (l : ℝ) * (n.choose w₀ : ℝ) ≤ Real.exp (((w₀ : ℝ) + 1) * L) := by
      calc
        (l : ℝ) * (n.choose w₀ : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ w₀ :=
          mul_le_mul hl_le_n hchoose (by positivity) hn_pos.le
        _ = (n : ℝ) ^ (w₀ + 1) := (pow_succ' (n : ℝ) w₀).symm
        _ = (Real.exp L) ^ (w₀ + 1) := by rw [Real.exp_log hn_pos]
        _ = Real.exp (((w₀ + 1 : ℕ) : ℝ) * L) := (Real.exp_nat_mul L (w₀ + 1)).symm
        _ = Real.exp (((w₀ : ℝ) + 1) * L) := by push_cast; ring
    have hexp_le : ((w₀ : ℝ) + 1) * L ≤ (c₂ + 2) * L ^ (alphaExp F + 1) := by
      have hL1 : L ^ (alphaExp F + 1) = L ^ (alphaExp F) * L := by
        rw [Real.rpow_add hL_pos, Real.rpow_one]
      rw [hL1]
      nlinarith
    exact hln.trans (Real.exp_le_exp.mpr hexp_le)
  have hquad_neg : (c₂ + 2) - A * c₂ ^ 2 < 0 := by
    have h1 : (2 + K₁) + A ≤ A * c₂ := by
      have := (mul_le_mul_of_nonneg_left hc₂_quad hA_pos.le)
      rw [mul_add, mul_div_cancel₀ _ hA_pos.ne', mul_one] at this
      exact this
    nlinarith
  have htot_exp : ((c₂ + 2) - A * c₂ ^ 2) * L ^ (alphaExp F + 1) < 0 :=
    mul_neg_of_neg_of_pos hquad_neg (by positivity)
  calc
    (l : ℝ) * (n.choose w₀ : ℝ) *
        Real.exp (-c_jlr * ((w₀ : ℝ) ^ v' * (1 / (l : ℝ)) ^ e')) ≤
      Real.exp ((c₂ + 2) * L ^ (alphaExp F + 1)) *
        Real.exp (-(A * c₂ ^ 2 * L ^ (alphaExp F + 1))) :=
      mul_le_mul hpos_le (Real.exp_le_exp.mpr hneg_le) (Real.exp_pos _).le
        (Real.exp_pos _).le
    _ = Real.exp (((c₂ + 2) - A * c₂ ^ 2) * L ^ (alphaExp F + 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ < 1 := Real.exp_lt_one_iff.mpr htot_exp

end ColoringAndClaim

/-! ### 3. Theorem 1.2: Upper bound for $2$-tightly connected non-homomorphic $G$ -/

section NotHomomorphicUpper

private noncomputable def coloredHypergraph {r n l : ℕ} {U_F : Type*}
    [DecidableEq U_F] (F : UniformHypergraph r U_F) (β : Sym2 (Fin n) → Fin l)
    (γ : Fin l → Fin n → U_F) : UniformHypergraph r (Fin n) where
  edges := by
    classical
    exact ((Finset.univ : Finset (Fin n)).powersetCard r).filter fun X ↦
      ∃ t : Fin l, (∀ u ∈ X, ∀ v ∈ X, u ≠ v → β s(u, v) = t) ∧ X.image (γ t) ∈ F.edges
  edge_card X hX := by
    classical
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2

private lemma mem_edges_coloredHypergraph_iff {r n l : ℕ} {U_F : Type*}
    [DecidableEq U_F] {F : UniformHypergraph r U_F} {β : Sym2 (Fin n) → Fin l}
    {γ : Fin l → Fin n → U_F} {X : Finset (Fin n)} :
    X ∈ (coloredHypergraph F β γ).edges ↔
      #X = r ∧ ∃ t : Fin l, (∀ u ∈ X, ∀ v ∈ X, u ≠ v → β s(u, v) = t) ∧
        X.image (γ t) ∈ F.edges := by
  classical
  have h : X ∈ (coloredHypergraph F β γ).edges ↔
      X ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).filter fun Y ↦
        ∃ t : Fin l, (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → β s(u, v) = t) ∧ Y.image (γ t) ∈ F.edges := Iff.rfl
  rw [h, Finset.mem_filter, Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and]

private lemma not_embeds_coloredHypergraph {r n l : ℕ} {U_F U_G : Type*}
    [DecidableEq U_F] {F : UniformHypergraph r U_F} {G : UniformHypergraph r U_G}
    (hconn : IsTightlyConnected G 2) (hG_edges : G.edges.Nonempty)
    (hnot : ¬ ∃ φ : U_G → U_F, G.IsHom F φ)
    (β : Sym2 (Fin n) → Fin l) (γ : Fin l → Fin n → U_F) :
    ¬ G.Embeds (coloredHypergraph F β γ) := by
  classical
  intro hEmb
  rcases embeds_iff.mp hEmb with ⟨f, hf_emb⟩
  rcases isEmbed_iff.mp hf_emb with ⟨hf_inj, hf_hom⟩
  have hex_color : ∀ e ∈ G.edges, ∃ t : Fin l,
      (∀ u ∈ e.image f, ∀ v ∈ e.image f, u ≠ v → β s(u, v) = t) ∧
        (e.image f).image (γ t) ∈ F.edges := fun e he ↦
    (mem_edges_coloredHypergraph_iff.mp (hf_hom.image_mem he)).2
  let colorOf : ∀ e : Finset U_G, e ∈ G.edges → Fin l := fun e he ↦
    Classical.choose (hex_color e he)
  have hcolor_spec : ∀ (e : Finset U_G) (he : e ∈ G.edges),
      (∀ u ∈ e.image f, ∀ v ∈ e.image f, u ≠ v → β s(u, v) = colorOf e he) ∧
        (e.image f).image (γ (colorOf e he)) ∈ F.edges := fun e he ↦
    Classical.choose_spec (hex_color e he)
  have hcolor_share : ∀ {e₁ e₂ : Finset U_G} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
      {S : Finset U_G}, #S = 2 → S ⊆ e₁ → S ⊆ e₂ → colorOf e₁ he₁ = colorOf e₂ he₂ := by
    intro e₁ e₂ he₁ he₂ S hS2 hSe₁ hSe₂
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS2
    have ha₁ : a ∈ e₁ := hSe₁ (Finset.mem_insert_self _ _)
    have hb₁ : b ∈ e₁ := hSe₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have ha₂ : a ∈ e₂ := hSe₂ (Finset.mem_insert_self _ _)
    have hb₂ : b ∈ e₂ := hSe₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hfab : f a ≠ f b := hf_inj.ne hab
    have h1 := (hcolor_spec e₁ he₁).1 (f a) (Finset.mem_image_of_mem f ha₁)
      (f b) (Finset.mem_image_of_mem f hb₁) hfab
    have h2 := (hcolor_spec e₂ he₂).1 (f a) (Finset.mem_image_of_mem f ha₂)
      (f b) (Finset.mem_image_of_mem f hb₂) hfab
    exact h1.symm.trans h2
  rw [isTightlyConnected_def] at hconn
  rcases hconn with ⟨t_cnt, seq, _, hrange, hstep⟩
  have ht_pos : 0 < t_cnt := by
    by_contra h0
    have ht0 : t_cnt = 0 := by omega
    subst ht0
    rcases hG_edges with ⟨e₀, he₀⟩
    have hmem : e₀ ∈ (G.edges : Set (Finset U_G)) := he₀
    rw [← hrange] at hmem
    rcases hmem with ⟨i, _⟩
    exact Fin.elim0 i
  have hseq_mem : ∀ i : Fin t_cnt, seq i ∈ G.edges := fun i ↦ by
    have : seq i ∈ Set.range seq := ⟨i, rfl⟩
    rw [hrange] at this
    exact this
  let i₀ : Fin t_cnt := ⟨0, ht_pos⟩
  let t₀ : Fin l := colorOf (seq i₀) (hseq_mem i₀)
  have hall_eq : ∀ k : ℕ, ∀ hk : k < t_cnt,
      colorOf (seq ⟨k, hk⟩) (hseq_mem ⟨k, hk⟩) = t₀ := by
    intro k
    refine Nat.strong_induction_on k fun k ih hk ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rfl
    · obtain ⟨j, hji, S, hS2, hSi, hSj⟩ := hstep ⟨k, hk⟩ hk_pos
      have hj_lt : j.1 < k := hji
      have h1 := hcolor_share (hseq_mem ⟨k, hk⟩) (hseq_mem j) hS2 hSi hSj
      exact h1.trans (ih j.1 hj_lt j.2)
  apply hnot
  refine ⟨γ t₀ ∘ f, isHom_iff.mpr fun e he ↦ ?_⟩
  have hmem : e ∈ (G.edges : Set (Finset U_G)) := he
  rw [← hrange] at hmem
  rcases hmem with ⟨i, rfl⟩
  have hti : colorOf (seq i) (hseq_mem i) = t₀ := hall_eq i.1 i.2
  have himg := (hcolor_spec (seq i) (hseq_mem i)).2
  rw [hti, Finset.image_image] at himg
  exact himg

private lemma exists_disjoint_shadow_copies {r n l w₀ : ℕ} {U_F : Type*} [Fintype U_F]
    (F : UniformHypergraph r U_F) (β : Sym2 (Fin n) → Fin l) (t : Fin l)
    (hβ : ∀ W' : Finset (Fin n), w₀ ≤ #W' → shadowGraph F ⊑ ((colorGraph β t).induce W'))
    {W : Finset (Fin n)} (hW : w₀ ≤ #W) :
    ∀ k : ℕ, k * Fintype.card U_F ≤ #W - w₀ →
      ∃ φ : Fin k → U_F → Fin n,
        (∀ j u, φ j u ∈ W) ∧
        (∀ j, Function.Injective (φ j)) ∧
        (∀ j u₁ u₂, (shadowGraph F).Adj u₁ u₂ → β s(φ j u₁, φ j u₂) = t) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (Finset.univ.image (φ j₁)) (Finset.univ.image (φ j₂))) := by
  classical
  let v := Fintype.card U_F
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j₁ ↦ Fin.elim0 j₁⟩
  | succ k ih =>
    intro hk
    have hk' : k * v ≤ #W - w₀ := by
      have hle : k * v ≤ (k + 1) * v := Nat.mul_le_mul_right v (Nat.le_succ k)
      exact hle.trans hk
    obtain ⟨φ, hφW, hφinj, hφadj, hφdisj⟩ := ih hk'
    let used : Finset (Fin n) := Finset.univ.biUnion fun j : Fin k ↦ Finset.univ.image (φ j)
    have hused_sub : used ⊆ W := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
      rcases Finset.mem_image.mp hxj with ⟨u, _, rfl⟩
      exact hφW j u
    have hused_card : #used ≤ k * v := by
      calc
        #used ≤ ∑ j : Fin k, #(Finset.univ.image (φ j)) := Finset.card_biUnion_le
        _ ≤ ∑ _ : Fin k, v := Finset.sum_le_sum fun j _ ↦
            (Finset.card_image_le).trans_eq (by simp [v])
        _ = k * v := by simp
    let W' : Finset (Fin n) := W \ used
    have hW'_card : w₀ ≤ #W' := by
      rw [Finset.card_sdiff_of_subset hused_sub]
      omega
    obtain ⟨ψ⟩ := hβ W' hW'_card
    let φ_new : U_F → Fin n := fun u ↦ (ψ u).1
    have hnew_W' : ∀ u, φ_new u ∈ W' := fun u ↦ (ψ u).2
    have hnew_W : ∀ u, φ_new u ∈ W := fun u ↦ (Finset.mem_sdiff.mp (hnew_W' u)).1
    have hnew_not_used : ∀ u, φ_new u ∉ used := fun u ↦ (Finset.mem_sdiff.mp (hnew_W' u)).2
    have hnew_inj : Function.Injective φ_new := Subtype.val_injective.comp ψ.injective
    have hnew_adj : ∀ u₁ u₂, (shadowGraph F).Adj u₁ u₂ → β s(φ_new u₁, φ_new u₂) = t := by
      intro u₁ u₂ hadj
      have hadj' : ((colorGraph β t).induce W').Adj (ψ u₁) (ψ u₂) := ψ.toHom.map_rel hadj
      exact (colorGraph_adj_iff.mp hadj').1
    refine ⟨Fin.snoc φ φ_new, ?_, ?_, ?_, ?_⟩
    · intro j u
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simpa using hnew_W u
      · simpa using hφW j₀ u
    · intro j
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simpa using hnew_inj
      · simpa using hφinj j₀
    · intro j u₁ u₂ hadj
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simpa using hnew_adj u₁ u₂ hadj
      · simpa using hφadj j₀ u₁ u₂ hadj
    · intro j₁ j₂
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) j₁
      · refine Fin.lastCases (fun h ↦ False.elim (h rfl)) (fun i₂ _ ↦ ?_) j₂
        dsimp only
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Finset.mem_image, Finset.mem_univ,
          true_and] at hx1 hx2
        rcases hx1 with ⟨u, rfl⟩
        apply hnew_not_used u
        exact Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, Finset.mem_image.mpr
          (by obtain ⟨u', hu'⟩ := hx2; exact ⟨u', Finset.mem_univ _, hu'⟩)⟩
      · refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ hne ↦ ?_) j₂
        · dsimp only
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Finset.mem_image, Finset.mem_univ,
            true_and] at hx1 hx2
          rcases hx2 with ⟨u, rfl⟩
          apply hnew_not_used u
          exact Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, Finset.mem_image.mpr
            (by obtain ⟨u', hu'⟩ := hx1; exact ⟨u', Finset.mem_univ _, hu'⟩)⟩
        · simp only [Fin.snoc_castSucc]
          exact hφdisj fun h ↦ hne (congrArg Fin.castSucc h)

private lemma embeds_coloredHypergraph_restrict_of_match {r n l : ℕ} {U_F : Type*}
    [DecidableEq U_F] {F : UniformHypergraph r U_F} {β : Sym2 (Fin n) → Fin l}
    {γ : Fin l → Fin n → U_F} {W : Finset (Fin n)} {t : Fin l} {φ : U_F → Fin n}
    (hφW : ∀ u, φ u ∈ W) (hφinj : Function.Injective φ)
    (hφadj : ∀ u₁ u₂, (shadowGraph F).Adj u₁ u₂ → β s(φ u₁, φ u₂) = t)
    (hγ : ∀ u, γ t (φ u) = u) :
    F.Embeds ((coloredHypergraph F β γ).restrict W) := by
  classical
  rw [embeds_restrict_iff]
  refine ⟨φ, isEmbed_iff.mpr ⟨hφinj, isHom_iff.mpr fun e he ↦ ?_⟩, hφW⟩
  rw [mem_edges_coloredHypergraph_iff]
  refine ⟨?_, t, ?_, ?_⟩
  · rw [Finset.card_image_of_injective e hφinj, F.edge_card e he]
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hxy (congrArg φ h)
    exact hφadj u v (shadowGraph_adj_iff.mpr ⟨huv, e, he, hu, hv⟩)
  · have himg : (e.image φ).image (γ t) = e := by
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rwa [hγ u]
      · intro hz
        exact ⟨φ z, ⟨z, hz, rfl⟩, hγ z⟩
    rwa [himg]

private lemma card_filter_forall_block_ne {D U ι : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype ι]
    (B : ι → Finset D) (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (target : ∀ i : ι, ↥(B i) → U) :
    (Fintype.card {γ : D → U // ∀ i : ι, (fun x : ↥(B i) ↦ γ x.1) ≠ target i}) =
      (∏ i : ι, (Fintype.card U ^ #(B i) - 1)) *
        Fintype.card U ^ #(Finset.univ \ Finset.univ.biUnion B) := by
  classical
  let Uall : Finset D := Finset.univ.biUnion B
  let R : Finset D := Finset.univ \ Uall
  let chooseIdx : ∀ d ∈ Uall, Σ i : ι, ↥(B i) := fun d hd ↦
    ⟨Classical.choose (Finset.mem_biUnion.mp hd),
     ⟨d, (Classical.choose_spec (Finset.mem_biUnion.mp hd)).2⟩⟩
  let equivD : D ≃ (Σ i : ι, ↥(B i)) ⊕ ↥R :=
    { toFun := fun d ↦
        if hd : d ∈ Uall then Sum.inl (chooseIdx d hd)
        else Sum.inr ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hd⟩⟩
      invFun := fun
        | Sum.inl ⟨_, x⟩ => x.1
        | Sum.inr y => y.1
      left_inv := fun d ↦ by
        by_cases hd : d ∈ Uall <;> simp [hd, chooseIdx]
      right_inv := fun
        | Sum.inl ⟨i, x⟩ => by
          have hd : x.1 ∈ Uall := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, x.2⟩
          simp only [hd, ↓reduceDIte]
          have hci : (chooseIdx x.1 hd).1 = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj hne) (chooseIdx x.1 hd).2.2 x.2
          have hcs : chooseIdx x.1 hd = ⟨i, x⟩ := by
            rcases h : chooseIdx x.1 hd with ⟨j, y⟩
            rw [h] at hci
            dsimp only at hci
            subst hci
            have hy : y = x := Subtype.ext (congrArg (fun p : Σ i : ι, ↥(B i) ↦ p.2.1) h).symm
            subst hy
            rfl
          exact congrArg Sum.inl hcs
        | Sum.inr y => by
          have hd : y.1 ∉ Uall := (Finset.mem_sdiff.mp y.2).2
          simp [hd] }
  let GoodFull := {γ : D → U // ∀ i : ι, (fun x : ↥(B i) ↦ γ x.1) ≠ target i}
  let GoodBlocks := (i : ι) → {g : ↥(B i) → U // g ≠ target i}
  let equivF : GoodFull ≃ GoodBlocks × (↥R → U) :=
    { toFun := fun γ ↦
        (fun i ↦ ⟨fun x ↦ γ.1 x.1, γ.2 i⟩, fun y ↦ γ.1 y.1)
      invFun := fun ⟨f, g⟩ ↦
        ⟨fun d ↦ match equivD d with
          | Sum.inl ⟨i, x⟩ => (f i).1 x
          | Sum.inr y => g y,
         fun i h ↦ (f i).2 (funext fun x ↦ by
          have heq := congrFun h x
          dsimp only at heq
          have hd : equivD x.1 = Sum.inl ⟨i, x⟩ := equivD.eq_symm_apply.mp rfl
          rw [hd] at heq
          exact heq)⟩
      left_inv := fun γ ↦ Subtype.ext <| funext fun d ↦ by
        rcases h : equivD d with ⟨i, x⟩ | y
        · have hd : d = x.1 := equivD.injective (h.trans (equivD.eq_symm_apply.mp rfl).symm)
          subst hd
          simp [h]
        · have hd : d = y.1 := equivD.injective (h.trans (equivD.eq_symm_apply.mp rfl).symm)
          subst hd
          simp [h]
      right_inv := fun ⟨f, g⟩ ↦ Prod.ext (funext fun i ↦ Subtype.ext <| funext fun x ↦ by
        have hd : equivD x.1 = Sum.inl ⟨i, x⟩ := equivD.eq_symm_apply.mp rfl
        simp [hd]) (funext fun y ↦ by
        have hd : equivD y.1 = Sum.inr y := equivD.eq_symm_apply.mp rfl
        simp [hd]) }
  rw [Fintype.card_congr equivF, Fintype.card_prod,
    Fintype.card_pi, Fintype.card_fun, Fintype.card_coe]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_subtype_compl]
  simp [Fintype.card_unique]

private lemma union_bound_good_embeddings {r n l w : ℕ} {U_F : Type*} [Fintype U_F]
    [DecidableEq U_F] (F : UniformHypergraph r U_F) (hF : (shadowGraph F).edgeSet.Nonempty)
    (hw : 2 * Fintype.card U_F ≤ w)
    (β : Sym2 (Fin n) → Fin l)
    (hβ : ∀ (t : Fin l) (W : Finset (Fin n)),
      w / 2 ≤ #W → shadowGraph F ⊑ ((colorGraph β t).induce W))
    (hbound : (n.choose w : ℝ) *
      (1 - 1 / ((Fintype.card U_F : ℝ) ^ Fintype.card U_F)) ^
        (l * (w / (2 * Fintype.card U_F))) < 1) :
    ∃ γ : Fin l → Fin n → U_F,
      ∀ W : Finset (Fin n), #W = w → F.Embeds ((coloredHypergraph F β γ).restrict W) := by
  classical
  let v := Fintype.card U_F
  let k_max := w / (2 * v)
  have hv_pos : 0 < v := by
    have := two_le_card_of_shadow_nonempty hF
    omega
  have hk_pos : 0 < k_max := Nat.div_pos hw (by omega)
  by_cases hwn : n < w
  · refine ⟨fun _ _ ↦ Classical.choice (Fintype.card_pos_iff.mp hv_pos), fun W hW ↦ ?_⟩
    exfalso
    have hle : #W ≤ n := (Finset.card_le_univ W).trans_eq (Fintype.card_fin n)
    omega
  · push Not at hwn
    let Wset : Finset (Finset (Fin n)) := Finset.univ.powersetCard w
    let badW : Finset (Fin n) → Finset (Fin l × Fin n → U_F) := fun W ↦
      Finset.univ.filter fun γ ↦ ¬ F.Embeds ((coloredHypergraph F β (Function.curry γ)).restrict W)
    let bad : Finset (Fin l × Fin n → U_F) := Wset.biUnion badW
    have hW_frac : ∀ W ∈ Wset,
        (#(badW W) : ℝ) / ((v : ℝ) ^ (l * n)) ≤
          (1 - 1 / ((v : ℝ) ^ v)) ^ (l * k_max) := by
      intro W hW
      have hWcard : #W = w := (Finset.mem_powersetCard.mp hW).2
      have hk_mul : k_max * v ≤ #W - w / 2 := by
        rw [hWcard]
        have h1 : k_max * (2 * v) ≤ w := Nat.div_mul_le_self w (2 * v)
        have h2 : k_max * (2 * v) = k_max * v + k_max * v := by ring
        omega
      have hex : ∀ t : Fin l, ∃ φ : Fin k_max → U_F → Fin n,
          (∀ j u, φ j u ∈ W) ∧
          (∀ j, Function.Injective (φ j)) ∧
          (∀ j u₁ u₂, (shadowGraph F).Adj u₁ u₂ → β s(φ j u₁, φ j u₂) = t) ∧
          Pairwise (fun j₁ j₂ ↦ Disjoint (Finset.univ.image (φ j₁)) (Finset.univ.image (φ j₂))) :=
        fun t ↦ exists_disjoint_shadow_copies F β t (hβ t) (by omega) k_max hk_mul
      let φ : Fin l → Fin k_max → U_F → Fin n := fun t ↦ Classical.choose (hex t)
      have hφ : ∀ t : Fin l,
          (∀ j u, φ t j u ∈ W) ∧
          (∀ j, Function.Injective (φ t j)) ∧
          (∀ j u₁ u₂, (shadowGraph F).Adj u₁ u₂ → β s(φ t j u₁, φ t j u₂) = t) ∧
          Pairwise (fun j₁ j₂ ↦
            Disjoint (Finset.univ.image (φ t j₁)) (Finset.univ.image (φ t j₂))) :=
        fun t ↦ Classical.choose_spec (hex t)
      let B : Fin l × Fin k_max → Finset (Fin l × Fin n) := fun ⟨t, j⟩ ↦
        Finset.univ.image fun u : U_F ↦ (t, φ t j u)
      have hB_card : ∀ p : Fin l × Fin k_max, #(B p) = v := by
        rintro ⟨t, j⟩
        rw [Finset.card_image_of_injective _ (fun u₁ u₂ h ↦
          (hφ t).2.1 j (Prod.ext_iff.mp h).2), Finset.card_univ]
      have hB_disj : Pairwise fun p₁ p₂ ↦ Disjoint (B p₁) (B p₂) := by
        rintro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ hne
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨u₂, _, heq⟩
        obtain ⟨ht_eq, hφ_eq⟩ := Prod.ext_iff.mp heq
        dsimp only at ht_eq hφ_eq
        subst ht_eq
        have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext rfl h)
        have hφ_eq' : φ t₂ j₁ u₁ = φ t₂ j₂ u₂ := hφ_eq.symm
        exact Finset.disjoint_left.mp ((hφ t₂).2.2.2 hj_ne)
          (Finset.mem_image_of_mem _ (Finset.mem_univ u₁))
          (hφ_eq' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u₂))
      let target : ∀ p : Fin l × Fin k_max, ↥(B p) → U_F := fun ⟨t, j⟩ x ↦
        Classical.choose (Finset.mem_image.mp x.2)
      have htarget_spec : ∀ (t : Fin l) (j : Fin k_max) (u : U_F),
          target (t, j) ⟨(t, φ t j u), Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ = u := by
        intro t j u
        have hspec := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem (fun u' : U_F ↦ (t, φ t j u')) (Finset.mem_univ u)))).2
        exact (hφ t).2.1 j (Prod.ext_iff.mp hspec).2
      have hsub_bad : badW W ⊆ (Finset.univ : Finset (Fin l × Fin n → U_F)).filter
          fun γ ↦ ∀ p : Fin l × Fin k_max, (fun x : ↥(B p) ↦ γ x.1) ≠ target p := by
        intro γ hγ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨t, j⟩ heq ↦ ?_⟩
        apply (Finset.mem_filter.mp hγ).2
        refine embeds_coloredHypergraph_restrict_of_match ((hφ t).1 j) ((hφ t).2.1 j)
          ((hφ t).2.2.1 j) fun u ↦ ?_
        have h1 := congrFun heq ⟨(t, φ t j u), Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
        dsimp [Function.curry] at h1
        exact h1.trans (htarget_spec t j u)
      have hcard_le : #(badW W) ≤
          (∏ p : Fin l × Fin k_max, (v ^ #(B p) - 1)) *
            v ^ #(Finset.univ \ Finset.univ.biUnion B) := by
        have h1 := (Finset.card_le_card hsub_bad).trans_eq (Fintype.card_subtype _).symm
        exact h1.trans_eq (card_filter_forall_block_ne B hB_disj target)
      let R : Finset (Fin l × Fin n) := Finset.univ \ Finset.univ.biUnion B
      have hU_card : #(Finset.univ.biUnion B) + #R = l * n := by
        have htot : #(Finset.univ : Finset (Fin l × Fin n)) = l * n := by
          simp [Fintype.card_fin]
        rw [← htot, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        exact Nat.add_sub_cancel' (Finset.card_le_univ _)
      have hbiUnion_card : #(Finset.univ.biUnion B) = (l * k_max) * v := by
        rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦ hB_disj hne)]
        simp [hB_card, Fintype.card_fin]
      have hv_pow_pos : (0 : ℝ) < (v : ℝ) ^ v := by positivity
      have hv_ln_pos : (0 : ℝ) < (v : ℝ) ^ (l * n) := by positivity
      have hcast : (#(badW W) : ℝ) ≤
          ((v : ℝ) ^ v - 1) ^ (l * k_max) * (v : ℝ) ^ #R := by
        have hnat : #(badW W) ≤ (v ^ v - 1) ^ (l * k_max) * v ^ #R := by
          have hprod_eq : (∏ p : Fin l × Fin k_max, (v ^ #(B p) - 1)) =
              (v ^ v - 1) ^ (l * k_max) := by
            simp [hB_card, Fintype.card_fin]
          rwa [hprod_eq] at hcard_le
        have hsub1 : ((v ^ v - 1 : ℕ) : ℝ) = (v : ℝ) ^ v - 1 := by
          have h1 : 1 ≤ v ^ v := Nat.one_le_pow v v hv_pos
          rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
        have hcast' : (#(badW W) : ℝ) ≤ ((v ^ v - 1 : ℕ) : ℝ) ^ (l * k_max) * (v : ℝ) ^ #R := by
          exact_mod_cast hnat
        rwa [hsub1] at hcast'
      calc
        (#(badW W) : ℝ) / ((v : ℝ) ^ (l * n)) ≤
            (((v : ℝ) ^ v - 1) ^ (l * k_max) * (v : ℝ) ^ #R) / ((v : ℝ) ^ (l * n)) :=
          div_le_div_of_nonneg_right hcast hv_ln_pos.le
        _ = (((v : ℝ) ^ v - 1) ^ (l * k_max) * (v : ℝ) ^ #R) /
              (((v : ℝ) ^ v) ^ (l * k_max) * (v : ℝ) ^ #R) := by
          rw [← pow_mul, ← pow_add, mul_comm v (l * k_max), ← hbiUnion_card, hU_card]
        _ = (((v : ℝ) ^ v - 1) / ((v : ℝ) ^ v)) ^ (l * k_max) := by
          rw [mul_div_mul_right _ _ (by positivity), div_pow]
        _ = (1 - 1 / ((v : ℝ) ^ v)) ^ (l * k_max) := by
          congr 1
          field_simp
    have hbad_lt : (#bad : ℝ) < (v : ℝ) ^ (l * n) := by
      have hcard_le : #bad ≤ ∑ W ∈ Wset, #(badW W) := Finset.card_biUnion_le
      have hWset_card : #Wset = n.choose w := by simp [Wset, Fintype.card_fin]
      have hv_ln_pos : (0 : ℝ) < (v : ℝ) ^ (l * n) := by positivity
      have hsum_le : (∑ W ∈ Wset, (#(badW W) : ℝ) / ((v : ℝ) ^ (l * n))) ≤
          (n.choose w : ℝ) * (1 - 1 / ((v : ℝ) ^ v)) ^ (l * k_max) := by
        calc
          (∑ W ∈ Wset, (#(badW W) : ℝ) / ((v : ℝ) ^ (l * n))) ≤
              ∑ _ ∈ Wset, (1 - 1 / ((v : ℝ) ^ v)) ^ (l * k_max) := Finset.sum_le_sum hW_frac
          _ = (#Wset : ℝ) * (1 - 1 / ((v : ℝ) ^ v)) ^ (l * k_max) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (n.choose w : ℝ) * (1 - 1 / ((v : ℝ) ^ v)) ^ (l * k_max) := by rw [hWset_card]
      have hdiv_lt : (∑ W ∈ Wset, (#(badW W) : ℝ)) / ((v : ℝ) ^ (l * n)) < 1 := by
        rw [Finset.sum_div]
        exact hsum_le.trans_lt hbound
      rw [div_lt_one hv_ln_pos] at hdiv_lt
      have hcast : (#bad : ℝ) ≤ ∑ W ∈ Wset, (#(badW W) : ℝ) := by exact_mod_cast hcard_le
      exact hcast.trans_lt hdiv_lt
    have hbad_nat : #bad < #(Finset.univ : Finset (Fin l × Fin n → U_F)) := by
      have huniv : (#(Finset.univ : Finset (Fin l × Fin n → U_F)) : ℝ) = (v : ℝ) ^ (l * n) := by
        simp [v, Fintype.card_fin]
      exact_mod_cast (huniv ▸ hbad_lt)
    obtain ⟨γ₀, -, hγ₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_nat
    refine ⟨Function.curry γ₀, fun W hW ↦ ?_⟩
    by_contra hnot
    apply hγ₀
    exact Finset.mem_biUnion.mpr ⟨W,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩

/-- Polylogarithmic Erdős–Rogers upper bound for $2$-tightly connected non-homomorphic targets: for
$r \ge 3$, every $r$-uniform hypergraph $F$ on a nonempty finite vertex set, and every $2$-tightly
connected $r$-graph $G$ not homomorphic to $F$, there exists a constant $c > 0$ depending only on
$F$ such that $f_{F, G}(n) \le c (\log n)^{\alpha_F}$ for all sufficiently large $n$. -/
theorem erdosRogersNumber_le_log_pow_alphaExp
    {r : ℕ} (hr : 3 ≤ r) {U_F : Type*} [Finite U_F] [DecidableEq U_F] [Nonempty U_F]
    (F : UniformHypergraph r U_F) :
    ∃ c : ℝ, 0 < c ∧ ∀ {U_G : Type*} [Finite U_G] (G : UniformHypergraph r U_G),
      IsTightlyConnected G 2 → (¬ ∃ φ : U_G → U_F, G.IsHom F φ) →
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          (erdosRogersNumber F G n : ℝ) ≤ c * (Real.log n) ^ (alphaExp F) := by
  classical
  let : Fintype U_F := Fintype.ofFinite U_F
  let v := Fintype.card U_F
  have hv_pos : 0 < v := Fintype.card_pos
  by_cases hF_edges : F.edges.Nonempty
  · have hshad : (shadowGraph F).edgeSet.Nonempty :=
      (shadowGraph_edgeSet_nonempty_iff (by omega : 2 ≤ r)).mpr hF_edges
    have hα_pos : 0 < alphaExp F := by
      have htop : (⊤ : (shadowGraph F).Subgraph).edgeSet.Nonempty := by simpa using hshad
      have hv2 : (2 : ℝ) ≤ ((⊤ : (shadowGraph F).Subgraph).verts.ncard : ℝ) := by
        exact_mod_cast subgraph_two_le_verts_ncard_shadow htop
      have he_pos : (0 : ℝ) < ((⊤ : (shadowGraph F).Subgraph).edgeSet.ncard : ℝ) := by
        exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr htop
      have hden : (0 : ℝ) < ((⊤ : (shadowGraph F).Subgraph).verts.ncard : ℝ) - 1 := by linarith
      exact (div_pos (by linarith) hden).trans_le (le_alphaExp_of_subgraph F htop)
    let c₁ : ℝ := 8 * (v : ℝ) ^ (v + 1)
    have hc₁_pos : 0 < c₁ := by positivity
    obtain ⟨c₂, hc₂_pos, N₂, hClaim⟩ := exists_edge_coloring_shadow_contained F hshad hc₁_pos
    refine ⟨c₂ + 1, by linarith, fun {U_G} _ G hconn hnot ↦ ?_⟩
    have hG_edges : G.edges.Nonempty := by
      by_contra hG0
      rw [Finset.not_nonempty_iff_eq_empty] at hG0
      apply hnot
      refine ⟨fun _ ↦ Classical.arbitrary U_F, isHom_iff.mpr fun e he ↦ ?_⟩
      rw [hG0] at he
      exact False.elim (Finset.notMem_empty e he)
    let Lmin : ℝ := max 1 (((4 * (v : ℝ)) / c₂) ^ (1 / alphaExp F))
    have hev : ∀ᶠ n : ℕ in Filter.atTop, Real.exp Lmin ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp Lmin)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max 3 (max N₁ N₂), fun n hn ↦ ?_⟩
    have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_ge_Lmin : Lmin ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr (hN₁ n hnN₁)
    set L : ℝ := Real.log n
    have hL_ge1 : 1 ≤ L := (le_max_left _ _).trans hL_ge_Lmin
    have hL_pos : 0 < L := by linarith
    have hLα_ge1 : 1 ≤ L ^ (alphaExp F) := Real.one_le_rpow hL_ge1 hα_pos.le
    set l : ℕ := Nat.ceil (c₁ * Real.log n)
    set w : ℕ := Nat.ceil (c₂ * Real.log n ^ (alphaExp F))
    obtain ⟨β, hβ⟩ := hClaim n hnN₂
    have hl_ge : c₁ * L ≤ (l : ℝ) := Nat.le_ceil _
    have hl_ge1 : 1 ≤ l := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
    have hw_ge : c₂ * L ^ (alphaExp F) ≤ (w : ℝ) := Nat.le_ceil _
    have hw_ge4v : 4 * v ≤ w := by
      have h1 : ((4 * v : ℕ) : ℝ) ≤ (w : ℝ) := by
        have hpow := Real.rpow_le_rpow (by positivity)
          ((le_max_right _ _).trans hL_ge_Lmin) hα_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hpow
        have h2 : 4 * (v : ℝ) ≤ c₂ * L ^ (alphaExp F) := by
          calc
            4 * (v : ℝ) = c₂ * ((4 * (v : ℝ)) / c₂) := (mul_div_cancel₀ _ hc₂_pos.ne').symm
            _ ≤ c₂ * L ^ (alphaExp F) := mul_le_mul_of_nonneg_left hpow hc₂_pos.le
        push_cast
        exact h2.trans hw_ge
      exact_mod_cast h1
    have hprob_lt : (n.choose w : ℝ) *
        (1 - 1 / ((v : ℝ) ^ v)) ^ (l * (w / (2 * v))) < 1 := by
      have hk_ge : (w : ℝ) / (4 * (v : ℝ)) ≤ (w / (2 * v) : ℕ) := by
        have hlt : w < (w / (2 * v)) * (2 * v) + 2 * v := Nat.lt_div_mul_add (by omega)
        have hk1 : 1 ≤ w / (2 * v) := Nat.div_pos (by omega) (by omega)
        have hle1 : (w / (2 * v)) * (2 * v) + 2 * v ≤ (2 * (w / (2 * v))) * (2 * v) := by
          have : (w / (2 * v) + 1) * (2 * v) ≤ (2 * (w / (2 * v))) * (2 * v) :=
            Nat.mul_le_mul_right (2 * v) (by omega)
          linarith
        have hmul_eq : (2 * (w / (2 * v))) * (2 * v) = 4 * v * (w / (2 * v)) := by ring
        have hnat : w ≤ 4 * v * (w / (2 * v)) := by
          rw [← hmul_eq]
          exact hlt.le.trans hle1
        have hcast : (w : ℝ) ≤ 4 * (v : ℝ) * (w / (2 * v) : ℕ) := by exact_mod_cast hnat
        rwa [div_le_iff₀' (by positivity)]
      have hbase_nn : 0 ≤ 1 - 1 / ((v : ℝ) ^ v) := by
        have h1 : 1 ≤ (v : ℝ) ^ v := one_le_pow₀ (by exact_mod_cast hv_pos)
        have h2 : 1 / ((v : ℝ) ^ v) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
      have hbase_exp : 1 - 1 / ((v : ℝ) ^ v) ≤ Real.exp (-(1 / ((v : ℝ) ^ v))) := by
        have h1 := Real.add_one_le_exp (-(1 / ((v : ℝ) ^ v)))
        linarith
      have hpow_exp : (1 - 1 / ((v : ℝ) ^ v)) ^ (l * (w / (2 * v))) ≤
          Real.exp (-2 * (w : ℝ) * L) := by
        calc
          (1 - 1 / ((v : ℝ) ^ v)) ^ (l * (w / (2 * v))) ≤
              (Real.exp (-(1 / ((v : ℝ) ^ v)))) ^ (l * (w / (2 * v))) :=
            pow_le_pow_left₀ hbase_nn hbase_exp _
          _ = Real.exp (((l * (w / (2 * v)) : ℕ) : ℝ) * (-(1 / ((v : ℝ) ^ v)))) :=
            (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (-2 * (w : ℝ) * L) := by
            rw [Real.exp_le_exp]
            have h2 : 2 * (w : ℝ) * L ≤ ((l * (w / (2 * v)) : ℕ) : ℝ) * (1 / ((v : ℝ) ^ v)) := by
              have hprod : (c₁ * L) * ((w : ℝ) / (4 * (v : ℝ))) ≤
                  ((l * (w / (2 * v)) : ℕ) : ℝ) := by
                rw [Nat.cast_mul]
                exact mul_le_mul hl_ge hk_ge (by positivity) (by positivity)
              have hsimpl : (c₁ * L) * ((w : ℝ) / (4 * (v : ℝ))) * (1 / ((v : ℝ) ^ v)) =
                  2 * (w : ℝ) * L := by
                dsimp only [c₁]
                rw [pow_succ]
                field_simp
                ring
              rw [← hsimpl]
              exact mul_le_mul_of_nonneg_right hprod (by positivity)
            linarith [show ((l * (w / (2 * v)) : ℕ) : ℝ) * (-(1 / ((v : ℝ) ^ v))) =
              -(((l * (w / (2 * v)) : ℕ) : ℝ) * (1 / ((v : ℝ) ^ v))) by ring]
      have hchoose_exp : (n.choose w : ℝ) ≤ Real.exp ((w : ℝ) * L) := by
        have h1 : (n.choose w : ℝ) ≤ (n : ℝ) ^ w := by exact_mod_cast Nat.choose_le_pow n w
        calc
          (n.choose w : ℝ) ≤ (n : ℝ) ^ w := h1
          _ = (Real.exp L) ^ w := by rw [Real.exp_log hn_pos]
          _ = Real.exp ((w : ℝ) * L) := (Real.exp_nat_mul L w).symm
      calc
        (n.choose w : ℝ) * (1 - 1 / ((v : ℝ) ^ v)) ^ (l * (w / (2 * v))) ≤
            Real.exp ((w : ℝ) * L) * Real.exp (-2 * (w : ℝ) * L) :=
          mul_le_mul hchoose_exp hpow_exp (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-(w : ℝ) * L) := by
          rw [← Real.exp_add]
          congr 1
          ring
        _ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [show (0 : ℝ) < (w : ℝ) by positivity])
    obtain ⟨γ, hγ⟩ := union_bound_good_embeddings F hshad (by omega) β hβ hprob_lt
    have her_le : erdosRogersNumber F G n ≤ w :=
      erdosRogersNumber_le_of_exists F G
        ⟨coloredHypergraph F β γ, not_embeds_coloredHypergraph hconn hG_edges hnot β γ, hγ⟩
    have hw_lt : (w : ℝ) ≤ (c₂ + 1) * L ^ (alphaExp F) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ c₂ * L ^ (alphaExp F))
      nlinarith
    exact (by exact_mod_cast her_le : (erdosRogersNumber F G n : ℝ) ≤ (w : ℝ)).trans hw_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hF_edges
    refine ⟨(v : ℝ) + 1, by positivity, fun {U_G} _ G _ hnot ↦ ?_⟩
    have hG_edges : G.edges.Nonempty := by
      by_contra hG0
      rw [Finset.not_nonempty_iff_eq_empty] at hG0
      apply hnot
      refine ⟨fun _ ↦ Classical.arbitrary U_F, isHom_iff.mpr fun e he ↦ ?_⟩
      rw [hG0] at he
      exact False.elim (Finset.notMem_empty e he)
    refine ⟨4, fun n hn4 ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_ge1 : 1 ≤ Real.log n := by
      have h4 : Real.exp 1 ≤ (n : ℝ) := by
        have hexp : Real.exp 1 ≤ 4 := by
          have h := Real.add_one_le_exp (-1 / 3 : ℝ)
          have hcub : (Real.exp (-1 / 3 : ℝ)) ^ 3 = Real.exp (-1) := by
            rw [← Real.exp_nat_mul]; norm_num
          have hge : (2 / 3 : ℝ) ^ 3 ≤ Real.exp (-1) := by
            rw [← hcub]
            exact pow_le_pow_left₀ (by norm_num) (by linarith) 3
          have hinv : Real.exp 1 * Real.exp (-1) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (1 : ℝ)]
        exact hexp.trans (by exact_mod_cast hn4)
      exact (Real.le_log_iff_exp_le hn_pos).mpr h4
    have her_le_v : erdosRogersNumber F G n ≤ v := by
      refine erdosRogersNumber_le_of_exists F G ⟨empty r (Fin n), ?_, fun W hW ↦ ?_⟩
      · intro hEmb
        rcases embeds_iff.mp hEmb with ⟨f, hf_emb⟩
        rcases isEmbed_iff.mp hf_emb with ⟨_, hf_hom⟩
        rcases hG_edges with ⟨e, he⟩
        have he' := hf_hom.image_mem he
        rw [edges_empty] at he'
        exact Finset.notMem_empty _ he'
      · rw [embeds_restrict_iff]
        have hcard_le : Fintype.card U_F ≤ Fintype.card ↥W := by
          rw [Fintype.card_coe, hW]
        obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_le
        refine ⟨fun u ↦ (emb u).1, isEmbed_iff.mpr ⟨fun u₁ u₂ h ↦ emb.injective (Subtype.ext h),
          isHom_iff.mpr fun e he ↦ ?_⟩, fun u ↦ (emb u).2⟩
        rw [hF_edges] at he
        exact False.elim (Finset.notMem_empty e he)
    have hα0 : alphaExp F = 0 := by
      refine alphaExp_eq_zero_of_not_nonempty F fun hshad ↦ ?_
      have hne := (shadowGraph_edgeSet_nonempty_iff (by omega : 2 ≤ r)).mp hshad
      rw [hF_edges] at hne
      exact hne.ne_empty rfl
    rw [hα0, Real.rpow_zero, mul_one]
    have hcast : (erdosRogersNumber F G n : ℝ) ≤ (v : ℝ) := by exact_mod_cast her_le_v
    linarith

/-- Variant of `erdosRogersNumber_le_log_pow_alphaExp` without `[Nonempty U_F]`, assuming instead
that `G` has at least one edge (`G.edges.Nonempty`). -/
theorem erdosRogersNumber_le_log_pow_alphaExp_of_edges_nonempty
    {r : ℕ} (hr : 3 ≤ r) {U_F : Type*} [Finite U_F] [DecidableEq U_F]
    (F : UniformHypergraph r U_F) :
    ∃ c : ℝ, 0 < c ∧ ∀ {U_G : Type*} [Finite U_G] (G : UniformHypergraph r U_G),
      G.edges.Nonempty → IsTightlyConnected G 2 → (¬ ∃ φ : U_G → U_F, G.IsHom F φ) →
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          (erdosRogersNumber F G n : ℝ) ≤ c * (Real.log n) ^ (alphaExp F) := by
  by_cases hne : Nonempty U_F
  · obtain ⟨c, hc, hmain⟩ := erdosRogersNumber_le_log_pow_alphaExp hr F
    exact ⟨c, hc, fun G _ hconn hnot ↦ hmain G hconn hnot⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨1, zero_lt_one, fun G hG_edges _ _ ↦ ⟨3, fun n _ ↦ ?_⟩⟩
    have her0 : erdosRogersNumber F G n = 0 := by
      have hle := erdosRogersNumber_le_of_exists F G (w := 0)
        ⟨empty r (Fin n), fun hEmb ↦ by
          rcases embeds_iff.mp hEmb with ⟨f, hf_emb⟩
          rcases hG_edges with ⟨e, he⟩
          have he' := (isEmbed_iff.mp hf_emb).2.image_mem he
          rw [edges_empty] at he'
          exact Finset.notMem_empty _ he',
         fun W _ ↦ embeds_iff.mpr ⟨IsEmpty.elim hne, isEmbed_iff.mpr ⟨IsEmpty.elim hne,
          isHom_iff.mpr fun e he ↦ by
            rcases Finset.eq_empty_or_nonempty e with rfl | ⟨u, _⟩
            · have := F.edge_card ∅ he
              simp only [Finset.card_empty] at this
              omega
            · exact IsEmpty.elim hne u⟩⟩⟩
      exact Nat.eq_zero_of_le_zero hle
    rw [her0, Nat.cast_zero]
    positivity

/-- Boundary witness showing that if both `U_F` and `G.edges` are empty (`U_G = Fin 1`),
`G` is vacuously `2`-tightly connected and not homomorphic to `F`, while
`erdosRogersNumber F G n = n` for all `n ≥ 1`. -/
theorem erdosRogersNumber_empty_empty_fin1 {r : ℕ} :
    IsTightlyConnected (empty r (Fin 1)) 2 ∧
      (¬ ∃ φ : Fin 1 → Empty, (empty r (Fin 1)).IsHom (empty r Empty) φ) ∧
      ∀ n : ℕ, 1 ≤ n → erdosRogersNumber (empty r Empty) (empty r (Fin 1)) n = n := by
  refine ⟨?_, fun ⟨φ, _⟩ ↦ IsEmpty.elim inferInstance (φ 0), fun n hn ↦ ?_⟩
  · rw [isTightlyConnected_def]
    exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by ext e; simp [edges_empty], fun i ↦ Fin.elim0 i⟩
  · refine le_antisymm (erdosRogersNumber_le_self _ _ n)
      (le_erdosRogersNumber_of_forall _ _ le_rfl ?_)
    intro H hnoG
    exfalso
    apply hnoG
    have hn_pos : 0 < n := by omega
    refine embeds_iff.mpr ⟨fun _ ↦ ⟨0, hn_pos⟩,
      isEmbed_iff.mpr ⟨fun a b _ ↦ Subsingleton.elim a b,
        isHom_iff.mpr fun e he ↦ by
          rw [edges_empty] at he
          exact False.elim (Finset.notMem_empty e he)⟩⟩

end NotHomomorphicUpper

end Papers.arxiv_2504_03138
