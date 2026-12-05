module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingzeng Wu, Wenwei Zhang, and Hong-Jian Lai
   (arXiv metadata lists Tingzeng Wu), "Two identities of hook immanantal polynomials of (di)graphs
   and their applications" (arXiv metadata title: "On the edge reconstruction of the second
   immanantal polynomials of undirected graph and digraph"), arXiv:2507.14607v1,
   https://arxiv.org/abs/2507.14607. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2507_14607.Section2Matrix
public import Papers.arxiv_2507_14607.Section3Matrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Hook Immanantal Polynomial Identities and Edge Reconstruction for Simple Graphs

This module proves the adjacency hook immanantal polynomial differential identity for finite
simple graphs (Theorem 2 of the source paper), the constant-term and coefficient reconstruction
formulas, the sharp repaired edge-reconstruction results (Theorem 4 and Corollaries 3.1 and 3.2
under `n < m` or `m = 0`), a concrete non-vacuity witness, and concrete counterexamples on `Fin 4`,
`Fin 5`, and `Fin 6` refuting the literal `m ≠ n` reconstruction claims when `1 ≤ m < n`. All
results live in `namespace Papers.arxiv_2507_14607` and use only standard Lean axioms.

## Main declarations

- **Differential identities**: `theorem_2_deck`, `theorem_2`.
- **Constant-term and coefficient formulas**: `theorem_4_eval_zero`, `theorem_4_coeff`.
- **Vanishing rim-hook deck sums**: `graphVertRimDeck_sum_card_eq_zero`,
  `graphHorizRimDeck_sum_one_eq_zero`.
- **Sharp reconstruction theorems and witness**: `theorem_4`, `corollary_3_1`, `corollary_3_2`,
  `theorem_4_nonvacuous`.
- **Counterexamples to literal `m ≠ n` reconstruction**: `theorem_4_counterexample_fin4`,
  `corollary_3_1_counterexample`, `corollary_3_2_counterexample`,
  `theorem_4_counterexample_fin5`, `theorem_4_counterexample_fin6`.
-/

namespace Papers.arxiv_2507_14607

open Polynomial
open scoped Matrix

public section

/-! ### Private Combinatorial and Matrix Helpers for Simple Graphs -/

section Helpers

private lemma card_subtype_ne_two {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Fintype.card {x : V // x ≠ u ∧ x ≠ v} = Fintype.card V - 2 ∧ 2 ≤ Fintype.card V := by
  have hsub : Finset.univ.filter (fun x : V ↦ x ≠ u ∧ x ≠ v) =
      (Finset.univ : Finset V) \ {u, v} := by
    ext x
    simp
  have hcard : Fintype.card {x : V // x ≠ u ∧ x ≠ v} = Fintype.card V - 2 := by
    rw [Fintype.card_subtype, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_pair huv]
  have hle : 2 ≤ Fintype.card V := by
    calc
      2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  exact ⟨hcard, hle⟩

private lemma adjMatrix_charmatrix_isSymm {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (G.adjMatrix R).charmatrix.IsSymm := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
    G.adj_comm, eq_comm]

private lemma zeroSymEntry_charmatrix_diag {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (R : Type*) [CommRing R] (i : Fin n) :
    zeroSymEntry (G.adjMatrix R).charmatrix i i =
      (G.adjMatrix R).charmatrix + Matrix.single i i (-Polynomial.X) := by
  rw [zeroSymEntry_self, zeroEntry_eq_add_single_neg]
  have hdiag : (G.adjMatrix R).charmatrix i i = Polynomial.X := by
    simp [Matrix.charmatrix_apply_eq, SimpleGraph.adjMatrix_apply]
  rw [hdiag]

private lemma zeroSymEntry_charmatrix_edge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (R : Type*) [CommRing R] {u v : Fin n} (huv : u ≠ v) :
    let _ : DecidableRel (G.deleteEdges {s(u, v)}).Adj := Classical.decRel _
    zeroSymEntry (G.adjMatrix R).charmatrix u v =
      ((G.deleteEdges {s(u, v)}).adjMatrix R).charmatrix := by
  let _ : DecidableRel (G.deleteEdges {s(u, v)}).Adj := Classical.decRel _
  refine Matrix.ext fun s t ↦ ?_
  simp only [zeroSymEntry_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  by_cases hst : s = t
  · subst hst
    have h1 : ¬ (s = u ∧ s = v) := fun h ↦ huv (h.1.symm.trans h.2)
    have h2 : ¬ (s = v ∧ s = u) := fun h ↦ huv (h.2.symm.trans h.1)
    simp [h1, h2]
  · by_cases hpair : (s = u ∧ t = v) ∨ (s = v ∧ t = u)
    · simp [hst, hpair]
    · simp [hst, hpair]

private lemma finEdgePairs_image {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)).image
        (fun p ↦ s(p.1, p.2)) = G.edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Prod.exists, Sym2.eq_iff]
    constructor
    · rintro ⟨a, b, ⟨_, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hab
      · exact hab.symm
    · intro huv
      rcases lt_or_gt_of_ne huv.ne with hlt | hgt
      · exact ⟨u, v, ⟨hlt, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, u, ⟨hgt, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

private lemma finEdgePairs_injOn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)) := by
  intro p hp q hq heq
  have hp' : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1
  have hq' : q.1 < q.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.1
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exact absurd (h1 ▸ h2 ▸ hp') (not_lt_of_gt hq')

private lemma theorem_2_deck_fin {n : ℕ} {R : Type*} [CommRing R]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) :
    ((G.edgeFinset.card : R) - (n : R)) • graphHookPoly .adj k G R +
        Polynomial.X * (graphHookPoly .adj k G R).derivative =
      (graphEdgePolyDeck k G R).sum - (graphHorizRimDeck k G R).sum +
        (graphVertRimDeck k G R).sum := by
  by_cases hkn : k ≤ n
  · classical
    let B : Matrix (Fin n) (Fin n) (Polynomial R) := (G.adjMatrix R).charmatrix
    let E : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)
    have hEcard : E.card = G.edgeFinset.card := by
      rw [← finEdgePairs_image G, Finset.card_image_of_injOn (finEdgePairs_injOn G)]
    have h33 := lemma_3_3_of_subset hk1 B (adjMatrix_charmatrix_isSymm G R) E
      (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
      (fun p hlt hne ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
        by_contra hnadj
        apply hne
        simp [B, Matrix.charmatrix_apply_ne _ _ _ hlt.ne, SimpleGraph.adjMatrix_apply, hnadj])
      Finset.univ (fun _ _ ↦ Finset.mem_univ _)
    have hDcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    have hdiag : (∑ i : Fin n, (zeroSymEntry B i i).hookImmanant k) =
        (n : Polynomial R) * B.hookImmanant k - Polynomial.X * (B.hookImmanant k).derivative := by
      have hterm : ∀ i : Fin n, (zeroSymEntry B i i).hookImmanant k =
          B.hookImmanant k + (-Polynomial.X) *
            ((deleteRowCol (G.adjMatrix R) i).hookImmanantPoly k +
              (deleteRowCol (G.adjMatrix R) i).hookImmanantPoly (k - 1)) := fun i ↦ by
        rw [zeroSymEntry_charmatrix_diag G R i,
          Matrix.hookImmanant_add_single_diag B i (-Polynomial.X) hk1 (by simpa using hkn)]
        have hdel : B.submatrix (Subtype.val : {x : Fin n // x ≠ i} → Fin n) Subtype.val =
            (deleteRowCol (G.adjMatrix R) i).charmatrix := by
          rw [← deleteRowCol_def, deleteRowCol_charmatrix]
        rw [hdel, Matrix.hookImmanantPoly_def, Matrix.hookImmanantPoly_def]
      calc
        (∑ i : Fin n, (zeroSymEntry B i i).hookImmanant k)
            = ∑ i : Fin n, (B.hookImmanant k + (-Polynomial.X) *
                ((deleteRowCol (G.adjMatrix R) i).hookImmanantPoly k +
                  (deleteRowCol (G.adjMatrix R) i).hookImmanantPoly (k - 1))) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (n : Polynomial R) * B.hookImmanant k + (-Polynomial.X) *
              ∑ i : Fin n, ((deleteRowCol (G.adjMatrix R) i).hookImmanantPoly k +
                (deleteRowCol (G.adjMatrix R) i).hookImmanantPoly (k - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
        _ = (n : Polynomial R) * B.hookImmanant k -
              Polynomial.X * (B.hookImmanant k).derivative := by
          rw [← lemma_2_5 hk1 (G.adjMatrix R), Matrix.hookImmanantPoly_def]
          ring
    have hBsq : ∀ p ∈ E, B p.1 p.2 ^ 2 = 1 := fun p hp ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      have hval : B p.1 p.2 = -1 := by
        simp [B, Matrix.charmatrix_apply_ne _ _ _ hp'.1.ne, SimpleGraph.adjMatrix_apply, hp'.2]
      rw [hval]
      ring
    have hedgeSum : (∑ p ∈ E, (zeroSymEntry B p.1 p.2).hookImmanant k) =
        (graphEdgePolyDeck k G R).sum := by
      rw [graphEdgePolyDeck_sum, ← finEdgePairs_image G,
        Finset.sum_image (finEdgePairs_injOn G)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1.ne
      rw [zeroSymEntry_charmatrix_edge G R hne]
      let _ : DecidableRel (G.deleteEdges {s(p.1, p.2)}).Adj := Classical.decRel _
      rw [graphHookPoly_adj, Matrix.hookImmanantPoly_def]
    have hhorizSum : (∑ p ∈ E, B p.1 p.2 ^ 2 * horizRimImmanant k B p.1 p.2) =
        (graphHorizRimDeck k G R).sum := by
      rw [graphHorizRimDeck_sum, ← finEdgePairs_image G,
        Finset.sum_image (finEdgePairs_injOn G)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hBsq p hp, one_mul, horizRimImmanant_charmatrix_adjMatrix, graphHorizRimPolySym2_mk]
    have hvertSum : (∑ p ∈ E, B p.1 p.2 ^ 2 * vertRimImmanant k B p.1 p.2) =
        (graphVertRimDeck k G R).sum := by
      rw [graphVertRimDeck_sum, ← finEdgePairs_image G,
        Finset.sum_image (finEdgePairs_injOn G)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hBsq p hp, one_mul, vertRimImmanant_charmatrix_adjMatrix, graphVertRimPolySym2_mk]
    rw [hEcard, hDcard, Nat.sub_self, Nat.cast_zero, sub_zero, hdiag, hedgeSum, hhorizSum,
      hvertSum] at h33
    have hBhook : B.hookImmanant k = graphHookPoly .adj k G R := by
      rw [graphHookPoly_adj, Matrix.hookImmanantPoly_def]
    rw [hBhook] at h33
    have hsmul : ((G.edgeFinset.card : R) - (n : R)) • graphHookPoly .adj k G R =
        ((G.edgeFinset.card : Polynomial R) - (n : Polynomial R)) * graphHookPoly .adj k G R := by
      rw [Polynomial.smul_eq_C_mul, map_sub, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
    rw [hsmul]
    linear_combination h33
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have hG : graphHookPoly .adj k G R = 0 := by
      rw [graphHookPoly_adj]
      exact Matrix.hookImmanantPoly_of_card_lt (by simpa using hlt) _
    have hedge : (graphEdgePolyDeck k G R).sum = 0 := by
      rw [graphEdgePolyDeck_sum]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [graphHookPoly_adj]
      exact Matrix.hookImmanantPoly_of_card_lt (by simpa using hlt) _
    have hhoriz : (graphHorizRimDeck k G R).sum = 0 := by
      rw [graphHorizRimDeck_sum]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he).ne
        have ⟨hc, h2⟩ := card_subtype_ne_two huv
        rw [Fintype.card_fin] at hc h2
        rw [graphHorizRimPolySym2_mk, graphHorizRimPoly_def]
        split_ifs with hk2
        · exact Matrix.hookImmanantPoly_of_card_lt (by omega) _
        · rfl
    have hvert : (graphVertRimDeck k G R).sum = 0 := by
      rw [graphVertRimDeck_sum]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he).ne
        have ⟨hc, h2⟩ := card_subtype_ne_two huv
        rw [Fintype.card_fin] at hc h2
        rw [graphVertRimPolySym2_mk, graphVertRimPoly_def]
        have hne1 : k ≠ 1 := by omega
        simp only [hne1, and_false, ↓reduceIte]
        exact Matrix.hookImmanantPoly_of_card_lt (by omega) _
    simp [hG, hedge, hhoriz, hvert]

end Helpers

/-! ### Hook Immanantal Polynomial Identity for Simple Graphs -/

section Theorem2

/-- Deck-sum form of the adjacency hook immanantal polynomial differential identity for a finite
simple graph `G`:
`(|E(G)| - |V(G)|) • Φ_k^A(G, x) + x * (Φ_k^A(G, x))'` equals the edge-deleted deck sum minus the
horizontal rim-hook deck sum plus the vertical rim-hook deck sum. -/
theorem theorem_2_deck {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) :
    ((G.edgeFinset.card : R) - (Fintype.card V : R)) • graphHookPoly .adj k G R +
        Polynomial.X * (graphHookPoly .adj k G R).derivative =
      (graphEdgePolyDeck k G R).sum - (graphHorizRimDeck k G R).sum +
        (graphVertRimDeck k G R).sum := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let _ : DecidableRel G'.Adj := Classical.decRel _
  let φ : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [G'] }
  have hhook : graphHookPoly .adj k G R = graphHookPoly .adj k G' R :=
    graphHookPoly_iso φ .adj k
  have hedgeDeck : graphEdgePolyDeck k G R = graphEdgePolyDeck k G' R :=
    graphEdgePolyDeck_iso φ k
  have hhorizDeck : graphHorizRimDeck k G R = graphHorizRimDeck k G' R :=
    graphHorizRimDeck_iso φ k
  have hvertDeck : graphVertRimDeck k G R = graphVertRimDeck k G' R :=
    graphVertRimDeck_iso φ k
  have hedgeCard : G.edgeFinset.card = G'.edgeFinset.card := by
    have hc := congrArg Multiset.card hedgeDeck
    simpa [graphEdgePolyDeck_card] using hc
  rw [hhook, hedgeDeck, hhorizDeck, hvertDeck, hedgeCard]
  exact theorem_2_deck_fin G' hk1

/-- Edge-sum form of the adjacency hook immanantal polynomial differential identity for a finite
simple graph `G`. -/
theorem theorem_2 {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) :
    ((G.edgeFinset.card : R) - (Fintype.card V : R)) • graphHookPoly .adj k G R +
        Polynomial.X * (graphHookPoly .adj k G R).derivative =
      ∑ e ∈ G.edgeFinset,
        (@graphHookPoly V .adj k (G.deleteEdges {e}) R _ _ _ (Classical.decRel _) -
          graphHorizRimPolySym2 k G e R + graphVertRimPolySym2 k G e R) := by
  rw [theorem_2_deck G hk1, graphEdgePolyDeck_sum, graphHorizRimDeck_sum, graphVertRimDeck_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

end Theorem2

/-! ### Constant-Term Formula, Sharp Edge Reconstruction, and Corollaries -/

section Reconstruction

/-- Constant-term formula for the adjacency hook immanantal polynomial over a field `K` whenever
`(|E(G)| : K) ≠ (|V(G)| : K)`. -/
theorem theorem_4_eval_zero {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k)
    (hmn : (G.edgeFinset.card : K) ≠ (Fintype.card V : K)) :
    (graphHookPoly .adj k G K).eval 0 =
      ((graphEdgePolyDeck k G K).sum.eval 0 - (graphHorizRimDeck k G K).sum.eval 0 +
        (graphVertRimDeck k G K).sum.eval 0) /
        ((G.edgeFinset.card : K) - (Fintype.card V : K)) := by
  have h := eval_zero_of_euler_ode hmn (theorem_2_deck G hk1)
  simpa [Polynomial.eval_add, Polynomial.eval_sub] using h

/-- Explicit coefficient formula for the adjacency hook immanantal polynomial over a
characteristic-zero field `K` when `|V(G)| < |E(G)|`. -/
theorem theorem_4_coeff {V K : Type*} [Fintype V] [DecidableEq V] [Field K] [CharZero K]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k)
    (hgt : Fintype.card V < G.edgeFinset.card) (j : ℕ) :
    (graphHookPoly .adj k G K).coeff j =
      ((graphEdgePolyDeck k G K).sum - (graphHorizRimDeck k G K).sum +
        (graphVertRimDeck k G K).sum).coeff j /
        ((G.edgeFinset.card : K) - (Fintype.card V : K) + (j : K)) :=
  coeff_of_euler_ode_of_gt hgt (theorem_2_deck G hk1) j

/-- For `k = |V(G)|`, the vertical 2-rim-hook deck sum vanishes identically. -/
theorem graphVertRimDeck_sum_card_eq_zero {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphVertRimDeck (Fintype.card V) G R).sum = 0 := by
  rw [graphVertRimDeck_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he).ne
    have ⟨hc, h2⟩ := card_subtype_ne_two huv
    rw [graphVertRimPolySym2_mk, graphVertRimPoly_def]
    have hne1 : Fintype.card V ≠ 1 := by omega
    simp only [hne1, and_false, ↓reduceIte]
    exact Matrix.hookImmanantPoly_of_card_lt (by omega) _

/-- For `k = 1`, the horizontal 2-rim-hook deck sum vanishes identically. -/
theorem graphHorizRimDeck_sum_one_eq_zero {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphHorizRimDeck 1 G R).sum = 0 := by
  rw [graphHorizRimDeck_sum]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [graphHorizRimPolySym2_mk, graphHorizRimPoly_def]
    simp

private lemma graphHookPoly_eq_of_edgeCard_and_rhs_eq
    {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [CommRing R] [IsDomain R] [CharZero R]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V = Fintype.card W) {k : ℕ} (hk1 : 1 ≤ k)
    (hedge : G₁.edgeFinset.card = G₂.edgeFinset.card)
    (hrhs : (graphEdgePolyDeck k G₁ R).sum - (graphHorizRimDeck k G₁ R).sum +
        (graphVertRimDeck k G₁ R).sum =
      (graphEdgePolyDeck k G₂ R).sum - (graphHorizRimDeck k G₂ R).sum +
        (graphVertRimDeck k G₂ R).sum)
    (hm : Fintype.card V < G₁.edgeFinset.card ∨ G₁.edgeFinset.card = 0) :
    graphHookPoly .adj k G₁ R = graphHookPoly .adj k G₂ R := by
  rcases hm with hgt | hm0
  · have h1 := theorem_2_deck (R := R) G₁ hk1
    have h2 := theorem_2_deck (R := R) G₂ hk1
    rw [← hcard, ← hedge] at h2
    exact poly_eq_of_euler_ode_of_gt hgt (h1.trans (hrhs.trans h2.symm))
  · have hm1 : G₁.edgeFinset = ∅ := Finset.card_eq_zero.mp hm0
    have hm2 : G₂.edgeFinset = ∅ := Finset.card_eq_zero.mp (hedge.symm.trans hm0)
    have hno1 : ∀ a b : V, ¬ G₁.Adj a b := fun a b hab ↦ by
      have hmem : s(a, b) ∈ G₁.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
      rw [hm1] at hmem
      exact Finset.notMem_empty _ hmem
    have hno2 : ∀ a b : W, ¬ G₂.Adj a b := fun a b hab ↦ by
      have hmem : s(a, b) ∈ G₂.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
      rw [hm2] at hmem
      exact Finset.notMem_empty _ hmem
    let φ : G₁ ≃g G₂ :=
      { toEquiv := Fintype.equivOfCardEq hcard
        map_rel_iff' := by
          intro a b
          simp [hno1, hno2] }
    exact graphHookPoly_iso φ .adj k

/-- Sharp edge reconstruction of the `k`-th adjacency hook immanantal polynomial over a
characteristic-zero integral domain `R`: if `G₁` and `G₂` have the same vertex count, equal
edge-deleted and horizontal/vertical 2-rim-hook decks, and satisfy `|V| < |E|` or `|E| = 0`, then
their `k`-th adjacency hook immanantal polynomials agree. -/
theorem theorem_4 {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [CommRing R] [IsDomain R] [CharZero R]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V = Fintype.card W) {k : ℕ} (hk1 : 1 ≤ k)
    (hEdge : graphEdgePolyDeck k G₁ R = graphEdgePolyDeck k G₂ R)
    (hHoriz : graphHorizRimDeck k G₁ R = graphHorizRimDeck k G₂ R)
    (hVert : graphVertRimDeck k G₁ R = graphVertRimDeck k G₂ R)
    (hm : Fintype.card V < G₁.edgeFinset.card ∨ G₁.edgeFinset.card = 0) :
    graphHookPoly .adj k G₁ R = graphHookPoly .adj k G₂ R := by
  have hedge : G₁.edgeFinset.card = G₂.edgeFinset.card := by
    simpa [graphEdgePolyDeck_card] using congrArg Multiset.card hEdge
  refine graphHookPoly_eq_of_edgeCard_and_rhs_eq G₁ G₂ hcard hk1 hedge ?_ hm
  rw [hEdge, hHoriz, hVert]

/-- Sharp edge reconstruction of the adjacency permanental polynomial (`k = |V|`) from the
edge-deleted deck and the horizontal 2-rim-hook deck alone when `1 ≤ |V|` and `|V| < |E|` or
`|E| = 0`. -/
theorem corollary_3_1 {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [CommRing R] [IsDomain R] [CharZero R]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V = Fintype.card W) (hn : 1 ≤ Fintype.card V)
    (hEdge : graphEdgePolyDeck (Fintype.card V) G₁ R = graphEdgePolyDeck (Fintype.card W) G₂ R)
    (hHoriz : graphHorizRimDeck (Fintype.card V) G₁ R = graphHorizRimDeck (Fintype.card W) G₂ R)
    (hm : Fintype.card V < G₁.edgeFinset.card ∨ G₁.edgeFinset.card = 0) :
    graphHookPoly .adj (Fintype.card V) G₁ R = graphHookPoly .adj (Fintype.card W) G₂ R := by
  rw [← hcard] at hEdge hHoriz ⊢
  have hedge : G₁.edgeFinset.card = G₂.edgeFinset.card := by
    simpa [graphEdgePolyDeck_card] using congrArg Multiset.card hEdge
  refine graphHookPoly_eq_of_edgeCard_and_rhs_eq G₁ G₂ hcard hn hedge ?_ hm
  rw [hEdge, hHoriz, graphVertRimDeck_sum_card_eq_zero G₁, hcard,
    graphVertRimDeck_sum_card_eq_zero G₂]

/-- Sharp edge reconstruction of the adjacency characteristic polynomial (`k = 1`) from the
edge-deleted deck and the vertical 2-rim-hook deck alone when `|V| < |E|` or `|E| = 0`. -/
theorem corollary_3_2 {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [CommRing R] [IsDomain R] [CharZero R]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V = Fintype.card W)
    (hEdge : graphEdgePolyDeck 1 G₁ R = graphEdgePolyDeck 1 G₂ R)
    (hVert : graphVertRimDeck 1 G₁ R = graphVertRimDeck 1 G₂ R)
    (hm : Fintype.card V < G₁.edgeFinset.card ∨ G₁.edgeFinset.card = 0) :
    graphHookPoly .adj 1 G₁ R = graphHookPoly .adj 1 G₂ R := by
  have hedge : G₁.edgeFinset.card = G₂.edgeFinset.card := by
    simpa [graphEdgePolyDeck_card] using congrArg Multiset.card hEdge
  refine graphHookPoly_eq_of_edgeCard_and_rhs_eq G₁ G₂ hcard le_rfl hedge ?_ hm
  rw [hEdge, hVert, graphHorizRimDeck_sum_one_eq_zero G₁, graphHorizRimDeck_sum_one_eq_zero G₂]

/-- Concrete non-vacuity witness for the sharp edge-count hypothesis `|V| < |E|`: the complete
graph `K_4` on `Fin 4` has `4` vertices and `6` edges. -/
theorem theorem_4_nonvacuous :
    let G : SimpleGraph (Fin 4) := ⊤
    Fintype.card (Fin 4) < G.edgeFinset.card ∧ G.edgeFinset.card = 6 := by
  decide

end Reconstruction

/-! ### Counterexamples Refuting Literal `m ≠ n` Reconstruction When `1 ≤ m < n` -/

section Counterexamples

private def v0 (m : ℕ) : Fin (m + 4) := ⟨0, by omega⟩
private def v1 (m : ℕ) : Fin (m + 4) := ⟨1, by omega⟩
private def v2 (m : ℕ) : Fin (m + 4) := ⟨2, by omega⟩
private def v3 (m : ℕ) : Fin (m + 4) := ⟨3, by omega⟩

private lemma v0_val (m : ℕ) : (v0 m).val = 0 := rfl
private lemma v1_val (m : ℕ) : (v1 m).val = 1 := rfl
private lemma v2_val (m : ℕ) : (v2 m).val = 2 := rfl
private lemma v3_val (m : ℕ) : (v3 m).val = 3 := rfl

private def starPlusIso (m : ℕ) : SimpleGraph (Fin (m + 4)) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private def triPlusIso (m : ℕ) : SimpleGraph (Fin (m + 4)) where
  Adj u v := u ≠ v ∧ u.val < 3 ∧ v.val < 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def pathPlusIso (m : ℕ) : SimpleGraph (Fin (m + 4)) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private lemma starPlusIso_edgeFinset (m : ℕ) [DecidableRel (starPlusIso m).Adj] :
    (starPlusIso m).edgeFinset =
      {s(v0 m, v1 m), s(v0 m, v2 m), s(v0 m, v3 m)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, starPlusIso, Fin.ext_iff,
      v0_val, v1_val, v2_val, v3_val]
    omega

private lemma triPlusIso_edgeFinset (m : ℕ) [DecidableRel (triPlusIso m).Adj] :
    (triPlusIso m).edgeFinset =
      {s(v0 m, v1 m), s(v0 m, v2 m), s(v1 m, v2 m)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, triPlusIso, ne_eq,
      Fin.ext_iff, v0_val, v1_val, v2_val]
    omega

private lemma starPlusIso_edgeCard (m : ℕ) [DecidableRel (starPlusIso m).Adj] :
    (starPlusIso m).edgeFinset.card = 3 := by
  rw [starPlusIso_edgeFinset]
  have h12 : s(v0 m, v1 m) ≠ s(v0 m, v2 m) := by simp [Fin.ext_iff, v0_val, v1_val, v2_val]
  have h13 : s(v0 m, v1 m) ≠ s(v0 m, v3 m) := by simp [Fin.ext_iff, v0_val, v1_val, v3_val]
  have h23 : s(v0 m, v2 m) ≠ s(v0 m, v3 m) := by simp [Fin.ext_iff, v0_val, v2_val, v3_val]
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma triPlusIso_edgeCard (m : ℕ) [DecidableRel (triPlusIso m).Adj] :
    (triPlusIso m).edgeFinset.card = 3 := by
  rw [triPlusIso_edgeFinset]
  have h12 : s(v0 m, v1 m) ≠ s(v0 m, v2 m) := by simp [Fin.ext_iff, v0_val, v1_val, v2_val]
  have h13 : s(v0 m, v1 m) ≠ s(v1 m, v2 m) := by simp [Fin.ext_iff, v0_val, v1_val, v2_val]
  have h23 : s(v0 m, v2 m) ≠ s(v1 m, v2 m) := by simp [Fin.ext_iff, v0_val, v1_val, v2_val]
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma swap_val_fin {n : ℕ} (a b x : Fin n) :
    (Equiv.swap a b x).val =
      if x.val = a.val then b.val else if x.val = b.val then a.val else x.val := by
  by_cases hxa : x = a
  · subst hxa; simp
  · by_cases hxb : x = b
    · subst hxb; simp [Fin.val_ne_of_ne hxa]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      simp [Fin.val_ne_of_ne hxa, Fin.val_ne_of_ne hxb]

private lemma starPlusIso_deleteEdge_iso (m : ℕ) {e : Sym2 (Fin (m + 4))}
    (he : e ∈ ({s(v0 m, v1 m), s(v0 m, v2 m), s(v0 m, v3 m)} : Finset (Sym2 (Fin (m + 4))))) :
    Nonempty (((starPlusIso m).deleteEdges {e}) ≃g pathPlusIso m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · refine ⟨{ toEquiv := Equiv.swap (v1 m) (v3 m), map_rel_iff' := ?_ }⟩
    intro a b
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      pathPlusIso, starPlusIso, swap_val_fin, Fin.ext_iff, v0_val, v1_val, v3_val]
    grind
  · refine ⟨{ toEquiv := Equiv.swap (v2 m) (v3 m), map_rel_iff' := ?_ }⟩
    intro a b
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      pathPlusIso, starPlusIso, swap_val_fin, Fin.ext_iff, v0_val, v2_val, v3_val]
    grind
  · refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩
    intro a b
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      Equiv.refl_apply, pathPlusIso, starPlusIso, Fin.ext_iff, v0_val, v3_val]
    omega

private lemma triPlusIso_deleteEdge_iso (m : ℕ) {e : Sym2 (Fin (m + 4))}
    (he : e ∈ ({s(v0 m, v1 m), s(v0 m, v2 m), s(v1 m, v2 m)} : Finset (Sym2 (Fin (m + 4))))) :
    Nonempty (((triPlusIso m).deleteEdges {e}) ≃g pathPlusIso m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · refine ⟨{ toEquiv := Equiv.swap (v0 m) (v2 m), map_rel_iff' := ?_ }⟩
    intro a b
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      pathPlusIso, triPlusIso, ne_eq, swap_val_fin, Fin.ext_iff, v0_val, v1_val, v2_val]
    grind
  · refine ⟨{ toEquiv := Equiv.swap (v0 m) (v1 m), map_rel_iff' := ?_ }⟩
    intro a b
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      pathPlusIso, triPlusIso, ne_eq, swap_val_fin, Fin.ext_iff, v0_val, v1_val, v2_val]
    grind
  · refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩
    intro a b
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
      Equiv.refl_apply, pathPlusIso, triPlusIso, ne_eq, Fin.ext_iff, v1_val, v2_val]
    omega

private lemma star_tri_edgeDeck_eq (m k : ℕ) (R : Type*) [CommRing R]
    [DecidableRel (starPlusIso m).Adj] [DecidableRel (triPlusIso m).Adj] :
    graphEdgePolyDeck k (starPlusIso m) R = graphEdgePolyDeck k (triPlusIso m) R := by
  classical
  have hS : graphEdgePolyDeck k (starPlusIso m) R =
      Multiset.replicate 3
        (@graphHookPoly _ .adj k (pathPlusIso m) R _ _ _ (Classical.decRel _)) := by
    rw [graphEdgePolyDeck_def]
    refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
    · rw [Multiset.card_map]; exact starPlusIso_edgeCard m
    · intro p hp
      rcases Multiset.mem_map.mp hp with ⟨e, he, rfl⟩
      have he' : e ∈ ({s(v0 m, v1 m), s(v0 m, v2 m), s(v0 m, v3 m)} : Finset _) := by
        rw [← starPlusIso_edgeFinset m]; exact he
      rcases starPlusIso_deleteEdge_iso m he' with ⟨φ⟩
      exact @graphHookPoly_iso _ _ R _ _ _ _ _ ((starPlusIso m).deleteEdges {e}) (pathPlusIso m)
        (Classical.decRel _) (Classical.decRel _) φ .adj k
  have hT : graphEdgePolyDeck k (triPlusIso m) R =
      Multiset.replicate 3
        (@graphHookPoly _ .adj k (pathPlusIso m) R _ _ _ (Classical.decRel _)) := by
    rw [graphEdgePolyDeck_def]
    refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
    · rw [Multiset.card_map]; exact triPlusIso_edgeCard m
    · intro p hp
      rcases Multiset.mem_map.mp hp with ⟨e, he, rfl⟩
      have he' : e ∈ ({s(v0 m, v1 m), s(v0 m, v2 m), s(v1 m, v2 m)} : Finset _) := by
        rw [← triPlusIso_edgeFinset m]; exact he
      rcases triPlusIso_deleteEdge_iso m he' with ⟨φ⟩
      exact @graphHookPoly_iso _ _ R _ _ _ _ _ ((triPlusIso m).deleteEdges {e}) (pathPlusIso m)
        (Classical.decRel _) (Classical.decRel _) φ .adj k
  rw [hS, hT]

private lemma deleteTwo_edgeless_adjMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v)
    (hno : ∀ x y : {x : V // x ≠ u ∧ x ≠ v}, ¬ G.Adj x.1 y.1)
    {d : ℕ} (hd : Fintype.card V - 2 = d) (j : ℕ) :
    ((deleteTwoVertices G u v).adjMatrix R).hookImmanantPoly j =
      ((0 : Matrix (Fin d) (Fin d) R)).hookImmanantPoly j := by
  have hc : Fintype.card {x : V // x ≠ u ∧ x ≠ v} = d :=
    (card_subtype_ne_two huv).1.trans hd
  let e : {x : V // x ≠ u ∧ x ≠ v} ≃ Fin d := Fintype.equivFinOfCardEq hc
  rw [← Matrix.hookImmanantPoly_reindex e j]
  congr 1
  ext x y
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
    deleteTwoVertices_adj, hno]

private lemma star_tri_rimDecks_eq (m k : ℕ) (R : Type*) [CommRing R]
    [DecidableRel (starPlusIso m).Adj] [DecidableRel (triPlusIso m).Adj] :
    graphHorizRimDeck k (starPlusIso m) R = graphHorizRimDeck k (triPlusIso m) R ∧
      graphVertRimDeck k (starPlusIso m) R = graphVertRimDeck k (triPlusIso m) R := by
  have hstarNo : ∀ u v : Fin (m + 4), (starPlusIso m).Adj u v →
      ∀ x y : {x : Fin (m + 4) // x ≠ u ∧ x ≠ v}, ¬ (starPlusIso m).Adj x.1 y.1 :=
    fun u v huv x y hxy ↦ by
      simp only [starPlusIso] at huv hxy
      have h1 := Fin.val_ne_of_ne x.2.1
      have h2 := Fin.val_ne_of_ne x.2.2
      have h3 := Fin.val_ne_of_ne y.2.1
      have h4 := Fin.val_ne_of_ne y.2.2
      omega
  have htriNo : ∀ u v : Fin (m + 4), (triPlusIso m).Adj u v →
      ∀ x y : {x : Fin (m + 4) // x ≠ u ∧ x ≠ v}, ¬ (triPlusIso m).Adj x.1 y.1 :=
    fun u v huv x y hxy ↦ by
      simp only [triPlusIso] at huv hxy
      have h1 := Fin.val_ne_of_ne x.2.1
      have h2 := Fin.val_ne_of_ne x.2.2
      have h3 := Fin.val_ne_of_ne y.2.1
      have h4 := Fin.val_ne_of_ne y.2.2
      have h5 := Fin.val_ne_of_ne huv.1
      have h6 := Fin.val_ne_of_ne hxy.1
      omega
  let pH : Polynomial R :=
    if 2 ≤ k then ((0 : Matrix (Fin (m + 2)) (Fin (m + 2)) R)).hookImmanantPoly (k - 2) else 0
  let pV : Polynomial R :=
    ((0 : Matrix (Fin (m + 2)) (Fin (m + 2)) R)).hookImmanantPoly k
  have hH_star : graphHorizRimDeck k (starPlusIso m) R = Multiset.replicate 3 pH := by
    rw [graphHorizRimDeck_def]
    refine Multiset.eq_replicate.mpr ⟨by rw [Multiset.card_map]; exact starPlusIso_edgeCard m, ?_⟩
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (starPlusIso m).Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_def.mpr he)
      rw [graphHorizRimPolySym2_mk, graphHorizRimPoly_def]
      simp only [pH, deleteTwo_edgeless_adjMatrix (R := R) (starPlusIso m) huv.ne
        (hstarNo u v huv) (d := m + 2) (by rw [Fintype.card_fin]; omega) (k - 2)]
  have hH_tri : graphHorizRimDeck k (triPlusIso m) R = Multiset.replicate 3 pH := by
    rw [graphHorizRimDeck_def]
    refine Multiset.eq_replicate.mpr ⟨by rw [Multiset.card_map]; exact triPlusIso_edgeCard m, ?_⟩
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (triPlusIso m).Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_def.mpr he)
      rw [graphHorizRimPolySym2_mk, graphHorizRimPoly_def]
      simp only [pH, deleteTwo_edgeless_adjMatrix (R := R) (triPlusIso m) huv.ne
        (htriNo u v huv) (d := m + 2) (by rw [Fintype.card_fin]; omega) (k - 2)]
  have hV_star : graphVertRimDeck k (starPlusIso m) R = Multiset.replicate 3 pV := by
    rw [graphVertRimDeck_def]
    refine Multiset.eq_replicate.mpr ⟨by rw [Multiset.card_map]; exact starPlusIso_edgeCard m, ?_⟩
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (starPlusIso m).Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_def.mpr he)
      have hc := (card_subtype_ne_two huv.ne).1
      rw [Fintype.card_fin] at hc
      have hne0 : Fintype.card {x : Fin (m + 4) // x ≠ u ∧ x ≠ v} ≠ 0 := by omega
      rw [graphVertRimPolySym2_mk, graphVertRimPoly_def]
      simp only [pV, hne0, false_and, ↓reduceIte,
        deleteTwo_edgeless_adjMatrix (R := R) (starPlusIso m) huv.ne
          (hstarNo u v huv) (d := m + 2) (by rw [Fintype.card_fin]; omega) k]
  have hV_tri : graphVertRimDeck k (triPlusIso m) R = Multiset.replicate 3 pV := by
    rw [graphVertRimDeck_def]
    refine Multiset.eq_replicate.mpr ⟨by rw [Multiset.card_map]; exact triPlusIso_edgeCard m, ?_⟩
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (triPlusIso m).Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_def.mpr he)
      have hc := (card_subtype_ne_two huv.ne).1
      rw [Fintype.card_fin] at hc
      have hne0 : Fintype.card {x : Fin (m + 4) // x ≠ u ∧ x ≠ v} ≠ 0 := by omega
      rw [graphVertRimPolySym2_mk, graphVertRimPoly_def]
      simp only [pV, hne0, false_and, ↓reduceIte,
        deleteTwo_edgeless_adjMatrix (R := R) (triPlusIso m) huv.ne
          (htriNo u v huv) (d := m + 2) (by rw [Fintype.card_fin]; omega) k]
  exact ⟨hH_star.trans hH_tri.symm, hV_star.trans hV_tri.symm⟩

private lemma eval_hookImmanantPoly_fin {n : ℕ} {R : Type*} [CommRing R] (k : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (x : R) :
    (M.hookImmanantPoly k).eval x = (x • (1 : Matrix (Fin n) (Fin n) R) - M).hookImmanant k := by
  rw [Matrix.hookImmanantPoly_def, Matrix.hookImmanant_fin_eq_sum_hookChar,
    Matrix.hookImmanant_fin_eq_sum_hookChar]
  change Polynomial.evalRingHom x _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, map_intCast, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (M.charmatrix (σ i) i).eval x = (x • (1 : Matrix (Fin n) (Fin n) R) - M) (σ i) i
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

private def extendPerm {d n : ℕ} (hd : d ≤ n) (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin n) where
  toFun i := if h : i.val < d then ⟨(τ ⟨i.val, h⟩).val, by omega⟩ else i
  invFun i := if h : i.val < d then ⟨(τ.symm ⟨i.val, h⟩).val, by omega⟩ else i
  left_inv i := by
    by_cases h : i.val < d
    · simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    by_cases h : i.val < d
    · simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

private lemma extendPerm_eq_of_fix {d n : ℕ} (hd : d ≤ n) (σ : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, d ≤ i.val → σ i = i) :
    ∃ τ : Equiv.Perm (Fin d), σ = extendPerm hd τ := by
  have hlt : ∀ i : Fin n, i.val < d → (σ i).val < d := fun i hi ↦ by
    by_contra hge
    have heq := σ.injective (hfix (σ i) (by omega)).symm
    rw [← heq] at hge
    omega
  have hlt' : ∀ i : Fin n, i.val < d → (σ.symm i).val < d := fun i hi ↦ by
    by_contra hge
    have h1 := hfix (σ.symm i) (by omega)
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1] at hge
    omega
  let τ : Equiv.Perm (Fin d) :=
    { toFun := fun i ↦ ⟨(σ ⟨i.val, by omega⟩).val, hlt ⟨i.val, by omega⟩ i.isLt⟩
      invFun := fun i ↦ ⟨(σ.symm ⟨i.val, by omega⟩).val, hlt' ⟨i.val, by omega⟩ i.isLt⟩
      left_inv := fun i ↦ Fin.ext <| by simp
      right_inv := fun i ↦ Fin.ext <| by simp }
  refine ⟨τ, ?_⟩
  ext i
  by_cases hi : i.val < d
  · simp [extendPerm, τ, hi]
  · simp [extendPerm, hi, hfix i (by omega)]

private lemma extendPerm_swap {d n : ℕ} (hd : d ≤ n) (a b : Fin d) :
    extendPerm hd (Equiv.swap a b) =
      Equiv.swap ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := by
  ext i
  by_cases hi : i.val < d
  · simp only [extendPerm, hi, ↓reduceDIte, Equiv.coe_fn_mk, swap_val_fin]
  · simp only [extendPerm, hi, ↓reduceDIte, Equiv.coe_fn_mk, swap_val_fin]
    split_ifs <;> omega

private lemma hookChar_swap_eq (m k : ℕ) (a b : Fin (m + 4)) (hab : a ≠ b) :
    Nat.Partition.hookChar (m + 4) k (Equiv.swap a b) =
      Nat.Partition.hookChar (m + 4) k (Equiv.swap (v0 m) (v1 m)) := by
  have h01 : v0 m ≠ v1 m := by simp [Fin.ext_iff, v0_val, v1_val]
  have h1 : ∀ c : Fin (m + 4), c ≠ v0 m →
      Nat.Partition.hookChar (m + 4) k (Equiv.swap (v0 m) c) =
        Nat.Partition.hookChar (m + 4) k (Equiv.swap (v0 m) (v1 m)) := fun c hc ↦ by
    have hconj : Equiv.swap (v1 m) c * Equiv.swap (v0 m) (v1 m) *
        (Equiv.swap (v1 m) c)⁻¹ = Equiv.swap (v0 m) c := by
      ext x
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_swap]
      by_cases hx0 : x = v0 m
      · subst hx0
        rw [Equiv.swap_apply_of_ne_of_ne h01 hc.symm, Equiv.swap_apply_left,
          Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hxc : x = c
        · subst hxc
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne h01 hc.symm, Equiv.swap_apply_right]
        · by_cases hx1 : x = v1 m
          · subst hx1
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hc (Ne.symm hxc),
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx0 hxc]
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hxc, Equiv.swap_apply_of_ne_of_ne hx0 hx1,
              Equiv.swap_apply_of_ne_of_ne hx1 hxc, Equiv.swap_apply_of_ne_of_ne hx0 hxc]
    rw [← hconj, Nat.Partition.hookChar_conj]
  by_cases ha : a = v0 m
  · subst ha; exact h1 b hab.symm
  · by_cases hb : b = v0 m
    · subst hb; rw [Equiv.swap_comm]; exact h1 a ha
    · have hconj : Equiv.swap (v0 m) a * Equiv.swap (v0 m) b *
          (Equiv.swap (v0 m) a)⁻¹ = Equiv.swap a b := by
        ext x
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_swap]
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hb hab.symm, Equiv.swap_apply_left]
        · by_cases hxb : x = b
          · subst hxb
            rw [Equiv.swap_apply_of_ne_of_ne hb hab.symm, Equiv.swap_apply_right,
              Equiv.swap_apply_left, Equiv.swap_apply_right]
          · by_cases hx0 : x = v0 m
            · subst hx0
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha hab,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxa hxb]
            · rw [Equiv.swap_apply_of_ne_of_ne hx0 hxa, Equiv.swap_apply_of_ne_of_ne hx0 hxb,
                Equiv.swap_apply_of_ne_of_ne hx0 hxa, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      rw [← hconj, Nat.Partition.hookChar_conj]
      exact h1 b hb

private lemma star_eval_one (m k : ℕ) (R : Type*) [CommRing R]
    [DecidableRel (starPlusIso m).Adj] :
    (graphHookPoly .adj k (starPlusIso m) R).eval 1 =
      (Nat.Partition.hookChar (m + 4) k 1 : R) +
        3 * (Nat.Partition.hookChar (m + 4) k (Equiv.swap (v0 m) (v1 m)) : R) := by
  classical
  rw [graphHookPoly_adj, eval_hookImmanantPoly_fin, one_smul,
    Matrix.hookImmanant_fin_eq_sum_hookChar]
  let M : Matrix (Fin (m + 4)) (Fin (m + 4)) R := 1 - (starPlusIso m).adjMatrix R
  let S : Finset (Equiv.Perm (Fin (m + 4))) :=
    {1, Equiv.swap (v0 m) (v1 m), Equiv.swap (v0 m) (v2 m), Equiv.swap (v0 m) (v3 m)}
  have hfin4 : ∀ τ : Equiv.Perm (Fin 4),
      (∀ i : Fin 4, τ i = i ∨
        ((τ i).val = 0 ∧ (i.val = 1 ∨ i.val = 2 ∨ i.val = 3)) ∨
        (i.val = 0 ∧ ((τ i).val = 1 ∨ (τ i).val = 2 ∨ (τ i).val = 3))) →
      τ ∈ ({1, Equiv.swap (0 : Fin 4) 1, Equiv.swap (0 : Fin 4) 2,
        Equiv.swap (0 : Fin 4) 3} : Finset (Equiv.Perm (Fin 4))) := by
    decide
  have hsupp : ∀ σ : Equiv.Perm (Fin (m + 4)), σ ∉ S →
      (∏ i : Fin (m + 4), M (σ i) i) = 0 := fun σ hnotS ↦ by
    by_contra hprod
    have hcond : ∀ i : Fin (m + 4), σ i = i ∨ (starPlusIso m).Adj (σ i) i := fun i ↦ by
      by_contra h
      push Not at h
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [M, SimpleGraph.adjMatrix_apply, h.1, h.2]))
    have hfix : ∀ i : Fin (m + 4), 4 ≤ i.val → σ i = i := fun i hi ↦ by
      rcases hcond i with heq | hadj
      · exact heq
      · simp only [starPlusIso] at hadj; omega
    rcases extendPerm_eq_of_fix (by omega : 4 ≤ m + 4) σ hfix with ⟨τ, hστ⟩
    have hτcond : ∀ i : Fin 4, τ i = i ∨
        ((τ i).val = 0 ∧ (i.val = 1 ∨ i.val = 2 ∨ i.val = 3)) ∨
        (i.val = 0 ∧ ((τ i).val = 1 ∨ (τ i).val = 2 ∨ (τ i).val = 3)) := fun i ↦ by
      have hi := hcond ⟨i.val, by omega⟩
      rw [hστ] at hi
      simp only [extendPerm, starPlusIso, Fin.ext_iff, i.isLt, ↓reduceDIte, Equiv.coe_fn_mk] at hi
      rcases hi with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr h
    have hτmem := hfin4 τ hτcond
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτmem
    have hmem : σ ∈ S := by
      rw [hστ]
      rcases hτmem with rfl | rfl | rfl | rfl
      · have : extendPerm (by omega : 4 ≤ m + 4) (1 : Equiv.Perm (Fin 4)) = 1 := by
          ext i; by_cases h : i.val < 4 <;> simp [extendPerm]
        rw [this]; simp [S]
      · rw [extendPerm_swap]; simp [S, v0, v1]
      · rw [extendPerm_swap]; simp [S, v0, v2]
      · rw [extendPerm_swap]; simp [S, v0, v3]
    exact hnotS hmem
  have hsum : (∑ σ : Equiv.Perm (Fin (m + 4)),
      (Nat.Partition.hookChar (m + 4) k σ : R) * ∏ i : Fin (m + 4), M (σ i) i) =
      ∑ σ ∈ S, (Nat.Partition.hookChar (m + 4) k σ : R) * ∏ i : Fin (m + 4), M (σ i) i := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro σ _ hnotS
    rw [hsupp σ hnotS, mul_zero]
  have hprod1 : (∏ i : Fin (m + 4), M ((1 : Equiv.Perm (Fin (m + 4))) i) i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [M, SimpleGraph.adjMatrix_apply]
  have hprod_swap : ∀ c : Fin (m + 4), (starPlusIso m).Adj (v0 m) c →
      (∏ i : Fin (m + 4), M (Equiv.swap (v0 m) c i) i) = 1 := fun c hc ↦ by
    have hne : v0 m ≠ c := hc.ne
    have hsplit : (∏ i : Fin (m + 4), M (Equiv.swap (v0 m) c i) i) =
        ∏ i ∈ ({v0 m, c} : Finset (Fin (m + 4))), M (Equiv.swap (v0 m) c i) i := by
      rw [← Finset.prod_subset (Finset.subset_univ ({v0 m, c} : Finset (Fin (m + 4))))]
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
      simp [M, SimpleGraph.adjMatrix_apply]
    rw [hsplit, Finset.prod_pair hne, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hM1 : M c (v0 m) = -1 := by
      simp [M, SimpleGraph.adjMatrix_apply, hne.symm, hc.symm]
    have hM2 : M (v0 m) c = -1 := by
      simp [M, SimpleGraph.adjMatrix_apply, hne, hc]
    rw [hM1, hM2]
    ring
  have hneq : ∀ x y : Equiv.Perm (Fin (m + 4)),
      (∃ i : Fin (m + 4), x i ≠ y i) → x ≠ y := fun x y ⟨i, hi⟩ h ↦ hi (h ▸ rfl)
  have hd01 : (1 : Equiv.Perm (Fin (m + 4))) ≠ Equiv.swap (v0 m) (v1 m) :=
    hneq _ _ ⟨v0 m, by simp [Fin.ext_iff, v0_val, v1_val]⟩
  have hd02 : (1 : Equiv.Perm (Fin (m + 4))) ≠ Equiv.swap (v0 m) (v2 m) :=
    hneq _ _ ⟨v0 m, by simp [Fin.ext_iff, v0_val, v2_val]⟩
  have hd03 : (1 : Equiv.Perm (Fin (m + 4))) ≠ Equiv.swap (v0 m) (v3 m) :=
    hneq _ _ ⟨v0 m, by simp [Fin.ext_iff, v0_val, v3_val]⟩
  have hd12 : Equiv.swap (v0 m) (v1 m) ≠ Equiv.swap (v0 m) (v2 m) :=
    hneq _ _ ⟨v0 m, by simp [Fin.ext_iff, v1_val, v2_val]⟩
  have hd13 : Equiv.swap (v0 m) (v1 m) ≠ Equiv.swap (v0 m) (v3 m) :=
    hneq _ _ ⟨v0 m, by simp [Fin.ext_iff, v1_val, v3_val]⟩
  have hd23 : Equiv.swap (v0 m) (v2 m) ≠ Equiv.swap (v0 m) (v3 m) :=
    hneq _ _ ⟨v0 m, by simp [Fin.ext_iff, v2_val, v3_val]⟩
  rw [hsum]
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    hd01, hd02, hd03, hd12, hd13, hd23, or_self, not_false_eq_true]
  rw [hprod1,
    hprod_swap (v1 m) (Or.inl ⟨v0_val m, Or.inl (v1_val m)⟩),
    hprod_swap (v2 m) (Or.inl ⟨v0_val m, Or.inr (Or.inl (v2_val m))⟩),
    hprod_swap (v3 m) (Or.inl ⟨v0_val m, Or.inr (Or.inr (v3_val m))⟩),
    hookChar_swap_eq m k (v0 m) (v2 m) (by simp [Fin.ext_iff, v0_val, v2_val]),
    hookChar_swap_eq m k (v0 m) (v3 m) (by simp [Fin.ext_iff, v0_val, v3_val])]
  ring

private lemma tri_eval_one (m k : ℕ) (R : Type*) [CommRing R]
    [DecidableRel (triPlusIso m).Adj] :
    (graphHookPoly .adj k (triPlusIso m) R).eval 1 =
      (Nat.Partition.hookChar (m + 4) k 1 : R) +
        3 * (Nat.Partition.hookChar (m + 4) k (Equiv.swap (v0 m) (v1 m)) : R) -
        2 * (Nat.Partition.hookChar (m + 4) k (Equiv.swap (v0 m) (v1 m) *
          Equiv.swap (v1 m) (v2 m)) : R) := by
  classical
  rw [graphHookPoly_adj, eval_hookImmanantPoly_fin, one_smul,
    Matrix.hookImmanant_fin_eq_sum_hookChar]
  let M : Matrix (Fin (m + 4)) (Fin (m + 4)) R := 1 - (triPlusIso m).adjMatrix R
  let c : Equiv.Perm (Fin (m + 4)) := Equiv.swap (v0 m) (v1 m) * Equiv.swap (v1 m) (v2 m)
  let S : Finset (Equiv.Perm (Fin (m + 4))) :=
    {1, Equiv.swap (v0 m) (v1 m), Equiv.swap (v0 m) (v2 m), Equiv.swap (v1 m) (v2 m), c, c⁻¹}
  have h01 : v0 m ≠ v1 m := by simp [Fin.ext_iff, v0_val, v1_val]
  have h02 : v0 m ≠ v2 m := by simp [Fin.ext_iff, v0_val, v2_val]
  have h12 : v1 m ≠ v2 m := by simp [Fin.ext_iff, v1_val, v2_val]
  have hc_vals : c (v0 m) = v1 m ∧ c (v1 m) = v2 m ∧ c (v2 m) = v0 m := by
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
      simp [c, Equiv.Perm.mul_apply, swap_val_fin, v0_val, v1_val, v2_val]
  have hci_vals : c⁻¹ (v0 m) = v2 m ∧ c⁻¹ (v1 m) = v0 m ∧ c⁻¹ (v2 m) = v1 m :=
    ⟨(Equiv.symm_apply_eq c).mpr hc_vals.2.2.symm,
     (Equiv.symm_apply_eq c).mpr hc_vals.1.symm,
     (Equiv.symm_apply_eq c).mpr hc_vals.2.1.symm⟩
  have hc_fix : ∀ i : Fin (m + 4), 3 ≤ i.val → c i = i := fun i hi ↦ by
    have h0 : i ≠ v0 m := fun h ↦ by subst h; rw [v0_val] at hi; omega
    have h1 : i ≠ v1 m := fun h ↦ by subst h; rw [v1_val] at hi; omega
    have h2 : i ≠ v2 m := fun h ↦ by subst h; rw [v2_val] at hi; omega
    simp [c, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]
  have hci_fix : ∀ i : Fin (m + 4), 3 ≤ i.val → c⁻¹ i = i := fun i hi ↦
    (Equiv.symm_apply_eq c).mpr (hc_fix i hi).symm
  have hfin3 : ∀ τ : Equiv.Perm (Fin 3),
      τ ∈ ({1, Equiv.swap (0 : Fin 3) 1, Equiv.swap (0 : Fin 3) 2, Equiv.swap (1 : Fin 3) 2,
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2,
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹} :
          Finset (Equiv.Perm (Fin 3))) := by
    decide
  have hsupp : ∀ σ : Equiv.Perm (Fin (m + 4)), σ ∉ S →
      (∏ i : Fin (m + 4), M (σ i) i) = 0 := fun σ hnotS ↦ by
    by_contra hprod
    have hcond : ∀ i : Fin (m + 4), σ i = i ∨ (triPlusIso m).Adj (σ i) i := fun i ↦ by
      by_contra h
      push Not at h
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [M, SimpleGraph.adjMatrix_apply, h.1, h.2]))
    have hfix : ∀ i : Fin (m + 4), 3 ≤ i.val → σ i = i := fun i hi ↦ by
      rcases hcond i with heq | hadj
      · exact heq
      · exfalso; have := hadj.2.2; omega
    rcases extendPerm_eq_of_fix (by omega : 3 ≤ m + 4) σ hfix with ⟨τ, hστ⟩
    have hτmem := hfin3 τ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτmem
    have hmem : σ ∈ S := by
      rw [hστ]
      rcases hτmem with rfl | rfl | rfl | rfl | rfl | rfl
      · have : extendPerm (by omega : 3 ≤ m + 4) (1 : Equiv.Perm (Fin 3)) = 1 := by
          ext i; by_cases h : i.val < 3 <;> simp [extendPerm]
        rw [this]; simp [S]
      · rw [extendPerm_swap]; simp [S, v0, v1]
      · rw [extendPerm_swap]; simp [S, v0, v2]
      · rw [extendPerm_swap]; simp [S, v1, v2]
      · have : extendPerm (by omega : 3 ≤ m + 4)
            (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = c := by
          ext i
          by_cases h : i.val < 3
          · have hcases : i = v0 m ∨ i = v1 m ∨ i = v2 m := by
              simp only [Fin.ext_iff, v0_val, v1_val, v2_val]; omega
            rcases hcases with rfl | rfl | rfl
            · rw [hc_vals.1]
              simp only [extendPerm, Equiv.coe_fn_mk, v0_val, v1_val, Nat.reduceLT, ↓reduceDIte]
              exact (by decide :
                ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0).val = 1)
            · rw [hc_vals.2.1]
              simp only [extendPerm, Equiv.coe_fn_mk, v1_val, v2_val, Nat.reduceLT, ↓reduceDIte]
              exact (by decide :
                ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 1).val = 2)
            · rw [hc_vals.2.2]
              simp only [extendPerm, Equiv.coe_fn_mk, v0_val, v2_val, Nat.reduceLT, ↓reduceDIte]
              exact (by decide :
                ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 2).val = 0)
          · rw [hc_fix i (by omega)]; simp [extendPerm, h]
        rw [this]; simp [S]
      · have : extendPerm (by omega : 3 ≤ m + 4)
            (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ = c⁻¹ := by
          ext i
          by_cases h : i.val < 3
          · have hcases : i = v0 m ∨ i = v1 m ∨ i = v2 m := by
              simp only [Fin.ext_iff, v0_val, v1_val, v2_val]; omega
            rcases hcases with rfl | rfl | rfl
            · rw [hci_vals.1]
              simp only [extendPerm, Equiv.coe_fn_mk, v0_val, v2_val, Nat.reduceLT, ↓reduceDIte]
              exact (by decide :
                ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ 0).val = 2)
            · rw [hci_vals.2.1]
              simp only [extendPerm, Equiv.coe_fn_mk, v0_val, v1_val, Nat.reduceLT, ↓reduceDIte]
              exact (by decide :
                ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ 1).val = 0)
            · rw [hci_vals.2.2]
              simp only [extendPerm, Equiv.coe_fn_mk, v1_val, v2_val, Nat.reduceLT, ↓reduceDIte]
              exact (by decide :
                ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ 2).val = 1)
          · rw [hci_fix i (by omega)]; simp [extendPerm, h]
        rw [this]; simp [S]
    exact hnotS hmem
  have hsum : (∑ σ : Equiv.Perm (Fin (m + 4)),
      (Nat.Partition.hookChar (m + 4) k σ : R) * ∏ i : Fin (m + 4), M (σ i) i) =
      ∑ σ ∈ S, (Nat.Partition.hookChar (m + 4) k σ : R) * ∏ i : Fin (m + 4), M (σ i) i := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro σ _ hnotS
    rw [hsupp σ hnotS, mul_zero]
  have hM_adj : ∀ a b : Fin (m + 4), (triPlusIso m).Adj a b → M a b = -1 := fun a b hab ↦ by
    simp [M, SimpleGraph.adjMatrix_apply, hab.ne, hab]
  have hadj01 : (triPlusIso m).Adj (v0 m) (v1 m) :=
    ⟨h01, by rw [v0_val]; omega, by rw [v1_val]; omega⟩
  have hadj02 : (triPlusIso m).Adj (v0 m) (v2 m) :=
    ⟨h02, by rw [v0_val]; omega, by rw [v2_val]; omega⟩
  have hadj12 : (triPlusIso m).Adj (v1 m) (v2 m) :=
    ⟨h12, by rw [v1_val]; omega, by rw [v2_val]; omega⟩
  have hprod1 : (∏ i : Fin (m + 4), M ((1 : Equiv.Perm (Fin (m + 4))) i) i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [M, SimpleGraph.adjMatrix_apply]
  have hprod_swap : ∀ a b : Fin (m + 4), (triPlusIso m).Adj a b →
      (∏ i : Fin (m + 4), M (Equiv.swap a b i) i) = 1 := fun a b hab ↦ by
    have hsplit : (∏ i : Fin (m + 4), M (Equiv.swap a b i) i) =
        ∏ i ∈ ({a, b} : Finset (Fin (m + 4))), M (Equiv.swap a b i) i := by
      rw [← Finset.prod_subset (Finset.subset_univ ({a, b} : Finset (Fin (m + 4))))]
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
      simp [M, SimpleGraph.adjMatrix_apply]
    rw [hsplit, Finset.prod_pair hab.ne, Equiv.swap_apply_left, Equiv.swap_apply_right,
      hM_adj b a hab.symm, hM_adj a b hab]
    ring
  have hprod_c : (∏ i : Fin (m + 4), M (c i) i) = -1 := by
    have hsplit : (∏ i : Fin (m + 4), M (c i) i) =
        ∏ i ∈ ({v0 m, v1 m, v2 m} : Finset (Fin (m + 4))), M (c i) i := by
      rw [← Finset.prod_subset (Finset.subset_univ ({v0 m, v1 m, v2 m} : Finset (Fin (m + 4))))]
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hge : 3 ≤ i.val := by simp only [Fin.ext_iff, v0_val, v1_val, v2_val] at hi; omega
      rw [hc_fix i hge]
      simp [M, SimpleGraph.adjMatrix_apply]
    rw [hsplit, Finset.prod_insert (by simp [h01, h02]), Finset.prod_pair h12,
      hc_vals.1, hc_vals.2.1, hc_vals.2.2,
      hM_adj _ _ hadj01.symm, hM_adj _ _ hadj12.symm, hM_adj _ _ hadj02]
    ring
  have hprod_ci : (∏ i : Fin (m + 4), M (c⁻¹ i) i) = -1 := by
    have hsplit : (∏ i : Fin (m + 4), M (c⁻¹ i) i) =
        ∏ i ∈ ({v0 m, v1 m, v2 m} : Finset (Fin (m + 4))), M (c⁻¹ i) i := by
      rw [← Finset.prod_subset (Finset.subset_univ ({v0 m, v1 m, v2 m} : Finset (Fin (m + 4))))]
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hge : 3 ≤ i.val := by simp only [Fin.ext_iff, v0_val, v1_val, v2_val] at hi; omega
      rw [hci_fix i hge]
      simp [M, SimpleGraph.adjMatrix_apply]
    rw [hsplit, Finset.prod_insert (by simp [h01, h02]), Finset.prod_pair h12,
      hci_vals.1, hci_vals.2.1, hci_vals.2.2,
      hM_adj _ _ hadj02.symm, hM_adj _ _ hadj01, hM_adj _ _ hadj12]
    ring
  have hneq : ∀ x y : Equiv.Perm (Fin (m + 4)),
      (∃ i : Fin (m + 4), x i ≠ y i) → x ≠ y := fun x y ⟨i, hi⟩ h ↦ hi (h ▸ rfl)
  have h1_s01 : (1 : Equiv.Perm (Fin (m + 4))) ≠ Equiv.swap (v0 m) (v1 m) :=
    hneq _ _ ⟨v0 m, by simp [h01]⟩
  have h1_s02 : (1 : Equiv.Perm (Fin (m + 4))) ≠ Equiv.swap (v0 m) (v2 m) :=
    hneq _ _ ⟨v0 m, by simp [h02]⟩
  have h1_s12 : (1 : Equiv.Perm (Fin (m + 4))) ≠ Equiv.swap (v1 m) (v2 m) :=
    hneq _ _ ⟨v1 m, by simp [h12]⟩
  have h1_c : (1 : Equiv.Perm (Fin (m + 4))) ≠ c :=
    hneq _ _ ⟨v0 m, by simp [hc_vals.1, h01]⟩
  have h1_ci : (1 : Equiv.Perm (Fin (m + 4))) ≠ c⁻¹ :=
    hneq _ _ ⟨v0 m, by simp [hci_vals.1, h02]⟩
  have hs01_s02 : Equiv.swap (v0 m) (v1 m) ≠ Equiv.swap (v0 m) (v2 m) :=
    hneq _ _ ⟨v0 m, by simp [h12]⟩
  have hs01_s12 : Equiv.swap (v0 m) (v1 m) ≠ Equiv.swap (v1 m) (v2 m) :=
    hneq _ _ ⟨v0 m, by simp [Equiv.swap_apply_of_ne_of_ne h01 h02, h01.symm]⟩
  have hs01_c : Equiv.swap (v0 m) (v1 m) ≠ c :=
    hneq _ _ ⟨v1 m, by simp [hc_vals.2.1, h02]⟩
  have hs01_ci : Equiv.swap (v0 m) (v1 m) ≠ c⁻¹ :=
    hneq _ _ ⟨v0 m, by simp [hci_vals.1, h12]⟩
  have hs02_s12 : Equiv.swap (v0 m) (v2 m) ≠ Equiv.swap (v1 m) (v2 m) :=
    hneq _ _ ⟨v0 m, by simp [Equiv.swap_apply_of_ne_of_ne h01 h02, h02.symm]⟩
  have hs02_c : Equiv.swap (v0 m) (v2 m) ≠ c :=
    hneq _ _ ⟨v0 m, by simp [hc_vals.1, h12.symm]⟩
  have hs02_ci : Equiv.swap (v0 m) (v2 m) ≠ c⁻¹ :=
    hneq _ _ ⟨v1 m, by simp [Equiv.swap_apply_of_ne_of_ne h01.symm h12, hci_vals.2.1, h01.symm]⟩
  have hs12_c : Equiv.swap (v1 m) (v2 m) ≠ c :=
    hneq _ _ ⟨v0 m, by simp [Equiv.swap_apply_of_ne_of_ne h01 h02, hc_vals.1, h01]⟩
  have hs12_ci : Equiv.swap (v1 m) (v2 m) ≠ c⁻¹ :=
    hneq _ _ ⟨v0 m, by simp [Equiv.swap_apply_of_ne_of_ne h01 h02, hci_vals.1, h02]⟩
  have hc_ci : c ≠ c⁻¹ :=
    hneq _ _ ⟨v0 m, by simp [hc_vals.1, hci_vals.1, h12]⟩
  rw [hsum]
  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    h1_s01, h1_s02, h1_s12, h1_c, h1_ci, hs01_s02, hs01_s12, hs01_c, hs01_ci,
    hs02_s12, hs02_c, hs02_ci, hs12_c, hs12_ci, hc_ci, or_self, not_false_eq_true]
  rw [hprod1, hprod_swap _ _ hadj01, hprod_swap _ _ hadj02, hprod_swap _ _ hadj12,
    hprod_c, hprod_ci,
    hookChar_swap_eq m k (v0 m) (v2 m) h02,
    hookChar_swap_eq m k (v1 m) (v2 m) h12,
    Nat.Partition.hookChar_inv]
  ring

private lemma star_tri_eval_one_diff (m k : ℕ) (R : Type*) [CommRing R]
    [DecidableRel (starPlusIso m).Adj] [DecidableRel (triPlusIso m).Adj] :
    (graphHookPoly .adj k (triPlusIso m) R).eval 1 -
        (graphHookPoly .adj k (starPlusIso m) R).eval 1 =
      -2 * (Nat.Partition.hookChar (m + 4) k
        (Equiv.swap (v0 m) (v1 m) * Equiv.swap (v1 m) (v2 m)) : R) := by
  rw [tri_eval_one, star_eval_one]
  ring

private lemma hookChar_three_two_cycle :
    Nat.Partition.hookChar 3 2
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = -1 := by
  let c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hnc : ¬ IsConj c3 (1 : Equiv.Perm (Fin 3)) := fun h ↦ by
    have h1 : c3 = 1 := isConj_one_right.mp h.symm
    have h0 : c3 0 = 0 := by rw [h1]; rfl
    have : c3 0 = 1 := by decide
    exact absurd (this.symm.trans h0) (by decide)
  have horth := TauCeti.sum_spechtChar_mul_spechtChar c3 1
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnc)] at horth
  have hpart : (Finset.univ : Finset (Nat.Partition 3)) =
      {PaperLib.Nat.Partition.hookPartition 3 0, PaperLib.Nat.Partition.hookPartition 3 1,
        PaperLib.Nat.Partition.hookPartition 3 2} := by
    ext μ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsum := μ.parts_sum
    have hpos : ∀ x ∈ μ.parts, 0 < x := fun x hx ↦ μ.parts_pos hx
    have hcard : μ.parts.card ≤ 3 := by
      calc
        μ.parts.card = (μ.parts.map fun _ ↦ 1).sum := by simp
        _ ≤ μ.parts.sum := Multiset.sum_map_le_sum (fun _ ↦ 1) (fun x hx ↦ hpos x hx)
        _ = 3 := hsum
    have hcard_pos : 1 ≤ μ.parts.card := by
      by_contra h0
      have he : μ.parts = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [he] at hsum
      simp at hsum
    rcases (by omega : μ.parts.card = 1 ∨ μ.parts.card = 2 ∨ μ.parts.card = 3) with
      h1 | h2 | h3
    · left
      rcases Multiset.card_eq_one.mp h1 with ⟨a, ha⟩
      have ha3 : a = 3 := by rw [ha] at hsum; simpa using hsum
      ext1; rw [ha, ha3, PaperLib.Nat.Partition.hookPartition_parts (by decide)]; rfl
    · right; left
      rcases Multiset.card_eq_two.mp h2 with ⟨a, b, hab⟩
      have ha1 : 1 ≤ a := hpos a (by rw [hab]; simp)
      have hb1 : 1 ≤ b := hpos b (by rw [hab]; simp)
      have hadd : a + b = 3 := by rw [hab] at hsum; simpa using hsum
      ext1; rw [hab, PaperLib.Nat.Partition.hookPartition_parts (by decide)]
      rcases (by omega : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Multiset.pair_comm 1 2
    · right; right
      rcases Multiset.card_eq_three.mp h3 with ⟨a, b, c, habc⟩
      have ha1 : 1 ≤ a := hpos a (by rw [habc]; simp)
      have hb1 : 1 ≤ b := hpos b (by rw [habc]; simp)
      have hc1 : 1 ≤ c := hpos c (by rw [habc]; simp)
      have hadd : a + b + c = 3 := by rw [habc] at hsum; simpa [add_assoc] using hsum
      have : a = 1 ∧ b = 1 ∧ c = 1 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩
      ext1; rw [habc, PaperLib.Nat.Partition.hookPartition_parts (by decide)]; rfl
  have h01 : PaperLib.Nat.Partition.hookPartition 3 0 ≠
      PaperLib.Nat.Partition.hookPartition 3 1 := fun h ↦ by
    have := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h
    simp [PaperLib.Nat.Partition.hookPartition_parts] at this
  have h02 : PaperLib.Nat.Partition.hookPartition 3 0 ≠
      PaperLib.Nat.Partition.hookPartition 3 2 := fun h ↦ by
    have := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h
    simp [PaperLib.Nat.Partition.hookPartition_parts] at this
  have h12 : PaperLib.Nat.Partition.hookPartition 3 1 ≠
      PaperLib.Nat.Partition.hookPartition 3 2 := fun h ↦ by
    have := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h
    simp [PaperLib.Nat.Partition.hookPartition_parts] at this
  rw [hpart] at horth
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    h01, h02, h12, or_self, not_false_eq_true] at horth
  have hp0 : ∀ σ : Equiv.Perm (Fin 3),
      TauCeti.spechtChar (PaperLib.Nat.Partition.hookPartition 3 0) σ =
        Nat.Partition.hookChar 3 3 σ := fun σ ↦ by
    rw [Nat.Partition.hookChar_of_pos (by decide) (by decide)]
  have hp1 : ∀ σ : Equiv.Perm (Fin 3),
      TauCeti.spechtChar (PaperLib.Nat.Partition.hookPartition 3 1) σ =
        Nat.Partition.hookChar 3 2 σ := fun σ ↦ by
    rw [Nat.Partition.hookChar_of_pos (by decide) (by decide)]
  have hp2 : ∀ σ : Equiv.Perm (Fin 3),
      TauCeti.spechtChar (PaperLib.Nat.Partition.hookPartition 3 2) σ =
        Nat.Partition.hookChar 3 1 σ := fun σ ↦ by
    rw [Nat.Partition.hookChar_of_pos (by decide) (by decide)]
  rw [hp0, hp0, hp1, hp1, hp2, hp2] at horth
  have h33 : Nat.Partition.hookChar 3 3 c3 = 1 := Nat.Partition.hookChar_self 3 c3
  have h33_1 : Nat.Partition.hookChar 3 3 1 = 1 := Nat.Partition.hookChar_self 3 1
  have h32_1 : Nat.Partition.hookChar 3 2 1 = 2 := Nat.Partition.hookChar_three_two_one
  have h31 : Nat.Partition.hookChar 3 1 c3 = 1 := by
    rw [Nat.Partition.hookChar_one_arg (by decide)]
    simp [c3, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  have h31_1 : Nat.Partition.hookChar 3 1 1 = 1 := by
    rw [Nat.Partition.hookChar_one_arg (by decide)]
    simp
  rw [h33, h33_1, h32_1, h31, h31_1] at horth
  linarith

private lemma hookChar_four_cycle_branch {k : ℕ} (hk1 : 1 ≤ k) :
    Nat.Partition.hookChar 4 k
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2) =
      Nat.Partition.hookChar 3 k
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) +
      Nat.Partition.hookChar 3 (k - 1)
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) := by
  let e : Fin 3 ≃ {x : Fin 4 // x ≠ 3} :=
    { toFun := fun j ↦ ⟨j.castSucc, Fin.castSucc_ne_last j⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x.val, by
        have : x.val ≠ 3 := fun h ↦ hx (Fin.ext h)
        omega⟩
      left_inv := fun j ↦ Fin.ext rfl
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Fin.ext rfl) }
  exact Nat.Partition.hookChar_one_rimHook hk1 (i := (3 : Fin 4)) (by decide) e
    (σ' := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)
    (fun j ↦ by fin_cases j <;> dsimp [e] <;> decide)

private lemma hookChar_five_cycle_branch {k : ℕ} (hk1 : 1 ≤ k) :
    Nat.Partition.hookChar 5 k
        (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2) =
      Nat.Partition.hookChar 4 k
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2) +
      Nat.Partition.hookChar 4 (k - 1)
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2) := by
  let e : Fin 4 ≃ {x : Fin 5 // x ≠ 4} :=
    { toFun := fun j ↦ ⟨j.castSucc, Fin.castSucc_ne_last j⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x.val, by
        have : x.val ≠ 4 := fun h ↦ hx (Fin.ext h)
        omega⟩
      left_inv := fun j ↦ Fin.ext rfl
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Fin.ext rfl) }
  exact Nat.Partition.hookChar_one_rimHook hk1 (i := (4 : Fin 5)) (by decide) e
    (σ' := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2)
    (fun j ↦ by fin_cases j <;> dsimp [e] <;> decide)

/-- Counterexample on `Fin 4` (`n = 4`, `m = 3 ≠ 4`) refuting the unguarded `m ≠ n` edge
reconstruction claim: `K_{1,3}` and `K_3 ⊔ K_1` have identical edge-deleted and horizontal/vertical
2-rim-hook decks for every `k`, yet distinct characteristic (`k = 1`) and permanental (`k = 4`)
polynomials over `ℂ`. -/
theorem theorem_4_counterexample_fin4 :
    ∃ (G₁ G₂ : SimpleGraph (Fin 4)),
      let _ : DecidableRel G₁.Adj := Classical.decRel _
      let _ : DecidableRel G₂.Adj := Classical.decRel _
      G₁.edgeFinset.card = 3 ∧ G₂.edgeFinset.card = 3 ∧
      G₁.edgeFinset.card ≠ Fintype.card (Fin 4) ∧
      (∀ k : ℕ, graphEdgePolyDeck k G₁ ℂ = graphEdgePolyDeck k G₂ ℂ) ∧
      (∀ k : ℕ, graphHorizRimDeck k G₁ ℂ = graphHorizRimDeck k G₂ ℂ) ∧
      (∀ k : ℕ, graphVertRimDeck k G₁ ℂ = graphVertRimDeck k G₂ ℂ) ∧
      graphHookPoly .adj 1 G₁ ℂ ≠ graphHookPoly .adj 1 G₂ ℂ ∧
      graphHookPoly .adj 4 G₁ ℂ ≠ graphHookPoly .adj 4 G₂ ℂ := by
  refine ⟨starPlusIso 0, triPlusIso 0, ?_⟩
  let _ : DecidableRel (starPlusIso 0).Adj := Classical.decRel _
  let _ : DecidableRel (triPlusIso 0).Adj := Classical.decRel _
  refine ⟨starPlusIso_edgeCard 0, triPlusIso_edgeCard 0, by rw [starPlusIso_edgeCard]; decide,
    fun k ↦ star_tri_edgeDeck_eq 0 k ℂ,
    fun k ↦ (star_tri_rimDecks_eq 0 k ℂ).1,
    fun k ↦ (star_tri_rimDecks_eq 0 k ℂ).2, ?_, ?_⟩
  · intro heq
    have hdiff := star_tri_eval_one_diff 0 1 ℂ
    rw [heq, sub_self] at hdiff
    have hc : Nat.Partition.hookChar 4 1
        (Equiv.swap (v0 0) (v1 0) * Equiv.swap (v1 0) (v2 0)) = 1 := by
      rw [Nat.Partition.hookChar_one_arg (by decide)]
      simp [v0, v1, v2, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
    rw [hc] at hdiff
    norm_num at hdiff
  · intro heq
    have hdiff := star_tri_eval_one_diff 0 4 ℂ
    rw [heq, sub_self] at hdiff
    rw [Nat.Partition.hookChar_self] at hdiff
    norm_num at hdiff

/-- Counterexample on `Fin 4` (`n = 4`, `m = 3 ≠ 4`) refuting the unguarded `m ≠ n` permanental
polynomial edge-reconstruction claim (`k = 4`). -/
theorem corollary_3_1_counterexample :
    ∃ (G₁ G₂ : SimpleGraph (Fin 4)),
      let _ : DecidableRel G₁.Adj := Classical.decRel _
      let _ : DecidableRel G₂.Adj := Classical.decRel _
      G₁.edgeFinset.card ≠ Fintype.card (Fin 4) ∧
      graphEdgePolyDeck (Fintype.card (Fin 4)) G₁ ℂ =
        graphEdgePolyDeck (Fintype.card (Fin 4)) G₂ ℂ ∧
      graphHorizRimDeck (Fintype.card (Fin 4)) G₁ ℂ =
        graphHorizRimDeck (Fintype.card (Fin 4)) G₂ ℂ ∧
      graphHookPoly .adj (Fintype.card (Fin 4)) G₁ ℂ ≠
        graphHookPoly .adj (Fintype.card (Fin 4)) G₂ ℂ := by
  rcases theorem_4_counterexample_fin4 with
    ⟨G₁, G₂, _, _, hne, hEdge, hHoriz, _, _, h4⟩
  exact ⟨G₁, G₂, hne, hEdge 4, hHoriz 4, h4⟩

/-- Counterexample on `Fin 4` (`n = 4`, `m = 3 ≠ 4`) refuting the unguarded `m ≠ n` characteristic
polynomial edge-reconstruction claim (`k = 1`). -/
theorem corollary_3_2_counterexample :
    ∃ (G₁ G₂ : SimpleGraph (Fin 4)),
      let _ : DecidableRel G₁.Adj := Classical.decRel _
      let _ : DecidableRel G₂.Adj := Classical.decRel _
      G₁.edgeFinset.card ≠ Fintype.card (Fin 4) ∧
      graphEdgePolyDeck 1 G₁ ℂ = graphEdgePolyDeck 1 G₂ ℂ ∧
      graphVertRimDeck 1 G₁ ℂ = graphVertRimDeck 1 G₂ ℂ ∧
      graphHookPoly .adj 1 G₁ ℂ ≠ graphHookPoly .adj 1 G₂ ℂ := by
  rcases theorem_4_counterexample_fin4 with
    ⟨G₁, G₂, _, _, hne, hEdge, _, hVert, h1, _⟩
  exact ⟨G₁, G₂, hne, hEdge 1, hVert 1, h1⟩

/-- Counterexample on `Fin 5` (`n = 5`, `m = 3 ≠ 5`) refuting the unguarded `m ≠ n` edge
reconstruction claim for both extreme and intermediate hook parameters: `K_{1,3} ⊔ K_1` and
`K_3 ⊔ 2 K_1` have identical decks for all `k`, yet distinct `k`-th adjacency hook immanantal
polynomials over `ℂ` for every `k ∈ {1, 2, 4, 5}`. -/
theorem theorem_4_counterexample_fin5 :
    ∃ (G₁ G₂ : SimpleGraph (Fin 5)),
      let _ : DecidableRel G₁.Adj := Classical.decRel _
      let _ : DecidableRel G₂.Adj := Classical.decRel _
      G₁.edgeFinset.card = 3 ∧ G₂.edgeFinset.card = 3 ∧
      G₁.edgeFinset.card ≠ Fintype.card (Fin 5) ∧
      (∀ k : ℕ, graphEdgePolyDeck k G₁ ℂ = graphEdgePolyDeck k G₂ ℂ) ∧
      (∀ k : ℕ, graphHorizRimDeck k G₁ ℂ = graphHorizRimDeck k G₂ ℂ) ∧
      (∀ k : ℕ, graphVertRimDeck k G₁ ℂ = graphVertRimDeck k G₂ ℂ) ∧
      ∀ k ∈ ({1, 2, 4, 5} : Finset ℕ),
        graphHookPoly .adj k G₁ ℂ ≠ graphHookPoly .adj k G₂ ℂ := by
  refine ⟨starPlusIso 1, triPlusIso 1, ?_⟩
  let _ : DecidableRel (starPlusIso 1).Adj := Classical.decRel _
  let _ : DecidableRel (triPlusIso 1).Adj := Classical.decRel _
  refine ⟨starPlusIso_edgeCard 1, triPlusIso_edgeCard 1, by rw [starPlusIso_edgeCard]; decide,
    fun k ↦ star_tri_edgeDeck_eq 1 k ℂ,
    fun k ↦ (star_tri_rimDecks_eq 1 k ℂ).1,
    fun k ↦ (star_tri_rimDecks_eq 1 k ℂ).2, ?_⟩
  intro k hk heq
  have hdiff := star_tri_eval_one_diff 1 k ℂ
  rw [heq, sub_self] at hdiff
  have hc3_1 : Nat.Partition.hookChar 3 1
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = 1 := by
    rw [Nat.Partition.hookChar_one_arg (by decide)]
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  have hc4_1 : Nat.Partition.hookChar 4 1
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2) = 1 := by
    rw [Nat.Partition.hookChar_one_arg (by decide)]
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
  have hc5_eq : Nat.Partition.hookChar 5 k
      (Equiv.swap (v0 1) (v1 1) * Equiv.swap (v1 1) (v2 1)) = 1 := by
    change Nat.Partition.hookChar 5 k
      (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2) = 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · rw [Nat.Partition.hookChar_one_arg (by decide)]
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
    · rw [hookChar_five_cycle_branch (by decide), hookChar_four_cycle_branch (by decide),
        hookChar_three_two_cycle, hc3_1, hc4_1]
      norm_num
    · rw [hookChar_five_cycle_branch (by decide), Nat.Partition.hookChar_self 4,
        hookChar_four_cycle_branch (by decide), Nat.Partition.hookChar_self 3,
        hookChar_three_two_cycle]
      norm_num
    · exact Nat.Partition.hookChar_self 5 _
  rw [hc5_eq] at hdiff
  norm_num at hdiff

private lemma hookChar_six_cycle_branch {k : ℕ} (hk1 : 1 ≤ k) :
    Nat.Partition.hookChar 6 k
        (Equiv.swap (0 : Fin 6) 1 * Equiv.swap (1 : Fin 6) 2) =
      Nat.Partition.hookChar 5 k
        (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2) +
      Nat.Partition.hookChar 5 (k - 1)
        (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2) := by
  let e : Fin 5 ≃ {x : Fin 6 // x ≠ 5} :=
    { toFun := fun j ↦ ⟨j.castSucc, Fin.castSucc_ne_last j⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x.val, by
        have : x.val ≠ 5 := fun h ↦ hx (Fin.ext h)
        omega⟩
      left_inv := fun j ↦ Fin.ext rfl
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Fin.ext rfl) }
  exact Nat.Partition.hookChar_one_rimHook hk1 (i := (5 : Fin 6)) (by decide) e
    (σ' := Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2)
    (fun j ↦ by fin_cases j <;> dsimp [e] <;> decide)

/-- Counterexample on `Fin 6` (`n = 6`, `m = 3 ≠ 6`) refuting the unguarded `m ≠ n` edge
reconstruction claim for every `1 ≤ k ≤ 6` (including `k = 3`): `K_{1,3} ⊔ 2 K_1` and
`K_3 ⊔ 3 K_1` have identical decks for all `k`, yet distinct `k`-th adjacency hook immanantal
polynomials over `ℂ` for all `1 ≤ k ≤ 6`. -/
theorem theorem_4_counterexample_fin6 :
    ∃ (G₁ G₂ : SimpleGraph (Fin 6)),
      let _ : DecidableRel G₁.Adj := Classical.decRel _
      let _ : DecidableRel G₂.Adj := Classical.decRel _
      G₁.edgeFinset.card = 3 ∧ G₂.edgeFinset.card = 3 ∧
      G₁.edgeFinset.card ≠ Fintype.card (Fin 6) ∧
      (∀ k : ℕ, graphEdgePolyDeck k G₁ ℂ = graphEdgePolyDeck k G₂ ℂ) ∧
      (∀ k : ℕ, graphHorizRimDeck k G₁ ℂ = graphHorizRimDeck k G₂ ℂ) ∧
      (∀ k : ℕ, graphVertRimDeck k G₁ ℂ = graphVertRimDeck k G₂ ℂ) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
        graphHookPoly .adj k G₁ ℂ ≠ graphHookPoly .adj k G₂ ℂ := by
  refine ⟨starPlusIso 2, triPlusIso 2, ?_⟩
  let _ : DecidableRel (starPlusIso 2).Adj := Classical.decRel _
  let _ : DecidableRel (triPlusIso 2).Adj := Classical.decRel _
  refine ⟨starPlusIso_edgeCard 2, triPlusIso_edgeCard 2, by rw [starPlusIso_edgeCard]; decide,
    fun k ↦ star_tri_edgeDeck_eq 2 k ℂ,
    fun k ↦ (star_tri_rimDecks_eq 2 k ℂ).1,
    fun k ↦ (star_tri_rimDecks_eq 2 k ℂ).2, ?_⟩
  intro k hk1 hk6 heq
  have hdiff := star_tri_eval_one_diff 2 k ℂ
  rw [heq, sub_self] at hdiff
  have hc3_1 : Nat.Partition.hookChar 3 1
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = 1 := by
    rw [Nat.Partition.hookChar_one_arg (by decide)]
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  have hc4_1 : Nat.Partition.hookChar 4 1
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2) = 1 := by
    rw [Nat.Partition.hookChar_one_arg (by decide)]
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
  have hc5_1 : Nat.Partition.hookChar 5 1
      (Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2) = 1 := by
    rw [Nat.Partition.hookChar_one_arg (by decide)]
    simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
  have hc6_ne : Nat.Partition.hookChar 6 k
      (Equiv.swap (v0 2) (v1 2) * Equiv.swap (v1 2) (v2 2)) ≠ 0 := by
    change Nat.Partition.hookChar 6 k
      (Equiv.swap (0 : Fin 6) 1 * Equiv.swap (1 : Fin 6) 2) ≠ 0
    obtain rfl | rfl | rfl | rfl | rfl | rfl :
        k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    · rw [Nat.Partition.hookChar_one_arg (by decide)]
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 2)]
    · rw [hookChar_six_cycle_branch (by decide), hookChar_five_cycle_branch (by decide),
        hookChar_four_cycle_branch (by decide), hookChar_three_two_cycle, hc3_1, hc4_1, hc5_1]
      decide
    · rw [hookChar_six_cycle_branch (by decide), hookChar_five_cycle_branch (by decide),
        hookChar_five_cycle_branch (by decide), hookChar_four_cycle_branch (by decide),
        hookChar_four_cycle_branch (by decide), hookChar_three_two_cycle,
        Nat.Partition.hookChar_self 3, hc3_1, hc4_1]
      decide
    · rw [hookChar_six_cycle_branch (by decide), hookChar_five_cycle_branch (by decide),
        hookChar_five_cycle_branch (by decide), Nat.Partition.hookChar_self 4,
        hookChar_four_cycle_branch (by decide), hookChar_four_cycle_branch (by decide),
        hookChar_three_two_cycle, Nat.Partition.hookChar_self 3, hc3_1]
      decide
    · rw [hookChar_six_cycle_branch (by decide), Nat.Partition.hookChar_self 5,
        hookChar_five_cycle_branch (by decide), Nat.Partition.hookChar_self 4,
        hookChar_four_cycle_branch (by decide), Nat.Partition.hookChar_self 3,
        hookChar_three_two_cycle]
      decide
    · rw [Nat.Partition.hookChar_self 6]
      decide
  have hzero : (-2 : ℂ) * (Nat.Partition.hookChar 6 k
      (Equiv.swap (v0 2) (v1 2) * Equiv.swap (v1 2) (v2 2)) : ℂ) = 0 := hdiff.symm
  rcases mul_eq_zero.mp hzero with h2 | hc
  · norm_num at h2
  · exact hc6_ne (Int.cast_eq_zero.mp hc)

end Counterexamples

end

end Papers.arxiv_2507_14607
