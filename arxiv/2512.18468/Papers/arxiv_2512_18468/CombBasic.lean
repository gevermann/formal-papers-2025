module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Berend, Michael D. Boshernitzan, "A
   cop-robber game on metric graphs", arXiv:2512.18468, https://arxiv.org/abs/2512.18468v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel Berend and Michael D. Boshernitzan,
"A cop-robber game on metric graphs", arXiv:2512.18468 (v1), https://arxiv.org/abs/2512.18468v1.
Original paper copyright (c) 2025 Daniel Berend and Michael D. Boshernitzan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2512_18468/README.md.
-/

public import Papers.arxiv_2512_18468.Stars

/-!
# Comb (Centipede) Metric Graphs, Local Star Projections, and Endpoint Coordinates

This module develops the comb (centipede) metric graph $B_k$ and the $1$-Lipschitz local star and
endpoint coordinate maps on the unit comb graph $B_k(\mathbf{1})$ from Daniel Berend and
Michael D. Boshernitzan (`arXiv:2512.18468v1`, Sections 2 and 5):

1. **Comb metric graph $B_k$ and unit comb $B_k(\mathbf{1})$**: `combGraph` with $k$ backbone
   vertices `(false, j)`, $k$ leaf vertices `(true, j)`, $k - 1$ backbone path edges `.inl i`, and
   $k$ pendant leaf edges `.inr j`; connectedness (`1 ≤ k`), compactness, finite metric tree
   property (`1 ≤ k`), leaf degrees, `Fact` bridges, and uniform unit-length specialization
   `combUnitGraph`.
2. **Local $3$-star embedding, retraction, and global $1$-Lipschitz coordinates**: `combStarIncl`
   and `combStarProj` embedding and retracting onto the unit $3$-star $S_3(\mathbf{1})$ around
   each interior backbone vertex `i` (`1 ≤ i`, `i + 1 < k`) with injectivity on the strict open
   radius-$1$ ball, together with the global $1$-Lipschitz initial and terminal coordinates
   `combInitCoord` and `combFinalCoord` and their level-set characterizations.

## Main declarations

- `combGraph`, `combGraph_def`, `isPreconnected_combGraph`, `isConnected_combGraph`,
  `isCompactGraph_combGraph`, `isMetricTree_combGraph`, `isLeaf_combGraph_true`,
  `instFactIsPreconnectedCombGraph`, `instFactIsCompactGraphCombGraph`: general comb metric graph
  and structural properties.
- `combUnitGraph`, `combUnitGraph_def`, `isConnected_combUnitGraph`, `isMetricTree_combUnitGraph`,
  `isLeaf_combUnitGraph_true`, `instFactIsPreconnectedCombUnitGraph`,
  `instFactIsCompactGraphCombUnitGraph`: unit comb graph and structural specializations.
- `combStarIncl`, `combStarProj`, `dist_combStarIncl_le`, `dist_combStarProj_le`,
  `lipschitzWith_one_combStarProj`, `combStarProj_combStarIncl`,
  `eq_combStarIncl_of_combStarProj_eq`, `eq_edgeMap_leaf_of_starArmCoord_zero`: $1$-Lipschitz
  unit $3$-star inclusion, retraction, and inverse characterizations.
- `combInitCoord`, `lipschitzWith_one_combInitCoord`, `combInitCoord_mem_Icc`,
  `eq_edgeMap_init_of_combInitCoord_lt_one`, `combFinalCoord`, `lipschitzWith_one_combFinalCoord`,
  `combFinalCoord_le_one`, `eq_edgeMap_last_of_combFinalCoord_pos`: $1$-Lipschitz endpoint
  coordinates on `combUnitGraph`.

## Source correspondence

- `arXiv:2512.18468v1`, Section 2 (`fig:comb`):
  `combGraph`, `combUnitGraph`.
- `arXiv:2512.18468v1`, Section 5 (`fig:comb-labeled`, proof of
  `\label{complex-graph-with-small-critical-speed}`):
  `combStarIncl`, `combStarProj`, `combInitCoord`, `combFinalCoord`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_18468

open MetricGraph
open scoped Papers.arxiv_2512_18468

/-! ### 1. Comb (Centipede) Metric Graph $B_k$ -/

section CombGraph

/-- The comb (centipede) metric graph $B_k$ with backbone vertices `(false, j)` and leaf vertices
`(true, j)` for `j : Fin k`, backbone edges `.inl i` connecting `(false, i)` to `(false, i + 1)`
of length `ℓPath i > 0`, and leaf edges `.inr j` connecting `(false, j)` to `(true, j)` of length
`ℓLeaf j > 0`. -/
def combGraph (k : ℕ) (ℓPath : Fin (k - 1) → ℝ) (hℓPath : ∀ i, 0 < ℓPath i)
    (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) :
    MetricGraph (Bool × Fin k) (Fin (k - 1) ⊕ Fin k) Empty :=
  ofEdgeLen
    (fun | .inl i => (false, ⟨i.1, by omega⟩) | .inr j => (false, j))
    (fun | .inl i => (false, ⟨i.1 + 1, by omega⟩) | .inr j => (true, j))
    (Sum.elim ℓPath ℓLeaf) (fun | .inl i => hℓPath i | .inr j => hℓLeaf j) Empty.elim

/-- Definitional unfolding of `combGraph` in terms of `MetricGraph.ofEdgeLen`. -/
lemma combGraph_def (k : ℕ) (ℓPath : Fin (k - 1) → ℝ) (hℓPath : ∀ i, 0 < ℓPath i)
    (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) :
    combGraph k ℓPath hℓPath ℓLeaf hℓLeaf =
      ofEdgeLen
        (fun | .inl i => (false, ⟨i.1, by omega⟩) | .inr j => (false, j))
        (fun | .inl i => (false, ⟨i.1 + 1, by omega⟩) | .inr j => (true, j))
        (Sum.elim ℓPath ℓLeaf) (fun | .inl i => hℓPath i | .inr j => hℓLeaf j) Empty.elim := rfl
/-- Source vertex `(false, i)` of backbone edge `.inl i` in `combGraph`. -/
@[simp, grind =] lemma combGraph_src_inl (k : ℕ) (ℓPath : Fin (k - 1) → ℝ)
    (hℓPath : ∀ i, 0 < ℓPath i) (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j)
    (i : Fin (k - 1)) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).src (.inl i) = (false, ⟨i.1, by omega⟩) := rfl
/-- Source vertex `(false, j)` of pendant leaf edge `.inr j` in `combGraph`. -/
@[simp, grind =] lemma combGraph_src_inr (k : ℕ) (ℓPath : Fin (k - 1) → ℝ)
    (hℓPath : ∀ i, 0 < ℓPath i) (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) (j : Fin k) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).src (.inr j) = (false, j) := rfl
/-- Target vertex `(false, i + 1)` of backbone edge `.inl i` in `combGraph`. -/
@[simp, grind =] lemma combGraph_tgt_inl (k : ℕ) (ℓPath : Fin (k - 1) → ℝ)
    (hℓPath : ∀ i, 0 < ℓPath i) (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j)
    (i : Fin (k - 1)) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).tgt (.inl i) = (false, ⟨i.1 + 1, by omega⟩) := rfl
/-- Target vertex `(true, j)` of pendant leaf edge `.inr j` in `combGraph`. -/
@[simp, grind =] lemma combGraph_tgt_inr (k : ℕ) (ℓPath : Fin (k - 1) → ℝ)
    (hℓPath : ∀ i, 0 < ℓPath i) (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) (j : Fin k) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).tgt (.inr j) = (true, j) := rfl
/-- Length `ℓPath i` of backbone edge `.inl i` in `combGraph`. -/
@[simp, grind =] lemma combGraph_edgeLen_inl (k : ℕ) (ℓPath : Fin (k - 1) → ℝ)
    (hℓPath : ∀ i, 0 < ℓPath i) (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j)
    (i : Fin (k - 1)) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).edgeLen (.inl i) = ℓPath i := rfl
/-- Length `ℓLeaf j` of pendant leaf edge `.inr j` in `combGraph`. -/
@[simp, grind =] lemma combGraph_edgeLen_inr (k : ℕ) (ℓPath : Fin (k - 1) → ℝ)
    (hℓPath : ∀ i, 0 < ℓPath i) (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) (j : Fin k) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).edgeLen (.inr j) = ℓLeaf j := rfl

/-- Every comb metric graph `combGraph k ℓPath hℓPath ℓLeaf hℓLeaf` is walk-preconnected. -/
theorem isPreconnected_combGraph (k : ℕ) (ℓPath : Fin (k - 1) → ℝ) (hℓPath : ∀ i, 0 < ℓPath i)
    (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).IsPreconnected := by
  intro u v
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Fin.elim0 u.2
  · let G := combGraph k ℓPath hℓPath ℓLeaf hℓLeaf
    have walkBackbone : ∀ n : ℕ, (hn : n < k) →
        Nonempty (G.Walk (false, ⟨n, hn⟩) (false, ⟨0, hk⟩)) := fun n ↦ by
      induction n with
      | zero => exact fun _ ↦ ⟨.nil _⟩
      | succ m ih =>
        intro hm
        obtain ⟨p⟩ := ih (by omega)
        exact ⟨.consBwd (.inl ⟨m, by omega⟩) rfl rfl p⟩
    have toOrigin : ∀ w : Bool × Fin k, Nonempty (G.Walk w (false, ⟨0, hk⟩)) := by
      rintro ⟨b, j⟩
      cases b with
      | false =>
        have : j = ⟨j.1, j.2⟩ := rfl
        rw [this]
        exact walkBackbone j.1 j.2
      | true =>
        obtain ⟨p⟩ := walkBackbone j.1 j.2
        exact ⟨.consBwd (.inr j) rfl rfl p⟩
    obtain ⟨pu⟩ := toOrigin u
    obtain ⟨pv⟩ := toOrigin v
    exact ⟨pu.append pv.reverse⟩

/-- Every comb metric graph with `1 ≤ k` is connected. -/
theorem isConnected_combGraph {k : ℕ} (hk : 1 ≤ k) (ℓPath : Fin (k - 1) → ℝ)
    (hℓPath : ∀ i, 0 < ℓPath i) (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).IsConnected :=
  (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).isConnected_iff.mpr
    ⟨⟨(false, ⟨0, hk⟩)⟩, isPreconnected_combGraph k ℓPath hℓPath ℓLeaf hℓLeaf⟩

/-- Every comb metric graph is combinatorially compact. -/
theorem isCompactGraph_combGraph (k : ℕ) (ℓPath : Fin (k - 1) → ℝ) (hℓPath : ∀ i, 0 < ℓPath i)
    (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).IsCompactGraph :=
  (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).isCompactGraph_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Every comb metric graph with `1 ≤ k` is a finite metric tree. -/
theorem isMetricTree_combGraph {k : ℕ} (hk : 1 ≤ k) (ℓPath : Fin (k - 1) → ℝ)
    (hℓPath : ∀ i, 0 < ℓPath i) (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).IsMetricTree := by
  rw [isMetricTree_iff_card_eq]
  refine ⟨isConnected_combGraph hk ℓPath hℓPath ℓLeaf hℓLeaf, inferInstance, ?_⟩
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Every outer vertex `(true, j)` of `combGraph` is a leaf (degree $1$). -/
theorem isLeaf_combGraph_true {k : ℕ} (ℓPath : Fin (k - 1) → ℝ) (hℓPath : ∀ i, 0 < ℓPath i)
    (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) (j : Fin k) :
    (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).IsLeaf (true, j) := by
  rw [isLeaf_iff_nonempty_subsingleton_incidHalfEdge]
  refine ⟨⟨.inEdge (.inr j) rfl⟩, ⟨fun a b ↦ ?_⟩⟩
  cases a with
  | outEdge e₁ hs₁ => cases e₁ <;> simp at hs₁
  | ray r _ => exact r.elim
  | inEdge e₁ ht₁ =>
    cases e₁ with
    | inl _ => simp at ht₁
    | inr j₁ =>
      cases b with
      | outEdge e₂ hs₂ => cases e₂ <;> simp at hs₂
      | ray r _ => exact r.elim
      | inEdge e₂ ht₂ =>
        cases e₂ with
        | inl _ => simp at ht₂
        | inr j₂ =>
          simp only [combGraph_tgt_inr, Prod.mk.injEq, true_and] at ht₁ ht₂
          subst ht₁ ht₂
          rfl

/-- `Fact` instance witnessing walk-preconnectedness of `combGraph`. -/
scoped instance instFactIsPreconnectedCombGraph (k : ℕ) (ℓPath : Fin (k - 1) → ℝ)
    (hℓPath : ∀ i, 0 < ℓPath i) (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) :
    Fact (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).IsPreconnected :=
  ⟨isPreconnected_combGraph k ℓPath hℓPath ℓLeaf hℓLeaf⟩

/-- `Fact` instance witnessing combinatorial compactness of `combGraph`. -/
scoped instance instFactIsCompactGraphCombGraph (k : ℕ) (ℓPath : Fin (k - 1) → ℝ)
    (hℓPath : ∀ i, 0 < ℓPath i) (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j) :
    Fact (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf).IsCompactGraph :=
  ⟨isCompactGraph_combGraph k ℓPath hℓPath ℓLeaf hℓLeaf⟩

/-- The unit-edge-length comb metric graph $B_k(\mathbf{1})$ with all backbone and leaf edge
lengths equal to `1`. -/
def combUnitGraph (k : ℕ) : MetricGraph (Bool × Fin k) (Fin (k - 1) ⊕ Fin k) Empty :=
  combGraph k (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)

/-- Definitional unfolding of `combUnitGraph` as `combGraph` with unit edge lengths. -/
lemma combUnitGraph_def (k : ℕ) :
    combUnitGraph k =
      combGraph k (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) := rfl
/-- Source vertex `(false, i)` of backbone edge `.inl i` in `combUnitGraph k`. -/
@[simp, grind =] lemma combUnitGraph_src_inl (k : ℕ) (i : Fin (k - 1)) :
    (combUnitGraph k).src (.inl i) = (false, ⟨i.1, by omega⟩) := rfl
/-- Source vertex `(false, j)` of pendant leaf edge `.inr j` in `combUnitGraph k`. -/
@[simp, grind =] lemma combUnitGraph_src_inr (k : ℕ) (j : Fin k) :
    (combUnitGraph k).src (.inr j) = (false, j) := rfl
/-- Target vertex `(false, i + 1)` of backbone edge `.inl i` in `combUnitGraph k`. -/
@[simp, grind =] lemma combUnitGraph_tgt_inl (k : ℕ) (i : Fin (k - 1)) :
    (combUnitGraph k).tgt (.inl i) = (false, ⟨i.1 + 1, by omega⟩) := rfl
/-- Target vertex `(true, j)` of pendant leaf edge `.inr j` in `combUnitGraph k`. -/
@[simp, grind =] lemma combUnitGraph_tgt_inr (k : ℕ) (j : Fin k) :
    (combUnitGraph k).tgt (.inr j) = (true, j) := rfl
/-- Unit length `1` of backbone edge `.inl i` in `combUnitGraph k`. -/
@[simp, grind =] lemma combUnitGraph_edgeLen_inl (k : ℕ) (i : Fin (k - 1)) :
    (combUnitGraph k).edgeLen (.inl i) = 1 := rfl
/-- Unit length `1` of pendant leaf edge `.inr j` in `combUnitGraph k`. -/
@[simp, grind =] lemma combUnitGraph_edgeLen_inr (k : ℕ) (j : Fin k) :
    (combUnitGraph k).edgeLen (.inr j) = 1 := rfl

/-- Every unit comb graph `combUnitGraph k` with `1 ≤ k` is connected. -/
theorem isConnected_combUnitGraph {k : ℕ} (hk : 1 ≤ k) : (combUnitGraph k).IsConnected :=
  isConnected_combGraph hk (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
/-- Every unit comb graph `combUnitGraph k` with `1 ≤ k` is a finite metric tree. -/
theorem isMetricTree_combUnitGraph {k : ℕ} (hk : 1 ≤ k) : (combUnitGraph k).IsMetricTree :=
  isMetricTree_combGraph hk (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
/-- Every outer vertex `(true, j)` of `combUnitGraph k` is a leaf (degree $1$). -/
theorem isLeaf_combUnitGraph_true {k : ℕ} (j : Fin k) : (combUnitGraph k).IsLeaf (true, j) :=
  isLeaf_combGraph_true (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) j
/-- `Fact` instance witnessing walk-preconnectedness of `combUnitGraph`. -/
scoped instance instFactIsPreconnectedCombUnitGraph (k : ℕ) :
    Fact (combUnitGraph k).IsPreconnected :=
  ⟨isPreconnected_combGraph k (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)⟩
/-- `Fact` instance witnessing combinatorial compactness of `combUnitGraph`. -/
scoped instance instFactIsCompactGraphCombUnitGraph (k : ℕ) :
    Fact (combUnitGraph k).IsCompactGraph :=
  ⟨isCompactGraph_combGraph k (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)⟩

end CombGraph

/-! ### 2. Local $3$-Star Embedding, Projection, and Endpoint Coordinates -/

section StarMapsAndCoords

private lemma abs_dist_sub_dist_le_dist {X : Type*} [PseudoMetricSpace X] (p a b : X) :
    |dist p b - dist p a| ≤ dist a b := by
  rw [dist_comm p b, dist_comm p a]
  exact (abs_dist_sub_le b a p).trans_eq (dist_comm b a)

private lemma dist_map_le_of_edge_ray {V₁ E₁ R₁ V₂ E₂ R₂ : Type*}
    {G : MetricGraph V₁ E₁ R₁} {H : MetricGraph V₂ E₂ R₂}
    [Fact G.IsPreconnected] [Fact H.IsPreconnected] (f : G.Point → H.Point)
    (hE : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      dist (f (G.edgeMap e s)) (f (G.edgeMap e t)) ≤ |t - s|)
    (hR : ∀ r, ∀ s ≥ 0, ∀ t ≥ 0, dist (f (G.rayMap r s)) (f (G.rayMap r t)) ≤ |t - s|)
    (x y : G.Point) : dist (f x) (f y) ≤ dist x y := by
  have h := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := fun z ↦ dist (f x) (f z))
    (fun e s hs t ht ↦ (abs_dist_sub_dist_le_dist _ _ _).trans (hE e s hs t ht))
    (fun r s hs t ht ↦ (abs_dist_sub_dist_le_dist _ _ _).trans (hR r s hs t ht)) x y
  simpa [dist_self, abs_of_nonneg dist_nonneg] using h

private lemma map_edgeMap_eq {V₁ E₁ R₁ V₂ E₂ R₂ : Type*}
    {G : MetricGraph V₁ E₁ R₁} {H : MetricGraph V₂ E₂ R₂} (f : G.Point → H.Point)
    (e : E₁) (e' : E₂) (hlen : H.edgeLen e' = G.edgeLen e)
    (h0 : f (.vertex (G.src e)) = .vertex (H.src e'))
    (hl : f (.vertex (G.tgt e)) = .vertex (H.tgt e'))
    (hmid : ∀ t (ht : t ∈ Set.Ioo 0 (G.edgeLen e)),
      f (.edge e ⟨t, ht⟩) = .edge e' ⟨t, ht.1, ht.2.trans_eq hlen.symm⟩) (t : ℝ) :
    f (G.edgeMap e t) = H.edgeMap e' t := by
  by_cases ht0 : t ≤ 0
  · rw [G.edgeMap_of_le_zero e ht0, H.edgeMap_of_le_zero e' ht0, h0]
  · by_cases htl : G.edgeLen e ≤ t
    · rw [G.edgeMap_of_ge_edgeLen e htl, H.edgeMap_of_ge_edgeLen e' (hlen.trans_le htl), hl]
    · have ht : t ∈ Set.Ioo 0 (G.edgeLen e) := ⟨not_le.mp ht0, not_le.mp htl⟩
      rw [G.edgeMap_of_mem_Ioo e ht, H.edgeMap_of_mem_Ioo e' ⟨ht.1, ht.2.trans_eq hlen.symm⟩,
        hmid t ht]

/-- Canonical $1$-Lipschitz inclusion of the unit $3$-star `starGraph 3 (fun _ ↦ 1) _` around
backbone vertex `(false, ⟨i, _⟩)` (`1 ≤ i`, `i + 1 < k`) into `combUnitGraph k`, sending arm `0`
to leaf `.inr ⟨i, _⟩`, arm `1` forward along backbone `.inl ⟨i, _⟩`, and arm `2` backward along
backbone `.inl ⟨i - 1, _⟩`. -/
def combStarIncl (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k) :
    (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).Point → (combUnitGraph k).Point
  | .vertex none => .vertex (false, ⟨i, by omega⟩)
  | .vertex (some ⟨0, _⟩) => .vertex (true, ⟨i, by omega⟩)
  | .vertex (some ⟨1, _⟩) => .vertex (false, ⟨i + 1, by omega⟩)
  | .vertex (some ⟨2, _⟩) => .vertex (false, ⟨i - 1, by omega⟩)
  | .vertex (some ⟨_ + 3, h⟩) => absurd h (by omega)
  | .edge ⟨0, _⟩ t => .edge (.inr ⟨i, by omega⟩) ⟨t.1, t.2.1, t.2.2⟩
  | .edge ⟨1, _⟩ t => .edge (.inl ⟨i, by omega⟩) ⟨t.1, t.2.1, t.2.2⟩
  | .edge ⟨2, _⟩ t =>
    .edge (.inl ⟨i - 1, by omega⟩) ⟨1 - t.1, sub_pos.mpr t.2.2, sub_lt_self 1 t.2.1⟩
  | .edge ⟨_ + 3, h⟩ _ => absurd h (by omega)
  | .ray r _ => r.elim

/-- Pointwise pattern-matching unfolding of `combStarIncl`. -/
lemma combStarIncl_def (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k)
    (z : (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).Point) :
    combStarIncl k i hi1 hi2 z = match z with
      | .vertex none => .vertex (false, ⟨i, by omega⟩)
      | .vertex (some ⟨0, _⟩) => .vertex (true, ⟨i, by omega⟩)
      | .vertex (some ⟨1, _⟩) => .vertex (false, ⟨i + 1, by omega⟩)
      | .vertex (some ⟨2, _⟩) => .vertex (false, ⟨i - 1, by omega⟩)
      | .vertex (some ⟨_ + 3, h⟩) => absurd h (by omega)
      | .edge ⟨0, _⟩ t => .edge (.inr ⟨i, by omega⟩) ⟨t.1, t.2.1, t.2.2⟩
      | .edge ⟨1, _⟩ t => .edge (.inl ⟨i, by omega⟩) ⟨t.1, t.2.1, t.2.2⟩
      | .edge ⟨2, _⟩ t =>
        .edge (.inl ⟨i - 1, by omega⟩) ⟨1 - t.1, sub_pos.mpr t.2.2, sub_lt_self 1 t.2.1⟩
      | .edge ⟨_ + 3, h⟩ _ => absurd h (by omega)
      | .ray r _ => r.elim := by
  cases z with
  | vertex v => cases v with
    | none => rfl
    | some a => rcases a with ⟨_ | _ | _ | _, h⟩ <;> [rfl; rfl; rfl; exact absurd h (by omega)]
  | edge a _ => rcases a with ⟨_ | _ | _ | _, h⟩ <;> [rfl; rfl; rfl; exact absurd h (by omega)]
  | ray r _ => exact r.elim

/-- `combStarIncl k i` sends the star center `none` to backbone vertex `(false, i)`. -/
@[simp] lemma combStarIncl_vertex_none (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k) :
    combStarIncl k i hi1 hi2 (.vertex none) = .vertex (false, ⟨i, by omega⟩) := rfl
/-- `combStarIncl k i` intertwines arm `0` of the unit $3$-star with leaf edge `.inr i`. -/
@[simp] lemma combStarIncl_edgeMap_zero (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k) (t : ℝ) :
    combStarIncl k i hi1 hi2
        ((starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 0 t) =
      (combUnitGraph k).edgeMap (.inr ⟨i, by omega⟩) t :=
  map_edgeMap_eq (combStarIncl k i hi1 hi2) 0 (.inr ⟨i, by omega⟩) rfl rfl rfl (fun _ _ ↦ rfl) t
/-- `combStarIncl k i` intertwines arm `1` of the unit $3$-star with forward backbone edge
`.inl i`. -/
@[simp] lemma combStarIncl_edgeMap_one (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k) (t : ℝ) :
    combStarIncl k i hi1 hi2
        ((starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 1 t) =
      (combUnitGraph k).edgeMap (.inl ⟨i, by omega⟩) t :=
  map_edgeMap_eq (combStarIncl k i hi1 hi2) 1 (.inl ⟨i, by omega⟩) rfl rfl rfl (fun _ _ ↦ rfl) t
/-- `combStarIncl k i` intertwines arm `2` of the unit $3$-star with reversed previous backbone
edge `.inl (i - 1)`. -/
@[simp] lemma combStarIncl_edgeMap_two (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k) (t : ℝ) :
    combStarIncl k i hi1 hi2
        ((starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 2 t) =
      (combUnitGraph k).edgeMap (.inl ⟨i - 1, by omega⟩) (1 - t) := by
  let S3 := starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  by_cases ht0 : t ≤ 0
  · rw [S3.edgeMap_of_le_zero 2 ht0,
      (combUnitGraph k).edgeMap_of_ge_edgeLen (.inl ⟨i - 1, by omega⟩) (by simp; linarith)]
    simp [S3, show i - 1 + 1 = i by omega]
  · by_cases ht1 : 1 ≤ t
    · have hlen : S3.edgeLen 2 ≤ t := by simpa [S3] using ht1
      rw [S3.edgeMap_of_ge_edgeLen 2 hlen,
        (combUnitGraph k).edgeMap_of_le_zero (.inl ⟨i - 1, by omega⟩) (by linarith)]; rfl
    · have ht : t ∈ Set.Ioo 0 (S3.edgeLen 2) := by
        simpa [S3] using ⟨not_le.mp ht0, not_le.mp ht1⟩
      have ht' : 1 - t ∈ Set.Ioo 0 ((combUnitGraph k).edgeLen (.inl ⟨i - 1, by omega⟩)) := by
        simp only [combUnitGraph_edgeLen_inl, Set.mem_Ioo]
        exact ⟨by linarith [not_le.mp ht1], by linarith [not_le.mp ht0]⟩
      rw [S3.edgeMap_of_mem_Ioo 2 ht, (combUnitGraph k).edgeMap_of_mem_Ioo _ ht']; rfl

/-- `combStarIncl k i` is distance-nonincreasing (`1`-Lipschitz). -/
theorem dist_combStarIncl_le (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k)
    (x y : (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).Point) :
    dist (combStarIncl k i hi1 hi2 x) (combStarIncl k i hi1 hi2 y) ≤ dist x y := by
  refine dist_map_le_of_edge_ray (combStarIncl k i hi1 hi2) (fun e s _ t _ ↦ ?_)
    (fun r ↦ r.elim) x y
  rcases e with ⟨_ | _ | _ | _, h⟩
  · simpa using (combUnitGraph k).dist_edgeMap_le (.inr ⟨i, by omega⟩) s t
  · simpa using (combUnitGraph k).dist_edgeMap_le (.inl ⟨i, by omega⟩) s t
  · have h2 : (⟨2, h⟩ : Fin 3) = 2 := rfl
    rw [h2, combStarIncl_edgeMap_two, combStarIncl_edgeMap_two]
    calc dist ((combUnitGraph k).edgeMap (.inl ⟨i - 1, by omega⟩) (1 - s))
            ((combUnitGraph k).edgeMap (.inl ⟨i - 1, by omega⟩) (1 - t))
        ≤ |(1 - t) - (1 - s)| :=
          (combUnitGraph k).dist_edgeMap_le (.inl ⟨i - 1, by omega⟩) (1 - s) (1 - t)
      _ = |t - s| := by rw [show (1 - t) - (1 - s) = -(t - s) by ring, abs_neg]
  · exact absurd h (by omega)

/-- Canonical $1$-Lipschitz retraction from `combUnitGraph k` onto the unit $3$-star centered at
`(false, ⟨i, _⟩)` collapsing everything strictly left of `i` onto `some 2` and everything strictly
right of `i + 1` onto `some 1`. -/
noncomputable def combStarProj (k i : ℕ) :
    (combUnitGraph k).Point → (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).Point :=
  (combUnitGraph k).mkFun
    (fun
      | (false, j) =>
        if j.1 < i then .vertex (some 2) else if j.1 = i then .vertex none else .vertex (some 1)
      | (true, j) =>
        if j.1 < i then .vertex (some 2)
        else if j.1 = i then .vertex (some 0) else .vertex (some 1))
    (fun
      | .inl j, t =>
        if j.1 + 1 < i then .vertex (some 2)
        else if j.1 + 1 = i then
          (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 2 (1 - t)
        else if j.1 = i then
          (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 1 t
        else .vertex (some 1)
      | .inr j, t =>
        if j.1 < i then .vertex (some 2)
        else if j.1 = i then
          (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 0 t
        else .vertex (some 1))
    Empty.elim

/-- Definitional unfolding of `combStarProj` via `MetricGraph.mkFun`. -/
lemma combStarProj_def (k i : ℕ) (x : (combUnitGraph k).Point) :
    combStarProj k i x =
      (combUnitGraph k).mkFun
        (fun
          | (false, j) =>
            if j.1 < i then .vertex (some 2)
            else if j.1 = i then .vertex none else .vertex (some 1)
          | (true, j) =>
            if j.1 < i then .vertex (some 2)
            else if j.1 = i then .vertex (some 0) else .vertex (some 1))
        (fun
          | .inl j, t =>
            if j.1 + 1 < i then .vertex (some 2)
            else if j.1 + 1 = i then
              (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 2 (1 - t)
            else if j.1 = i then
              (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 1 t
            else .vertex (some 1)
          | .inr j, t =>
            if j.1 < i then .vertex (some 2)
            else if j.1 = i then
              (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 0 t
            else .vertex (some 1))
        Empty.elim x := rfl

/-- Action of `combStarProj k i` along backbone edge `.inl j` for `t ∈ [0, 1]`. -/
lemma combStarProj_edgeMap_inl (k i : ℕ) (j : Fin (k - 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    combStarProj k i ((combUnitGraph k).edgeMap (.inl j) t) =
      if j.1 + 1 < i then .vertex (some 2)
      else if j.1 + 1 = i then
        (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 2 (1 - t)
      else if j.1 = i then
        (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 1 t
      else .vertex (some 1) := by
  let S3 := starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  rw [combStarProj_def]
  refine (combUnitGraph k).mkFun_edgeMap _ _ _ (.inl j) ?_ ?_ (by simpa using ht)
  · dsimp only [combUnitGraph_src_inl]
    by_cases h1 : j.1 + 1 < i
    · have hlt : j.1 < i := by omega
      simp [h1, hlt]
    · by_cases h2 : j.1 + 1 = i
      · have hlt : j.1 < i := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h, sub_zero]
        exact S3.edgeMap_edgeLen 2
      · by_cases h3 : j.1 = i
        · simp [h3]
        · have hnot : ¬ j.1 < i := by omega
          simp [h1, h2, h3, hnot]
  · dsimp only [combUnitGraph_tgt_inl, combUnitGraph_edgeLen_inl]
    by_cases h1 : j.1 + 1 < i
    · simp [h1]
    · by_cases h2 : j.1 + 1 = i
      · simp [h2]
      · by_cases h3 : j.1 = i
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            ite_eq_left_iff.mpr fun h ↦ absurd h3 h, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          exact S3.edgeMap_edgeLen 1
        · simp [h1, h2, h3]

/-- Action of `combStarProj k i` along pendant leaf edge `.inr j` for `t ∈ [0, 1]`. -/
lemma combStarProj_edgeMap_inr (k i : ℕ) (j : Fin k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    combStarProj k i ((combUnitGraph k).edgeMap (.inr j) t) =
      if j.1 < i then .vertex (some 2)
      else if j.1 = i then
        (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).edgeMap 0 t
      else .vertex (some 1) := by
  let S3 := starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  rw [combStarProj_def]
  refine (combUnitGraph k).mkFun_edgeMap _ _ _ (.inr j) ?_ ?_ (by simpa using ht)
  · dsimp only [combUnitGraph_src_inr]
    split_ifs <;> simp
  · dsimp only [combUnitGraph_tgt_inr, combUnitGraph_edgeLen_inr]
    by_cases h1 : j.1 < i
    · simp [h1]
    · by_cases h2 : j.1 = i
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        exact S3.edgeMap_edgeLen 0
      · simp [h1, h2]

/-- `combStarProj k i` is distance-nonincreasing (`1`-Lipschitz). -/
theorem dist_combStarProj_le (k i : ℕ) (x y : (combUnitGraph k).Point) :
    dist (combStarProj k i x) (combStarProj k i y) ≤ dist x y := by
  let S3 := starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  refine dist_map_le_of_edge_ray (combStarProj k i) (fun e s hs t ht ↦ ?_)
    (fun r ↦ r.elim) x y
  cases e with
  | inl j =>
    rw [combUnitGraph_edgeLen_inl] at hs ht
    rw [combStarProj_edgeMap_inl k i j hs, combStarProj_edgeMap_inl k i j ht]
    split_ifs
    · simp [abs_nonneg]
    · calc dist (S3.edgeMap 2 (1 - s)) (S3.edgeMap 2 (1 - t))
          ≤ |(1 - t) - (1 - s)| := S3.dist_edgeMap_le 2 (1 - s) (1 - t)
        _ = |t - s| := by rw [show (1 - t) - (1 - s) = -(t - s) by ring, abs_neg]
    · exact S3.dist_edgeMap_le 1 s t
    · simp [abs_nonneg]
  | inr j =>
    rw [combUnitGraph_edgeLen_inr] at hs ht
    rw [combStarProj_edgeMap_inr k i j hs, combStarProj_edgeMap_inr k i j ht]
    split_ifs
    · simp [abs_nonneg]
    · exact S3.dist_edgeMap_le 0 s t
    · simp [abs_nonneg]

/-- `combStarProj k i` is globally `1`-Lipschitz. -/
theorem lipschitzWith_one_combStarProj (k i : ℕ) : LipschitzWith 1 (combStarProj k i) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using dist_combStarProj_le k i x y

/-- `combStarProj k i` is a left inverse to `combStarIncl k i hi1 hi2`. -/
@[simp] theorem combStarProj_combStarIncl (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k)
    (z : (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).Point) :
    combStarProj k i (combStarIncl k i hi1 hi2 z) = z := by
  let S3 := starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  cases z with
  | vertex v => cases v with
    | none => simp [combStarIncl_vertex_none, combStarProj_def]
    | some a =>
      rcases a with ⟨_ | _ | _ | _, h⟩
      · simp [combStarIncl_def, combStarProj_def]
      · simp [combStarIncl_def, combStarProj_def]
      · have hlt : i - 1 < i := by omega
        simp [combStarIncl_def, combStarProj_def, hlt]
      · exact absurd h (by omega)
  | edge a t =>
    rcases a with ⟨_ | _ | _ | _, h⟩
    · simp only [combStarIncl_def, combStarProj_def, mkFun_edge, lt_self_iff_false, ↓reduceIte]
      exact S3.edgeMap_coe_Ioo 0 t
    · simp only [combStarIncl_def, combStarProj_def, mkFun_edge,
        show ¬ i + 1 < i by omega, show i + 1 ≠ i by omega, ↓reduceIte]
      exact S3.edgeMap_coe_Ioo 1 t
    · have heq : i - 1 + 1 = i := by omega
      simp only [combStarIncl_def, combStarProj_def, mkFun_edge, heq, lt_self_iff_false,
        ↓reduceIte, sub_sub_cancel]
      exact S3.edgeMap_coe_Ioo 2 t
    · exact absurd h (by omega)
  | ray r _ => exact r.elim

/-- Injectivity of `combStarProj k i` on the strict open radius-$1$ ball around the center of
the unit $3$-star: if every arm coordinate of `z` is strictly less than `1`, then
`combStarProj k i x = z` forces `x = combStarIncl k i hi1 hi2 z`. -/
theorem eq_combStarIncl_of_combStarProj_eq {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < k)
    {x : (combUnitGraph k).Point}
    {z : (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).Point}
    (hz : ∀ a : Fin 3, starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) a z < 1)
    (hx : combStarProj k i x = z) :
    x = combStarIncl k i hi1 hi2 z := by
  let S3 := starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hnot_some : ∀ a : Fin 3, z ≠ .vertex (some a) := fun a heq ↦ by
    have ha := hz a
    rw [heq, starArmCoord_vertex_some_self] at ha
    exact lt_irrefl 1 ha
  cases x with
  | vertex v =>
    rcases v with ⟨_ | _, ⟨j, hj_lt⟩⟩
    · simp only [combStarProj_def, mkFun_vertex] at hx
      split_ifs at hx with h1 h2
      · exact absurd hx.symm (hnot_some 2)
      · subst h2 hx; rfl
      · exact absurd hx.symm (hnot_some 1)
    · simp only [combStarProj_def, mkFun_vertex] at hx
      split_ifs at hx
      · exact absurd hx.symm (hnot_some 2)
      · exact absurd hx.symm (hnot_some 0)
      · exact absurd hx.symm (hnot_some 1)
  | edge e t =>
    cases e with
    | inl j =>
      rcases j with ⟨j, hj_lt⟩
      simp only [combStarProj_def, mkFun_edge] at hx
      split_ifs at hx with h1 h2 h3
      · exact absurd hx.symm (hnot_some 2)
      · obtain rfl : j = i - 1 := by omega
        subst hx
        have ht2 : t.1 < 1 := by simpa using t.2.2
        have hmem : 1 - t.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht2, sub_lt_self 1 t.2.1⟩
        rw [show S3.edgeMap 2 (1 - t.1) = .edge 2 ⟨1 - t.1, hmem⟩ from
          S3.edgeMap_of_mem_Ioo 2 hmem]
        simp only [combStarIncl_def]
        congr 1
        exact Subtype.ext (sub_sub_cancel 1 t.1).symm
      · subst h3 hx
        rw [S3.edgeMap_coe_Ioo 1 t]
        rfl
      · exact absurd hx.symm (hnot_some 1)
    | inr j =>
      rcases j with ⟨j, hj_lt⟩
      simp only [combStarProj_def, mkFun_edge] at hx
      split_ifs at hx with h1 h2
      · exact absurd hx.symm (hnot_some 2)
      · subst h2 hx
        rw [S3.edgeMap_coe_Ioo 0 t]
        rfl
      · exact absurd hx.symm (hnot_some 1)
  | ray r _ => exact r.elim

/-- If arm `0` of `combStarProj k i x` takes value `r ∈ (0, 1]`, then `x` lies at distance `r`
along leaf edge `.inr i` of `combUnitGraph k`. -/
theorem eq_edgeMap_leaf_of_starArmCoord_zero {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < k)
    {x : (combUnitGraph k).Point} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hx : starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0 (combStarProj k i x) = r) :
    x = (combUnitGraph k).edgeMap (.inr ⟨i, by omega⟩) r := by
  let S3 := starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hz_eq : combStarProj k i x = S3.edgeMap 0 r := by
    have hp := (eq_edgeMap_starArmCoord_of_pos (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (hx ▸ hr0 : 0 < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0 (combStarProj k i x))).1
    rwa [hx] at hp
  rcases lt_or_eq_of_le hr1 with hr_lt | rfl
  · have hlt1 : ∀ a : Fin 3, starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) a
        (combStarProj k i x) < 1 := fun a ↦ by
      rw [hz_eq]
      by_cases ha : a = 0
      · subst ha
        rw [starArmCoord_edgeMap_self (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0 ⟨hr0.le, hr_lt.le⟩]
        exact hr_lt
      · rw [starArmCoord_edgeMap_of_ne (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (Ne.symm ha) r]
        exact zero_lt_one
    have hx_incl := eq_combStarIncl_of_combStarProj_eq hi1 hi2 hlt1 rfl
    rw [hx_incl, hz_eq, combStarIncl_edgeMap_zero]
  · rw [show (1 : ℝ) = (combUnitGraph k).edgeLen (.inr ⟨i, by omega⟩) from rfl,
      (combUnitGraph k).edgeMap_edgeLen, combUnitGraph_tgt_inr]
    cases x with
    | vertex v =>
      rcases v with ⟨_ | _, ⟨j, hj_lt⟩⟩
      · simp only [combStarProj_def, mkFun_vertex] at hx
        split_ifs at hx <;> simp [starArmCoord_vertex_some] at hx
      · simp only [combStarProj_def, mkFun_vertex] at hx
        split_ifs at hx with h1 h2
        · simp [starArmCoord_vertex_some] at hx
        · subst h2; rfl
        · simp [starArmCoord_vertex_some] at hx
    | edge e t =>
      cases e with
      | inl j =>
        simp only [combStarProj_def, mkFun_edge] at hx
        split_ifs at hx
        · simp [starArmCoord_vertex_some] at hx
        · rw [starArmCoord_edgeMap_of_ne (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
            (by decide) _] at hx; norm_num at hx
        · rw [starArmCoord_edgeMap_of_ne (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
            (by decide) _] at hx; norm_num at hx
        · simp [starArmCoord_vertex_some] at hx
      | inr j =>
        have ht2 : t.1 < 1 := by simpa using t.2.2
        simp only [combStarProj_def, mkFun_edge] at hx
        split_ifs at hx
        · simp [starArmCoord_vertex_some] at hx
        · rw [starArmCoord_edgeMap_self (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0
            ⟨t.2.1.le, ht2.le⟩] at hx
          linarith
        · simp [starArmCoord_vertex_some] at hx
    | ray r' _ => exact r'.elim

/-- Global $1$-Lipschitz coordinate on `combUnitGraph k` mapping `(true, 0) ↦ -1`, leaf `.inr 0`
at `t` to `-t`, `(false, 0) ↦ 0`, backbone `.inl 0` at `t` to `t`, and every point beyond `(false,
1)` to `1`. -/
noncomputable def combInitCoord (k : ℕ) : (combUnitGraph k).Point → ℝ :=
  (combUnitGraph k).mkFun
    (fun
      | (false, j) => if j.1 = 0 then 0 else 1
      | (true, j) => if j.1 = 0 then -1 else 1)
    (fun
      | .inl j, t => if j.1 = 0 then t else 1
      | .inr j, t => if j.1 = 0 then -t else 1)
    Empty.elim

/-- Definitional unfolding of `combInitCoord` via `MetricGraph.mkFun`. -/
lemma combInitCoord_def (k : ℕ) (x : (combUnitGraph k).Point) :
    combInitCoord k x = (combUnitGraph k).mkFun
      (fun
        | (false, j) => if j.1 = 0 then 0 else 1
        | (true, j) => if j.1 = 0 then -1 else 1)
      (fun
        | .inl j, t => if j.1 = 0 then t else 1
        | .inr j, t => if j.1 = 0 then -t else 1)
      Empty.elim x := rfl

/-- Evaluation of `combInitCoord k` along backbone edge `.inl j` for `t ∈ [0, 1]`. -/
lemma combInitCoord_edgeMap_inl (k : ℕ) (j : Fin (k - 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    combInitCoord k ((combUnitGraph k).edgeMap (.inl j) t) = if j.1 = 0 then t else 1 := by
  rw [combInitCoord_def]
  refine (combUnitGraph k).mkFun_edgeMap _ _ _ (.inl j) rfl ?_ (by simpa using ht)
  dsimp only [combUnitGraph_tgt_inl, combUnitGraph_edgeLen_inl]
  simp

/-- Evaluation of `combInitCoord k` along pendant leaf edge `.inr j` for `t ∈ [0, 1]`. -/
lemma combInitCoord_edgeMap_inr (k : ℕ) (j : Fin k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    combInitCoord k ((combUnitGraph k).edgeMap (.inr j) t) = if j.1 = 0 then -t else 1 := by
  rw [combInitCoord_def]
  refine (combUnitGraph k).mkFun_edgeMap _ _ _ (.inr j) ?_ rfl (by simpa using ht)
  dsimp only [combUnitGraph_src_inr]
  split_ifs <;> simp

/-- `combInitCoord k` is globally `1`-Lipschitz on `combUnitGraph k`. -/
theorem lipschitzWith_one_combInitCoord (k : ℕ) : LipschitzWith 1 (combInitCoord k) := by
  refine (combUnitGraph k).lipschitzWith_one_of_edge_ray_lipschitz
    (fun e s hs t ht ↦ ?_) (fun r ↦ r.elim)
  cases e with
  | inl j =>
    rw [combUnitGraph_edgeLen_inl] at hs ht
    rw [combInitCoord_edgeMap_inl k j hs, combInitCoord_edgeMap_inl k j ht]
    split_ifs
    · exact le_rfl
    · simp [abs_nonneg]
  | inr j =>
    rw [combUnitGraph_edgeLen_inr] at hs ht
    rw [combInitCoord_edgeMap_inr k j hs, combInitCoord_edgeMap_inr k j ht]
    split_ifs
    · rw [show -t - -s = -(t - s) by ring, abs_neg]
    · simp [abs_nonneg]

/-- Every value of `combInitCoord k` lies in `[-1, 1]`. -/
theorem combInitCoord_mem_Icc (k : ℕ) (x : (combUnitGraph k).Point) :
    combInitCoord k x ∈ Set.Icc (-1) 1 := by
  cases x with
  | vertex v =>
    rcases v with ⟨_ | _, j⟩ <;> simp only [combInitCoord_def, mkFun_vertex, Set.mem_Icc]
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
  | edge e t =>
    cases e with
    | inl j =>
      have ht2 : t.1 < 1 := by simpa using t.2.2
      simp only [combInitCoord_def, mkFun_edge, Set.mem_Icc]
      split_ifs <;> constructor <;> linarith [t.2.1]
    | inr j =>
      have ht2 : t.1 < 1 := by simpa using t.2.2
      simp only [combInitCoord_def, mkFun_edge, Set.mem_Icc]
      split_ifs <;> constructor <;> linarith [t.2.1]
  | ray r _ => exact r.elim

/-- Level-set characterization of `combInitCoord k` on `[-1, 1)`: any point `x` with
`combInitCoord k x = r < 1` lies on `.inr 0` at `-r` (when `r ≤ 0`) or `.inl 0` at `r` (when
`0 < r`). -/
theorem eq_edgeMap_init_of_combInitCoord_lt_one {k : ℕ} (hk : 2 ≤ k)
    {x : (combUnitGraph k).Point} {r : ℝ} (hr1 : r < 1)
    (hx : combInitCoord k x = r) :
    x = if r ≤ 0 then (combUnitGraph k).edgeMap (.inr ⟨0, by omega⟩) (-r)
      else (combUnitGraph k).edgeMap (.inl ⟨0, by omega⟩) r := by
  cases x with
  | vertex v =>
    rcases v with ⟨_ | _, ⟨j, hj_lt⟩⟩ <;> simp only [combInitCoord_def, mkFun_vertex] at hx
    · split_ifs at hx with hj
      · subst hj hx
        simp
      · linarith
    · split_ifs at hx with hj
      · subst hj hx
        simp only [show (-1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, neg_neg]
        rw [show (1 : ℝ) = (combUnitGraph k).edgeLen (.inr ⟨0, by omega⟩) from rfl,
          (combUnitGraph k).edgeMap_edgeLen, combUnitGraph_tgt_inr]
      · linarith
  | edge e t =>
    cases e with
    | inl j =>
      rcases j with ⟨j, hj_lt⟩
      simp only [combInitCoord_def, mkFun_edge] at hx
      split_ifs at hx with hj
      · subst hj hx
        have hnot : ¬ t.1 ≤ 0 := not_le.mpr t.2.1
        simp [hnot]
      · linarith
    | inr j =>
      rcases j with ⟨j, hj_lt⟩
      simp only [combInitCoord_def, mkFun_edge] at hx
      split_ifs at hx with hj
      · subst hj hx
        simp [t.2.1.le]
      · linarith
  | ray r' _ => exact r'.elim

/-- Global $1$-Lipschitz terminal leaf coordinate on `combUnitGraph k`, mapping `(true, k - 1)`
to `1`, leaf `.inr (k - 1)` at `t` to `t`, and all other points to `0`. -/
noncomputable def combFinalCoord (k : ℕ) : (combUnitGraph k).Point → ℝ :=
  (combUnitGraph k).mkFun
    (fun
      | (false, _) => 0
      | (true, j) => if j.1 = k - 1 then 1 else 0)
    (fun
      | .inl _, _ => 0
      | .inr j, t => if j.1 = k - 1 then t else 0)
    Empty.elim

/-- Definitional unfolding of `combFinalCoord` via `MetricGraph.mkFun`. -/
lemma combFinalCoord_def (k : ℕ) (x : (combUnitGraph k).Point) :
    combFinalCoord k x = (combUnitGraph k).mkFun
      (fun
        | (false, _) => 0
        | (true, j) => if j.1 = k - 1 then 1 else 0)
      (fun
        | .inl _, _ => 0
        | .inr j, t => if j.1 = k - 1 then t else 0)
      Empty.elim x := rfl

/-- `combFinalCoord k` vanishes identically along every backbone edge `.inl j`. -/
lemma combFinalCoord_edgeMap_inl (k : ℕ) (j : Fin (k - 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    combFinalCoord k ((combUnitGraph k).edgeMap (.inl j) t) = 0 :=
  (combUnitGraph k).mkFun_edgeMap _ _ _ (.inl j) rfl rfl (by simpa using ht)

/-- Evaluation of `combFinalCoord k` along pendant leaf edge `.inr j` for `t ∈ [0, 1]`. -/
lemma combFinalCoord_edgeMap_inr (k : ℕ) (j : Fin k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    combFinalCoord k ((combUnitGraph k).edgeMap (.inr j) t) = if j.1 = k - 1 then t else 0 := by
  rw [combFinalCoord_def]
  refine (combUnitGraph k).mkFun_edgeMap _ _ _ (.inr j) ?_ rfl (by simpa using ht)
  dsimp only [combUnitGraph_src_inr]
  simp

/-- `combFinalCoord k` is globally `1`-Lipschitz on `combUnitGraph k`. -/
theorem lipschitzWith_one_combFinalCoord (k : ℕ) : LipschitzWith 1 (combFinalCoord k) := by
  refine (combUnitGraph k).lipschitzWith_one_of_edge_ray_lipschitz
    (fun e s hs t ht ↦ ?_) (fun r ↦ r.elim)
  cases e with
  | inl j =>
    rw [combUnitGraph_edgeLen_inl] at hs ht
    rw [combFinalCoord_edgeMap_inl k j hs, combFinalCoord_edgeMap_inl k j ht]
    simp [abs_nonneg]
  | inr j =>
    rw [combUnitGraph_edgeLen_inr] at hs ht
    rw [combFinalCoord_edgeMap_inr k j hs, combFinalCoord_edgeMap_inr k j ht]
    split_ifs <;> simp [abs_nonneg]

/-- Every value of `combFinalCoord k` is bounded above by `1`. -/
theorem combFinalCoord_le_one (k : ℕ) (x : (combUnitGraph k).Point) : combFinalCoord k x ≤ 1 := by
  cases x with
  | vertex v =>
    rcases v with ⟨_ | _, j⟩ <;> simp only [combFinalCoord_def, mkFun_vertex]
    · exact zero_le_one
    · split_ifs <;> norm_num
  | edge e t =>
    cases e with
    | inl _ => simp [combFinalCoord_def]
    | inr j =>
      have ht2 : t.1 < 1 := by simpa using t.2.2
      simp only [combFinalCoord_def, mkFun_edge]
      split_ifs
      · exact ht2.le
      · exact zero_le_one
  | ray r _ => exact r.elim

/-- Level-set characterization of `combFinalCoord k` on `(0, 1]`: any point `x` with
`combFinalCoord k x = r > 0` lies at distance `r` along terminal leaf edge `.inr (k - 1)`. -/
theorem eq_edgeMap_last_of_combFinalCoord_pos {k : ℕ} (hk : 1 ≤ k)
    {x : (combUnitGraph k).Point} {r : ℝ} (hr0 : 0 < r)
    (hx : combFinalCoord k x = r) :
    x = (combUnitGraph k).edgeMap (.inr ⟨k - 1, by omega⟩) r := by
  cases x with
  | vertex v =>
    rcases v with ⟨_ | _, ⟨j, hj_lt⟩⟩ <;> simp only [combFinalCoord_def, mkFun_vertex] at hx
    · linarith
    · split_ifs at hx with hj
      · subst hj
        rw [← hx, show (1 : ℝ) = (combUnitGraph k).edgeLen (.inr ⟨k - 1, by omega⟩) from rfl,
          (combUnitGraph k).edgeMap_edgeLen, combUnitGraph_tgt_inr]
      · linarith
  | edge e t =>
    cases e with
    | inl _ => simp only [combFinalCoord_def, mkFun_edge] at hx; linarith
    | inr j =>
      rcases j with ⟨j, hj_lt⟩
      simp only [combFinalCoord_def, mkFun_edge] at hx
      split_ifs at hx with hj
      · subst hj
        rw [← hx, (combUnitGraph k).edgeMap_coe_Ioo (.inr ⟨k - 1, hj_lt⟩) t]
      · linarith
  | ray r' _ => exact r'.elim

end StarMapsAndCoords

end Papers.arxiv_2512_18468
