module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawxing Kwok, "A Faster Algorithm for
   Maximum Weight Matching on Unrestricted Bipartite Graphs", arXiv:2502.20889,
   https://arxiv.org/abs/2502.20889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel

/-!
# Definitions, Duality, and Preliminaries for `arXiv:2502.20889`

Core mathematical definitions and Section 2–3 preliminaries for Shawxing Kwok,
*A Faster Algorithm for Maximum Weight Matching on Unrestricted Bipartite Graphs*
(`arXiv:2502.20889`, `main.tex`).

All definitions build directly on `Cslib.Algorithms.Lean.MaxFlow.IsMatching`,
`Cslib.Algorithms.Lean.MaxFlow.IsPerfectMatching`, `Cslib.Algorithms.Lean.MaxFlow.matchingCost`,
`Cslib.Algorithms.Lean.MaxFlow.IsFeasiblePotential`,
`Cslib.Algorithms.Lean.MaxFlow.IsAugmentingPath`, and `Cslib.Algorithms.Lean.MaxFlow.augment`,
generalized over any linearly ordered additive commutative group `α` (including `ℝ`).

## Main definitions

* `matchingWeight`, `IsMaxWeightMatching`, `IsMaxWeightPerfectMatching`,
  `IsLeftPerfectMatching`, `IsMaxWeightLeftPerfectMatching`: maximum-weight matching predicates.
* `IsFeasibleLabeling`, `equalityGraph`: feasible vertex labelings `hL l + hR r ≥ w (l, r)` and
  the equality subgraph `G_h` (`main.tex:244–270`).
* `posEdges`, `paddedWeight`: removal of non-positive edges and zero-weight completion
  (`main.tex:113, 565, 616, 731`).
* `dualUpdateL`, `dualUpdateR`: vertex-labeling adjustment across an alternating tree `(TL, TR)`
  (`main.tex:319–328`).

## Main results

* `theorem_2_3_1`: **Theorem 2.3.1** (`main.tex:271`): a perfect matching in
  the equality subgraph `G_h` of a feasible vertex labeling `h` is a maximum weight perfect
  matching (MWPM) in `G`.
* `matchedLeft_subset_augment`, `matchedRight_subset_augment`, `card_augment_eq_add_one`:
  applying an `M`-augmenting path never unmatches any vertex and increases `|M|` by `1`
  (`main.tex:205–243, 347–355`).
* `dualUpdate_feasible`, `dualUpdate_sum_mem_mem`, `dualUpdate_sum_not_mem_not_mem`,
  `dualUpdate_tight_matched`, `dualUpdate_sum_mem_not_mem`, `dualUpdate_not_tight_revCrossing`:
  all five invariants of a single vertex-labeling update (`main.tex:330–337`).
* `isMaxWeightLeftPerfectMatching_of_tight`, `isMaxWeightMatching_of_tight_nonneg`:
  duality certificates underlying **Theorem 3.3.1** (`main.tex:567–594`).
* `isMaxWeightMatching_of_posEdges`, `isMaxWeightMatching_filter_posEdges_of_padded`:
  dropping non-positive edges and filtering zero-weight virtual edges preserve MWM optimality.
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

section CoreDefinitions

variable {L R α : Type*}

/-- The complete bipartite graph on `L × R`. -/
abbrev completeBipartite (L R : Type*) : L × R → Bool := Function.const (L × R) true

/-- Total weight `∑ e ∈ M, w e` of a matching `M`, reusing
`Cslib.Algorithms.Lean.MaxFlow.matchingCost`. -/
abbrev matchingWeight [AddCommMonoid α] (w : L × R → α) (M : Finset (L × R)) : α :=
  matchingCost w M

/-- `M` is a maximum weight matching (MWM) in the weighted bipartite graph `(G, w)`. -/
@[expose] def IsMaxWeightMatching [AddCommMonoid α] [LE α]
    (G : L × R → Bool) (w : L × R → α) (M : Finset (L × R)) : Prop :=
  IsMatching G M ∧ ∀ M' : Finset (L × R), IsMatching G M' →
    matchingWeight w M' ≤ matchingWeight w M

/-- `M` is a maximum weight perfect matching (MWPM) in the weighted bipartite graph `(G, w)`. -/
@[expose] def IsMaxWeightPerfectMatching [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    [AddCommMonoid α] [LE α] (G : L × R → Bool) (w : L × R → α) (M : Finset (L × R)) : Prop :=
  IsPerfectMatching G M ∧ ∀ M' : Finset (L × R), IsPerfectMatching G M' →
    matchingWeight w M' ≤ matchingWeight w M

/-- `M` is a left-perfect (`L`-saturating) matching in `G`: every vertex in `L` is matched. -/
@[expose] def IsLeftPerfectMatching [DecidableEq L] [Fintype L]
    (G : L × R → Bool) (M : Finset (L × R)) : Prop :=
  IsMatching G M ∧ matchedLeft M = Finset.univ

/-- `M` is a maximum weight left-perfect matching of `(G, w)` (`main.tex:593`). -/
@[expose] def IsMaxWeightLeftPerfectMatching [DecidableEq L] [Fintype L]
    [AddCommMonoid α] [LE α] (G : L × R → Bool) (w : L × R → α) (M : Finset (L × R)) : Prop :=
  IsLeftPerfectMatching G M ∧ ∀ M' : Finset (L × R), IsLeftPerfectMatching G M' →
    matchingWeight w M' ≤ matchingWeight w M

/-- Feasible vertex labeling (`main.tex:269`): `w (l, r) ≤ hL l + hR r` for every edge `(l, r)`
of `G`. -/
@[expose] def IsFeasibleLabeling [Add α] [LE α]
    (G : L × R → Bool) (w : L × R → α) (hL : L → α) (hR : R → α) : Prop :=
  ∀ l r, G (l, r) = true → w (l, r) ≤ hL l + hR r

/-- The equality subgraph `G_h = (L, R, E_h)` (`main.tex:260`): edges `(l, r)` of `G` with
`w (l, r) = hL l + hR r`. -/
@[expose] noncomputable def equalityGraph [Add α]
    (G : L × R → Bool) (w : L × R → α) (hL : L → α) (hR : R → α) : L × R → Bool :=
  fun e => by
    classical
    exact G e && decide (w e = hL e.1 + hR e.2)

/-- Edges of `G` with strictly positive weight (`main.tex:616, 731`). -/
@[expose] noncomputable def posEdges [Zero α] [LT α]
    (G : L × R → Bool) (w : L × R → α) : L × R → Bool :=
  fun e => by
    classical
    exact G e && decide (0 < w e)

/-- Zero-weight completion of `(G, w)` after discarding non-positive edges (`main.tex:113, 565`):
takes `w e` on positive edges of `G`, and `0` on non-edges and non-positive edges. -/
@[expose] noncomputable def paddedWeight [Zero α] [LT α]
    (G : L × R → Bool) (w : L × R → α) : L × R → α :=
  fun e => by
    classical
    exact if G e = true ∧ 0 < w e then w e else 0

/-- All edges of `G` as a `Finset (L × R)`. -/
@[expose] def edgeFinset [Fintype L] [Fintype R] (G : L × R → Bool) : Finset (L × R) :=
  Finset.univ.filter fun e => G e = true

/-- Adjacency set `G.Adj[l]` of a left vertex `l` as a `Finset R`. -/
@[expose] def leftAdj [Fintype R] (G : L × R → Bool) (l : L) : Finset R :=
  Finset.univ.filter fun r => G (l, r) = true

/-- Membership in `edgeFinset G`. -/
theorem mem_edgeFinset [Fintype L] [Fintype R] {G : L × R → Bool} {e : L × R} :
    e ∈ edgeFinset G ↔ G e = true := by
  simp [edgeFinset]

/-- Membership in `leftAdj G l`. -/
theorem mem_leftAdj [Fintype R] {G : L × R → Bool} {l : L} {r : R} :
    r ∈ leftAdj G l ↔ G (l, r) = true := by
  simp [leftAdj]

/-- The edge count of `G` equals the sum of left-vertex degrees `∑ l, |G.Adj[l]|`. -/
theorem card_edgeFinset_eq_sum_leftAdj [Fintype L] [Fintype R] (G : L × R → Bool) :
    (edgeFinset G).card = ∑ l : L, (leftAdj G l).card := by
  classical
  let emb : L → R ↪ L × R := fun l =>
    ⟨fun r => (l, r), fun _ _ h => (Prod.mk.inj h).2⟩
  have h : edgeFinset G = Finset.univ.biUnion fun l : L => (leftAdj G l).map (emb l) := by
    ext ⟨l, r⟩
    simp only [mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
      mem_leftAdj, true_and, emb]
    constructor
    · intro hG
      exact ⟨l, r, hG, rfl⟩
    · rintro ⟨l', r', hG, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hG
  rw [h, Finset.card_biUnion]
  · simp
  · intro l₁ _ l₂ _ hne
    change Disjoint ((leftAdj G l₁).map (emb l₁)) ((leftAdj G l₂).map (emb l₂))
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_map, emb] at he₁ he₂
    obtain ⟨_, _, rfl⟩ := he₁
    obtain ⟨_, _, heq⟩ := he₂
    exact hne (Prod.mk.inj heq).1.symm

/-- Characterization of edges in the equality subgraph `equalityGraph G w hL hR`. -/
theorem equalityGraph_eq_true_iff [Add α] {G : L × R → Bool} {w : L × R → α}
    {hL : L → α} {hR : R → α} {e : L × R} :
    equalityGraph G w hL hR e = true ↔ G e = true ∧ w e = hL e.1 + hR e.2 := by
  classical
  simp [equalityGraph]

/-- Inserting an edge into a matching adds its weight to `matchingWeight`. -/
theorem matchingWeight_insert [DecidableEq L] [DecidableEq R] [AddCommMonoid α]
    (w : L × R → α) {M : Finset (L × R)} {e : L × R} (he : e ∉ M) :
    matchingWeight w (insert e M) = w e + matchingWeight w M := by
  simp [matchingWeight, matchingCost, Finset.sum_insert he]

/-- Splitting out the weight of an edge `e ∈ M` from `matchingWeight`. -/
theorem add_matchingWeight_erase [DecidableEq L] [DecidableEq R] [AddCommMonoid α]
    (w : L × R → α) {M : Finset (L × R)} {e : L × R} (he : e ∈ M) :
    w e + matchingWeight w (M.erase e) = matchingWeight w M := by
  simp [matchingWeight, matchingCost, Finset.add_sum_erase M w he]

/-- Swapping coordinates of a matching preserves `matchingWeight` under swapped weights. -/
theorem matchingWeight_image_swap [DecidableEq L] [DecidableEq R] [AddCommMonoid α]
    (w : L × R → α) (M : Finset (R × L)) :
    matchingWeight w (M.image Prod.swap) = matchingWeight (fun e => w e.swap) M := by
  unfold matchingWeight matchingCost
  rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]

/-- Characterization of edges in `posEdges G w`. -/
theorem posEdges_eq_true_iff [Zero α] [LT α] {G : L × R → Bool} {w : L × R → α} {e : L × R} :
    posEdges G w e = true ↔ G e = true ∧ 0 < w e := by
  classical
  simp [posEdges]

/-- On positive edges of `G`, `paddedWeight G w` agrees with `w`. -/
theorem paddedWeight_eq_of_posEdges [Zero α] [LT α] {G : L × R → Bool} {w : L × R → α} {e : L × R}
    (he : posEdges G w e = true) : paddedWeight G w e = w e := by
  classical
  have h := posEdges_eq_true_iff.mp he
  simp [paddedWeight, h]

/-- Outside `posEdges G w`, `paddedWeight G w` is `0`. -/
theorem paddedWeight_eq_zero_of_not_posEdges [Zero α] [LT α] {G : L × R → Bool} {w : L × R → α}
    {e : L × R} (he : posEdges G w e = false) : paddedWeight G w e = 0 := by
  classical
  have h : ¬ (G e = true ∧ 0 < w e) := by
    intro h'
    have := posEdges_eq_true_iff.mpr h'
    rw [he] at this
    exact Bool.false_ne_true this
  simp [paddedWeight, h]

/-- `paddedWeight G w` is everywhere non-negative. -/
theorem paddedWeight_nonneg [AddCommGroup α] [LinearOrder α]
    (G : L × R → Bool) (w : L × R → α) (e : L × R) :
    0 ≤ paddedWeight G w e := by
  classical
  unfold paddedWeight
  split_ifs with h
  · exact le_of_lt h.2
  · exact le_rfl

/-- Every edge of `G` has weight at most its `paddedWeight`. -/
theorem le_paddedWeight_of_edge [AddCommGroup α] [LinearOrder α]
    {G : L × R → Bool} {w : L × R → α} {e : L × R} (he : G e = true) :
    w e ≤ paddedWeight G w e := by
  classical
  unfold paddedWeight
  split_ifs with h
  · exact le_rfl
  · exact not_lt.mp fun hpos => h ⟨he, hpos⟩

/-- Matchings are monotone in the edge set of the bipartite graph. -/
theorem isMatching_mono {G₁ G₂ : L × R → Bool} {M : Finset (L × R)}
    (hsub : ∀ e, G₁ e = true → G₂ e = true) (hM : IsMatching G₁ M) :
    IsMatching G₂ M :=
  ⟨fun e he => hsub e (hM.1 e he), hM.2.1, hM.2.2⟩

/-- Any subset of a matching is a matching. -/
theorem isMatching_subset {G : L × R → Bool} {M₁ M₂ : Finset (L × R)}
    (hsub : M₁ ⊆ M₂) (hM₂ : IsMatching G M₂) : IsMatching G M₁ :=
  ⟨fun e he => hM₂.1 e (hsub he),
   fun u v₁ v₂ h₁ h₂ => hM₂.2.1 u v₁ v₂ (hsub h₁) (hsub h₂),
   fun u₁ u₂ v h₁ h₂ => hM₂.2.2 u₁ u₂ v (hsub h₁) (hsub h₂)⟩

/-- Perfect matchings are monotone in the edge set of the bipartite graph. -/
theorem isPerfectMatching_mono [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    {G₁ G₂ : L × R → Bool} {M : Finset (L × R)}
    (hsub : ∀ e, G₁ e = true → G₂ e = true) (hM : IsPerfectMatching G₁ M) :
    IsPerfectMatching G₂ M :=
  ⟨isMatching_mono hsub hM.1, hM.2.1, hM.2.2⟩

/-- When `|L| = |R|`, every left-perfect matching is a perfect matching. -/
theorem isPerfectMatching_of_isLeftPerfectMatching_card_eq
    [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    {G : L × R → Bool} {M : Finset (L × R)}
    (hM : IsLeftPerfectMatching G M) (hcard : Fintype.card L = Fintype.card R) :
    IsPerfectMatching G M := by
  refine ⟨hM.1, hM.2, ?_⟩
  apply Finset.eq_univ_of_card
  rw [card_matchedRight hM.1, ← card_matchedLeft hM.1, hM.2, Finset.card_univ, hcard]

end CoreDefinitions

/-! ### Duality and Theorem 2.3.1 -/

section Duality

variable {L R α : Type*}

/-- Bridging `IsFeasibleLabeling` to `Cslib.Algorithms.Lean.MaxFlow.IsFeasiblePotential` via
weight negation. -/
theorem isFeasibleLabeling_iff_isFeasiblePotential_neg
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {G : L × R → Bool} {w : L × R → α} {hL : L → α} {hR : R → α} :
    IsFeasibleLabeling G w hL hR ↔
      IsFeasiblePotential G (fun e => -w e) (fun l => -hL l) (fun r => -hR r) := by
  constructor
  · intro hf l r hlr
    have h := neg_le_neg (hf l r hlr)
    simpa only [neg_add_rev, add_comm] using h
  · intro hf l r hlr
    have h := neg_le_neg (hf l r hlr)
    simpa only [neg_add_rev, neg_neg, add_comm] using h

/-- Weak duality for an arbitrary matching (`main.tex:276, 579`):
`w(M) ≤ ∑ l ∈ matchedLeft M, hL l + ∑ r ∈ matchedRight M, hR r`. -/
theorem weak_duality_matching [DecidableEq L] [DecidableEq R]
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {G : L × R → Bool} {w : L × R → α} {hL : L → α} {hR : R → α}
    {M : Finset (L × R)} (hM : IsMatching G M) (hf : IsFeasibleLabeling G w hL hR) :
    matchingWeight w M ≤ ∑ l ∈ matchedLeft M, hL l + ∑ r ∈ matchedRight M, hR r := by
  have hneg := hM.sum_matched_potential_le_cost
    (isFeasibleLabeling_iff_isFeasiblePotential_neg.mp hf)
  have h1 : ∑ l ∈ matchedLeft M, -hL l + ∑ r ∈ matchedRight M, -hR r =
      -(∑ l ∈ matchedLeft M, hL l + ∑ r ∈ matchedRight M, hR r) := by
    simp [Finset.sum_neg_distrib, neg_add_rev, add_comm]
  have h2 : matchingCost (fun e => -w e) M = -matchingWeight w M := by
    simp [matchingCost, Finset.sum_neg_distrib]
  rw [h1, h2] at hneg
  exact le_of_neg_le_neg hneg

/-- Weight of a tight matching equals the sum of potentials over its matched vertices. -/
theorem matchingWeight_eq_sum_matched_of_tight [DecidableEq L] [DecidableEq R] [AddCommMonoid α]
    {G : L × R → Bool} {w : L × R → α} {hL : L → α} {hR : R → α} {M : Finset (L × R)}
    (hM : IsMatching G M) (ht : ∀ e ∈ M, w e = hL e.1 + hR e.2) :
    matchingWeight w M = ∑ l ∈ matchedLeft M, hL l + ∑ r ∈ matchedRight M, hR r := by
  rw [matchingWeight, matchingCost, Finset.sum_congr rfl ht, hM.sum_potential_eq]

/-- **Theorem 2.3.1** (`main.tex:271`):
If `h = (hL, hR)` is a feasible vertex labeling of `G` and `M⋆` is a perfect matching in the
equality subgraph `G_h`, then `M⋆` is a maximum weight perfect matching (MWPM) in `G`, with
weight `∑ l, hL l + ∑ r, hR r`. -/
theorem theorem_2_3_1 [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {G : L × R → Bool} {w : L × R → α} {hL : L → α} {hR : R → α} {Mstar : Finset (L × R)}
    (hf : IsFeasibleLabeling G w hL hR)
    (hMstar : IsPerfectMatching (equalityGraph G w hL hR) Mstar) :
    IsMaxWeightPerfectMatching G w Mstar ∧
      matchingWeight w Mstar = ∑ l : L, hL l + ∑ r : R, hR r := by
  have hsub : ∀ e, equalityGraph G w hL hR e = true → G e = true :=
    fun _ he => (equalityGraph_eq_true_iff.mp he).1
  have hMstarG : IsPerfectMatching G Mstar := isPerfectMatching_mono hsub hMstar
  have htight : ∀ e ∈ Mstar, w e = hL e.1 + hR e.2 :=
    fun e he => (equalityGraph_eq_true_iff.mp (hMstar.1.1 e he)).2
  have hmin : IsMinCostPerfectMatching G (fun e => -w e) Mstar := by
    apply hMstarG.isMinCostPerfectMatching_of_tight
      (isFeasibleLabeling_iff_isFeasiblePotential_neg.mp hf)
    intro e he
    have := congrArg Neg.neg (htight e he)
    simpa only [neg_add_rev, add_comm] using this.symm
  refine ⟨⟨hMstarG, fun M' hM' => ?_⟩, ?_⟩
  · have hle := hmin.2 M' hM'
    simp only [matchingCost, Finset.sum_neg_distrib] at hle
    exact le_of_neg_le_neg hle
  · rw [matchingWeight_eq_sum_matched_of_tight hMstarG.1 htight, hMstarG.2.1, hMstarG.2.2]

/-- Algebraic duality certificate for **Theorem 3.3.1** (`main.tex:577–594`):
if `M` is a left-perfect matching in `G` whose edges are tight for a feasible labeling `(hL, hR)`
satisfying `hR r ≥ 0` for all `r` and `hR r = 0` for all unmatched `r`, then `M` is a maximum
weight left-perfect matching in `G`. -/
theorem isMaxWeightLeftPerfectMatching_of_tight [DecidableEq L] [DecidableEq R] [Fintype L]
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {G : L × R → Bool} {w : L × R → α} {hL : L → α} {hR : R → α} {M : Finset (L × R)}
    (hM : IsLeftPerfectMatching G M)
    (hf : IsFeasibleLabeling G w hL hR)
    (ht : ∀ e ∈ M, w e = hL e.1 + hR e.2)
    (hR_nonneg : ∀ r : R, 0 ≤ hR r)
    (hR_unmatched : ∀ r : R, r ∉ matchedRight M → hR r = 0) :
    IsMaxWeightLeftPerfectMatching G w M := by
  refine ⟨hM, fun M' hM' => ?_⟩
  have hsum_union : ∑ r ∈ matchedRight M' ∪ matchedRight M, hR r = ∑ r ∈ matchedRight M, hR r := by
    rw [← Finset.sum_sdiff Finset.subset_union_right]
    have hz : ∑ r ∈ (matchedRight M' ∪ matchedRight M) \ matchedRight M, hR r = 0 :=
      Finset.sum_eq_zero fun r hr => hR_unmatched r (Finset.mem_sdiff.mp hr).2
    rw [hz, zero_add]
  have hM'_le : ∑ r ∈ matchedRight M', hR r ≤ ∑ r ∈ matchedRight M, hR r := by
    rw [← hsum_union]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun r _ _ => hR_nonneg r
  calc matchingWeight w M'
      ≤ ∑ l ∈ matchedLeft M', hL l + ∑ r ∈ matchedRight M', hR r :=
        weak_duality_matching hM'.1 hf
    _ = ∑ l : L, hL l + ∑ r ∈ matchedRight M', hR r := by rw [hM'.2]
    _ ≤ ∑ l : L, hL l + ∑ r ∈ matchedRight M, hR r := add_le_add_right hM'_le _
    _ = ∑ l ∈ matchedLeft M, hL l + ∑ r ∈ matchedRight M, hR r := by rw [hM.2]
    _ = matchingWeight w M := (matchingWeight_eq_sum_matched_of_tight hM.1 ht).symm

/-- Non-negative MWM certificate for **Theorem 3.3.1** (`main.tex:565–594`):
if in addition `0 ≤ hL l` for every `l ∈ L`, then `M` maximizes weight among ALL matchings in `G`,
not only left-perfect ones. -/
theorem isMaxWeightMatching_of_tight_nonneg [DecidableEq L] [DecidableEq R] [Fintype L]
    [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {G : L × R → Bool} {w : L × R → α} {hL : L → α} {hR : R → α} {M : Finset (L × R)}
    (hM : IsLeftPerfectMatching G M)
    (hf : IsFeasibleLabeling G w hL hR)
    (ht : ∀ e ∈ M, w e = hL e.1 + hR e.2)
    (hL_nonneg : ∀ l : L, 0 ≤ hL l)
    (hR_nonneg : ∀ r : R, 0 ≤ hR r)
    (hR_unmatched : ∀ r : R, r ∉ matchedRight M → hR r = 0) :
    IsMaxWeightMatching G w M := by
  refine ⟨hM.1, fun M' hM' => ?_⟩
  have hsum_union : ∑ r ∈ matchedRight M' ∪ matchedRight M, hR r = ∑ r ∈ matchedRight M, hR r := by
    rw [← Finset.sum_sdiff Finset.subset_union_right]
    have hz : ∑ r ∈ (matchedRight M' ∪ matchedRight M) \ matchedRight M, hR r = 0 :=
      Finset.sum_eq_zero fun r hr => hR_unmatched r (Finset.mem_sdiff.mp hr).2
    rw [hz, zero_add]
  have hL_le : ∑ l ∈ matchedLeft M', hL l ≤ ∑ l : L, hL l :=
    Finset.sum_le_univ_sum_of_nonneg hL_nonneg
  have hR_le : ∑ r ∈ matchedRight M', hR r ≤ ∑ r ∈ matchedRight M, hR r := by
    rw [← hsum_union]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun r _ _ => hR_nonneg r
  calc matchingWeight w M'
      ≤ ∑ l ∈ matchedLeft M', hL l + ∑ r ∈ matchedRight M', hR r :=
        weak_duality_matching hM' hf
    _ ≤ ∑ l : L, hL l + ∑ r ∈ matchedRight M, hR r := add_le_add hL_le hR_le
    _ = ∑ l ∈ matchedLeft M, hL l + ∑ r ∈ matchedRight M, hR r := by rw [hM.2]
    _ = matchingWeight w M := (matchingWeight_eq_sum_matched_of_tight hM.1 ht).symm

end Duality

/-! ### Non-Positive Edge Removal and Zero-Weight Completion -/

section Reductions

variable {L R α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Removing non-positive edges (`main.tex:616, 731`): any MWM of `(posEdges G w, w)` is an MWM of
`(G, w)`. -/
theorem isMaxWeightMatching_of_posEdges {G : L × R → Bool} {w : L × R → α} {M : Finset (L × R)}
    (hM : IsMaxWeightMatching (posEdges G w) w M) :
    IsMaxWeightMatching G w M := by
  classical
  refine ⟨isMatching_mono (fun _ he => (posEdges_eq_true_iff.mp he).1) hM.1, fun M' hM' => ?_⟩
  let Mpos := M'.filter fun e => 0 < w e
  have hMpos : IsMatching (posEdges G w) Mpos := by
    refine ⟨fun e he => ?_,
      fun u v₁ v₂ h₁ h₂ => hM'.2.1 u v₁ v₂ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1,
      fun u₁ u₂ v h₁ h₂ => hM'.2.2 u₁ u₂ v (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1⟩
    have ⟨heM', hpos⟩ := Finset.mem_filter.mp he
    exact posEdges_eq_true_iff.mpr ⟨hM'.1 e heM', hpos⟩
  have hle : matchingWeight w M' ≤ matchingWeight w Mpos := by
    rw [matchingWeight, matchingCost, matchingWeight, matchingCost,
      ← Finset.sum_filter_add_sum_filter_not M' (fun e => 0 < w e)]
    have hnonpos : ∑ e ∈ M'.filter (fun e => ¬ 0 < w e), w e ≤ 0 :=
      Finset.sum_nonpos fun e he => not_lt.mp (Finset.mem_filter.mp he).2
    exact add_le_of_nonpos_right hnonpos
  exact hle.trans (hM.2 Mpos hMpos)

/-- Filtering a maximum weight matching of the zero-padded complete graph `(complete, paddedWeight)`
to positive edges of `G` yields a maximum weight matching of `(G, w)` (`main.tex:113, 565, 801`). -/
theorem isMaxWeightMatching_filter_posEdges_of_padded
    {G : L × R → Bool} {w : L × R → α} {M : Finset (L × R)}
    (hM : IsMaxWeightMatching (completeBipartite L R) (paddedWeight G w) M) :
    IsMaxWeightMatching G w (M.filter fun e => posEdges G w e = true) := by
  classical
  let Mfilt := M.filter fun e => posEdges G w e = true
  have hMfilt : IsMatching (posEdges G w) Mfilt := by
    refine ⟨fun e he => (Finset.mem_filter.mp he).2,
      fun u v₁ v₂ h₁ h₂ => hM.1.2.1 u v₁ v₂ (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1,
      fun u₁ u₂ v h₁ h₂ => hM.1.2.2 u₁ u₂ v (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1⟩
  have hwt_eq : matchingWeight w Mfilt = matchingWeight (paddedWeight G w) M := by
    have hsplit : matchingWeight (paddedWeight G w) M =
        ∑ e ∈ Mfilt, paddedWeight G w e +
          ∑ e ∈ M.filter (fun e => ¬ posEdges G w e = true), paddedWeight G w e := by
      rw [matchingWeight, matchingCost,
        ← Finset.sum_filter_add_sum_filter_not M (fun e => posEdges G w e = true)]
    have hzero : ∑ e ∈ M.filter (fun e => ¬ posEdges G w e = true), paddedWeight G w e = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hfalse : posEdges G w e = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp he).2
      exact paddedWeight_eq_zero_of_not_posEdges hfalse
    rw [hsplit, hzero, add_zero, matchingWeight, matchingCost]
    refine Finset.sum_congr rfl fun e he => ?_
    exact (paddedWeight_eq_of_posEdges (Finset.mem_filter.mp he).2).symm
  apply isMaxWeightMatching_of_posEdges
  refine ⟨hMfilt, fun M' hM' => ?_⟩
  have hM'_comp : IsMatching (completeBipartite L R) M' :=
    isMatching_mono (fun _ _ => rfl) hM'
  have hM'_wt : matchingWeight w M' = matchingWeight (paddedWeight G w) M' := by
    refine Finset.sum_congr rfl fun e he => ?_
    exact (paddedWeight_eq_of_posEdges (hM'.1 e he)).symm
  rw [hM'_wt, hwt_eq]
  exact hM.2 M' hM'_comp

end Reductions

/-! ### Augmenting Path Monotonicity (`main.tex:205–243, 347–355`) -/

section AugmentingPaths

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

/-- Augmenting a matching along an `M`-augmenting path never unmatches any left vertex. -/
theorem matchedLeft_subset_augment {M : Finset (L × R)} {p : List (L × R)} :
    matchedLeft M ⊆ matchedLeft (augment M p.toFinset) := by
  rw [matchedLeft_augment]
  exact Finset.subset_union_right

/-- Augmenting a matching along an `M`-augmenting path never unmatches any right vertex. -/
theorem matchedRight_subset_augment {G : L × R → Bool} {M : Finset (L × R)} {p : List (L × R)}
    (hM : IsMatching G M) (hp : IsAugmentingPath G M p) :
    matchedRight M ⊆ matchedRight (augment M p.toFinset) := by
  intro v hv
  obtain ⟨u, huv⟩ := mem_matchedRight.mp hv
  by_cases hu : u ∈ matchedLeft p.toFinset
  · have hv' : v ∈ matchedRight p.toFinset := (hp.compat_iff hM u v huv).mp hu
    obtain ⟨u', hu'⟩ := mem_matchedRight.mp hv'
    exact mem_matchedRight.mpr ⟨u', mem_augment.mpr (Or.inl hu')⟩
  · exact mem_matchedRight.mpr ⟨u, mem_augment.mpr (Or.inr ⟨huv, hu⟩)⟩

/-- Augmenting a matching along an `M`-augmenting path increases its cardinality by exactly `1`. -/
theorem card_augment_eq_add_one {G : L × R → Bool} {M : Finset (L × R)} {p : List (L × R)}
    (hM : IsMatching G M) (hp : IsAugmentingPath G M p) :
    (augment M p.toFinset).card = M.card + 1 := by
  rw [Cslib.Algorithms.Lean.MaxFlow.card_augment hM hp.isMatching_toFinset]
  obtain ⟨e₀, l, rfl⟩ := List.ne_nil_iff_exists_cons.mp hp.ne_nil
  have hdiff : matchedLeft (e₀ :: l).toFinset \ matchedLeft M = {e₀.1} := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hnotM⟩
      rcases hp.matchedLeft_toFinset_subset u hu with ⟨h, hh, rfl⟩ | hM'
      · exact congrArg Prod.fst (Option.some.inj (Option.mem_def.mp hh).symm)
      · exact absurd hM' hnotM
    · rintro rfl
      exact ⟨mem_matchedLeft.mpr ⟨e₀.2, by simp⟩, hp.head_free e₀ rfl⟩
  rw [hdiff, Finset.card_singleton]

end AugmentingPaths

/-! ### Single Dual-Update Invariants (`main.tex:319–337`) -/

section DualUpdate

variable {L R α : Type*} [DecidableEq L] [DecidableEq R]

/-- Updated left vertex labeling `h'` (`main.tex:321–328`): subtract `δ` on `TL`. -/
@[expose] def dualUpdateL [Sub α] (hL : L → α) (TL : Finset L) (δ : α) (l : L) : α :=
  if l ∈ TL then hL l - δ else hL l

/-- Updated right vertex labeling `h'` (`main.tex:321–328`): add `δ` on `TR`. -/
@[expose] def dualUpdateR [Add α] (hR : R → α) (TR : Finset R) (δ : α) (r : R) : α :=
  if r ∈ TR then hR r + δ else hR r

/-- Value of `dualUpdateL` on a vertex inside `TL`. -/
theorem dualUpdateL_of_mem [Sub α] (hL : L → α) {TL : Finset L} (δ : α) {l : L} (hl : l ∈ TL) :
    dualUpdateL hL TL δ l = hL l - δ := by
  simp [dualUpdateL, hl]

/-- Value of `dualUpdateL` on a vertex outside `TL`. -/
theorem dualUpdateL_of_notMem [Sub α] (hL : L → α) {TL : Finset L} (δ : α) {l : L} (hl : l ∉ TL) :
    dualUpdateL hL TL δ l = hL l := by
  simp [dualUpdateL, hl]

/-- Value of `dualUpdateR` on a vertex inside `TR`. -/
theorem dualUpdateR_of_mem [Add α] (hR : R → α) {TR : Finset R} (δ : α) {r : R} (hr : r ∈ TR) :
    dualUpdateR hR TR δ r = hR r + δ := by
  simp [dualUpdateR, hr]

/-- Value of `dualUpdateR` on a vertex outside `TR`. -/
theorem dualUpdateR_of_notMem [Add α] (hR : R → α) {TR : Finset R} (δ : α) {r : R} (hr : r ∉ TR) :
    dualUpdateR hR TR δ r = hR r := by
  simp [dualUpdateR, hr]

/-- First bullet (`main.tex:332`): for `l ∈ TL` and `r ∈ TR`, `l.h' + r.h' = l.h + r.h`. -/
theorem dualUpdate_sum_mem_mem [AddCommGroup α] (hL : L → α) (hR : R → α) (TL : Finset L)
    (TR : Finset R) (δ : α) {l : L} {r : R} (hl : l ∈ TL) (hr : r ∈ TR) :
    dualUpdateL hL TL δ l + dualUpdateR hR TR δ r = hL l + hR r := by
  simp only [dualUpdateL, dualUpdateR, hl, hr, ↓reduceIte]
  abel

/-- Second bullet (`main.tex:333`): for `l ∉ TL` and `r ∉ TR`, `l.h' + r.h' = l.h + r.h`. -/
theorem dualUpdate_sum_not_mem_not_mem [AddCommGroup α] (hL : L → α) (hR : R → α) (TL : Finset L)
    (TR : Finset R) (δ : α) {l : L} {r : R} (hl : l ∉ TL) (hr : r ∉ TR) :
    dualUpdateL hL TL δ l + dualUpdateR hR TR δ r = hL l + hR r := by
  simp only [dualUpdateL, dualUpdateR, hl, hr, ↓reduceIte]

/-- Fourth bullet (`main.tex:335`): for `l ∈ TL` and `r ∉ TR`,
`l.h' + r.h' = l.h + r.h - δ`. -/
theorem dualUpdate_sum_mem_not_mem [AddCommGroup α] (hL : L → α) (hR : R → α) (TL : Finset L)
    (TR : Finset R) (δ : α) {l : L} {r : R} (hl : l ∈ TL) (hr : r ∉ TR) :
    dualUpdateL hL TL δ l + dualUpdateR hR TR δ r = hL l + hR r - δ := by
  simp only [dualUpdateL, dualUpdateR, hl, hr, ↓reduceIte]
  abel

/-- Fifth bullet (`main.tex:336`): for `l ∉ TL` and `r ∈ TR`,
`l.h' + r.h' = l.h + r.h + δ`. -/
theorem dualUpdate_sum_not_mem_mem [AddCommGroup α] (hL : L → α) (hR : R → α) (TL : Finset L)
    (TR : Finset R) (δ : α) {l : L} {r : R} (hl : l ∉ TL) (hr : r ∈ TR) :
    dualUpdateL hL TL δ l + dualUpdateR hR TR δ r = hL l + hR r + δ := by
  simp only [dualUpdateL, dualUpdateR, hl, hr, ↓reduceIte]
  abel

/-- Dual update preserves feasibility (`main.tex:330`) provided `0 ≤ δ` and `δ ≤ l.h + r.h - w(l,r)`
across the cut `TL × TRᶜ`. -/
theorem dualUpdate_feasible [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {G : L × R → Bool} {w : L × R → α} {hL : L → α} {hR : R → α}
    {TL : Finset L} {TR : Finset R} {δ : α}
    (hf : IsFeasibleLabeling G w hL hR)
    (hδ_nonneg : 0 ≤ δ)
    (hδ_le : ∀ l ∈ TL, ∀ r, r ∉ TR → G (l, r) = true → δ ≤ hL l + hR r - w (l, r)) :
    IsFeasibleLabeling G w (dualUpdateL hL TL δ) (dualUpdateR hR TR δ) := by
  intro l r hlr
  by_cases hl : l ∈ TL <;> by_cases hr : r ∈ TR
  · rw [dualUpdate_sum_mem_mem _ _ _ _ _ hl hr]
    exact hf l r hlr
  · rw [dualUpdate_sum_mem_not_mem _ _ _ _ _ hl hr]
    have h := hδ_le l hl r hr hlr
    rw [le_sub_iff_add_le, add_comm]
    exact le_sub_iff_add_le.mp h
  · rw [dualUpdate_sum_not_mem_mem _ _ _ _ _ hl hr]
    exact le_add_of_le_of_nonneg (hf l r hlr) hδ_nonneg
  · rw [dualUpdate_sum_not_mem_not_mem _ _ _ _ _ hl hr]
    exact hf l r hlr

/-- Third bullet (`main.tex:334`): every matched edge remaining within `(TL × TR) ∪ (TLᶜ × TRᶜ)`
stays tight after a dual update. -/
theorem dualUpdate_tight_matched [AddCommGroup α] {w : L × R → α} {hL : L → α} {hR : R → α}
    {TL : Finset L} {TR : Finset R} {δ : α} {M : Finset (L × R)}
    (ht : ∀ e ∈ M, w e = hL e.1 + hR e.2)
    (hcompat : ∀ e ∈ M, e.1 ∈ TL ↔ e.2 ∈ TR) :
    ∀ e ∈ M, w e = dualUpdateL hL TL δ e.1 + dualUpdateR hR TR δ e.2 := by
  intro e he
  by_cases hl : e.1 ∈ TL
  · have hr : e.2 ∈ TR := (hcompat e he).mp hl
    rw [dualUpdate_sum_mem_mem _ _ _ _ _ hl hr]
    exact ht e he
  · have hr : e.2 ∉ TR := fun hr => hl ((hcompat e he).mpr hr)
    rw [dualUpdate_sum_not_mem_not_mem _ _ _ _ _ hl hr]
    exact ht e he

/-- Fifth bullet strictness (`main.tex:336`): when `0 < δ`, every edge in `TLᶜ × TR` leaves
`E_h'`. -/
theorem dualUpdate_not_tight_revCrossing [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {G : L × R → Bool} {w : L × R → α} {hL : L → α} {hR : R → α}
    {TL : Finset L} {TR : Finset R} {δ : α}
    (hf : IsFeasibleLabeling G w hL hR) (hδ_pos : 0 < δ)
    {l : L} {r : R} (hl : l ∉ TL) (hr : r ∈ TR) (hlr : G (l, r) = true) :
    w (l, r) < dualUpdateL hL TL δ l + dualUpdateR hR TR δ r := by
  rw [dualUpdate_sum_not_mem_mem _ _ _ _ _ hl hr]
  exact lt_add_of_le_of_pos (hf l r hlr) hδ_pos

end DualUpdate

end Papers.arxiv_2502_20889
