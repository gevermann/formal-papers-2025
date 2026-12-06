module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukrit Chakraborty, Prasanta Choudhury,
   Arindam Mukherjee, "Shortest Paths in a Weighted Simplicial Complex", arXiv:2506.12921v1,
   https://arxiv.org/abs/2506.12921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12921.Algorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Paper Examples and Joint Non-Vacuity Witnesses

This file verifies the concrete examples illustrated in Figures 1, 3, 4, and 5 of Chakraborty,
Choudhury, and Mukherjee, *Shortest Paths in a Weighted Simplicial Complex* (`arXiv:2506.12921v1`),
together with a genuine `2`-cycle witness and an intended-domain joint non-vacuity witness for
Theorem 1:

- **Figure 1** (`fig1Complex`): full `2`-simplex on `Fin 3`, verifying `dimension = 2`.
- **Figure 3** (`fig3Complex`): `2`-complex on `Fin 5` with three `2`-simplices sharing the edge
  `{1, 2}` (1-indexed `{2, 3}`), verifying `deg({1, 2}) = 3` and `|S_{1,2}| = 6 = 2 * 3`.
- **Figure 4** (`fig4Complex`, `fig4Path`): the length-`5` `2`-path
  `({1,2}, {2,6}, {5,6}, {5,10}, {10,11}, {11,13})` (0-indexed on `Fin 14`), verified to satisfy
  `IsDPath`.
- **Figure 5** (`fig5WeightedComplex`): the weighted `2`-complex on `Fin 7` (1-indexed `{1..7}`)
  with weights `w({1,2,3}) = 2`, `w({2,3,5}) = 3`, `w({3,4,5}) = 5`, `w({2,5,6}) = 7`, and
  `w({4,5,7}) = 4` (as annotated inside the diagram and summed `2 + 3 + 5 + 4 = 14`), verifying
  that both `weightedDist` and `runDijkstra` return `14` from `{1, 3}` to `{4, 7}` and `⊤` for
  the unreachable `1`-simplex `{1, 7}`.
- **Genuine `2`-cycle** (`exists_twoCycle`): a length-`3` `2`-cycle on `Fin 4` with three distinct
  edges and three distinct triangles, establishing non-vacuity of `IsDCycle`.
-/

public section

namespace Papers.arxiv_2506_12921

section Figure1

/-- The `2`-simplex complex of Figure 1 (`fig:finite-abstract-simplicial-complex-example`) on
vertex set `Fin 3` (representing `{1, 2, 3}`). -/
def fig1Complex : AbstractSimplicialComplex (Fin 3) :=
  completeSkeletonComplex 2 (by omega) ({Finset.univ} : Set (Finset (Fin 3))) (by
    intro τ hτ
    rw [Set.mem_singleton_iff.mp hτ]
    decide)

/-- Figure 1's complex has dimension `2`. -/
theorem fig1Complex_dimension : fig1Complex.dimension = (2 : WithBot ℕ∞) :=
  dimension_completeSkeletonComplex_eq (by omega) _ ⟨Finset.univ, Set.mem_singleton _⟩

end Figure1

section Figure3

private def fig3Triangles : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}, {1, 2, 3}, {1, 2, 4}}

private theorem fig3Triangles_card : ∀ τ ∈ (fig3Triangles : Set (Finset (Fin 5))), τ.card = 3 := by
  intro τ hτ
  have hmem : τ ∈ fig3Triangles := Finset.mem_coe.mp hτ
  simp only [fig3Triangles, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> decide

/-- The `2`-complex of Figure 3 (`fig:degree-set-of-neighbours-example`) on `Fin 5` (representing
`{1, 2, 3, 4, 5}` shifted by `-1`), with `2`-simplices `{0, 1, 2}`, `{1, 2, 3}`, `{1, 2, 4}`. -/
def fig3Complex : AbstractSimplicialComplex (Fin 5) :=
  completeSkeletonComplex 2 (by omega) (fig3Triangles : Set (Finset (Fin 5))) fig3Triangles_card

/-- The `1`-simplex `{1, 2}` (representing `{2, 3}`) in Figure 3. -/
def fig3Edge : SimplexOfDim fig3Complex (2 - 1) :=
  ⟨{1, 2}, mem_completeSkeletonComplex.mpr (Or.inl ⟨by decide, by decide⟩), by decide⟩

/-- In Figure 3, `deg({2, 3}) = 3`. -/
theorem fig3_degree : degree fig3Complex 2 fig3Edge = 3 := by
  rw [degree_eq_sum_indicator fig3Complex (by omega)]
  have hks : kSimplices fig3Complex 2 = fig3Triangles := by
    ext τ
    change τ ∈ kSimplices (completeSkeletonComplex 2 (by omega)
      (fig3Triangles : Set (Finset (Fin 5))) fig3Triangles_card) 2 ↔ τ ∈ fig3Triangles
    rw [mem_kSimplices_completeSkeletonComplex (by omega) _ fig3Triangles_card, Finset.mem_coe]
  rw [hks]
  change ∑ τ ∈ fig3Triangles, (if ({1, 2} : Finset (Fin 5)) ⊂ τ then 1 else 0) = 3
  decide

/-- In Figure 3, `|S_{2,3}| = 6 = 2 * deg({2, 3})`. -/
theorem fig3_card_neighborSet : (neighborSet fig3Complex 2 fig3Edge).card = 6 := by
  rw [card_neighborSet_eq_mul_degree fig3Complex (by omega), fig3_degree]

end Figure3

section Figure4

private def fig4Triangles : Finset (Finset (Fin 14)) :=
  {{0, 1, 5}, {0, 5, 6}, {1, 2, 4}, {1, 4, 5}, {4, 5, 9}, {5, 8, 9}, {4, 9, 10}, {9, 10, 12}}

private theorem fig4Triangles_card :
    ∀ τ ∈ (fig4Triangles : Set (Finset (Fin 14))), τ.card = 3 := by
  intro τ hτ
  have hmem : τ ∈ fig4Triangles := Finset.mem_coe.mp hτ
  simp only [fig4Triangles, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The `2`-complex of Figure 4 (`fig:2-path-in-a-complex`) on `Fin 14` (representing `{1..14}`
shifted by `-1`). -/
def fig4Complex : AbstractSimplicialComplex (Fin 14) :=
  completeSkeletonComplex 2 (by omega) (fig4Triangles : Set (Finset (Fin 14))) fig4Triangles_card

/-- Constructor for a `1`-simplex `{a, b}` in `fig4Complex`. -/
def mkFig4Edge (a b : Fin 14) (hne : a ≠ b) : SimplexOfDim fig4Complex (2 - 1) :=
  ⟨{a, b}, mem_completeSkeletonComplex.mpr
    (Or.inl ⟨Finset.insert_nonempty _ _, by rw [Finset.card_pair hne]⟩),
    by rw [Finset.card_pair hne]⟩

private theorem fig4_adj (a b c d : Fin 14) (h1 : a ≠ b) (h2 : c ≠ d)
    (hmem : ({a, b} ∪ {c, d} : Finset (Fin 14)) ∈ fig4Triangles)
    (hcard : ({a, b} ∪ {c, d} : Finset (Fin 14)).card = 3) :
    (neighborGraph fig4Complex 2 (by omega)).Adj (mkFig4Edge a b h1) (mkFig4Edge c d h2) := by
  rw [neighborGraph_adj, isNeighbor_iff]
  exact ⟨mem_completeSkeletonComplex.mpr (Or.inr (Finset.mem_coe.mpr hmem)), hcard⟩

/-- The `2`-path `P = ({1,2}, {2,6}, {5,6}, {5,10}, {10,11}, {11,13})` of Figure 4
(0-indexed on `Fin 14`). -/
def fig4Path :
    (neighborGraph fig4Complex 2 (by omega)).Walk
      (mkFig4Edge 0 1 (by decide)) (mkFig4Edge 10 12 (by decide)) :=
  .cons (fig4_adj 0 1 1 5 (by decide) (by decide) (by decide) (by decide)) <|
  .cons (fig4_adj 1 5 4 5 (by decide) (by decide) (by decide) (by decide)) <|
  .cons (fig4_adj 4 5 4 9 (by decide) (by decide) (by decide) (by decide)) <|
  .cons (fig4_adj 4 9 9 10 (by decide) (by decide) (by decide) (by decide)) <|
  .cons (fig4_adj 9 10 10 12 (by decide) (by decide) (by decide) (by decide)) .nil

/-- Figure 4's `P` is a genuine `2`-path of length `5` (all six `1`-simplices and all five
`2`-simplices are pairwise distinct). -/
theorem fig4Path_isDPath : IsDPath fig4Path ∧ fig4Path.length = 5 := by
  refine ⟨⟨SimpleGraph.Walk.IsPath.mk' ?_, ?_⟩, rfl⟩
  · have hmap : (fig4Path.support.map Subtype.val).Nodup := by
      change ([({0, 1} : Finset (Fin 14)), {1, 5}, {4, 5}, {4, 9}, {9, 10}, {10, 12}]).Nodup
      decide
    exact List.Nodup.of_map Subtype.val hmap
  · have hmap : ((dSimplicesOfWalk fig4Path).map Subtype.val).Nodup := by
      have heq : (dSimplicesOfWalk fig4Path).map Subtype.val =
          [({0, 1} : Finset (Fin 14)) ∪ {1, 5}, {1, 5} ∪ {4, 5}, {4, 5} ∪ {4, 9},
           {4, 9} ∪ {9, 10}, {9, 10} ∪ {10, 12}] := by
        dsimp only [fig4Path]
        simp only [dSimplicesOfWalk_cons, dSimplicesOfWalk_nil, List.map_cons, List.map_nil,
          IsNeighbor.toDSimplex_val]
        rfl
      rw [heq]
      decide
    exact List.Nodup.of_map Subtype.val hmap

end Figure4

section Figure5

private def fig5Triangles : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {1, 2, 4}, {2, 3, 4}, {1, 4, 5}, {3, 4, 6}}

private theorem fig5Triangles_card :
    ∀ τ ∈ (fig5Triangles : Set (Finset (Fin 7))), τ.card = 3 := by
  intro τ hτ
  have hmem : τ ∈ fig5Triangles := Finset.mem_coe.mp hτ
  simp only [fig5Triangles, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The underlying `2`-complex of Figure 5 (`fig:algorithm-example`) on `Fin 7` (representing
`{1..7}` shifted by `-1`). -/
def fig5Complex : AbstractSimplicialComplex (Fin 7) :=
  completeSkeletonComplex 2 (by omega) (fig5Triangles : Set (Finset (Fin 7))) fig5Triangles_card

/-- Weight function on `Finset (Fin 7)` for Figure 5 (`fig:algorithm-example`). -/
def fig5WeightFn (τ : Finset (Fin 7)) : ℝ :=
  if τ = {0, 1, 2} then 2
  else if τ = {1, 2, 4} then 3
  else if τ = {2, 3, 4} then 5
  else if τ = {1, 4, 5} then 7
  else if τ = {3, 4, 6} then 4
  else 0

/-- The weighted `2`-complex of Figure 5 (`fig:algorithm-example`), using the diagram interior
weights `w({1,2,3}) = 2`, `w({2,3,5}) = 3`, `w({3,4,5}) = 5`, `w({2,5,6}) = 7`, and
`w({4,5,7}) = 4` matching the paper's trace `d_w({1,3}, {4,7}) = 2 + 3 + 5 + 4 = 14`. -/
abbrev fig5WeightedComplex : WeightedDComplex (Fin 7) 2 :=
  ⟨fig5Complex, fun τ => fig5WeightFn τ.1⟩

/-- Figure 5's weight function is nonnegative. -/
theorem fig5WeightedComplex_nonneg : fig5WeightedComplex.NonnegWeight := by
  rw [WeightedDComplex.nonnegWeight_iff]
  intro τ
  change 0 ≤ fig5WeightFn τ.1
  unfold fig5WeightFn
  split_ifs <;> norm_num

private def mkFig5Edge (a b : Fin 7) (hne : a ≠ b) : SimplexOfDim fig5Complex (2 - 1) :=
  ⟨{a, b}, mem_completeSkeletonComplex.mpr
    (Or.inl ⟨Finset.insert_nonempty _ _, by rw [Finset.card_pair hne]⟩),
    by rw [Finset.card_pair hne]⟩

/-- The starting `1`-simplex `{1, 3}` (0-indexed `{0, 2}`) of Figure 5. -/
def fig5Source : SimplexOfDim fig5Complex (2 - 1) := mkFig5Edge 0 2 (by decide)

/-- The target `1`-simplex `{4, 7}` (0-indexed `{3, 6}`) of Figure 5. -/
def fig5Target : SimplexOfDim fig5Complex (2 - 1) := mkFig5Edge 3 6 (by decide)

/-- An unreachable `1`-simplex `{1, 7}` (0-indexed `{0, 6}`) in Figure 5. -/
def fig5Unreachable : SimplexOfDim fig5Complex (2 - 1) := mkFig5Edge 0 6 (by decide)

/-- Dual shortest-path potential on `Finset (Fin 7)` matching Figure 5's exact distances from
`{0, 2}` (`{1, 3}`). -/
private def fig5Potential (s : Finset (Fin 7)) : WithTop ℝ :=
  if s = {0, 2} then (0 : ℝ)
  else if s = {0, 1} ∨ s = {1, 2} then (2 : ℝ)
  else if s = {1, 4} ∨ s = {2, 4} then (5 : ℝ)
  else if s = {2, 3} ∨ s = {3, 4} then (10 : ℝ)
  else if s = {1, 5} ∨ s = {4, 5} then (12 : ℝ)
  else if s = {3, 6} ∨ s = {4, 6} then (14 : ℝ)
  else ⊤

/-- Every `2`-element subset of a `3`-element set `{a, b, c}` equals `{a, b}`, `{a, c}`, or
`{b, c}`. -/
private theorem pair_eq_of_subset_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {s : Finset α}
    (hsub : s ⊆ {a, b, c}) (hcard : s.card = 2) :
    s = {a, b} ∨ s = {a, c} ∨ s = {b, c} := by
  have htri : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have hdiff : ({a, b, c} \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, htri, hcard]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
  have hx_mem : x ∈ ({a, b, c} : Finset α) \ s := hx ▸ Finset.mem_singleton_self x
  obtain ⟨hxtri, hxs⟩ := Finset.mem_sdiff.mp hx_mem
  have hs_erase : s = ({a, b, c} : Finset α).erase x := by
    ext y
    simp only [Finset.mem_erase]
    constructor
    · intro hy
      exact ⟨fun hyx => hxs (hyx ▸ hy), hsub hy⟩
    · rintro ⟨hyx, hyt⟩
      by_contra hys
      have : y ∈ ({x} : Finset α) := hx ▸ Finset.mem_sdiff.mpr ⟨hyt, hys⟩
      exact hyx (Finset.mem_singleton.mp this)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxtri
  rcases hxtri with rfl | rfl | rfl
  · right; right; rw [hs_erase]; ext y; simp only [Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]; grind
  · right; left; rw [hs_erase]; ext y; simp only [Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]; grind
  · left; rw [hs_erase]; ext y; simp only [Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton]; grind

private theorem fig5Potential_step {u v : SimplexOfDim fig5Complex (2 - 1)}
    (h : IsNeighbor fig5Complex 2 u v) :
    fig5Potential v.1 ≤ fig5Potential u.1 + (fig5WeightedComplex.weight h.toDSimplex : ℝ) := by
  have hmem : u.1 ∪ v.1 ∈ fig5Triangles := by
    have h1 := (isNeighbor_iff.mp h).1
    have h2 := (isNeighbor_iff.mp h).2
    rcases mem_completeSkeletonComplex.mp h1 with ⟨_, hle⟩ | htri
    · omega
    · exact Finset.mem_coe.mp htri
  have hu_sub : u.1 ⊆ u.1 ∪ v.1 := Finset.subset_union_left
  have hv_sub : v.1 ⊆ u.1 ∪ v.1 := Finset.subset_union_right
  have hu_card : u.1.card = 2 := u.2.2
  have hv_card : v.1.card = 2 := v.2.2
  have hw_eq : fig5WeightedComplex.weight h.toDSimplex = fig5WeightFn (u.1 ∪ v.1) := by
    change fig5WeightFn h.toDSimplex.1 = fig5WeightFn (u.1 ∪ v.1)
    rw [IsNeighbor.toDSimplex_val]
  rw [hw_eq]
  simp only [fig5Triangles, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with heq | heq | heq | heq | heq
  · rw [heq] at hu_sub hv_sub ⊢
    rcases pair_eq_of_subset_triple (by decide) (by decide) (by decide) hu_sub hu_card with
        hu | hu | hu <;>
      rcases pair_eq_of_subset_triple (by decide) (by decide) (by decide) hv_sub hv_card with
        hv | hv | hv <;>
    · rw [hu, hv]; simp +decide only [fig5Potential, fig5WeightFn, ↓reduceIte]
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num
  · rw [heq] at hu_sub hv_sub ⊢
    rcases pair_eq_of_subset_triple (by decide) (by decide) (by decide) hu_sub hu_card with
        hu | hu | hu <;>
      rcases pair_eq_of_subset_triple (by decide) (by decide) (by decide) hv_sub hv_card with
        hv | hv | hv <;>
    · rw [hu, hv]; simp +decide only [fig5Potential, fig5WeightFn, ↓reduceIte]
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num
  · rw [heq] at hu_sub hv_sub ⊢
    rcases pair_eq_of_subset_triple (by decide) (by decide) (by decide) hu_sub hu_card with
        hu | hu | hu <;>
      rcases pair_eq_of_subset_triple (by decide) (by decide) (by decide) hv_sub hv_card with
        hv | hv | hv <;>
    · rw [hu, hv]; simp +decide only [fig5Potential, fig5WeightFn, ↓reduceIte]
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num
  · rw [heq] at hu_sub hv_sub ⊢
    rcases pair_eq_of_subset_triple (by decide) (by decide) (by decide) hu_sub hu_card with
        hu | hu | hu <;>
      rcases pair_eq_of_subset_triple (by decide) (by decide) (by decide) hv_sub hv_card with
        hv | hv | hv <;>
    · rw [hu, hv]; simp +decide only [fig5Potential, fig5WeightFn, ↓reduceIte]
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num
  · rw [heq] at hu_sub hv_sub ⊢
    rcases pair_eq_of_subset_triple (by decide) (by decide) (by decide) hu_sub hu_card with
        hu | hu | hu <;>
      rcases pair_eq_of_subset_triple (by decide) (by decide) (by decide) hv_sub hv_card with
        hv | hv | hv <;>
    · rw [hu, hv]; simp +decide only [fig5Potential, fig5WeightFn, ↓reduceIte]
      rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num

private theorem fig5Potential_walk {u v : SimplexOfDim fig5Complex (2 - 1)}
    (p : (neighborGraph fig5Complex 2 (by omega)).Walk u v) :
    fig5Potential v.1 ≤ fig5Potential u.1 + (walkWeight fig5WeightedComplex (by omega) p : ℝ) := by
  induction p with
  | nil => simp only [walkWeight_nil, WithTop.coe_zero, add_zero, le_refl]
  | @cons a b c hab q ih =>
    have hstep := fig5Potential_step (neighborGraph_adj.mp hab)
    calc
      fig5Potential c.1 ≤
          fig5Potential b.1 + (walkWeight fig5WeightedComplex (by omega) q : ℝ) := ih
      _ ≤ (fig5Potential a.1 +
            (fig5WeightedComplex.weight (neighborGraph_adj.mp hab).toDSimplex : ℝ)) +
            (walkWeight fig5WeightedComplex (by omega) q : ℝ) := add_le_add_left hstep _
      _ = fig5Potential a.1 + (walkWeight fig5WeightedComplex (by omega) (.cons hab q) : ℝ) := by
        rw [walkWeight_cons, WithTop.coe_add, add_assoc]

private theorem fig5_adj (a b c d : Fin 7) (h1 : a ≠ b) (h2 : c ≠ d)
    (hmem : ({a, b} ∪ {c, d} : Finset (Fin 7)) ∈ fig5Triangles)
    (hcard : ({a, b} ∪ {c, d} : Finset (Fin 7)).card = 3) :
    (neighborGraph fig5Complex 2 (by omega)).Adj (mkFig5Edge a b h1) (mkFig5Edge c d h2) := by
  rw [neighborGraph_adj, isNeighbor_iff]
  exact ⟨mem_completeSkeletonComplex.mpr (Or.inr (Finset.mem_coe.mpr hmem)), hcard⟩

/-- **Figure 5 verification** (`fig:algorithm-example`, `main.tex:757`):
both `weightedDist` and `runDijkstra` evaluate `d_w({1, 3}, {4, 7}) = 14`, while the unreachable
`1`-simplex `{1, 7}` receives distance `∞` (`⊤`). -/
theorem fig5_algorithm_example :
    weightedDist fig5WeightedComplex (by omega) fig5Source fig5Target = (14 : ℝ) ∧
    (runDijkstra fig5WeightedComplex fig5Source).dist fig5Target = (14 : ℝ) ∧
    (runDijkstra fig5WeightedComplex fig5Source).dist fig5Unreachable = ⊤ := by
  let hpath : (neighborGraph fig5Complex 2 (by omega)).Walk fig5Source fig5Target :=
    .cons (fig5_adj 0 2 1 2 (by decide) (by decide) (by decide) (by decide)) <|
    .cons (fig5_adj 1 2 2 4 (by decide) (by decide) (by decide) (by decide)) <|
    .cons (fig5_adj 2 4 3 4 (by decide) (by decide) (by decide) (by decide)) <|
    .cons (fig5_adj 3 4 3 6 (by decide) (by decide) (by decide) (by decide)) .nil
  have hw_path : walkWeight fig5WeightedComplex (by omega) hpath = 14 := by
    change walkWeight fig5WeightedComplex (by omega)
      (.cons (fig5_adj 0 2 1 2 (by decide) (by decide) (by decide) (by decide)) <|
       .cons (fig5_adj 1 2 2 4 (by decide) (by decide) (by decide) (by decide)) <|
       .cons (fig5_adj 2 4 3 4 (by decide) (by decide) (by decide) (by decide)) <|
       .cons (fig5_adj 3 4 3 6 (by decide) (by decide) (by decide) (by decide)) .nil) = 14
    rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_nil]
    change fig5WeightFn _ + (fig5WeightFn _ + (fig5WeightFn _ + (fig5WeightFn _ + 0))) = 14
    simp only [IsNeighbor.toDSimplex_val]
    change fig5WeightFn ({0, 2} ∪ {1, 2}) + (fig5WeightFn ({1, 2} ∪ {2, 4}) +
      (fig5WeightFn ({2, 4} ∪ {3, 4}) + (fig5WeightFn ({3, 4} ∪ {3, 6}) + 0))) = 14
    simp +decide only [fig5WeightFn, ↓reduceIte]
    norm_num
  have hle : weightedDist fig5WeightedComplex (by omega) fig5Source fig5Target ≤ (14 : ℝ) := by
    rw [← hw_path]
    exact weightedDist_le_walk fig5WeightedComplex_nonneg hpath
  have hge : ((14 : ℝ) : WithTop ℝ) ≤
      weightedDist fig5WeightedComplex (by omega) fig5Source fig5Target := by
    have hfin : weightedDist fig5WeightedComplex (by omega) fig5Source fig5Target < ⊤ :=
      lt_of_le_of_lt hle (WithTop.coe_lt_top _)
    obtain ⟨p, hp⟩ := exists_shortest_dPath hfin
    have hpot := fig5Potential_walk p.1
    have hsrc : fig5Potential fig5Source.1 = (0 : ℝ) := by
      change fig5Potential ({0, 2} : Finset (Fin 7)) = (0 : ℝ)
      simp +decide only [fig5Potential, ↓reduceIte]
    have htgt : fig5Potential fig5Target.1 = (14 : ℝ) := by
      change fig5Potential ({3, 6} : Finset (Fin 7)) = (14 : ℝ)
      simp +decide only [fig5Potential, ↓reduceIte]
    rw [hsrc, htgt, WithTop.coe_zero, zero_add, hp] at hpot
    exact hpot
  have hdist : weightedDist fig5WeightedComplex (by omega) fig5Source fig5Target = (14 : ℝ) :=
    le_antisymm hle hge
  have hunreach : weightedDist fig5WeightedComplex (by omega) fig5Source fig5Unreachable = ⊤ := by
    by_contra hne
    obtain ⟨p, _⟩ := exists_shortest_dPath (lt_top_iff_ne_top.mpr hne)
    have hpot := fig5Potential_walk p.1
    have hsrc : fig5Potential fig5Source.1 = (0 : ℝ) := by
      change fig5Potential ({0, 2} : Finset (Fin 7)) = (0 : ℝ)
      simp +decide only [fig5Potential, ↓reduceIte]
    have htop : fig5Potential fig5Unreachable.1 = ⊤ := by
      change fig5Potential ({0, 6} : Finset (Fin 7)) = ⊤
      decide
    rw [hsrc, htop, WithTop.coe_zero, zero_add] at hpot
    exact (not_le_of_gt (WithTop.coe_lt_top (walkWeight fig5WeightedComplex (by omega) p.1))) hpot
  refine ⟨hdist, ?_, ?_⟩
  · rw [runDijkstra_correct fig5WeightedComplex_nonneg (hd := by omega), hdist]
  · rw [runDijkstra_correct fig5WeightedComplex_nonneg (hd := by omega), hunreach]

end Figure5

section TwoCycleAndNonVacuity

private def cycle2Triangles : Finset (Finset (Fin 4)) :=
  {{0, 1, 2}, {0, 2, 3}, {0, 1, 3}}

private theorem cycle2Triangles_card :
    ∀ τ ∈ (cycle2Triangles : Set (Finset (Fin 4))), τ.card = 3 := by
  intro τ hτ
  have hmem : τ ∈ cycle2Triangles := Finset.mem_coe.mp hτ
  simp only [cycle2Triangles, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> decide

/-- Non-vacuity of `IsDCycle`: there exists a genuine `2`-cycle of length `3` (three distinct
`1`-simplices and three distinct `2`-simplices) in a complete-skeleton `2`-complex on `Fin 4`. -/
theorem exists_twoCycle :
    ∃ (K : AbstractSimplicialComplex (Fin 4)) (σ : SimplexOfDim K (2 - 1))
      (p : (neighborGraph K 2 (by omega)).Walk σ σ),
      IsCompleteSkeletonDComplex K 2 ∧ IsDCycle p ∧ p.length = 3 := by
  let K := completeSkeletonComplex 2 (by omega)
    (cycle2Triangles : Set (Finset (Fin 4))) cycle2Triangles_card
  let mkE : ∀ (a b : Fin 4), a ≠ b → SimplexOfDim K (2 - 1) := fun a b hne =>
    ⟨{a, b}, mem_completeSkeletonComplex.mpr
      (Or.inl ⟨Finset.insert_nonempty _ _, by rw [Finset.card_pair hne]⟩),
      by rw [Finset.card_pair hne]⟩
  have hadj : ∀ (a b c d : Fin 4) (h1 : a ≠ b) (h2 : c ≠ d),
      ({a, b} ∪ {c, d} : Finset (Fin 4)) ∈ cycle2Triangles →
      ({a, b} ∪ {c, d} : Finset (Fin 4)).card = 3 →
      (neighborGraph K 2 (by omega)).Adj (mkE a b h1) (mkE c d h2) := by
    intro a b c d h1 h2 hm hc
    rw [neighborGraph_adj, isNeighbor_iff]
    exact ⟨mem_completeSkeletonComplex.mpr (Or.inr (Finset.mem_coe.mpr hm)), hc⟩
  let σ0 := mkE 0 1 (by decide)
  let p : (neighborGraph K 2 (by omega)).Walk σ0 σ0 :=
    .cons (hadj 0 1 0 2 (by decide) (by decide) (by decide) (by decide)) <|
    .cons (hadj 0 2 0 3 (by decide) (by decide) (by decide) (by decide)) <|
    .cons (hadj 0 3 0 1 (by decide) (by decide) (by decide) (by decide)) .nil
  refine ⟨K, σ0, p, isCompleteSkeletonDComplex_completeSkeletonComplex (by omega) _ _, ?_, rfl⟩
  refine ⟨(fun h => by have hl := congrArg SimpleGraph.Walk.length h; simp [p] at hl), ?_, ?_⟩
  · have hmap : (p.support.tail.map Subtype.val).Nodup := by
      change ([({0, 2} : Finset (Fin 4)), {0, 3}, {0, 1}]).Nodup
      decide
    exact List.Nodup.of_map Subtype.val hmap
  · have hmap : ((dSimplicesOfWalk p).map Subtype.val).Nodup := by
      have heq : (dSimplicesOfWalk p).map Subtype.val =
          [({0, 1} : Finset (Fin 4)) ∪ {0, 2}, {0, 2} ∪ {0, 3}, {0, 3} ∪ {0, 1}] := by
        dsimp only [p]
        simp only [dSimplicesOfWalk_cons, dSimplicesOfWalk_nil, List.map_cons, List.map_nil,
          IsNeighbor.toDSimplex_val]
        rfl
      rw [heq]
      decide
    exact List.Nodup.of_map Subtype.val hmap

/-- **Joint non-vacuity witness for Theorem 1 (`main.tex:769`)**: exhibits a concrete
non-degenerate complete-skeleton weighted `2`-complex (`d = 2`, `7` vertices, `5` weighted
triangles, finite and infinite distances) jointly satisfying all standing and local hypotheses of
`algorithm_correct`, `runDijkstra_correct`, and `card_neighborSet_eq_mul_degree`. -/
theorem main_theorem_joint_nonvacuity :
    ∃ (W : WeightedDComplex (Fin 7) 2) (σ₀ σ₁ σ₂ : SimplexOfDim W.complex (2 - 1)),
      IsCompleteSkeletonDComplex W.complex 2 ∧
      W.complex.dimension = (2 : WithBot ℕ∞) ∧
      W.NonnegWeight ∧
      0 < degree W.complex 2 σ₀ ∧
      (neighborSet W.complex 2 σ₀).card = 2 * degree W.complex 2 σ₀ ∧
      (runDijkstra W σ₀).dist σ₁ = (14 : ℝ) ∧
      (runDijkstra W σ₀).dist σ₂ = ⊤ := by
  refine ⟨fig5WeightedComplex, fig5Source, fig5Target, fig5Unreachable,
    isCompleteSkeletonDComplex_completeSkeletonComplex (by omega) _ fig5Triangles_card,
    dimension_completeSkeletonComplex_eq (by omega) fig5Triangles_card
      ⟨{0, 1, 2}, Finset.mem_coe.mpr (by decide)⟩,
    fig5WeightedComplex_nonneg, ?_,
    card_neighborSet_eq_mul_degree fig5Complex (by omega) fig5Source,
    fig5_algorithm_example.2.1, fig5_algorithm_example.2.2⟩
  rw [degree_eq_sum_indicator fig5Complex (by omega)]
  have hks : kSimplices fig5Complex 2 = fig5Triangles := by
    ext τ
    change τ ∈ kSimplices (completeSkeletonComplex 2 (by omega)
      (fig5Triangles : Set (Finset (Fin 7))) fig5Triangles_card) 2 ↔ τ ∈ fig5Triangles
    rw [mem_kSimplices_completeSkeletonComplex (by omega) _ fig5Triangles_card, Finset.mem_coe]
  rw [hks]
  change 0 < ∑ τ ∈ fig5Triangles, (if ({0, 2} : Finset (Fin 7)) ⊂ τ then 1 else 0)
  decide

end TwoCycleAndNonVacuity

end Papers.arxiv_2506_12921
