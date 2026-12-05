module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2506_05861.CycleCorona
public import Papers.arxiv_2506_05861.SpectralMatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic Neighborhood Helpers, `K₃,₃` Isomorphism, and Girth-Four Submatrix Obstructions

This module provides cubic neighborhood characterizations, `3`-regularity and bipartite isomorphism
for `K₃,₃`, entry/determinant helpers for `M(G) = A(G)(A(G) + 2I)`, and the `4×4` and `5×5`
negative-determinant principal submatrices used in the girth-`4` classification of
`arXiv:2506.05861v1`.

## Main declarations

- `Papers.«arxiv-2506.05861».isRegularOfDegree_completeEquipartiteGraph_two_three`: regularity of
  `K₃,₃`.
- `Papers.«arxiv-2506.05861».neighborFinset_eq_of_three_adj`,
  `Papers.«arxiv-2506.05861».existsUnique_thirdNeighbor_of_two_adj`,
  `Papers.«arxiv-2506.05861».exists_two_other_neighbors_of_one_adj`,
  `Papers.«arxiv-2506.05861».not_adj_of_neighborFinset_eq_triple`,
  `Papers.«arxiv-2506.05861».card_inter_neighborFinset_of_eq_triple`: cubic neighborhood API.
- `Papers.«arxiv-2506.05861».girth4Submatrix4K33`,
  `Papers.«arxiv-2506.05861».girth4Submatrix4Alpha`,
  `Papers.«arxiv-2506.05861».girth4Submatrix5A`,
  `Papers.«arxiv-2506.05861».girth4Submatrix5B`,
  `Papers.«arxiv-2506.05861».girth4Submatrix5C`: girth-`4` negative-determinant submatrices
  and corresponding spectral contradiction lemmas.

## Source correspondence

- `girth4NEW.tex` (`103-132`, `308-368`, `464-497`): `K₃,₃`, `4×4` (`-3` and `-11 - 16α - 5α²`),
  and `5×5` (`-8`) principal submatrix obstructions.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_05861

/-! ### 1. Cubic Regularity of `K₃,₃` and Neighborhood Helpers -/

section CubicHelpers

/-- The complete bipartite graph `SimpleGraph.completeEquipartiteGraph 2 3` is `3`-regular. -/
theorem isRegularOfDegree_completeEquipartiteGraph_two_three :
    (SimpleGraph.completeEquipartiteGraph 2 3).IsRegularOfDegree 3 := by
  intro v
  rw [SimpleGraph.degree_completeEquipartiteGraph]

/-- If `x` has three pairwise distinct neighbors `a`, `b`, `c` in a cubic graph `G`, then
`G.neighborFinset x = {a, b, c}`. -/
theorem neighborFinset_eq_of_three_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {x a b c : V}
    (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.neighborFinset x = {a, b, c} := by
  refine (Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, ha, hb, hc]
  · rw [G.card_neighborFinset_eq_degree, hreg x]
    simp [Finset.card_insert_of_notMem, hab, hac, hbc]

/-- In a cubic graph `G`, any vertex `x` with two distinct neighbors `a ≠ b` has a unique third
neighbor `c` outside `{a, b}`. -/
theorem existsUnique_thirdNeighbor_of_two_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {x a b : V}
    (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b) :
    ∃! c : V, G.Adj x c ∧ c ≠ a ∧ c ≠ b := by
  classical
  let S : Finset V := {a, b}
  have hS_sub : S ⊆ G.neighborFinset x := fun y hy ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, ha, hb]
  have hdiff_card : (G.neighborFinset x \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hS_sub, G.card_neighborFinset_eq_degree, hreg x,
      Finset.card_pair hab]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiff_card
  have hc_mem : c ∈ G.neighborFinset x \ S := hc ▸ Finset.mem_singleton_self c
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, S, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hc_mem
  refine ⟨c, hc_mem, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ G.neighborFinset x \ S := by
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, S, Finset.mem_insert,
      Finset.mem_singleton, not_or]; exact hy
  rw [hc, Finset.mem_singleton] at hy_mem; exact hy_mem

/-- In a cubic graph `G`, any vertex `x` with neighbor `a` has two distinct neighbors `b ≠ c` both
different from `a`. -/
theorem exists_two_other_neighbors_of_one_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {x a : V}
    (ha : G.Adj x a) :
    ∃ b c : V, b ≠ c ∧ b ≠ a ∧ c ≠ a ∧ G.Adj x b ∧ G.Adj x c := by
  classical
  have ha_mem : a ∈ G.neighborFinset x := by simp [SimpleGraph.mem_neighborFinset, ha]
  have hcard : (G.neighborFinset x \ {a}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha_mem),
      G.card_neighborFinset_eq_degree, hreg x, Finset.card_singleton]
  obtain ⟨b, c, hbc, hset⟩ := Finset.card_eq_two.mp hcard
  have hb : b ∈ G.neighborFinset x \ {a} := by rw [hset]; simp
  have hc : c ∈ G.neighborFinset x \ {a} := by rw [hset]; simp
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hb hc
  exact ⟨b, c, hbc, hb.2, hc.2, hb.1, hc.1⟩

/-- If `G.neighborFinset x = {a, b, c}` with `a, b, c` pairwise distinct, then any neighbor of `x`
belongs to `{a, b, c}`. -/
theorem not_adj_of_neighborFinset_eq_triple {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y a b c : V}
    (hx : G.neighborFinset x = {a, b, c}) (ha : y ≠ a) (hb : y ≠ b) (hc : y ≠ c) :
    ¬ G.Adj x y := by
  intro hadj
  have hy : y ∈ G.neighborFinset x := by simp [SimpleGraph.mem_neighborFinset, hadj]
  rw [hx] at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact ha rfl
  · exact hb rfl
  · exact hc rfl

/-- If `G.neighborFinset x = {a, b, c}` with `a, b, c` pairwise distinct, then the number of
common neighbors of `x` and `y` counts how many of `a, b, c` are adjacent to `y`. -/
theorem card_inter_neighborFinset_of_eq_triple {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y a b c : V}
    (hx : G.neighborFinset x = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (G.neighborFinset x ∩ G.neighborFinset y).card =
      (if G.Adj y a then 1 else 0) + (if G.Adj y b then 1 else 0) +
        (if G.Adj y c then 1 else 0) := by
  have hsub : G.neighborFinset x ∩ G.neighborFinset y =
      ({a, b, c} : Finset V).filter (fun z ↦ G.Adj y z) := by
    ext z; simp [hx, SimpleGraph.mem_neighborFinset]
  rw [hsub]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  split_ifs with ha hb hc <;> simp [Finset.card_insert_of_notMem, hab, hac, hbc]

/-- In a simple graph with `(4 : ℕ∞) ≤ G.egirth`, no three vertices form a triangle. -/
theorem not_adj_of_common_neighbor_of_four_le_egirth {V : Type*}
    {G : SimpleGraph V} (hegirth : (4 : ℕ∞) ≤ G.egirth) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj c a := fun hca ↦ by
  have ht : (SimpleGraph.Walk.cons hab (.cons hbc (.cons hca .nil)) : G.Walk a a).IsCycle :=
    (SimpleGraph.Walk.isCycle_def _).mpr ⟨by
      simp [SimpleGraph.Walk.edges_cons, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hca.ne.symm],
      by simp,
      by simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        hbc.ne, hca.ne, hab.ne.symm]⟩
  have hle := ht.egirth_le_length
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
  exact absurd (hegirth.trans hle) (by decide)

end CubicHelpers

/-! ### 2. Spectral Matrix Entry Helpers and Negative-Determinant Submatrices -/

section MatrixHelpers

/-- Symmetry of the real spectral matrix `mMatrix G`. -/
theorem mMatrix_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    mMatrix G y x = mMatrix G x y :=
  (isHermitian_mMatrix G).apply x y

/-- Adjacent off-diagonal entries of `mMatrix G` equal `2` when `(4 : ℕ∞) ≤ G.egirth`. -/
theorem mMatrix_adj_of_egirth {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hegirth : (4 : ℕ∞) ≤ G.egirth)
    {x y : V} (hxy : G.Adj x y) :
    mMatrix G x y = 2 := by
  rw [mMatrix_apply_of_adj G hxy,
    Finset.disjoint_iff_inter_eq_empty.mp (disjoint_neighborFinset_of_adj_of_four_le_egirth
      hegirth hxy), Finset.card_empty]
  norm_num

/-- Explicit `4×4` determinant expansion over a commutative ring. -/
theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
        - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
        + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
        - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
        - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
        - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
        + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  simp only [h3, hs2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  ring

/-- The `4×4` principal submatrix for `K₃,₃ - e` with `d(v₀, v₁) > 2` (`girth4NEW.tex:123-130`). -/
def girth4Submatrix4K33 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![3, 2, 2, 2], ![2, 3, 2, 2], ![2, 2, 3, 0], ![2, 2, 0, 3]]

/-- Definitional expansion of `girth4Submatrix4K33`. -/
theorem girth4Submatrix4K33_def :
    girth4Submatrix4K33 =
      Matrix.of ![![3, 2, 2, 2], ![2, 3, 2, 2], ![2, 2, 3, 0], ![2, 2, 0, 3]] := rfl

/-- Entrywise evaluation of `girth4Submatrix4K33`. -/
@[simp, grind =]
theorem girth4Submatrix4K33_apply (i j : Fin 4) :
    girth4Submatrix4K33 i j =
      ![![(3 : ℝ), 2, 2, 2], ![2, 3, 2, 2], ![2, 2, 3, 0], ![2, 2, 0, 3]] i j := rfl

/-- The determinant of `girth4Submatrix4K33` is `-3`. -/
theorem det_girth4Submatrix4K33 : girth4Submatrix4K33.det = -3 := by
  rw [det_fin_four]
  norm_num [girth4Submatrix4K33]

/-- The parameterized `4×4` submatrix `M_{TT}(α)` of `No C₂` and `c1lemma`
(`girth4NEW.tex:316-325`, `339-349`). -/
def girth4Submatrix4Alpha (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![3, 2, 2, 0], ![2, 3, 0, α], ![2, 0, 3, 2], ![0, α, 2, 3]]

/-- Definitional expansion of `girth4Submatrix4Alpha`. -/
theorem girth4Submatrix4Alpha_def (α : ℝ) :
    girth4Submatrix4Alpha α =
      Matrix.of ![![3, 2, 2, 0], ![2, 3, 0, α], ![2, 0, 3, 2], ![0, α, 2, 3]] := rfl

/-- Entrywise evaluation of `girth4Submatrix4Alpha`. -/
@[simp, grind =]
theorem girth4Submatrix4Alpha_apply (α : ℝ) (i j : Fin 4) :
    girth4Submatrix4Alpha α i j =
      ![![(3 : ℝ), 2, 2, 0], ![2, 3, 0, α], ![2, 0, 3, 2], ![0, α, 2, 3]] i j := rfl

/-- Exact determinant formula `det (girth4Submatrix4Alpha α) = -11 - 16 * α - 5 * α ^ 2`. -/
theorem det_girth4Submatrix4Alpha (α : ℝ) :
    (girth4Submatrix4Alpha α).det = -11 - 16 * α - 5 * α ^ 2 := by
  rw [det_fin_four]
  simp only [girth4Submatrix4Alpha_apply]
  norm_num
  ring

/-- The `5×5` submatrix used in `lem:girth4-k33-edge` (`d(v₀, v₁) = 2`) and `c1lemma` (`v₀ ~ v₁`)
(`girth4NEW.tex:112-120`, `355-365`). -/
def girth4Submatrix5A : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![3, 2, 2, 2, 1],
    ![2, 3, 2, 2, 1],
    ![2, 2, 3, 1, 2],
    ![2, 2, 1, 3, 2],
    ![1, 1, 2, 2, 3]
  ]

/-- Definitional expansion of `girth4Submatrix5A`. -/
theorem girth4Submatrix5A_def :
    girth4Submatrix5A = Matrix.of ![
      ![3, 2, 2, 2, 1], ![2, 3, 2, 2, 1], ![2, 2, 3, 1, 2],
      ![2, 2, 1, 3, 2], ![1, 1, 2, 2, 3]] := rfl

/-- Entrywise evaluation of `girth4Submatrix5A`. -/
@[simp, grind =]
theorem girth4Submatrix5A_apply (i j : Fin 5) :
    girth4Submatrix5A i j =
      ![![(3 : ℝ), 2, 2, 2, 1], ![2, 3, 2, 2, 1], ![2, 2, 3, 1, 2],
        ![2, 2, 1, 3, 2], ![1, 1, 2, 2, 3]] i j := rfl

private lemma det_five_lu {M L U : Matrix (Fin 5) (Fin 5) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (e : Fin 5 ≃ Fin 5) (hmul : M.submatrix e e = L * U)
    (hprodL : ∏ i : Fin 5, L i i = 1) (hprodU : ∏ i : Fin 5, U i i = -8) : M.det = -8 := by
  rw [← Matrix.det_submatrix_equiv_self e M, hmul, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU,
    hprodL, hprodU, one_mul]

/-- The determinant of `girth4Submatrix5A` is `-8`. -/
theorem det_girth4Submatrix5A : girth4Submatrix5A.det = -8 := by
  let L : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
    ![1, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0], ![2 / 3, 2 / 5, 1, 0, 0],
    ![2 / 3, 2 / 5, -3 / 7, 1, 0], ![1 / 3, 1 / 5, 6 / 7, 3 / 2, 1]]
  let U : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
    ![3, 2, 2, 2, 1], ![0, 5 / 3, 2 / 3, 2 / 3, 1 / 3], ![0, 0, 7 / 5, -3 / 5, 6 / 5],
    ![0, 0, 0, 8 / 7, 12 / 7], ![0, 0, 0, 0, -1]]
  refine det_five_lu (M := girth4Submatrix5A) (L := L) (U := U)
    (fun i j hij ↦ by rw [OrderDual.toDual_lt_toDual] at hij; fin_cases i <;> fin_cases j <;>
      simp_all [L])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [U])
    (Equiv.refl _) ?_
    (by norm_num [Fin.prod_univ_five, L]) (by norm_num [Fin.prod_univ_five, U])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [girth4Submatrix5A, L, U, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

/-- The `5×5` submatrix ruling out head-edge return (`v₀, v₁, v₂, v₃, w₀`)
(`girth4NEW.tex:473-482`). -/
def girth4Submatrix5B : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![3, 2, 2, 1, 1],
    ![2, 3, 1, 2, 0],
    ![2, 1, 3, 2, 1],
    ![1, 2, 2, 3, 1],
    ![1, 0, 1, 1, 3]
  ]

/-- Definitional expansion of `girth4Submatrix5B`. -/
theorem girth4Submatrix5B_def :
    girth4Submatrix5B = Matrix.of ![
      ![3, 2, 2, 1, 1], ![2, 3, 1, 2, 0], ![2, 1, 3, 2, 1],
      ![1, 2, 2, 3, 1], ![1, 0, 1, 1, 3]] := rfl

/-- Entrywise evaluation of `girth4Submatrix5B`. -/
@[simp, grind =]
theorem girth4Submatrix5B_apply (i j : Fin 5) :
    girth4Submatrix5B i j =
      ![![(3 : ℝ), 2, 2, 1, 1], ![2, 3, 1, 2, 0], ![2, 1, 3, 2, 1],
        ![1, 2, 2, 3, 1], ![1, 0, 1, 1, 3]] i j := rfl

/-- The determinant of `girth4Submatrix5B` is `-8`. -/
theorem det_girth4Submatrix5B : girth4Submatrix5B.det = -8 := by
  let e : Fin 5 ≃ Fin 5 := Equiv.swap 3 4
  let L : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
    ![1, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0], ![2 / 3, -1 / 5, 1, 0, 0],
    ![1 / 3, -2 / 5, 1 / 8, 1, 0], ![1 / 3, 4 / 5, 1, 8 / 19, 1]]
  let U : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
    ![3, 2, 2, 1, 1], ![0, 5 / 3, -1 / 3, -2 / 3, 4 / 3], ![0, 0, 8 / 5, 1 / 5, 8 / 5],
    ![0, 0, 0, 19 / 8, 1], ![0, 0, 0, 0, -8 / 19]]
  refine det_five_lu (M := girth4Submatrix5B) (L := L) (U := U)
    (fun i j hij ↦ by rw [OrderDual.toDual_lt_toDual] at hij; fin_cases i <;> fin_cases j <;>
      simp_all [L])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [U])
    e ?_
    (by norm_num [Fin.prod_univ_five, L]) (by norm_num [Fin.prod_univ_five, U])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [girth4Submatrix5B, e, Equiv.swap_apply_def, L, U, Matrix.mul_apply,
      Fin.sum_univ_five] <;> norm_num

/-- The `5×5` submatrix ruling out missing tail edges (`v₄, v₅, w₀, w₁, w₄`)
(`girth4NEW.tex:486-495`). -/
def girth4Submatrix5C : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![3, 2, 2, 1, 0],
    ![2, 3, 1, 2, 0],
    ![2, 1, 3, 2, 1],
    ![1, 2, 2, 3, 0],
    ![0, 0, 1, 0, 3]
  ]

/-- Definitional expansion of `girth4Submatrix5C`. -/
theorem girth4Submatrix5C_def :
    girth4Submatrix5C = Matrix.of ![
      ![3, 2, 2, 1, 0], ![2, 3, 1, 2, 0], ![2, 1, 3, 2, 1],
      ![1, 2, 2, 3, 0], ![0, 0, 1, 0, 3]] := rfl

/-- Entrywise evaluation of `girth4Submatrix5C`. -/
@[simp, grind =]
theorem girth4Submatrix5C_apply (i j : Fin 5) :
    girth4Submatrix5C i j =
      ![![(3 : ℝ), 2, 2, 1, 0], ![2, 3, 1, 2, 0], ![2, 1, 3, 2, 1],
        ![1, 2, 2, 3, 0], ![0, 0, 1, 0, 3]] i j := rfl

/-- The determinant of `girth4Submatrix5C` is `-8`. -/
theorem det_girth4Submatrix5C : girth4Submatrix5C.det = -8 := by
  let e : Fin 5 ≃ Fin 5 := Equiv.swap 3 4
  let L : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
    ![1, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0], ![2 / 3, -1 / 5, 1, 0, 0],
    ![0, 0, 5 / 8, 1, 0], ![1 / 3, 4 / 5, 1, -8 / 19, 1]]
  let U : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
    ![3, 2, 2, 0, 1], ![0, 5 / 3, -1 / 3, 0, 4 / 3], ![0, 0, 8 / 5, 1, 8 / 5],
    ![0, 0, 0, 19 / 8, -1], ![0, 0, 0, 0, -8 / 19]]
  refine det_five_lu (M := girth4Submatrix5C) (L := L) (U := U)
    (fun i j hij ↦ by rw [OrderDual.toDual_lt_toDual] at hij; fin_cases i <;> fin_cases j <;>
      simp_all [L])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [U])
    e ?_
    (by norm_num [Fin.prod_univ_five, L]) (by norm_num [Fin.prod_univ_five, U])
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [girth4Submatrix5C, e, Equiv.swap_apply_def, L, U, Matrix.mul_apply,
      Fin.sum_univ_five] <;> norm_num

/-- Contradiction from realizing `girth4Submatrix4K33` inside `M(G)`. -/
theorem not_noEigenvalues_four_k33 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {x₀ x₁ x₂ x₃ : V}
    (h01 : mMatrix G x₀ x₁ = 2) (h02 : mMatrix G x₀ x₂ = 2) (h03 : mMatrix G x₀ x₃ = 2)
    (h12 : mMatrix G x₁ x₂ = 2) (h13 : mMatrix G x₁ x₃ = 2) (h23 : mMatrix G x₂ x₃ = 0) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  let ι : Fin 4 → V := ![x₀, x₁, x₂, x₃]
  have hsub : (mMatrix G).submatrix ι ι = girth4Submatrix4K33 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ι, girth4Submatrix4K33, hreg, h01, h02, h03, h12, h13, h23, mMatrix_symm]
  refine not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G ι ?_
  rw [hsub, det_girth4Submatrix4K33]
  norm_num

/-- Contradiction from realizing `girth4Submatrix4Alpha α` (`0 ≤ α`) inside `M(G)`. -/
theorem not_noEigenvalues_four_alpha {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {x₀ x₁ x₂ x₃ : V} {α : ℝ} (hα : 0 ≤ α)
    (h01 : mMatrix G x₀ x₁ = 2) (h02 : mMatrix G x₀ x₂ = 2) (h03 : mMatrix G x₀ x₃ = 0)
    (h12 : mMatrix G x₁ x₂ = 0) (h13 : mMatrix G x₁ x₃ = α) (h23 : mMatrix G x₂ x₃ = 2) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  let ι : Fin 4 → V := ![x₀, x₁, x₂, x₃]
  have hsub : (mMatrix G).submatrix ι ι = girth4Submatrix4Alpha α := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ι, girth4Submatrix4Alpha, hreg, h01, h02, h03, h12, h13, h23, mMatrix_symm]
  refine not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G ι ?_
  rw [hsub, det_girth4Submatrix4Alpha]
  nlinarith [sq_nonneg α]

/-- Contradiction from realizing `girth4Submatrix5A` inside `M(G)`. -/
theorem not_noEigenvalues_five_A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {x₀ x₁ x₂ x₃ x₄ : V}
    (h01 : mMatrix G x₀ x₁ = 2) (h02 : mMatrix G x₀ x₂ = 2)
    (h03 : mMatrix G x₀ x₃ = 2) (h04 : mMatrix G x₀ x₄ = 1)
    (h12 : mMatrix G x₁ x₂ = 2) (h13 : mMatrix G x₁ x₃ = 2) (h14 : mMatrix G x₁ x₄ = 1)
    (h23 : mMatrix G x₂ x₃ = 1) (h24 : mMatrix G x₂ x₄ = 2) (h34 : mMatrix G x₃ x₄ = 2) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  let ι : Fin 5 → V := ![x₀, x₁, x₂, x₃, x₄]
  have hsub : (mMatrix G).submatrix ι ι = girth4Submatrix5A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ι, girth4Submatrix5A, hreg, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        mMatrix_symm]
  refine not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G ι ?_
  rw [hsub, det_girth4Submatrix5A]
  norm_num

/-- Contradiction from realizing `girth4Submatrix5B` inside `M(G)`. -/
theorem not_noEigenvalues_five_B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {x₀ x₁ x₂ x₃ x₄ : V}
    (h01 : mMatrix G x₀ x₁ = 2) (h02 : mMatrix G x₀ x₂ = 2)
    (h03 : mMatrix G x₀ x₃ = 1) (h04 : mMatrix G x₀ x₄ = 1)
    (h12 : mMatrix G x₁ x₂ = 1) (h13 : mMatrix G x₁ x₃ = 2) (h14 : mMatrix G x₁ x₄ = 0)
    (h23 : mMatrix G x₂ x₃ = 2) (h24 : mMatrix G x₂ x₄ = 1) (h34 : mMatrix G x₃ x₄ = 1) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  let ι : Fin 5 → V := ![x₀, x₁, x₂, x₃, x₄]
  have hsub : (mMatrix G).submatrix ι ι = girth4Submatrix5B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ι, girth4Submatrix5B, hreg, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        mMatrix_symm]
  refine not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G ι ?_
  rw [hsub, det_girth4Submatrix5B]
  norm_num

/-- Contradiction from realizing `girth4Submatrix5C` inside `M(G)`. -/
theorem not_noEigenvalues_five_C {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {x₀ x₁ x₂ x₃ x₄ : V}
    (h01 : mMatrix G x₀ x₁ = 2) (h02 : mMatrix G x₀ x₂ = 2)
    (h03 : mMatrix G x₀ x₃ = 1) (h04 : mMatrix G x₀ x₄ = 0)
    (h12 : mMatrix G x₁ x₂ = 1) (h13 : mMatrix G x₁ x₃ = 2) (h14 : mMatrix G x₁ x₄ = 0)
    (h23 : mMatrix G x₂ x₃ = 2) (h24 : mMatrix G x₂ x₄ = 1) (h34 : mMatrix G x₃ x₄ = 0) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  let ι : Fin 5 → V := ![x₀, x₁, x₂, x₃, x₄]
  have hsub : (mMatrix G).submatrix ι ι = girth4Submatrix5C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ι, girth4Submatrix5C, hreg, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        mMatrix_symm]
  refine not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G ι ?_
  rw [hsub, det_girth4Submatrix5C]
  norm_num

end MatrixHelpers

end Papers.arxiv_2506_05861
