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

public import Papers.arxiv_2506_05861.CycleCorona
public import Papers.arxiv_2506_05861.Defs
public import Papers.arxiv_2506_05861.SpectralMatrix

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Girth Six, Seven, and At Least Nine Obstructions

This module formalizes the girth `6`, `7`, and `≥ 9` obstructions of Krystal Guo and Gordon F.
Royle, *"Cubic graphs with no eigenvalues in the interval (-2,0)"* (`arXiv:2506.05861v1`), showing
that every finite cubic graph of girth `6`, `7`, or `≥ 9` has an eigenvalue in `(-2, 0)` by
exhibiting explicit principal submatrices of `M(G) = A(G)(A(G) + 2I)` with negative determinant.

## Main declarations

- `Papers.«arxiv-2506.05861».girth6Submatrix`, `Papers.«arxiv-2506.05861».det_girth6Submatrix`,
  `Papers.«arxiv-2506.05861».det_girth6Submatrix_zero`,
  `Papers.«arxiv-2506.05861».det_girth6Submatrix_one`: the `5 × 5` parameterized principal
  submatrix family `M_{TT}(α)` with `det (girth6Submatrix α) = -12 * (1 + α) ^ 2` (`-12` at
  `α = 0` and `-48` at `α = 1`).
- `Papers.«arxiv-2506.05861».not_noEigenvaluesInOpenNegTwoZero_of_girth_six`: every finite
  cubic graph of girth `6` has an eigenvalue in `(-2, 0)`.
- `Papers.«arxiv-2506.05861».girth7Submatrix`, `Papers.«arxiv-2506.05861».det_girth7Submatrix`,
  `Papers.«arxiv-2506.05861».not_noEigenvaluesInOpenNegTwoZero_of_girth_seven`: the `6 × 6`
  submatrix of determinant `-16` and the girth-`7` obstruction.
- `Papers.«arxiv-2506.05861».girth9PlusSubmatrix`,
  `Papers.«arxiv-2506.05861».det_girth9PlusSubmatrix`,
  `Papers.«arxiv-2506.05861».not_noEigenvaluesInOpenNegTwoZero_of_nine_le_girth`: the `7 × 7`
  submatrix of determinant `-16` and the girth-`≥ 9` obstruction.

## Source correspondence

- `hardpart.tex` (`30-63`, `\label{fig:girth6}`): `girth6Submatrix`, `det_girth6Submatrix`,
  `not_noEigenvaluesInOpenNegTwoZero_of_girth_six`.
- `hardpart.tex` (`94-126`, `\label{fig:girth7}`): `girth7Submatrix`, `det_girth7Submatrix`,
  `not_noEigenvaluesInOpenNegTwoZero_of_girth_seven`.
- `girth9plus.tex` (`6-47`, `\label{fig:corona9}`): `girth9PlusSubmatrix`,
  `det_girth9PlusSubmatrix`, `not_noEigenvaluesInOpenNegTwoZero_of_nine_le_girth`.
-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2506_05861

/-! ### 1. Shared Cycle-Matrix Entry Helpers -/

section CommonHelpers

private lemma nonempty_of_three_le_girth {V : Type*} {G : SimpleGraph V} (hg : 3 ≤ G.girth) :
    Nonempty V := by
  by_contra hempty
  have := not_nonempty_iff.mp hempty
  have hacyc : G.IsAcyclic := fun {v} _ _ ↦ (IsEmpty.false v).elim
  have hg0 : G.girth = 0 := by
    rw [SimpleGraph.girth, hacyc.egirth_eq_top, ENat.toNat_top]
  omega

private lemma transport_cycleMap {V : Type*} {G : SimpleGraph V} {m g : ℕ} (h : m = g)
    (u : ZMod m → V) (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod m, G.Adj (u t) (u (t + 1))) :
    ∃ u' : ZMod g → V, Function.Injective u' ∧ ∀ t : ZMod g, G.Adj (u' t) (u' (t + 1)) := by
  subst h
  exact ⟨u, hu_inj, hu_adj⟩

private lemma mMatrix_apply_of_adj_of_four_le_egirth {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg4 : (4 : ℕ∞) ≤ G.egirth) {x y : V}
    (hxy : G.Adj x y) : mMatrix G x y = 2 := by
  rw [mMatrix_apply_of_adj G hxy,
    Finset.disjoint_iff_inter_eq_empty.mp
      (disjoint_neighborFinset_of_adj_of_four_le_egirth hg4 hxy),
    Finset.card_empty, Nat.cast_zero, add_zero]

private lemma mMatrix_apply_of_commonNeighbor_of_five_le_egirth {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hg5 : (5 : ℕ∞) ≤ G.egirth)
    {x y : V} (w : V) (hne : x ≠ y) (hnot : ¬ G.Adj x y)
    (hxw : G.Adj x w) (hyw : G.Adj y w) : mMatrix G x y = 1 := by
  rw [mMatrix_apply_of_ne_of_not_adj G hne hnot]
  have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5 hne
  have hge : 1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card :=
    Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset x w).mpr hxw, (G.mem_neighborFinset y w).mpr hyw⟩⟩
  have hcard : (G.neighborFinset x ∩ G.neighborFinset y).card = 1 := by omega
  rw [hcard, Nat.cast_one]

private lemma mMatrix_apply_zero_of_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {g : ℕ} (hg3 : 3 ≤ g) {u : ZMod g → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) (i : ZMod g) {y : V}
    (hne : u i ≠ y) (hnot : ¬ G.Adj (u i) y)
    (hp : ¬ G.Adj (u (i - 1)) y) (hn : ¬ G.Adj (u (i + 1)) y)
    (hv : ¬ G.Adj (thirdNeighbor G hreg hg3 u hu_inj hu_adj i) y) :
    mMatrix G (u i) y = 0 := by
  rw [mMatrix_apply_of_ne_of_not_adj G hne hnot]
  have hinter : G.neighborFinset (u i) ∩ G.neighborFinset y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    rw [adj_cycle_iff_eq_prev_or_next_or_thirdNeighbor hreg hg3 hu_inj hu_adj] at hw
    rcases hw.1 with rfl | rfl | rfl
    · exact hp hw.2.symm
    · exact hn hw.2.symm
    · exact hv hw.2.symm
  rw [hinter, Finset.card_empty, Nat.cast_zero]

private lemma det_of_lu_one {n : ℕ} (M L U : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) (hU : ∀ i j : Fin n, j < i → U i j = 0)
    (hmul : M = L * U) (hdiagL : ∏ i : Fin n, L i i = 1) :
    M.det = ∏ i : Fin n, U i i := by
  have hLT : L.IsLowerTriangular := fun i j hij ↦ by
    rw [OrderDual.toDual_lt_toDual] at hij
    exact hL i j hij
  have hUT : U.IsUpperTriangular := fun i j hij ↦ hU i j hij
  rw [hmul, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hLT, hdiagL, one_mul,
    Matrix.det_of_isUpperTriangular hUT]

end CommonHelpers

/-! ### 2. Girth Six (`hardpart.tex:30-63`) -/

section GirthSix

/-- The parameterized `5 × 5` principal submatrix family `M_{TT}(α)` arising from
`T = [u₀, u₁, u₃, u₄, v₀]` in the corona of a `6`-cycle (`hardpart.tex:38-60`). -/
def girth6Submatrix (α : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![3, 2, 0, 1, 2],
    ![2, 3, 1, 0, 1],
    ![0, 1, 3, 2, α],
    ![1, 0, 2, 3, 0],
    ![2, 1, α, 0, 3]
  ]

/-- Definitional expansion of `girth6Submatrix`. -/
theorem girth6Submatrix_def (α : ℝ) :
    girth6Submatrix α =
      Matrix.of ![![3, 2, 0, 1, 2], ![2, 3, 1, 0, 1], ![0, 1, 3, 2, α],
        ![1, 0, 2, 3, 0], ![2, 1, α, 0, 3]] := rfl

/-- Entrywise evaluation of `girth6Submatrix`. -/
@[simp, grind =]
theorem girth6Submatrix_apply (α : ℝ) (i j : Fin 5) :
    girth6Submatrix α i j =
      ![![(3 : ℝ), 2, 0, 1, 2], ![2, 3, 1, 0, 1], ![0, 1, 3, 2, α],
        ![1, 0, 2, 3, 0], ![2, 1, α, 0, 3]] i j := rfl

/-- Exact determinant formula `det (girth6Submatrix α) = -12 * (1 + α) ^ 2`. -/
theorem det_girth6Submatrix (α : ℝ) : (girth6Submatrix α).det = -12 * (1 + α) ^ 2 := by
  let e : Fin 5 ≃ Fin 5 :=
    { toFun := ![0, 1, 3, 4, 2]
      invFun := ![0, 1, 4, 2, 3]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let L : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0], ![1 / 3, -2 / 5, 1, 0, 0],
      ![2 / 3, -1 / 5, -1 / 3, 1, 0], ![0, 3 / 5, 1, (3 / 4 : ℝ) * (1 + α), 1]]
  let U : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![3, 2, 1, 2, 0], ![0, 5 / 3, -2 / 3, -1 / 3, 1], ![0, 0, 12 / 5, -4 / 5, 12 / 5],
      ![0, 0, 0, 4 / 3, 1 + α], ![0, 0, 0, 0, -(3 / 4 : ℝ) * (1 + α) ^ 2]]
  have hmul : (girth6Submatrix α).submatrix e e = L * U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [girth6Submatrix, e, L, U, Matrix.mul_apply, Fin.sum_univ_five] <;> ring
  rw [← Matrix.det_submatrix_equiv_self e (girth6Submatrix α),
    det_of_lu_one _ L U
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [L])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [U])
      hmul (by norm_num [Fin.prod_univ_five, L]),
    Fin.prod_univ_five, show U 0 0 = 3 from rfl, show U 1 1 = 5 / 3 from rfl,
    show U 2 2 = 12 / 5 from rfl, show U 3 3 = 4 / 3 from rfl,
    show U 4 4 = -(3 / 4 : ℝ) * (1 + α) ^ 2 from rfl]
  ring

/-- Determinant value at `α = 0` (`hardpart.tex:62` erratum witness: actual determinant is `-12`,
not `-48`). -/
theorem det_girth6Submatrix_zero : (girth6Submatrix 0).det = -12 := by
  rw [det_girth6Submatrix]; norm_num

/-- Determinant value at `α = 1` (`hardpart.tex:62` erratum witness: actual determinant is `-48`,
not `-12`). -/
theorem det_girth6Submatrix_one : (girth6Submatrix 1).det = -48 := by
  rw [det_girth6Submatrix]; norm_num

/-- Every finite cubic graph of girth `6` has an eigenvalue in `(-2, 0)`
(`hardpart.tex:30-63`). -/
theorem not_noEigenvaluesInOpenNegTwoZero_of_girth_six {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hgirth : G.girth = 6) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  have : Nonempty V := nonempty_of_three_le_girth (G := G) (by omega)
  obtain ⟨_, heg, v₀, c, hc, hlen⟩ := three_le_girth_of_isRegularOfDegree_three G hreg
  have heg6 : (6 : ℕ∞) ≤ G.egirth := by rw [← heg, hgirth]; exact le_rfl
  have heg5 : (5 : ℕ∞) ≤ G.egirth := (by decide : (5 : ℕ∞) ≤ 6).trans heg6
  have heg4 : (4 : ℕ∞) ≤ G.egirth := (by decide : (4 : ℕ∞) ≤ 6).trans heg6
  have hlen6 : c.length = 6 := hlen.trans hgirth
  obtain ⟨_, u₀, hu₀_inj, hu₀_adj⟩ := exists_cycleMap_of_isCycle hc
  obtain ⟨u, hu_inj, hu_adj⟩ := transport_cycleMap hlen6 u₀ hu₀_inj hu₀_adj
  let v := thirdNeighbor G hreg (by decide : 3 ≤ 6) u hu_inj hu_adj
  have hv_ext := thirdNeighbor_notMem_range_of_egirth hreg (by decide : 3 ≤ 6) heg6 hu_inj hu_adj
  have hadj_uu : ∀ i j : ZMod 6, G.Adj (u i) (u j) ↔ j = i + 1 ∨ j = i - 1 :=
    cycle_adj_iff_of_egirth heg6 u hu_inj hu_adj
  have hadj_uv : ∀ i j : ZMod 6, G.Adj (u j) (v i) ↔ j = i :=
    cycle_adj_thirdNeighbor_iff_of_five_le_egirth hreg (by decide : 5 ≤ 6) heg6 hu_inj hu_adj
  let ι : Fin 5 → V := ![u 0, u 1, u 3, u 4, v 0]
  let α : ℝ := if G.Adj (v 0) (v 3) then 1 else 0
  have h01 : mMatrix G (u 0) (u 1) = 2 :=
    mMatrix_apply_of_adj_of_four_le_egirth G heg4 (hu_adj 0)
  have h02 : mMatrix G (u 0) (u 3) = 0 := by
    refine mMatrix_apply_zero_of_cycle hreg (by decide : 3 ≤ 6) hu_inj hu_adj 0
      (fun h ↦ by cases hu_inj h) ?_ ?_ ?_ ?_
    · rw [hadj_uu]; decide
    · rw [hadj_uu]; decide
    · rw [hadj_uu]; decide
    · rw [G.adj_comm, hadj_uv]; decide
  have h03 : mMatrix G (u 0) (u 4) = 1 := by
    refine mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u 5)
      (fun h ↦ by cases hu_inj h) ?_ (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide)
    rw [hadj_uu]; decide
  have h04 : mMatrix G (u 0) (v 0) = 2 :=
    mMatrix_apply_of_adj_of_four_le_egirth G heg4
      (thirdNeighbor_adj hreg (by decide : 3 ≤ 6) hu_inj hu_adj 0)
  have h12 : mMatrix G (u 1) (u 3) = 1 := by
    refine mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u 2)
      (fun h ↦ by cases hu_inj h) ?_ (hu_adj 1) (by rw [hadj_uu]; decide)
    rw [hadj_uu]; decide
  have h13 : mMatrix G (u 1) (u 4) = 0 := by
    refine mMatrix_apply_zero_of_cycle hreg (by decide : 3 ≤ 6) hu_inj hu_adj 1
      (fun h ↦ by cases hu_inj h) ?_ ?_ ?_ ?_
    · rw [hadj_uu]; decide
    · rw [hadj_uu]; decide
    · rw [hadj_uu]; decide
    · rw [G.adj_comm, hadj_uv]; decide
  have h14 : mMatrix G (u 1) (v 0) = 1 := by
    refine mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u 0)
      (fun h ↦ hv_ext 0 ⟨1, h⟩) ?_ (by rw [hadj_uu]; decide)
      (thirdNeighbor_adj hreg (by decide : 3 ≤ 6) hu_inj hu_adj 0).symm
    rw [hadj_uv]; decide
  have h23 : mMatrix G (u 3) (u 4) = 2 :=
    mMatrix_apply_of_adj_of_four_le_egirth G heg4 (hu_adj 3)
  have h24 : mMatrix G (u 3) (v 0) = α := by
    by_cases h03_adj : G.Adj (v 0) (v 3)
    · simp only [α, h03_adj, ↓reduceIte]
      refine mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (v 3)
        (fun h ↦ hv_ext 0 ⟨3, h⟩) ?_
        (thirdNeighbor_adj hreg (by decide : 3 ≤ 6) hu_inj hu_adj 3) h03_adj
      rw [hadj_uv]; decide
    · simp only [α, h03_adj, ↓reduceIte]
      refine mMatrix_apply_zero_of_cycle hreg (by decide : 3 ≤ 6) hu_inj hu_adj 3
        (fun h ↦ hv_ext 0 ⟨3, h⟩) ?_ ?_ ?_ ?_
      · rw [hadj_uv]; decide
      · rw [hadj_uv]; decide
      · rw [hadj_uv]; decide
      · exact fun h ↦ h03_adj h.symm
  have h34 : mMatrix G (u 4) (v 0) = 0 := by
    refine mMatrix_apply_zero_of_cycle hreg (by decide : 3 ≤ 6) hu_inj hu_adj 4
      (fun h ↦ hv_ext 0 ⟨4, h⟩) ?_ ?_ ?_ ?_
    · rw [hadj_uv]; decide
    · rw [hadj_uv]; decide
    · rw [hadj_uv]; decide
    · intro hadj
      have h0eq := adj_thirdNeighbor_imp_of_egirth_six hreg heg6 hu_inj hu_adj hadj
      exact absurd h0eq (by decide)
  have hsymm : ∀ x y : V, mMatrix G y x = mMatrix G x y := (isHermitian_mMatrix G).apply
  have hsub : (mMatrix G).submatrix ι ι = girth6Submatrix α := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ι, girth6Submatrix, hreg, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hsymm]
  refine not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G ι ?_
  rw [hsub, det_girth6Submatrix]
  have hnonneg : 0 ≤ (1 + α) ^ 2 := sq_nonneg _
  have h1pos : (1 : ℝ) ≤ 1 + α := by
    dsimp [α]
    split_ifs <;> linarith
  nlinarith

end GirthSix

/-! ### 3. Girth Seven (`hardpart.tex:94-126`) -/

section GirthSeven

/-- The `6 × 6` principal submatrix `M_{TT}` arising from `T = [u₀, u₁, u₃, u₅, v₀, v₅]` in the
corona of a `7`-cycle (`hardpart.tex:101-110`). -/
def girth7Submatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![3, 2, 0, 1, 2, 0],
    ![2, 3, 1, 0, 1, 0],
    ![0, 1, 3, 1, 0, 0],
    ![1, 0, 1, 3, 0, 2],
    ![2, 1, 0, 0, 3, 0],
    ![0, 0, 0, 2, 0, 3]
  ]

/-- Definitional expansion of `girth7Submatrix`. -/
theorem girth7Submatrix_def :
    girth7Submatrix =
      Matrix.of ![![3, 2, 0, 1, 2, 0], ![2, 3, 1, 0, 1, 0], ![0, 1, 3, 1, 0, 0],
        ![1, 0, 1, 3, 0, 2], ![2, 1, 0, 0, 3, 0], ![0, 0, 0, 2, 0, 3]] := rfl

/-- Entrywise evaluation of `girth7Submatrix`. -/
@[simp, grind =]
theorem girth7Submatrix_apply (i j : Fin 6) :
    girth7Submatrix i j =
      ![![(3 : ℝ), 2, 0, 1, 2, 0], ![2, 3, 1, 0, 1, 0], ![0, 1, 3, 1, 0, 0],
        ![1, 0, 1, 3, 0, 2], ![2, 1, 0, 0, 3, 0], ![0, 0, 0, 2, 0, 3]] i j := rfl

/-- The determinant of `girth7Submatrix` is `-16`. -/
theorem det_girth7Submatrix : girth7Submatrix.det = -16 := by
  let L : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0, 0], ![0, 3 / 5, 1, 0, 0, 0],
      ![1 / 3, -2 / 5, 7 / 12, 1, 0, 0], ![2 / 3, -1 / 5, 1 / 12, -11 / 19, 1, 0],
      ![0, 0, 0, 24 / 19, 11 / 10, 1]]
  let U : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of
    ![![3, 2, 0, 1, 2, 0], ![0, 5 / 3, 1, -2 / 3, -1 / 3, 0], ![0, 0, 12 / 5, 7 / 5, 1 / 5, 0],
      ![0, 0, 0, 19 / 12, -11 / 12, 2], ![0, 0, 0, 0, 20 / 19, 22 / 19],
      ![0, 0, 0, 0, 0, -4 / 5]]
  have hmul : girth7Submatrix = L * U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [girth7Submatrix, L, U, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num
  rw [det_of_lu_one _ L U
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [L])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [U])
    hmul (by norm_num [Fin.prod_univ_six, L])]
  norm_num [Fin.prod_univ_six, U]

/-- Every finite cubic graph of girth `7` has an eigenvalue in `(-2, 0)`
(`hardpart.tex:94-126`). -/
theorem not_noEigenvaluesInOpenNegTwoZero_of_girth_seven {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hgirth : G.girth = 7) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  have : Nonempty V := nonempty_of_three_le_girth (G := G) (by omega)
  obtain ⟨_, heg, v₀, c, hc, hlen⟩ := three_le_girth_of_isRegularOfDegree_three G hreg
  have heg7 : (7 : ℕ∞) ≤ G.egirth := by rw [← heg, hgirth]; exact le_rfl
  have heg5 : (5 : ℕ∞) ≤ G.egirth := (by decide : (5 : ℕ∞) ≤ 7).trans heg7
  have heg4 : (4 : ℕ∞) ≤ G.egirth := (by decide : (4 : ℕ∞) ≤ 7).trans heg7
  have hlen7 : c.length = 7 := hlen.trans hgirth
  obtain ⟨_, u₀, hu₀_inj, hu₀_adj⟩ := exists_cycleMap_of_isCycle hc
  obtain ⟨u, hu_inj, hu_adj⟩ := transport_cycleMap hlen7 u₀ hu₀_inj hu₀_adj
  let v := thirdNeighbor G hreg (by decide : 3 ≤ 7) u hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth hreg (by decide : 5 ≤ 7) heg7 hu_inj hu_adj
  have hv_ext := thirdNeighbor_notMem_range_of_egirth hreg (by decide : 3 ≤ 7) heg7 hu_inj hu_adj
  have hv_nadj : ∀ i j : ZMod 7, ¬ G.Adj (v i) (v j) :=
    not_adj_thirdNeighbor_of_seven_le_egirth hreg (by decide : 7 ≤ 7) heg7 hu_inj hu_adj
  have hadj_uu : ∀ i j : ZMod 7, G.Adj (u i) (u j) ↔ j = i + 1 ∨ j = i - 1 :=
    cycle_adj_iff_of_egirth heg7 u hu_inj hu_adj
  have hadj_uv : ∀ i j : ZMod 7, G.Adj (u j) (v i) ↔ j = i :=
    cycle_adj_thirdNeighbor_iff_of_five_le_egirth hreg (by decide : 5 ≤ 7) heg7 hu_inj hu_adj
  have huu0 : ∀ {a b : ZMod 7}, a ≠ b → ¬ G.Adj (u a) (u b) → ¬ G.Adj (u (a - 1)) (u b) →
      ¬ G.Adj (u (a + 1)) (u b) → mMatrix G (u a) (u b) = 0 := by
    intro a b hab hnot hp hn
    refine mMatrix_apply_zero_of_cycle hreg (by decide : 3 ≤ 7) hu_inj hu_adj a
      (fun h ↦ hab (hu_inj h)) hnot hp hn ?_
    rw [G.adj_comm, hadj_uv]
    exact hab.symm
  have huv0 : ∀ {a b : ZMod 7}, a ≠ b → a - 1 ≠ b → a + 1 ≠ b → mMatrix G (u a) (v b) = 0 :=
    fun {a b} h0 hp hn ↦ mMatrix_apply_zero_of_cycle hreg (by decide : 3 ≤ 7) hu_inj hu_adj a
      (fun h ↦ hv_ext b ⟨a, h⟩) (by rw [hadj_uv]; exact h0) (by rw [hadj_uv]; exact hp)
      (by rw [hadj_uv]; exact hn) (hv_nadj a b)
  let ι : Fin 6 → V := ![u 0, u 1, u 3, u 5, v 0, v 5]
  have h01 : mMatrix G (u 0) (u 1) = 2 :=
    mMatrix_apply_of_adj_of_four_le_egirth G heg4 (hu_adj 0)
  have h02 : mMatrix G (u 0) (u 3) = 0 := huu0 (by decide)
    (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide)
  have h03 : mMatrix G (u 0) (u 5) = 1 := by
    refine mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u 6)
      (fun h ↦ by cases hu_inj h) ?_ (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide)
    rw [hadj_uu]; decide
  have h04 : mMatrix G (u 0) (v 0) = 2 :=
    mMatrix_apply_of_adj_of_four_le_egirth G heg4
      (thirdNeighbor_adj hreg (by decide : 3 ≤ 7) hu_inj hu_adj 0)
  have h05 : mMatrix G (u 0) (v 5) = 0 := huv0 (by decide) (by decide) (by decide)
  have h12 : mMatrix G (u 1) (u 3) = 1 := by
    refine mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u 2)
      (fun h ↦ by cases hu_inj h) ?_ (hu_adj 1) (by rw [hadj_uu]; decide)
    rw [hadj_uu]; decide
  have h13 : mMatrix G (u 1) (u 5) = 0 := huu0 (by decide)
    (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide)
  have h14 : mMatrix G (u 1) (v 0) = 1 := by
    refine mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u 0)
      (fun h ↦ hv_ext 0 ⟨1, h⟩) ?_ (by rw [hadj_uu]; decide)
      (thirdNeighbor_adj hreg (by decide : 3 ≤ 7) hu_inj hu_adj 0).symm
    rw [hadj_uv]; decide
  have h15 : mMatrix G (u 1) (v 5) = 0 := huv0 (by decide) (by decide) (by decide)
  have h23 : mMatrix G (u 3) (u 5) = 1 := by
    refine mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u 4)
      (fun h ↦ by cases hu_inj h) ?_ (by rw [hadj_uu]; decide) (by rw [hadj_uu]; decide)
    rw [hadj_uu]; decide
  have h24 : mMatrix G (u 3) (v 0) = 0 := huv0 (by decide) (by decide) (by decide)
  have h25 : mMatrix G (u 3) (v 5) = 0 := huv0 (by decide) (by decide) (by decide)
  have h34 : mMatrix G (u 5) (v 0) = 0 := huv0 (by decide) (by decide) (by decide)
  have h35 : mMatrix G (u 5) (v 5) = 2 :=
    mMatrix_apply_of_adj_of_four_le_egirth G heg4
      (thirdNeighbor_adj hreg (by decide : 3 ≤ 7) hu_inj hu_adj 5)
  have h45 : mMatrix G (v 0) (v 5) = 0 := by
    have hne : v 0 ≠ v 5 := fun h ↦ by cases hv_inj h
    rw [mMatrix_apply_of_ne_of_not_adj G hne (hv_nadj 0 5)]
    have hinter : G.neighborFinset (v 0) ∩ G.neighborFinset (v 5) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨_, k, _, hk2, hge, hdir⟩ :=
        commonNeighbor_thirdNeighbor_imp_of_five_le_egirth hreg (by decide : 5 ≤ 7) heg7
          hu_inj hu_adj (by decide : (0 : ZMod 7) ≠ 5) hw.1 hw.2
      have hk3 : k = 3 := by omega
      subst hk3
      rcases hdir with h | h <;> revert h <;> decide
    rw [hinter, Finset.card_empty, Nat.cast_zero]
  have hsymm : ∀ x y : V, mMatrix G y x = mMatrix G x y := (isHermitian_mMatrix G).apply
  have hsub : (mMatrix G).submatrix ι ι = girth7Submatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ι, girth7Submatrix, hreg, h01, h02, h03, h04, h05, h12, h13, h14, h15,
        h23, h24, h25, h34, h35, h45, hsymm]
  refine not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G ι ?_
  rw [hsub, det_girth7Submatrix]
  norm_num

end GirthSeven

/-! ### 4. Girth At Least Nine (`girth9plus.tex:6-47`) -/

section GirthNinePlus

/-- The `7 × 7` principal submatrix `M_{TT}` arising from `T = [u₀, u₁, v₁, u₃, u₄, v₃, u₆]` in
the corona of a girth cycle of length `g ≥ 9` (`girth9plus.tex:15-26`). -/
def girth9PlusSubmatrix : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of ![
    ![3, 2, 1, 0, 0, 0, 0],
    ![2, 3, 2, 1, 0, 0, 0],
    ![1, 2, 3, 0, 0, 0, 0],
    ![0, 1, 0, 3, 2, 2, 0],
    ![0, 0, 0, 2, 3, 1, 1],
    ![0, 0, 0, 2, 1, 3, 0],
    ![0, 0, 0, 0, 1, 0, 3]
  ]

/-- Definitional expansion of `girth9PlusSubmatrix`. -/
theorem girth9PlusSubmatrix_def :
    girth9PlusSubmatrix = Matrix.of
      ![![3, 2, 1, 0, 0, 0, 0], ![2, 3, 2, 1, 0, 0, 0], ![1, 2, 3, 0, 0, 0, 0],
        ![0, 1, 0, 3, 2, 2, 0], ![0, 0, 0, 2, 3, 1, 1], ![0, 0, 0, 2, 1, 3, 0],
        ![0, 0, 0, 0, 1, 0, 3]] := rfl

/-- Entrywise evaluation of `girth9PlusSubmatrix`. -/
@[simp, grind =]
theorem girth9PlusSubmatrix_apply (i j : Fin 7) :
    girth9PlusSubmatrix i j =
      ![![(3 : ℝ), 2, 1, 0, 0, 0, 0], ![2, 3, 2, 1, 0, 0, 0], ![1, 2, 3, 0, 0, 0, 0],
        ![0, 1, 0, 3, 2, 2, 0], ![0, 0, 0, 2, 3, 1, 1], ![0, 0, 0, 2, 1, 3, 0],
        ![0, 0, 0, 0, 1, 0, 3]] i j := rfl

/-- The determinant of `girth9PlusSubmatrix` is `-16`. -/
theorem det_girth9PlusSubmatrix : girth9PlusSubmatrix.det = -16 := by
  let L : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0, 0, 0], ![1 / 3, 4 / 5, 1, 0, 0, 0, 0],
      ![0, 3 / 5, -1 / 2, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 0],
      ![0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, -1, 0, 1]]
  let U : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of
    ![![3, 2, 1, 0, 0, 0, 0], ![0, 5 / 3, 4 / 3, 1, 0, 0, 0], ![0, 0, 8 / 5, -4 / 5, 0, 0, 0],
      ![0, 0, 0, 2, 2, 2, 0], ![0, 0, 0, 0, 1, -1, 1], ![0, 0, 0, 0, 0, 1, 2],
      ![0, 0, 0, 0, 0, 0, 1]]
  let σ : Equiv.Perm (Fin 7) := Equiv.swap 5 6
  have hmul : girth9PlusSubmatrix.submatrix σ id = L * U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [girth9PlusSubmatrix, σ, Equiv.swap_apply_def, L, U, Matrix.mul_apply,
        Fin.sum_univ_seven] <;> norm_num
  have hprod : (Equiv.Perm.sign σ : ℝ) * girth9PlusSubmatrix.det = 16 := by
    rw [← Matrix.det_permute σ girth9PlusSubmatrix,
      det_of_lu_one _ L U
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [L])
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [U])
        hmul (by norm_num [Fin.prod_univ_seven, L])]
    norm_num [Fin.prod_univ_seven, U]
  rw [Equiv.Perm.sign_swap (by decide : (5 : Fin 7) ≠ 6)] at hprod
  norm_num at hprod
  linarith

private lemma zmod_natCast_ne_of_lt {g a b : ℕ} (ha : a < g) (hb : b < g) (hne : a ≠ b) :
    (a : ZMod g) ≠ (b : ZMod g) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact hne hv

private lemma not_adj_cycle_natCast_of_ge_nine {V : Type*} {G : SimpleGraph V} {g : ℕ}
    [NeZero g] (hg9 : 9 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V}
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1)))
    {a b : ℕ} (ha : a ≤ 7) (hb : b ≤ 7) (h1 : b ≠ a + 1) (h2 : a ≠ b + 1) :
    ¬ G.Adj (u (a : ZMod g)) (u (b : ZMod g)) := by
  rw [cycle_adj_iff_of_egirth hgirth u hu_inj hu_adj]
  rintro (h | h)
  · have h' : (b : ZMod g) = ((a + 1 : ℕ) : ZMod g) := by simpa [Nat.cast_add] using h
    exact zmod_natCast_ne_of_lt (by omega) (by omega) h1 h'
  · have h' : (a : ZMod g) = ((b + 1 : ℕ) : ZMod g) := by
      have h0 := eq_sub_iff_add_eq.mp h
      simpa [Nat.cast_add] using h0.symm
    exact zmod_natCast_ne_of_lt (by omega) (by omega) h2 h'

private lemma zmod_sub_one_ne_natCast_of_ge_nine {g a b : ℕ} (hg9 : 9 ≤ g)
    (ha : a ≤ 6) (hb : b ≤ 6) (hba : a = 0 ∨ b + 1 ≠ a) :
    ((a : ZMod g) - 1) ≠ (b : ZMod g) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · intro h
    have h1 : (0 : ZMod g) - 1 = (b : ZMod g) := by simpa using h
    have hsum : ((b + 1 : ℕ) : ZMod g) = (0 : ℕ) := by
      have h0 : (b : ZMod g) + 1 = 0 := by linear_combination -h1
      simpa [Nat.cast_add] using h0
    exact zmod_natCast_ne_of_lt (by omega) (by omega) (by omega) hsum
  · have heq : (a : ZMod g) - 1 = ((a - 1 : ℕ) : ZMod g) := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ a)]
    rw [heq]
    exact zmod_natCast_ne_of_lt (by omega) (by omega) (by omega)

private lemma not_adj_cycle_sub_one_natCast_of_ge_nine {V : Type*} {G : SimpleGraph V} {g : ℕ}
    [NeZero g] (hg9 : 9 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V}
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1)))
    {a b : ℕ} (ha : a ≤ 6) (hb : b ≤ 6)
    (h1 : a = 0 → 0 < b ∧ b ≤ 6) (h2 : 1 ≤ a → b + 2 ≠ a ∧ a ≠ b) :
    ¬ G.Adj (u ((a : ZMod g) - 1)) (u (b : ZMod g)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have ⟨hb0, hb6⟩ := h1 rfl
    rw [Nat.cast_zero, zero_sub, cycle_adj_iff_of_egirth hgirth u hu_inj hu_adj]
    rintro (h | h)
    · have h' : (b : ZMod g) = (0 : ℕ) := by simpa using h
      exact zmod_natCast_ne_of_lt (by omega) (by omega) (by omega) h'
    · have hsum : ((b + 2 : ℕ) : ZMod g) = (0 : ℕ) := by
        have h0 : (b : ZMod g) + 2 = 0 := by
          have := eq_sub_iff_add_eq.mp h
          linear_combination this
        simpa [Nat.cast_add] using h0
      exact zmod_natCast_ne_of_lt (by omega) (by omega) (by omega) hsum
  · have ⟨hba, hab⟩ := h2 (by omega)
    have heq : (a : ZMod g) - 1 = ((a - 1 : ℕ) : ZMod g) := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ a)]
    rw [heq]
    exact not_adj_cycle_natCast_of_ge_nine hg9 hgirth hu_inj hu_adj
      (by omega) (by omega) (by omega) (by omega)

private lemma mMatrix_uu_zero_of_ge_nine {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g]
    (hg9 : 9 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V}
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1))) {a b : ℕ}
    (h : a ≤ 6 ∧ b ≤ 6 ∧ a ≠ b ∧ b ≠ a + 1 ∧ a ≠ b + 1 ∧ b ≠ a + 2 ∧ a ≠ b + 2 ∧
      (a = 0 → 0 < b)) :
    mMatrix G (u (a : ZMod g)) (u (b : ZMod g)) = 0 := by
  rcases h with ⟨ha, hb, hab, h1, h2, hd1, hd2, h0⟩
  have hsucc : ¬ G.Adj (u ((a + 1 : ℕ) : ZMod g)) (u (b : ZMod g)) :=
    not_adj_cycle_natCast_of_ge_nine hg9 hgirth hu_inj hu_adj
      (a := a + 1) (b := b) (by omega) (by omega) hd1 (by omega)
  refine mMatrix_apply_zero_of_cycle hreg (by omega : 3 ≤ g) hu_inj hu_adj (a : ZMod g)
    (fun he ↦ zmod_natCast_ne_of_lt (by omega) (by omega) hab (hu_inj he))
    (not_adj_cycle_natCast_of_ge_nine hg9 hgirth hu_inj hu_adj (by omega) (by omega) h1 h2)
    (not_adj_cycle_sub_one_natCast_of_ge_nine hg9 hgirth hu_inj hu_adj ha hb
      (fun hz ↦ ⟨h0 hz, hb⟩) (fun _ ↦ ⟨hd2.symm, hab⟩))
    (by simpa [Nat.cast_add] using hsucc) ?_
  rw [G.adj_comm,
    cycle_adj_thirdNeighbor_iff_of_five_le_egirth hreg (by omega : 5 ≤ g) hgirth hu_inj hu_adj]
  exact zmod_natCast_ne_of_lt (by omega) (by omega) hab.symm

private lemma mMatrix_uv_zero_of_ge_nine {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {g : ℕ} [NeZero g]
    (hg9 : 9 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) {u : ZMod g → V}
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod g, G.Adj (u t) (u (t + 1)))
    {a b : ℕ} (h : a ≤ 6 ∧ b ≤ 6 ∧ a ≠ b ∧ b ≠ a + 1 ∧ a ≠ b + 1) :
    mMatrix G (u (a : ZMod g)) (thirdNeighbor G hreg (by omega) u hu_inj hu_adj (b : ZMod g)) =
      0 := by
  rcases h with ⟨ha, hb, hab, h1, h2⟩
  have hadj_uv :=
    cycle_adj_thirdNeighbor_iff_of_five_le_egirth hreg (by omega : 5 ≤ g) hgirth hu_inj hu_adj
  have hv_ext := thirdNeighbor_notMem_range_of_egirth hreg (by omega : 3 ≤ g) hgirth hu_inj hu_adj
  refine mMatrix_apply_zero_of_cycle hreg (by omega : 3 ≤ g) hu_inj hu_adj (a : ZMod g)
    (fun he ↦ hv_ext (b : ZMod g) ⟨(a : ZMod g), he⟩)
    (by rw [hadj_uv]; exact zmod_natCast_ne_of_lt (by omega) (by omega) hab)
    (by rw [hadj_uv]; exact zmod_sub_one_ne_natCast_of_ge_nine hg9 ha hb (by omega))
    (by
      rw [hadj_uv]
      have hne : ((a + 1 : ℕ) : ZMod g) ≠ (b : ZMod g) :=
        zmod_natCast_ne_of_lt (by omega) (by omega) h1.symm
      simpa [Nat.cast_add] using hne)
    (not_adj_thirdNeighbor_of_seven_le_egirth hreg (by omega : 7 ≤ g) hgirth hu_inj hu_adj _ _)

/-- Every finite cubic graph of girth at least `9` has an eigenvalue in `(-2, 0)`
(`girth9plus.tex:6-47`). -/
theorem not_noEigenvaluesInOpenNegTwoZero_of_nine_le_girth {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hgirth : 9 ≤ G.girth) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  have : Nonempty V := nonempty_of_three_le_girth (G := G) (by omega)
  obtain ⟨_, heg, v₀, c, hc, hlen⟩ := three_le_girth_of_isRegularOfDegree_three G hreg
  let g := G.girth
  have hg9 : 9 ≤ g := hgirth
  have hg5 : 5 ≤ g := by omega
  have hg3 : 3 ≤ g := by omega
  have : NeZero g := ⟨by omega⟩
  have heg_g : (g : ℕ∞) ≤ G.egirth := by rw [← heg]
  have heg5 : (5 : ℕ∞) ≤ G.egirth := (Nat.cast_le.mpr hg5).trans heg_g
  have heg4 : (4 : ℕ∞) ≤ G.egirth := (Nat.cast_le.mpr (by omega : 4 ≤ g)).trans heg_g
  obtain ⟨_, u₀, hu₀_inj, hu₀_adj⟩ := exists_cycleMap_of_isCycle hc
  obtain ⟨u, hu_inj, hu_adj⟩ := transport_cycleMap (g := g) hlen u₀ hu₀_inj hu₀_adj
  let v := thirdNeighbor G hreg hg3 u hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth hreg hg5 heg_g hu_inj hu_adj
  have hv_ext := thirdNeighbor_notMem_range_of_egirth hreg hg3 heg_g hu_inj hu_adj
  have hv_nadj : ∀ i j : ZMod g, ¬ G.Adj (v i) (v j) :=
    not_adj_thirdNeighbor_of_seven_le_egirth hreg (by omega : 7 ≤ g) heg_g hu_inj hu_adj
  have hadj_uv : ∀ i j : ZMod g, G.Adj (u j) (v i) ↔ j = i :=
    cycle_adj_thirdNeighbor_iff_of_five_le_egirth hreg hg5 heg_g hu_inj hu_adj
  let u' : ℕ → V := fun n ↦ u (n : ZMod g)
  let v' : ℕ → V := fun n ↦ v (n : ZMod g)
  have hadj_step : ∀ a : ℕ, G.Adj (u' a) (u' (a + 1)) := fun a ↦ by
    simpa [u', Nat.cast_add] using hu_adj (a : ZMod g)
  have huu0 : ∀ {a b : ℕ},
      (a ≤ 6 ∧ b ≤ 6 ∧ a ≠ b ∧ b ≠ a + 1 ∧ a ≠ b + 1 ∧ b ≠ a + 2 ∧ a ≠ b + 2 ∧
        (a = 0 → 0 < b)) → mMatrix G (u' a) (u' b) = 0 :=
    fun h ↦ mMatrix_uu_zero_of_ge_nine hreg hg9 heg_g hu_inj hu_adj h
  have huv0 : ∀ {a b : ℕ}, (a ≤ 6 ∧ b ≤ 6 ∧ a ≠ b ∧ b ≠ a + 1 ∧ a ≠ b + 1) →
      mMatrix G (u' a) (v' b) = 0 :=
    fun h ↦ mMatrix_uv_zero_of_ge_nine hreg hg9 heg_g hu_inj hu_adj h
  have hsymm : ∀ x y : V, mMatrix G y x = mMatrix G x y := (isHermitian_mMatrix G).apply
  have h01 : mMatrix G (u' 0) (u' 1) = 2 :=
    mMatrix_apply_of_adj_of_four_le_egirth G heg4 (hadj_step 0)
  have h02 : mMatrix G (u' 0) (v' 1) = 1 := by
    refine mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u' 1)
      (fun h ↦ hv_ext _ ⟨_, h⟩) ?_ (hadj_step 0) (thirdNeighbor_adj hreg hg3 hu_inj hu_adj _).symm
    rw [hadj_uv]
    exact zmod_natCast_ne_of_lt (by omega) (by omega) (by decide)
  have h03 : mMatrix G (u' 0) (u' 3) = 0 := huu0 (by decide)
  have h04 : mMatrix G (u' 0) (u' 4) = 0 := huu0 (by decide)
  have h05 : mMatrix G (u' 0) (v' 3) = 0 := huv0 (by decide)
  have h06 : mMatrix G (u' 0) (u' 6) = 0 := huu0 (by decide)
  have h12 : mMatrix G (u' 1) (v' 1) = 2 :=
    mMatrix_apply_of_adj_of_four_le_egirth G heg4 (thirdNeighbor_adj hreg hg3 hu_inj hu_adj _)
  have h13 : mMatrix G (u' 1) (u' 3) = 1 :=
    mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u' 2)
      (fun h ↦ zmod_natCast_ne_of_lt (by omega) (by omega) (by decide) (hu_inj h))
      (not_adj_cycle_natCast_of_ge_nine hg9 heg_g hu_inj hu_adj
        (by decide) (by decide) (by decide) (by decide))
      (hadj_step 1) (hadj_step 2).symm
  have h14 : mMatrix G (u' 1) (u' 4) = 0 := huu0 (by decide)
  have h15 : mMatrix G (u' 1) (v' 3) = 0 := huv0 (by decide)
  have h16 : mMatrix G (u' 1) (u' 6) = 0 := huu0 (by decide)
  have h32 : mMatrix G (u' 3) (v' 1) = 0 := huv0 (by decide)
  have h23 : mMatrix G (v' 1) (u' 3) = 0 := (hsymm _ _).trans h32
  have h42 : mMatrix G (u' 4) (v' 1) = 0 := huv0 (by decide)
  have h24 : mMatrix G (v' 1) (u' 4) = 0 := (hsymm _ _).trans h42
  have h25 : mMatrix G (v' 1) (v' 3) = 0 := by
    have hne : v' 1 ≠ v' 3 := fun h ↦
      zmod_natCast_ne_of_lt (by omega) (by omega) (by decide) (hv_inj h)
    rw [mMatrix_apply_of_ne_of_not_adj G hne (hv_nadj _ _),
      Finset.disjoint_iff_inter_eq_empty.mp
        (disjoint_neighborFinset_thirdNeighbor_of_nine_le_egirth hreg hg9 heg_g hu_inj hu_adj
          (zmod_natCast_ne_of_lt (a := 1) (b := 3) (by omega) (by omega) (by decide))),
      Finset.card_empty, Nat.cast_zero]
  have h62 : mMatrix G (u' 6) (v' 1) = 0 := huv0 (by decide)
  have h26 : mMatrix G (v' 1) (u' 6) = 0 := (hsymm _ _).trans h62
  have h34 : mMatrix G (u' 3) (u' 4) = 2 :=
    mMatrix_apply_of_adj_of_four_le_egirth G heg4 (hadj_step 3)
  have h35 : mMatrix G (u' 3) (v' 3) = 2 :=
    mMatrix_apply_of_adj_of_four_le_egirth G heg4 (thirdNeighbor_adj hreg hg3 hu_inj hu_adj _)
  have h36 : mMatrix G (u' 3) (u' 6) = 0 := huu0 (by decide)
  have h45 : mMatrix G (u' 4) (v' 3) = 1 := by
    refine mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u' 3)
      (fun h ↦ hv_ext _ ⟨_, h⟩) ?_ (hadj_step 3).symm
      (thirdNeighbor_adj hreg hg3 hu_inj hu_adj _).symm
    rw [hadj_uv]
    exact zmod_natCast_ne_of_lt (by omega) (by omega) (by decide)
  have h46 : mMatrix G (u' 4) (u' 6) = 1 :=
    mMatrix_apply_of_commonNeighbor_of_five_le_egirth G heg5 (u' 5)
      (fun h ↦ zmod_natCast_ne_of_lt (by omega) (by omega) (by decide) (hu_inj h))
      (not_adj_cycle_natCast_of_ge_nine hg9 heg_g hu_inj hu_adj
        (by decide) (by decide) (by decide) (by decide))
      (hadj_step 4) (hadj_step 5).symm
  have h65 : mMatrix G (u' 6) (v' 3) = 0 := huv0 (by decide)
  have h56 : mMatrix G (v' 3) (u' 6) = 0 := (hsymm _ _).trans h65
  let ι : Fin 7 → V := ![u' 0, u' 1, v' 1, u' 3, u' 4, v' 3, u' 6]
  have hsub : (mMatrix G).submatrix ι ι = girth9PlusSubmatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ι, girth9PlusSubmatrix, hreg, h01, h02, h03, h04, h05, h06,
        h12, h13, h14, h15, h16, h23, h32, h24, h42, h25, h26, h62,
        h34, h35, h36, h45, h46, h56, h65, hsymm]
  refine not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G ι ?_
  rw [hsub, det_girth9PlusSubmatrix]
  norm_num

end GirthNinePlus

end Papers.arxiv_2506_05861
