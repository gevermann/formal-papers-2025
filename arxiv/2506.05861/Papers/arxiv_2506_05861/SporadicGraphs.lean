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

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import Papers.arxiv_2506_05861.CirculantFamily
public import Papers.arxiv_2506_05861.SporadicGraphsDodecahedron
public import Papers.arxiv_2506_05861.TutteEightCage

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Spectra of the Five Sporadic Cubic Graphs (`arXiv:2506.05861v1`)

This module computes the exact real adjacency characteristic polynomials and establishes
`NoEigenvaluesInOpenNegTwoZero` for the four remaining sporadic cubic graphs listed in
`easypart.tex` (`5-14`), and imports `TutteEightCage` for the fifth (Tutte's `8`-cage):

1. **3-prism** (`completeGraph (Fin 3) □ completeGraph (Fin 2)`):
   `3`-regular, connected, girth `3`, isomorphic to `cubicFamilyGraph 1`, characteristic
   polynomial `(X - 3) * (X - 1) * X ^ 2 * (X + 2) ^ 2`.
2. **Complete bipartite graph `K₃,₃`** (`SimpleGraph.completeEquipartiteGraph 2 3` and
   `completeBipartiteGraph (Fin 3) (Fin 3)`): characteristic polynomial
   `(X - 3) * (X + 3) * X ^ 4`.
3. **Petersen graph** (`SimpleGraph.petersenGraph`):
   `IsSRGWith 10 3 0 1`, connected, girth `5`, characteristic polynomial
   `(X - 3) * (X - 1) ^ 5 * (X + 2) ^ 4`.
4. **Dodecahedron** (`SimpleGraph.dodecahedronGraph`):
   reindexed as a `10 × 10` block-circulant matrix with `2 × 2` blocks, giving characteristic
   polynomial `(X - 3) * (X ^ 2 - 5) ^ 3 * (X - 1) ^ 5 * X ^ 4 * (X + 2) ^ 4`, together with
   explicit root multiplicity counts (`1` has multiplicity `5` and `3` has multiplicity `1`)
   documenting the typographic erratum in `easypart.tex:10`.

## Main declarations

- `Papers.«arxiv-2506.05861».charpoly_adjMatrix_threePrism`,
  `Papers.«arxiv-2506.05861».noEigenvaluesInOpenNegTwoZero_threePrism`,
  `Papers.«arxiv-2506.05861».nonempty_iso_cubicFamilyGraph_one_threePrism`: 3-prism results.
- `Papers.«arxiv-2506.05861».completeBipartiteFinThreeIsoEquipartite`,
  `Papers.«arxiv-2506.05861».charpoly_adjMatrix_completeEquipartite_two_three`,
  `Papers.«arxiv-2506.05861».noEigenvaluesInOpenNegTwoZero_completeEquipartite_two_three`:
  `K₃,₃` results.
- `Papers.«arxiv-2506.05861».isSRGWith_petersenGraph`,
  `Papers.«arxiv-2506.05861».charpoly_adjMatrix_petersenGraph`,
  `Papers.«arxiv-2506.05861».noEigenvaluesInOpenNegTwoZero_petersenGraph`,
  `Papers.«arxiv-2506.05861».egirth_petersenGraph`,
  `Papers.«arxiv-2506.05861».girth_petersenGraph`: Petersen graph results.
- `Papers.«arxiv-2506.05861».charpoly_adjMatrix_dodecahedronGraph`,
  `Papers.«arxiv-2506.05861».noEigenvaluesInOpenNegTwoZero_dodecahedronGraph`,
  `Papers.«arxiv-2506.05861».roots_count_one_dodecahedronGraph`,
  `Papers.«arxiv-2506.05861».roots_count_three_dodecahedronGraph`: Dodecahedron spectrum and
  erratum witness.

## Source correspondence

- `easypart.tex` (`5-14`): exact spectra and avoidance of `(-2, 0)` for the five sporadic graphs.
-/

@[expose] public section

open scoped BigOperators Finset Kronecker Matrix Polynomial

namespace Papers.arxiv_2506_05861

/-! ### 1. The 3-Prism `K₃ □ K₂` -/

section ThreePrism

/-- The 3-prism `K₃ □ K₂` is `3`-regular. -/
theorem isRegularOfDegree_threePrism :
    (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)).IsRegularOfDegree 3 :=
  show ∀ v : Fin 3 × Fin 2,
      (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)).degree v = 3 by
    decide

/-- The 3-prism `K₃ □ K₂` is connected. -/
theorem connected_threePrism :
    (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)).Connected := by
  have : Nonempty (Fin 3 × Fin 2) := ⟨(0, 0)⟩
  refine SimpleGraph.Connected.mk fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ ↦ ?_
  have h1 : (SimpleGraph.completeGraph (Fin 3) □
      SimpleGraph.completeGraph (Fin 2)).Reachable (u₁, u₂) (v₁, u₂) := by
    by_cases h : u₁ = v₁
    · subst h; exact .refl _
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨h, rfl⟩)
  have h2 : (SimpleGraph.completeGraph (Fin 3) □
      SimpleGraph.completeGraph (Fin 2)).Reachable (v₁, u₂) (v₁, v₂) := by
    by_cases h : u₂ = v₂
    · subst h; exact .refl _
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨h, rfl⟩)
  exact h1.trans h2

/-- The 3-prism `K₃ □ K₂` has extended girth `egirth = 3`. -/
theorem egirth_threePrism :
    (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)).egirth = 3 := by
  refine le_antisymm ?_ SimpleGraph.three_le_egirth
  have h01 : (SimpleGraph.completeGraph (Fin 3) □
      SimpleGraph.completeGraph (Fin 2)).Adj (0, 0) (1, 0) :=
    Or.inl ⟨by decide, rfl⟩
  have h12 : (SimpleGraph.completeGraph (Fin 3) □
      SimpleGraph.completeGraph (Fin 2)).Adj (1, 0) (2, 0) :=
    Or.inl ⟨by decide, rfl⟩
  have h20 : (SimpleGraph.completeGraph (Fin 3) □
      SimpleGraph.completeGraph (Fin 2)).Adj (2, 0) (0, 0) :=
    Or.inl ⟨by decide, rfl⟩
  let c : (SimpleGraph.completeGraph (Fin 3) □
      SimpleGraph.completeGraph (Fin 2)).Walk (0, 0) (0, 0) :=
    .cons h01 (.cons h12 (.cons h20 .nil))
  have hc : c.IsCycle := by
    refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [c]⟩
    rw [SimpleGraph.Walk.isPath_def]
    change ([(1, 0), (2, 0), (0, 0)] : List (Fin 3 × Fin 2)).Nodup
    decide
  exact hc.egirth_le_length

/-- The 3-prism `K₃ □ K₂` has `ℕ`-valued girth `3`. -/
theorem girth_threePrism :
    (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)).girth = 3 := by
  rw [SimpleGraph.girth, egirth_threePrism]
  rfl

private def cubicOneToThreePrismFun : Fin 1 × Fin 6 → Fin 3 × Fin 2
  | (_, 0) => (0, 0)
  | (_, 1) => (0, 1)
  | (_, 2) => (1, 0)
  | (_, 3) => (2, 1)
  | (_, 4) => (2, 0)
  | (_, 5) => (1, 1)

private def threePrismToCubicOneFun : Fin 3 × Fin 2 → Fin 1 × Fin 6
  | (0, 0) => (0, 0)
  | (0, 1) => (0, 1)
  | (1, 0) => (0, 2)
  | (2, 1) => (0, 3)
  | (2, 0) => (0, 4)
  | (1, 1) => (0, 5)

/-- `cubicFamilyGraph 1` (`X(1)`) is isomorphic to the 3-prism `K₃ □ K₂`. -/
theorem nonempty_iso_cubicFamilyGraph_one_threePrism :
    Nonempty (cubicFamilyGraph 1 ≃g
      SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)) :=
  ⟨{ toFun := cubicOneToThreePrismFun
     invFun := threePrismToCubicOneFun
     left_inv := fun ⟨i, a⟩ ↦ by fin_cases i; fin_cases a <;> decide
     right_inv := fun ⟨u, v⟩ ↦ by fin_cases u <;> fin_cases v <;> decide
     map_rel_iff' := fun {p q} ↦ by
       rcases p with ⟨i, a⟩
       rcases q with ⟨j, b⟩
       fin_cases i; fin_cases j; fin_cases a <;> fin_cases b <;> decide }⟩

/-- Exact real adjacency characteristic polynomial of the 3-prism `K₃ □ K₂`:
`(X - 3) * (X - 1) * X ^ 2 * (X + 2) ^ 2`. -/
theorem charpoly_adjMatrix_threePrism :
    ((SimpleGraph.completeGraph (Fin 3) □
        SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 3) * (Polynomial.X - 1) * Polynomial.X ^ 2 * (Polynomial.X + 2) ^ 2 := by
  let A₃ := (SimpleGraph.completeGraph (Fin 3)).adjMatrix ℝ
  let A₂ := (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ
  have hA₂_char : (-A₂).charpoly = Polynomial.X ^ 2 - 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      Matrix.neg_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, ne_eq,
      Fin.isValue, A₂, SimpleGraph.completeGraph_eq_top]
    norm_num
    ring
  have hA₃_char : A₃.charpoly = (Polynomial.X - 2) * (Polynomial.X + 1) ^ 2 := by
    simpa only [A₃, SimpleGraph.completeGraph_eq_top] using
      SimpleGraph.charpoly_adjMatrix_top_fin_three ℝ
  refine Polynomial.funext fun x ↦ ?_
  have hre : Matrix.reindex (Equiv.prodComm (Fin 3) (Fin 2)) (Equiv.prodComm (Fin 3) (Fin 2))
      (Matrix.scalar (Fin 3 × Fin 2) x -
        (SimpleGraph.completeGraph (Fin 3) □
          SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ) =
      (-A₂).kroneckerSum (Matrix.scalar (Fin 3) x - A₃) := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_boxProd, Matrix.kroneckerSum_apply,
      Matrix.neg_apply, A₂, A₃]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj, sub_eq_add_neg, add_comm]
  have hdet : (Matrix.scalar (Fin 3 × Fin 2) x -
      (SimpleGraph.completeGraph (Fin 3) □
        SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ).det =
      ((-A₂).kroneckerSum (Matrix.scalar (Fin 3) x - A₃)).det := by
    rw [← hre, Matrix.det_reindex_self]
  rw [Matrix.eval_charpoly, hdet, Matrix.det_kroneckerSum_eq_det_aeval_neg_charpoly,
    Fintype.card_fin 2, Fintype.card_fin 3, show (-1 : ℝ) ^ (2 * 3) = 1 by norm_num, one_mul,
    hA₂_char]
  have haeval : Polynomial.aeval (-(Matrix.scalar (Fin 3) x - A₃))
      (Polynomial.X ^ 2 - 1 : ℝ[X]) =
      (Matrix.scalar (Fin 3) (x - 1) - A₃) * (Matrix.scalar (Fin 3) (x + 1) - A₃) := by
    have haeval_lhs :
        Polynomial.aeval (-(Matrix.scalar (Fin 3) x - A₃)) (Polynomial.X ^ 2 - 1 : ℝ[X]) =
          (Matrix.scalar (Fin 3) x - A₃) ^ 2 - 1 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, neg_sq]
    have hm1 : Matrix.scalar (Fin 3) x - A₃ - 1 = Matrix.scalar (Fin 3) (x - 1) - A₃ := by
      ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]; ring
    have hp1 : Matrix.scalar (Fin 3) x - A₃ + 1 = Matrix.scalar (Fin 3) (x + 1) - A₃ := by
      ext i j; by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]; ring
    calc
      Polynomial.aeval (-(Matrix.scalar (Fin 3) x - A₃)) (Polynomial.X ^ 2 - 1 : ℝ[X])
          = (Matrix.scalar (Fin 3) x - A₃) ^ 2 - 1 := haeval_lhs
      _ = (Matrix.scalar (Fin 3) x - A₃ - 1) * (Matrix.scalar (Fin 3) x - A₃ + 1) := by
            rw [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← sq]
            abel
      _ = (Matrix.scalar (Fin 3) (x - 1) - A₃) * (Matrix.scalar (Fin 3) (x + 1) - A₃) := by
            rw [hm1, hp1]
  rw [haeval, Matrix.det_mul, ← Matrix.eval_charpoly, ← Matrix.eval_charpoly, hA₃_char]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  ring

/-- The 3-prism `K₃ □ K₂` has no adjacency eigenvalues in `(-2, 0)`. -/
theorem noEigenvaluesInOpenNegTwoZero_threePrism :
    NoEigenvaluesInOpenNegTwoZero
      (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 2)) := by
  rw [noEigenvaluesInOpenNegTwoZero_iff_forall_eval_charpoly_ne_zero]
  intro x ⟨hm2, h0⟩
  rw [charpoly_adjMatrix_threePrism]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero 2 h0.ne))
    (pow_ne_zero 2 (by linarith)) <;> linarith

end ThreePrism

/-! ### 2. The Complete Bipartite Graph `K₃,₃` -/

section CompleteBipartiteThreeThree

/-- Explicit isomorphism
`completeBipartiteGraph (Fin 3) (Fin 3) ≃g SimpleGraph.completeEquipartiteGraph 2 3`. -/
def completeBipartiteFinThreeIsoEquipartite :
    completeBipartiteGraph (Fin 3) (Fin 3) ≃g SimpleGraph.completeEquipartiteGraph 2 3 where
  toFun
    | .inl i => (0, i)
    | .inr j => (1, j)
  invFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  left_inv x := by cases x <;> simp
  right_inv p := by
    rcases p with ⟨a, i⟩
    fin_cases a <;> simp
  map_rel_iff' := by
    rintro (i | i) (j | j) <;> simp [SimpleGraph.completeEquipartiteGraph]

/-- Exact real adjacency characteristic polynomial of `K₃,₃` (`completeEquipartiteGraph 2 3`):
`(X - 3) * (X + 3) * X ^ 4`. -/
theorem charpoly_adjMatrix_completeEquipartite_two_three :
    ((SimpleGraph.completeEquipartiteGraph 2 3).adjMatrix ℝ).charpoly =
      (Polynomial.X - 3) * (Polynomial.X + 3) * Polynomial.X ^ 4 := by
  rw [SimpleGraph.charpoly_adjMatrix_completeEquipartiteGraph (r := 2) (n := 3)
    (by decide) (by decide)]
  norm_num
  rw [show Polynomial.C (3 : ℝ) = 3 from map_ofNat Polynomial.C 3]

/-- `completeEquipartiteGraph 2 3` (`K₃,₃`) has no adjacency eigenvalues in `(-2, 0)`. -/
theorem noEigenvaluesInOpenNegTwoZero_completeEquipartite_two_three :
    NoEigenvaluesInOpenNegTwoZero (SimpleGraph.completeEquipartiteGraph 2 3) := by
  intro i ⟨hm2, h0⟩
  have h := SimpleGraph.adjEigenvalues_completeEquipartiteGraph_two (n := 3) (by decide) i
  split_ifs at h <;> norm_num at h <;> linarith

end CompleteBipartiteThreeThree

/-! ### 3. The Petersen Graph -/

section Petersen

private lemma card_commonNeighbors_petersenGraph_eq (u v : Fin 5 × Bool) :
    Fintype.card (SimpleGraph.petersenGraph.commonNeighbors u v) =
      (Finset.univ.filter fun w ↦
        SimpleGraph.petersenGraph.Adj u w ∧ SimpleGraph.petersenGraph.Adj v w).card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    ⟨fun ⟨w, hw⟩ ↦ ⟨w, by simpa [SimpleGraph.mem_commonNeighbors] using hw⟩,
     fun ⟨w, hw⟩ ↦ ⟨w, by simpa [SimpleGraph.mem_commonNeighbors] using hw⟩,
     fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- The Petersen graph is strongly regular with parameters `(10, 3, 0, 1)`. -/
theorem isSRGWith_petersenGraph : SimpleGraph.petersenGraph.IsSRGWith 10 3 0 1 where
  card := by simp
  regular := SimpleGraph.isRegularOfDegree_petersenGraph
  of_adj u v huv := by
    rw [card_commonNeighbors_petersenGraph_eq]
    revert u v huv
    decide
  of_not_adj u v hne hnadj := by
    rw [card_commonNeighbors_petersenGraph_eq]
    revert u v hne hnadj
    decide

/-- The Petersen graph is connected. -/
theorem connected_petersenGraph : SimpleGraph.petersenGraph.Connected :=
  isSRGWith_petersenGraph.connected (by decide) (by decide)

/-- The Petersen graph has extended girth `egirth = 5`. -/
theorem egirth_petersenGraph : SimpleGraph.petersenGraph.egirth = 5 := by
  refine le_antisymm ?_ (SimpleGraph.le_egirth.mpr fun u w hw ↦ ?_)
  · have h01 : SimpleGraph.petersenGraph.Adj (0, false) (1, false) := by decide
    have h12 : SimpleGraph.petersenGraph.Adj (1, false) (2, false) := by decide
    have h23 : SimpleGraph.petersenGraph.Adj (2, false) (3, false) := by decide
    have h34 : SimpleGraph.petersenGraph.Adj (3, false) (4, false) := by decide
    have h40 : SimpleGraph.petersenGraph.Adj (4, false) (0, false) := by decide
    let c : SimpleGraph.petersenGraph.Walk (0, false) (0, false) :=
      .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h40 .nil))))
    have hc : c.IsCycle := by
      refine SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [c]⟩
      rw [SimpleGraph.Walk.isPath_def]
      change ([(1, false), (2, false), (3, false), (4, false), (0, false)] :
        List (Fin 5 × Bool)).Nodup
      decide
    exact hc.egirth_le_length
  · have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := by
      intro hlen
      rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩ <;> simp at hlen
      rename_i v₁ v₂
      have hcard := isSRGWith_petersenGraph.of_adj u v₂ hc.symm
      have hpos : 0 < Fintype.card (SimpleGraph.petersenGraph.commonNeighbors u v₂) :=
        Fintype.card_pos_iff.mpr ⟨⟨v₁, ha, hb.symm⟩⟩
      omega
    have hne4 : w.length ≠ 4 := by
      intro hlen
      rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | ⟨hd, _ | _⟩⟩⟩⟩ <;> simp at hlen
      rename_i v₁ v₂ v₃
      have hnd := hw.support_nodup
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      obtain ⟨⟨hv₁₂, hv₁₃, hv₁u⟩, ⟨_, hv₂u⟩, _, _⟩ := hnd
      have hnadj : ¬ SimpleGraph.petersenGraph.Adj u v₂ := by
        intro hadj
        have hcard := isSRGWith_petersenGraph.of_adj u v₂ hadj
        have hpos : 0 < Fintype.card (SimpleGraph.petersenGraph.commonNeighbors u v₂) :=
          Fintype.card_pos_iff.mpr ⟨⟨v₁, ha, hb.symm⟩⟩
        omega
      have hcard := isSRGWith_petersenGraph.of_not_adj (fun h ↦ hv₂u h.symm) hnadj
      have h1lt : 1 < Fintype.card (SimpleGraph.petersenGraph.commonNeighbors u v₂) :=
        Fintype.one_lt_card_iff.mpr
          ⟨⟨v₁, ha, hb.symm⟩, ⟨v₃, hd.symm, hc⟩, fun h ↦ hv₁₃ (congrArg Subtype.val h)⟩
      omega
    change ((5 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
    exact Nat.cast_le.mpr (by omega)

/-- The Petersen graph has `ℕ`-valued girth `5`. -/
theorem girth_petersenGraph : SimpleGraph.petersenGraph.girth = 5 := by
  rw [SimpleGraph.girth, egirth_petersenGraph]
  rfl

/-- Exact real adjacency characteristic polynomial of the Petersen graph:
`(X - 3) * (X - 1) ^ 5 * (X + 2) ^ 4`. -/
theorem charpoly_adjMatrix_petersenGraph :
    (SimpleGraph.petersenGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X - 3) * (Polynomial.X - 1) ^ 5 * (Polynomial.X + 2) ^ 4 := by
  have hdisc : SimpleGraph.srgDiscriminant 3 0 1 = 9 := by
    rw [SimpleGraph.srgDiscriminant_def]
    norm_num
  have hsqrt : Real.sqrt (SimpleGraph.srgDiscriminant 3 0 1) = 3 := by
    rw [hdisc, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos_eig : SimpleGraph.srgEigPos 3 0 1 = 1 := by
    rw [SimpleGraph.srgEigPos_def, hsqrt]
    norm_num
  have hneg_eig : SimpleGraph.srgEigNeg 3 0 1 = -2 := by
    rw [SimpleGraph.srgEigNeg_def, hsqrt]
    norm_num
  have hthree := isSRGWith_petersenGraph.hasThreeEigenvalues (by decide) (by decide)
  have hm1_real :
      (SimpleGraph.petersenGraph.eigenvalueMultiplicity (SimpleGraph.srgEigPos 3 0 1) : ℝ) = 5 := by
    rw [isSRGWith_petersenGraph.eigenvalueMultiplicity_srgEigPos_eq (by decide) (by decide), hsqrt]
    norm_num
  have hm1 : SimpleGraph.petersenGraph.eigenvalueMultiplicity 1 = 5 := by
    rw [← hpos_eig]
    exact Nat.cast_injective hm1_real
  have hsum := isSRGWith_petersenGraph.sum_eigenvalueMultiplicity (by decide) (by decide)
  rw [hpos_eig, hneg_eig, hm1] at hsum
  have hm2 : SimpleGraph.petersenGraph.eigenvalueMultiplicity (-2) = 4 := by omega
  rw [hthree.charpoly_eq, hpos_eig, hneg_eig, hm1, hm2]
  simp only [Nat.cast_ofNat, Polynomial.C_ofNat, Polynomial.C_1, Polynomial.C_neg, sub_neg_eq_add]

/-- The Petersen graph has no adjacency eigenvalues in `(-2, 0)`. -/
theorem noEigenvaluesInOpenNegTwoZero_petersenGraph :
    NoEigenvaluesInOpenNegTwoZero SimpleGraph.petersenGraph := by
  rw [noEigenvaluesInOpenNegTwoZero_iff_forall_eval_charpoly_ne_zero]
  intro x ⟨hm2, h0⟩
  rw [charpoly_adjMatrix_petersenGraph]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero 5 (by linarith)))
    (pow_ne_zero 4 (by linarith))
  linarith

end Petersen

end Papers.arxiv_2506_05861
