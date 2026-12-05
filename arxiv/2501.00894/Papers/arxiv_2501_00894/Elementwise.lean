module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Zhang, Peng Ding, "A stronger
   Sylvester's criterion for positive semidefinite matrices", arXiv:2501.00894 (v1),
   https://arxiv.org/abs/2501.00894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2501_00894.InnerSaturated

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Elementwise Characterization of Positive Definite and Positive Semidefinite Matrices

This module formalizes Section 2 of Mingrui Zhang and Peng Ding, *"A stronger Sylvester's
criterion for positive semidefinite matrices"* (`arXiv:2501.00894v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2501_00894.posDef_iff_det_pos_of_consecutive`,
  `Papers.arxiv_2501_00894.exists_updateCornerSymm_posDef`: Proposition 1, characterizing PD
  matrices with PD `(m - 1) × (m - 1)` consecutive corner submatrices and guaranteeing a PD
  symmetric `(1, m)` completion.
* `Papers.arxiv_2501_00894.posSemidef_iff_exists_innerSaturated_det_nonneg_of_consecutive`,
  `Papers.arxiv_2501_00894.exists_updateCornerSymm_posSemidef`: Proposition 2, the PSD analogue
  via inner-saturated principal submatrices.
* `Papers.arxiv_2501_00894.kDiagonalPairs`,
  `Papers.arxiv_2501_00894.posDef_iff_forall_kDiagonal_det_pos`,
  `Papers.arxiv_2501_00894.posSemidef_iff_forall_kDiagonal_innerSaturated`: `k`-diagonal partition
  of upper-triangular entries and layerwise PD/PSD criteria.
* `Papers.arxiv_2501_00894.UpperTriIndex`, `Papers.arxiv_2501_00894.upperTriDagAdj`,
  `Papers.arxiv_2501_00894.upperTriDag_acyclic`,
  `Papers.arxiv_2501_00894.upperTriDag_no_pred_diag`,
  `Papers.arxiv_2501_00894.upperTriDag_reachable_iff_le`,
  `Papers.arxiv_2501_00894.fig1DagAdj`: upper-triangular partial order, dependency DAG,
  reachability characterization, and `m = 4` specialization (Figure 1).
* `Papers.arxiv_2501_00894.posDef_fin4_elementwise_iff`,
  `Papers.arxiv_2501_00894.posSemidef_fin4_pos_inner_elementwise_iff`,
  `Papers.arxiv_2501_00894.sec23EdgeCaseCounterexample`,
  `Papers.arxiv_2501_00894.posSemidef_fin4_zero_one_elementwise_iff`: `4 × 4` elementwise PD/PSD
  characterizations, counterexample to the Section 2.3 edge-case determinant condition, and the
  repaired `X 1 1 = 0` theorem.

## Source correspondence

* `sylvester.tex` (`arXiv:2501.00894v1`):
  - Proposition 1 (, lines 254–256 & 846–851) ->
    `posDef_iff_det_pos_of_consecutive`, `exists_updateCornerSymm_posDef`
  - Proposition 2 (, lines 258–260 & 853–858) ->
    `posSemidef_iff_exists_innerSaturated_det_nonneg_of_consecutive`,
    `exists_updateCornerSymm_posSemidef`
  - Section 2.2 (`k`-diagonals, partial order, and Figure 1 , lines 265–325) ->
    `kDiagonalPairs`, `posDef_iff_forall_kDiagonal_det_pos`,
    `posSemidef_iff_forall_kDiagonal_innerSaturated`, `UpperTriIndex`, `upperTriDagAdj`,
    `upperTriDag_acyclic`, `upperTriDag_no_pred_diag`, `upperTriDag_reachable_iff_le`,
    `fig1DagAdj`
  - Section 2.3 (`4 × 4` PD and PSD characterizations, lines 327–349) ->
    `posDef_fin4_elementwise_iff`, `posSemidef_fin4_pos_inner_elementwise_iff`,
    `sec23EdgeCaseCounterexample`, `posSemidef_fin4_zero_one_elementwise_iff`

## Formalization Notes

* `sylvester.tex`, Section 2.3, line 346 (`arXiv:2501.00894v1`): for the `4 × 4` edge case
  `X_{2,2} = 0` (0-based `X 1 1 = 0`) with zero second row/column, line 346 states that `X_{1,4}`
  must satisfy `det(X) ≥ 0` when `X_3 ≠ 0` (intended `X_{3,3} ≠ 0`) and
  `det(X_{\{1,4\},\{1,4\}}) ≥ 0` when `det(X_{2:3,2:3}) = 0`. Because row/column `2` is zero, both
  `det(X) = 0` and `det(X_{2:3,2:3}) = 0` hold identically; see `sec23EdgeCaseCounterexample` and
  `posSemidef_fin4_zero_one_elementwise_iff` for the repaired conditions
  `det(X_{\{1,3,4\},\{1,3,4\}}) ≥ 0` (`X_{3,3} ≠ 0`) and `det(X_{\{1,4\},\{1,4\}}) ≥ 0`
  (`X_{3,3} = 0`).
-/

public section

open scoped Finset Matrix BigOperators

namespace Papers.arxiv_2501_00894

/-! ### 1. Propositions 1 and 2: Corner-bordered PD and PSD criteria -/

private theorem lowerRightSubmatrix_upperLeftSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    lowerRightSubmatrix (upperLeftSubmatrix X) = interiorSubmatrix X := by
  ext i j
  simp [lowerRightSubmatrix_apply, upperLeftSubmatrix_apply, interiorSubmatrix_apply]

/-- **Proposition 1(i)**: for a symmetric `m × m` matrix `X` (`2 ≤ m`) whose `(m - 1) × (m - 1)`
upper-left and lower-right consecutive principal submatrices are positive definite, `X` is positive
definite if and only if `0 < X.det`. -/
theorem posDef_iff_det_pos_of_consecutive {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (_hm : 2 ≤ m)
    (hX : X.IsSymm) (h1 : (upperLeftSubmatrix X).PosDef)
    (_h2 : (lowerRightSubmatrix X).PosDef) : X.PosDef ↔ 0 < X.det := by
  refine ⟨fun hpd ↦ hpd.det_pos, fun hdet ↦ ?_⟩
  rw [sylvester_posDef_iff hX]
  intro b hb1 hbm
  rcases Nat.eq_or_lt_of_le hbm with rfl | hlt
  · rw [Matrix.leadingPrincipalMinor_self]
    exact hdet
  · have hbm1 : b ≤ m - 1 := by omega
    rw [← leadingPrincipalMinor_upperLeftSubmatrix X hbm1]
    exact (sylvester_posDef_iff (Matrix.isHermitian_iff_isSymm.mp h1.isHermitian)).mp h1 b hb1 hbm1

/-- **Proposition 1(ii)**: for a symmetric `m × m` matrix `X` (`2 ≤ m`) whose `(m - 1) × (m - 1)`
upper-left and lower-right consecutive principal submatrices are positive definite, there exists
`k : ℝ` such that `updateCornerSymm X k` is positive definite. -/
theorem exists_updateCornerSymm_posDef {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m)
    (hX : X.IsSymm) (h1 : (upperLeftSubmatrix X).PosDef)
    (h2 : (lowerRightSubmatrix X).PosDef) : ∃ k : ℝ, (updateCornerSymm X k).PosDef := by
  have hA : (interiorSubmatrix X).PosDef :=
    lowerRightSubmatrix_upperLeftSubmatrix X ▸ posDef_lowerRightSubmatrix h1
  have ha : detQuadA X < 0 := detQuadA_lt_zero_of_interiorSubmatrix_posDef hm hA
  have hdisc := detQuad_discriminant hm hX
  have hdisc_pos : 0 < detQuadB X ^ 2 - 4 * detQuadA X * detQuadC X := by
    rw [hdisc]
    exact mul_pos (mul_pos (by norm_num) h1.det_pos) h2.det_pos
  let k : ℝ := -detQuadB X / (2 * detQuadA X)
  refine ⟨k, (posDef_iff_det_pos_of_consecutive hm (isSymm_updateCornerSymm hX k)
    (upperLeftSubmatrix_updateCornerSymm X k ▸ h1)
    (lowerRightSubmatrix_updateCornerSymm X k ▸ h2)).mpr ?_⟩
  rw [det_updateCornerSymm_eq_quadratic hm hX k]
  have hval : detQuadA X * k ^ 2 + detQuadB X * k + detQuadC X =
      -(detQuadB X ^ 2 - 4 * detQuadA X * detQuadC X) / (4 * detQuadA X) := by
    dsimp only [k]
    field_simp [ha.ne]
    ring
  rw [hval]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hdisc_pos) (by linarith)

/-- **Proposition 2(i)**: for a symmetric `m × m` matrix `X` (`2 ≤ m`) whose `(m - 1) × (m - 1)`
upper-left and lower-right consecutive principal submatrices are positive semidefinite, `X` is
positive semidefinite if and only if at least one inner-saturated principal submatrix of `X` has a
nonnegative determinant. -/
theorem posSemidef_iff_exists_innerSaturated_det_nonneg_of_consecutive {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} (_hm : 2 ≤ m) (hX : X.IsSymm)
    (h1 : (upperLeftSubmatrix X).PosSemidef) (h2 : (lowerRightSubmatrix X).PosSemidef) :
    X.PosSemidef ↔
      ∃ I : Finset (Fin m), IsInnerSaturatedIndexSet X I ∧ 0 ≤ (principalSubmatrix X I).det := by
  refine ⟨fun hpsd ↦ ?_, fun ⟨I, hI, hdet⟩ ↦ ?_⟩
  · obtain ⟨I, hI⟩ := exists_isInnerSaturatedIndexSet X
    exact ⟨I, hI, (posSemidef_principalSubmatrix hpsd I).det_nonneg⟩
  · rw [posSemidef_iff_exists_innerSaturated_det_nonneg hX]
    intro a b hab
    have hab_le := Fin.le_def.mp hab
    have hb_lt := b.isLt
    by_cases hfull : a.val = 0 ∧ b.val + 1 = m
    · have hlen : b.val - a.val + 1 = m := by omega
      have hcs_ab : consecutiveSubmatrix X a b hab =
          X.submatrix (finCongr hlen) (finCongr hlen) := by
        ext r s
        simp only [consecutiveSubmatrix_apply, Matrix.submatrix_apply, finCongr_apply]
        congr 1 <;> exact Fin.ext (by dsimp; omega)
      let I' := I.map (finCongr hlen).symm.toEmbedding
      have hmap : I'.map (finCongr hlen).toEmbedding = I := by ext x; simp [I']
      have hI' : IsInnerSaturatedIndexSet (consecutiveSubmatrix X a b hab) I' := by
        rw [hcs_ab, isInnerSaturatedIndexSet_submatrix_finCongr, hmap]
        exact hI
      refine ⟨I', hI', ?_⟩
      have hdet_eq : (principalSubmatrix (consecutiveSubmatrix X a b hab) I').det =
          (principalSubmatrix X I).det := by
        rw [det_principalSubmatrix, det_principalSubmatrix, hcs_ab]
        have hpm := Matrix.principalMinor_submatrix X (finCongr hlen).toEmbedding I'
        exact hpm.trans (congrArg _ hmap)
      exact hdet_eq ▸ hdet
    · by_cases hb_ul : b.val + 1 < m
      · obtain ⟨I', hI', hdet'⟩ :=
          (posSemidef_iff_exists_innerSaturated_det_nonneg (isSymm_upperLeftSubmatrix hX)).mp h1
            ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.le_def.mpr hab_le)
        have hcs := consecutiveSubmatrix_eq_consecutiveSubmatrix_upperLeftSubmatrix X a b hab hb_ul
        exact ⟨I', hcs ▸ hI', hcs ▸ hdet'⟩
      · have ha_pos : 0 < a.val := by omega
        obtain ⟨I', hI', hdet'⟩ :=
          (posSemidef_iff_exists_innerSaturated_det_nonneg (isSymm_lowerRightSubmatrix hX)).mp h2
            ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
        have hlen : b.val - a.val + 1 = (b.val - 1) - (a.val - 1) + 1 := by omega
        have hcs :=
          consecutiveSubmatrix_eq_consecutiveSubmatrix_lowerRightSubmatrix X a b hab ha_pos
        let I'' := I'.map (finCongr hlen).symm.toEmbedding
        have hmap : I''.map (finCongr hlen).toEmbedding = I' := by ext x; simp [I'']
        have hI'' : IsInnerSaturatedIndexSet (consecutiveSubmatrix X a b hab) I'' := by
          rw [hcs, isInnerSaturatedIndexSet_submatrix_finCongr, hmap]
          exact hI'
        refine ⟨I'', hI'', ?_⟩
        have hdet_eq : (principalSubmatrix (consecutiveSubmatrix X a b hab) I'').det =
            (principalSubmatrix (consecutiveSubmatrix (lowerRightSubmatrix X)
              ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
              (Fin.le_def.mpr (by dsimp; omega))) I').det := by
          rw [det_principalSubmatrix, det_principalSubmatrix, hcs]
          have hpm := Matrix.principalMinor_submatrix
            (consecutiveSubmatrix (lowerRightSubmatrix X) ⟨a.val - 1, by omega⟩
              ⟨b.val - 1, by omega⟩ (Fin.le_def.mpr (by dsimp; omega)))
            (finCongr hlen).toEmbedding I''
          exact hpm.trans (congrArg _ hmap)
        exact hdet_eq ▸ hdet'

/-- **Proposition 2(ii)**: for a symmetric `m × m` matrix `X` (`2 ≤ m`) whose `(m - 1) × (m - 1)`
upper-left and lower-right consecutive principal submatrices are positive semidefinite, there exists
`k : ℝ` such that `updateCornerSymm X k` is positive semidefinite. -/
theorem exists_updateCornerSymm_posSemidef {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m)
    (hX : X.IsSymm) (h1 : (upperLeftSubmatrix X).PosSemidef)
    (h2 : (lowerRightSubmatrix X).PosSemidef) : ∃ k : ℝ, (updateCornerSymm X k).PosSemidef := by
  obtain ⟨I, hI⟩ := exists_isInnerSaturatedIndexSet X
  let Y := principalSubmatrix X I
  have hcard : 2 ≤ #I := two_le_card_of_isInnerSaturatedIndexSet hm hI
  have hb := (isInnerSaturatedIndexSet_iff.mp hI).1
  have hY : Y.IsSymm := isSymm_principalSubmatrix hX I
  have hY1 : (upperLeftSubmatrix Y).PosSemidef :=
    posSemidef_upperLeftSubmatrix_principalSubmatrix hm hb h1
  have hY2 : (lowerRightSubmatrix Y).PosSemidef :=
    posSemidef_lowerRightSubmatrix_principalSubmatrix hm hb h2
  have hYA : (interiorSubmatrix Y).PosDef :=
    posDef_interiorSubmatrix_principalSubmatrix_of_isInnerSaturatedIndexSet hm hX hI
      (posSemidef_interiorSubmatrix_of_upperLeftSubmatrix h1)
  have ha : detQuadA Y < 0 := detQuadA_lt_zero_of_interiorSubmatrix_posDef hcard hYA
  have hdisc := detQuad_discriminant hcard hY
  have hdisc_nonneg : 0 ≤ detQuadB Y ^ 2 - 4 * detQuadA Y * detQuadC Y := by
    rw [hdisc]
    exact mul_nonneg (mul_nonneg (by norm_num) hY1.det_nonneg) hY2.det_nonneg
  let k : ℝ := -detQuadB Y / (2 * detQuadA Y)
  have hdetY : 0 ≤ (updateCornerSymm Y k).det := by
    rw [det_updateCornerSymm_eq_quadratic hcard hY k]
    have hval : detQuadA Y * k ^ 2 + detQuadB Y * k + detQuadC Y =
        -(detQuadB Y ^ 2 - 4 * detQuadA Y * detQuadC Y) / (4 * detQuadA Y) := by
      dsimp only [k]
      field_simp [ha.ne]
      ring
    rw [hval, neg_div, neg_nonneg]
    exact div_nonpos_of_nonneg_of_nonpos hdisc_nonneg (by linarith)
  have hsub_eq : principalSubmatrix (updateCornerSymm X k) I = updateCornerSymm Y k :=
    principalSubmatrix_updateCornerSymm_of_isInnerSaturatedIndexSet X k hm hI
  refine ⟨k, (posSemidef_iff_exists_innerSaturated_det_nonneg_of_consecutive hm
    (isSymm_updateCornerSymm hX k) (upperLeftSubmatrix_updateCornerSymm X k ▸ h1)
    (lowerRightSubmatrix_updateCornerSymm X k ▸ h2)).mpr
      ⟨I, (isInnerSaturatedIndexSet_updateCornerSymm X k I).mpr hI, hsub_eq ▸ hdetY⟩⟩

/-! ### 2. `k`-diagonals, upper-triangular partial order, and Figure 1 DAG -/

/-- The set of `k`-diagonal index pairs `{(i, i + k) | i + k < m}` in `Fin m × Fin m`. -/
def kDiagonalPairs (m k : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m ↦ p.1.val + k = p.2.val

/-- Definitional unfolding of `kDiagonalPairs`. -/
theorem kDiagonalPairs_def (m k : ℕ) :
    kDiagonalPairs m k = Finset.univ.filter fun p : Fin m × Fin m ↦ p.1.val + k = p.2.val := by
  rfl

/-- Membership characterization for `kDiagonalPairs`. -/
@[simp, grind =]
theorem mem_kDiagonalPairs {m k : ℕ} {p : Fin m × Fin m} :
    p ∈ kDiagonalPairs m k ↔ p.1.val + k = p.2.val := by
  simp [kDiagonalPairs]

/-- The `0`-diagonal pairs are precisely the diagonal pairs `(i, i)`. -/
theorem kDiagonalPairs_zero (m : ℕ) :
    kDiagonalPairs m 0 = Finset.univ.image fun i : Fin m ↦ (i, i) := by
  ext ⟨i, j⟩
  simp only [mem_kDiagonalPairs, add_zero, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.mk.injEq, Fin.ext_iff]
  exact ⟨fun h ↦ ⟨i, rfl, h⟩, fun ⟨a, ha1, ha2⟩ ↦ ha1 ▸ ha2⟩

/-- Distinct `k`-diagonals are pairwise disjoint. -/
theorem pairwiseDisjoint_kDiagonalPairs (m : ℕ) :
    (Finset.range m : Set ℕ).PairwiseDisjoint (kDiagonalPairs m) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    rw [mem_kDiagonalPairs] at hp1 hp2
    exact hne (by omega)

/-- The disjoint union of `kDiagonalPairs m k` for `0 ≤ k < m` equals all upper-triangular
index pairs `{(i, j) | i ≤ j}`. -/
theorem biUnion_kDiagonalPairs (m : ℕ) :
    (Finset.range m).biUnion (kDiagonalPairs m) =
      Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≤ p.2 := by
  ext ⟨i, j⟩
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_kDiagonalPairs, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.le_def]
  refine ⟨fun ⟨k, _, hk⟩ ↦ by omega, fun hij ↦ ?_⟩
  have := j.isLt
  exact ⟨j.val - i.val, by omega, by omega⟩

/-- The `k`-diagonal of an `m × m` matrix (`k ≤ m`) has cardinality `m - k`. -/
theorem card_kDiagonalPairs {m k : ℕ} (hk : k ≤ m) : #(kDiagonalPairs m k) = m - k := by
  symm
  rw [← Finset.card_range (m - k)]
  refine Finset.card_bij (fun (i : ℕ) hi ↦
    ((⟨i, by rw [Finset.mem_range] at hi; omega⟩ : Fin m),
     (⟨i + k, by rw [Finset.mem_range] at hi; omega⟩ : Fin m)))
    (fun i _ ↦ mem_kDiagonalPairs.mpr rfl)
    (fun a _ b _ h ↦ by have := congrArg (fun p : Fin m × Fin m ↦ p.1.val) h; dsimp at this; omega)
    (fun ⟨a, b⟩ hab ↦ ?_)
  rw [mem_kDiagonalPairs] at hab
  dsimp at hab
  have hb := b.isLt
  refine ⟨a.val, Finset.mem_range.mpr (by omega), ?_⟩
  exact Prod.ext (Fin.ext rfl) (Fin.ext hab)

/-- Summing `#(kDiagonalPairs m k)` over `k < m` yields `m * (m + 1) / 2`. -/
theorem sum_card_kDiagonalPairs (m : ℕ) :
    ∑ k ∈ Finset.range m, #(kDiagonalPairs m k) = m * (m + 1) / 2 := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_kDiagonalPairs m), biUnion_kDiagonalPairs,
    card_consecutivePairs]

/-- **Elementwise `k`-diagonal criterion for positive definiteness**: a symmetric `m × m` matrix `X`
is PD if and only if for every `0 ≤ k < m` and every `i` with `i + k < m`, the consecutive
principal submatrix `X_{i:(i+k), i:(i+k)}` has a positive determinant. -/
theorem posDef_iff_forall_kDiagonal_det_pos {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) :
    X.PosDef ↔
      ∀ (k : ℕ) (_hk : k < m) (i : ℕ) (hik : i + k < m),
        0 < (consecutiveSubmatrix X (⟨i, by omega⟩ : Fin m) (⟨i + k, hik⟩ : Fin m)
          (Fin.le_def.mpr (Nat.le_add_right i k))).det := by
  refine ⟨fun hpd k _ i hik ↦ (posDef_consecutiveSubmatrix hpd _ _ _).det_pos, fun hall ↦ ?_⟩
  rw [sylvester_posDef_iff hX]
  intro b hb1 hbm
  rw [Matrix.leadingPrincipalMinor_def, leadingPrincipalSubmatrix_eq_consecutiveSubmatrix X hb1 hbm,
    Matrix.det_submatrix_equiv_self]
  have hcs_eq : consecutiveSubmatrix X ⟨0, by omega⟩ ⟨b - 1, by omega⟩
      (Fin.le_def.mpr (Nat.zero_le _)) =
      (consecutiveSubmatrix X ⟨0, by omega⟩ ⟨0 + (b - 1), by omega⟩
        (Fin.le_def.mpr (Nat.le_add_right 0 (b - 1)))).submatrix
        (finCongr (by dsimp; omega)) (finCongr (by dsimp; omega)) := by
    ext r s
    simp only [consecutiveSubmatrix_apply, Matrix.submatrix_apply, finCongr_apply, Fin.val_cast]
  rw [hcs_eq, Matrix.det_submatrix_equiv_self]
  exact hall (b - 1) (by omega) 0 (by omega)

/-- **Elementwise `k`-diagonal criterion for positive semidefiniteness**: a symmetric `m × m`
matrix `X` is PSD if and only if for every `0 ≤ k < m` and every `i` with `i + k < m`, at least
one inner-saturated principal submatrix of `X_{i:(i+k), i:(i+k)}` has a nonnegative determinant. -/
theorem posSemidef_iff_forall_kDiagonal_innerSaturated {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hX : X.IsSymm) :
    X.PosSemidef ↔
      ∀ (k : ℕ) (_hk : k < m) (i : ℕ) (hik : i + k < m),
        ∃ I : Finset _,
          IsInnerSaturatedIndexSet
            (consecutiveSubmatrix X (⟨i, by omega⟩ : Fin m) (⟨i + k, hik⟩ : Fin m)
              (Fin.le_def.mpr (Nat.le_add_right i k))) I ∧
          0 ≤ (principalSubmatrix
            (consecutiveSubmatrix X (⟨i, by omega⟩ : Fin m) (⟨i + k, hik⟩ : Fin m)
              (Fin.le_def.mpr (Nat.le_add_right i k))) I).det := by
  rw [posSemidef_iff_exists_innerSaturated_det_nonneg hX]
  refine ⟨fun h k _ i hik ↦ h (⟨i, by omega⟩ : Fin m) (⟨i + k, hik⟩ : Fin m)
    (Fin.le_def.mpr (Nat.le_add_right i k)), fun hall a b hab ↦ ?_⟩
  have hab_le := Fin.le_def.mp hab
  have hb_lt := b.isLt
  obtain ⟨I, hI, hdet⟩ := hall (b.val - a.val) (by omega) a.val (by omega)
  have hlen : a.val + (b.val - a.val) - a.val + 1 = b.val - a.val + 1 := by omega
  have hcs : consecutiveSubmatrix X ⟨a.val, by omega⟩ ⟨a.val + (b.val - a.val), by omega⟩
      (Fin.le_def.mpr (Nat.le_add_right a.val (b.val - a.val))) =
      (consecutiveSubmatrix X a b hab).submatrix (finCongr hlen) (finCongr hlen) := by
    ext r s
    simp only [consecutiveSubmatrix_apply, Matrix.submatrix_apply, finCongr_apply, Fin.val_cast]
  rw [hcs, isInnerSaturatedIndexSet_submatrix_finCongr] at hI
  let I' := I.map (finCongr hlen).toEmbedding
  refine ⟨I', hI, ?_⟩
  have hdet_eq : (principalSubmatrix (consecutiveSubmatrix X
      ⟨a.val, by omega⟩ ⟨a.val + (b.val - a.val), by omega⟩
      (Fin.le_def.mpr (Nat.le_add_right a.val (b.val - a.val)))) I).det =
      (principalSubmatrix (consecutiveSubmatrix X a b hab) I').det := by
    rw [det_principalSubmatrix, det_principalSubmatrix, hcs]
    exact Matrix.principalMinor_submatrix _ (finCongr _).toEmbedding I
  exact hdet_eq ▸ hdet

/-- Upper-triangular index pairs `(i, j)` with `i ≤ j` in `Fin m`. -/
@[ext]
structure UpperTriIndex (m : ℕ) where
  /-- Underlying pair of matrix indices `(i, j)`. -/
  val : Fin m × Fin m
  /-- Upper-triangular ordering `i ≤ j`. -/
  property : val.1 ≤ val.2

instance instFintypeUpperTriIndex (m : ℕ) : Fintype (UpperTriIndex m) :=
  Fintype.ofEquiv {p : Fin m × Fin m // p.1 ≤ p.2}
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun u ↦ ⟨u.val, u.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Partial order on upper-triangular entries `(i', j') ≼ (i, j) ↔ i ≤ i' ∧ j' ≤ j`, matching
containment of consecutive submatrices `X_{i':j', i':j'}` inside `X_{i:j, i:j}`. -/
instance instPartialOrderUpperTriIndex (m : ℕ) : PartialOrder (UpperTriIndex m) where
  le u v := v.1.1 ≤ u.1.1 ∧ u.1.2 ≤ v.1.2
  lt a b := (b.1.1 ≤ a.1.1 ∧ a.1.2 ≤ b.1.2) ∧ ¬ (a.1.1 ≤ b.1.1 ∧ b.1.2 ≤ a.1.2)
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 :=
    UpperTriIndex.ext (Prod.ext (le_antisymm h2.1 h1.1) (le_antisymm h1.2 h2.2))

/-- Characterization of `≤` on `UpperTriIndex m`. -/
@[simp, grind =]
theorem upperTriIndex_le_iff {m : ℕ} (u v : UpperTriIndex m) :
    u ≤ v ↔ v.1.1 ≤ u.1.1 ∧ u.1.2 ≤ v.1.2 := Iff.rfl

/-- Number of upper-triangular indices in `Fin m`. -/
theorem card_upperTriIndex (m : ℕ) : Fintype.card (UpperTriIndex m) = m * (m + 1) / 2 := by
  rw [Fintype.card_congr ⟨fun u : UpperTriIndex m ↦ (⟨u.val, u.property⟩ :
    {p : Fin m × Fin m // p.1 ≤ p.2}), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_subtype, card_consecutivePairs]

/-- Directed edge relation of the upper-triangular dependency DAG: for `i < j`, there are
directed edges `(i, j - 1) → (i, j)` and `(i + 1, j) → (i, j)`. -/
def upperTriDagAdj {m : ℕ} (u v : UpperTriIndex m) : Prop :=
  v.1.1 < v.1.2 ∧
    ((u.1.1 = v.1.1 ∧ u.1.2.val + 1 = v.1.2.val) ∨
     (v.1.1.val + 1 = u.1.1.val ∧ u.1.2 = v.1.2))

/-- Definitional unfolding of `upperTriDagAdj`. -/
theorem upperTriDagAdj_def {m : ℕ} (u v : UpperTriIndex m) :
    upperTriDagAdj u v =
      (v.1.1 < v.1.2 ∧
        ((u.1.1 = v.1.1 ∧ u.1.2.val + 1 = v.1.2.val) ∨
         (v.1.1.val + 1 = u.1.1.val ∧ u.1.2 = v.1.2))) := by rfl

/-- Characterization of `upperTriDagAdj`. -/
@[simp, grind =]
theorem upperTriDagAdj_iff {m : ℕ} (u v : UpperTriIndex m) :
    upperTriDagAdj u v ↔
      v.1.1 < v.1.2 ∧
        ((u.1.1 = v.1.1 ∧ u.1.2.val + 1 = v.1.2.val) ∨
         (v.1.1.val + 1 = u.1.1.val ∧ u.1.2 = v.1.2)) := by rfl

/-- Every directed edge in `upperTriDagAdj` strictly increases `j - i` by `1`. -/
theorem upperTriDagAdj_gap_succ {m : ℕ} {u v : UpperTriIndex m} (h : upperTriDagAdj u v) :
    u.1.2.val - u.1.1.val + 1 = v.1.2.val - v.1.1.val := by
  have hu := Fin.le_def.mp u.2
  rcases h with ⟨hlt, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have := Fin.lt_def.mp hlt; rw [h1]; omega
  · have := Fin.lt_def.mp hlt; rw [h2] at hu ⊢; omega

/-- Every directed edge in `upperTriDagAdj` strictly ascends in `UpperTriIndex m`. -/
theorem upperTriDagAdj_lt {m : ℕ} {u v : UpperTriIndex m} (h : upperTriDagAdj u v) : u < v := by
  refine lt_of_le_of_ne ?_ ?_
  · rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨Fin.le_def.mpr (by rw [h1]), Fin.le_def.mpr (by omega)⟩
    · exact ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by rw [h2])⟩
  · intro heq
    have hgap := upperTriDagAdj_gap_succ h
    rw [heq] at hgap
    omega

/-- The dependency graph `upperTriDagAdj` is acyclic. -/
theorem upperTriDag_acyclic {m : ℕ} (u : UpperTriIndex m) :
    ¬ Relation.TransGen upperTriDagAdj u u := by
  intro htr
  suffices h : ∀ w : UpperTriIndex m, Relation.TransGen upperTriDagAdj u w → u < w from
    lt_irrefl u (h u htr)
  intro w htr'
  induction htr' with
  | single h => exact upperTriDagAdj_lt h
  | tail _ h ih => exact ih.trans (upperTriDagAdj_lt h)

/-- Diagonal elements `(i, i)` have no incoming edges in `upperTriDagAdj`. -/
theorem upperTriDag_no_pred_diag {m : ℕ} (i : Fin m) (u : UpperTriIndex m) :
    ¬ upperTriDagAdj u ⟨(i, i), le_rfl⟩ := fun h ↦ lt_irrefl i h.1

private theorem upperTriDag_reachable_of_le_aux (m : ℕ) :
    ∀ (d : ℕ) (u v : UpperTriIndex m),
      u ≤ v → (u.1.1.val - v.1.1.val) + (v.1.2.val - u.1.2.val) = d →
      Relation.ReflTransGen upperTriDagAdj u v
  | 0, u, v, huv, hd => by
      rcases u with ⟨⟨u1, u2⟩, hu⟩
      rcases v with ⟨⟨v1, v2⟩, hv⟩
      have hv1 := Fin.le_def.mp huv.1
      have hv2 := Fin.le_def.mp huv.2
      simp only at hv1 hv2 hd
      have h1 : u1 = v1 := Fin.ext (by omega)
      have h2 : u2 = v2 := Fin.ext (by omega)
      subst h1; subst h2
      exact Relation.ReflTransGen.refl
  | d + 1, u, v, huv, hd => by
      have hv1 := Fin.le_def.mp huv.1
      have hv2 := Fin.le_def.mp huv.2
      have hu := Fin.le_def.mp u.2
      have hu1_lt := u.1.1.isLt
      have hv2_lt := v.1.2.isLt
      by_cases hleft : v.1.1.val < u.1.1.val
      · let u' : UpperTriIndex m :=
          ⟨(⟨u.1.1.val - 1, by omega⟩, u.1.2), Fin.le_def.mpr (by dsimp; omega)⟩
        have hadj : upperTriDagAdj u u' := by
          refine ⟨Fin.lt_def.mpr (by dsimp [u']; omega), Or.inr ⟨?_, rfl⟩⟩
          dsimp [u']; omega
        have hu'v : u' ≤ v := ⟨Fin.le_def.mpr (by dsimp [u']; omega), huv.2⟩
        have hd' : (u'.1.1.val - v.1.1.val) + (v.1.2.val - u'.1.2.val) = d := by
          dsimp [u']; omega
        exact Relation.ReflTransGen.head hadj
          (upperTriDag_reachable_of_le_aux m d u' v hu'v hd')
      · let u' : UpperTriIndex m :=
          ⟨(u.1.1, ⟨u.1.2.val + 1, by omega⟩), Fin.le_def.mpr (by dsimp; omega)⟩
        have hadj : upperTriDagAdj u u' := by
          refine ⟨Fin.lt_def.mpr (by dsimp [u']; omega), Or.inl ⟨rfl, ?_⟩⟩
          dsimp [u']
        have hu'v : u' ≤ v := ⟨huv.1, Fin.le_def.mpr (by dsimp [u']; omega)⟩
        have hd' : (u'.1.1.val - v.1.1.val) + (v.1.2.val - u'.1.2.val) = d := by
          dsimp [u']; omega
        exact Relation.ReflTransGen.head hadj
          (upperTriDag_reachable_of_le_aux m d u' v hu'v hd')

/-- **DAG reachability equivalence**: `u` reaches `v` in `upperTriDagAdj` if and only if `u ≤ v`
in the upper-triangular partial order. -/
theorem upperTriDag_reachable_iff_le {m : ℕ} (u v : UpperTriIndex m) :
    Relation.ReflTransGen upperTriDagAdj u v ↔ u ≤ v := by
  refine ⟨fun h ↦ ?_, fun huv ↦ upperTriDag_reachable_of_le_aux m _ u v huv rfl⟩
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih => exact ih.trans (upperTriDagAdj_lt hadj).le

/-- Figure 1 dependency DAG adjacency relation on upper-triangular entries of a `4 × 4` matrix. -/
def fig1DagAdj (u v : UpperTriIndex 4) : Prop := upperTriDagAdj u v

/-- Definitional unfolding of `fig1DagAdj`. -/
theorem fig1DagAdj_def (u v : UpperTriIndex 4) : fig1DagAdj u v = upperTriDagAdj u v := by rfl

/-- Explicit enumeration of the `12` directed edges in Figure 1 (`m = 4`). -/
theorem fig1DagAdj_iff (u v : UpperTriIndex 4) :
    fig1DagAdj u v ↔
      (u.1 = (0, 0) ∧ v.1 = (0, 1)) ∨ (u.1 = (1, 1) ∧ v.1 = (0, 1)) ∨
      (u.1 = (1, 1) ∧ v.1 = (1, 2)) ∨ (u.1 = (2, 2) ∧ v.1 = (1, 2)) ∨
      (u.1 = (2, 2) ∧ v.1 = (2, 3)) ∨ (u.1 = (3, 3) ∧ v.1 = (2, 3)) ∨
      (u.1 = (0, 1) ∧ v.1 = (0, 2)) ∨ (u.1 = (1, 2) ∧ v.1 = (0, 2)) ∨
      (u.1 = (1, 2) ∧ v.1 = (1, 3)) ∨ (u.1 = (2, 3) ∧ v.1 = (1, 3)) ∨
      (u.1 = (0, 2) ∧ v.1 = (0, 3)) ∨ (u.1 = (1, 3) ∧ v.1 = (0, 3)) := by
  rcases u with ⟨⟨u1, u2⟩, hu⟩
  rcases v with ⟨⟨v1, v2⟩, hv⟩
  fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
    simp [fig1DagAdj_def, upperTriDagAdj_iff, Prod.mk.injEq, Fin.ext_iff] at hu hv ⊢

/-! ### 3. Section 2.3: `4 × 4` elementwise characterizations and edge-case repair -/

private theorem det_principalSubmatrix_of_strictMono4 {k : ℕ} (X : Matrix (Fin 4) (Fin 4) ℝ)
    (I : Finset (Fin 4)) (f : Fin k → Fin 4) (hcard : #I = k) (hmem : ∀ x, f x ∈ I)
    (hmono : StrictMono f) : (principalSubmatrix X I).det = (X.submatrix f f).det := by
  have hf := Finset.orderEmbOfFin_unique hcard hmem hmono
  have hsub : principalSubmatrix X I = (X.submatrix f f).submatrix (finCongr hcard)
      (finCongr hcard) := by
    ext i j
    rw [principalSubmatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
    have hi : (I.orderEmbOfFin rfl) i = f (finCongr hcard i) :=
      (congrFun hf (finCongr hcard i)).symm
    have hj : (I.orderEmbOfFin rfl) j = f (finCongr hcard j) :=
      (congrFun hf (finCongr hcard j)).symm
    exact congrArg₂ X hi hj
  rw [hsub, Matrix.det_submatrix_equiv_self]

private theorem det_consecutiveSubmatrix_add_zero {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (i : ℕ) (hik : i + 0 < m) :
    (consecutiveSubmatrix X ⟨i, by omega⟩ ⟨i + 0, hik⟩
      (Fin.le_def.mpr (Nat.le_add_right i 0))).det = X ⟨i, by omega⟩ ⟨i, by omega⟩ := by
  have hsub : consecutiveSubmatrix X ⟨i, by omega⟩ ⟨i + 0, hik⟩
      (Fin.le_def.mpr (Nat.le_add_right i 0)) =
      (Matrix.of fun _ _ : Fin 1 ↦ X ⟨i, by omega⟩ ⟨i, by omega⟩).submatrix
        (finCongr (by dsimp; omega)) (finCongr (by dsimp; omega)) := by
    ext r s
    simp only [consecutiveSubmatrix_apply, Matrix.submatrix_apply, finCongr_apply,
      Matrix.of_apply]
    congr 1 <;> exact Fin.ext (by dsimp; omega)
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fin_one]
  rfl

/-- **Section 2.3 (`4 × 4` PD elementwise characterization)**: a symmetric `4 × 4` matrix `X` is
positive definite if and only if all diagonal entries, all three `2 × 2` consecutive principal
minors, both `3 × 3` consecutive principal minors, and `X.det` are strictly positive. -/
theorem posDef_fin4_elementwise_iff {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : X.IsSymm) :
    X.PosDef ↔
      (∀ i : Fin 4, 0 < X i i) ∧
        (0 < (consecutiveSubmatrix X 0 1 (by decide)).det ∧
          0 < (consecutiveSubmatrix X 1 2 (by decide)).det ∧
          0 < (consecutiveSubmatrix X 2 3 (by decide)).det) ∧
        (0 < (consecutiveSubmatrix X 0 2 (by decide)).det ∧
          0 < (consecutiveSubmatrix X 1 3 (by decide)).det) ∧
        0 < X.det := by
  refine ⟨fun hpd ↦ ⟨fun i ↦ hpd.diag_pos (i := i),
    ⟨(posDef_consecutiveSubmatrix hpd 0 1 (by decide)).det_pos,
     (posDef_consecutiveSubmatrix hpd 1 2 (by decide)).det_pos,
     (posDef_consecutiveSubmatrix hpd 2 3 (by decide)).det_pos⟩,
    ⟨(posDef_consecutiveSubmatrix hpd 0 2 (by decide)).det_pos,
     (posDef_consecutiveSubmatrix hpd 1 3 (by decide)).det_pos⟩,
    hpd.det_pos⟩, fun ⟨hdiag, ⟨h01, h12, h23⟩, ⟨h02, h13⟩, hdet⟩ ↦ ?_⟩
  rw [posDef_iff_forall_kDiagonal_det_pos hX]
  intro k hk i hik
  interval_cases k
  · rw [det_consecutiveSubmatrix_add_zero]; exact hdiag _
  · have hi3 : i < 3 := by omega
    interval_cases i
    · exact h01
    · exact h12
    · exact h23
  · have hi2 : i < 2 := by omega
    interval_cases i
    · exact h02
    · exact h13
  · have hi1 : i < 1 := by omega
    interval_cases i
    have hfull : consecutiveSubmatrix X ⟨0, by omega⟩ ⟨0 + 3, hik⟩
        (Fin.le_def.mpr (Nat.le_add_right 0 3)) =
        X.submatrix (finCongr rfl) (finCongr rfl) := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [consecutiveSubmatrix_apply]
    rw [hfull, Matrix.det_submatrix_equiv_self]
    exact hdet

private theorem isInnerSaturatedIndexSet_fin4_013 {X : Matrix (Fin 4) (Fin 4) ℝ}
    (h11 : X 1 1 ≠ 0) (h12_det : (consecutiveSubmatrix X 1 2 (by decide)).det = 0) :
    IsInnerSaturatedIndexSet X {0, 1, 3} := by
  have hborder : borderIndices 4 = {0, 3} := by
    ext i; simp only [mem_borderIndices, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> decide
  have hinner : innerIndices 4 = {1, 2} := by
    ext i; simp only [mem_innerIndices, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> decide
  rw [isInnerSaturatedIndexSet_def]
  refine ⟨{1}, ?_, by rw [hborder]; decide⟩
  rw [isInnerColBasis_of_three_le (by omega)]
  refine ⟨by rw [hinner]; decide, ?_, fun k hk ↦ ?_⟩
  · refine linearIndependent_of_isUnit_principalSubmatrix
      (by rw [hinner]; decide : ({1} : Finset (Fin 4)) ⊆ innerIndices 4) ?_
    rw [Matrix.isUnit_iff_isUnit_det, det_principalSubmatrix_of_strictMono4 X {1}
      (fun _ : Fin 1 ↦ 1) rfl (fun _ ↦ by decide)
      (fun a b h ↦ False.elim ((Subsingleton.elim a b).not_lt h)), Matrix.det_fin_one]
    exact IsUnit.mk0 _ h11
  · rw [hinner] at hk ⊢
    rw [Matrix.det_fin_two] at h12_det
    simp only [consecutiveSubmatrix_apply] at h12_det
    rw [Submodule.mem_span_range_iff_exists_fun ℝ]
    have hk12 : k = 1 ∨ k = 2 := by fin_cases k <;> simp_all
    rcases hk12 with rfl | rfl
    · refine ⟨fun _ ↦ 1, ?_⟩
      ext ⟨i, hi⟩
      simp
    · refine ⟨fun _ ↦ X 1 2 / X 1 1, ?_⟩
      ext ⟨i, hi⟩
      have hi12 : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
      rcases hi12 with rfl | rfl
      · simp; field_simp [h11]
      · simp only [Finset.univ_unique, Finset.default_singleton, Finset.sum_singleton,
          Pi.smul_apply, smul_eq_mul]
        have hmul : X 1 1 * X 2 2 = X 1 2 * X 2 1 := sub_eq_zero.mp h12_det
        calc
          (X 1 2 / X 1 1) * X 2 1 = (X 1 2 * X 2 1) / X 1 1 := by ring
          _ = (X 1 1 * X 2 2) / X 1 1 := by rw [hmul]
          _ = X 2 2 := by field_simp [h11]

/-- **Section 2.3 (`4 × 4` PSD elementwise characterization with positive interior diagonal)**:
for a symmetric `4 × 4` matrix `X` with `0 < X 1 1` and `0 < X 2 2`, `X` is PSD if and only if all
diagonal entries, all three `2 × 2` consecutive principal minors, and both `3 × 3` consecutive
principal minors are nonnegative, and additionally `0 ≤ X.det` when `det(X_{2:3, 2:3}) ≠ 0` while
`0 ≤ (principalSubmatrix X {0, 1, 3}).det` when `det(X_{2:3, 2:3}) = 0`. -/
theorem posSemidef_fin4_pos_inner_elementwise_iff {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X.IsSymm) (h11 : 0 < X 1 1) (h22 : 0 < X 2 2) :
    X.PosSemidef ↔
      (∀ i : Fin 4, 0 ≤ X i i) ∧
        (0 ≤ (consecutiveSubmatrix X 0 1 (by decide)).det ∧
          0 ≤ (consecutiveSubmatrix X 1 2 (by decide)).det ∧
          0 ≤ (consecutiveSubmatrix X 2 3 (by decide)).det) ∧
        (0 ≤ (consecutiveSubmatrix X 0 2 (by decide)).det ∧
          0 ≤ (consecutiveSubmatrix X 1 3 (by decide)).det) ∧
        (if (consecutiveSubmatrix X 1 2 (by decide)).det = 0 then
          0 ≤ (principalSubmatrix X {0, 1, 3}).det
        else 0 ≤ X.det) := by
  refine ⟨fun hpsd ↦ ⟨fun i ↦ hpsd.diag_nonneg (i := i),
    ⟨(posSemidef_consecutiveSubmatrix hpsd 0 1 (by decide)).det_nonneg,
     (posSemidef_consecutiveSubmatrix hpsd 1 2 (by decide)).det_nonneg,
     (posSemidef_consecutiveSubmatrix hpsd 2 3 (by decide)).det_nonneg⟩,
    ⟨(posSemidef_consecutiveSubmatrix hpsd 0 2 (by decide)).det_nonneg,
     (posSemidef_consecutiveSubmatrix hpsd 1 3 (by decide)).det_nonneg⟩,
    by split_ifs
       · exact (posSemidef_principalSubmatrix hpsd {0, 1, 3}).det_nonneg
       · exact hpsd.det_nonneg⟩,
    fun ⟨hdiag, ⟨h01, h12, h23⟩, ⟨h02, h13⟩, hlast⟩ ↦ ?_⟩
  rw [posSemidef_iff_forall_kDiagonal_innerSaturated hX]
  intro k hk i hik
  interval_cases k
  · refine ⟨Finset.univ, (isInnerSaturatedIndexSet_of_le_two (by dsimp; omega)).mpr rfl, ?_⟩
    rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self,
      det_consecutiveSubmatrix_add_zero]
    exact hdiag _
  · refine ⟨Finset.univ, (isInnerSaturatedIndexSet_of_le_two (by dsimp; omega)).mpr rfl, ?_⟩
    rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]
    have hi3 : i < 3 := by omega
    interval_cases i
    · exact h01
    · exact h12
    · exact h23
  · have hi2 : i < 2 := by omega
    interval_cases i
    · refine ⟨Finset.univ, ?_, ?_⟩
      · rw [isInnerSaturatedIndexSet_fin3_iff]
        have hmid : consecutiveSubmatrix X ⟨0, by omega⟩ ⟨0 + 2, hik⟩
            (Fin.le_def.mpr (Nat.le_add_right 0 2)) 1 1 = X 1 1 := by
          rw [consecutiveSubmatrix_apply]; rfl
        rw [hmid, ite_eq_right_iff.mpr (fun h ↦ absurd h h11.ne')]
      · rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]
        exact h02
    · refine ⟨Finset.univ, ?_, ?_⟩
      · rw [isInnerSaturatedIndexSet_fin3_iff]
        have hmid : consecutiveSubmatrix X ⟨1, by omega⟩ ⟨1 + 2, hik⟩
            (Fin.le_def.mpr (Nat.le_add_right 1 2)) 1 1 = X 2 2 := by
          rw [consecutiveSubmatrix_apply]; rfl
        rw [hmid, ite_eq_right_iff.mpr (fun h ↦ absurd h h22.ne')]
      · rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]
        exact h13
  · have hi1 : i < 1 := by omega
    interval_cases i
    have hfull : consecutiveSubmatrix X ⟨0, by omega⟩ ⟨0 + 3, hik⟩
        (Fin.le_def.mpr (Nat.le_add_right 0 3)) =
        X.submatrix (finCongr rfl) (finCongr rfl) := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [consecutiveSubmatrix_apply]
    have hint : interiorSubmatrix X = consecutiveSubmatrix X 1 2 (by decide) := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [interiorSubmatrix_apply, consecutiveSubmatrix_apply]
    by_cases h12z : (consecutiveSubmatrix X 1 2 (by decide)).det = 0
    · simp only [h12z, ↓reduceIte] at hlast
      let I' : Finset (Fin 4) := {0, 1, 3}
      refine ⟨I', ?_, ?_⟩
      · rw [hfull, isInnerSaturatedIndexSet_submatrix_finCongr]
        have hmap : I'.map (finCongr rfl).toEmbedding = {0, 1, 3} := by ext x; simp [I']
        rw [hmap]
        exact isInnerSaturatedIndexSet_fin4_013 h11.ne' h12z
      · rw [det_principalSubmatrix, hfull]
        change 0 ≤
          (X.submatrix (finCongr rfl).toEmbedding (finCongr rfl).toEmbedding).principalMinor I'
        rw [Matrix.principalMinor_submatrix]
        have hmap : I'.map (finCongr rfl).toEmbedding = {0, 1, 3} := by ext x; simp [I']
        rw [hmap, ← det_principalSubmatrix]
        exact hlast
    · simp only [h12z, ↓reduceIte] at hlast
      have hu : IsUnit (interiorSubmatrix X) := by
        rw [Matrix.isUnit_iff_isUnit_det, hint]
        exact IsUnit.mk0 _ h12z
      refine ⟨Finset.univ, ?_, ?_⟩
      · rw [hfull, isInnerSaturatedIndexSet_submatrix_finCongr]
        have hmap : (Finset.univ : Finset (Fin 4)).map (finCongr rfl).toEmbedding =
            Finset.univ := by ext x; simp
        rw [hmap]
        exact (isInnerSaturatedIndexSet_iff_eq_univ_of_isUnit_interiorSubmatrix hu).mpr rfl
      · rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self, hfull,
          Matrix.det_submatrix_equiv_self]
        exact hlast

/-- Counterexample to the Section 2.3 (`sylvester.tex:346`) `X_{2,2} = 0` determinant condition:
`diag(1, 0, 1, 1) + 2(E_{03} + E_{30})` has zero row/column `1`, `X 2 2 = 1 ≠ 0`, all `3 × 3`
consecutive and `{0, 2}` minors nonnegative, and both `det(X) = 0` and `det(X_{2:3,2:3}) = 0`,
yet is not positive semidefinite. -/
def sec23EdgeCaseCounterexample : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 2; 0, 0, 0, 0; 0, 0, 1, 0; 2, 0, 0, 1]

/-- Definitional unfolding of `sec23EdgeCaseCounterexample`. -/
theorem sec23EdgeCaseCounterexample_def :
    sec23EdgeCaseCounterexample = !![1, 0, 0, 2; 0, 0, 0, 0; 0, 0, 1, 0; 2, 0, 0, 1] := by rfl

/-- Entrywise evaluation of `sec23EdgeCaseCounterexample`. -/
@[simp, grind =]
theorem sec23EdgeCaseCounterexample_apply (i j : Fin 4) :
    sec23EdgeCaseCounterexample i j =
      (!![1, 0, 0, 2; 0, 0, 0, 0; 0, 0, 1, 0; 2, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  rfl

/-- `sec23EdgeCaseCounterexample` is symmetric. -/
theorem isSymm_sec23EdgeCaseCounterexample : sec23EdgeCaseCounterexample.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `sec23EdgeCaseCounterexample` has zero second row and column (`1` in 0-based indexing). -/
theorem sec23EdgeCaseCounterexample_row_col_one (i : Fin 4) :
    sec23EdgeCaseCounterexample 1 i = 0 ∧ sec23EdgeCaseCounterexample i 1 = 0 := by
  fin_cases i <;> simp

/-- `sec23EdgeCaseCounterexample` has determinant `0`. -/
theorem det_sec23EdgeCaseCounterexample_eq_zero : sec23EdgeCaseCounterexample.det = 0 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, sec23EdgeCaseCounterexample_apply, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succAbove]
  norm_num

/-- `consecutiveSubmatrix sec23EdgeCaseCounterexample 1 2` has determinant `0`. -/
theorem det_consecutiveSubmatrix_12_sec23EdgeCaseCounterexample_eq_zero :
    (consecutiveSubmatrix sec23EdgeCaseCounterexample 1 2 (by decide)).det = 0 := by
  rw [Matrix.det_fin_two]
  norm_num [consecutiveSubmatrix_apply, sec23EdgeCaseCounterexample_apply]

/-- `sec23EdgeCaseCounterexample` is not positive semidefinite (`vᵀ X v = -3 < 0` at
`v = ![-2, 0, 0, 1]`). -/
theorem not_posSemidef_sec23EdgeCaseCounterexample : ¬ sec23EdgeCaseCounterexample.PosSemidef := by
  intro hpsd
  have hnonneg := (posSemidef_iff_isSymm_and_dotProduct_nonneg.mp hpsd).2 ![-2, 0, 0, 1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, sec23EdgeCaseCounterexample_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at hnonneg
  norm_num at hnonneg

private theorem row_col_one_eq_zero_of_posSemidef {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hpsd : X.PosSemidef) (h11 : X 1 1 = 0) (i : Fin 4) : X 1 i = 0 ∧ X i 1 = 0 := by
  obtain ⟨hX, hquad⟩ := posSemidef_iff_isSymm_and_dotProduct_nonneg.mp hpsd
  have h1i : X 1 i = 0 := by
    by_contra hne
    let t : ℝ := -(X i i + 1) / (2 * X 1 i)
    let v : Fin 4 → ℝ := fun k ↦ (if k = 1 then t else 0) + (if k = i then 1 else 0)
    have hv := hquad v
    have hcalc : v ⬝ᵥ X *ᵥ v = 2 * t * X 1 i + X i i := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, v]
      fin_cases i <;> simp [h11, hX.apply] <;> ring
    rw [hcalc] at hv
    have hval : 2 * t * X 1 i + X i i = -1 := by
      dsimp only [t]
      field_simp [hne]
      ring
    linarith
  exact ⟨h1i, hX.apply i 1 ▸ h1i⟩

/-- **Repaired Section 2.3 edge-case characterization (`X 1 1 = 0`)**: for a symmetric `4 × 4`
matrix `X` with `X 1 1 = 0`, `X` is PSD if and only if row/column `1` vanishes, `0 ≤ X 0 0`,
`0 ≤ X 2 2`, `0 ≤ X 3 3`, `0 ≤ (principalSubmatrix X {0, 2}).det`,
`0 ≤ (consecutiveSubmatrix X 2 3 (by decide)).det`, and additionally
`0 ≤ (principalSubmatrix X {0, 2, 3}).det` when `X 2 2 ≠ 0` while
`0 ≤ (principalSubmatrix X {0, 3}).det` when `X 2 2 = 0`. -/
theorem posSemidef_fin4_zero_one_elementwise_iff {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hX : X.IsSymm) (h11 : X 1 1 = 0) :
    X.PosSemidef ↔
      (∀ i : Fin 4, X 1 i = 0 ∧ X i 1 = 0) ∧
        (0 ≤ X 0 0 ∧ 0 ≤ X 2 2 ∧ 0 ≤ X 3 3) ∧
        (0 ≤ (principalSubmatrix X {0, 2}).det ∧
          0 ≤ (consecutiveSubmatrix X 2 3 (by decide)).det) ∧
        (if X 2 2 = 0 then
          0 ≤ (principalSubmatrix X {0, 3}).det
        else 0 ≤ (principalSubmatrix X {0, 2, 3}).det) := by
  refine ⟨fun hpsd ↦ ⟨row_col_one_eq_zero_of_posSemidef hpsd h11,
    ⟨hpsd.diag_nonneg (i := 0), hpsd.diag_nonneg (i := 2), hpsd.diag_nonneg (i := 3)⟩,
    ⟨(posSemidef_principalSubmatrix hpsd {0, 2}).det_nonneg,
     (posSemidef_consecutiveSubmatrix hpsd 2 3 (by decide)).det_nonneg⟩,
    by split_ifs
       · exact (posSemidef_principalSubmatrix hpsd {0, 3}).det_nonneg
       · exact (posSemidef_principalSubmatrix hpsd {0, 2, 3}).det_nonneg⟩,
    fun ⟨hrow1, ⟨h00, h22, h33⟩, ⟨h02, h23⟩, hlast⟩ ↦ ?_⟩
  let Y : Matrix (Fin 3) (Fin 3) ℝ := principalSubmatrix X {0, 2, 3}
  have hY : Y.IsSymm := isSymm_principalSubmatrix hX {0, 2, 3}
  have hY_eq : Y = X.submatrix (![0, 2, 3] : Fin 3 → Fin 4) (![0, 2, 3] : Fin 3 → Fin 4) := by
    have hf := Finset.orderEmbOfFin_unique (f := (![0, 2, 3] : Fin 3 → Fin 4))
      (rfl : #({0, 2, 3} : Finset (Fin 4)) = 3)
      (fun i ↦ by fin_cases i <;> decide)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide)
    ext i j
    change principalSubmatrix X {0, 2, 3} i j =
      X.submatrix (![0, 2, 3] : Fin 3 → Fin 4) (![0, 2, 3] : Fin 3 → Fin 4) i j
    have hi := congrFun hf i
    have hj := congrFun hf j
    rw [principalSubmatrix_apply X {0, 2, 3} i j, Matrix.submatrix_apply, ← hi, ← hj]
  have hY_psd : Y.PosSemidef := by
    rw [posSemidef_iff_forall_kDiagonal_innerSaturated hY]
    intro k hk i hik
    interval_cases k
    · refine ⟨Finset.univ, (isInnerSaturatedIndexSet_of_le_two (by dsimp; omega)).mpr rfl, ?_⟩
      rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self,
        det_consecutiveSubmatrix_add_zero]
      have hi3 : i < 3 := by omega
      interval_cases i <;> simp [hY_eq, h00, h22, h33]
    · refine ⟨Finset.univ, (isInnerSaturatedIndexSet_of_le_two (by dsimp; omega)).mpr rfl, ?_⟩
      rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self]
      have hi2 : i < 2 := by omega
      interval_cases i
      · have hsub : consecutiveSubmatrix Y ⟨0, by omega⟩ ⟨0 + 1, hik⟩
            (Fin.le_def.mpr (Nat.le_add_right 0 1)) =
            X.submatrix (![0, 2] : Fin 2 → Fin 4) (![0, 2] : Fin 2 → Fin 4) := by
          ext r s; fin_cases r <;> fin_cases s <;>
            (rw [consecutiveSubmatrix_apply, hY_eq]; simp)
        rw [hsub, ← det_principalSubmatrix_of_strictMono4 X {0, 2} (![0, 2] : Fin 2 → Fin 4) rfl
          (fun r ↦ by fin_cases r <;> decide)
          (fun r s hrs ↦ by fin_cases r <;> fin_cases s <;> simp at hrs ⊢)]
        exact h02
      · have hsub : consecutiveSubmatrix Y ⟨1, by omega⟩ ⟨1 + 1, hik⟩
            (Fin.le_def.mpr (Nat.le_add_right 1 1)) =
            consecutiveSubmatrix X 2 3 (by decide) := by
          ext r s; fin_cases r <;> fin_cases s <;>
            (rw [consecutiveSubmatrix_apply, consecutiveSubmatrix_apply, hY_eq]; simp)
        rw [hsub]
        exact h23
    · have hi1 : i < 1 := by omega
      interval_cases i
      have hfull : consecutiveSubmatrix Y ⟨0, by omega⟩ ⟨0 + 2, hik⟩
          (Fin.le_def.mpr (Nat.le_add_right 0 2)) =
          Y.submatrix (finCongr rfl) (finCongr rfl) := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [consecutiveSubmatrix_apply]
      have hY11 : Y 1 1 = X 2 2 := by simp [hY_eq]
      by_cases hx22 : X 2 2 = 0
      · simp only [hx22, ↓reduceIte] at hlast
        let I' : Finset (Fin 3) := {0, 2}
        refine ⟨I', ?_, ?_⟩
        · rw [hfull, isInnerSaturatedIndexSet_submatrix_finCongr]
          have hmap : I'.map (finCongr rfl).toEmbedding = {0, 2} := by ext x; simp [I']
          rw [hmap, isInnerSaturatedIndexSet_fin3_iff, hY11, hx22]
          simp
        · rw [det_principalSubmatrix, hfull]
          change 0 ≤
            (Y.submatrix (finCongr rfl).toEmbedding (finCongr rfl).toEmbedding).principalMinor I'
          rw [Matrix.principalMinor_submatrix]
          have hmap : I'.map (finCongr rfl).toEmbedding = {0, 2} := by ext x; simp [I']
          rw [hmap, ← det_principalSubmatrix]
          have h03 : principalSubmatrix Y {0, 2} = principalSubmatrix X {0, 3} := by
            have hfY := Finset.orderEmbOfFin_unique (f := (![0, 2] : Fin 2 → Fin 3))
              (rfl : #({0, 2} : Finset (Fin 3)) = 2)
              (fun r ↦ by fin_cases r <;> decide)
              (fun r s hrs ↦ by
                fin_cases r <;> fin_cases s <;> first | exact absurd hrs (by decide) | decide)
            have hfX := Finset.orderEmbOfFin_unique (f := (![0, 3] : Fin 2 → Fin 4))
              (rfl : #({0, 3} : Finset (Fin 4)) = 2)
              (fun r ↦ by fin_cases r <;> decide)
              (fun r s hrs ↦ by
                fin_cases r <;> fin_cases s <;> first | exact absurd hrs (by decide) | decide)
            ext r s
            have hrY := congrFun hfY r
            have hsY := congrFun hfY s
            have hrX := congrFun hfX r
            have hsX := congrFun hfX s
            rw [principalSubmatrix_apply Y {0, 2} r s, principalSubmatrix_apply X {0, 3} r s,
              ← hrY, ← hsY, ← hrX, ← hsX]
            fin_cases r <;> fin_cases s <;> rw [hY_eq, Matrix.submatrix_apply] <;> rfl
          rw [h03]
          exact hlast
      · simp only [hx22, ↓reduceIte] at hlast
        refine ⟨Finset.univ, ?_, ?_⟩
        · rw [hfull, isInnerSaturatedIndexSet_submatrix_finCongr]
          have hmap : (Finset.univ : Finset (Fin 3)).map (finCongr rfl).toEmbedding =
              Finset.univ := by ext x; simp
          rw [hmap, isInnerSaturatedIndexSet_fin3_iff, hY11,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hx22)]
        · rw [principalSubmatrix_univ, Matrix.det_submatrix_equiv_self, hfull,
            Matrix.det_submatrix_equiv_self]
          exact hlast
  rw [posSemidef_iff_isSymm_and_dotProduct_nonneg]
  refine ⟨hX, fun c ↦ ?_⟩
  have hquad := (posSemidef_iff_isSymm_and_dotProduct_nonneg.mp hY_psd).2 ![c 0, c 2, c 3]
  have heq : c ⬝ᵥ X *ᵥ c = ![c 0, c 2, c 3] ⬝ᵥ Y *ᵥ ![c 0, c 2, c 3] := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three, hY_eq,
      Matrix.submatrix_apply, (hrow1 0).1, (hrow1 1).1, (hrow1 2).1, (hrow1 3).1,
      (hrow1 0).2, (hrow1 2).2, (hrow1 3).2]
    norm_num
  rw [heq]
  exact hquad

end Papers.arxiv_2501_00894
