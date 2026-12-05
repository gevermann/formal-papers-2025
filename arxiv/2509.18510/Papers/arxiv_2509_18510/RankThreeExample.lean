module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Detherage, "Curvature of basis
   exchange walks", arXiv:2509.18510, https://arxiv.org/abs/2509.18510. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18510.UpperBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Negatively Curved Rank-3 ℝ-Linear Matroid Example

This module formalizes under standard Lean axioms the `14`-element rank-`3`
$\mathbb{R}$-linear matroid `negCurvRankThreeMatroid` constructed in Isabel Detherage,
*"Curvature of basis exchange walks"* (`arXiv:2509.18510`), establishing that representable
rank-`3` matroids can admit basis exchange walks with strictly negative Ollivier–Ricci
curvature (`κ ≤ -1 / 21`):

1. Exact up-neighborhoods `N(S - u)` and `N(T - u)` for `u ∈ {2, 3}`, each of cardinality `7`.
2. Exact exchange sets `exchangeJ negCurvRankThreeMatroid negCurvBasisS negCurvBasisT = {2, 3}`
   and `exchangeA negCurvRankThreeMatroid negCurvBasisS negCurvBasisT u = {4, 5, 6, 7, 8}`
   (cardinality `5`) for `u ∈ {2, 3}`.
3. Pairwise and global Ollivier–Ricci curvature upper bounds `≤ -1 / 21 < 0`, yielding the
   existential witness `exists_rank_three_isRepresentableOver_real_neg_ollivierRicci`.

## Source correspondence

In `arXiv:2509.18510`, Section 6.1:
- Matroid definition, seven basis families, `ℝ`-vector realization, and adjacent bases
  `S = {s, u, u'}`, `T = {t, u, u'}`: `Defs.lean` (`negCurvRankThreeMatroid`,
  `negCurvRankThreeMatroid_isBase_iff_seven_families`, `negCurvBasisS`, `negCurvBasisT`,
  `negCurvBasis_adj`).
- Up-neighborhood sets and sizes `|N(S - j)| = |N(T - j)| = 7`: `negCurv_upNeighbors_*` and
  `negCurv_ncard_upNeighbors_*`.
- Exchange sets `J = {u, u'}` and `A_j = {v₁, ..., v₅}` (`#A_j = 5`):
  `negCurv_exchangeJ_eq`, `negCurv_exchangeJFinset_eq`, `negCurv_exchangeA_*`,
  `negCurv_ncard_exchangeA_*`.
- Upper-bound evaluation `κ ≤ 1/3 + (1/3) * (2/7 - 2*5/7) = -1/21`:
  `negCurv_upperBound_rhs_eq`, `negCurv_pairOllivierRicci_le`, `negCurv_ollivierRicci_le`,
  `negCurv_ollivierRicci_lt_zero`, `exists_rank_three_isRepresentableOver_real_neg_ollivierRicci`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_18510

open ProbabilityTheory

/-! ### 1. Up-Neighborhoods for `negCurvBasisS` and `negCurvBasisT` -/

section UpNeighborhoods

private lemma negCurv_isBase_insert_pair_iff {a b x : Fin 14}
    (hab : negCurvClass a ≠ negCurvClass b) :
    negCurvRankThreeMatroid.IsBase (({x, a, b} : Finset (Fin 14)) : Set (Fin 14)) ↔
      negCurvClass x ≠ negCurvClass a ∧ negCurvClass x ≠ negCurvClass b := by
  rw [negCurvRankThreeMatroid_isBase_iff_finset]
  refine ⟨fun ⟨hcard, hinj⟩ ↦ ?_, fun ⟨hxa, hxb⟩ ↦ ?_⟩
  · have hxa : x ≠ a := by
      intro h; subst h
      have hle : ({x, b} : Finset (Fin 14)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.insert_idem] at hcard
      omega
    have hxb : x ≠ b := by
      intro h; subst h
      have hle : ({a, x} : Finset (Fin 14)).card ≤ 2 := Finset.card_le_two
      have heq : ({x, a, x} : Finset (Fin 14)) = {a, x} := by ext z; simp
      rw [heq] at hcard
      omega
    exact ⟨hinj x (by simp) a (by simp) hxa, hinj x (by simp) b (by simp) hxb⟩
  · have hxa' : x ≠ a := fun h ↦ hxa (h ▸ rfl)
    have hxb' : x ≠ b := fun h ↦ hxb (h ▸ rfl)
    have hab' : a ≠ b := fun h ↦ hab (h ▸ rfl)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hxa', hxb']),
        Finset.card_insert_of_notMem (by simp [hab']), Finset.card_singleton]
    · intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      exacts [absurd rfl hpq, hxa, hxb, hxa.symm, absurd rfl hpq, hab,
        hxb.symm, hab.symm, absurd rfl hpq]

private lemma negCurv_upNeighbors_eq_of_classes {F R : Finset (Fin 14)} {u a b : Fin 14}
    (hF : F.erase u = {a, b}) (hab : negCurvClass a ≠ negCurvClass b)
    (hR : ∀ x : Fin 14,
      (negCurvClass x ≠ negCurvClass a ∧ negCurvClass x ≠ negCurvClass b) ↔ x ∈ R) :
    negCurvRankThreeMatroid.upNeighbors (F : Set (Fin 14)) u = (R : Set (Fin 14)) := by
  ext x
  rw [Matroid.mem_upNeighbors_iff, ← Finset.coe_erase, hF, ← Finset.coe_insert,
    negCurv_isBase_insert_pair_iff hab, Finset.mem_coe, hR x]

/-- Exact up-neighborhood `N(S - u) = {t, u, v₁, ..., v₅}` for `S = {s, u, u'}`. -/
theorem negCurv_upNeighbors_S_two :
    negCurvRankThreeMatroid.upNeighbors negCurvBasisS.val 2 = {1, 2, 4, 5, 6, 7, 8} := by
  rw [val_negCurvBasisS]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    negCurv_upNeighbors_eq_of_classes (F := negCurvBaseS) (R := {1, 2, 4, 5, 6, 7, 8})
      (u := 2) (a := 0) (b := 3) (by rw [negCurvBaseS_def]; decide)
      (by simp only [negCurvClass_apply]; decide)
      fun x ↦ by simp only [negCurvClass_apply]; fin_cases x <;> decide

/-- Cardinality `|N(S - u)| = 7` for `S = {s, u, u'}`. -/
theorem negCurv_ncard_upNeighbors_S_two :
    (negCurvRankThreeMatroid.upNeighbors negCurvBasisS.val 2).ncard = 7 := by
  rw [negCurv_upNeighbors_S_two]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, Set.ncard_coe_finset]
  decide

/-- Exact up-neighborhood `N(S - u') = {t, u', v₁, ..., v₅}` for `S = {s, u, u'}`. -/
theorem negCurv_upNeighbors_S_three :
    negCurvRankThreeMatroid.upNeighbors negCurvBasisS.val 3 = {1, 3, 4, 5, 6, 7, 8} := by
  rw [val_negCurvBasisS]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    negCurv_upNeighbors_eq_of_classes (F := negCurvBaseS) (R := {1, 3, 4, 5, 6, 7, 8})
      (u := 3) (a := 0) (b := 2) (by rw [negCurvBaseS_def]; decide)
      (by simp only [negCurvClass_apply]; decide)
      fun x ↦ by simp only [negCurvClass_apply]; fin_cases x <;> decide

/-- Cardinality `|N(S - u')| = 7` for `S = {s, u, u'}`. -/
theorem negCurv_ncard_upNeighbors_S_three :
    (negCurvRankThreeMatroid.upNeighbors negCurvBasisS.val 3).ncard = 7 := by
  rw [negCurv_upNeighbors_S_three]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, Set.ncard_coe_finset]
  decide

/-- Exact up-neighborhood `N(T - u) = {s, u, w₁, ..., w₅}` for `T = {t, u, u'}`. -/
theorem negCurv_upNeighbors_T_two :
    negCurvRankThreeMatroid.upNeighbors negCurvBasisT.val 2 = {0, 2, 9, 10, 11, 12, 13} := by
  rw [val_negCurvBasisT]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    negCurv_upNeighbors_eq_of_classes (F := negCurvBaseT) (R := {0, 2, 9, 10, 11, 12, 13})
      (u := 2) (a := 1) (b := 3) (by rw [negCurvBaseT_def]; decide)
      (by simp only [negCurvClass_apply]; decide)
      fun x ↦ by simp only [negCurvClass_apply]; fin_cases x <;> decide

/-- Cardinality `|N(T - u)| = 7` for `T = {t, u, u'}`. -/
theorem negCurv_ncard_upNeighbors_T_two :
    (negCurvRankThreeMatroid.upNeighbors negCurvBasisT.val 2).ncard = 7 := by
  rw [negCurv_upNeighbors_T_two]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, Set.ncard_coe_finset]
  decide

/-- Exact up-neighborhood `N(T - u') = {s, u', w₁, ..., w₅}` for `T = {t, u, u'}`. -/
theorem negCurv_upNeighbors_T_three :
    negCurvRankThreeMatroid.upNeighbors negCurvBasisT.val 3 = {0, 3, 9, 10, 11, 12, 13} := by
  rw [val_negCurvBasisT]
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    negCurv_upNeighbors_eq_of_classes (F := negCurvBaseT) (R := {0, 3, 9, 10, 11, 12, 13})
      (u := 3) (a := 1) (b := 2) (by rw [negCurvBaseT_def]; decide)
      (by simp only [negCurvClass_apply]; decide)
      fun x ↦ by simp only [negCurvClass_apply]; fin_cases x <;> decide

/-- Cardinality `|N(T - u')| = 7` for `T = {t, u, u'}`. -/
theorem negCurv_ncard_upNeighbors_T_three :
    (negCurvRankThreeMatroid.upNeighbors negCurvBasisT.val 3).ncard = 7 := by
  rw [negCurv_upNeighbors_T_three]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, Set.ncard_coe_finset]
  decide

end UpNeighborhoods

/-! ### 2. Exchange Sets `J` and `A_u` -/

section ExchangeSets

private lemma negCurv_mem_inter_iff (x : Fin 14) :
    (x ∈ (negCurvBaseS : Set (Fin 14)) ∧ x ∈ (negCurvBaseT : Set (Fin 14))) ↔ x = 2 ∨ x = 3 := by
  simp only [Finset.mem_coe, mem_negCurvBaseS_iff, mem_negCurvBaseT_iff]
  fin_cases x <;> decide

/-- Exact exchange set `J = {u, u'} = {2, 3}` for `negCurvBasisS` and `negCurvBasisT`. -/
theorem negCurv_exchangeJ_eq :
    exchangeJ negCurvRankThreeMatroid negCurvBasisS negCurvBasisT = {2, 3} := by
  ext x
  rw [mem_exchangeJ_of_sdiff negCurvBasis_sdiff_right, Set.mem_inter_iff, val_negCurvBasisS,
    val_negCurvBasisT, negCurv_mem_inter_iff, ← val_negCurvBasisS, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rcases eq_or_ne x 2 with rfl | h2
  · rw [negCurv_upNeighbors_S_two]; simp
  · rcases eq_or_ne x 3 with rfl | h3
    · rw [negCurv_upNeighbors_S_three]; simp
    · simp [h2, h3]

/-- Finite-set view `exchangeJFinset = {2, 3}` for `negCurvBasisS` and `negCurvBasisT`. -/
theorem negCurv_exchangeJFinset_eq :
    exchangeJFinset negCurvRankThreeMatroid negCurvBasisS negCurvBasisT = {2, 3} := by
  rw [← Finset.coe_inj, coe_exchangeJFinset, negCurv_exchangeJ_eq, Finset.coe_insert,
    Finset.coe_singleton]

/-- Exact far-step set `A_u = {v₁, ..., v₅} = {4, 5, 6, 7, 8}` at `u = 2`. -/
theorem negCurv_exchangeA_two :
    exchangeA negCurvRankThreeMatroid negCurvBasisS negCurvBasisT 2 = {4, 5, 6, 7, 8} := by
  rw [exchangeA_def, negCurv_upNeighbors_S_two, negCurv_upNeighbors_T_two,
    negCurvBasis_sdiff_right]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_sdiff, Finset.coe_inj]
  decide

/-- Cardinality `|A_u| = 5` at `u = 2`. -/
theorem negCurv_ncard_exchangeA_two :
    (exchangeA negCurvRankThreeMatroid negCurvBasisS negCurvBasisT 2).ncard = 5 := by
  rw [negCurv_exchangeA_two]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, Set.ncard_coe_finset]
  decide

/-- Exact far-step set `A_{u'} = {v₁, ..., v₅} = {4, 5, 6, 7, 8}` at `u' = 3`. -/
theorem negCurv_exchangeA_three :
    exchangeA negCurvRankThreeMatroid negCurvBasisS negCurvBasisT 3 = {4, 5, 6, 7, 8} := by
  rw [exchangeA_def, negCurv_upNeighbors_S_three, negCurv_upNeighbors_T_three,
    negCurvBasis_sdiff_right]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_sdiff, Finset.coe_inj]
  decide

/-- Cardinality `|A_{u'}| = 5` at `u' = 3`. -/
theorem negCurv_ncard_exchangeA_three :
    (exchangeA negCurvRankThreeMatroid negCurvBasisS negCurvBasisT 3).ncard = 5 := by
  rw [negCurv_exchangeA_three]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, Set.ncard_coe_finset]
  decide

end ExchangeSets

/-! ### 3. Ollivier–Ricci Curvature Bounds (`κ ≤ -1 / 21 < 0`) -/

section CurvatureBounds

/-- Evaluation of the upper-bound expression for `negCurvBasisS` and `negCurvBasisT` to
`1/3 + (1/3) * (2/7 - 2 * 5/7) = -1/21`. -/
theorem negCurv_upperBound_rhs_eq :
    1 / (negCurvRankThreeMatroid.rank : ℝ) + (1 / (negCurvRankThreeMatroid.rank : ℝ)) *
        ∑ u ∈ exchangeJFinset negCurvRankThreeMatroid negCurvBasisS negCurvBasisT,
          (1 / ((negCurvRankThreeMatroid.upNeighbors negCurvBasisT.val u).ncard : ℝ) -
            ((exchangeA negCurvRankThreeMatroid negCurvBasisS negCurvBasisT u).ncard : ℝ) /
              ((negCurvRankThreeMatroid.upNeighbors negCurvBasisS.val u).ncard : ℝ)) =
      -1 / 21 := by
  rw [negCurvRankThreeMatroid_rank, negCurv_exchangeJFinset_eq,
    Finset.sum_pair (by decide : (2 : Fin 14) ≠ 3), negCurv_ncard_upNeighbors_T_two,
    negCurv_ncard_exchangeA_two, negCurv_ncard_upNeighbors_S_two,
    negCurv_ncard_upNeighbors_T_three, negCurv_ncard_exchangeA_three,
    negCurv_ncard_upNeighbors_S_three]
  norm_num

/-- Pairwise Ollivier–Ricci curvature upper bound `κ(S, T) ≤ -1 / 21` for `negCurvBasisS` and
`negCurvBasisT`. -/
theorem negCurv_pairOllivierRicci_le :
    Kernel.pairOllivierRicci (Matroid.BasisSet.basisExchangeGraph negCurvRankThreeMatroid)
        (negCurvRankThreeMatroid.basisExchangeWalk negCurvRankThreeMatroid_rank_pos)
        negCurvBasisS negCurvBasisT ≤ -1 / 21 :=
  (pairOllivierRicci_le negCurvRankThreeMatroid negCurvRankThreeMatroid_rank_pos
    negCurvBasis_adj).trans_eq negCurv_upperBound_rhs_eq

/-- Global Ollivier–Ricci curvature upper bound `κ ≤ -1 / 21` for `negCurvRankThreeMatroid`. -/
theorem negCurv_ollivierRicci_le :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph negCurvRankThreeMatroid)
        (negCurvRankThreeMatroid.basisExchangeWalk negCurvRankThreeMatroid_rank_pos) ≤
      ((-1 / 21 : ℝ) : WithTop ℝ) :=
  (ollivierRicci_basisExchangeWalk_le_pairOllivierRicci_of_adj negCurvRankThreeMatroid
    negCurvRankThreeMatroid_rank_pos negCurvBasis_adj).trans
    (WithTop.coe_le_coe.mpr negCurv_pairOllivierRicci_le)

/-- Strictly negative global Ollivier–Ricci curvature `κ < 0` for `negCurvRankThreeMatroid`. -/
theorem negCurv_ollivierRicci_lt_zero :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph negCurvRankThreeMatroid)
        (negCurvRankThreeMatroid.basisExchangeWalk negCurvRankThreeMatroid_rank_pos) < 0 :=
  lt_of_le_of_lt negCurv_ollivierRicci_le (WithTop.coe_lt_coe.mpr (by norm_num))

/-- There exists a finite rank-`3` matroid representable over `ℝ` whose basis exchange walk has
strictly negative Ollivier–Ricci curvature. -/
theorem exists_rank_three_isRepresentableOver_real_neg_ollivierRicci :
    ∃ (α : Type) (M : Matroid α) (_ : M.Finite) (hrk : 0 < M.rank),
      M.rank = 3 ∧ M.IsRepresentableOver ℝ ∧
        Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M)
          (M.basisExchangeWalk hrk) < 0 :=
  ⟨Fin 14, negCurvRankThreeMatroid, inferInstance, negCurvRankThreeMatroid_rank_pos,
    negCurvRankThreeMatroid_rank, negCurvRankThreeMatroid_isRepresentableOver_real,
    negCurv_ollivierRicci_lt_zero⟩

end CurvatureBounds

end Papers.arxiv_2509_18510

end
