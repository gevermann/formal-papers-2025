module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhichao Chen, Zixu Li, "A cluster theory
   approach from mutation invariants to Diophantine equations", arXiv:2501.09435,
   https://arxiv.org/abs/2501.09435v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09435.LaurentPoly
public import Papers.arxiv_2501_09435.RankTwoTables

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-2 Cluster Variable Tables in `LaurentPoly2` and Polynomial Evaluation

Represents the finite-type rank-2 cluster variable tables (`A₁ × A₁`, `A₂`, `B₂`, `G₂`) as
pairs of bivariate Laurent polynomials in `LaurentPoly2`, matches them against `RankTwoTables`,
proves coefficient non-negativity, defines polynomial evaluation `eval2Laurent`, and records the
explicit cluster orderings `L₄`, `L₁₀`, `L₆`, `L₈` from Section 4 of Chen--Li (`arXiv:2501.09435`).

## Main declarations

- `Papers.«arxiv-2501.09435».a1a1LaurentClusters`,
  `Papers.«arxiv-2501.09435».a2LaurentClusters`,
  `Papers.«arxiv-2501.09435».b2LaurentClusters`,
  `Papers.«arxiv-2501.09435».g2LaurentClusters`
- `Papers.«arxiv-2501.09435».a1a1LaurentClusters_injective`,
  `Papers.«arxiv-2501.09435».a2LaurentClusters_injective`,
  `Papers.«arxiv-2501.09435».b2LaurentClusters_injective`,
  `Papers.«arxiv-2501.09435».g2LaurentClusters_injective`
- `Papers.«arxiv-2501.09435».eval2Laurent`
- `Papers.«arxiv-2501.09435».a1a1ClusterSeq`, `Papers.«arxiv-2501.09435».a2ClusterSeq`,
  `Papers.«arxiv-2501.09435».b2ClusterSeq`, `Papers.«arxiv-2501.09435».g2ClusterSeq`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09435

section RankTwoLaurentTables

private lemma zpow_two_ratFun (x : RatFun 2) : x ^ (2 : ℤ) = x ^ 2 := by norm_cast
private lemma zpow_three_ratFun (x : RatFun 2) : x ^ (3 : ℤ) = x ^ 3 := by norm_cast
private lemma zpow_six_ratFun (x : RatFun 2) : x ^ (6 : ℤ) = x ^ 6 := by norm_cast
private lemma zpow_neg_one_ratFun (x : RatFun 2) : x ^ (-1 : ℤ) = x⁻¹ := zpow_neg_one x
private lemma zpow_neg_two_ratFun (x : RatFun 2) : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by
  norm_num [zpow_neg]
private lemma zpow_neg_three_ratFun (x : RatFun 2) : x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := by
  norm_num [zpow_neg]

/-- Type `A₁ × A₁` cluster table (4 clusters) in `LaurentPoly2 × LaurentPoly2`. -/
noncomputable def a1a1LaurentClusters : Fin 4 → LaurentPoly2 × LaurentPoly2
  | 0 => (lmon 1 0, lmon 0 1)
  | 1 => (2 * lmon (-1) 0, lmon 0 1)
  | 2 => (2 * lmon (-1) 0, 2 * lmon 0 (-1))
  | 3 => (lmon 1 0, 2 * lmon 0 (-1))

theorem a1a1LaurentClusters_def :
    a1a1LaurentClusters = fun i : Fin 4 ↦ match i with
      | 0 => (lmon 1 0, lmon 0 1)
      | 1 => (2 * lmon (-1) 0, lmon 0 1)
      | 2 => (2 * lmon (-1) 0, 2 * lmon 0 (-1))
      | 3 => (lmon 1 0, 2 * lmon 0 (-1)) := by
  ext i <;> fin_cases i <;> rfl

@[simp, grind =] theorem a1a1LaurentClusters_apply (i : Fin 4) :
    a1a1LaurentClusters i = match i with
      | 0 => (lmon 1 0, lmon 0 1)
      | 1 => (2 * lmon (-1) 0, lmon 0 1)
      | 2 => (2 * lmon (-1) 0, 2 * lmon 0 (-1))
      | 3 => (lmon 1 0, 2 * lmon 0 (-1)) := by
  fin_cases i <;> rfl

/-- Type `A₂` cluster table (10 clusters) in `LaurentPoly2 × LaurentPoly2`. -/
noncomputable def a2LaurentClusters : Fin 10 → LaurentPoly2 × LaurentPoly2
  | 0 => (lmon 1 0, lmon 0 1)
  | 1 => (lmon (-1) 0 * (lmon 0 1 + 1), lmon 0 1)
  | 2 => (lmon (-1) 0 * (lmon 0 1 + 1), lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1))
  | 3 => (lmon 0 (-1) * (lmon 1 0 + 1), lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1))
  | 4 => (lmon 0 (-1) * (lmon 1 0 + 1), lmon 1 0)
  | 5 => (lmon 0 1, lmon 1 0)
  | 6 => (lmon 0 1, lmon (-1) 0 * (lmon 0 1 + 1))
  | 7 => (lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1), lmon (-1) 0 * (lmon 0 1 + 1))
  | 8 => (lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1), lmon 0 (-1) * (lmon 1 0 + 1))
  | 9 => (lmon 1 0, lmon 0 (-1) * (lmon 1 0 + 1))

theorem a2LaurentClusters_def :
    a2LaurentClusters = fun i : Fin 10 ↦ match i with
      | 0 => (lmon 1 0, lmon 0 1)
      | 1 => (lmon (-1) 0 * (lmon 0 1 + 1), lmon 0 1)
      | 2 => (lmon (-1) 0 * (lmon 0 1 + 1), lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1))
      | 3 => (lmon 0 (-1) * (lmon 1 0 + 1), lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1))
      | 4 => (lmon 0 (-1) * (lmon 1 0 + 1), lmon 1 0)
      | 5 => (lmon 0 1, lmon 1 0)
      | 6 => (lmon 0 1, lmon (-1) 0 * (lmon 0 1 + 1))
      | 7 => (lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1), lmon (-1) 0 * (lmon 0 1 + 1))
      | 8 => (lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1), lmon 0 (-1) * (lmon 1 0 + 1))
      | 9 => (lmon 1 0, lmon 0 (-1) * (lmon 1 0 + 1)) := by
  ext i <;> fin_cases i <;> rfl

@[simp, grind =] theorem a2LaurentClusters_apply (i : Fin 10) :
    a2LaurentClusters i = match i with
      | 0 => (lmon 1 0, lmon 0 1)
      | 1 => (lmon (-1) 0 * (lmon 0 1 + 1), lmon 0 1)
      | 2 => (lmon (-1) 0 * (lmon 0 1 + 1), lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1))
      | 3 => (lmon 0 (-1) * (lmon 1 0 + 1), lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1))
      | 4 => (lmon 0 (-1) * (lmon 1 0 + 1), lmon 1 0)
      | 5 => (lmon 0 1, lmon 1 0)
      | 6 => (lmon 0 1, lmon (-1) 0 * (lmon 0 1 + 1))
      | 7 => (lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1), lmon (-1) 0 * (lmon 0 1 + 1))
      | 8 => (lmon (-1) (-1) * (lmon 1 0 + lmon 0 1 + 1), lmon 0 (-1) * (lmon 1 0 + 1))
      | 9 => (lmon 1 0, lmon 0 (-1) * (lmon 1 0 + 1)) := by
  fin_cases i <;> rfl

/-- Type `B₂` cluster table (6 clusters) in `LaurentPoly2 × LaurentPoly2`. -/
noncomputable def b2LaurentClusters : Fin 6 → LaurentPoly2 × LaurentPoly2
  | 0 => (lmon 1 0, lmon 0 1)
  | 1 => (lmon (-1) 0 * (lmon 0 2 + 1), lmon 0 1)
  | 2 => (lmon (-1) 0 * (lmon 0 2 + 1), lmon (-1) (-1) * (lmon 0 2 + lmon 1 0 + 1))
  | 3 => (lmon (-1) (-2) * (lmon 0 2 + lmon 2 0 + 2 * lmon 1 0 + 1),
      lmon (-1) (-1) * (lmon 0 2 + lmon 1 0 + 1))
  | 4 => (lmon (-1) (-2) * (lmon 0 2 + lmon 2 0 + 2 * lmon 1 0 + 1),
      lmon 0 (-1) * (lmon 1 0 + 1))
  | 5 => (lmon 1 0, lmon 0 (-1) * (lmon 1 0 + 1))

theorem b2LaurentClusters_def :
    b2LaurentClusters = fun i : Fin 6 ↦ match i with
      | 0 => (lmon 1 0, lmon 0 1)
      | 1 => (lmon (-1) 0 * (lmon 0 2 + 1), lmon 0 1)
      | 2 => (lmon (-1) 0 * (lmon 0 2 + 1), lmon (-1) (-1) * (lmon 0 2 + lmon 1 0 + 1))
      | 3 => (lmon (-1) (-2) * (lmon 0 2 + lmon 2 0 + 2 * lmon 1 0 + 1),
          lmon (-1) (-1) * (lmon 0 2 + lmon 1 0 + 1))
      | 4 => (lmon (-1) (-2) * (lmon 0 2 + lmon 2 0 + 2 * lmon 1 0 + 1),
          lmon 0 (-1) * (lmon 1 0 + 1))
      | 5 => (lmon 1 0, lmon 0 (-1) * (lmon 1 0 + 1)) := by
  ext i <;> fin_cases i <;> rfl

@[simp, grind =] theorem b2LaurentClusters_apply (i : Fin 6) :
    b2LaurentClusters i = match i with
      | 0 => (lmon 1 0, lmon 0 1)
      | 1 => (lmon (-1) 0 * (lmon 0 2 + 1), lmon 0 1)
      | 2 => (lmon (-1) 0 * (lmon 0 2 + 1), lmon (-1) (-1) * (lmon 0 2 + lmon 1 0 + 1))
      | 3 => (lmon (-1) (-2) * (lmon 0 2 + lmon 2 0 + 2 * lmon 1 0 + 1),
          lmon (-1) (-1) * (lmon 0 2 + lmon 1 0 + 1))
      | 4 => (lmon (-1) (-2) * (lmon 0 2 + lmon 2 0 + 2 * lmon 1 0 + 1),
          lmon 0 (-1) * (lmon 1 0 + 1))
      | 5 => (lmon 1 0, lmon 0 (-1) * (lmon 1 0 + 1)) := by
  fin_cases i <;> rfl

/-- Type `G₂` cluster table (8 clusters) in `LaurentPoly2 × LaurentPoly2`. -/
noncomputable def g2LaurentClusters : Fin 8 → LaurentPoly2 × LaurentPoly2
  | 0 => (lmon 1 0, lmon 0 1)
  | 1 => (lmon (-1) 0 * (lmon 0 3 + 1), lmon 0 1)
  | 2 => (lmon (-1) 0 * (lmon 0 3 + 1), lmon (-1) (-1) * (lmon 0 3 + lmon 1 0 + 1))
  | 3 => (lmon (-2) (-3) * (lmon 0 6 + 3 * lmon 1 3 + 2 * lmon 0 3 + lmon 3 0 +
        3 * lmon 2 0 + 3 * lmon 1 0 + 1),
      lmon (-1) (-1) * (lmon 0 3 + lmon 1 0 + 1))
  | 4 => (lmon (-2) (-3) * (lmon 0 6 + 3 * lmon 1 3 + 2 * lmon 0 3 + lmon 3 0 +
        3 * lmon 2 0 + 3 * lmon 1 0 + 1),
      lmon (-1) (-2) * (lmon 0 3 + lmon 2 0 + 2 * lmon 1 0 + 1))
  | 5 => (lmon (-1) (-3) * (lmon 0 3 + lmon 3 0 + 3 * lmon 2 0 + 3 * lmon 1 0 + 1),
      lmon (-1) (-2) * (lmon 0 3 + lmon 2 0 + 2 * lmon 1 0 + 1))
  | 6 => (lmon (-1) (-3) * (lmon 0 3 + lmon 3 0 + 3 * lmon 2 0 + 3 * lmon 1 0 + 1),
      lmon 0 (-1) * (lmon 1 0 + 1))
  | 7 => (lmon 1 0, lmon 0 (-1) * (lmon 1 0 + 1))

theorem g2LaurentClusters_def :
    g2LaurentClusters = fun i : Fin 8 ↦ match i with
      | 0 => (lmon 1 0, lmon 0 1)
      | 1 => (lmon (-1) 0 * (lmon 0 3 + 1), lmon 0 1)
      | 2 => (lmon (-1) 0 * (lmon 0 3 + 1), lmon (-1) (-1) * (lmon 0 3 + lmon 1 0 + 1))
      | 3 => (lmon (-2) (-3) * (lmon 0 6 + 3 * lmon 1 3 + 2 * lmon 0 3 + lmon 3 0 +
            3 * lmon 2 0 + 3 * lmon 1 0 + 1),
          lmon (-1) (-1) * (lmon 0 3 + lmon 1 0 + 1))
      | 4 => (lmon (-2) (-3) * (lmon 0 6 + 3 * lmon 1 3 + 2 * lmon 0 3 + lmon 3 0 +
            3 * lmon 2 0 + 3 * lmon 1 0 + 1),
          lmon (-1) (-2) * (lmon 0 3 + lmon 2 0 + 2 * lmon 1 0 + 1))
      | 5 => (lmon (-1) (-3) * (lmon 0 3 + lmon 3 0 + 3 * lmon 2 0 + 3 * lmon 1 0 + 1),
          lmon (-1) (-2) * (lmon 0 3 + lmon 2 0 + 2 * lmon 1 0 + 1))
      | 6 => (lmon (-1) (-3) * (lmon 0 3 + lmon 3 0 + 3 * lmon 2 0 + 3 * lmon 1 0 + 1),
          lmon 0 (-1) * (lmon 1 0 + 1))
      | 7 => (lmon 1 0, lmon 0 (-1) * (lmon 1 0 + 1)) := by
  ext i <;> fin_cases i <;> rfl

@[simp, grind =] theorem g2LaurentClusters_apply (i : Fin 8) :
    g2LaurentClusters i = match i with
      | 0 => (lmon 1 0, lmon 0 1)
      | 1 => (lmon (-1) 0 * (lmon 0 3 + 1), lmon 0 1)
      | 2 => (lmon (-1) 0 * (lmon 0 3 + 1), lmon (-1) (-1) * (lmon 0 3 + lmon 1 0 + 1))
      | 3 => (lmon (-2) (-3) * (lmon 0 6 + 3 * lmon 1 3 + 2 * lmon 0 3 + lmon 3 0 +
            3 * lmon 2 0 + 3 * lmon 1 0 + 1),
          lmon (-1) (-1) * (lmon 0 3 + lmon 1 0 + 1))
      | 4 => (lmon (-2) (-3) * (lmon 0 6 + 3 * lmon 1 3 + 2 * lmon 0 3 + lmon 3 0 +
            3 * lmon 2 0 + 3 * lmon 1 0 + 1),
          lmon (-1) (-2) * (lmon 0 3 + lmon 2 0 + 2 * lmon 1 0 + 1))
      | 5 => (lmon (-1) (-3) * (lmon 0 3 + lmon 3 0 + 3 * lmon 2 0 + 3 * lmon 1 0 + 1),
          lmon (-1) (-2) * (lmon 0 3 + lmon 2 0 + 2 * lmon 1 0 + 1))
      | 6 => (lmon (-1) (-3) * (lmon 0 3 + lmon 3 0 + 3 * lmon 2 0 + 3 * lmon 1 0 + 1),
          lmon 0 (-1) * (lmon 1 0 + 1))
      | 7 => (lmon 1 0, lmon 0 (-1) * (lmon 1 0 + 1)) := by
  fin_cases i <;> rfl

theorem laurentToRatFun_a1a1LaurentClusters (i : Fin 4) :
    (laurentToRatFun (a1a1LaurentClusters i).1, laurentToRatFun (a1a1LaurentClusters i).2) =
      a1a1Clusters i := by
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  fin_cases i <;>
    simp only [a1a1LaurentClusters_apply, a1a1Clusters_apply, map_mul, map_ofNat,
      laurentToRatFun_lmon, zpow_zero, zpow_one, zpow_neg_one_ratFun] <;>
    ext <;> field_simp

theorem laurentToRatFun_a2LaurentClusters (i : Fin 10) :
    (laurentToRatFun (a2LaurentClusters i).1, laurentToRatFun (a2LaurentClusters i).2) =
      a2Clusters i := by
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  fin_cases i <;>
    simp only [a2LaurentClusters_apply, a2Clusters_apply, map_add, map_mul, map_one,
      laurentToRatFun_lmon, zpow_zero, zpow_one, zpow_neg_one_ratFun] <;>
    ext <;> field_simp

theorem laurentToRatFun_b2LaurentClusters (i : Fin 6) :
    (laurentToRatFun (b2LaurentClusters i).1, laurentToRatFun (b2LaurentClusters i).2) =
      b2Clusters i := by
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  fin_cases i <;>
    simp only [b2LaurentClusters_apply, b2Clusters_apply, map_add, map_mul, map_one, map_ofNat,
      laurentToRatFun_lmon, zpow_zero, zpow_one, zpow_two_ratFun, zpow_neg_one_ratFun,
      zpow_neg_two_ratFun] <;>
    ext <;> field_simp

theorem laurentToRatFun_g2LaurentClusters (i : Fin 8) :
    (laurentToRatFun (g2LaurentClusters i).1, laurentToRatFun (g2LaurentClusters i).2) =
      g2Clusters i := by
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  fin_cases i <;>
    simp only [g2LaurentClusters_apply, g2Clusters_apply, map_add, map_mul, map_one, map_ofNat,
      laurentToRatFun_lmon, zpow_zero, zpow_one, zpow_two_ratFun, zpow_three_ratFun,
      zpow_six_ratFun, zpow_neg_one_ratFun, zpow_neg_two_ratFun, zpow_neg_three_ratFun] <;>
    ext <;> field_simp

/-- Pairwise distinctness of the `4` Laurent clusters of type `A₁ × A₁`. -/
theorem a1a1LaurentClusters_injective : Function.Injective a1a1LaurentClusters := fun i j h ↦
  a1a1Clusters_injective (by
    rw [← laurentToRatFun_a1a1LaurentClusters i, ← laurentToRatFun_a1a1LaurentClusters j, h])

/-- Pairwise distinctness of the `10` Laurent clusters of type `A₂`. -/
theorem a2LaurentClusters_injective : Function.Injective a2LaurentClusters := fun i j h ↦
  a2Clusters_injective (by
    rw [← laurentToRatFun_a2LaurentClusters i, ← laurentToRatFun_a2LaurentClusters j, h])

/-- Pairwise distinctness of the `6` Laurent clusters of type `B₂`. -/
theorem b2LaurentClusters_injective : Function.Injective b2LaurentClusters := fun i j h ↦
  b2Clusters_injective (by
    rw [← laurentToRatFun_b2LaurentClusters i, ← laurentToRatFun_b2LaurentClusters j, h])

/-- Pairwise distinctness of the `8` Laurent clusters of type `G₂`. -/
theorem g2LaurentClusters_injective : Function.Injective g2LaurentClusters := fun i j h ↦
  g2Clusters_injective (by
    rw [← laurentToRatFun_g2LaurentClusters i, ← laurentToRatFun_g2LaurentClusters j, h])

theorem a1a1LaurentClusters_isNonneg (i : Fin 4) :
    IsNonnegLaurent (a1a1LaurentClusters i).1 ∧ IsNonnegLaurent (a1a1LaurentClusters i).2 := by
  have hl := isNonnegLaurent_lmon
  have hm := isNonnegLaurent_natCast_mul_lmon
  fin_cases i <;> rw [a1a1LaurentClusters_apply]
  · exact ⟨hl 1 0, hl 0 1⟩
  · exact ⟨hm 2 (-1) 0, hl 0 1⟩
  · exact ⟨hm 2 (-1) 0, hm 2 0 (-1)⟩
  · exact ⟨hl 1 0, hm 2 0 (-1)⟩

theorem a2LaurentClusters_isNonneg (i : Fin 10) :
    IsNonnegLaurent (a2LaurentClusters i).1 ∧ IsNonnegLaurent (a2LaurentClusters i).2 := by
  have h1 := isNonnegLaurent_one
  have hl := isNonnegLaurent_lmon
  have ha : IsNonnegLaurent (lmon 1 0 + 1) := (hl 1 0).add h1
  have hb : IsNonnegLaurent (lmon 0 1 + 1) := (hl 0 1).add h1
  have hc : IsNonnegLaurent (lmon 1 0 + lmon 0 1 + 1) := ((hl 1 0).add (hl 0 1)).add h1
  fin_cases i <;> rw [a2LaurentClusters_apply]
  · exact ⟨hl 1 0, hl 0 1⟩
  · exact ⟨(hl (-1) 0).mul hb, hl 0 1⟩
  · exact ⟨(hl (-1) 0).mul hb, (hl (-1) (-1)).mul hc⟩
  · exact ⟨(hl 0 (-1)).mul ha, (hl (-1) (-1)).mul hc⟩
  · exact ⟨(hl 0 (-1)).mul ha, hl 1 0⟩
  · exact ⟨hl 0 1, hl 1 0⟩
  · exact ⟨hl 0 1, (hl (-1) 0).mul hb⟩
  · exact ⟨(hl (-1) (-1)).mul hc, (hl (-1) 0).mul hb⟩
  · exact ⟨(hl (-1) (-1)).mul hc, (hl 0 (-1)).mul ha⟩
  · exact ⟨hl 1 0, (hl 0 (-1)).mul ha⟩

theorem b2LaurentClusters_isNonneg (i : Fin 6) :
    IsNonnegLaurent (b2LaurentClusters i).1 ∧ IsNonnegLaurent (b2LaurentClusters i).2 := by
  have h1 := isNonnegLaurent_one
  have hl := isNonnegLaurent_lmon
  have ha : IsNonnegLaurent (lmon 1 0 + 1) := (hl 1 0).add h1
  have hb : IsNonnegLaurent (lmon 0 2 + 1) := (hl 0 2).add h1
  have hm : IsNonnegLaurent (lmon 0 2 + lmon 1 0 + 1) := ((hl 0 2).add (hl 1 0)).add h1
  have hn : IsNonnegLaurent (lmon 0 2 + lmon 2 0 + 2 * lmon 1 0 + 1) :=
    (((hl 0 2).add (hl 2 0)).add (isNonnegLaurent_natCast_mul_lmon 2 1 0)).add h1
  fin_cases i <;> rw [b2LaurentClusters_apply]
  · exact ⟨hl 1 0, hl 0 1⟩
  · exact ⟨(hl (-1) 0).mul hb, hl 0 1⟩
  · exact ⟨(hl (-1) 0).mul hb, (hl (-1) (-1)).mul hm⟩
  · exact ⟨(hl (-1) (-2)).mul hn, (hl (-1) (-1)).mul hm⟩
  · exact ⟨(hl (-1) (-2)).mul hn, (hl 0 (-1)).mul ha⟩
  · exact ⟨hl 1 0, (hl 0 (-1)).mul ha⟩

theorem g2LaurentClusters_isNonneg (i : Fin 8) :
    IsNonnegLaurent (g2LaurentClusters i).1 ∧ IsNonnegLaurent (g2LaurentClusters i).2 := by
  have h1 := isNonnegLaurent_one
  have hl := isNonnegLaurent_lmon
  have hm2 := isNonnegLaurent_natCast_mul_lmon 2
  have hm3 := isNonnegLaurent_natCast_mul_lmon 3
  have ha : IsNonnegLaurent (lmon 1 0 + 1) := (hl 1 0).add h1
  have hb : IsNonnegLaurent (lmon 0 3 + 1) := (hl 0 3).add h1
  have hm : IsNonnegLaurent (lmon 0 3 + lmon 1 0 + 1) := ((hl 0 3).add (hl 1 0)).add h1
  have hn : IsNonnegLaurent (lmon 0 3 + lmon 2 0 + 2 * lmon 1 0 + 1) :=
    (((hl 0 3).add (hl 2 0)).add (hm2 1 0)).add h1
  have hp : IsNonnegLaurent (lmon 0 3 + lmon 3 0 + 3 * lmon 2 0 + 3 * lmon 1 0 + 1) :=
    ((((hl 0 3).add (hl 3 0)).add (hm3 2 0)).add (hm3 1 0)).add h1
  have hq : IsNonnegLaurent (lmon 0 6 + 3 * lmon 1 3 + 2 * lmon 0 3 + lmon 3 0 +
      3 * lmon 2 0 + 3 * lmon 1 0 + 1) :=
    ((((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)).add (hl 3 0)).add (hm3 2 0)).add
      (hm3 1 0)).add h1
  fin_cases i <;> rw [g2LaurentClusters_apply]
  · exact ⟨hl 1 0, hl 0 1⟩
  · exact ⟨(hl (-1) 0).mul hb, hl 0 1⟩
  · exact ⟨(hl (-1) 0).mul hb, (hl (-1) (-1)).mul hm⟩
  · exact ⟨(hl (-2) (-3)).mul hq, (hl (-1) (-1)).mul hm⟩
  · exact ⟨(hl (-2) (-3)).mul hq, (hl (-1) (-2)).mul hn⟩
  · exact ⟨(hl (-1) (-3)).mul hp, (hl (-1) (-2)).mul hn⟩
  · exact ⟨(hl (-1) (-3)).mul hp, (hl 0 (-1)).mul ha⟩
  · exact ⟨hl 1 0, (hl 0 (-1)).mul ha⟩

/-- Evaluates `F ∈ ℚ[X₁, X₂]` at a Laurent pair `(c.1, c.2)`. -/
noncomputable def eval2Laurent (F : MvPolynomial (Fin 2) ℚ) (c : LaurentPoly2 × LaurentPoly2) :
    LaurentPoly2 :=
  MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then c.1 else c.2) F

theorem eval2Laurent_def :
    eval2Laurent = fun (F : MvPolynomial (Fin 2) ℚ) (c : LaurentPoly2 × LaurentPoly2) ↦
      MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then c.1 else c.2) F := by rfl

@[simp, grind =] theorem eval2Laurent_apply (F : MvPolynomial (Fin 2) ℚ)
    (c : LaurentPoly2 × LaurentPoly2) :
    eval2Laurent F c = MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then c.1 else c.2) F := by
  rfl

theorem eval2Laurent_lx_ly (F : MvPolynomial (Fin 2) ℚ) :
    eval2Laurent F (lx, ly) = mvPolyToLaurent F := by
  rw [eval2Laurent_apply, mvPolyToLaurent_apply]

theorem laurentToRatFun_eval2Laurent (F : MvPolynomial (Fin 2) ℚ)
    (c : LaurentPoly2 × LaurentPoly2) :
    laurentToRatFun (eval2Laurent F c) =
      MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then laurentToRatFun c.1 else
        laurentToRatFun c.2) F := by
  rw [eval2Laurent_apply]
  induction F using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact AlgHom.commutes laurentToRatFun r
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X]
    fin_cases i <;> simp

theorem laurentEval_eval2Laurent (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (F : MvPolynomial (Fin 2) ℚ) (c : LaurentPoly2 × LaurentPoly2) :
    laurentEval a b ha hb (eval2Laurent F c) =
      MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then laurentEval a b ha hb c.1 else
        laurentEval a b ha hb c.2) F := by
  rw [eval2Laurent_apply]
  induction F using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C, AlgHom.commutes]
    rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

theorem isNonnegLaurent_eval2Laurent {F : MvPolynomial (Fin 2) ℚ} (hf : ∀ s, 0 ≤ F.coeff s)
    {c : LaurentPoly2 × LaurentPoly2} (hc1 : IsNonnegLaurent c.1) (hc2 : IsNonnegLaurent c.2) :
    IsNonnegLaurent (eval2Laurent F c) := by
  rw [eval2Laurent_apply, F.as_sum, map_sum]
  refine isNonnegLaurent_sum _ _ fun s _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  exact ((isNonnegLaurent_C (hf s)).mul (isNonnegLaurent_prod _ _ fun i _ ↦ by
    fin_cases i <;> [exact hc1.pow _; exact hc2.pow _]))

/-- Cluster sequence `L₄ = (1, 2, 4, 3)` (0-indexed) for type `A₁ × A₁`. -/
def a1a1ClusterSeq : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2

theorem a1a1ClusterSeq_def :
    a1a1ClusterSeq = fun i : Fin 4 ↦ match i with
      | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem a1a1ClusterSeq_apply (i : Fin 4) :
    a1a1ClusterSeq i = match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 := by
  fin_cases i <;> rfl

theorem a1a1ClusterSeq_bijective : Function.Bijective a1a1ClusterSeq :=
  (Finite.injective_iff_bijective).mp (by decide)

/-- Cluster sequence `L₁₀ = (1, 2, 6, 7, 5, 10, 3, 8, 4, 9)` (0-indexed) for type `A₂`. -/
def a2ClusterSeq : Fin 10 → Fin 10
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 6
  | 4 => 4
  | 5 => 9
  | 6 => 2
  | 7 => 7
  | 8 => 3
  | 9 => 8

theorem a2ClusterSeq_def :
    a2ClusterSeq = fun i : Fin 10 ↦ match i with
      | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 4
      | 5 => 9 | 6 => 2 | 7 => 7 | 8 => 3 | 9 => 8 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem a2ClusterSeq_apply (i : Fin 10) :
    a2ClusterSeq i = match i with
      | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 4
      | 5 => 9 | 6 => 2 | 7 => 7 | 8 => 3 | 9 => 8 := by
  fin_cases i <;> rfl

theorem a2ClusterSeq_bijective : Function.Bijective a2ClusterSeq :=
  (Finite.injective_iff_bijective).mp (by decide)

/-- Cluster sequence `L₆ = (1, 2, 6, 3, 5, 4)` (0-indexed) for type `B₂`. -/
def b2ClusterSeq : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 2
  | 4 => 4
  | 5 => 3

theorem b2ClusterSeq_def :
    b2ClusterSeq = fun i : Fin 6 ↦ match i with
      | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 2 | 4 => 4 | 5 => 3 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem b2ClusterSeq_apply (i : Fin 6) :
    b2ClusterSeq i = match i with
      | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 2 | 4 => 4 | 5 => 3 := by
  fin_cases i <;> rfl

theorem b2ClusterSeq_bijective : Function.Bijective b2ClusterSeq :=
  (Finite.injective_iff_bijective).mp (by decide)

/-- Cluster sequence `L₈ = (1, 2, 8, 3, 7, 6, 5, 4)` (0-indexed) for type `G₂`. -/
def g2ClusterSeq : Fin 8 → Fin 8
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 2
  | 4 => 6
  | 5 => 5
  | 6 => 4
  | 7 => 3

theorem g2ClusterSeq_def :
    g2ClusterSeq = fun i : Fin 8 ↦ match i with
      | 0 => 0 | 1 => 1 | 2 => 7 | 3 => 2
      | 4 => 6 | 5 => 5 | 6 => 4 | 7 => 3 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem g2ClusterSeq_apply (i : Fin 8) :
    g2ClusterSeq i = match i with
      | 0 => 0 | 1 => 1 | 2 => 7 | 3 => 2
      | 4 => 6 | 5 => 5 | 6 => 4 | 7 => 3 := by
  fin_cases i <;> rfl

theorem g2ClusterSeq_bijective : Function.Bijective g2ClusterSeq :=
  (Finite.injective_iff_bijective).mp (by decide)

end RankTwoLaurentTables

end Papers.arxiv_2501_09435
