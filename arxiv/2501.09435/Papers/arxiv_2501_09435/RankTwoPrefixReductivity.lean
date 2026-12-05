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

public import Papers.arxiv_2501_09435.LaurentReductivity
public import Papers.arxiv_2501_09435.RankTwoLaurentTables

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prefix Reductivity for Types `A₂`, `B₂`, and `G₂`

Formalizes Step 2 of Theorem 4.5 for irreducible finite-type rank-2 cluster algebras (`A₂`,
`B₂`, `G₂`) from Chen--Li, *A cluster theory approach from mutation invariants to Diophantine
equations* (`arXiv:2501.09435`):

1. Coordinate prefix products of length `k ≥ 2` along `a2ClusterSeq`, `b2ClusterSeq`, and
   `g2ClusterSeq` are reductive.
2. General prefix reductivity theorem `prefix_eval2Laurent_isReductiveLaurent_of_prefixes`
   and its specializations `a2_prefix_eval2Laurent_isReductiveLaurent`,
   `b2_prefix_eval2Laurent_isReductiveLaurent`, and `g2_prefix_eval2Laurent_isReductiveLaurent`
   for any non-constant non-negative polynomial `F ∈ ℚ_{≥ 0}[X₁, X₂]`.

## Main declarations

- `Papers.«arxiv-2501.09435».a2Cluster_prefix_fst_isReductiveLaurent`,
  `Papers.«arxiv-2501.09435».a2Cluster_prefix_snd_isReductiveLaurent`
- `Papers.«arxiv-2501.09435».b2Cluster_prefix_fst_isReductiveLaurent`,
  `Papers.«arxiv-2501.09435».b2Cluster_prefix_snd_isReductiveLaurent`
- `Papers.«arxiv-2501.09435».g2Cluster_prefix_fst_isReductiveLaurent`,
  `Papers.«arxiv-2501.09435».g2Cluster_prefix_snd_isReductiveLaurent`
- `Papers.«arxiv-2501.09435».prefix_eval2Laurent_isReductiveLaurent_of_prefixes`,
  `Papers.«arxiv-2501.09435».a2_prefix_eval2Laurent_isReductiveLaurent`,
  `Papers.«arxiv-2501.09435».b2_prefix_eval2Laurent_isReductiveLaurent`,
  `Papers.«arxiv-2501.09435».g2_prefix_eval2Laurent_isReductiveLaurent`
-/

public section

namespace Papers.arxiv_2501_09435

section PrefixReductivity

private lemma prefix_prod_castSucc {m : ℕ} (g : Fin m → LaurentPoly2) (k : ℕ)
    (hk1 : k + 1 ≤ m) :
    (∏ j : Fin (k + 1), g (Fin.castLE hk1 j)) =
      (∏ j : Fin k, g (Fin.castLE (Nat.le_of_succ_le hk1) j)) *
        g ⟨k, hk1⟩ := by
  rw [Fin.prod_univ_castSucc]; rfl

private lemma prefix_prod_two {m : ℕ} (g : Fin m → LaurentPoly2) (hm : 2 ≤ m) :
    (∏ j : Fin 2, g (Fin.castLE hm j)) = g ⟨0, by omega⟩ * g ⟨1, by omega⟩ := by
  rw [Fin.prod_univ_two]; rfl

private lemma lmon_mul_step {a₁ b₁ a₂ b₂ : ℤ} {R₁ R₂ : LaurentPoly2} :
    (lmon a₁ b₁ * R₁) * (lmon a₂ b₂ * R₂) = lmon (a₁ + a₂) (b₁ + b₂) * (R₁ * R₂) := by
  rw [mul_mul_mul_comm, lmon_mul]

private lemma lmon_mul_step_unit {a₁ b₁ a₂ b₂ : ℤ} {R₁ : LaurentPoly2} :
    (lmon a₁ b₁ * R₁) * lmon a₂ b₂ = lmon (a₁ + a₂) (b₁ + b₂) * R₁ := by
  rw [mul_right_comm, lmon_mul]

private lemma mem_support_poly_zero {R : LaurentPoly2} (hR : IsNonnegLaurent R) :
    (0, 0) ∈ (R + 1).coeff.support :=
  hR.mem_support_add_right isNonnegLaurent_one (by simp)

private lemma mem_support_poly_lmon {a b : ℤ} {R : LaurentPoly2} (hR : IsNonnegLaurent R) :
    (a, b) ∈ (lmon a b + R).coeff.support :=
  (isNonnegLaurent_lmon a b).mem_support_add_left hR (mem_support_lmon.mpr rfl)

/-- **Step 2 (`A₂`, first coordinate)**: every prefix product of length `2 ≤ k ≤ 10` along
`a2ClusterSeq` is reductive. -/
theorem a2Cluster_prefix_fst_isReductiveLaurent (k : ℕ) (hk2 : 2 ≤ k) (hk10 : k ≤ 10) :
    IsReductiveLaurent
      (∏ j : Fin k, (a2LaurentClusters (a2ClusterSeq (Fin.castLE hk10 j))).1) := by
  have h1 := isNonnegLaurent_one
  have hl := isNonnegLaurent_lmon
  let A : LaurentPoly2 := lmon 1 0 + 1
  let B : LaurentPoly2 := lmon 0 1 + 1
  let C : LaurentPoly2 := lmon 1 0 + lmon 0 1 + 1
  have hA : IsNonnegLaurent A := (hl 1 0).add h1
  have hB : IsNonnegLaurent B := (hl 0 1).add h1
  have hC : IsNonnegLaurent C := ((hl 1 0).add (hl 0 1)).add h1
  have hA0 : (0, 0) ∈ A.coeff.support := mem_support_poly_zero (hl 1 0)
  have hA1 : (1, 0) ∈ A.coeff.support := mem_support_poly_lmon h1
  have hB0 : (0, 0) ∈ B.coeff.support := mem_support_poly_zero (hl 0 1)
  have hB1 : (0, 1) ∈ B.coeff.support := mem_support_poly_lmon h1
  have hC1 : (1, 0) ∈ C.coeff.support :=
    ((hl 1 0).add (hl 0 1)).mem_support_add_left h1 (mem_support_poly_lmon (hl 0 1))
  have hC0 : (0, 0) ∈ C.coeff.support := mem_support_poly_zero ((hl 1 0).add (hl 0 1))
  let g : Fin 10 → LaurentPoly2 := fun i ↦ (a2LaurentClusters (a2ClusterSeq i)).1
  have hg0 : g ⟨0, by decide⟩ = lmon 1 0 := by simp [g]
  have hg1 : g ⟨1, by decide⟩ = lmon (-1) 0 * B := by simp [g, B]
  have hg2 : g ⟨2, by decide⟩ = lmon 0 1 := by simp [g]
  have hg3 : g ⟨3, by decide⟩ = lmon 0 1 := by simp [g]
  have hg4 : g ⟨4, by decide⟩ = lmon 0 (-1) * A := by simp [g, A]
  have hg5 : g ⟨5, by decide⟩ = lmon 1 0 := by simp [g]
  have hg6 : g ⟨6, by decide⟩ = lmon (-1) 0 * B := by simp [g, B]
  have hg7 : g ⟨7, by decide⟩ = lmon (-1) (-1) * C := by simp [g, C]
  have hg8 : g ⟨8, by decide⟩ = lmon 0 (-1) * A := by simp [g, A]
  have hg9 : g ⟨9, by decide⟩ = lmon (-1) (-1) * C := by simp [g, C]
  have hp2 : (∏ j : Fin 2, g (Fin.castLE (by decide) j)) = lmon 0 0 * B := by
    rw [prefix_prod_two g, hg0, hg1, ← mul_assoc, lmon_mul]; norm_num
  have hp3 : (∏ j : Fin 3, g (Fin.castLE (by decide) j)) = lmon 0 1 * B := by
    rw [prefix_prod_castSucc g 2, hp2, hg2, lmon_mul_step_unit]; norm_num
  have hp4 : (∏ j : Fin 4, g (Fin.castLE (by decide) j)) = lmon 0 2 * B := by
    rw [prefix_prod_castSucc g 3, hp3, hg3, lmon_mul_step_unit]; norm_num
  have hp5 : (∏ j : Fin 5, g (Fin.castLE (by decide) j)) = lmon 0 1 * (B * A) := by
    rw [prefix_prod_castSucc g 4, hp4, hg4, lmon_mul_step]; norm_num
  have hp6 : (∏ j : Fin 6, g (Fin.castLE (by decide) j)) = lmon 1 1 * (B * A) := by
    rw [prefix_prod_castSucc g 5, hp5, hg5, lmon_mul_step_unit]; norm_num
  have hp7 : (∏ j : Fin 7, g (Fin.castLE (by decide) j)) = lmon 0 1 * (B * A * B) := by
    rw [prefix_prod_castSucc g 6, hp6, hg6, lmon_mul_step]; norm_num
  have hp8 : (∏ j : Fin 8, g (Fin.castLE (by decide) j)) =
      lmon (-1) 0 * (B * A * B * C) := by
    rw [prefix_prod_castSucc g 7, hp7, hg7, lmon_mul_step]; norm_num
  have hp9 : (∏ j : Fin 9, g (Fin.castLE (by decide) j)) =
      lmon (-1) (-1) * (B * A * B * C * A) := by
    rw [prefix_prod_castSucc g 8, hp8, hg8, lmon_mul_step]; norm_num
  have hp10 : (∏ j : Fin 10, g (Fin.castLE (by decide) j)) =
      lmon (-2) (-2) * (B * A * B * C * A * C) := by
    rw [prefix_prod_castSucc g 9, hp9, hg9, lmon_mul_step]; norm_num
  interval_cases k
  · rw [hp2]; exact isReductive_lmon_mul hB hB1 (by decide) (by decide) (by decide)
  · rw [hp3]; exact isReductive_lmon_mul hB hB0 (by decide) (by decide) (by decide)
  · rw [hp4]; exact isReductive_lmon_mul hB hB0 (by decide) (by decide) (by decide)
  · rw [hp5]
    exact isReductive_lmon_mul (hB.mul hA) (hB.mem_support_mul hA hB0 hA1)
      (by decide) (by decide) (by decide)
  · rw [hp6]
    exact isReductive_lmon_mul (hB.mul hA) (hB.mem_support_mul hA hB0 hA0)
      (by decide) (by decide) (by decide)
  · rw [hp7]
    exact isReductive_lmon_mul ((hB.mul hA).mul hB)
      ((hB.mul hA).mem_support_mul hB (hB.mem_support_mul hA hB0 hA0) hB0)
      (by decide) (by decide) (by decide)
  · rw [hp8]
    exact isReductive_lmon_mul (((hB.mul hA).mul hB).mul hC)
      (((hB.mul hA).mul hB).mem_support_mul hC
        ((hB.mul hA).mem_support_mul hB (hB.mem_support_mul hA hB0 hA1) hB0) hC1)
      (by decide) (by decide) (by decide)
  · rw [hp9]
    exact isReductive_lmon_mul ((((hB.mul hA).mul hB).mul hC).mul hA)
      ((((hB.mul hA).mul hB).mul hC).mem_support_mul hA
        (((hB.mul hA).mul hB).mem_support_mul hC
          ((hB.mul hA).mem_support_mul hB (hB.mem_support_mul hA hB1 hA1) hB1) hC0) hA1)
      (by decide) (by decide) (by decide)
  · rw [hp10]
    exact isReductive_lmon_mul (((((hB.mul hA).mul hB).mul hC).mul hA).mul hC)
      (((((hB.mul hA).mul hB).mul hC).mul hA).mem_support_mul hC
        ((((hB.mul hA).mul hB).mul hC).mem_support_mul hA
          (((hB.mul hA).mul hB).mem_support_mul hC
            ((hB.mul hA).mem_support_mul hB (hB.mem_support_mul hA hB1 hA1) hB1) hC1) hA1) hC1)
      (by decide) (by decide) (by decide)

/-- **Step 2 (`A₂`, second coordinate)**: every prefix product of length `2 ≤ k ≤ 10` along
`a2ClusterSeq` is reductive. -/
theorem a2Cluster_prefix_snd_isReductiveLaurent (k : ℕ) (hk2 : 2 ≤ k) (hk10 : k ≤ 10) :
    IsReductiveLaurent
      (∏ j : Fin k, (a2LaurentClusters (a2ClusterSeq (Fin.castLE hk10 j))).2) := by
  have h1 := isNonnegLaurent_one
  have hl := isNonnegLaurent_lmon
  let A : LaurentPoly2 := lmon 1 0 + 1
  let B : LaurentPoly2 := lmon 0 1 + 1
  let C : LaurentPoly2 := lmon 1 0 + lmon 0 1 + 1
  have hA : IsNonnegLaurent A := (hl 1 0).add h1
  have hB : IsNonnegLaurent B := (hl 0 1).add h1
  have hC : IsNonnegLaurent C := ((hl 1 0).add (hl 0 1)).add h1
  have hA0 : (0, 0) ∈ A.coeff.support := mem_support_poly_zero (hl 1 0)
  have hA1 : (1, 0) ∈ A.coeff.support := mem_support_poly_lmon h1
  have hB0 : (0, 0) ∈ B.coeff.support := mem_support_poly_zero (hl 0 1)
  have hB1 : (0, 1) ∈ B.coeff.support := mem_support_poly_lmon h1
  have hC1 : (1, 0) ∈ C.coeff.support :=
    ((hl 1 0).add (hl 0 1)).mem_support_add_left h1 (mem_support_poly_lmon (hl 0 1))
  have hC0 : (0, 0) ∈ C.coeff.support := mem_support_poly_zero ((hl 1 0).add (hl 0 1))
  let g : Fin 10 → LaurentPoly2 := fun i ↦ (a2LaurentClusters (a2ClusterSeq i)).2
  have hg0 : g ⟨0, by decide⟩ = lmon 0 1 := by simp [g]
  have hg1 : g ⟨1, by decide⟩ = lmon 0 1 := by simp [g]
  have hg2 : g ⟨2, by decide⟩ = lmon 1 0 := by simp [g]
  have hg3 : g ⟨3, by decide⟩ = lmon (-1) 0 * B := by simp [g, B]
  have hg4 : g ⟨4, by decide⟩ = lmon 1 0 := by simp [g]
  have hg5 : g ⟨5, by decide⟩ = lmon 0 (-1) * A := by simp [g, A]
  have hg6 : g ⟨6, by decide⟩ = lmon (-1) (-1) * C := by simp [g, C]
  have hg7 : g ⟨7, by decide⟩ = lmon (-1) 0 * B := by simp [g, B]
  have hg8 : g ⟨8, by decide⟩ = lmon (-1) (-1) * C := by simp [g, C]
  have hg9 : g ⟨9, by decide⟩ = lmon 0 (-1) * A := by simp [g, A]
  have hp2 : (∏ j : Fin 2, g (Fin.castLE (by decide) j)) = lmon 0 2 * 1 := by
    rw [prefix_prod_two g, hg0, hg1, lmon_mul, mul_one]; norm_num
  have hp3 : (∏ j : Fin 3, g (Fin.castLE (by decide) j)) = lmon 1 2 * 1 := by
    rw [prefix_prod_castSucc g 2, hp2, hg2, lmon_mul_step_unit]; norm_num
  have hp4 : (∏ j : Fin 4, g (Fin.castLE (by decide) j)) = lmon 0 2 * B := by
    rw [prefix_prod_castSucc g 3, hp3, hg3, lmon_mul_step, one_mul]; norm_num
  have hp5 : (∏ j : Fin 5, g (Fin.castLE (by decide) j)) = lmon 1 2 * B := by
    rw [prefix_prod_castSucc g 4, hp4, hg4, lmon_mul_step_unit]; norm_num
  have hp6 : (∏ j : Fin 6, g (Fin.castLE (by decide) j)) = lmon 1 1 * (B * A) := by
    rw [prefix_prod_castSucc g 5, hp5, hg5, lmon_mul_step]; norm_num
  have hp7 : (∏ j : Fin 7, g (Fin.castLE (by decide) j)) = lmon 0 0 * (B * A * C) := by
    rw [prefix_prod_castSucc g 6, hp6, hg6, lmon_mul_step]; norm_num
  have hp8 : (∏ j : Fin 8, g (Fin.castLE (by decide) j)) =
      lmon (-1) 0 * (B * A * C * B) := by
    rw [prefix_prod_castSucc g 7, hp7, hg7, lmon_mul_step]; norm_num
  have hp9 : (∏ j : Fin 9, g (Fin.castLE (by decide) j)) =
      lmon (-2) (-1) * (B * A * C * B * C) := by
    rw [prefix_prod_castSucc g 8, hp8, hg8, lmon_mul_step]; norm_num
  have hp10 : (∏ j : Fin 10, g (Fin.castLE (by decide) j)) =
      lmon (-2) (-2) * (B * A * C * B * C * A) := by
    rw [prefix_prod_castSucc g 9, hp9, hg9, lmon_mul_step]; norm_num
  interval_cases k
  · rw [hp2, mul_one]
    exact (isReductiveLaurent_iff _).mpr ⟨hl 0 2, (0, 2), mem_support_lmon.mpr rfl, by decide⟩
  · rw [hp3, mul_one]
    exact (isReductiveLaurent_iff _).mpr ⟨hl 1 2, (1, 2), mem_support_lmon.mpr rfl, by decide⟩
  · rw [hp4]; exact isReductive_lmon_mul hB hB0 (by decide) (by decide) (by decide)
  · rw [hp5]; exact isReductive_lmon_mul hB hB0 (by decide) (by decide) (by decide)
  · rw [hp6]
    exact isReductive_lmon_mul (hB.mul hA) (hB.mem_support_mul hA hB0 hA0)
      (by decide) (by decide) (by decide)
  · rw [hp7]
    exact isReductive_lmon_mul ((hB.mul hA).mul hC)
      ((hB.mul hA).mem_support_mul hC (hB.mem_support_mul hA hB1 hA0) hC0)
      (by decide) (by decide) (by decide)
  · rw [hp8]
    exact isReductive_lmon_mul (((hB.mul hA).mul hC).mul hB)
      (((hB.mul hA).mul hC).mem_support_mul hB
        ((hB.mul hA).mem_support_mul hC (hB.mem_support_mul hA hB0 hA1) hC1) hB0)
      (by decide) (by decide) (by decide)
  · rw [hp9]
    exact isReductive_lmon_mul ((((hB.mul hA).mul hC).mul hB).mul hC)
      ((((hB.mul hA).mul hC).mul hB).mem_support_mul hC
        (((hB.mul hA).mul hC).mem_support_mul hB
          ((hB.mul hA).mem_support_mul hC (hB.mem_support_mul hA hB1 hA1) hC1) hB1) hC1)
      (by decide) (by decide) (by decide)
  · rw [hp10]
    exact isReductive_lmon_mul (((((hB.mul hA).mul hC).mul hB).mul hC).mul hA)
      (((((hB.mul hA).mul hC).mul hB).mul hC).mem_support_mul hA
        ((((hB.mul hA).mul hC).mul hB).mem_support_mul hC
          (((hB.mul hA).mul hC).mem_support_mul hB
            ((hB.mul hA).mem_support_mul hC (hB.mem_support_mul hA hB1 hA1) hC1) hB1) hC1) hA1)
      (by decide) (by decide) (by decide)

/-- **Step 2 (`B₂`, first coordinate)**: every prefix product of length `2 ≤ k ≤ 6` along
`b2ClusterSeq` is reductive. -/
theorem b2Cluster_prefix_fst_isReductiveLaurent (k : ℕ) (hk2 : 2 ≤ k) (hk6 : k ≤ 6) :
    IsReductiveLaurent
      (∏ j : Fin k, (b2LaurentClusters (b2ClusterSeq (Fin.castLE hk6 j))).1) := by
  have h1 := isNonnegLaurent_one
  have hl := isNonnegLaurent_lmon
  let B₂ : LaurentPoly2 := lmon 0 2 + 1
  let N₂ : LaurentPoly2 := lmon 0 2 + lmon 2 0 + 2 * lmon 1 0 + 1
  have hB₂ : IsNonnegLaurent B₂ := (hl 0 2).add h1
  have hN₂ : IsNonnegLaurent N₂ :=
    (((hl 0 2).add (hl 2 0)).add (isNonnegLaurent_natCast_mul_lmon 2 1 0)).add h1
  have hB0 : (0, 0) ∈ B₂.coeff.support := mem_support_poly_zero (hl 0 2)
  have hB2 : (0, 2) ∈ B₂.coeff.support := mem_support_poly_lmon h1
  have hN20 : (2, 0) ∈ N₂.coeff.support :=
    (((hl 0 2).add (hl 2 0)).add (isNonnegLaurent_natCast_mul_lmon 2 1 0)).mem_support_add_left h1
      ((hl 0 2).add (hl 2 0) |>.mem_support_add_left (isNonnegLaurent_natCast_mul_lmon 2 1 0)
        ((hl 0 2).mem_support_add_right (hl 2 0) (mem_support_lmon.mpr rfl)))
  let g : Fin 6 → LaurentPoly2 := fun i ↦ (b2LaurentClusters (b2ClusterSeq i)).1
  have hg0 : g ⟨0, by decide⟩ = lmon 1 0 := by simp [g]
  have hg1 : g ⟨1, by decide⟩ = lmon (-1) 0 * B₂ := by simp [g, B₂]
  have hg2 : g ⟨2, by decide⟩ = lmon 1 0 := by simp [g]
  have hg3 : g ⟨3, by decide⟩ = lmon (-1) 0 * B₂ := by simp [g, B₂]
  have hg4 : g ⟨4, by decide⟩ = lmon (-1) (-2) * N₂ := by simp [g, N₂]
  have hg5 : g ⟨5, by decide⟩ = lmon (-1) (-2) * N₂ := by simp [g, N₂]
  have hp2 : (∏ j : Fin 2, g (Fin.castLE (by decide) j)) = lmon 0 0 * B₂ := by
    rw [prefix_prod_two g, hg0, hg1, ← mul_assoc, lmon_mul]; norm_num
  have hp3 : (∏ j : Fin 3, g (Fin.castLE (by decide) j)) = lmon 1 0 * B₂ := by
    rw [prefix_prod_castSucc g 2, hp2, hg2, lmon_mul_step_unit]; norm_num
  have hp4 : (∏ j : Fin 4, g (Fin.castLE (by decide) j)) = lmon 0 0 * (B₂ * B₂) := by
    rw [prefix_prod_castSucc g 3, hp3, hg3, lmon_mul_step]; norm_num
  have hp5 : (∏ j : Fin 5, g (Fin.castLE (by decide) j)) = lmon (-1) (-2) * (B₂ * B₂ * N₂) := by
    rw [prefix_prod_castSucc g 4, hp4, hg4, lmon_mul_step]; norm_num
  have hp6 : (∏ j : Fin 6, g (Fin.castLE (by decide) j)) =
      lmon (-2) (-4) * (B₂ * B₂ * N₂ * N₂) := by
    rw [prefix_prod_castSucc g 5, hp5, hg5, lmon_mul_step]; norm_num
  interval_cases k
  · rw [hp2]; exact isReductive_lmon_mul hB₂ hB2 (by decide) (by decide) (by decide)
  · rw [hp3]; exact isReductive_lmon_mul hB₂ hB0 (by decide) (by decide) (by decide)
  · rw [hp4]
    exact isReductive_lmon_mul (hB₂.mul hB₂) (hB₂.mem_support_mul hB₂ hB2 hB2)
      (by decide) (by decide) (by decide)
  · rw [hp5]
    exact isReductive_lmon_mul ((hB₂.mul hB₂).mul hN₂)
      ((hB₂.mul hB₂).mem_support_mul hN₂ (hB₂.mem_support_mul hB₂ hB2 hB2) hN20)
      (by decide) (by decide) (by decide)
  · rw [hp6]
    exact isReductive_lmon_mul (((hB₂.mul hB₂).mul hN₂).mul hN₂)
      (((hB₂.mul hB₂).mul hN₂).mem_support_mul hN₂
        ((hB₂.mul hB₂).mem_support_mul hN₂ (hB₂.mem_support_mul hB₂ hB2 hB2) hN20) hN20)
      (by decide) (by decide) (by decide)

/-- **Step 2 (`B₂`, second coordinate)**: every prefix product of length `2 ≤ k ≤ 6` along
`b2ClusterSeq` is reductive. -/
theorem b2Cluster_prefix_snd_isReductiveLaurent (k : ℕ) (hk2 : 2 ≤ k) (hk6 : k ≤ 6) :
    IsReductiveLaurent
      (∏ j : Fin k, (b2LaurentClusters (b2ClusterSeq (Fin.castLE hk6 j))).2) := by
  have h1 := isNonnegLaurent_one
  have hl := isNonnegLaurent_lmon
  let A : LaurentPoly2 := lmon 1 0 + 1
  let M₂ : LaurentPoly2 := lmon 0 2 + lmon 1 0 + 1
  have hA : IsNonnegLaurent A := (hl 1 0).add h1
  have hM₂ : IsNonnegLaurent M₂ := ((hl 0 2).add (hl 1 0)).add h1
  have hA0 : (0, 0) ∈ A.coeff.support := mem_support_poly_zero (hl 1 0)
  have hA1 : (1, 0) ∈ A.coeff.support := mem_support_poly_lmon h1
  have hM02 : (0, 2) ∈ M₂.coeff.support :=
    ((hl 0 2).add (hl 1 0)).mem_support_add_left h1 (mem_support_poly_lmon (hl 1 0))
  have hM10 : (1, 0) ∈ M₂.coeff.support :=
    ((hl 0 2).add (hl 1 0)).mem_support_add_left h1
      ((hl 0 2).mem_support_add_right (hl 1 0) (mem_support_lmon.mpr rfl))
  let g : Fin 6 → LaurentPoly2 := fun i ↦ (b2LaurentClusters (b2ClusterSeq i)).2
  have hg0 : g ⟨0, by decide⟩ = lmon 0 1 := by simp [g]
  have hg1 : g ⟨1, by decide⟩ = lmon 0 1 := by simp [g]
  have hg2 : g ⟨2, by decide⟩ = lmon 0 (-1) * A := by simp [g, A]
  have hg3 : g ⟨3, by decide⟩ = lmon (-1) (-1) * M₂ := by simp [g, M₂]
  have hg4 : g ⟨4, by decide⟩ = lmon 0 (-1) * A := by simp [g, A]
  have hg5 : g ⟨5, by decide⟩ = lmon (-1) (-1) * M₂ := by simp [g, M₂]
  have hp2 : (∏ j : Fin 2, g (Fin.castLE (by decide) j)) = lmon 0 2 * 1 := by
    rw [prefix_prod_two g, hg0, hg1, lmon_mul, mul_one]; norm_num
  have hp3 : (∏ j : Fin 3, g (Fin.castLE (by decide) j)) = lmon 0 1 * A := by
    rw [prefix_prod_castSucc g 2, hp2, hg2, lmon_mul_step, one_mul]; norm_num
  have hp4 : (∏ j : Fin 4, g (Fin.castLE (by decide) j)) = lmon (-1) 0 * (A * M₂) := by
    rw [prefix_prod_castSucc g 3, hp3, hg3, lmon_mul_step]; norm_num
  have hp5 : (∏ j : Fin 5, g (Fin.castLE (by decide) j)) = lmon (-1) (-1) * (A * M₂ * A) := by
    rw [prefix_prod_castSucc g 4, hp4, hg4, lmon_mul_step]; norm_num
  have hp6 : (∏ j : Fin 6, g (Fin.castLE (by decide) j)) =
      lmon (-2) (-2) * (A * M₂ * A * M₂) := by
    rw [prefix_prod_castSucc g 5, hp5, hg5, lmon_mul_step]; norm_num
  interval_cases k
  · rw [hp2, mul_one]
    exact (isReductiveLaurent_iff _).mpr ⟨hl 0 2, (0, 2), mem_support_lmon.mpr rfl, by decide⟩
  · rw [hp3]; exact isReductive_lmon_mul hA hA0 (by decide) (by decide) (by decide)
  · rw [hp4]
    exact isReductive_lmon_mul (hA.mul hM₂) (hA.mem_support_mul hM₂ hA1 hM10)
      (by decide) (by decide) (by decide)
  · rw [hp5]
    exact isReductive_lmon_mul ((hA.mul hM₂).mul hA)
      ((hA.mul hM₂).mem_support_mul hA (hA.mem_support_mul hM₂ hA1 hM02) hA1)
      (by decide) (by decide) (by decide)
  · rw [hp6]
    exact isReductive_lmon_mul (((hA.mul hM₂).mul hA).mul hM₂)
      (((hA.mul hM₂).mul hA).mem_support_mul hM₂
        ((hA.mul hM₂).mem_support_mul hA (hA.mem_support_mul hM₂ hA1 hM02) hA1) hM02)
      (by decide) (by decide) (by decide)

/-- **Step 2 (`G₂`, first coordinate)**: every prefix product of length `2 ≤ k ≤ 8` along
`g2ClusterSeq` is reductive. -/
theorem g2Cluster_prefix_fst_isReductiveLaurent (k : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8) :
    IsReductiveLaurent
      (∏ j : Fin k, (g2LaurentClusters (g2ClusterSeq (Fin.castLE hk8 j))).1) := by
  have h1 := isNonnegLaurent_one
  have hl := isNonnegLaurent_lmon
  have hm2 := isNonnegLaurent_natCast_mul_lmon 2
  have hm3 := isNonnegLaurent_natCast_mul_lmon 3
  let B₃ : LaurentPoly2 := lmon 0 3 + 1
  let P₃ : LaurentPoly2 := lmon 0 3 + lmon 3 0 + 3 * lmon 2 0 + 3 * lmon 1 0 + 1
  let Q₃ : LaurentPoly2 :=
    lmon 0 6 + 3 * lmon 1 3 + 2 * lmon 0 3 + lmon 3 0 + 3 * lmon 2 0 + 3 * lmon 1 0 + 1
  have hB₃ : IsNonnegLaurent B₃ := (hl 0 3).add h1
  have hP₃ : IsNonnegLaurent P₃ :=
    ((((hl 0 3).add (hl 3 0)).add (hm3 2 0)).add (hm3 1 0)).add h1
  have hQ₃ : IsNonnegLaurent Q₃ :=
    ((((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)).add (hl 3 0)).add (hm3 2 0)).add
      (hm3 1 0)).add h1
  have hB0 : (0, 0) ∈ B₃.coeff.support := mem_support_poly_zero (hl 0 3)
  have hB3 : (0, 3) ∈ B₃.coeff.support := mem_support_poly_lmon h1
  have hP30 : (3, 0) ∈ P₃.coeff.support :=
    ((((hl 0 3).add (hl 3 0)).add (hm3 2 0)).add (hm3 1 0)).mem_support_add_left h1
      (((hl 0 3).add (hl 3 0)).add (hm3 2 0) |>.mem_support_add_left (hm3 1 0)
        ((hl 0 3).add (hl 3 0) |>.mem_support_add_left (hm3 2 0)
          ((hl 0 3).mem_support_add_right (hl 3 0) (mem_support_lmon.mpr rfl))))
  have hQ06 : (0, 6) ∈ Q₃.coeff.support :=
    ((((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)).add (hl 3 0)).add (hm3 2 0)).add
      (hm3 1 0)).mem_support_add_left h1
      (((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)).add (hl 3 0)).add (hm3 2 0)
        |>.mem_support_add_left (hm3 1 0)
        (((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)).add (hl 3 0))
          |>.mem_support_add_left (hm3 2 0)
          ((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)) |>.mem_support_add_left (hl 3 0)
            (((hl 0 6).add (hm3 1 3)) |>.mem_support_add_left (hm2 0 3)
              (mem_support_poly_lmon (hm3 1 3))))))
  have hQ30 : (3, 0) ∈ Q₃.coeff.support :=
    ((((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)).add (hl 3 0)).add (hm3 2 0)).add
      (hm3 1 0)).mem_support_add_left h1
      (((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)).add (hl 3 0)).add (hm3 2 0)
        |>.mem_support_add_left (hm3 1 0)
        (((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)).add (hl 3 0))
          |>.mem_support_add_left (hm3 2 0)
          ((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)).mem_support_add_right (hl 3 0)
            (mem_support_lmon.mpr rfl))))
  let g : Fin 8 → LaurentPoly2 := fun i ↦ (g2LaurentClusters (g2ClusterSeq i)).1
  have hg0 : g ⟨0, by decide⟩ = lmon 1 0 := by simp [g]
  have hg1 : g ⟨1, by decide⟩ = lmon (-1) 0 * B₃ := by simp [g, B₃]
  have hg2 : g ⟨2, by decide⟩ = lmon 1 0 := by simp [g]
  have hg3 : g ⟨3, by decide⟩ = lmon (-1) 0 * B₃ := by simp [g, B₃]
  have hg4 : g ⟨4, by decide⟩ = lmon (-1) (-3) * P₃ := by simp [g, P₃]
  have hg5 : g ⟨5, by decide⟩ = lmon (-1) (-3) * P₃ := by simp [g, P₃]
  have hg6 : g ⟨6, by decide⟩ = lmon (-2) (-3) * Q₃ := by simp [g, Q₃]
  have hg7 : g ⟨7, by decide⟩ = lmon (-2) (-3) * Q₃ := by simp [g, Q₃]
  have hp2 : (∏ j : Fin 2, g (Fin.castLE (by decide) j)) = lmon 0 0 * B₃ := by
    rw [prefix_prod_two g, hg0, hg1, ← mul_assoc, lmon_mul]; norm_num
  have hp3 : (∏ j : Fin 3, g (Fin.castLE (by decide) j)) = lmon 1 0 * B₃ := by
    rw [prefix_prod_castSucc g 2, hp2, hg2, lmon_mul_step_unit]; norm_num
  have hp4 : (∏ j : Fin 4, g (Fin.castLE (by decide) j)) = lmon 0 0 * (B₃ * B₃) := by
    rw [prefix_prod_castSucc g 3, hp3, hg3, lmon_mul_step]; norm_num
  have hp5 : (∏ j : Fin 5, g (Fin.castLE (by decide) j)) =
      lmon (-1) (-3) * (B₃ * B₃ * P₃) := by
    rw [prefix_prod_castSucc g 4, hp4, hg4, lmon_mul_step]; norm_num
  have hp6 : (∏ j : Fin 6, g (Fin.castLE (by decide) j)) =
      lmon (-2) (-6) * (B₃ * B₃ * P₃ * P₃) := by
    rw [prefix_prod_castSucc g 5, hp5, hg5, lmon_mul_step]; norm_num
  have hp7 : (∏ j : Fin 7, g (Fin.castLE (by decide) j)) =
      lmon (-4) (-9) * (B₃ * B₃ * P₃ * P₃ * Q₃) := by
    rw [prefix_prod_castSucc g 6, hp6, hg6, lmon_mul_step]; norm_num
  have hp8 : (∏ j : Fin 8, g (Fin.castLE (by decide) j)) =
      lmon (-6) (-12) * (B₃ * B₃ * P₃ * P₃ * Q₃ * Q₃) := by
    rw [prefix_prod_castSucc g 7, hp7, hg7, lmon_mul_step]; norm_num
  interval_cases k
  · rw [hp2]; exact isReductive_lmon_mul hB₃ hB3 (by decide) (by decide) (by decide)
  · rw [hp3]; exact isReductive_lmon_mul hB₃ hB0 (by decide) (by decide) (by decide)
  · rw [hp4]
    exact isReductive_lmon_mul (hB₃.mul hB₃) (hB₃.mem_support_mul hB₃ hB3 hB3)
      (by decide) (by decide) (by decide)
  · rw [hp5]
    exact isReductive_lmon_mul ((hB₃.mul hB₃).mul hP₃)
      ((hB₃.mul hB₃).mem_support_mul hP₃ (hB₃.mem_support_mul hB₃ hB3 hB3) hP30)
      (by decide) (by decide) (by decide)
  · rw [hp6]
    exact isReductive_lmon_mul (((hB₃.mul hB₃).mul hP₃).mul hP₃)
      (((hB₃.mul hB₃).mul hP₃).mem_support_mul hP₃
        ((hB₃.mul hB₃).mem_support_mul hP₃ (hB₃.mem_support_mul hB₃ hB3 hB3) hP30) hP30)
      (by decide) (by decide) (by decide)
  · rw [hp7]
    exact isReductive_lmon_mul ((((hB₃.mul hB₃).mul hP₃).mul hP₃).mul hQ₃)
      ((((hB₃.mul hB₃).mul hP₃).mul hP₃).mem_support_mul hQ₃
        (((hB₃.mul hB₃).mul hP₃).mem_support_mul hP₃
          ((hB₃.mul hB₃).mem_support_mul hP₃ (hB₃.mem_support_mul hB₃ hB3 hB3) hP30) hP30) hQ06)
      (by decide) (by decide) (by decide)
  · rw [hp8]
    exact isReductive_lmon_mul (((((hB₃.mul hB₃).mul hP₃).mul hP₃).mul hQ₃).mul hQ₃)
      (((((hB₃.mul hB₃).mul hP₃).mul hP₃).mul hQ₃).mem_support_mul hQ₃
        ((((hB₃.mul hB₃).mul hP₃).mul hP₃).mem_support_mul hQ₃
          (((hB₃.mul hB₃).mul hP₃).mem_support_mul hP₃
            ((hB₃.mul hB₃).mem_support_mul hP₃ (hB₃.mem_support_mul hB₃ hB3 hB3) hP30) hP30)
          hQ06)
        hQ30)
      (by decide) (by decide) (by decide)

/-- **Step 2 (`G₂`, second coordinate)**: every prefix product of length `2 ≤ k ≤ 8` along
`g2ClusterSeq` is reductive. -/
theorem g2Cluster_prefix_snd_isReductiveLaurent (k : ℕ) (hk2 : 2 ≤ k) (hk8 : k ≤ 8) :
    IsReductiveLaurent
      (∏ j : Fin k, (g2LaurentClusters (g2ClusterSeq (Fin.castLE hk8 j))).2) := by
  have h1 := isNonnegLaurent_one
  have hl := isNonnegLaurent_lmon
  have hm2 := isNonnegLaurent_natCast_mul_lmon 2
  let A : LaurentPoly2 := lmon 1 0 + 1
  let M₃ : LaurentPoly2 := lmon 0 3 + lmon 1 0 + 1
  let N₃ : LaurentPoly2 := lmon 0 3 + lmon 2 0 + 2 * lmon 1 0 + 1
  have hA : IsNonnegLaurent A := (hl 1 0).add h1
  have hM₃ : IsNonnegLaurent M₃ := ((hl 0 3).add (hl 1 0)).add h1
  have hN₃ : IsNonnegLaurent N₃ := (((hl 0 3).add (hl 2 0)).add (hm2 1 0)).add h1
  have hA0 : (0, 0) ∈ A.coeff.support := mem_support_poly_zero (hl 1 0)
  have hA1 : (1, 0) ∈ A.coeff.support := mem_support_poly_lmon h1
  have hM03 : (0, 3) ∈ M₃.coeff.support :=
    ((hl 0 3).add (hl 1 0)).mem_support_add_left h1 (mem_support_poly_lmon (hl 1 0))
  have hM10 : (1, 0) ∈ M₃.coeff.support :=
    ((hl 0 3).add (hl 1 0)).mem_support_add_left h1
      ((hl 0 3).mem_support_add_right (hl 1 0) (mem_support_lmon.mpr rfl))
  have hN03 : (0, 3) ∈ N₃.coeff.support :=
    (((hl 0 3).add (hl 2 0)).add (hm2 1 0)).mem_support_add_left h1
      (((hl 0 3).add (hl 2 0)).mem_support_add_left (hm2 1 0) (mem_support_poly_lmon (hl 2 0)))
  have hN20 : (2, 0) ∈ N₃.coeff.support :=
    (((hl 0 3).add (hl 2 0)).add (hm2 1 0)).mem_support_add_left h1
      (((hl 0 3).add (hl 2 0)).mem_support_add_left (hm2 1 0)
        ((hl 0 3).mem_support_add_right (hl 2 0) (mem_support_lmon.mpr rfl)))
  let g : Fin 8 → LaurentPoly2 := fun i ↦ (g2LaurentClusters (g2ClusterSeq i)).2
  have hg0 : g ⟨0, by decide⟩ = lmon 0 1 := by simp [g]
  have hg1 : g ⟨1, by decide⟩ = lmon 0 1 := by simp [g]
  have hg2 : g ⟨2, by decide⟩ = lmon 0 (-1) * A := by simp [g, A]
  have hg3 : g ⟨3, by decide⟩ = lmon (-1) (-1) * M₃ := by simp [g, M₃]
  have hg4 : g ⟨4, by decide⟩ = lmon 0 (-1) * A := by simp [g, A]
  have hg5 : g ⟨5, by decide⟩ = lmon (-1) (-2) * N₃ := by simp [g, N₃]
  have hg6 : g ⟨6, by decide⟩ = lmon (-1) (-2) * N₃ := by simp [g, N₃]
  have hg7 : g ⟨7, by decide⟩ = lmon (-1) (-1) * M₃ := by simp [g, M₃]
  have hp2 : (∏ j : Fin 2, g (Fin.castLE (by decide) j)) = lmon 0 2 * 1 := by
    rw [prefix_prod_two g, hg0, hg1, lmon_mul, mul_one]; norm_num
  have hp3 : (∏ j : Fin 3, g (Fin.castLE (by decide) j)) = lmon 0 1 * A := by
    rw [prefix_prod_castSucc g 2, hp2, hg2, lmon_mul_step, one_mul]; norm_num
  have hp4 : (∏ j : Fin 4, g (Fin.castLE (by decide) j)) = lmon (-1) 0 * (A * M₃) := by
    rw [prefix_prod_castSucc g 3, hp3, hg3, lmon_mul_step]; norm_num
  have hp5 : (∏ j : Fin 5, g (Fin.castLE (by decide) j)) = lmon (-1) (-1) * (A * M₃ * A) := by
    rw [prefix_prod_castSucc g 4, hp4, hg4, lmon_mul_step]; norm_num
  have hp6 : (∏ j : Fin 6, g (Fin.castLE (by decide) j)) =
      lmon (-2) (-3) * (A * M₃ * A * N₃) := by
    rw [prefix_prod_castSucc g 5, hp5, hg5, lmon_mul_step]; norm_num
  have hp7 : (∏ j : Fin 7, g (Fin.castLE (by decide) j)) =
      lmon (-3) (-5) * (A * M₃ * A * N₃ * N₃) := by
    rw [prefix_prod_castSucc g 6, hp6, hg6, lmon_mul_step]; norm_num
  have hp8 : (∏ j : Fin 8, g (Fin.castLE (by decide) j)) =
      lmon (-4) (-6) * (A * M₃ * A * N₃ * N₃ * M₃) := by
    rw [prefix_prod_castSucc g 7, hp7, hg7, lmon_mul_step]; norm_num
  interval_cases k
  · rw [hp2, mul_one]
    exact (isReductiveLaurent_iff _).mpr ⟨hl 0 2, (0, 2), mem_support_lmon.mpr rfl, by decide⟩
  · rw [hp3]; exact isReductive_lmon_mul hA hA0 (by decide) (by decide) (by decide)
  · rw [hp4]
    exact isReductive_lmon_mul (hA.mul hM₃) (hA.mem_support_mul hM₃ hA1 hM10)
      (by decide) (by decide) (by decide)
  · rw [hp5]
    exact isReductive_lmon_mul ((hA.mul hM₃).mul hA)
      ((hA.mul hM₃).mem_support_mul hA (hA.mem_support_mul hM₃ hA1 hM03) hA1)
      (by decide) (by decide) (by decide)
  · rw [hp6]
    exact isReductive_lmon_mul (((hA.mul hM₃).mul hA).mul hN₃)
      (((hA.mul hM₃).mul hA).mem_support_mul hN₃
        ((hA.mul hM₃).mem_support_mul hA (hA.mem_support_mul hM₃ hA1 hM03) hA1) hN20)
      (by decide) (by decide) (by decide)
  · rw [hp7]
    exact isReductive_lmon_mul ((((hA.mul hM₃).mul hA).mul hN₃).mul hN₃)
      ((((hA.mul hM₃).mul hA).mul hN₃).mem_support_mul hN₃
        (((hA.mul hM₃).mul hA).mem_support_mul hN₃
          ((hA.mul hM₃).mem_support_mul hA (hA.mem_support_mul hM₃ hA1 hM03) hA1) hN20) hN03)
      (by decide) (by decide) (by decide)
  · rw [hp8]
    exact isReductive_lmon_mul (((((hA.mul hM₃).mul hA).mul hN₃).mul hN₃).mul hM₃)
      (((((hA.mul hM₃).mul hA).mul hN₃).mul hN₃).mem_support_mul hM₃
        ((((hA.mul hM₃).mul hA).mul hN₃).mem_support_mul hN₃
          (((hA.mul hM₃).mul hA).mem_support_mul hN₃
            ((hA.mul hM₃).mem_support_mul hA (hA.mem_support_mul hM₃ hA1 hM03) hA1) hN20) hN20)
        hM03)
      (by decide) (by decide) (by decide)

/-- General Step 2 prefix reductivity theorem: given a Laurent cluster table and permutation
sequence whose coordinate prefix products of length `2 ≤ k ≤ m` are reductive, every prefix
product `∏_{j < k} F(c_{seq j})` for a non-constant non-negative polynomial `F ∈ ℚ_{≥ 0}[X₁, X₂]`
is reductive for all `1 ≤ k ≤ m`. -/
theorem prefix_eval2Laurent_isReductiveLaurent_of_prefixes {m : ℕ}
    (table : Fin m → LaurentPoly2 × LaurentPoly2) (seq : Fin m → Fin m)
    (htab : ∀ i : Fin m, IsNonnegLaurent (table i).1 ∧ IsNonnegLaurent (table i).2)
    (hm0 : 0 < m) (hseq0 : seq ⟨0, hm0⟩ = ⟨0, hm0⟩) (htab0 : table ⟨0, hm0⟩ = (lx, ly))
    (hpf1 : ∀ k (_hk2 : 2 ≤ k) (hkm : k ≤ m),
      IsReductiveLaurent (∏ j : Fin k, (table (seq (Fin.castLE hkm j))).1))
    (hpf2 : ∀ k (_hk2 : 2 ≤ k) (hkm : k ≤ m),
      IsReductiveLaurent (∏ j : Fin k, (table (seq (Fin.castLE hkm j))).2))
    {F : MvPolynomial (Fin 2) ℚ} (hfnn : ∀ s, 0 ≤ F.coeff s)
    (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    IsReductiveLaurent (∏ j : Fin k, eval2Laurent F (table (seq (Fin.castLE hkm j)))) := by
  rcases eq_or_lt_of_le hk1 with rfl | hkgt
  · rw [Fin.prod_univ_one]
    have hidx : seq (Fin.castLE hkm 0) = ⟨0, hm0⟩ := hseq0
    rw [hidx, htab0, eval2Laurent_lx_ly]
    exact mvPolyToLaurent_isReductiveLaurent_of_nonconst hfnn hfnc
  · have hk2 : 2 ≤ k := hkgt
    have hs : ∃ s ∈ F.support, s ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hfnc (F.coeff 0)
      ext t
      rw [MvPolynomial.coeff_C]
      split_ifs with ht0
      · rw [← ht0]
      · by_contra hne
        exact Ne.symm ht0 (hnone t (MvPolynomial.mem_support_iff.mpr hne))
    obtain ⟨s, hs_mem, hs_ne⟩ := hs
    let c : ℚ := F.coeff s
    have hc : 0 < c := lt_of_le_of_ne (hfnn s) (MvPolynomial.mem_support_iff.mp hs_mem).symm
    let F' : MvPolynomial (Fin 2) ℚ := F - MvPolynomial.monomial s c
    have hF'nn : ∀ t, 0 ≤ F'.coeff t := by
      intro t
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial]
      split_ifs with hts
      · subst hts; simp [c]
      · simp [hfnn t]
    have hF_eq : F = MvPolynomial.monomial s c + F' := by simp [F']
    let P : Fin k → LaurentPoly2 := fun j ↦
      c • ((table (seq (Fin.castLE hkm j))).1 ^ s 0 *
        (table (seq (Fin.castLE hkm j))).2 ^ s 1)
    let Q : Fin k → LaurentPoly2 := fun j ↦
      eval2Laurent F (table (seq (Fin.castLE hkm j)))
    have hP_eval : ∀ j : Fin k,
        P j = eval2Laurent (MvPolynomial.monomial s c) (table (seq (Fin.castLE hkm j))) := by
      intro j
      rw [eval2Laurent_apply, MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset s
        (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]
      simp [P, Algebra.smul_def]
    have hQP_diff : ∀ j ∈ Finset.univ, IsNonnegLaurent (Q j - P j) := by
      intro j _
      have hdiff : Q j - P j = eval2Laurent F' (table (seq (Fin.castLE hkm j))) := by
        dsimp only [Q]
        rw [hP_eval j, eval2Laurent_apply, eval2Laurent_apply, eval2Laurent_apply,
          hF_eq, map_add, add_sub_cancel_left]
      rw [hdiff]
      exact isNonnegLaurent_eval2Laurent hF'nn
        (htab (seq (Fin.castLE hkm j))).1 (htab (seq (Fin.castLE hkm j))).2
    have hP_nn : ∀ j ∈ Finset.univ, IsNonnegLaurent (P j) := by
      intro j _
      exact ((htab _).1.pow _).mul ((htab _).2.pow _) |>.smul hc.le
    have hrem := isNonnegLaurent_prod_sub_of_le Finset.univ P Q hP_nn hQP_diff
    have hQ_eq : (∏ j : Fin k, Q j) =
        (∏ j : Fin k, P j) + (∏ j : Fin k, Q j - ∏ j : Fin k, P j) := by
      ring
    change IsReductiveLaurent (∏ j : Fin k, Q j)
    rw [hQ_eq]
    refine IsReductiveLaurent.add_nonneg ?_ hrem
    have hP_prod : (∏ j : Fin k, P j) =
        (c ^ k) • ((∏ j : Fin k, (table (seq (Fin.castLE hkm j))).1) ^ s 0 *
          (∏ j : Fin k, (table (seq (Fin.castLE hkm j))).2) ^ s 1) := by
      simp only [P, Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Finset.prod_pow, map_pow]
    rw [hP_prod]
    refine IsReductiveLaurent.smul (pow_pos hc k) ?_
    have h01 : 0 < s 0 ∨ 0 < s 1 := by
      by_contra hnone
      push Not at hnone
      apply hs_ne
      ext i; fin_cases i <;> simp <;> omega
    rcases h01 with hs0 | hs1
    · by_cases hs1' : 0 < s 1
      · exact ((hpf1 k hk2 hkm).pow _ hs0).mul ((hpf2 k hk2 hkm).pow _ hs1')
      · have hs10 : s 1 = 0 := by omega
        rw [hs10, pow_zero, mul_one]
        exact (hpf1 k hk2 hkm).pow _ hs0
    · by_cases hs0' : 0 < s 0
      · exact ((hpf1 k hk2 hkm).pow _ hs0').mul ((hpf2 k hk2 hkm).pow _ hs1)
      · have hs00 : s 0 = 0 := by omega
        rw [hs00, pow_zero, one_mul]
        exact (hpf2 k hk2 hkm).pow _ hs1

/-- **Step 2 (`A₂`, general `F`)**: prefix products of `F(c_{seq j})` are reductive for all
`1 ≤ k ≤ 10`. -/
theorem a2_prefix_eval2Laurent_isReductiveLaurent {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    (k : ℕ) (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    IsReductiveLaurent
      (∏ j : Fin k, eval2Laurent F (a2LaurentClusters (a2ClusterSeq (Fin.castLE hk10 j)))) :=
  prefix_eval2Laurent_isReductiveLaurent_of_prefixes a2LaurentClusters a2ClusterSeq
    a2LaurentClusters_isNonneg (by decide) (by simp [a2ClusterSeq_apply])
    (by simp [lx_def, ly_def])
    a2Cluster_prefix_fst_isReductiveLaurent a2Cluster_prefix_snd_isReductiveLaurent
    hfnn hfnc k hk1 hk10

/-- **Step 2 (`B₂`, general `F`)**: prefix products of `F(c_{seq j})` are reductive for all
`1 ≤ k ≤ 6`. -/
theorem b2_prefix_eval2Laurent_isReductiveLaurent {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    IsReductiveLaurent
      (∏ j : Fin k, eval2Laurent F (b2LaurentClusters (b2ClusterSeq (Fin.castLE hk6 j)))) :=
  prefix_eval2Laurent_isReductiveLaurent_of_prefixes b2LaurentClusters b2ClusterSeq
    b2LaurentClusters_isNonneg (by decide) (by simp [b2ClusterSeq_apply])
    (by simp [lx_def, ly_def])
    b2Cluster_prefix_fst_isReductiveLaurent b2Cluster_prefix_snd_isReductiveLaurent
    hfnn hfnc k hk1 hk6

/-- **Step 2 (`G₂`, general `F`)**: prefix products of `F(c_{seq j})` are reductive for all
`1 ≤ k ≤ 8`. -/
theorem g2_prefix_eval2Laurent_isReductiveLaurent {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    IsReductiveLaurent
      (∏ j : Fin k, eval2Laurent F (g2LaurentClusters (g2ClusterSeq (Fin.castLE hk8 j)))) :=
  prefix_eval2Laurent_isReductiveLaurent_of_prefixes g2LaurentClusters g2ClusterSeq
    g2LaurentClusters_isNonneg (by decide) (by simp [g2ClusterSeq_apply])
    (by simp [lx_def, ly_def])
    g2Cluster_prefix_fst_isReductiveLaurent g2Cluster_prefix_snd_isReductiveLaurent
    hfnn hfnc k hk1 hk8

end PrefixReductivity

end Papers.arxiv_2501_09435
