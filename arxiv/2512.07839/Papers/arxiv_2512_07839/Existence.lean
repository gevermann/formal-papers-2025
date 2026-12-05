module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghaura Mahabaduge, "Equilateral n-gons in
   planar integer lattices", arXiv:2512.07839v1, https://arxiv.org/abs/2512.07839v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.VectorReconstruction
public import Papers.arxiv_2512_07839.Background
public import Papers.arxiv_2512_07839.EvenPolygons

/-!
# Existence Proof via Coprimality and Vector Reconstruction

Formalization of Section 3 of Ghaura Mahabaduge,
"Equilateral n-gons in planar integer lattices" (`arXiv:2512.07839v1`, submitted 2025-11-20),
proving `\label{thm: new theorem}` under standard Lean axioms: for any integer `m > 0` with
`m ≡ 3 [ZMOD 4]`, there exists `N` (specifically, an odd `N ≥ 3`) such that for all `n ≥ N`,
`rectLattice m` contains an equilateral `n`-gon (in fact, a weakly positively convex, simple,
equilateral `n`-gon).

## Main declarations

* `natAbs_gcd_paramA₁_paramA₂`, `exists_bezout_walk_params`.
* `exists_weaklyConvex_of_walk_balance`, `exists_odd_equilateral_of_modEq_three`,
  `theorem1_existence`.

## Source correspondence

Section 3 and Theorem 1 of
`Equilateral_n-gons.tex` (`arXiv:2512.07839v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_07839

open Set
open scoped EuclideanGeometry

/-! ### Coprimality and Bézout Parameters -/

section BezoutParams

/-- For `0 < m` and `m ≡ 3 [ZMOD 4]`, `paramA₁ m` and `paramA₂ m` are coprime, since
`gcd(a₁, a₂) = gcd(a₁, a₁ - 4) = gcd(a₁, 4) = 1` with `a₁` odd. -/
theorem natAbs_gcd_paramA₁_paramA₂ {m : ℤ} (hm : 0 < m) (hmod : m ≡ 3 [ZMOD 4]) :
    Nat.gcd (paramA₁ m).natAbs (paramA₂ m).natAbs = 1 := by
  set g := Nat.gcd (paramA₁ m).natAbs (paramA₂ m).natAbs
  have ha1 : 0 < paramA₁ m := paramA₁_pos hm
  have hdvd1 : (g : ℤ) ∣ paramA₁ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdvd2 : (g : ℤ) ∣ paramA₂ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hdvd4 : g ∣ 4 := Int.ofNat_dvd.mp <| by
    simpa [paramA₂_eq_paramA₁_sub_four] using dvd_sub hdvd1 hdvd2
  have hodd : Odd g := by
    obtain ⟨k, hk⟩ := odd_paramA₁ hmod
    exact Odd.of_dvd_nat ⟨k.natAbs, by omega⟩ (Nat.gcd_dvd_left _ _)
  have hle : g ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  interval_cases g <;> first | rfl | exact absurd hodd (by decide) | exact absurd hdvd4 (by decide)

/-- For `0 < m` and `m ≡ 3 [ZMOD 4]`, there exist integers `t₁, t₂` such that
`-paramC m = 2 * (paramA₁ m * t₁ + paramA₂ m * t₂)`. -/
theorem exists_bezout_walk_params {m : ℤ} (hm : 0 < m) (hmod : m ≡ 3 [ZMOD 4]) :
    ∃ t₁ t₂ : ℤ, -paramC m = 2 * (paramA₁ m * t₁ + paramA₂ m * t₂) := by
  obtain ⟨k, hk⟩ := even_paramC hmod
  have hbez := Int.gcd_eq_gcd_ab (paramA₁ m) (paramA₂ m)
  rw [Int.gcd_eq_natAbs_gcd_natAbs, natAbs_gcd_paramA₁_paramA₂ hm hmod] at hbez
  refine ⟨-k * Int.gcdA (paramA₁ m) (paramA₂ m),
    -k * Int.gcdB (paramA₁ m) (paramA₂ m), ?_⟩
  have hk' : paramC m = 2 * k := by linarith
  calc -paramC m = 2 * (-k * (1 : ℤ)) := by rw [hk']; ring
    _ = 2 * (-k * (paramA₁ m * Int.gcdA (paramA₁ m) (paramA₂ m) +
        paramA₂ m * Int.gcdB (paramA₁ m) (paramA₂ m))) := by
      rw [← hbez]; norm_num
    _ = 2 * (paramA₁ m * (-k * Int.gcdA (paramA₁ m) (paramA₂ m)) +
        paramA₂ m * (-k * Int.gcdB (paramA₁ m) (paramA₂ m))) := by ring

end BezoutParams

/-! ### Odd-Length Reconstruction and Existence of Equilateral n-gons -/

section ExistenceProof

/-- Given `0 < m` and integers `t₁, t₂` satisfying the balance equation
`-paramC m = 2 * (paramA₁ m * t₁ + paramA₂ m * t₂)`, sorting the five-vector walk template gives a
weakly positively convex, simple, equilateral `walkLen t₁ t₂`-gon in `rectLattice m`. -/
theorem exists_weaklyConvex_of_walk_balance {m t₁ t₂ : ℤ} (hm : 0 < m)
    (hbal : -paramC m = 2 * (paramA₁ m * t₁ + paramA₂ m * t₂)) :
    3 ≤ walkLen t₁ t₂ ∧ Odd (walkLen t₁ t₂) ∧
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) (walkLen t₁ t₂),
        IsWeaklyConvexLatticeEquilateralPolygon (rectLattice m) poly := by
  have hc_pos : 0 < paramC m := paramC_pos hm
  have hb1_pos : 0 < paramB₁ m := paramB₁_pos hm
  have hb2_pos : 0 < paramB₂ m := paramB₂_pos hm
  obtain ⟨h3, hodd, hnoncol⟩ := walkVectors_noncollinear hm hc_pos.ne' hb1_pos.ne' hb2_pos.ne' hbal
  let e := walkVectors m (paramC m) (paramA₁ m) (paramB₁ m) (paramA₂ m) (paramB₂ m) t₁ t₂
  have he_mem : ∀ i, e i ∈ rectLattice m :=
    walkVectors_mem_rectLattice m (paramC m) (paramA₁ m) (paramB₁ m) (paramA₂ m) (paramB₂ m) t₁ t₂
  have hnorm_sq : ∀ i, ‖e i‖ ^ 2 = (paramC m : ℝ) ^ 2 :=
    walkVectors_norm_sq hm.le (paramC_sq_sub_paramA₁_sq m) (paramC_sq_sub_paramA₂_sq m)
  have he_ne : ∀ i, e i ≠ 0 := fun i hi ↦ by
    have hsq := hnorm_sq i; rw [hi, norm_zero, zero_pow two_ne_zero] at hsq
    exact hc_pos.ne' (by exact_mod_cast sq_eq_zero_iff.mp hsq.symm)
  have he_sum : ∑ i, e i = 0 :=
    walkVectors_sum_eq_zero (m := m) (b₁ := paramB₁ m) (b₂ := paramB₂ m) hbal
  have he_norm : ∀ i j, ‖e i‖ = ‖e j‖ := fun i j ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hnorm_sq i).trans (hnorm_sq j).symm)
  obtain ⟨_, poly, _, _, hcl, heq, hnd, hwp, hsimp⟩ :=
    Polygon.exists_polygon_of_edgeVectors_equilateral h3 e he_ne he_sum hnoncol he_norm
  have hmem_lat : ContainsPolygon (rectLattice m) poly := containsPolygon_iff.mpr fun k ↦
    ((AddSubgroup.closure_le (rectLattice m).toAddSubgroup).mpr
      (Set.range_subset_iff.mpr he_mem)) (hcl k)
  exact ⟨h3, hodd, poly, ⟨⟨⟨h3, hmem_lat, heq, hnd⟩, hsimp⟩, hwp⟩⟩

/-- For `0 < m` and `m ≡ 3 [ZMOD 4]`, there exists an odd `N ≥ 3` such that `rectLattice m`
contains a weakly positively convex, simple, equilateral `N`-gon. -/
theorem exists_odd_equilateral_of_modEq_three {m : ℤ} (hm : 0 < m) (hmod : m ≡ 3 [ZMOD 4]) :
    ∃ N : ℕ, 3 ≤ N ∧ Odd N ∧ ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) N,
      IsWeaklyConvexLatticeEquilateralPolygon (rectLattice m) poly := by
  obtain ⟨t₁, t₂, hbal⟩ := exists_bezout_walk_params hm hmod
  exact ⟨walkLen t₁ t₂, exists_weaklyConvex_of_walk_balance hm hbal⟩

/-- For every integer `m > 0` with `m ≡ 3 [ZMOD 4]`, there exists `N ≥ 3` such that for all
`n ≥ N`, `rectLattice m` contains a weakly positively convex, simple, equilateral `n`-gon. -/
theorem theorem1_existence {m : ℤ} (hm : 0 < m) (hmod : m ≡ 3 [ZMOD 4]) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsWeaklyConvexLatticeEquilateralPolygon (rectLattice m) poly := by
  obtain ⟨N, hN3, hNodd, poly₀, hpoly₀⟩ := exists_odd_equilateral_of_modEq_three hm hmod
  refine ⟨N, hN3, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with heven | hodd
  · exact ⟨evenParallelogramCCW m n, evenParallelogramCCW_isWeaklyConvex hm heven (by omega)⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = N + 2 * k := by
      obtain ⟨a, ha⟩ := hNodd
      obtain ⟨b, hb⟩ := hodd
      exact ⟨b - a, by omega⟩
    subst hk
    have hmem₀ : poly₀.vertexSet ⊆ ((rectLattice m).toAddSubgroup : Set _) :=
      hpoly₀.1.1.2.1
    obtain ⟨poly', hmem', heq', hnd', hwp', hs', _⟩ :=
      Polygon.exists_equilateral_add_two_mul_of_mem_addSubgroup (rectLattice m).toAddSubgroup
        hN3 hmem₀ hpoly₀.1.1.2.2.1 hpoly₀.1.2 k
    exact ⟨poly', ⟨⟨⟨by omega, hmem', heq', hnd'⟩, hs'⟩, hwp'⟩⟩

end ExistenceProof

end Papers.arxiv_2512_07839
