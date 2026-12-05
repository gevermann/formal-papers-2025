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

public import Mathlib.Data.Nat.MaxPrimeFac
public import Papers.arxiv_2512_07839.Background
public import Papers.arxiv_2512_07839.Construction

import PaperLib.Data.Int.SquarefreeDecomposition
import Papers.arxiv_2512_07839.Classification
import Papers.arxiv_2512_07839.EvenPolygons
import Papers.arxiv_2512_07839.Existence
import Papers.arxiv_2512_07839.Similarity

/-!
# Main Theorems and Open Problems

Consolidation of the main result and the Section 5 open problems of
Ghaura Mahabaduge, "Equilateral n-gons in planar integer lattices" (`arXiv:2512.07839v1`,
submitted 2025-11-20), together with equivalences between square-free and general `m ≡ 3 [ZMOD 4]`
formulations and concrete intended-domain witnesses for `m = 3` and `m = 11`.

## Main declarations

* `theorem_new_theorem`, `theorem_new_theorem_explicit`,
  `integralLattice_eventually_equilateral_of_modEq_three`,
  `integralLattice_equilateral_classification`.
* `three_le_maxPrimeFac_of_modEq_three`, `maxPrimeFac_three`.
* `ConvexEquilateralThresholdQuestion`, `convexEquilateralThresholdQuestion_iff`,
  `convexEquilateralThresholdQuestion_iff_unrestricted`,
  `LargestPrimeEquilateralQuestion`, `largestPrimeEquilateralQuestion_iff`,
  `largestPrimeEquilateralQuestion_iff_unrestricted`,
  `LargestPrimeConvexEquilateralQuestion`, `largestPrimeConvexEquilateralQuestion_iff`,
  `largestPrimeConvexEquilateralQuestion_iff_unrestricted`,
  `largestPrimeConvex_implies_largestPrimeEquilateral`,
  `largestPrimeConvex_implies_convexEquilateralThreshold`.
* `equilateralTriangleM3`, `equilateralTriangleM3_isConvex`,
  `explicitOddBound_three_and_eleven`.

## Source correspondence

Section 1, Section 2 (`Background`), and Section 5 (`Open Problems`)
of `Equilateral_n-gons.tex` (`arXiv:2512.07839v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_07839

open scoped EuclideanGeometry Pointwise

/-! ### Main Theorem and Lattice Classification Summary -/

section MainResults

/-- For every integer `m > 0` with `m ≡ 3 [ZMOD 4]`, there exists `N` such that for all `n ≥ N`,
`rectLattice m` contains an equilateral `n`-gon (and in fact a weakly positively convex, simple,
equilateral `n`-gon). -/
theorem theorem_new_theorem {m : ℤ} (hm : 0 < m) (hmod : m ≡ 3 [ZMOD 4]) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsLatticeEquilateralPolygon (rectLattice m) poly ∧
        IsWeaklyConvexLatticeEquilateralPolygon (rectLattice m) poly := by
  obtain ⟨N, _, hN⟩ := theorem1_existence hm hmod
  exact ⟨N, fun n hn ↦ let ⟨poly, hpoly⟩ := hN n hn; ⟨poly, hpoly.1.1, hpoly⟩⟩

/-- For every `m > 0` with `m ≡ 3 [ZMOD 4]`, `explicitOddBound m` is odd and for all
`n ≥ explicitOddBound m`, `rectLattice m` contains a weakly positively convex, simple, equilateral
`n`-gon. -/
theorem theorem_new_theorem_explicit {m : ℤ} (hm : 0 < m) (hmod : m ≡ 3 [ZMOD 4]) :
    Odd (explicitOddBound m) ∧
      ∀ n ≥ explicitOddBound m, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
        IsWeaklyConvexLatticeEquilateralPolygon (rectLattice m) poly :=
  ⟨(explicitOddBound_spec hm hmod).2.1, theorem1_explicit hm hmod⟩

/-- If `L` is a planar integral full lattice whose square-free determinant invariant satisfies
`latticeSqFreeInvariant L ≡ 3 [ZMOD 4]`, then there exists `N` such that for all `n ≥ N`, `L`
contains a weakly positively convex, simple, equilateral `n`-gon. -/
theorem integralLattice_eventually_equilateral_of_modEq_three
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : ZLattice.IsIntegral L)
    [DiscreteTopology L] [IsZLattice ℝ L] (hmod : latticeSqFreeInvariant L ≡ 3 [ZMOD 4]) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsWeaklyConvexLatticeEquilateralPolygon L poly := by
  obtain ⟨N, _, hN⟩ := theorem1_existence (latticeSqFreeInvariant_pos hL) hmod
  obtain ⟨L', hle, _, _, hsim⟩ := rectLattice_similar_sublattice_integralLattice hL
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨poly', hpoly'⟩ :=
    exists_isWeaklyConvexLatticeEquilateralPolygon_of_areSimilar hsim (hN n hn)
  exact ⟨poly', isWeaklyConvexLatticeEquilateralPolygon_mono hle hpoly'⟩

/-- Classification summary for planar integral full lattices `L`:
(1) `L` contains a strictly positively convex equilateral `n`-gon for every even `n ≥ 4`;
(2) `L` contains an equilateral `n`-gon for some odd `n ≥ 3` iff
    `latticeSqFreeInvariant L ≡ 3 [ZMOD 4]`;
(3) whenever `latticeSqFreeInvariant L ≡ 3 [ZMOD 4]`, `L` contains a weakly positively convex,
    simple, equilateral `n`-gon for all sufficiently large `n`. -/
theorem integralLattice_equilateral_classification
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : ZLattice.IsIntegral L)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    (∀ n : ℕ, Even n → 4 ≤ n →
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
        IsConvexLatticeEquilateralPolygon L poly) ∧
    ((∃ n : ℕ, 3 ≤ n ∧ Odd n ∧
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
        IsLatticeEquilateralPolygon L poly) ↔
      latticeSqFreeInvariant L ≡ 3 [ZMOD 4]) ∧
    (latticeSqFreeInvariant L ≡ 3 [ZMOD 4] →
      ∃ N : ℕ, ∀ n ≥ N, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
        IsWeaklyConvexLatticeEquilateralPolygon L poly) :=
  ⟨fun _ heven hn4 ↦ integralLattice_even_exists_convex_equilateral hL heven hn4,
    integralLattice_exists_odd_equilateral_iff_modEq_three hL,
    integralLattice_eventually_equilateral_of_modEq_three hL⟩

end MainResults

/-! ### Largest Prime Factor and Open Problems -/

section OpenProblems

/-- For every `m > 0` with `m ≡ 3 [ZMOD 4]`, `m.natAbs.maxPrimeFac` is at least `3` and odd. -/
theorem three_le_maxPrimeFac_of_modEq_three {m : ℤ} (hm : 0 < m) (hmod : m ≡ 3 [ZMOD 4]) :
    3 ≤ m.natAbs.maxPrimeFac ∧ Odd m.natAbs.maxPrimeFac := by
  have hm3 : 3 ≤ m := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
    omega
  have h1lt : 1 < m.natAbs := by omega
  have hp : m.natAbs.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt h1lt
  have hdvd : m.natAbs.maxPrimeFac ∣ m.natAbs := Nat.maxPrimeFac_dvd
  have hmodd : Odd m.natAbs := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod.symm
    exact ⟨(2 * q + 1).natAbs, by omega⟩
  have hpodd : Odd m.natAbs.maxPrimeFac := hmodd.of_dvd_nat hdvd
  have hp2 : 2 ≤ m.natAbs.maxPrimeFac := hp.two_le
  obtain ⟨r, hr⟩ := hpodd
  exact ⟨by omega, ⟨r, hr⟩⟩

/-- The largest prime factor of `3` is `3`. -/
theorem maxPrimeFac_three : (3 : ℤ).natAbs.maxPrimeFac = 3 :=
  (by decide : Nat.Prime 3).maxPrimeFac_eq_self

private lemma squarefreeCore_modEq_three {m : ℤ} (hm : 0 < m) (hmod : m ≡ 3 [ZMOD 4]) :
    0 < PaperLib.Int.squarefreeCore m ∧ Squarefree (PaperLib.Int.squarefreeCore m) ∧
      PaperLib.Int.squarefreeCore m ≡ 3 [ZMOD 4] ∧ 0 < PaperLib.Int.squareRootPart m ∧
      ((PaperLib.Int.squareRootPart m : ℝ) •
        rectLattice (PaperLib.Int.squarefreeCore m)) ≤ rectLattice m := by
  let ν := PaperLib.Int.squarefreeCore m
  let s := PaperLib.Int.squareRootPart m
  have hν_pos : 0 < ν := PaperLib.Int.squarefreeCore_pos_iff.mpr hm
  have hν_sf : Squarefree ν := PaperLib.Int.squarefree_squarefreeCore hm.ne'
  have hs_pos : 0 < s := PaperLib.Int.squareRootPart_pos hm.ne'
  have hm_eq : ν * (s : ℤ) ^ 2 = m := PaperLib.Int.squarefreeCore_mul_squareRootPart_sq m
  have hs_odd : (s : ℤ) % 2 = 1 := by
    by_contra h0
    have hs2 : (s : ℤ) % 2 = 0 := by omega
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (s : ℤ) = 2 * q := ⟨(s : ℤ) / 2, by omega⟩
    have h4 : m % 4 = 0 := by
      have : m = 4 * (ν * q ^ 2) := by rw [← hm_eq, hq]; ring
      omega
    have hm3 : m % 4 = 3 := by
      have := hmod; rw [Int.ModEq] at this; simpa using this
    omega
  have hs_sq_mod : (s : ℤ) ^ 2 % 4 = 1 := by
    have hs4 : (s : ℤ) = 4 * ((s : ℤ) / 4) + (s : ℤ) % 4 := (Int.mul_ediv_add_emod (s : ℤ) 4).symm
    have h0 : 0 ≤ (s : ℤ) % 4 := Int.emod_nonneg _ (by decide)
    have h4 : (s : ℤ) % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
    have hcases : (s : ℤ) % 4 = 1 ∨ (s : ℤ) % 4 = 3 := by omega
    rcases hcases with h | h <;> (rw [hs4, h]; ring_nf; omega)
  have hν_mod : ν ≡ 3 [ZMOD 4] := by
    have hm3 : m % 4 = 3 := by have := hmod; rw [Int.ModEq] at this; simpa using this
    have hprod : (ν * (s : ℤ) ^ 2) % 4 = 3 := by rw [hm_eq, hm3]
    rw [Int.mul_emod, hs_sq_mod, mul_one, Int.emod_emod] at hprod
    exact Int.ModEq.symm (by rw [Int.ModEq, hprod]; rfl)
  have hsub : ((s : ℝ) • rectLattice ν) ≤ rectLattice m := by
    intro w hw
    rw [Submodule.mem_smul_pointwise_iff_exists] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨p, q, hu₀, hu₁⟩ := mem_rectLattice_iff.mp hu
    refine mem_rectLattice_iff.mpr ⟨(s : ℤ) * p, q, ?_, ?_⟩
    · simp [hu₀]
    · have hsq_eq : Real.sqrt (m : ℝ) = (s : ℝ) * Real.sqrt (ν : ℝ) := by
        have hmR : (m : ℝ) = (s : ℝ) ^ 2 * (ν : ℝ) := by
          have : (m : ℝ) = (ν : ℝ) * ((s : ℤ) : ℝ) ^ 2 := by exact_mod_cast hm_eq.symm
          simpa [mul_comm] using this
        rw [hmR, Real.sqrt_mul (sq_nonneg (s : ℝ)), Real.sqrt_sq (Nat.cast_nonneg s)]
      simp [hu₁, hsq_eq]; ring
  exact ⟨hν_pos, hν_sf, hν_mod, hs_pos, hsub⟩

private lemma maxPrimeFac_squarefreeCore_le {m : ℤ} (hm : 0 < m) :
    (PaperLib.Int.squarefreeCore m).natAbs.maxPrimeFac ≤ m.natAbs.maxPrimeFac := by
  let ν := PaperLib.Int.squarefreeCore m
  let s := PaperLib.Int.squareRootPart m
  have hν_pos : 0 < ν := PaperLib.Int.squarefreeCore_pos_iff.mpr hm
  have hm_eq : ν.natAbs * s ^ 2 = m.natAbs :=
    Int.ofNat_inj.mp <| by
      push_cast
      rw [abs_of_pos hν_pos, abs_of_pos hm]
      exact PaperLib.Int.squarefreeCore_mul_squareRootPart_sq m
  by_cases h1 : ν.natAbs ≤ 1
  · have hν1 : ν.natAbs = 1 := by omega
    rw [hν1, Nat.maxPrimeFac_one]
    exact Nat.one_le_maxPrimeFac_iff.mpr (by omega)
  · have hp : ν.natAbs.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt (by omega)
    exact Nat.le_maxPrimeFac (by omega) hp (Nat.maxPrimeFac_dvd.trans ⟨s ^ 2, hm_eq.symm⟩)

/-- Open question whether for every square-free integer `m > 0` with `m ≡ 3 [ZMOD 4]`, there exists
`N` such that for all `n ≥ N`, `rectLattice m` contains a strictly positively convex equilateral
`n`-gon. -/
def ConvexEquilateralThresholdQuestion : Prop :=
  ∀ m : ℤ, 0 < m → Squarefree m → m ≡ 3 [ZMOD 4] →
    ∃ N : ℕ, ∀ n ≥ N, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
      IsConvexLatticeEquilateralPolygon (rectLattice m) poly

/-- Unfolding characterization of `ConvexEquilateralThresholdQuestion`. -/
@[simp] theorem convexEquilateralThresholdQuestion_iff :
    ConvexEquilateralThresholdQuestion ↔
      ∀ m : ℤ, 0 < m → Squarefree m → m ≡ 3 [ZMOD 4] →
        ∃ N : ℕ, ∀ n ≥ N, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
          IsConvexLatticeEquilateralPolygon (rectLattice m) poly := Iff.rfl

/-- `ConvexEquilateralThresholdQuestion` is equivalent to the same existence property over all
positive integers `m ≡ 3 [ZMOD 4]` without restricting to square-free `m`. -/
theorem convexEquilateralThresholdQuestion_iff_unrestricted :
    ConvexEquilateralThresholdQuestion ↔
      ∀ m : ℤ, 0 < m → m ≡ 3 [ZMOD 4] →
        ∃ N : ℕ, ∀ n ≥ N, ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
          IsConvexLatticeEquilateralPolygon (rectLattice m) poly := by
  refine ⟨fun h m hm hmod ↦ ?_, fun h m hm _ hmod ↦ h m hm hmod⟩
  obtain ⟨hν_pos, hν_sf, hν_mod, hs_pos, hsub⟩ := squarefreeCore_modEq_three hm hmod
  obtain ⟨N, hN⟩ := h (PaperLib.Int.squarefreeCore m) hν_pos hν_sf hν_mod
  have hsim : ZLattice.AreSimilar (rectLattice (PaperLib.Int.squarefreeCore m))
      ((PaperLib.Int.squareRootPart m : ℝ) • rectLattice (PaperLib.Int.squarefreeCore m)) :=
    (ZLattice.AreSimilar.of_smul (Nat.cast_pos.mpr hs_pos) _).symm
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨poly', hpoly'⟩ := exists_isConvexLatticeEquilateralPolygon_of_areSimilar hsim (hN n hn)
  exact ⟨poly', isConvexLatticeEquilateralPolygon_mono hsub hpoly'⟩

/-- Open question whether for every square-free integer `m > 0` with `m ≡ 3 [ZMOD 4]`,
`rectLattice m` contains an equilateral `n'`-gon where `n' = m.natAbs.maxPrimeFac` is the largest
prime factor of `m`. -/
def LargestPrimeEquilateralQuestion : Prop :=
  ∀ m : ℤ, 0 < m → Squarefree m → m ≡ 3 [ZMOD 4] →
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m.natAbs.maxPrimeFac,
      IsLatticeEquilateralPolygon (rectLattice m) poly

/-- Unfolding characterization of `LargestPrimeEquilateralQuestion`. -/
@[simp] theorem largestPrimeEquilateralQuestion_iff :
    LargestPrimeEquilateralQuestion ↔
      ∀ m : ℤ, 0 < m → Squarefree m → m ≡ 3 [ZMOD 4] →
        ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m.natAbs.maxPrimeFac,
          IsLatticeEquilateralPolygon (rectLattice m) poly := Iff.rfl

/-- `LargestPrimeEquilateralQuestion` is equivalent to the same existence property over all
positive integers `m ≡ 3 [ZMOD 4]` without restricting to square-free `m`. -/
theorem largestPrimeEquilateralQuestion_iff_unrestricted :
    LargestPrimeEquilateralQuestion ↔
      ∀ m : ℤ, 0 < m → m ≡ 3 [ZMOD 4] →
        ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m.natAbs.maxPrimeFac,
          IsLatticeEquilateralPolygon (rectLattice m) poly := by
  refine ⟨fun h m hm hmod ↦ ?_, fun h m hm _ hmod ↦ h m hm hmod⟩
  obtain ⟨hν_pos, hν_sf, hν_mod, hs_pos, hsub⟩ := squarefreeCore_modEq_three hm hmod
  obtain ⟨_, hp_odd⟩ := three_le_maxPrimeFac_of_modEq_three hν_pos hν_mod
  obtain ⟨_, hq_odd⟩ := three_le_maxPrimeFac_of_modEq_three hm hmod
  have hpq : (PaperLib.Int.squarefreeCore m).natAbs.maxPrimeFac ≤ m.natAbs.maxPrimeFac :=
    maxPrimeFac_squarefreeCore_le hm
  obtain ⟨a, ha⟩ := hp_odd; obtain ⟨b, hb⟩ := hq_odd
  obtain ⟨k, hk⟩ : ∃ k : ℕ,
      m.natAbs.maxPrimeFac = (PaperLib.Int.squarefreeCore m).natAbs.maxPrimeFac + 2 * k :=
    ⟨b - a, by omega⟩
  have hν_k : ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2))
      ((PaperLib.Int.squarefreeCore m).natAbs.maxPrimeFac + 2 * k),
      IsLatticeEquilateralPolygon (rectLattice (PaperLib.Int.squarefreeCore m)) poly := by
    clear hk hpq; induction k with
    | zero => simpa using h (PaperLib.Int.squarefreeCore m) hν_pos hν_sf hν_mod
    | succ k ih =>
      obtain ⟨polyₖ, hpolyₖ⟩ := ih
      exact lattice_exists_equilateral_add_two _ hpolyₖ
  rw [← hk] at hν_k
  have hsim : ZLattice.AreSimilar (rectLattice (PaperLib.Int.squarefreeCore m))
      ((PaperLib.Int.squareRootPart m : ℝ) • rectLattice (PaperLib.Int.squarefreeCore m)) :=
    (ZLattice.AreSimilar.of_smul (Nat.cast_pos.mpr hs_pos) _).symm
  obtain ⟨poly', hpoly'⟩ := exists_isLatticeEquilateralPolygon_of_areSimilar hsim hν_k
  exact ⟨poly', isLatticeEquilateralPolygon_mono hsub hpoly'⟩

/-- Open question whether for every square-free integer `m > 0` with `m ≡ 3 [ZMOD 4]`,
`rectLattice m` contains a strictly positively convex equilateral `n'`-gon where
`n' = m.natAbs.maxPrimeFac` is the largest prime factor of `m`. -/
def LargestPrimeConvexEquilateralQuestion : Prop :=
  ∀ m : ℤ, 0 < m → Squarefree m → m ≡ 3 [ZMOD 4] →
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m.natAbs.maxPrimeFac,
      IsConvexLatticeEquilateralPolygon (rectLattice m) poly

/-- Unfolding characterization of `LargestPrimeConvexEquilateralQuestion`. -/
@[simp] theorem largestPrimeConvexEquilateralQuestion_iff :
    LargestPrimeConvexEquilateralQuestion ↔
      ∀ m : ℤ, 0 < m → Squarefree m → m ≡ 3 [ZMOD 4] →
        ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m.natAbs.maxPrimeFac,
          IsConvexLatticeEquilateralPolygon (rectLattice m) poly := Iff.rfl

/-- `LargestPrimeConvexEquilateralQuestion` is equivalent to the same existence property over all
positive integers `m ≡ 3 [ZMOD 4]` without restricting to square-free `m`. -/
theorem largestPrimeConvexEquilateralQuestion_iff_unrestricted :
    LargestPrimeConvexEquilateralQuestion ↔
      ∀ m : ℤ, 0 < m → m ≡ 3 [ZMOD 4] →
        ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m.natAbs.maxPrimeFac,
          IsConvexLatticeEquilateralPolygon (rectLattice m) poly := by
  refine ⟨fun h m hm hmod ↦ ?_, fun h m hm _ hmod ↦ h m hm hmod⟩
  obtain ⟨hν_pos, hν_sf, hν_mod, hs_pos, hsub⟩ := squarefreeCore_modEq_three hm hmod
  obtain ⟨_, hp_odd⟩ := three_le_maxPrimeFac_of_modEq_three hν_pos hν_mod
  obtain ⟨_, hq_odd⟩ := three_le_maxPrimeFac_of_modEq_three hm hmod
  have hpq : (PaperLib.Int.squarefreeCore m).natAbs.maxPrimeFac ≤ m.natAbs.maxPrimeFac :=
    maxPrimeFac_squarefreeCore_le hm
  obtain ⟨a, ha⟩ := hp_odd; obtain ⟨b, hb⟩ := hq_odd
  obtain ⟨k, hk⟩ : ∃ k : ℕ,
      m.natAbs.maxPrimeFac = (PaperLib.Int.squarefreeCore m).natAbs.maxPrimeFac + 2 * k :=
    ⟨b - a, by omega⟩
  have hν_k : ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2))
      ((PaperLib.Int.squarefreeCore m).natAbs.maxPrimeFac + 2 * k),
      IsConvexLatticeEquilateralPolygon (rectLattice (PaperLib.Int.squarefreeCore m)) poly := by
    clear hk hpq; induction k with
    | zero => simpa using h (PaperLib.Int.squarefreeCore m) hν_pos hν_sf hν_mod
    | succ k ih =>
      obtain ⟨polyₖ, hpolyₖ⟩ := ih
      exact rectLattice_exists_convex_add_two hν_pos hpolyₖ
  rw [← hk] at hν_k
  have hsim : ZLattice.AreSimilar (rectLattice (PaperLib.Int.squarefreeCore m))
      ((PaperLib.Int.squareRootPart m : ℝ) • rectLattice (PaperLib.Int.squarefreeCore m)) :=
    (ZLattice.AreSimilar.of_smul (Nat.cast_pos.mpr hs_pos) _).symm
  obtain ⟨poly', hpoly'⟩ := exists_isConvexLatticeEquilateralPolygon_of_areSimilar hsim hν_k
  exact ⟨poly', isConvexLatticeEquilateralPolygon_mono hsub hpoly'⟩

/-- `LargestPrimeConvexEquilateralQuestion` implies `LargestPrimeEquilateralQuestion`. -/
theorem largestPrimeConvex_implies_largestPrimeEquilateral :
    LargestPrimeConvexEquilateralQuestion → LargestPrimeEquilateralQuestion :=
  fun h3 m hm hsf hmod ↦ let ⟨poly, hpoly⟩ := h3 m hm hsf hmod; ⟨poly, hpoly.1⟩

/-- `LargestPrimeConvexEquilateralQuestion` implies `ConvexEquilateralThresholdQuestion` via
Maehara's strictly convex `(n + 2)`-gon extension and the even `n ≥ 4` convex polygon family. -/
theorem largestPrimeConvex_implies_convexEquilateralThreshold :
    LargestPrimeConvexEquilateralQuestion → ConvexEquilateralThresholdQuestion := by
  intro h3 m hm hsf hmod
  obtain ⟨hp3, hpodd⟩ := three_le_maxPrimeFac_of_modEq_three hm hmod
  obtain ⟨poly₀, hpoly₀⟩ := h3 m hm hsf hmod
  refine ⟨m.natAbs.maxPrimeFac, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨r, hr⟩ := heven
    exact rectLattice_even_exists_convex_equilateral hm ⟨r, hr⟩ (by omega)
  · obtain ⟨a, ha⟩ := hpodd
    obtain ⟨b, hb⟩ := hodd
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = m.natAbs.maxPrimeFac + 2 * k := ⟨b - a, by omega⟩
    subst hk
    clear b hb
    induction k with
    | zero => simpa using ⟨poly₀, hpoly₀⟩
    | succ k ih =>
      obtain ⟨polyₖ, hpolyₖ⟩ := ih (by omega)
      exact rectLattice_exists_convex_add_two hm hpolyₖ

end OpenProblems

/-! ### Concrete Intended-Domain Witnesses (m = 3 and m = 11) -/

section ConcreteWitnesses

/-- Concrete equilateral triangle `((0, 0), (2, 0), (1, √3))` in `rectLattice 3`. -/
noncomputable def equilateralTriangleM3 : Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![!₂[0, 0], !₂[2, 0], !₂[1, Real.sqrt 3]]⟩

/-- `equilateralTriangleM3` is a strictly positively convex equilateral `3`-gon in `rectLattice 3`
of side length `2`, witnessing the `m = 3` case of `LargestPrimeConvexEquilateralQuestion`. -/
theorem equilateralTriangleM3_isConvex :
    IsConvexLatticeEquilateralPolygon (rectLattice 3) equilateralTriangleM3 ∧
      (∀ i : Fin 3, equilateralTriangleM3.edgeLength i = 2) ∧
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) (3 : ℤ).natAbs.maxPrimeFac,
        IsConvexLatticeEquilateralPolygon (rectLattice 3) poly := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmem : ContainsPolygon (rectLattice 3) equilateralTriangleM3 :=
    containsPolygon_iff.mpr fun i ↦ by
      fin_cases i
      · simpa [equilateralTriangleM3] using pair_mem_rectLattice 3 0 0
      · simpa [equilateralTriangleM3] using pair_mem_rectLattice 3 2 0
      · simpa [equilateralTriangleM3] using pair_mem_rectLattice 3 1 1
  have hlen : ∀ i : Fin 3, equilateralTriangleM3.edgeLength i = 2 := fun i ↦ by
    refine (sq_eq_sq₀ (Polygon.edgeLength_nonneg _ _) (by norm_num)).mp ?_
    rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, vsub_eq_sub,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [equilateralTriangleM3, finRotate_apply] <;> norm_num
  have heq : equilateralTriangleM3.IsEquilateral := fun i j ↦ by rw [hlen i, hlen j]
  have hconv : equilateralTriangleM3.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
    refine ⟨le_rfl, fun i k hki hkr ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    fin_cases i <;> fin_cases k <;>
      simp only [equilateralTriangleM3, finRotate_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, ne_eq, not_true_eq_false] at hki hkr ⊢ <;>
      (try contradiction) <;>
      · simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
          show (2 : Fin 3) + 1 = 0 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, PiLp.sub_apply, Fin.isValue]
        linarith
  have htri : IsConvexLatticeEquilateralPolygon (rectLattice 3) equilateralTriangleM3 :=
    ⟨⟨le_rfl, hmem, heq, hconv.isWeaklyPosConvex.hasNondegenerateEdges⟩, hconv⟩
  refine ⟨htri, hlen, ?_⟩
  rw [maxPrimeFac_three]
  exact ⟨equilateralTriangleM3, htri⟩

/-- Explicit threshold evaluation for `m = 3` (`N = 3`) and `m = 11` (`N = 123`). -/
theorem explicitOddBound_three_and_eleven :
    explicitOddBound 3 = 3 ∧ explicitOddBound 11 = 123 := by
  constructor
  · norm_num [explicitOddBound_def, explicitT₁_def, explicitT₂_def, explicitChi_def,
      explicitI_def, explicitK'_def, explicitK_def, walkLen_def]
  · norm_num [explicitOddBound_def, explicitT₁_def, explicitT₂_def, explicitChi_def,
      explicitI_def, explicitK'_def, explicitK_def, walkLen_def]

end ConcreteWitnesses

end Papers.arxiv_2512_07839
