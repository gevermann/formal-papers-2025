module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766, https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import PaperLib.Geometry.Euclidean.LipschitzPrinciple
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Homeomorph.Defs

/-!
# Lattice Point Counting in Hyperbolic Regions

This file formalizes the lattice point counting regions `R(N, R₁, R₂)` and `S(M, R)` from
Section 4 of Das–Kala–Mukhopadhyay–Ray (`arXiv:2506.23766`), proves the area formula (Lemma 4.2),
explicit boundary parametrization and variation bound (Lemma 4.3), a translation-invariant form of
the planar Lipschitz principle for `S(M, R)`, the `3`-dimensional lattice count asymptotic
(Proposition 4.4), and an elementary upper bound for integer points in general `2`-dimensional
hyperbolic ratio sectors `sGenLatticeLe M R₀ R₁` used in the carefree sieve.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2506_23766.rRegion`, `Papers.arxiv_2506_23766.rLattice`: the `3`-dimensional
  region `R(N, R₁, R₂)` and its integer lattice points `R_{ℤ³}(N, R₁, R₂)`.
* `Papers.arxiv_2506_23766.sRegion`, `Papers.arxiv_2506_23766.sRegionClosed`,
  `Papers.arxiv_2506_23766.sLattice`: the planar hyperbolic sector `S(M, R)`, its closure
  `S̄(M, R)`, and its integer lattice points `S_{ℤ²}(M, R)`.
* `Papers.arxiv_2506_23766.rLattice_ncard_eq_sum`: exact decomposition of `R_{ℤ³}(N, R₁, R₂)`
  as a sum over `b ∈ [1, ⌊R₂⌋₊]` of `S_{ℤ²}(N / b^(2/3), R₁)`.
* `Papers.arxiv_2506_23766.volume_real_sRegion`: exact planar area of `S(M, R)` (Lemma 4.2).
* `Papers.arxiv_2506_23766.sBoundaryCurve`, `Papers.arxiv_2506_23766.lipschitz_sRegion`:
  continuous boundary parametrization and variation bound for `S(M, R)` (Lemma 4.3).
* `Papers.arxiv_2506_23766.lipschitzPrinciple_translated_ncard`: translation-invariant planar
  Lipschitz principle.
* `Papers.arxiv_2506_23766.abs_sLattice_shifted_ncard_sub_le`,
  `Papers.arxiv_2506_23766.abs_sLattice_ncard_sub_le`: explicit error bounds for shifted and
  unshifted lattice counts in `S(M, R)`.
* `Papers.arxiv_2506_23766.abs_rLattice_ncard_sub_le`,
  `Papers.arxiv_2506_23766.isBigO_rLattice_ncard_sub`: explicit and `O_{R₁, R₂}(√N)` asymptotic
  bounds for `R_{ℤ³}(N, R₁, R₂)` (Proposition 4.4).
* `Papers.arxiv_2506_23766.sGenLattice`, `Papers.arxiv_2506_23766.sGenLatticeLe`,
  `Papers.arxiv_2506_23766.card_sGenLatticeLe_le`: elementary upper bound for general `2`D
  hyperbolic ratio sectors `1 ≤ x, 1 ≤ y, x * y ≤ M, R₀ ≤ x / y ≤ R₁`.

## Source correspondence

* Section 4 of `Apr_14.tex` (`arXiv:2506.23766`): equation `(4)`, Lemma 4.2, Lemma 4.3, and
  Proposition 4.4.

## Formalization Notes

* In the proof of Lemma 4.2, the intermediate simplification line omits the `- (R - 1) / 2` term
  from the lower endpoint `c = 1` before recovering the exact final expression
  `(M / 2) log R - (R - 1) / 2`.
* In the proof of Proposition 4.4, summing `√(N / b^(2/3)) = √N * b^(-1/3)` over `b ≤ ⌊R₂⌋`
  grows as `Θ(R₂^(2/3) √N)` rather than `O(R₁ √R₂ √N)` uniformly in `(R₁, R₂, N)`; the statement
  of Proposition 4.4 (`O_{R₁, R₂}(√N)` for fixed `R₁, R₂`) holds as stated and is proved here
  with an explicit universal bound valid for all `N ≥ 1, R₁ ≥ 1, R₂ ≥ 1`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2506_23766

/-! ### Regions `rRegion`, `sRegion`, `sRegionClosed` and lattice sets -/

/-- The `3`-dimensional region `R(N, R₁, R₂) ⊆ ℝ³` of triples `(a, b, c)` with `a, b, c ≥ 1`,
`a * b^(2/3) * c < N`, `c ≤ a ≤ R₁ * c`, and `b ≤ R₂`. -/
def rRegion (N R₁ R₂ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧
       p.1 * (p.2.1) ^ ((2 : ℝ) / 3) * p.2.2 < N ∧
       p.2.2 ≤ p.1 ∧ p.1 ≤ R₁ * p.2.2 ∧ p.2.1 ≤ R₂}

/-- Definitional unfolding of `rRegion`. -/
theorem rRegion_def (N R₁ R₂ : ℝ) :
    rRegion N R₁ R₂ =
      {p : ℝ × ℝ × ℝ | 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧
        p.1 * (p.2.1) ^ ((2 : ℝ) / 3) * p.2.2 < N ∧
        p.2.2 ≤ p.1 ∧ p.1 ≤ R₁ * p.2.2 ∧ p.2.1 ≤ R₂} := by rfl

/-- Membership characterization for `rRegion`. -/
@[simp]
theorem mem_rRegion_iff (N R₁ R₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    p ∈ rRegion N R₁ R₂ ↔
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧
      p.1 * (p.2.1) ^ ((2 : ℝ) / 3) * p.2.2 < N ∧
      p.2.2 ≤ p.1 ∧ p.1 ≤ R₁ * p.2.2 ∧ p.2.1 ≤ R₂ := by rfl

/-- Ratio characterization of `rRegion`: `a / c ∈ [1, R₁]`. -/
theorem mem_rRegion_iff_div (N R₁ R₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    p ∈ rRegion N R₁ R₂ ↔
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧
      p.1 * (p.2.1) ^ ((2 : ℝ) / 3) * p.2.2 < N ∧
      1 ≤ p.1 / p.2.2 ∧ p.1 / p.2.2 ≤ R₁ ∧ p.2.1 ≤ R₂ := by
  simp only [mem_rRegion_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hc : 0 < p.2.2 := by linarith
    exact ⟨h1, h2, h3, h4, (one_le_div hc).mpr h5, (div_le_iff₀ hc).mpr h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hc : 0 < p.2.2 := by linarith
    exact ⟨h1, h2, h3, h4, (one_le_div hc).mp h5, (div_le_iff₀ hc).mp h6, h7⟩

/-- Integer lattice points `R_{ℤ³}(N, R₁, R₂)` in `rRegion N R₁ R₂`. -/
def rLattice (N R₁ R₂ : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {t | ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2 : ℝ)) ∈ rRegion N R₁ R₂}

/-- Definitional unfolding of `rLattice`. -/
theorem rLattice_def (N R₁ R₂ : ℝ) :
    rLattice N R₁ R₂ =
      {t : ℤ × ℤ × ℤ | ((t.1 : ℝ), (t.2.1 : ℝ), (t.2.2 : ℝ)) ∈ rRegion N R₁ R₂} := by rfl

/-- Membership characterization for `rLattice`. -/
@[simp]
theorem mem_rLattice_iff (N R₁ R₂ : ℝ) (t : ℤ × ℤ × ℤ) :
    t ∈ rLattice N R₁ R₂ ↔
      1 ≤ (t.1 : ℝ) ∧ 1 ≤ (t.2.1 : ℝ) ∧ 1 ≤ (t.2.2 : ℝ) ∧
      (t.1 : ℝ) * (t.2.1 : ℝ) ^ ((2 : ℝ) / 3) * (t.2.2 : ℝ) < N ∧
      (t.2.2 : ℝ) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ R₁ * (t.2.2 : ℝ) ∧ (t.2.1 : ℝ) ≤ R₂ := by rfl

/-- The planar hyperbolic sector `S(M, R) ⊆ ℝ²`: `1 ≤ p 0, 1 ≤ p 1, p 0 * p 1 < M`,
`p 1 ≤ p 0 ≤ R * p 1`. -/
def sRegion (M R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 1 ≤ p 0 ∧ 1 ≤ p 1 ∧ p 0 * p 1 < M ∧ p 1 ≤ p 0 ∧ p 0 ≤ R * p 1}

/-- Definitional unfolding of `sRegion`. -/
theorem sRegion_def (M R : ℝ) :
    sRegion M R =
      {p : EuclideanSpace ℝ (Fin 2) |
        1 ≤ p 0 ∧ 1 ≤ p 1 ∧ p 0 * p 1 < M ∧ p 1 ≤ p 0 ∧ p 0 ≤ R * p 1} := by rfl

/-- Membership characterization for `sRegion`. -/
@[simp]
theorem mem_sRegion_iff (M R : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sRegion M R ↔
      1 ≤ p 0 ∧ 1 ≤ p 1 ∧ p 0 * p 1 < M ∧ p 1 ≤ p 0 ∧ p 0 ≤ R * p 1 := by rfl

/-- Ratio characterization of `sRegion`: `p 0 / p 1 ∈ [1, R]`. -/
theorem mem_sRegion_iff_div (M R : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sRegion M R ↔
      1 ≤ p 0 ∧ 1 ≤ p 1 ∧ p 0 * p 1 < M ∧ 1 ≤ p 0 / p 1 ∧ p 0 / p 1 ≤ R := by
  simp only [mem_sRegion_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hc : 0 < p 1 := by linarith
    exact ⟨h1, h2, h3, (one_le_div hc).mpr h4, (div_le_iff₀ hc).mpr h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hc : 0 < p 1 := by linarith
    exact ⟨h1, h2, h3, (one_le_div hc).mp h4, (div_le_iff₀ hc).mp h5⟩

/-- The closed planar hyperbolic sector `S̄(M, R) ⊆ ℝ²` with `p 0 * p 1 ≤ M`. -/
def sRegionClosed (M R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 1 ≤ p 0 ∧ 1 ≤ p 1 ∧ p 0 * p 1 ≤ M ∧ p 1 ≤ p 0 ∧ p 0 ≤ R * p 1}

/-- Definitional unfolding of `sRegionClosed`. -/
theorem sRegionClosed_def (M R : ℝ) :
    sRegionClosed M R =
      {p : EuclideanSpace ℝ (Fin 2) |
        1 ≤ p 0 ∧ 1 ≤ p 1 ∧ p 0 * p 1 ≤ M ∧ p 1 ≤ p 0 ∧ p 0 ≤ R * p 1} := by rfl

/-- Membership characterization for `sRegionClosed`. -/
@[simp]
theorem mem_sRegionClosed_iff (M R : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sRegionClosed M R ↔
      1 ≤ p 0 ∧ 1 ≤ p 1 ∧ p 0 * p 1 ≤ M ∧ p 1 ≤ p 0 ∧ p 0 ≤ R * p 1 := by rfl

/-- Integer lattice points `S_{ℤ²}(M, R)` in `sRegion M R`. -/
def sLattice (M R : ℝ) : Set (ℤ × ℤ) :=
  {p | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ sRegion M R}

/-- Definitional unfolding of `sLattice`. -/
theorem sLattice_def (M R : ℝ) :
    sLattice M R = {p : ℤ × ℤ | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] ∈ sRegion M R} := by rfl

/-- Membership characterization for `sLattice`. -/
@[simp]
theorem mem_sLattice_iff (M R : ℝ) (p : ℤ × ℤ) :
    p ∈ sLattice M R ↔
      1 ≤ (p.1 : ℝ) ∧ 1 ≤ (p.2 : ℝ) ∧ (p.1 : ℝ) * (p.2 : ℝ) < M ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ R * (p.2 : ℝ) := by
  simp [sLattice_def, mem_sRegion_iff]

/-- Every `sLattice M R` is finite. -/
theorem finite_sLattice (M R : ℝ) : (sLattice M R).Finite := by
  refine ((Finset.Icc (1 : ℤ) ⌈M⌉) ×ˢ (Finset.Icc (1 : ℤ) ⌈M⌉)).finite_toSet.subset ?_
  rintro ⟨a, c⟩ hp
  simp only [mem_sLattice_iff] at hp
  rcases hp with ⟨h1, h2, h3, _, _⟩
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨⟨by exact_mod_cast h1, Int.le_ceil_iff.mpr (by nlinarith)⟩,
    ⟨by exact_mod_cast h2, Int.le_ceil_iff.mpr (by nlinarith)⟩⟩

private lemma ncard_biUnion_finset {α β : Type*} (s : Finset α) (f : α → Set β)
    (hdisj : (s : Set α).PairwiseDisjoint f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    have hEq : (⋃ x ∈ insert a t, f x) = f a ∪ ⋃ x ∈ t, f x := by
      ext y; simp
    have hdisj' : Disjoint (f a) (⋃ x ∈ t, f x) := by
      rw [Set.disjoint_iUnion_right]; intro x
      rw [Set.disjoint_iUnion_right]; intro hxt
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxt)) (fun h ↦ hat (h ▸ hxt))
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a t)
    have hft : (⋃ x ∈ t, f x).Finite :=
      t.finite_toSet.biUnion fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx)
    rw [hEq, Set.ncard_union_eq hdisj' hfa hft]
    congr 1
    exact ih (hdisj.subset (by simp)) (fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx))

/-- Exact disjoint decomposition of `R_{ℤ³}(N, R₁, R₂)` over `b ∈ [1, ⌊R₂⌋₊]`. -/
theorem rLattice_ncard_eq_sum (N R₁ R₂ : ℝ) :
    (rLattice N R₁ R₂).ncard =
      ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊,
        (sLattice (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁).ncard := by
  let f : ℕ → ℤ × ℤ → ℤ × ℤ × ℤ := fun b p ↦ (p.1, (b : ℤ), p.2)
  have hf_inj : ∀ b : ℕ, Function.Injective (f b) := by
    intro b p q h; simp only [f, Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2
  have heq : rLattice N R₁ R₂ =
      ⋃ b ∈ Finset.Icc 1 ⌊R₂⌋₊, f b '' sLattice (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁ := by
    ext ⟨a, b, c⟩
    simp only [mem_rLattice_iff, Set.mem_iUnion, Finset.mem_Icc, Set.mem_image,
      mem_sLattice_iff, Prod.exists, f, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hb1, hc, hprod, hca, haR, hbR⟩
      have hb_pos : (1 : ℤ) ≤ b := by exact_mod_cast hb1
      have hcast : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      have hb0 : 0 < (b : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
      refine ⟨b.toNat, ⟨by omega, Nat.le_floor (by linarith)⟩, a, c,
        ⟨ha, hc, ?_, hca, haR⟩, rfl, Int.toNat_of_nonneg (by omega), rfl⟩
      rw [hcast, lt_div_iff₀ hb0]; linarith
    · rintro ⟨k, ⟨hk1, hkR⟩, a', c', ⟨ha', hc', hprod, hca, haR⟩, rfl, rfl, rfl⟩
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hR2_nn : 0 ≤ R₂ := by
        by_contra hlt; push Not at hlt
        have hfl : ⌊R₂⌋₊ = 0 := Nat.floor_of_nonpos hlt.le; omega
      have hkR' : (k : ℝ) ≤ R₂ := (Nat.le_floor_iff hR2_nn).mp hkR
      have hk_pos : 0 < (k : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
      rw [lt_div_iff₀ hk_pos] at hprod
      refine ⟨ha', by exact_mod_cast hk1, hc', ?_, hca, haR, by exact_mod_cast hkR'⟩
      have hcast : (((k : ℤ) : ℝ)) = (k : ℝ) := by simp
      rw [hcast]; linarith
  rw [heq]
  have hdisj : (Finset.Icc 1 ⌊R₂⌋₊ : Set ℕ).PairwiseDisjoint
      (fun b ↦ f b '' sLattice (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁) := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro t ⟨p₁, _, rfl⟩ ⟨p₂, _, hp₂⟩
    simp only [f, Prod.mk.injEq] at hp₂
    exact hne (Int.ofNat.inj hp₂.2.1.symm)
  rw [ncard_biUnion_finset _ _ hdisj (fun b _ ↦ (finite_sLattice _ _).image _)]
  exact Finset.sum_congr rfl fun b _ ↦ Set.ncard_image_of_injective _ (hf_inj b)

/-- Every `rLattice N R₁ R₂` is finite. -/
theorem finite_rLattice (N R₁ R₂ : ℝ) : (rLattice N R₁ R₂).Finite := by
  let B : Finset ((ℤ × ℤ) × ℤ) :=
    ((Finset.Icc (1 : ℤ) ⌈N⌉) ×ˢ (Finset.Icc (1 : ℤ) ⌈R₂⌉)) ×ˢ (Finset.Icc (1 : ℤ) ⌈N⌉)
  refine (B.finite_toSet.image fun x ↦ (x.1.1, x.1.2, x.2)).subset ?_
  rintro ⟨a, b, c⟩ h
  simp only [mem_rLattice_iff] at h
  rcases h with ⟨ha, hb, hc, hprod, _, _, hbR⟩
  have hbp : (1 : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hb (by norm_num)
  have hbc : (1 : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 3) * (c : ℝ) := by nlinarith
  have hab : (1 : ℝ) ≤ (a : ℝ) * (b : ℝ) ^ ((2 : ℝ) / 3) := by nlinarith
  refine ⟨((a, b), c), ?_, rfl⟩
  rw [Finset.mem_coe]
  simp only [B, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨by exact_mod_cast ha, Int.le_ceil_iff.mpr (by nlinarith)⟩,
    ⟨by exact_mod_cast hb, Int.le_ceil_iff.mpr (by linarith)⟩⟩,
    ⟨by exact_mod_cast hc, Int.le_ceil_iff.mpr (by nlinarith)⟩⟩

/-! ### Measurability, boundedness, and measure equality for `sRegion` -/

private lemma continuous_coord0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
  (EuclideanSpace.proj (0 : Fin 2)).continuous

private lemma continuous_coord1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
  (EuclideanSpace.proj (1 : Fin 2)).continuous

/-- `sRegion M R` is Borel measurable. -/
theorem measurableSet_sRegion (M R : ℝ) : MeasurableSet (sRegion M R) := by
  have heq : sRegion M R =
      {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 0} ∩
      {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 1} ∩
      {p : EuclideanSpace ℝ (Fin 2) | p 0 * p 1 < M} ∩
      {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ p 0} ∩
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ R * p 1} := by
    ext p; simp [mem_sRegion_iff, and_assoc]
  rw [heq]
  exact ((((isClosed_le continuous_const continuous_coord0).measurableSet.inter
    (isClosed_le continuous_const continuous_coord1).measurableSet).inter
    (isOpen_lt (continuous_coord0.mul continuous_coord1) continuous_const).measurableSet).inter
    (isClosed_le continuous_coord1 continuous_coord0).measurableSet).inter
    (isClosed_le continuous_coord0 (continuous_const.mul continuous_coord1)).measurableSet

/-- `sRegionClosed M R` is closed in `ℝ²`. -/
theorem isClosed_sRegionClosed (M R : ℝ) : IsClosed (sRegionClosed M R) := by
  have heq : sRegionClosed M R =
      {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 0} ∩
      {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 1} ∩
      {p : EuclideanSpace ℝ (Fin 2) | p 0 * p 1 ≤ M} ∩
      {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ p 0} ∩
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ R * p 1} := by
    ext p; simp [mem_sRegionClosed_iff, and_assoc]
  rw [heq]
  exact ((((isClosed_le continuous_const continuous_coord0).inter
    (isClosed_le continuous_const continuous_coord1)).inter
    (isClosed_le (continuous_coord0.mul continuous_coord1) continuous_const)).inter
    (isClosed_le continuous_coord1 continuous_coord0)).inter
    (isClosed_le continuous_coord0 (continuous_const.mul continuous_coord1))

/-- `sRegionClosed M R` is bounded in `ℝ²`. -/
theorem isBounded_sRegionClosed (M R : ℝ) : Bornology.IsBounded (sRegionClosed M R) := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2 * max M 1, fun p hp ↦ ?_⟩
  simp only [mem_sRegionClosed_iff] at hp
  rcases hp with ⟨h0, h1, hprod, _, _⟩
  have hp0 : p 0 ≤ max M 1 := le_trans (by nlinarith) (le_max_left M 1)
  have hp1 : p 1 ≤ max M 1 := le_trans (by nlinarith) (le_max_left M 1)
  have hM : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg p, hnorm_sq]

/-- `sRegion M R` is bounded in `ℝ²`. -/
theorem isBounded_sRegion (M R : ℝ) : Bornology.IsBounded (sRegion M R) :=
  (isBounded_sRegionClosed M R).subset fun _ hp ↦
    ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2.1, hp.2.2.2.2⟩

private lemma volume_eq_prod_measure {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) :
    volume S = (volume.prod volume) {q : ℝ × ℝ | WithLp.toLp 2 ![q.1, q.2] ∈ S} := by
  have hcomp : MeasurePreserving
      ((WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ∘
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  rw [← hcomp.measure_preimage hS.nullMeasurableSet]
  congr 1

/-- The open-hyperbola region `sRegion M R` and closed region `sRegionClosed M R` have the same
planar Lebesgue measure. -/
theorem volume_sRegion_eq_sRegionClosed (M R : ℝ) :
    volume (sRegion M R) = volume (sRegionClosed M R) := by
  have hsub : sRegion M R ⊆ sRegionClosed M R := fun _ hp ↦
    ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2.1, hp.2.2.2.2⟩
  apply le_antisymm (measure_mono hsub)
  have hdiff_sub : sRegionClosed M R \ sRegion M R ⊆
      {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 1 ∧ p 0 * p 1 = M} := by
    intro p ⟨hc, ho⟩
    simp only [mem_sRegionClosed_iff, mem_sRegion_iff] at hc ho
    refine ⟨hc.2.1, le_antisymm hc.2.2.1 ?_⟩
    by_contra hlt; push Not at hlt
    exact ho ⟨hc.1, hc.2.1, hlt, hc.2.2.2.1, hc.2.2.2.2⟩
  have hhyp_meas : MeasurableSet
      {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 1 ∧ p 0 * p 1 = M} :=
    (isClosed_le continuous_const continuous_coord1).measurableSet.inter
      (isClosed_eq (continuous_coord0.mul continuous_coord1) continuous_const).measurableSet
  have hhyp_zero : volume {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 1 ∧ p 0 * p 1 = M} = 0 := by
    rw [volume_eq_prod_measure hhyp_meas]
    have hprod_meas : MeasurableSet {q : ℝ × ℝ | 1 ≤ q.2 ∧ q.1 * q.2 = M} :=
      (isClosed_le continuous_const continuous_snd).measurableSet.inter
        (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).measurableSet
    have hset : {q : ℝ × ℝ | WithLp.toLp 2 ![q.1, q.2] ∈
        {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 1 ∧ p 0 * p 1 = M}} =
        {q : ℝ × ℝ | 1 ≤ q.2 ∧ q.1 * q.2 = M} := by ext ⟨a, c⟩; simp
    rw [hset, Measure.prod_apply_symm hprod_meas]
    have hzero : ∀ y : ℝ, volume {a : ℝ | 1 ≤ y ∧ a * y = M} = 0 := by
      intro y
      by_cases hy : 1 ≤ y
      · have hy0 : y ≠ 0 := by linarith
        have hfib : {a : ℝ | 1 ≤ y ∧ a * y = M} = {M / y} := by
          ext a; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hy, true_and]
          exact ⟨fun h ↦ eq_div_of_mul_eq hy0 h, fun h ↦ by rw [h, div_mul_cancel₀ _ hy0]⟩
        rw [hfib, Real.volume_singleton]
      · have hfib : {a : ℝ | 1 ≤ y ∧ a * y = M} = ∅ := by ext a; simp [hy]
        rw [hfib, measure_empty]
    simp [hzero]
  have hdiff_zero : volume (sRegionClosed M R \ sRegion M R) = 0 :=
    measure_mono_null hdiff_sub hhyp_zero
  calc volume (sRegionClosed M R)
      ≤ volume (sRegion M R ∪ (sRegionClosed M R \ sRegion M R)) :=
        measure_mono (fun p hp ↦ by
          by_cases h : p ∈ sRegion M R
          · exact Or.inl h
          · exact Or.inr ⟨hp, h⟩)
    _ ≤ volume (sRegion M R) + volume (sRegionClosed M R \ sRegion M R) := measure_union_le _ _
    _ = volume (sRegion M R) := by rw [hdiff_zero, add_zero]

/-- Real planar Lebesgue measure equality between `sRegion M R` and `sRegionClosed M R`. -/
theorem volume_real_sRegion_eq_sRegionClosed (M R : ℝ) :
    volume.real (sRegion M R) = volume.real (sRegionClosed M R) := by
  simp [Measure.real, volume_sRegion_eq_sRegionClosed]

/-! ### Lemma 4.2: Area of `S(M, R)` -/

/-- Lemma 4.2 (`Apr_14.tex`): exact planar area of `sRegion M R` for `M ≥ 1` and `R ≥ 1`. -/
theorem volume_real_sRegion {M R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) :
    volume.real (sRegion M R) =
      if R ≤ M then (M / 2) * Real.log R - (R - 1) / 2
      else (M / 2) * Real.log M - (M - 1) / 2 := by
  rw [volume_real_sRegion_eq_sRegionClosed, Measure.real,
    volume_eq_prod_measure (isClosed_sRegionClosed M R).measurableSet]
  set E : Set (ℝ × ℝ) := {q | 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ q.1 * q.2 ≤ M ∧ q.2 ≤ q.1 ∧ q.1 ≤ R * q.2}
  have hE_eq : {q : ℝ × ℝ | WithLp.toLp 2 ![q.1, q.2] ∈ sRegionClosed M R} = E := by
    ext ⟨a, c⟩; simp [E, mem_sRegionClosed_iff]
  have hE_meas : MeasurableSet E := by
    have heq : E =
        {q : ℝ × ℝ | 1 ≤ q.1} ∩ {q : ℝ × ℝ | 1 ≤ q.2} ∩ {q : ℝ × ℝ | q.1 * q.2 ≤ M} ∩
        {q : ℝ × ℝ | q.2 ≤ q.1} ∩ {q : ℝ × ℝ | q.1 ≤ R * q.2} := by
      ext ⟨a, c⟩; simp [E, and_assoc]
    rw [heq]
    exact ((((isClosed_le continuous_const continuous_fst).measurableSet.inter
      (isClosed_le continuous_const continuous_snd).measurableSet).inter
      (isClosed_le (continuous_fst.mul continuous_snd) continuous_const).measurableSet).inter
      (isClosed_le continuous_snd continuous_fst).measurableSet).inter
      (isClosed_le continuous_fst (continuous_const.mul continuous_snd)).measurableSet
  rw [hE_eq, Measure.prod_apply_symm hE_meas]
  have hsqrtM : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  let g : ℝ → ℝ := fun c ↦ min (R * c) (M / c) - c
  have hfib : ∀ c : ℝ, volume ((fun a : ℝ ↦ (a, c)) ⁻¹' E) =
      (Set.Icc 1 (Real.sqrt M)).indicator (fun c ↦ ENNReal.ofReal (g c)) c := by
    intro c
    by_cases hc : c ∈ Set.Icc 1 (Real.sqrt M)
    · rw [Set.indicator_of_mem hc]
      have hc0 : 0 < c := by linarith [hc.1]
      have hset : (fun a : ℝ ↦ (a, c)) ⁻¹' E = Set.Icc c (min (R * c) (M / c)) := by
        ext a; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, Set.mem_Icc, le_min_iff]
        exact ⟨fun ⟨_, _, hprod, hca, haR⟩ ↦ ⟨hca, haR, (le_div_iff₀ hc0).mpr hprod⟩,
          fun ⟨hca, haR, haM⟩ ↦ ⟨le_trans hc.1 hca, hc.1, (le_div_iff₀ hc0).mp haM, hca, haR⟩⟩
      rw [hset, Real.volume_Icc]
    · rw [Set.indicator_of_notMem hc]
      have hset : (fun a : ℝ ↦ (a, c)) ⁻¹' E = ∅ := by
        ext a
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hc1, hprod, hca, _⟩
        exact hc ⟨hc1, (Real.le_sqrt (by linarith) (by linarith)).mpr (by nlinarith)⟩
      rw [hset, measure_empty]
  simp_rw [hfib]
  rw [lintegral_indicator measurableSet_Icc]
  have hg_cont : ContinuousOn g (Set.Icc 1 (Real.sqrt M)) := by
    have hdiv : ContinuousOn (fun c : ℝ ↦ M / c) (Set.Icc 1 (Real.sqrt M)) :=
      continuousOn_const.div continuousOn_id (fun c hc ↦ ne_of_gt (by linarith [hc.1]))
    have hmin : ContinuousOn (fun c : ℝ ↦ min (R * c) (M / c)) (Set.Icc 1 (Real.sqrt M)) :=
      continuous_min.comp_continuousOn ((continuousOn_const.mul continuousOn_id).prodMk hdiv)
    exact hmin.sub continuousOn_id
  have hg_nn : ∀ c ∈ Set.Icc 1 (Real.sqrt M), 0 ≤ g c := by
    intro c hc
    have hc0 : 0 < c := by linarith [hc.1]
    have hc2 : c ^ 2 ≤ M := by
      have h := mul_self_le_mul_self (by linarith [hc.1]) hc.2
      rw [Real.mul_self_sqrt (by linarith)] at h; linarith
    simp only [g, sub_nonneg, le_min_iff]
    exact ⟨by nlinarith [hc.1], (le_div_iff₀ hc0).mpr (by nlinarith)⟩
  have hofReal : ENNReal.ofReal (∫ c in Set.Icc 1 (Real.sqrt M), g c) =
      ∫⁻ c in Set.Icc 1 (Real.sqrt M), ENNReal.ofReal (g c) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hg_nn))
  rw [← hofReal, ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Icc hg_nn),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsqrtM]
  have hM_sq : (Real.sqrt M) ^ 2 = M := Real.sq_sqrt (by linarith)
  split_ifs with hRM
  · set s := Real.sqrt (M / R)
    have hR0 : 0 < R := by linarith
    have hs1 : 1 ≤ s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hR0).mpr hRM)
    have hsM : s ≤ Real.sqrt M := Real.sqrt_le_sqrt (div_le_self (by linarith) hR)
    have hs_sq : s ^ 2 = M / R := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    have hint1 : IntervalIntegrable g volume 1 s :=
      (hg_cont.mono (Set.Icc_subset_Icc_right hsM)).intervalIntegrable_of_Icc hs1
    have hint2 : IntervalIntegrable g volume s (Real.sqrt M) :=
      (hg_cont.mono (Set.Icc_subset_Icc_left hs1)).intervalIntegrable_of_Icc hsM
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hpart1 : ∫ c in (1 : ℝ)..s, g c = (R - 1) * (M / R - 1) / 2 := by
      have hcongr : ∫ c in (1 : ℝ)..s, g c = ∫ c in (1 : ℝ)..s, (R - 1) * c := by
        refine intervalIntegral.integral_congr fun c hc ↦ ?_
        rw [Set.uIcc_of_le hs1] at hc
        have hc0 : 0 < c := by linarith [hc.1]
        have hmin : R * c ≤ M / c := by
          rw [le_div_iff₀ hc0]
          have hc2 : c ^ 2 ≤ M / R := by
            have := mul_self_le_mul_self (by linarith [hc.1]) hc.2; nlinarith [hs_sq]
          have := mul_le_mul_of_nonneg_left hc2 (by linarith : (0 : ℝ) ≤ R)
          rw [mul_div_cancel₀ _ hR0.ne'] at this; linarith
        simp only [g, min_eq_left hmin]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_id, hs_sq]; ring
    have hpart2 : ∫ c in s..Real.sqrt M, g c =
        M * Real.log (Real.sqrt M / s) - (M - M / R) / 2 := by
      have hcongr : ∫ c in s..Real.sqrt M, g c = ∫ c in s..Real.sqrt M, (M * c⁻¹ - c) := by
        refine intervalIntegral.integral_congr fun c hc ↦ ?_
        rw [Set.uIcc_of_le hsM] at hc
        have hc0 : 0 < c := by linarith [hc.1]
        have hmin : M / c ≤ R * c := by
          rw [div_le_iff₀ hc0]
          have hc2 : M / R ≤ c ^ 2 := by
            have := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ s) hc.1; nlinarith [hs_sq]
          have := mul_le_mul_of_nonneg_left hc2 (by linarith : (0 : ℝ) ≤ R)
          rw [mul_div_cancel₀ _ hR0.ne'] at this; linarith
        simp only [g, min_eq_right hmin]; rw [div_eq_mul_inv]
      rw [hcongr]
      have hinv_int : IntervalIntegrable (fun c : ℝ ↦ M * c⁻¹) volume s (Real.sqrt M) :=
        (continuousOn_const.mul
          (continuousOn_inv₀.mono fun c hc ↦
            ne_of_gt (by linarith [hc.1, hs1]))).intervalIntegrable_of_Icc hsM
      have hid_int : IntervalIntegrable (fun c : ℝ ↦ c) volume s (Real.sqrt M) :=
        continuous_id.intervalIntegrable s (Real.sqrt M)
      rw [intervalIntegral.integral_sub hinv_int hid_int,
        intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by linarith),
        integral_id, hM_sq, hs_sq]
    have hratio : Real.sqrt M / s = Real.sqrt R := by
      rw [div_eq_iff (by linarith : s ≠ 0), ← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ R),
        mul_div_cancel₀ _ hR0.ne']
    rw [hpart1, hpart2, hratio, Real.log_sqrt (by linarith)]
    field_simp [hR0.ne']; ring
  · push Not at hRM
    have hcongr : ∫ c in (1 : ℝ)..Real.sqrt M, g c =
        ∫ c in (1 : ℝ)..Real.sqrt M, (M * c⁻¹ - c) := by
      refine intervalIntegral.integral_congr fun c hc ↦ ?_
      rw [Set.uIcc_of_le hsqrtM] at hc
      have hc0 : 0 < c := by linarith [hc.1]
      have hc2 : 1 ≤ c ^ 2 := by nlinarith [hc.1]
      have hmin : M / c ≤ R * c := by rw [div_le_iff₀ hc0]; nlinarith
      simp only [g, min_eq_right hmin]; rw [div_eq_mul_inv]
    rw [hcongr]
    have hinv_int : IntervalIntegrable (fun c : ℝ ↦ M * c⁻¹) volume 1 (Real.sqrt M) :=
      (continuousOn_const.mul
        (continuousOn_inv₀.mono fun c hc ↦
          ne_of_gt (by linarith [hc.1]))).intervalIntegrable_of_Icc hsqrtM
    have hid_int : IntervalIntegrable (fun c : ℝ ↦ c) volume 1 (Real.sqrt M) :=
      continuous_id.intervalIntegrable 1 (Real.sqrt M)
    rw [intervalIntegral.integral_sub hinv_int hid_int,
      intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith),
      div_one, Real.log_sqrt (by linarith), integral_id, hM_sq]
    ring

/-! ### Lemma 4.3: Boundary parametrization and variation bound for `S(M, R)` -/

/-- Total parameter length `T(M, R)` for the unified `4`-segment boundary loop `sBoundaryCurve`. -/
noncomputable def sBoundaryEnd (M R : ℝ) : ℝ :=
  (min R M - 1) + 2 * (Real.sqrt M - 1)

/-- Definitional unfolding of `sBoundaryEnd`. -/
theorem sBoundaryEnd_def (M R : ℝ) :
    sBoundaryEnd M R = (min R M - 1) + 2 * (Real.sqrt M - 1) := by rfl

/-- Unified `4`-segment continuous closed curve parametrizing the boundary of `sRegion M R` and
`sRegionClosed M R` for all `M ≥ 1` and `R ≥ 1`. -/
noncomputable def sBoundaryCurve (M R : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let r := min R M
  let s₁ := Real.sqrt (M / r)
  let s₂ := Real.sqrt M
  let t₁ := r - 1
  let t₂ := t₁ + (s₁ - 1)
  let t₃ := t₂ + (s₂ - s₁)
  if t ≤ t₁ then WithLp.toLp 2 ![1 + t, 1]
  else if t ≤ t₂ then WithLp.toLp 2 ![r * (1 + (t - t₁)), 1 + (t - t₁)]
  else if t ≤ t₃ then WithLp.toLp 2 ![M / (s₁ + (t - t₂)), s₁ + (t - t₂)]
  else WithLp.toLp 2 ![s₂ - (t - t₃), s₂ - (t - t₃)]

private lemma sBoundary_params {M R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) :
    1 ≤ min R M ∧ min R M ≤ M ∧ min R M ≤ R ∧
      1 ≤ Real.sqrt (M / min R M) ∧ Real.sqrt (M / min R M) ≤ Real.sqrt M ∧
      min R M * Real.sqrt (M / min R M) = M / Real.sqrt (M / min R M) ∧
      M / Real.sqrt M = Real.sqrt M := by
  have hr1 : 1 ≤ min R M := le_min hR hM
  have hrM : min R M ≤ M := min_le_right R M
  have hrR : min R M ≤ R := min_le_left R M
  have hr0 : 0 < min R M := by linarith
  have hs1 : 1 ≤ Real.sqrt (M / min R M) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hr0).mpr hrM)
  have hs12 : Real.sqrt (M / min R M) ≤ Real.sqrt M :=
    Real.sqrt_le_sqrt (div_le_self (by linarith) hr1)
  have hrs1 : min R M * Real.sqrt (M / min R M) = M / Real.sqrt (M / min R M) := by
    rw [eq_div_iff (by linarith), mul_assoc,
      Real.mul_self_sqrt (div_nonneg (by linarith) hr0.le), mul_div_cancel₀ _ hr0.ne']
  have hMs2 : M / Real.sqrt M = Real.sqrt M := by
    rw [div_eq_iff (by linarith), Real.mul_self_sqrt (by linarith)]
  exact ⟨hr1, hrM, hrR, hs1, hs12, hrs1, hMs2⟩

private lemma toLp_pair_eq {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![x₂, y₂] := by
  rw [hx, hy]

private lemma sBoundaryCurve_seg1 {M R t : ℝ} (ht : t ≤ min R M - 1) :
    sBoundaryCurve M R t = WithLp.toLp 2 ![1 + t, 1] := by
  simp only [sBoundaryCurve, ht, ↓reduceIte]

private lemma sBoundaryCurve_seg2 {M R t : ℝ}
    (ht1 : min R M - 1 ≤ t) (ht2 : t ≤ min R M - 1 + (Real.sqrt (M / min R M) - 1)) :
    sBoundaryCurve M R t =
      WithLp.toLp 2 ![min R M * (1 + (t - (min R M - 1))), 1 + (t - (min R M - 1))] := by
  by_cases h : t ≤ min R M - 1
  · have hteq : t = min R M - 1 := le_antisymm h ht1
    subst hteq
    rw [sBoundaryCurve_seg1 le_rfl]
    exact toLp_pair_eq (by ring) (by ring)
  · simp only [sBoundaryCurve, h, ht2, ↓reduceIte]

private lemma sBoundaryCurve_seg3 {M R t : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R)
    (ht2 : min R M - 1 + (Real.sqrt (M / min R M) - 1) ≤ t)
    (ht3 : t ≤ min R M - 1 + (Real.sqrt (M / min R M) - 1) +
      (Real.sqrt M - Real.sqrt (M / min R M))) :
    sBoundaryCurve M R t =
      WithLp.toLp 2 ![M / (Real.sqrt (M / min R M) +
          (t - (min R M - 1 + (Real.sqrt (M / min R M) - 1)))),
        Real.sqrt (M / min R M) +
          (t - (min R M - 1 + (Real.sqrt (M / min R M) - 1)))] := by
  rcases sBoundary_params hM hR with ⟨_, _, _, hs1, _, hrs1, _⟩
  by_cases h2 : t ≤ min R M - 1 + (Real.sqrt (M / min R M) - 1)
  · have hteq : t = min R M - 1 + (Real.sqrt (M / min R M) - 1) := le_antisymm h2 ht2
    subst hteq
    rw [sBoundaryCurve_seg2 (by linarith) le_rfl]
    refine toLp_pair_eq ?_ (by ring)
    have h1 : 1 + (min R M - 1 + (Real.sqrt (M / min R M) - 1) - (min R M - 1)) =
        Real.sqrt (M / min R M) := by ring
    rw [h1, sub_self, add_zero, hrs1]
  · have h1 : ¬ t ≤ min R M - 1 := fun h ↦ h2 (by linarith)
    simp only [sBoundaryCurve, h1, h2, ht3, ↓reduceIte]

private lemma sBoundaryCurve_seg4 {M R t : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R)
    (ht3 : min R M - 1 + (Real.sqrt (M / min R M) - 1) +
      (Real.sqrt M - Real.sqrt (M / min R M)) ≤ t) :
    sBoundaryCurve M R t =
      WithLp.toLp 2 ![Real.sqrt M - (t - (min R M - 1 + (Real.sqrt (M / min R M) - 1) +
          (Real.sqrt M - Real.sqrt (M / min R M)))),
        Real.sqrt M - (t - (min R M - 1 + (Real.sqrt (M / min R M) - 1) +
          (Real.sqrt M - Real.sqrt (M / min R M))))] := by
  rcases sBoundary_params hM hR with ⟨_, _, _, hs1, hs12, _, hMs2⟩
  by_cases h3 : t ≤ min R M - 1 + (Real.sqrt (M / min R M) - 1) +
      (Real.sqrt M - Real.sqrt (M / min R M))
  · have hteq : t = min R M - 1 + (Real.sqrt (M / min R M) - 1) +
        (Real.sqrt M - Real.sqrt (M / min R M)) := le_antisymm h3 ht3
    subst hteq
    rw [sBoundaryCurve_seg3 hM hR (by linarith) le_rfl]
    refine toLp_pair_eq ?_ (by ring)
    have h1 : Real.sqrt (M / min R M) + (min R M - 1 + (Real.sqrt (M / min R M) - 1) +
        (Real.sqrt M - Real.sqrt (M / min R M)) -
        (min R M - 1 + (Real.sqrt (M / min R M) - 1))) = Real.sqrt M := by ring
    rw [h1, sub_self, sub_zero, hMs2]
  · have h2 : ¬ t ≤ min R M - 1 + (Real.sqrt (M / min R M) - 1) := fun h ↦ h3 (by linarith)
    have h1 : ¬ t ≤ min R M - 1 := fun h ↦ h2 (by linarith)
    simp only [sBoundaryCurve, h1, h2, h3, ↓reduceIte]

private lemma dist_toLp_pair (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![x₂, y₂]) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma edist_toLp_pair_le {x₁ y₁ x₂ y₂ K d : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≤ (K * d) ^ 2) :
    edist (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![x₂, y₂]) ≤
      ENNReal.ofReal K * ENNReal.ofReal d := by
  rw [edist_dist, dist_toLp_pair, ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  calc Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)
      ≤ Real.sqrt ((K * d) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = K * d := Real.sqrt_sq (mul_nonneg hK hd)

private lemma eVariationOn_of_lipschitz_bound {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      edist (γ x) (γ y) ≤ ENNReal.ofReal K * edist x y) :
    eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  have hlip' : LipschitzOnWith (NNReal.mk K hK) γ (Set.Icc a b) := by
    intro x hx y hy
    simpa only [ENNReal.ofReal_eq_coe_nnreal hK] using hlip x hx y hy
  have hcomp := hlip'.comp_eVariationOn_le (g := id) (s := Set.Icc a b) (Set.mapsTo_id _)
  rw [eVariationOn_id_Icc] at hcomp
  simpa only [Function.comp_id, ENNReal.ofReal_mul hK, ENNReal.ofReal_eq_coe_nnreal hK] using hcomp

private lemma sBoundary_knots {M R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) :
    let r := min R M
    let s₁ := Real.sqrt (M / r)
    let s₂ := Real.sqrt M
    let t₁ := r - 1
    let t₂ := t₁ + (s₁ - 1)
    let t₃ := t₂ + (s₂ - s₁)
    let t₄ := t₃ + (s₂ - 1)
    0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ t₃ ≤ t₄ ∧ sBoundaryEnd M R = t₄ := by
  rcases sBoundary_params hM hR with ⟨hr1, _, _, hs1, hs12, _, _⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith, by simp only [sBoundaryEnd_def]; ring⟩

/-- `sBoundaryCurve M R` is continuous on `[0, sBoundaryEnd M R]` for all `M ≥ 1, R ≥ 1`. -/
theorem continuousOn_sBoundaryCurve {M R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) :
    ContinuousOn (sBoundaryCurve M R) (Set.Icc 0 (sBoundaryEnd M R)) := by
  rcases sBoundary_params hM hR with ⟨_, _, _, hs1, _, _, _⟩
  rcases sBoundary_knots hM hR with ⟨ht01, ht12, ht23, ht34, ht4_eq⟩
  rw [ht4_eq]
  have htoLp : Continuous fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hc1 : ContinuousOn (sBoundaryCurve M R) (Set.Icc 0 (min R M - 1)) :=
    (htoLp.comp ((continuous_const.add continuous_id).prodMk continuous_const)).continuousOn.congr
      fun t ht ↦ sBoundaryCurve_seg1 ht.2
  have hc2 : ContinuousOn (sBoundaryCurve M R)
      (Set.Icc (min R M - 1) (min R M - 1 + (Real.sqrt (M / min R M) - 1))) :=
    (htoLp.comp ((continuous_const.mul
      (continuous_const.add (continuous_id.sub continuous_const))).prodMk
      (continuous_const.add (continuous_id.sub continuous_const)))).continuousOn.congr
      fun t ht ↦ sBoundaryCurve_seg2 ht.1 ht.2
  have hc3 : ContinuousOn (sBoundaryCurve M R)
      (Set.Icc (min R M - 1 + (Real.sqrt (M / min R M) - 1))
        (min R M - 1 + (Real.sqrt (M / min R M) - 1) +
          (Real.sqrt M - Real.sqrt (M / min R M)))) := by
    have hcont3 : ContinuousOn
        (fun t : ℝ ↦ (WithLp.toLp 2 ![M / (Real.sqrt (M / min R M) +
            (t - (min R M - 1 + (Real.sqrt (M / min R M) - 1)))),
          Real.sqrt (M / min R M) +
            (t - (min R M - 1 + (Real.sqrt (M / min R M) - 1)))] :
          EuclideanSpace ℝ (Fin 2)))
        (Set.Icc (min R M - 1 + (Real.sqrt (M / min R M) - 1))
          (min R M - 1 + (Real.sqrt (M / min R M) - 1) +
            (Real.sqrt M - Real.sqrt (M / min R M)))) :=
      htoLp.comp_continuousOn <|
        (continuousOn_const.div (continuousOn_const.add (continuousOn_id.sub continuousOn_const))
          fun t ht ↦ by
            dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]
            exact ne_of_gt (by linarith [ht.1])).prodMk
          (continuousOn_const.add (continuousOn_id.sub continuousOn_const))
    exact hcont3.congr fun t ht ↦ sBoundaryCurve_seg3 hM hR ht.1 ht.2
  have hc4 : ContinuousOn (sBoundaryCurve M R)
      (Set.Icc (min R M - 1 + (Real.sqrt (M / min R M) - 1) +
          (Real.sqrt M - Real.sqrt (M / min R M)))
        (min R M - 1 + (Real.sqrt (M / min R M) - 1) +
          (Real.sqrt M - Real.sqrt (M / min R M)) + (Real.sqrt M - 1))) :=
    (htoLp.comp ((continuous_const.sub (continuous_id.sub continuous_const)).prodMk
      (continuous_const.sub (continuous_id.sub continuous_const)))).continuousOn.congr
      fun t ht ↦ sBoundaryCurve_seg4 hM hR ht.1
  have h12 : ContinuousOn (sBoundaryCurve M R)
      (Set.Icc 0 (min R M - 1 + (Real.sqrt (M / min R M) - 1))) := by
    rw [← Set.Icc_union_Icc_eq_Icc ht01 ht12]
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  have h123 : ContinuousOn (sBoundaryCurve M R)
      (Set.Icc 0 (min R M - 1 + (Real.sqrt (M / min R M) - 1) +
        (Real.sqrt M - Real.sqrt (M / min R M)))) := by
    rw [← Set.Icc_union_Icc_eq_Icc (le_trans ht01 ht12) ht23]
    exact h12.union_of_isClosed hc3 isClosed_Icc isClosed_Icc
  rw [← Set.Icc_union_Icc_eq_Icc (le_trans (le_trans ht01 ht12) ht23) ht34]
  exact h123.union_of_isClosed hc4 isClosed_Icc isClosed_Icc

private lemma boundary_subset_sBoundaryCurve {M R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ sRegionClosed M R)
    (hnint : ¬ (1 < p 0 ∧ 1 < p 1 ∧ p 0 * p 1 < M ∧ p 1 < p 0 ∧ p 0 < R * p 1)) :
    p ∈ sBoundaryCurve M R '' Set.Icc 0 (sBoundaryEnd M R) := by
  rcases sBoundary_params hM hR with ⟨hr1, hrM, hrR, hs1, hs12, _, _⟩
  rcases sBoundary_knots hM hR with ⟨_, _, _, _, ht4_eq⟩
  rw [ht4_eq]
  set r := min R M
  set s₁ := Real.sqrt (M / r)
  set s₂ := Real.sqrt M
  set t₁ := r - 1
  set t₂ := t₁ + (s₁ - 1)
  set t₃ := t₂ + (s₂ - s₁)
  rcases hp with ⟨h0, h1, hprod, hca, haR⟩
  have hcases : p 1 = 1 ∨ p 0 = p 1 ∨ p 0 = R * p 1 ∨ p 0 * p 1 = M := by
    by_contra h; push Not at h
    rcases h with ⟨h1ne, hcane, haRne, hprodne⟩
    have h1lt : 1 < p 1 := lt_of_le_of_ne h1 h1ne.symm
    exact hnint ⟨lt_of_lt_of_le h1lt hca, h1lt, lt_of_le_of_ne hprod hprodne,
      lt_of_le_of_ne hca hcane.symm, lt_of_le_of_ne haR haRne⟩
  have htoLp_eq : ∀ x y : ℝ, p 0 = x → p 1 = y → WithLp.toLp 2 ![x, y] = p := by
    intro x y hx hy; ext i; fin_cases i <;> simp [hx, hy]
  rcases hcases with h1eq | hcaeq | haReq | hprodeq
  · rw [h1eq, mul_one] at haR hprod
    have hp0_le_r : p 0 ≤ r := le_min haR hprod
    refine ⟨p 0 - 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [sBoundaryCurve_seg1 (by linarith)]
    exact htoLp_eq _ _ (by ring) h1eq
  · have hp1_le : p 1 ≤ s₂ := (Real.le_sqrt (by linarith) (by linarith)).mpr (by nlinarith)
    refine ⟨t₃ + (s₂ - p 1), ⟨by linarith, by linarith⟩, ?_⟩
    rw [sBoundaryCurve_seg4 hM hR (by linarith)]
    exact htoLp_eq _ _ (by linarith) (by ring)
  · have hRM : R ≤ M := by nlinarith
    have hr_eq : r = R := min_eq_left hRM
    have hp1_le : p 1 ≤ s₁ := by
      rw [Real.le_sqrt (by linarith) (div_nonneg (by linarith) (by linarith)),
        le_div_iff₀ (by linarith : 0 < r)]
      nlinarith
    refine ⟨t₁ + (p 1 - 1), ⟨by linarith, by linarith⟩, ?_⟩
    rw [sBoundaryCurve_seg2 (by linarith) (by linarith)]
    refine htoLp_eq _ _ ?_ (by ring)
    change p 0 = r * (1 + (t₁ + (p 1 - 1) - t₁))
    rw [hr_eq]; linarith
  · have hp0_eq : p 0 = M / p 1 := eq_div_of_mul_eq (by linarith) hprodeq
    have hp1_le : p 1 ≤ s₂ := (Real.le_sqrt (by linarith) (by linarith)).mpr (by nlinarith)
    have hp1_sq : 1 ≤ (p 1) ^ 2 := by nlinarith
    have hp1_ge : s₁ ≤ p 1 := by
      rw [Real.sqrt_le_left (by linarith), div_le_iff₀ (by linarith : 0 < r)]
      rcases min_cases R M with ⟨hr, _⟩ | ⟨hr, _⟩
      · rw [show r = R from hr]; nlinarith
      · rw [show r = M from hr]; nlinarith
    refine ⟨t₂ + (p 1 - s₁), ⟨by linarith, by linarith⟩, ?_⟩
    rw [sBoundaryCurve_seg3 hM hR (by linarith) (by linarith)]
    have heq1 : s₁ + (t₂ + (p 1 - s₁) - t₂) = p 1 := by ring
    rw [heq1]
    exact htoLp_eq _ _ hp0_eq rfl

private lemma isOpen_sRegion_openCore (M R : ℝ) :
    IsOpen ({q : EuclideanSpace ℝ (Fin 2) | 1 < q 0} ∩
      {q | 1 < q 1} ∩ {q | q 0 * q 1 < M} ∩ {q | q 1 < q 0} ∩ {q | q 0 < R * q 1}) :=
  ((((isOpen_lt continuous_const continuous_coord0).inter
    (isOpen_lt continuous_const continuous_coord1)).inter
    (isOpen_lt (continuous_coord0.mul continuous_coord1) continuous_const)).inter
    (isOpen_lt continuous_coord1 continuous_coord0)).inter
    (isOpen_lt continuous_coord0 (continuous_const.mul continuous_coord1))

/-- The frontier of `sRegion M R` is covered by `sBoundaryCurve M R` on `[0, sBoundaryEnd M R]`. -/
theorem frontier_sRegion_subset_sBoundaryCurve {M R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) :
    frontier (sRegion M R) ⊆ sBoundaryCurve M R '' Set.Icc 0 (sBoundaryEnd M R) := by
  intro p hp
  have hsub : sRegion M R ⊆ sRegionClosed M R := fun _ hq ↦
    ⟨hq.1, hq.2.1, hq.2.2.1.le, hq.2.2.2.1, hq.2.2.2.2⟩
  have hcl : p ∈ sRegionClosed M R :=
    closure_minimal hsub (isClosed_sRegionClosed M R) hp.1
  have hU_sub : ({q : EuclideanSpace ℝ (Fin 2) | 1 < q 0} ∩ {q | 1 < q 1} ∩
      {q | q 0 * q 1 < M} ∩ {q | q 1 < q 0} ∩ {q | q 0 < R * q 1}) ⊆ sRegion M R :=
    fun q hq ↦ ⟨hq.1.1.1.1.le, hq.1.1.1.2.le, hq.1.1.2, hq.1.2.le, hq.2.le⟩
  refine boundary_subset_sBoundaryCurve hM hR hcl ?_
  rintro ⟨h1, h2, h3, h4, h5⟩
  exact hp.2 (interior_maximal hU_sub (isOpen_sRegion_openCore M R) ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)

/-- The frontier of `sRegionClosed M R` is covered by `sBoundaryCurve M R`. -/
theorem frontier_sRegionClosed_subset_sBoundaryCurve {M R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) :
    frontier (sRegionClosed M R) ⊆ sBoundaryCurve M R '' Set.Icc 0 (sBoundaryEnd M R) := by
  intro p hp
  have hcl : p ∈ sRegionClosed M R := (isClosed_sRegionClosed M R).closure_eq ▸ hp.1
  have hU_sub : ({q : EuclideanSpace ℝ (Fin 2) | 1 < q 0} ∩ {q | 1 < q 1} ∩
      {q | q 0 * q 1 < M} ∩ {q | q 1 < q 0} ∩ {q | q 0 < R * q 1}) ⊆ sRegionClosed M R :=
    fun q hq ↦ ⟨hq.1.1.1.1.le, hq.1.1.1.2.le, hq.1.1.2.le, hq.1.2.le, hq.2.le⟩
  refine boundary_subset_sBoundaryCurve hM hR hcl ?_
  rintro ⟨h1, h2, h3, h4, h5⟩
  exact hp.2 (interior_maximal hU_sub (isOpen_sRegion_openCore M R) ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)

/-- Lemma 4.3 (`Apr_14.tex`): total Euclidean variation bound on `sBoundaryCurve M R`. -/
theorem eVariationOn_sBoundaryCurve_le {M R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) :
    eVariationOn (sBoundaryCurve M R) (Set.Icc 0 (sBoundaryEnd M R)) ≤
      ENNReal.ofReal ((Real.sqrt 2 + Real.sqrt (1 + R ^ 2)) * (Real.sqrt M - 1) + (R - 1)) := by
  rcases sBoundary_params hM hR with ⟨hr1, hrM, hrR, hs1, hs12, _, _⟩
  rcases sBoundary_knots hM hR with ⟨ht01, ht12, ht23, ht34, ht4_eq⟩
  rw [ht4_eq]
  set r := min R M
  set s₁ := Real.sqrt (M / r)
  set s₂ := Real.sqrt M
  set t₁ := r - 1
  set t₂ := t₁ + (s₁ - 1)
  set t₃ := t₂ + (s₂ - s₁)
  set t₄ := t₃ + (s₂ - 1)
  have hsplit : eVariationOn (sBoundaryCurve M R) (Set.Icc 0 t₄) =
      eVariationOn (sBoundaryCurve M R) (Set.Icc 0 t₁) +
      eVariationOn (sBoundaryCurve M R) (Set.Icc t₁ t₂) +
      eVariationOn (sBoundaryCurve M R) (Set.Icc t₂ t₃) +
      eVariationOn (sBoundaryCurve M R) (Set.Icc t₃ t₄) := by
    have h1 := eVariationOn.Icc_add_Icc (sBoundaryCurve M R) (s := Set.univ)
      (le_trans (le_trans ht01 ht12) ht23) ht34 (Set.mem_univ t₃)
    have h2 := eVariationOn.Icc_add_Icc (sBoundaryCurve M R) (s := Set.univ)
      (le_trans ht01 ht12) ht23 (Set.mem_univ t₂)
    have h3 := eVariationOn.Icc_add_Icc (sBoundaryCurve M R) (s := Set.univ)
      ht01 ht12 (Set.mem_univ t₁)
    simp only [Set.univ_inter] at h1 h2 h3
    rw [← h1, ← h2, ← h3]
  rw [hsplit]
  have hKr_nn : 0 ≤ Real.sqrt (1 + r ^ 2) := Real.sqrt_nonneg _
  have hKr_sq : (Real.sqrt (1 + r ^ 2)) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hK2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hK2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv1 : eVariationOn (sBoundaryCurve M R) (Set.Icc 0 t₁) ≤
      ENNReal.ofReal (1 * (t₁ - 0)) := by
    refine eVariationOn_of_lipschitz_bound zero_le_one fun x hx y hy ↦ ?_
    rw [sBoundaryCurve_seg1 hx.2, sBoundaryCurve_seg1 hy.2, edist_dist x y, Real.dist_eq]
    exact edist_toLp_pair_le zero_le_one (abs_nonneg _) (by nlinarith [sq_abs (x - y)])
  have hv2 : eVariationOn (sBoundaryCurve M R) (Set.Icc t₁ t₂) ≤
      ENNReal.ofReal (Real.sqrt (1 + r ^ 2) * (t₂ - t₁)) := by
    refine eVariationOn_of_lipschitz_bound hKr_nn fun x hx y hy ↦ ?_
    rw [sBoundaryCurve_seg2 hx.1 hx.2, sBoundaryCurve_seg2 hy.1 hy.2,
      edist_dist x y, Real.dist_eq]
    refine edist_toLp_pair_le hKr_nn (abs_nonneg _) ?_
    have hsq : (Real.sqrt (1 + r ^ 2) * |x - y|) ^ 2 = (1 + r ^ 2) * (x - y) ^ 2 := by
      rw [mul_pow, hKr_sq, sq_abs]
    rw [hsq]; ring_nf; linarith
  have hv3 : eVariationOn (sBoundaryCurve M R) (Set.Icc t₂ t₃) ≤
      ENNReal.ofReal (Real.sqrt (1 + r ^ 2) * (t₃ - t₂)) := by
    refine eVariationOn_of_lipschitz_bound hKr_nn fun x hx y hy ↦ ?_
    rw [sBoundaryCurve_seg3 hM hR hx.1 hx.2, sBoundaryCurve_seg3 hM hR hy.1 hy.2,
      edist_dist x y, Real.dist_eq]
    refine edist_toLp_pair_le hKr_nn (abs_nonneg _) ?_
    set cx := s₁ + (x - t₂)
    set cy := s₁ + (y - t₂)
    have hcx : s₁ ≤ cx := by linarith [hx.1]
    have hcy : s₁ ≤ cy := by linarith [hy.1]
    have hcx0 : 0 < cx := by linarith
    have hcy0 : 0 < cy := by linarith
    have hsub : cx - cy = x - y := by simp only [cx, cy]; ring
    have hdiff : M / cx - M / cy = -(M / (cx * cy)) * (x - y) := by
      field_simp [hcx0.ne', hcy0.ne']; nlinarith [hsub]
    have hslope_nn : 0 ≤ M / (cx * cy) := div_nonneg (by linarith) (mul_nonneg hcx0.le hcy0.le)
    have hslope_le : M / (cx * cy) ≤ r := by
      rw [div_le_iff₀ (mul_pos hcx0 hcy0)]
      have hs1_sq : s₁ * s₁ = M / r := Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))
      have hprod : s₁ * s₁ ≤ cx * cy := mul_le_mul hcx hcy (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left hprod (by linarith : (0 : ℝ) ≤ r)
      rwa [hs1_sq, mul_div_cancel₀ _ (by linarith : r ≠ 0)] at this
    have hslope_sq : (M / (cx * cy)) ^ 2 ≤ r ^ 2 := by nlinarith
    have hsq : (Real.sqrt (1 + r ^ 2) * |x - y|) ^ 2 = (1 + r ^ 2) * (x - y) ^ 2 := by
      rw [mul_pow, hKr_sq, sq_abs]
    rw [hsq, hdiff, hsub]; nlinarith [sq_nonneg (x - y)]
  have hv4 : eVariationOn (sBoundaryCurve M R) (Set.Icc t₃ t₄) ≤
      ENNReal.ofReal (Real.sqrt 2 * (t₄ - t₃)) := by
    refine eVariationOn_of_lipschitz_bound hK2_nn fun x hx y hy ↦ ?_
    rw [sBoundaryCurve_seg4 hM hR hx.1, sBoundaryCurve_seg4 hM hR hy.1,
      edist_dist x y, Real.dist_eq]
    refine edist_toLp_pair_le hK2_nn (abs_nonneg _) ?_
    have hsq : (Real.sqrt 2 * |x - y|) ^ 2 = 2 * (x - y) ^ 2 := by rw [mul_pow, hK2_sq, sq_abs]
    rw [hsq]; ring_nf; linarith
  calc eVariationOn (sBoundaryCurve M R) (Set.Icc 0 t₁) +
        eVariationOn (sBoundaryCurve M R) (Set.Icc t₁ t₂) +
        eVariationOn (sBoundaryCurve M R) (Set.Icc t₂ t₃) +
        eVariationOn (sBoundaryCurve M R) (Set.Icc t₃ t₄)
      ≤ ENNReal.ofReal (1 * (t₁ - 0)) +
        ENNReal.ofReal (Real.sqrt (1 + r ^ 2) * (t₂ - t₁)) +
        ENNReal.ofReal (Real.sqrt (1 + r ^ 2) * (t₃ - t₂)) +
        ENNReal.ofReal (Real.sqrt 2 * (t₄ - t₃)) :=
        add_le_add (add_le_add (add_le_add hv1 hv2) hv3) hv4
    _ = ENNReal.ofReal (1 * (t₁ - 0) + Real.sqrt (1 + r ^ 2) * (t₂ - t₁) +
          Real.sqrt (1 + r ^ 2) * (t₃ - t₂) + Real.sqrt 2 * (t₄ - t₃)) := by
        rw [← ENNReal.ofReal_add (by linarith) (mul_nonneg hKr_nn (by linarith)),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hKr_nn (by linarith)),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hK2_nn (by linarith))]
    _ ≤ ENNReal.ofReal ((Real.sqrt 2 + Real.sqrt (1 + R ^ 2)) * (Real.sqrt M - 1) + (R - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have hsqrt_le : Real.sqrt (1 + r ^ 2) ≤ Real.sqrt (1 + R ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
        have hsum_eq : 1 * (t₁ - 0) + Real.sqrt (1 + r ^ 2) * (t₂ - t₁) +
            Real.sqrt (1 + r ^ 2) * (t₃ - t₂) + Real.sqrt 2 * (t₄ - t₃) =
            (Real.sqrt 2 + Real.sqrt (1 + r ^ 2)) * (s₂ - 1) + (r - 1) := by
          simp only [t₄, t₃, t₂, t₁]; ring
        rw [hsum_eq]; nlinarith [hs1, hs12]

/-- Lemma 4.3 (`Apr_14.tex`): bundled Lipschitz-boundary parametrization for `sRegion M R` and
`sRegionClosed M R`. -/
theorem lipschitz_sRegion {M R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R) :
    0 ≤ sBoundaryEnd M R ∧
      ContinuousOn (sBoundaryCurve M R) (Set.Icc 0 (sBoundaryEnd M R)) ∧
      frontier (sRegion M R) ⊆ sBoundaryCurve M R '' Set.Icc 0 (sBoundaryEnd M R) ∧
      frontier (sRegionClosed M R) ⊆ sBoundaryCurve M R '' Set.Icc 0 (sBoundaryEnd M R) ∧
      eVariationOn (sBoundaryCurve M R) (Set.Icc 0 (sBoundaryEnd M R)) ≤
        ENNReal.ofReal ((Real.sqrt 2 + Real.sqrt (1 + R ^ 2)) * (Real.sqrt M - 1) + (R - 1)) := by
  have hsqrtM : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  exact ⟨by simp only [sBoundaryEnd_def]; linarith [le_min hR hM],
    continuousOn_sBoundaryCurve hM hR,
    frontier_sRegion_subset_sBoundaryCurve hM hR,
    frontier_sRegionClosed_subset_sBoundaryCurve hM hR,
    eVariationOn_sBoundaryCurve_le hM hR⟩

/-! ### Translated Lipschitz Principle and `sLattice` error bounds -/

private lemma toLp_int_injective :
    Function.Injective (fun p : ℤ × ℤ ↦
      (WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] : EuclideanSpace ℝ (Fin 2))) := by
  intro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
  have h0 : (m₁ : ℝ) = (m₂ : ℝ) := by
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
  have h1 : (n₁ : ℝ) = (n₂ : ℝ) := by
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

/-- Translation-invariant form of the planar Lipschitz principle for counting shifted lattice
points `ℤ² + u` inside a bounded measurable set `R ⊆ ℝ²`. -/
theorem lipschitzPrinciple_translated_ncard
    {R : Set (EuclideanSpace ℝ (Fin 2))} (u : EuclideanSpace ℝ (Fin 2))
    (hR_meas : MeasurableSet R) (hR_bdd : Bornology.IsBounded R)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b L : ℝ} (hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_var : eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal L) (hL : 0 ≤ L)
    (hfr : frontier R ⊆ γ '' Set.Icc a b) :
    |(Set.ncard {p : ℤ × ℤ | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] + u ∈ R} : ℝ) -
      volume.real R| ≤ 4 * (L + 1) := by
  set R' : Set (EuclideanSpace ℝ (Fin 2)) := (fun p ↦ p + u) ⁻¹' R
  set γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ t - u
  have hR'_meas : MeasurableSet R' :=
    hR_meas.preimage (continuous_id.add continuous_const).measurable
  have hR'_bdd : Bornology.IsBounded R' := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hR_bdd
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨C + ‖u‖, fun p hp ↦ ?_⟩
    have hpu : ‖p + u‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hp
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖p‖ = ‖(p + u) - u‖ := by abel_nf
      _ ≤ ‖p + u‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ C + ‖u‖ := by linarith
  have hγ'_var : eVariationOn γ' (Set.Icc a b) ≤ ENNReal.ofReal L := by
    have hsub_lip : LipschitzOnWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - u) Set.univ :=
      fun x _ y _ ↦ by simp [edist_sub_right]
    have hcomp := hsub_lip.comp_eVariationOn_le (g := γ) (s := Set.Icc a b) (Set.mapsTo_univ _ _)
    simp only [ENNReal.coe_one, one_mul, Function.comp_def] at hcomp
    exact hcomp.trans hγ_var
  have hfr' : frontier R' ⊆ γ' '' Set.Icc a b := by
    intro p hp
    have hpu : p + u ∈ frontier R :=
      (Set.ext_iff.mp ((Homeomorph.addRight u).preimage_frontier R) p).mpr hp
    rcases hfr hpu with ⟨t, ht, hγt⟩
    exact ⟨t, ht, by simp [γ', hγt]⟩
  have hvol : volume.real R' = volume.real R := by
    simp [Measure.real, R', MeasureTheory.measure_preimage_add_right]
  have hcard :
      Set.ncard {p : ℤ × ℤ | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] + u ∈ R} =
        (R' ∩ {p : EuclideanSpace ℝ (Fin 2) |
          ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]}).ncard := by
    have himg : (fun p : ℤ × ℤ ↦
        (WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] : EuclideanSpace ℝ (Fin 2))) ''
          {p : ℤ × ℤ | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] + u ∈ R} =
        R' ∩ {p : EuclideanSpace ℝ (Fin 2) |
          ∃ m n : ℤ, p = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)]} := by
      ext q
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, R', Set.mem_preimage]
      exact ⟨fun ⟨⟨m, n⟩, hm, hq⟩ ↦ hq ▸ ⟨hm, m, n, rfl⟩,
        fun ⟨hq, m, n, hq'⟩ ↦ ⟨(m, n), hq' ▸ hq, hq'.symm⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ toLp_int_injective]
  rw [hcard, ← hvol]
  exact EuclideanGeometry.lipschitzPrinciple_ncard hR'_meas hR'_bdd hab
    (hγ_cont.sub continuousOn_const) hγ'_var hL hfr'

/-- Sharp error bound for shifted lattice counts in `sRegion M R` when `1 ≤ R ≤ M`. -/
theorem abs_sLattice_shifted_ncard_sub_le_of_le {M R : ℝ} (hR : 1 ≤ R) (hRM : R ≤ M)
    (u : EuclideanSpace ℝ (Fin 2)) :
    |(Set.ncard {p : ℤ × ℤ | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] + u ∈ sRegion M R} : ℝ) -
      (M / 2) * Real.log R| ≤ 64 * R * Real.sqrt M := by
  have hM : 1 ≤ M := le_trans hR hRM
  have hsqrtM : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  obtain ⟨hT, hcont, hfr, _, hvar⟩ := lipschitz_sRegion hM hR
  set L := (Real.sqrt 2 + Real.sqrt (1 + R ^ 2)) * (Real.sqrt M - 1) + (R - 1)
  have hL_nn : 0 ≤ L := by
    have : 0 ≤ Real.sqrt 2 + Real.sqrt (1 + R ^ 2) := by positivity
    nlinarith
  have hlip := lipschitzPrinciple_translated_ncard u (measurableSet_sRegion M R)
    (isBounded_sRegion M R) hT hcont hvar hL_nn hfr
  have hvol := volume_real_sRegion hM hR
  rw [ite_eq_left_iff.mpr fun h ↦ (h hRM).elim] at hvol
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqrtR : Real.sqrt (1 + R ^ 2) ≤ 2 * R := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hL_le : L ≤ 5 * R * Real.sqrt M := by
    have hsum : Real.sqrt 2 + Real.sqrt (1 + R ^ 2) ≤ 4 * R := by linarith
    nlinarith
  have hvol_diff : |volume.real (sRegion M R) - (M / 2) * Real.log R| ≤ (R - 1) / 2 := by
    rw [hvol]
    have heq : (M / 2) * Real.log R - (R - 1) / 2 - (M / 2) * Real.log R = -((R - 1) / 2) := by ring
    rw [heq, abs_neg, abs_of_nonneg (by linarith)]
  have htri := abs_sub_le
    (Set.ncard {p : ℤ × ℤ | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] + u ∈ sRegion M R} : ℝ)
    (volume.real (sRegion M R)) ((M / 2) * Real.log R)
  nlinarith

/-- Uniform error bound for shifted lattice counts in `sRegion M R` for all `M ≥ 0, R ≥ 1`. -/
theorem abs_sLattice_shifted_ncard_sub_le {M R : ℝ} (hM0 : 0 ≤ M) (hR : 1 ≤ R)
    (u : EuclideanSpace ℝ (Fin 2)) :
    |(Set.ncard {p : ℤ × ℤ | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] + u ∈ sRegion M R} : ℝ) -
      (M / 2) * Real.log R| ≤ 64 * (R * Real.sqrt M + R * Real.log R + R) := by
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  by_cases hM1 : M < 1
  · have hemp : {p : ℤ × ℤ | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] + u ∈ sRegion M R} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, mem_sRegion_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h0, h1, hprod, _, _⟩; nlinarith
    rw [hemp, Set.ncard_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (by linarith) hlogR)]
    nlinarith [Real.sqrt_nonneg M]
  · push Not at hM1
    by_cases hRM : R ≤ M
    · have h := abs_sLattice_shifted_ncard_sub_le_of_le hR hRM u
      nlinarith
    · push Not at hRM
      have hsqrtM : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
      obtain ⟨hT, hcont, hfr, _, hvar⟩ := lipschitz_sRegion hM1 hR
      set L := (Real.sqrt 2 + Real.sqrt (1 + R ^ 2)) * (Real.sqrt M - 1) + (R - 1)
      have hL_nn : 0 ≤ L := by
        have : 0 ≤ Real.sqrt 2 + Real.sqrt (1 + R ^ 2) := by positivity
        nlinarith
      have hlip := lipschitzPrinciple_translated_ncard u (measurableSet_sRegion M R)
        (isBounded_sRegion M R) hT hcont hvar hL_nn hfr
      have hvol := volume_real_sRegion hM1 hR
      rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hRM h).elim] at hvol
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsqrtR : Real.sqrt (1 + R ^ 2) ≤ 2 * R := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hL_le : L ≤ 4 * R * Real.sqrt M + R := by
        have hsum : Real.sqrt 2 + Real.sqrt (1 + R ^ 2) ≤ 4 * R := by linarith
        nlinarith
      have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
      have hlogM_le : Real.log M ≤ Real.log R := Real.log_le_log (by linarith) hRM.le
      have hvol_diff : |volume.real (sRegion M R) - (M / 2) * Real.log R| ≤
          R * Real.log R + R := by
        rw [hvol]
        have heq : (M / 2) * Real.log M - (M - 1) / 2 - (M / 2) * Real.log R =
            -((M / 2) * (Real.log R - Real.log M) + (M - 1) / 2) := by ring
        rw [heq, abs_neg, abs_of_nonneg (by nlinarith)]
        nlinarith
      have htri := abs_sub_le
        (Set.ncard {p : ℤ × ℤ | WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] + u ∈ sRegion M R} : ℝ)
        (volume.real (sRegion M R)) ((M / 2) * Real.log R)
      nlinarith

/-- Sharp error bound for `sLattice M R` when `1 ≤ R ≤ M`. -/
theorem abs_sLattice_ncard_sub_le_of_le {M R : ℝ} (hR : 1 ≤ R) (hRM : R ≤ M) :
    |((sLattice M R).ncard : ℝ) - (M / 2) * Real.log R| ≤ 64 * R * Real.sqrt M := by
  simpa [sLattice_def] using abs_sLattice_shifted_ncard_sub_le_of_le hR hRM 0

/-- Uniform error bound for `sLattice M R` for all `M ≥ 0, R ≥ 1`. -/
theorem abs_sLattice_ncard_sub_le {M R : ℝ} (hM0 : 0 ≤ M) (hR : 1 ≤ R) :
    |((sLattice M R).ncard : ℝ) - (M / 2) * Real.log R| ≤
      64 * (R * Real.sqrt M + R * Real.log R + R) := by
  simpa [sLattice_def] using abs_sLattice_shifted_ncard_sub_le hM0 hR 0

/-! ### Proposition 4.4: Lattice count asymptotic for `R_{ℤ³}(N, R₁, R₂)` -/

/-- Proposition 4.4 (`Apr_14.tex`), explicit universal form for all `N ≥ 1, R₁ ≥ 1, R₂ ≥ 1`. -/
theorem abs_rLattice_ncard_sub_le {N R₁ R₂ : ℝ} (hN : 1 ≤ N) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    |((rLattice N R₁ R₂).ncard : ℝ) -
      (N / 2) * Real.log R₁ * (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (b : ℝ) ^ (-(2 : ℝ) / 3))| ≤
      128 * (R₁ * Real.log R₁ + R₁) * R₂ * Real.sqrt N := by
  rw [rLattice_ncard_eq_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hlogR₁ : 0 ≤ Real.log R₁ := Real.log_nonneg hR₁
  have hsqrtN : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN
  have hterm : ∀ b ∈ Finset.Icc 1 ⌊R₂⌋₊,
      |((sLattice (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁).ncard : ℝ) -
        (N / 2) * Real.log R₁ * (b : ℝ) ^ (-(2 : ℝ) / 3)| ≤
      128 * (R₁ * Real.log R₁ + R₁) * Real.sqrt N := by
    intro b hb
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
    have hpow_ge : (1 : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hb1 (by norm_num)
    have hmain_eq : (N / 2) * Real.log R₁ * (b : ℝ) ^ (-(2 : ℝ) / 3) =
        (N / (b : ℝ) ^ ((2 : ℝ) / 3) / 2) * Real.log R₁ := by
      have hneg : (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) := by ring
      rw [hneg, Real.rpow_neg (by linarith), div_eq_mul_inv]; ring
    rw [hmain_eq]
    have hbd := abs_sLattice_ncard_sub_le
      (div_nonneg (by linarith : (0 : ℝ) ≤ N) (by linarith : (0 : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 3))) hR₁
    have hsqrt_le : Real.sqrt (N / (b : ℝ) ^ ((2 : ℝ) / 3)) ≤ Real.sqrt N :=
      Real.sqrt_le_sqrt (div_le_self (by linarith) hpow_ge)
    have hR1log : 0 ≤ R₁ * Real.log R₁ := mul_nonneg (by linarith) hlogR₁
    have h1 : R₁ * Real.sqrt (N / (b : ℝ) ^ ((2 : ℝ) / 3)) ≤ R₁ * Real.sqrt N := by nlinarith
    have h2 : R₁ * Real.log R₁ + R₁ ≤ (R₁ * Real.log R₁ + R₁) * Real.sqrt N := by nlinarith
    have h3 : R₁ * Real.sqrt N ≤ (R₁ * Real.log R₁ + R₁) * Real.sqrt N := by nlinarith
    linarith
  calc |∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (((sLattice (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁).ncard : ℝ) -
          (N / 2) * Real.log R₁ * (b : ℝ) ^ (-(2 : ℝ) / 3))|
      ≤ ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊,
          |((sLattice (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁).ncard : ℝ) -
            (N / 2) * Real.log R₁ * (b : ℝ) ^ (-(2 : ℝ) / 3)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ Finset.Icc 1 ⌊R₂⌋₊, 128 * (R₁ * Real.log R₁ + R₁) * Real.sqrt N :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 ⌊R₂⌋₊).card : ℝ) * (128 * (R₁ * Real.log R₁ + R₁) * Real.sqrt N) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ R₂ * (128 * (R₁ * Real.log R₁ + R₁) * Real.sqrt N) := by
        have hcard : ((Finset.Icc 1 ⌊R₂⌋₊).card : ℝ) ≤ R₂ := by
          rw [Nat.card_Icc, show ⌊R₂⌋₊ + 1 - 1 = ⌊R₂⌋₊ by omega]
          exact Nat.floor_le (by linarith)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 128 * (R₁ * Real.log R₁ + R₁) * R₂ * Real.sqrt N := by ring

/-- Sharper Proposition 4.4 bound in the asymptotic regime `R₁ * R₂ ^ (2/3) ≤ N`. -/
theorem abs_rLattice_ncard_sub_le_of_le {N R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂)
    (hN : R₁ * R₂ ^ ((2 : ℝ) / 3) ≤ N) :
    |((rLattice N R₁ R₂).ncard : ℝ) -
      (N / 2) * Real.log R₁ * (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (b : ℝ) ^ (-(2 : ℝ) / 3))| ≤
      64 * R₁ * (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (b : ℝ) ^ (-(1 : ℝ) / 3)) * Real.sqrt N := by
  rw [rLattice_ncard_eq_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hN0 : 0 ≤ N := by
    have : 0 ≤ R₂ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hterm : ∀ b ∈ Finset.Icc 1 ⌊R₂⌋₊,
      |((sLattice (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁).ncard : ℝ) -
        (N / 2) * Real.log R₁ * (b : ℝ) ^ (-(2 : ℝ) / 3)| ≤
      64 * R₁ * (b : ℝ) ^ (-(1 : ℝ) / 3) * Real.sqrt N := by
    intro b hb
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
    have hbR₂ : (b : ℝ) ≤ R₂ :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hb).2) (Nat.floor_le (by linarith))
    have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
    have hpow_pos : 0 < (b : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hb0 _
    have hpow_le : (b : ℝ) ^ ((2 : ℝ) / 3) ≤ R₂ ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hb0.le hbR₂ (by norm_num)
    have hR₁_le : R₁ ≤ N / (b : ℝ) ^ ((2 : ℝ) / 3) := (le_div_iff₀ hpow_pos).mpr (by nlinarith)
    have hmain_eq : (N / 2) * Real.log R₁ * (b : ℝ) ^ (-(2 : ℝ) / 3) =
        (N / (b : ℝ) ^ ((2 : ℝ) / 3) / 2) * Real.log R₁ := by
      have hneg : (-(2 : ℝ) / 3) = -((2 : ℝ) / 3) := by ring
      rw [hneg, Real.rpow_neg hb0.le, div_eq_mul_inv]; ring
    rw [hmain_eq]
    have hbd := abs_sLattice_ncard_sub_le_of_le hR₁ hR₁_le
    have hsqrt_eq : Real.sqrt (N / (b : ℝ) ^ ((2 : ℝ) / 3)) =
        (b : ℝ) ^ (-(1 : ℝ) / 3) * Real.sqrt N := by
      rw [Real.sqrt_div hN0, div_eq_mul_inv, mul_comm]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb0.le, ← Real.rpow_neg hb0.le]
      congr 1; ring
    rw [hsqrt_eq] at hbd; linarith
  calc |∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (((sLattice (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁).ncard : ℝ) -
          (N / 2) * Real.log R₁ * (b : ℝ) ^ (-(2 : ℝ) / 3))|
      ≤ ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊,
          |((sLattice (N / (b : ℝ) ^ ((2 : ℝ) / 3)) R₁).ncard : ℝ) -
            (N / 2) * Real.log R₁ * (b : ℝ) ^ (-(2 : ℝ) / 3)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, 64 * R₁ * (b : ℝ) ^ (-(1 : ℝ) / 3) * Real.sqrt N :=
        Finset.sum_le_sum hterm
    _ = 64 * R₁ * (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (b : ℝ) ^ (-(1 : ℝ) / 3)) * Real.sqrt N := by
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Proposition 4.4 (`Apr_14.tex`), asymptotic `O_{R₁, R₂}(√N)` form as `N → ∞`. -/
theorem isBigO_rLattice_ncard_sub {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) :
    (fun N : ℝ ↦ ((rLattice N R₁ R₂).ncard : ℝ) -
      (N / 2) * Real.log R₁ * (∑ b ∈ Finset.Icc 1 ⌊R₂⌋₊, (b : ℝ) ^ (-(2 : ℝ) / 3))) =O[atTop]
      (fun N : ℝ ↦ Real.sqrt N) := by
  refine Asymptotics.IsBigO.of_bound (128 * (R₁ * Real.log R₁ + R₁) * R₂) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg N)]
  exact abs_rLattice_ncard_sub_le hN hR₁ hR₂

/-! ### General `2`D hyperbola ratio upper bound (for sieve tail estimates) -/

/-- General `2`-dimensional hyperbolic ratio lattice set with strict bound `x * y < M` and
`R₀ ≤ x / y ≤ R₁`. -/
def sGenLattice (M R₀ R₁ : ℝ) : Set (ℤ × ℤ) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) < M ∧
       R₀ ≤ (p.1 : ℝ) / (p.2 : ℝ) ∧ (p.1 : ℝ) / (p.2 : ℝ) ≤ R₁}

/-- Definitional unfolding of `sGenLattice`. -/
theorem sGenLattice_def (M R₀ R₁ : ℝ) :
    sGenLattice M R₀ R₁ =
      {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) < M ∧
        R₀ ≤ (p.1 : ℝ) / (p.2 : ℝ) ∧ (p.1 : ℝ) / (p.2 : ℝ) ≤ R₁} := by rfl

/-- Membership characterization for `sGenLattice`. -/
@[simp]
theorem mem_sGenLattice_iff (M R₀ R₁ : ℝ) (p : ℤ × ℤ) :
    p ∈ sGenLattice M R₀ R₁ ↔
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) < M ∧
      R₀ ≤ (p.1 : ℝ) / (p.2 : ℝ) ∧ (p.1 : ℝ) / (p.2 : ℝ) ≤ R₁ := by rfl

/-- General `2`-dimensional hyperbolic ratio lattice set with non-strict bound `x * y ≤ M` and
`R₀ ≤ x / y ≤ R₁`. -/
def sGenLatticeLe (M R₀ R₁ : ℝ) : Set (ℤ × ℤ) :=
  {p | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ M ∧
       R₀ ≤ (p.1 : ℝ) / (p.2 : ℝ) ∧ (p.1 : ℝ) / (p.2 : ℝ) ≤ R₁}

/-- Definitional unfolding of `sGenLatticeLe`. -/
theorem sGenLatticeLe_def (M R₀ R₁ : ℝ) :
    sGenLatticeLe M R₀ R₁ =
      {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ M ∧
        R₀ ≤ (p.1 : ℝ) / (p.2 : ℝ) ∧ (p.1 : ℝ) / (p.2 : ℝ) ≤ R₁} := by rfl

/-- Membership characterization for `sGenLatticeLe`. -/
@[simp]
theorem mem_sGenLatticeLe_iff (M R₀ R₁ : ℝ) (p : ℤ × ℤ) :
    p ∈ sGenLatticeLe M R₀ R₁ ↔
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * (p.2 : ℝ) ≤ M ∧
      R₀ ≤ (p.1 : ℝ) / (p.2 : ℝ) ∧ (p.1 : ℝ) / (p.2 : ℝ) ≤ R₁ := by rfl

/-- Every `sGenLatticeLe M R₀ R₁` is finite. -/
theorem finite_sGenLatticeLe (M R₀ R₁ : ℝ) : (sGenLatticeLe M R₀ R₁).Finite := by
  refine ((Finset.Icc (1 : ℤ) ⌈M⌉) ×ˢ (Finset.Icc (1 : ℤ) ⌈M⌉)).finite_toSet.subset ?_
  rintro ⟨x, y⟩ hp
  simp only [mem_sGenLatticeLe_iff] at hp
  rcases hp with ⟨h1, h2, hprod, _, _⟩
  have h1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h1
  have h2R : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast h2
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨⟨h1, Int.le_ceil_iff.mpr (by nlinarith)⟩, ⟨h2, Int.le_ceil_iff.mpr (by nlinarith)⟩⟩

/-- Every `sGenLattice M R₀ R₁` is finite. -/
theorem finite_sGenLattice (M R₀ R₁ : ℝ) : (sGenLattice M R₀ R₁).Finite :=
  (finite_sGenLatticeLe M R₀ R₁).subset fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2⟩

private lemma inv_le_log_sub_log {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ)⁻¹ ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
  rw [Real.log_div hn1_pos.ne' hn_pos.ne', hcast] at hlog
  have hsub : ((n : ℝ) - 1) / (n : ℝ) - 1 = -(n : ℝ)⁻¹ := by field_simp [hn_pos.ne']; ring
  rw [hsub] at hlog; rw [hcast]; linarith

private lemma sum_inv_Icc_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ y ∈ Finset.Icc (a + 1) b, ((y : ℝ)⁻¹) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hka : a = k + 1
    · rw [hka, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
    · have hak : a ≤ k := by omega
      have hsplit : Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep := inv_le_log_sub_log (n := k + 1) (by omega)
      rw [show k + 1 - 1 = k by omega] at hstep
      linarith [ih hak]

/-- Elementary upper bound for integer lattice points in any `2`D hyperbolic ratio sector
`1 ≤ x, 1 ≤ y, x * y ≤ M, R₀ ≤ x / y ≤ R₁`. -/
theorem card_sGenLatticeLe_le {M R₀ R₁ : ℝ} (hM : 0 ≤ M) (hR₀ : 0 < R₀) (hR : R₀ ≤ R₁) :
    ((sGenLatticeLe M R₀ R₁).ncard : ℝ) ≤
      M / 2 + M * (Real.log 2 + (1 / 2) * Real.log (R₁ / R₀) + 1) + Real.sqrt (R₁ * M) := by
  have hR₁ : 0 < R₁ := lt_of_lt_of_le hR₀ hR
  set Y₁ : ℕ := ⌊Real.sqrt (M / R₀)⌋₊
  set y₀ : ℕ := ⌊Real.sqrt (M / R₁)⌋₊
  have hy0_le : y₀ ≤ Y₁ :=
    Nat.floor_mono (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hM hR₀ hR))
  let fib : ℕ → Finset (ℤ × ℤ) := fun y ↦
    (Finset.Icc 1 ⌊min (R₁ * (y : ℝ)) (M / (y : ℝ))⌋₊).image fun x : ℕ ↦ ((x : ℤ), (y : ℤ))
  let B : Finset (ℤ × ℤ) := (Finset.Icc 1 Y₁).biUnion fib
  have hsub : sGenLatticeLe M R₀ R₁ ⊆ (B : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ hp
    simp only [mem_sGenLatticeLe_iff] at hp
    rcases hp with ⟨hx1, hy1, hprod, hR₀_le, hR₁_le⟩
    have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
    have hy0' : (0 : ℝ) < (y : ℝ) := by linarith
    have hx_ge : R₀ * (y : ℝ) ≤ (x : ℝ) := (le_div_iff₀ hy0').mp hR₀_le
    have hx_le_R₁ : (x : ℝ) ≤ R₁ * (y : ℝ) := (div_le_iff₀ hy0').mp hR₁_le
    have hx_le_M : (x : ℝ) ≤ M / (y : ℝ) := (le_div_iff₀ hy0').mpr hprod
    have hy_le_sqrt : (y : ℝ) ≤ Real.sqrt (M / R₀) :=
      (Real.le_sqrt (by linarith) (div_nonneg hM hR₀.le)).mpr ((le_div_iff₀ hR₀).mpr (by nlinarith))
    have hcasty : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hcastx : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    simp only [Finset.mem_coe, B, fib, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    refine ⟨y.toNat, ⟨by omega, Nat.le_floor (by linarith)⟩, x.toNat,
      ⟨by omega, Nat.le_floor (by rw [hcasty, hcastx]; exact le_min hx_le_R₁ hx_le_M)⟩,
      Prod.ext (Int.toNat_of_nonneg (by omega)) (Int.toNat_of_nonneg (by omega))⟩
  have hncard_le : ((sGenLatticeLe M R₀ R₁).ncard : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsub B.finite_toSet).trans_eq (Set.ncard_coe_finset B)
  have hB_card : (B.card : ℝ) ≤ ∑ y ∈ Finset.Icc 1 Y₁, min (R₁ * (y : ℝ)) (M / (y : ℝ)) := by
    calc (B.card : ℝ)
        ≤ ((∑ y ∈ Finset.Icc 1 Y₁, (fib y).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ y ∈ Finset.Icc 1 Y₁, ((fib y).card : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ y ∈ Finset.Icc 1 Y₁, min (R₁ * (y : ℝ)) (M / (y : ℝ)) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have h1 : ((fib y).card : ℝ) ≤
              ((Finset.Icc 1 ⌊min (R₁ * (y : ℝ)) (M / (y : ℝ))⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
          have h2 : ((Finset.Icc 1 ⌊min (R₁ * (y : ℝ)) (M / (y : ℝ))⌋₊).card : ℝ) =
              (⌊min (R₁ * (y : ℝ)) (M / (y : ℝ))⌋₊ : ℝ) := by
            rw [Nat.card_Icc, show ⌊min (R₁ * (y : ℝ)) (M / (y : ℝ))⌋₊ + 1 - 1 =
              ⌊min (R₁ * (y : ℝ)) (M / (y : ℝ))⌋₊ by omega]
          have hnn : 0 ≤ min (R₁ * (y : ℝ)) (M / (y : ℝ)) :=
            le_min (mul_nonneg hR₁.le (Nat.cast_nonneg y)) (div_nonneg hM (Nat.cast_nonneg y))
          exact h1.trans (h2 ▸ Nat.floor_le hnn)
  have hsplit : Finset.Icc 1 Y₁ = Finset.Icc 1 y₀ ∪ Finset.Icc (y₀ + 1) Y₁ := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 y₀) (Finset.Icc (y₀ + 1) Y₁) := by
    rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [Finset.mem_Icc] at hy1 hy2; omega
  have hpart1 : ∑ y ∈ Finset.Icc 1 y₀, min (R₁ * (y : ℝ)) (M / (y : ℝ)) ≤
      M / 2 + Real.sqrt (R₁ * M) := by
    have hsum_nat : ∑ y ∈ Finset.Icc 1 y₀, (y : ℝ) = (y₀ : ℝ) * ((y₀ : ℝ) + 1) / 2 := by
      induction y₀ with
      | zero => simp
      | succ k ih =>
        have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), ih]; push_cast; ring
    have hy0_le_sq : (y₀ : ℝ) ≤ Real.sqrt (M / R₁) := Nat.floor_le (Real.sqrt_nonneg _)
    have h1 : R₁ * (y₀ : ℝ) ^ 2 ≤ M := by
      have hsq : (y₀ : ℝ) ^ 2 ≤ M / R₁ := by
        have := mul_self_le_mul_self (Nat.cast_nonneg y₀) hy0_le_sq
        rwa [Real.mul_self_sqrt (div_nonneg hM hR₁.le), ← sq] at this
      have := mul_le_mul_of_nonneg_left hsq hR₁.le
      rwa [mul_div_cancel₀ _ hR₁.ne'] at this
    have h2 : R₁ * (y₀ : ℝ) ≤ Real.sqrt (R₁ * M) := by
      calc R₁ * (y₀ : ℝ) ≤ R₁ * Real.sqrt (M / R₁) := mul_le_mul_of_nonneg_left hy0_le_sq hR₁.le
        _ = Real.sqrt (R₁ ^ 2) * Real.sqrt (M / R₁) := by rw [Real.sqrt_sq hR₁.le]
        _ = Real.sqrt (R₁ ^ 2 * (M / R₁)) := by rw [← Real.sqrt_mul (sq_nonneg R₁)]
        _ = Real.sqrt (R₁ * M) := by congr 1; field_simp [hR₁.ne']
    calc ∑ y ∈ Finset.Icc 1 y₀, min (R₁ * (y : ℝ)) (M / (y : ℝ))
        ≤ ∑ y ∈ Finset.Icc 1 y₀, R₁ * (y : ℝ) := Finset.sum_le_sum fun y _ ↦ min_le_left _ _
      _ = R₁ * (y₀ : ℝ) ^ 2 / 2 + R₁ * (y₀ : ℝ) / 2 := by rw [← Finset.mul_sum, hsum_nat]; ring
      _ ≤ M / 2 + Real.sqrt (R₁ * M) := by linarith [Real.sqrt_nonneg (R₁ * M)]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogR_nn : 0 ≤ Real.log (R₁ / R₀) := Real.log_nonneg ((one_le_div hR₀).mpr hR)
  have hpart2 : ∑ y ∈ Finset.Icc (y₀ + 1) Y₁, min (R₁ * (y : ℝ)) (M / (y : ℝ)) ≤
      M * (Real.log 2 + (1 / 2) * Real.log (R₁ / R₀) + 1) := by
    calc ∑ y ∈ Finset.Icc (y₀ + 1) Y₁, min (R₁ * (y : ℝ)) (M / (y : ℝ))
        ≤ ∑ y ∈ Finset.Icc (y₀ + 1) Y₁, M * ((y : ℝ)⁻¹) :=
          Finset.sum_le_sum fun y _ ↦ by rw [← div_eq_mul_inv]; exact min_le_right _ _
      _ = M * ∑ y ∈ Finset.Icc (y₀ + 1) Y₁, ((y : ℝ)⁻¹) := by rw [← Finset.mul_sum]
      _ ≤ M * (Real.log 2 + (1 / 2) * Real.log (R₁ / R₀) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          by_cases hy0_zero : y₀ = 0
          · rw [hy0_zero, zero_add]
            by_cases hY1_zero : Y₁ = 0
            · rw [hY1_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]; linarith
            · have hY1_pos : 1 ≤ Y₁ := by omega
              have hsplit1 : Finset.Icc 1 Y₁ = insert 1 (Finset.Icc 2 Y₁) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsplit1, Finset.sum_insert (by simp), Nat.cast_one, inv_one]
              have hsum2 := sum_inv_Icc_le_log (a := 1) (b := Y₁) le_rfl hY1_pos
              simp only [Nat.cast_one, Real.log_one, sub_zero] at hsum2
              have hM_lt_R₁ : M < R₁ := by
                have hlt1 : Real.sqrt (M / R₁) < 1 := by
                  have h := Nat.lt_floor_add_one (Real.sqrt (M / R₁))
                  rw [show ⌊Real.sqrt (M / R₁)⌋₊ = 0 from hy0_zero] at h; simpa using h
                have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt1
                rw [Real.mul_self_sqrt (div_nonneg hM hR₁.le), mul_one] at hsq
                exact (div_lt_one hR₁).mp hsq
              have hY1_le : (Y₁ : ℝ) ≤ Real.sqrt (R₁ / R₀) :=
                (Nat.floor_le (Real.sqrt_nonneg _)).trans
                  (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hM_lt_R₁.le hR₀.le))
              have hlog_le : Real.log (Y₁ : ℝ) ≤ (1 / 2) * Real.log (R₁ / R₀) :=
                (Real.log_le_log (by exact_mod_cast hY1_pos) hY1_le).trans_eq
                  (by rw [Real.log_sqrt (div_nonneg hR₁.le hR₀.le)]; ring)
              linarith
          · have hy0_pos : 1 ≤ y₀ := by omega
            have hsum := sum_inv_Icc_le_log hy0_pos hy0_le
            have hy0_posR : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast hy0_pos
            have hY1_posR : (0 : ℝ) < (Y₁ : ℝ) := by
              exact_mod_cast (lt_of_lt_of_le (by omega : 0 < y₀) hy0_le)
            have hy0_ge : Real.sqrt (M / R₁) ≤ 2 * (y₀ : ℝ) := by
              have hlt := Nat.lt_floor_add_one (Real.sqrt (M / R₁))
              have hy0_ge1 : (1 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hy0_pos
              linarith
            have hdiv_le : (Y₁ : ℝ) / (y₀ : ℝ) ≤ 2 * Real.sqrt (R₁ / R₀) := by
              rw [div_le_iff₀ hy0_posR]
              have hsq_eq : Real.sqrt (M / R₀) = Real.sqrt (R₁ / R₀) * Real.sqrt (M / R₁) := by
                rw [← Real.sqrt_mul (div_nonneg hR₁.le hR₀.le)]
                congr 1; field_simp [hR₀.ne', hR₁.ne']
              calc (Y₁ : ℝ) ≤ Real.sqrt (M / R₀) := Nat.floor_le (Real.sqrt_nonneg _)
                _ = Real.sqrt (R₁ / R₀) * Real.sqrt (M / R₁) := hsq_eq
                _ ≤ Real.sqrt (R₁ / R₀) * (2 * (y₀ : ℝ)) :=
                    mul_le_mul_of_nonneg_left hy0_ge (Real.sqrt_nonneg _)
                _ = 2 * Real.sqrt (R₁ / R₀) * (y₀ : ℝ) := by ring
            have hlog_le : Real.log (Y₁ : ℝ) - Real.log (y₀ : ℝ) ≤
                Real.log 2 + (1 / 2) * Real.log (R₁ / R₀) := by
              rw [← Real.log_div hY1_posR.ne' hy0_posR.ne']
              calc Real.log ((Y₁ : ℝ) / (y₀ : ℝ))
                  ≤ Real.log (2 * Real.sqrt (R₁ / R₀)) :=
                    Real.log_le_log (div_pos hY1_posR hy0_posR) hdiv_le
                _ = Real.log 2 + Real.log (Real.sqrt (R₁ / R₀)) :=
                    Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (div_pos hR₁ hR₀)).ne'
                _ = Real.log 2 + (1 / 2) * Real.log (R₁ / R₀) := by
                    rw [Real.log_sqrt (div_nonneg hR₁.le hR₀.le)]; ring
            linarith
  have htot : ∑ y ∈ Finset.Icc 1 Y₁, min (R₁ * (y : ℝ)) (M / (y : ℝ)) =
      (∑ y ∈ Finset.Icc 1 y₀, min (R₁ * (y : ℝ)) (M / (y : ℝ))) +
      (∑ y ∈ Finset.Icc (y₀ + 1) Y₁, min (R₁ * (y : ℝ)) (M / (y : ℝ))) := by
    rw [hsplit, Finset.sum_union hdisj]
  linarith

/-- Elementary upper bound for `sGenLattice M R₀ R₁` (strict `x * y < M`). -/
theorem card_sGenLattice_le {M R₀ R₁ : ℝ} (hM : 0 ≤ M) (hR₀ : 0 < R₀) (hR : R₀ ≤ R₁) :
    ((sGenLattice M R₀ R₁).ncard : ℝ) ≤
      M / 2 + M * (Real.log 2 + (1 / 2) * Real.log (R₁ / R₀) + 1) + Real.sqrt (R₁ * M) := by
  have hsub : sGenLattice M R₀ R₁ ⊆ sGenLatticeLe M R₀ R₁ := fun _ hp ↦
    ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2⟩
  have hle : ((sGenLattice M R₀ R₁).ncard : ℝ) ≤ ((sGenLatticeLe M R₀ R₁).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub (finite_sGenLatticeLe M R₀ R₁)
  exact hle.trans (card_sGenLatticeLe_le hM hR₀ hR)

end Papers.arxiv_2506_23766
