module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Khalid, Bradley Sturt, "Assortment
   Optimization and the Sample Average Approximation", arXiv:2510.00850 (v1),
   https://arxiv.org/abs/2510.00850v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.SampleAverage
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Preliminaries: Products, RUM, SAA, and Ranking-Based Choice Models

This module formalizes Sections 2.1–2.3 of Hassaan Khalid and Bradley Sturt, *Assortment
Optimization and the Sample Average Approximation* (`arXiv:2510.00850v1`), under standard Lean
axioms:

1. **Products, revenues, and assortments**: product universe `Fin (N + 1)` with no-purchase option
   `noPurchaseOption N = Fin.last N`, standing revenue conditions `IsAssortmentRevenue`, and
   assortments `IsAssortment` / `IsAssortmentFamily`.
2. **Random utility maximization and sample average approximation**: realized utility assortment
   revenue `utilityAssortmentRev`, expected RUM revenue `rumExpectedRev`, almost-sure utility
   uniqueness `HasUniqueUtilitiesAE`, empirical SAA objective `saaObjective` (bridged to
   `ProbabilityTheory.saaIndexedObjective`), out-of-sample validation unbiasedness, and upward
   optimality bias of SAA.
3. **Ranking-based choice model and sample aggregation**: preference rankings
   `Equiv.Perm (Fin (N + 1))`, descending-utility ranking `rankingOfUtility`, ranking assortment
   revenue `rankingAssortmentRev` and objective `rankingObjective`, empirical ranking proportions
   `empiricalRankingProp` summing to `1` and preserving the SAA objective, preference-sorted
   products `sortedProduct`, preferred-product count `numPreferred` and prefix indexing
   `prefProduct`, WLOG elimination of `numPreferred = 0` rankings, and a concrete `Fin 4`
   counterexample (`invRankCount`) illustrating the inverse-rank notation discrepancy in the source.

## Main declarations

* `Papers.arxiv_2510_00850.noPurchaseOption`, `Papers.arxiv_2510_00850.IsAssortmentRevenue`,
  `Papers.arxiv_2510_00850.IsAssortment`, `Papers.arxiv_2510_00850.IsAssortmentFamily`.
* `Papers.arxiv_2510_00850.utilityAssortmentRev`, `Papers.arxiv_2510_00850.rumExpectedRev`,
  `Papers.arxiv_2510_00850.HasUniqueUtilitiesAE`, `Papers.arxiv_2510_00850.saaObjective`,
  `Papers.arxiv_2510_00850.integral_saaObjective_validation_eq`,
  `Papers.arxiv_2510_00850.sup_rumExpectedRev_le_integral_sup_saaObjective`.
* `Papers.arxiv_2510_00850.rankingOfUtility`,
  `Papers.arxiv_2510_00850.rankingAssortmentRev`, `Papers.arxiv_2510_00850.rankingObjective`,
  `Papers.arxiv_2510_00850.empiricalRankingProp`, `Papers.arxiv_2510_00850.sortedProduct`,
  `Papers.arxiv_2510_00850.numPreferred`, `Papers.arxiv_2510_00850.prefProduct`,
  `Papers.arxiv_2510_00850.invRankCount`,
  `Papers.arxiv_2510_00850.exists_invRankCount_truncation_strict_suboptimal_fin4`.

## Source correspondence

* `\label{sec:rum}`, `\label{ass:rum}`: `noPurchaseOption`,
  `IsAssortmentRevenue`, `IsAssortment`, `IsAssortmentFamily`, `utilityAssortmentRev`,
  `rumExpectedRev`, `HasUniqueUtilitiesAE`.
* `\label{sec:saa}`, `\label{sec:experiments}`: `saaObjective`,
  `saaObjective_eq_saaIndexedObjective`, `integral_saaObjective_validation_eq`,
  `sup_rumExpectedRev_le_integral_sup_saaObjective`.
* `\label{sec:intro:methods}`, `\label{ass:L_k}`: `rankingOfUtility`,
  `rankingAssortmentRev`, `rankingObjective`, `empiricalRankingProp`,
  `sum_empiricalRankingProp_eq_one`, `saaObjective_eq_rankingObjective`, `sortedProduct`,
  `numPreferred`, `prefProduct`, `rankingAssortmentRev_eq_zero_of_numPreferred_eq_zero`,
  `rankingObjective_sum_filter_one_le_numPreferred`.

## Formalization Notes

* Section 2.3 (`2_preliminaries.tex`, line 75) writes $L_k \triangleq \sigma_k^{-1}(N+1) - 1$ for
  the number of products preferred by ranking $k$ to the no-purchase option $N+1$. Under Section
  2.3's convention that product $i$ is preferred to product $j$ iff $\sigma_k(i) < \sigma_k(j)$ and
  Section 2.4.1's sorted indexing $\sigma_k(i_{k,1}) < \cdots < \sigma_k(i_{k,N+1})$ (so
  $i_{k,\ell} = \sigma_k^{-1}(\ell)$ in 1-based indexing and Footnote 3 of Section 3.1 requires
  $i_{k,L_k+1} = N+1$), the count of products preferred to $N+1$ is $\sigma_k(N+1) - 1$
  (`numPreferred`), not $\sigma_k^{-1}(N+1) - 1$ (`invRankCount`). Theorem
  `exists_invRankCount_truncation_strict_suboptimal_fin4` exhibits a concrete instance on `Fin 4`
  (`N = 3`) where `invRankCount` fails $i_{k,L_k+1} = N+1$ and truncating the MIP at `invRankCount`
  strictly underestimates the true optimal assortment revenue (`10 < 100`).
-/

@[expose] public section

namespace Papers.arxiv_2510_00850

open Finset MeasureTheory

/-! ### 1. Products, Revenues, and Assortments -/

/-- The no-purchase option in the product universe `Fin (N + 1)` is `Fin.last N`. -/
def noPurchaseOption (N : ℕ) : Fin (N + 1) :=
  Fin.last N

lemma noPurchaseOption_def (N : ℕ) : noPurchaseOption N = Fin.last N := rfl

@[simp, grind =]
lemma noPurchaseOption_eq_last (N : ℕ) : noPurchaseOption N = Fin.last N := rfl

/-- Standing revenue conditions: every real product `i.castSucc` (`i : Fin N`) has strictly positive
revenue `0 < r i.castSucc`, and the no-purchase option `Fin.last N` has zero revenue. -/
def IsAssortmentRevenue {N : ℕ} (r : Fin (N + 1) → ℝ) : Prop :=
  (∀ i : Fin N, 0 < r i.castSucc) ∧ r (Fin.last N) = 0

lemma isAssortmentRevenue_def {N : ℕ} (r : Fin (N + 1) → ℝ) :
    IsAssortmentRevenue r = ((∀ i : Fin N, 0 < r i.castSucc) ∧ r (Fin.last N) = 0) := rfl

@[simp, grind =]
lemma isAssortmentRevenue_iff {N : ℕ} {r : Fin (N + 1) → ℝ} :
    IsAssortmentRevenue r ↔ (∀ i : Fin N, 0 < r i.castSucc) ∧ r (Fin.last N) = 0 := .rfl

/-- Every real product `i.castSucc` has strictly positive revenue under `IsAssortmentRevenue`. -/
theorem IsAssortmentRevenue.pos {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (i : Fin N) : 0 < r i.castSucc :=
  hr.1 i

/-- The no-purchase option `Fin.last N` has revenue `0` under `IsAssortmentRevenue`. -/
theorem IsAssortmentRevenue.last_eq_zero {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) : r (Fin.last N) = 0 :=
  hr.2

/-- Every product in `Fin (N + 1)` has nonnegative revenue under `IsAssortmentRevenue`. -/
theorem IsAssortmentRevenue.nonneg {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (j : Fin (N + 1)) : 0 ≤ r j := by
  refine Fin.lastCases ?_ (fun i ↦ (hr.pos i).le) j
  rw [hr.last_eq_zero]

/-- A subset `S : Finset (Fin (N + 1))` is an assortment if it contains the no-purchase option
`Fin.last N`. -/
def IsAssortment {N : ℕ} (S : Finset (Fin (N + 1))) : Prop :=
  Fin.last N ∈ S

lemma isAssortment_def {N : ℕ} (S : Finset (Fin (N + 1))) :
    IsAssortment S = (Fin.last N ∈ S) := rfl

@[simp, grind =]
lemma isAssortment_iff {N : ℕ} {S : Finset (Fin (N + 1))} :
    IsAssortment S ↔ Fin.last N ∈ S := .rfl

/-- Every assortment is nonempty because it contains `Fin.last N`. -/
theorem IsAssortment.nonempty {N : ℕ} {S : Finset (Fin (N + 1))} (hS : IsAssortment S) :
    S.Nonempty :=
  ⟨Fin.last N, hS⟩

/-- A collection `𝒮` of subsets of `Fin (N + 1)` is a family of feasible assortments if every
`S ∈ 𝒮` contains `Fin.last N`. -/
def IsAssortmentFamily {N : ℕ} (𝒮 : Set (Finset (Fin (N + 1)))) : Prop :=
  ∀ S ∈ 𝒮, Fin.last N ∈ S

lemma isAssortmentFamily_def {N : ℕ} (𝒮 : Set (Finset (Fin (N + 1)))) :
    IsAssortmentFamily 𝒮 = ∀ S ∈ 𝒮, Fin.last N ∈ S := rfl

@[simp, grind =]
lemma isAssortmentFamily_iff {N : ℕ} {𝒮 : Set (Finset (Fin (N + 1)))} :
    IsAssortmentFamily 𝒮 ↔ ∀ S ∈ 𝒮, Fin.last N ∈ S := .rfl

/-! ### 2. Random Utility Maximization and Sample Average Approximation -/

/-- Realized revenue of assortment `S` under utility vector `u : Fin (N + 1) → ℝ`: the sum of `r i`
over all `i ∈ S` that maximize utility across `S`. -/
noncomputable def utilityAssortmentRev {N : ℕ} (r u : Fin (N + 1) → ℝ)
    (S : Finset (Fin (N + 1))) : ℝ :=
  by classical exact ∑ i ∈ S, if ∀ j ∈ S, u j ≤ u i then r i else 0

lemma utilityAssortmentRev_def {N : ℕ} (r u : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) :
    utilityAssortmentRev r u S =
      by classical exact ∑ i ∈ S, if ∀ j ∈ S, u j ≤ u i then r i else 0 := rfl

@[simp, grind =]
lemma utilityAssortmentRev_apply {N : ℕ} (r u : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1)))
    [DecidablePred fun i ↦ ∀ j ∈ S, u j ≤ u i] :
    utilityAssortmentRev r u S = ∑ i ∈ S, if ∀ j ∈ S, u j ≤ u i then r i else 0 := by
  classical
  simp only [utilityAssortmentRev_def]
  congr! 2

/-- Realized utility assortment revenue is nonnegative whenever all product revenues are
nonnegative. -/
theorem utilityAssortmentRev_nonneg {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : ∀ i, 0 ≤ r i)
    (u : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) :
    0 ≤ utilityAssortmentRev r u S := by
  classical
  rw [utilityAssortmentRev_apply]
  exact sum_nonneg fun i _ ↦ by split_ifs <;> [exact hr i; exact le_rfl]

/-- Expected revenue of assortment `S` under the random utility maximization (RUM) model on measure
space `(Ω, μ)` with random utility vector `U : Ω → Fin (N + 1) → ℝ`. -/
noncomputable def rumExpectedRev {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : Fin (N + 1) → ℝ) (U : Ω → Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) : ℝ :=
  ∫ ω, utilityAssortmentRev r (U ω) S ∂μ

lemma rumExpectedRev_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : Fin (N + 1) → ℝ) (U : Ω → Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) :
    rumExpectedRev μ r U S = ∫ ω, utilityAssortmentRev r (U ω) S ∂μ := rfl

@[simp, grind =]
lemma rumExpectedRev_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : Fin (N + 1) → ℝ) (U : Ω → Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) :
    rumExpectedRev μ r U S = ∫ ω, utilityAssortmentRev r (U ω) S ∂μ := rfl

/-- Almost-sure uniqueness of random utilities: for `μ`-almost every `ω`, the utility vector
`U ω : Fin (N + 1) → ℝ` is injective (`U ω i ≠ U ω j` for all `i ≠ j`). -/
def HasUniqueUtilitiesAE {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Fin (N + 1) → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, Function.Injective (U ω)

lemma hasUniqueUtilitiesAE_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Fin (N + 1) → ℝ) :
    HasUniqueUtilitiesAE μ U = ∀ᵐ ω ∂μ, Function.Injective (U ω) := rfl

@[simp, grind =]
lemma hasUniqueUtilitiesAE_iff {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → Fin (N + 1) → ℝ} :
    HasUniqueUtilitiesAE μ U ↔ ∀ᵐ ω ∂μ, Function.Injective (U ω) := .rfl

/-- Sample average approximation (SAA) empirical objective at assortment `S` given `K` utility
samples `U : Fin K → Fin (N + 1) → ℝ`. -/
noncomputable def saaObjective {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (U : Fin K → Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, utilityAssortmentRev r (U k) S

lemma saaObjective_def {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (U : Fin K → Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) :
    saaObjective r U S = (K : ℝ)⁻¹ * ∑ k : Fin K, utilityAssortmentRev r (U k) S := rfl

@[simp, grind =]
lemma saaObjective_apply {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (U : Fin K → Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) :
    saaObjective r U S = (K : ℝ)⁻¹ * ∑ k : Fin K, utilityAssortmentRev r (U k) S := rfl

/-- Exact bridge from `saaObjective` to `ProbabilityTheory.saaIndexedObjective`. -/
theorem saaObjective_eq_saaIndexedObjective {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (U : Fin K → Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) :
    saaObjective r U S =
      ProbabilityTheory.saaIndexedObjective (fun T u ↦ utilityAssortmentRev r u T) U S := by
  simp [ProbabilityTheory.saaIndexedObjective_apply]

/-- Bochner integrability of the SAA empirical objective from per-sample integrability. -/
theorem integrable_saaObjective {N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : Fin (N + 1) → ℝ} {U : Fin K → Ω → Fin (N + 1) → ℝ} {S : Finset (Fin (N + 1))}
    (hint : ∀ k : Fin K, Integrable (fun ω ↦ utilityAssortmentRev r (U k ω) S) μ) :
    Integrable (fun ω ↦ saaObjective r (fun k ↦ U k ω) S) μ := by
  simp only [saaObjective_eq_saaIndexedObjective]
  exact ProbabilityTheory.integrable_saaIndexedObjective hint

/-- **Out-of-sample validation unbiasedness**: for `0 < K_val` validation samples whose realized
revenues at assortment `S` are `μ`-integrable with identical expectation equal to that of sample
`⟨0, hK⟩`, the expected validation SAA objective equals the true RUM expected revenue
`rumExpectedRev μ r (U_val ⟨0, hK⟩) S`. -/
theorem integral_saaObjective_validation_eq {N K_val : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hK : 0 < K_val) {r : Fin (N + 1) → ℝ}
    {U_val : Fin K_val → Ω → Fin (N + 1) → ℝ} {S : Finset (Fin (N + 1))}
    (hint : ∀ k : Fin K_val, Integrable (fun ω ↦ utilityAssortmentRev r (U_val k ω) S) μ)
    (hmean : ∀ k : Fin K_val,
      ∫ ω, utilityAssortmentRev r (U_val k ω) S ∂μ = rumExpectedRev μ r (U_val ⟨0, hK⟩) S) :
    ∫ ω, saaObjective r (fun k ↦ U_val k ω) S ∂μ = rumExpectedRev μ r (U_val ⟨0, hK⟩) S := by
  let _ : Nonempty (Fin K_val) := ⟨⟨0, hK⟩⟩
  simp only [saaObjective_eq_saaIndexedObjective]
  exact ProbabilityTheory.integral_saaIndexedObjective_eq
    (f := fun T ↦ rumExpectedRev μ r (U_val ⟨0, hK⟩) T) hint hmean

/-- Out-of-sample validation unbiasedness under identical pushforward distributions
(`Measure.map (U_val k) μ = Measure.map (U_val ⟨0, hK⟩) μ`) of the measurable validation utility
vectors `U_val k`. -/
theorem integral_saaObjective_validation_eq_of_map_eq {N K_val : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (hK : 0 < K_val) {r : Fin (N + 1) → ℝ}
    {U_val : Fin K_val → Ω → Fin (N + 1) → ℝ} {S : Finset (Fin (N + 1))}
    (hmeas : ∀ k : Fin K_val, AEMeasurable (U_val k) μ)
    (hint : ∀ k : Fin K_val, Integrable (fun ω ↦ utilityAssortmentRev r (U_val k ω) S) μ)
    (hmap : ∀ k : Fin K_val, Measure.map (U_val k) μ = Measure.map (U_val ⟨0, hK⟩) μ) :
    ∫ ω, saaObjective r (fun k ↦ U_val k ω) S ∂μ = rumExpectedRev μ r (U_val ⟨0, hK⟩) S := by
  have hg_meas : Measurable (fun u : Fin (N + 1) → ℝ ↦ utilityAssortmentRev r u S) := by
    classical
    simp only [utilityAssortmentRev_apply]
    refine Finset.measurable_sum S fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
    have hset : {u : Fin (N + 1) → ℝ | ∀ j ∈ S, u j ≤ u i} =
        ⋂ j ∈ S, {u : Fin (N + 1) → ℝ | u j ≤ u i} := by
      ext u; simp
    rw [hset]
    exact MeasurableSet.biInter S.countable_toSet fun j _ ↦
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  refine integral_saaObjective_validation_eq hK hint fun k ↦ ?_
  rw [rumExpectedRev_def, ← integral_map (hmeas k) hg_meas.aestronglyMeasurable, hmap k,
    integral_map (hmeas ⟨0, hK⟩) hg_meas.aestronglyMeasurable]

private lemma integrable_finset_sup' {X Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Finset X} (hD : D.Nonempty) {g : X → Ω → ℝ}
    (hg : ∀ x ∈ D, Integrable (g x) μ) :
    Integrable (fun ω ↦ D.sup' hD (fun x ↦ g x ω)) μ := by
  have heq : (fun ω ↦ D.sup' hD (fun x ↦ g x ω)) = D.sup' hD g := by
    ext ω; rw [Finset.sup'_apply]
  rw [heq]
  exact sup'_induction hD g (p := fun h ↦ Integrable h μ) (fun _ h₁ _ h₂ ↦ h₁.sup h₂) hg

/-- **Upward optimality bias of SAA**: for any nonempty finite family `𝒮` of feasible assortments
and `0 < K_saa` integrable samples whose expected realized revenues match
`rumExpectedRev μ r (U ⟨0, hK⟩)`, the maximum true RUM expected revenue over `𝒮` is at most the
expected maximum SAA objective over `𝒮`. -/
theorem sup_rumExpectedRev_le_integral_sup_saaObjective {N K_saa : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (hK : 0 < K_saa)
    {𝒮 : Finset (Finset (Fin (N + 1)))} (h𝒮 : 𝒮.Nonempty)
    {r : Fin (N + 1) → ℝ} {U : Fin K_saa → Ω → Fin (N + 1) → ℝ}
    (hint : ∀ S ∈ 𝒮, ∀ k : Fin K_saa, Integrable (fun ω ↦ utilityAssortmentRev r (U k ω) S) μ)
    (hmean : ∀ S ∈ 𝒮, ∀ k : Fin K_saa,
      ∫ ω, utilityAssortmentRev r (U k ω) S ∂μ = rumExpectedRev μ r (U ⟨0, hK⟩) S) :
    𝒮.sup' h𝒮 (fun S ↦ rumExpectedRev μ r (U ⟨0, hK⟩) S) ≤
      ∫ ω, 𝒮.sup' h𝒮 (fun S ↦ saaObjective r (fun k ↦ U k ω) S) ∂μ := by
  rw [sup'_le_iff]
  intro S hS
  rw [← integral_saaObjective_validation_eq hK (hint S hS) (hmean S hS)]
  exact integral_mono (integrable_saaObjective (hint S hS))
    (integrable_finset_sup' h𝒮 fun T hT ↦ integrable_saaObjective (hint T hT))
    fun ω ↦ le_sup' (fun T ↦ saaObjective r (fun k ↦ U k ω) T) hS

/-! ### 3. Ranking-Based Choice Model, Sample Aggregation, and Errata Counterexample -/

/-- Preference ranking induced by sorting utility vector `u : Fin (N + 1) → ℝ` in descending order:
`(Tuple.sortDesc u).symm`, mapping each product `i` to its rank position. -/
noncomputable def rankingOfUtility {N : ℕ} (u : Fin (N + 1) → ℝ) : Equiv.Perm (Fin (N + 1)) :=
  (Tuple.sortDesc u).symm

lemma rankingOfUtility_def {N : ℕ} (u : Fin (N + 1) → ℝ) :
    rankingOfUtility u = (Tuple.sortDesc u).symm := rfl

@[simp, grind =]
lemma rankingOfUtility_symm {N : ℕ} (u : Fin (N + 1) → ℝ) :
    (rankingOfUtility u).symm = Tuple.sortDesc u := rfl

/-- If `u j < u i`, then `rankingOfUtility u` assigns a strictly smaller rank to `i` than to `j`. -/
theorem rankingOfUtility_lt_of_lt {N : ℕ} {u : Fin (N + 1) → ℝ} {i j : Fin (N + 1)}
    (h : u j < u i) :
    rankingOfUtility u i < rankingOfUtility u j := by
  by_contra! hge
  have hanti : u (Tuple.sortDesc u (rankingOfUtility u i)) ≤
      u (Tuple.sortDesc u (rankingOfUtility u j)) :=
    Tuple.antitone_sortDesc u hge
  simp only [rankingOfUtility_def, Equiv.apply_symm_apply] at hanti
  exact not_lt_of_ge hanti h

/-- For an injective utility vector `u`, `rankingOfUtility u i < rankingOfUtility u j` holds if and
only if `u j < u i`. -/
theorem rankingOfUtility_lt_iff {N : ℕ} {u : Fin (N + 1) → ℝ} (hu : Function.Injective u)
    (i j : Fin (N + 1)) :
    rankingOfUtility u i < rankingOfUtility u j ↔ u j < u i := by
  refine ⟨fun hlt ↦ ?_, rankingOfUtility_lt_of_lt⟩
  have hle : u (Tuple.sortDesc u (rankingOfUtility u j)) ≤
      u (Tuple.sortDesc u (rankingOfUtility u i)) :=
    Tuple.antitone_sortDesc u hlt.le
  simp only [rankingOfUtility_def, Equiv.apply_symm_apply] at hle
  exact lt_of_le_of_ne hle fun heq ↦ hlt.ne' (congrArg (rankingOfUtility u) (hu heq))

/-- For an injective utility vector `u`, `rankingOfUtility u i ≤ rankingOfUtility u j` holds if and
only if `u j ≤ u i`. -/
theorem rankingOfUtility_le_iff {N : ℕ} {u : Fin (N + 1) → ℝ} (hu : Function.Injective u)
    (i j : Fin (N + 1)) :
    rankingOfUtility u i ≤ rankingOfUtility u j ↔ u j ≤ u i := by
  rw [← not_lt, rankingOfUtility_lt_iff hu, not_lt]

/-- For an injective utility vector `u`, a permutation `σ` satisfies `∀ i j, u j < u i → σ i < σ j`
if and only if `σ = rankingOfUtility u`. -/
theorem eq_rankingOfUtility_iff {N : ℕ} {u : Fin (N + 1) → ℝ} (hu : Function.Injective u)
    (σ : Equiv.Perm (Fin (N + 1))) :
    (∀ i j, u j < u i → σ i < σ j) ↔ σ = rankingOfUtility u := by
  refine ⟨fun hσ ↦ ?_, fun hEq i j hij ↦ hEq ▸ rankingOfUtility_lt_of_lt hij⟩
  have hanti : Antitone (u ∘ σ.symm) := by
    intro a b hab
    by_contra! hlt
    have hlt_rank := hσ (σ.symm b) (σ.symm a) hlt
    simp only [Equiv.apply_symm_apply] at hlt_rank
    exact not_lt_of_ge hab hlt_rank
  have hsymm : σ.symm = Tuple.sortDesc u :=
    Tuple.eq_sortDesc_iff.mpr ⟨hanti, fun _ _ _ hfab ↦ le_of_eq (hu hfab)⟩
  exact Equiv.symm_bijective.injective hsymm

/-- Uniqueness of the preference ranking induced by an injective utility vector `u`. -/
theorem existsUnique_ranking_of_injective {N : ℕ} {u : Fin (N + 1) → ℝ}
    (hu : Function.Injective u) :
    ∃! σ : Equiv.Perm (Fin (N + 1)), ∀ i j, u j < u i → σ i < σ j :=
  ⟨rankingOfUtility u, fun _ _ ↦ rankingOfUtility_lt_of_lt,
    fun σ hσ ↦ (eq_rankingOfUtility_iff hu σ).mp hσ⟩

/-- Realized revenue of assortment `S` under preference ranking `σ`: the revenue of the product in
`S` minimizing `σ`. -/
def rankingAssortmentRev {N : ℕ} (r : Fin (N + 1) → ℝ) (σ : Equiv.Perm (Fin (N + 1)))
    (S : Finset (Fin (N + 1))) : ℝ :=
  ∑ i ∈ S, if ∀ j ∈ S, σ i ≤ σ j then r i else 0

lemma rankingAssortmentRev_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σ : Equiv.Perm (Fin (N + 1)))
    (S : Finset (Fin (N + 1))) :
    rankingAssortmentRev r σ S = ∑ i ∈ S, if ∀ j ∈ S, σ i ≤ σ j then r i else 0 := rfl

@[simp, grind =]
lemma rankingAssortmentRev_apply {N : ℕ} (r : Fin (N + 1) → ℝ) (σ : Equiv.Perm (Fin (N + 1)))
    (S : Finset (Fin (N + 1))) :
    rankingAssortmentRev r σ S = ∑ i ∈ S, if ∀ j ∈ S, σ i ≤ σ j then r i else 0 := rfl

/-- Expected revenue of assortment `S` under the ranking-based choice model with rankings `σ` and
weights `lam`. -/
def rankingObjective {N K : ℕ} (r : Fin (N + 1) → ℝ) (σ : Fin K → Equiv.Perm (Fin (N + 1)))
    (lam : Fin K → ℝ) (S : Finset (Fin (N + 1))) : ℝ :=
  ∑ k : Fin K, lam k * rankingAssortmentRev r (σ k) S

lemma rankingObjective_def {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ) (S : Finset (Fin (N + 1))) :
    rankingObjective r σ lam S = ∑ k : Fin K, lam k * rankingAssortmentRev r (σ k) S := rfl

@[simp, grind =]
lemma rankingObjective_apply {N K : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ) (S : Finset (Fin (N + 1))) :
    rankingObjective r σ lam S = ∑ k : Fin K, lam k * rankingAssortmentRev r (σ k) S := rfl

/-- For an injective utility vector `u`, the realized utility revenue of `S` coincides with the
ranking revenue of `S` under `rankingOfUtility u`. -/
theorem utilityAssortmentRev_eq_rankingAssortmentRev {N : ℕ} {u : Fin (N + 1) → ℝ}
    (hu : Function.Injective u) (r : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) :
    utilityAssortmentRev r u S = rankingAssortmentRev r (rankingOfUtility u) S := by
  classical
  rw [utilityAssortmentRev_apply, rankingAssortmentRev_def]
  refine sum_congr rfl fun i _ ↦ if_congr ?_ rfl rfl
  exact forall₂_congr fun j _ ↦ (rankingOfUtility_le_iff hu i j).symm

/-- Empirical proportion of utility samples `U : Fin K_saa → Fin (N + 1) → ℝ` that map to
preference ranking `τ`. -/
noncomputable def empiricalRankingProp {N K_saa : ℕ} (U : Fin K_saa → Fin (N + 1) → ℝ)
    (τ : Equiv.Perm (Fin (N + 1))) : ℝ :=
  (K_saa : ℝ)⁻¹ * ({m : Fin K_saa | ∀ i j, U m j < U m i → τ i < τ j}.ncard : ℝ)

lemma empiricalRankingProp_def {N K_saa : ℕ} (U : Fin K_saa → Fin (N + 1) → ℝ)
    (τ : Equiv.Perm (Fin (N + 1))) :
    empiricalRankingProp U τ =
      (K_saa : ℝ)⁻¹ * ({m : Fin K_saa | ∀ i j, U m j < U m i → τ i < τ j}.ncard : ℝ) := rfl

@[simp, grind =]
lemma empiricalRankingProp_apply {N K_saa : ℕ} (U : Fin K_saa → Fin (N + 1) → ℝ)
    (τ : Equiv.Perm (Fin (N + 1))) :
    empiricalRankingProp U τ =
      (K_saa : ℝ)⁻¹ * ({m : Fin K_saa | ∀ i j, U m j < U m i → τ i < τ j}.ncard : ℝ) := rfl

/-- Bridge from `empiricalRankingProp` to `Finset.card` of `Finset.univ.filter`. -/
theorem empiricalRankingProp_eq_card_filter {N K_saa : ℕ} (U : Fin K_saa → Fin (N + 1) → ℝ)
    (τ : Equiv.Perm (Fin (N + 1)))
    [DecidablePred fun m : Fin K_saa ↦ ∀ i j, U m j < U m i → τ i < τ j] :
    empiricalRankingProp U τ =
      (K_saa : ℝ)⁻¹ *
        (#(univ.filter fun m : Fin K_saa ↦ ∀ i j, U m j < U m i → τ i < τ j) : ℝ) := by
  rw [empiricalRankingProp_def, ← Set.ncard_coe_finset]
  simp

/-- Every empirical ranking proportion is nonnegative. -/
theorem empiricalRankingProp_nonneg {N K_saa : ℕ} (U : Fin K_saa → Fin (N + 1) → ℝ)
    (τ : Equiv.Perm (Fin (N + 1))) :
    0 ≤ empiricalRankingProp U τ := by
  rw [empiricalRankingProp_def]
  positivity

/-- When all sample utility vectors `U m` are injective, `empiricalRankingProp U τ` equals
`(K_saa : ℝ)⁻¹` times the count of samples with `rankingOfUtility (U m) = τ`. -/
theorem empiricalRankingProp_eq_of_injective {N K_saa : ℕ} {U : Fin K_saa → Fin (N + 1) → ℝ}
    (hU : ∀ m, Function.Injective (U m)) (τ : Equiv.Perm (Fin (N + 1))) :
    empiricalRankingProp U τ =
      (K_saa : ℝ)⁻¹ * (#(univ.filter fun m : Fin K_saa ↦ rankingOfUtility (U m) = τ) : ℝ) := by
  rw [empiricalRankingProp_def, ← Set.ncard_coe_finset]
  congr 3
  ext m
  simp [eq_rankingOfUtility_iff (hU m) τ, eq_comm]

/-- Given `0 < K_saa` injective utility samples aggregated onto an injective array
`σ : Fin K → Perm` covering `{rankingOfUtility (U m) | m}`, the empirical proportions
`empiricalRankingProp U (σ k)` sum to `1`. -/
theorem sum_empiricalRankingProp_eq_one {N K_saa K : ℕ} (hK : 0 < K_saa)
    {U : Fin K_saa → Fin (N + 1) → ℝ} (hU : ∀ m, Function.Injective (U m))
    {σ : Fin K → Equiv.Perm (Fin (N + 1))} (hσ_inj : Function.Injective σ)
    (hcover : ∀ m : Fin K_saa, ∃ k : Fin K, σ k = rankingOfUtility (U m)) :
    ∑ k : Fin K, empiricalRankingProp U (σ k) = 1 := by
  have hK_ne : (K_saa : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp only [empiricalRankingProp_eq_of_injective hU, ← mul_sum]
  have hpart :
      ∑ k : Fin K, (#(univ.filter fun m : Fin K_saa ↦ rankingOfUtility (U m) = σ k) : ℝ) =
        (K_saa : ℝ) := by
    norm_cast
    have hcard := card_biUnion (s := (univ : Finset (Fin K)))
      (t := fun k ↦ univ.filter fun m : Fin K_saa ↦ rankingOfUtility (U m) = σ k)
      fun k₁ _ k₂ _ hk ↦ disjoint_left.mpr fun m hk₁ hk₂ ↦ by
        simp only [mem_filter, mem_univ, true_and] at hk₁ hk₂
        exact hk (hσ_inj (hk₁.symm.trans hk₂))
    have hunion : univ.biUnion
        (fun k : Fin K ↦ univ.filter fun m : Fin K_saa ↦ rankingOfUtility (U m) = σ k) = univ := by
      ext m
      simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ by
        obtain ⟨k, hk⟩ := hcover m
        exact ⟨k, hk.symm⟩⟩
    rw [hunion, card_fin] at hcard
    exact hcard.symm
  rw [hpart, inv_mul_cancel₀ hK_ne]

/-- **Exact equivalence of `(prob:saa)` and `(prob:ranking)`**: given injective utility samples
`U : Fin K_saa → Fin (N + 1) → ℝ` aggregated onto an injective array `σ : Fin K → Perm` covering
`{rankingOfUtility (U m) | m}`, `saaObjective r U S` equals `rankingObjective` with weights
`fun k ↦ empiricalRankingProp U (σ k)`. -/
theorem saaObjective_eq_rankingObjective {N K_saa K : ℕ}
    {U : Fin K_saa → Fin (N + 1) → ℝ} (hU : ∀ m, Function.Injective (U m))
    {σ : Fin K → Equiv.Perm (Fin (N + 1))} (hσ_inj : Function.Injective σ)
    (hcover : ∀ m : Fin K_saa, ∃ k : Fin K, σ k = rankingOfUtility (U m))
    (r : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) :
    saaObjective r U S =
      rankingObjective r σ (fun k ↦ empiricalRankingProp U (σ k)) S := by
  classical
  simp only [saaObjective_def, rankingObjective_def, empiricalRankingProp_eq_of_injective hU]
  have hrew : ∑ m : Fin K_saa, utilityAssortmentRev r (U m) S =
      ∑ k : Fin K, (#(univ.filter fun m : Fin K_saa ↦ rankingOfUtility (U m) = σ k) : ℝ) *
        rankingAssortmentRev r (σ k) S := by
    have hunion : (univ : Finset (Fin K_saa)) =
        univ.biUnion (fun k : Fin K ↦ univ.filter fun m ↦ rankingOfUtility (U m) = σ k) := by
      ext m
      simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
      obtain ⟨k, hk⟩ := hcover m
      exact ⟨k, hk.symm⟩
    have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin K)))
        (fun k : Fin K ↦ univ.filter fun m : Fin K_saa ↦ rankingOfUtility (U m) = σ k) :=
      fun k₁ _ k₂ _ hk ↦ disjoint_left.mpr fun m hk₁ hk₂ ↦ by
        simp only [mem_filter, mem_univ, true_and] at hk₁ hk₂
        exact hk (hσ_inj (hk₁.symm.trans hk₂))
    conv_lhs => rw [hunion]
    rw [sum_biUnion hdisj]
    refine sum_congr rfl fun k _ ↦ ?_
    have hterm : ∀ m ∈ univ.filter (fun m : Fin K_saa ↦ rankingOfUtility (U m) = σ k),
        utilityAssortmentRev r (U m) S = rankingAssortmentRev r (σ k) S := fun m hm ↦ by
      simp only [mem_filter, mem_univ, true_and] at hm
      rw [utilityAssortmentRev_eq_rankingAssortmentRev (hU m), hm]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  rw [hrew, mul_sum]
  refine sum_congr rfl fun k _ ↦ by ring

/-- The `ℓ`-th most preferred product under ranking `σ` (`i_{k,ℓ}` in 0-based `Fin (N + 1)`
indexing): `σ.symm ℓ`. -/
def sortedProduct {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (ℓ : Fin (N + 1)) : Fin (N + 1) :=
  σ.symm ℓ

lemma sortedProduct_def {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (ℓ : Fin (N + 1)) :
    sortedProduct σ ℓ = σ.symm ℓ := rfl

@[simp, grind =]
lemma apply_sortedProduct {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (ℓ : Fin (N + 1)) :
    σ (sortedProduct σ ℓ) = ℓ :=
  σ.apply_symm_apply ℓ

@[simp, grind =]
lemma sortedProduct_apply {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (i : Fin (N + 1)) :
    sortedProduct σ (σ i) = i :=
  σ.symm_apply_apply i

/-- `sortedProduct σ` is a bijection (and in particular injective). -/
theorem sortedProduct_injective {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    Function.Injective (sortedProduct σ) :=
  σ.symm.injective

/-- Preference ranks strictly increase with the sorted index `ℓ`:
`StrictMono (fun ℓ ↦ σ (sortedProduct σ ℓ))`. -/
theorem strictMono_apply_sortedProduct {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    StrictMono (fun ℓ : Fin (N + 1) ↦ σ (sortedProduct σ ℓ)) := by
  intro ℓ₁ ℓ₂ hlt
  simpa using hlt

/-- Number of products strictly preferred to the no-purchase option `Fin.last N` under ranking `σ`
($L_k$): `(σ (Fin.last N)).val`. -/
def numPreferred {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) : ℕ :=
  (σ (Fin.last N)).val

lemma numPreferred_def {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    numPreferred σ = (σ (Fin.last N)).val := rfl

lemma numPreferred_eq_val {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    numPreferred σ = (σ (Fin.last N)).val := rfl

/-- `numPreferred σ` is at most `N`. -/
theorem numPreferred_le {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    numPreferred σ ≤ N :=
  Nat.le_of_lt_succ (σ (Fin.last N)).isLt

/-- `numPreferred σ` equals the exact cardinality of products `i` strictly preferred to
`Fin.last N` (`σ i < σ (Fin.last N)`). -/
theorem numPreferred_eq_card_filter {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    numPreferred σ = #(univ.filter fun i : Fin (N + 1) ↦ σ i < σ (Fin.last N)) := by
  have himg : (univ.filter fun i : Fin (N + 1) ↦ σ i < σ (Fin.last N)).image σ =
      Iio (σ (Fin.last N)) := by
    ext ℓ
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Iio]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hℓ ↦ ⟨σ.symm ℓ, by simpa using hℓ, by simp⟩⟩
  rw [← card_image_of_injective _ σ.injective, himg, Fin.card_Iio, numPreferred_def]

/-- The sorted product at 0-based index `numPreferred σ` (corresponding to 1-based $i_{k,L_k+1}$)
is the no-purchase option `Fin.last N`. -/
theorem sortedProduct_numPreferred {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    sortedProduct σ ⟨numPreferred σ, (σ (Fin.last N)).isLt⟩ = Fin.last N := by
  have hfin : (⟨numPreferred σ, (σ (Fin.last N)).isLt⟩ : Fin (N + 1)) = σ (Fin.last N) :=
    Fin.ext rfl
  rw [hfin, sortedProduct_apply]

/-- Every sorted product at index `ℓ < numPreferred σ` is a real product (`≠ Fin.last N`). -/
theorem sortedProduct_ne_last_of_lt_numPreferred {N : ℕ} (σ : Equiv.Perm (Fin (N + 1)))
    {ℓ : Fin (N + 1)} (hℓ : ℓ.val < numPreferred σ) :
    sortedProduct σ ℓ ≠ Fin.last N := by
  intro hEq
  have h := congrArg (fun j ↦ (σ j).val) hEq
  simp only [apply_sortedProduct, ← numPreferred_def] at h
  exact hℓ.ne h

/-- Prefix indexing of the `numPreferred σ + 1` products not less preferred than the no-purchase
option (`i_{k,1}, …, i_{k,L_k+1}`). -/
def prefProduct {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (ℓ : Fin (numPreferred σ + 1)) :
    Fin (N + 1) :=
  sortedProduct σ ⟨ℓ.val, Nat.lt_of_lt_of_le ℓ.isLt (Nat.succ_le_succ (numPreferred_le σ))⟩

lemma prefProduct_def {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (ℓ : Fin (numPreferred σ + 1)) :
    prefProduct σ ℓ =
      sortedProduct σ ⟨ℓ.val, Nat.lt_of_lt_of_le ℓ.isLt (Nat.succ_le_succ (numPreferred_le σ))⟩ :=
  rfl

@[simp, grind =]
lemma apply_prefProduct_val {N : ℕ} (σ : Equiv.Perm (Fin (N + 1)))
    (ℓ : Fin (numPreferred σ + 1)) :
    (σ (prefProduct σ ℓ)).val = ℓ.val := by
  simp [prefProduct_def]

/-- The last element of `prefProduct σ` (`Fin.last (numPreferred σ)`) is `Fin.last N`. -/
theorem prefProduct_last {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    prefProduct σ (Fin.last (numPreferred σ)) = Fin.last N := by
  rw [prefProduct_def]
  have hEq : (⟨(Fin.last (numPreferred σ)).val,
      Nat.lt_of_lt_of_le (Fin.last (numPreferred σ)).isLt
        (Nat.succ_le_succ (numPreferred_le σ))⟩ : Fin (N + 1)) = σ (Fin.last N) :=
    Fin.ext rfl
  rw [hEq, sortedProduct_apply]

/-- `prefProduct σ` is injective on `Fin (numPreferred σ + 1)`. -/
theorem prefProduct_injective {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    Function.Injective (prefProduct σ) := by
  intro a b hab
  ext
  have h := congrArg (fun j ↦ (σ j).val) hab
  simpa [apply_prefProduct_val] using h

/-- Every strictly preferred prefix product `prefProduct σ ℓ.castSucc` (`ℓ : Fin (numPreferred σ)`)
is distinct from the no-purchase option `Fin.last N`. -/
@[simp]
theorem prefProduct_castSucc_ne_last {N : ℕ} (σ : Equiv.Perm (Fin (N + 1)))
    (ℓ : Fin (numPreferred σ)) :
    prefProduct σ ℓ.castSucc ≠ Fin.last N := by
  rw [prefProduct_def]
  exact sortedProduct_ne_last_of_lt_numPreferred σ ℓ.isLt

/-- Unique rank-minimizer formula for `rankingAssortmentRev` on any nonempty `S`: there is a unique
`i* ∈ S` minimizing `σ`, namely `sortedProduct σ ((S.image σ).min' (hS.image σ))`, and
`rankingAssortmentRev r σ S = r i*`. -/
theorem rankingAssortmentRev_eq_min {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σ : Equiv.Perm (Fin (N + 1))) {S : Finset (Fin (N + 1))} (hS : S.Nonempty) :
    let ℓStar := (S.image σ).min' (hS.image σ)
    sortedProduct σ ℓStar ∈ S ∧
      (∀ j ∈ S, ℓStar ≤ σ j) ∧
      rankingAssortmentRev r σ S = r (sortedProduct σ ℓStar) := by
  intro ℓStar
  have hmem_img : ℓStar ∈ S.image σ := min'_mem (S.image σ) (hS.image σ)
  obtain ⟨i₀, hi₀S, hi₀Eq⟩ := mem_image.mp hmem_img
  have hiStar : sortedProduct σ ℓStar = i₀ := by
    rw [← hi₀Eq, sortedProduct_apply]
  have hiStarS : sortedProduct σ ℓStar ∈ S := hiStar ▸ hi₀S
  have hle : ∀ j ∈ S, ℓStar ≤ σ j := fun j hj ↦
    min'_le (S.image σ) (σ j) (mem_image_of_mem σ hj)
  refine ⟨hiStarS, hle, ?_⟩
  rw [rankingAssortmentRev_def, sum_eq_single (sortedProduct σ ℓStar)]
  · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot fun j hj ↦ by simpa using hle j hj)]
  · intro i hi hne
    rw [ite_eq_right_iff]
    intro hall
    exfalso
    have h1 : σ i ≤ ℓStar := by simpa using hall (sortedProduct σ ℓStar) hiStarS
    have h2 : ℓStar ≤ σ i := hle i hi
    exact hne (σ.injective (le_antisymm h1 h2 ▸ (apply_sortedProduct σ ℓStar).symm))
  · exact fun hnot ↦ False.elim (hnot hiStarS)

/-- **WLOG justification for Assumption 2 (`1 ≤ numPreferred σ`)**: if `numPreferred σ = 0`,
`r (Fin.last N) = 0`, and `Fin.last N ∈ S`, then `rankingAssortmentRev r σ S = 0`. -/
theorem rankingAssortmentRev_eq_zero_of_numPreferred_eq_zero {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σ : Equiv.Perm (Fin (N + 1))} {S : Finset (Fin (N + 1))}
    (hL : numPreferred σ = 0) (hr0 : r (Fin.last N) = 0) (hS : Fin.last N ∈ S) :
    rankingAssortmentRev r σ S = 0 := by
  have hne : S.Nonempty := ⟨Fin.last N, hS⟩
  have hσlast : σ (Fin.last N) = 0 := Fin.ext hL
  obtain ⟨_, hle, hrev⟩ := rankingAssortmentRev_eq_min r σ hne
  have hle0 : (S.image σ).min' (hne.image σ) ≤ 0 := by
    simpa [hσlast] using hle (Fin.last N) hS
  have hmin0 : (S.image σ).min' (hne.image σ) = 0 := Fin.ext (Nat.eq_zero_of_le_zero hle0)
  have hlast : sortedProduct σ ((S.image σ).min' (hne.image σ)) = Fin.last N := by
    rw [hmin0, ← hσlast, sortedProduct_apply]
  rw [hrev, hlast, hr0]

/-- Filtering out rankings with `numPreferred (σ k) = 0` preserves `rankingObjective` on every
assortment `S` (`Fin.last N ∈ S`) whenever `r (Fin.last N) = 0`. -/
theorem rankingObjective_sum_filter_one_le_numPreferred {N K : ℕ} {r : Fin (N + 1) → ℝ}
    (hr0 : r (Fin.last N) = 0) (σ : Fin K → Equiv.Perm (Fin (N + 1))) (lam : Fin K → ℝ)
    {S : Finset (Fin (N + 1))} (hS : Fin.last N ∈ S) :
    rankingObjective r σ lam S =
      ∑ k ∈ univ.filter (fun k : Fin K ↦ 1 ≤ numPreferred (σ k)),
        lam k * rankingAssortmentRev r (σ k) S := by
  rw [rankingObjective_def,
    ← sum_filter_add_sum_filter_not univ (fun k : Fin K ↦ 1 ≤ numPreferred (σ k))]
  suffices ∑ k ∈ univ.filter (fun k : Fin K ↦ ¬ 1 ≤ numPreferred (σ k)),
      lam k * rankingAssortmentRev r (σ k) S = 0 by linarith
  refine sum_eq_zero fun k hk ↦ ?_
  simp only [mem_filter, mem_univ, true_and, not_le, Nat.lt_one_iff] at hk
  rw [rankingAssortmentRev_eq_zero_of_numPreferred_eq_zero hk hr0 hS, mul_zero]

/-- Inverse-rank count `(σ.symm (Fin.last N)).val`, corresponding to the literal expression
$\sigma_k^{-1}(N+1) - 1$ in 1-based indexing from `2_preliminaries.tex:75`. -/
def invRankCount {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) : ℕ :=
  (σ.symm (Fin.last N)).val

lemma invRankCount_def {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    invRankCount σ = (σ.symm (Fin.last N)).val := rfl

@[simp, grind =]
lemma invRankCount_eq_val {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    invRankCount σ = (σ.symm (Fin.last N)).val := rfl

/-- `invRankCount σ` is at most `N`. -/
theorem invRankCount_le {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) :
    invRankCount σ ≤ N :=
  Nat.le_of_lt_succ (σ.symm (Fin.last N)).isLt

/-- Truncated MIP feasibility for a single ranking `σ` when keeping only the first `L` sorted
positions (`0 ≤ ℓ < L`), corresponding to `(prob:misic_no_extra)` with cutoff parameter `L`. -/
def IsTruncatedMipYFeasible {N : ℕ} (σ : Equiv.Perm (Fin (N + 1))) (L : ℕ) (hL : L ≤ N)
    (x : Fin N → ℝ) (y : Fin L → ℝ) : Prop :=
  (∑ ℓ : Fin L, y ℓ ≤ 1) ∧
    (∀ ℓ : Fin L,
      (∀ i : Fin N, sortedProduct σ ⟨ℓ.val, by omega⟩ = i.castSucc →
        x i ≤ ∑ ℓ' ∈ Iic ℓ, y ℓ' ∧ y ℓ ≤ x i) ∧
      (sortedProduct σ ⟨ℓ.val, by omega⟩ = Fin.last N →
        1 ≤ ∑ ℓ' ∈ Iic ℓ, y ℓ' ∧ y ℓ ≤ 1) ∧
      0 ≤ y ℓ)

/-- **Concrete `Fin 4` (`N = 3`) errata counterexample for `invRankCount`**: there exist revenues
`r : Fin 4 → ℝ` satisfying `IsAssortmentRevenue r` and a ranking `σ₁ : Equiv.Perm (Fin 4)` with
both `1 ≤ numPreferred σ₁` and `1 ≤ invRankCount σ₁` such that:
1. `sortedProduct σ₁ ⟨invRankCount σ₁, ...⟩ ≠ Fin.last 3` (violating $i_{1,L_1+1} = N+1$),
2. the maximum true assortment revenue `rankingAssortmentRev r σ₁ S` over assortments `S`
   (`Fin.last 3 ∈ S`) is `100`, whereas
3. every binary vector `x : Fin 3 → ℝ` (`x i ∈ {0, 1}`) and truncated
   `y : Fin (invRankCount σ₁) → ℝ` satisfying `IsTruncatedMipYFeasible` achieves objective at most
   `10` (attained at `10`). -/
theorem exists_invRankCount_truncation_strict_suboptimal_fin4 :
    ∃ (r : Fin 4 → ℝ) (σ₁ : Equiv.Perm (Fin 4)),
      IsAssortmentRevenue r ∧
      1 ≤ numPreferred σ₁ ∧
      1 ≤ invRankCount σ₁ ∧
      sortedProduct σ₁ ⟨invRankCount σ₁, (σ₁.symm (Fin.last 3)).isLt⟩ ≠ Fin.last 3 ∧
      (∃ S : Finset (Fin 4), IsAssortment S ∧ rankingAssortmentRev r σ₁ S = 100) ∧
      (∀ S : Finset (Fin 4), IsAssortment S → rankingAssortmentRev r σ₁ S ≤ 100) ∧
      (∃ (x : Fin 3 → ℝ) (y : Fin (invRankCount σ₁) → ℝ),
        (∀ i, x i = 0 ∨ x i = 1) ∧
        IsTruncatedMipYFeasible σ₁ (invRankCount σ₁) (invRankCount_le σ₁) x y ∧
        (∑ ℓ : Fin (invRankCount σ₁),
          r (sortedProduct σ₁ ⟨ℓ.val, Nat.lt_succ_of_lt
            (Nat.lt_of_lt_of_le ℓ.isLt (invRankCount_le σ₁))⟩) * y ℓ) = 10) ∧
      (∀ (x : Fin 3 → ℝ) (y : Fin (invRankCount σ₁) → ℝ),
        (∀ i, x i = 0 ∨ x i = 1) →
        IsTruncatedMipYFeasible σ₁ (invRankCount σ₁) (invRankCount_le σ₁) x y →
        (∑ ℓ : Fin (invRankCount σ₁),
          r (sortedProduct σ₁ ⟨ℓ.val, Nat.lt_succ_of_lt
            (Nat.lt_of_lt_of_le ℓ.isLt (invRankCount_le σ₁))⟩) * y ℓ) ≤ 10) := by
  let r : Fin 4 → ℝ := ![10, 1, 100, 0]
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) (2 : Fin 4) *
    Equiv.swap (1 : Fin 4) (3 : Fin 4)
  have hσ2 : σ₁ 2 = 1 := by decide
  have hσ3 : σ₁ 3 = 2 := by decide
  have hsp0 : sortedProduct σ₁ 0 = 0 := by decide
  have hsp1 : sortedProduct σ₁ 1 = 2 := by decide
  have hinv : invRankCount σ₁ = 1 := by decide
  refine ⟨r, σ₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i; fin_cases i <;> simp [r]
    · simp [r, Fin.last]
  · have hnum : numPreferred σ₁ = 2 := by decide
    omega
  · omega
  · have hidx : (⟨invRankCount σ₁, (σ₁.symm (Fin.last 3)).isLt⟩ : Fin 4) = 1 := Fin.ext hinv
    rw [hidx, hsp1]
    decide
  · refine ⟨{2, 3}, by simp [IsAssortment, Fin.last], ?_⟩
    have hdisj : (2 : Fin 4) ≠ 3 := by decide
    rw [rankingAssortmentRev_def, sum_pair hdisj]
    have h2 : ∀ j ∈ ({2, 3} : Finset (Fin 4)), σ₁ 2 ≤ σ₁ j := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl <;> [exact le_rfl; simp [hσ2, hσ3]]
    have h3 : ¬ ∀ j ∈ ({2, 3} : Finset (Fin 4)), σ₁ 3 ≤ σ₁ j := by
      intro hall
      have := hall 2 (by simp)
      simp [hσ2, hσ3] at this
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h2),
      ite_eq_right_iff.mpr fun ha ↦ False.elim (h3 ha)]
    simp [r]
  · intro S hS
    obtain ⟨_, _, hrev⟩ := rankingAssortmentRev_eq_min r σ₁ hS.nonempty
    rw [hrev]
    generalize sortedProduct σ₁ ((S.image σ₁).min' _) = j
    fin_cases j <;> norm_num [r]
  · let ℓ₀ : Fin (invRankCount σ₁) := ⟨0, by omega⟩
    have huniv : (univ : Finset (Fin (invRankCount σ₁))) = {ℓ₀} := by
      ext ℓ
      simp only [mem_univ, mem_singleton, true_iff]
      exact Fin.ext (by omega)
    refine ⟨![1, 0, 0], fun _ ↦ 1, fun i ↦ by fin_cases i <;> simp, ?_, ?_⟩
    · refine ⟨by rw [huniv, sum_singleton], fun ℓ ↦ ?_⟩
      have hℓeq : ℓ = ℓ₀ := Fin.ext (by omega)
      subst hℓeq
      have hidx0 : (⟨ℓ₀.val, by omega⟩ : Fin 4) = 0 := rfl
      refine ⟨fun i hi ↦ ?_, fun hi ↦ ?_, by norm_num⟩
      · rw [hidx0, hsp0] at hi
        have hi0 : i = 0 := Fin.castSucc_injective 3 hi.symm
        subst hi0
        have hIic : Iic ℓ₀ = {ℓ₀} := by
          ext m
          simp only [mem_Iic, mem_singleton]
          exact ⟨fun _ ↦ Fin.ext (by omega), fun h ↦ h.le⟩
        rw [hIic, sum_singleton]
        norm_num
      · rw [hidx0, hsp0] at hi
        exact absurd hi (by decide)
    · rw [huniv, sum_singleton]
      have hidx0 : (⟨ℓ₀.val, Nat.lt_succ_of_lt
          (Nat.lt_of_lt_of_le ℓ₀.isLt (invRankCount_le σ₁))⟩ : Fin 4) = 0 := rfl
      rw [hidx0, hsp0]
      norm_num [r]
  · intro x y _ hfeas
    obtain ⟨hsum, hcon⟩ := hfeas
    let ℓ₀ : Fin (invRankCount σ₁) := ⟨0, by omega⟩
    have huniv : (univ : Finset (Fin (invRankCount σ₁))) = {ℓ₀} := by
      ext ℓ
      simp only [mem_univ, mem_singleton, true_iff]
      exact Fin.ext (by omega)
    rw [huniv, sum_singleton] at hsum ⊢
    have hy0 : 0 ≤ y ℓ₀ := (hcon ℓ₀).2.2
    have hidx0 : (⟨ℓ₀.val, Nat.lt_succ_of_lt
        (Nat.lt_of_lt_of_le ℓ₀.isLt (invRankCount_le σ₁))⟩ : Fin 4) = 0 := rfl
    rw [hidx0, hsp0]
    have hr0 : r 0 = 10 := by simp [r]
    rw [hr0]
    linarith

end Papers.arxiv_2510_00850
