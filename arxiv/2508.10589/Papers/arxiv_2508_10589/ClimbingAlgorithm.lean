module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Gabriele Loli, Marco
   Veneroni, "On the computation of the infinity Wasserstein distance and the Wasserstein
   Projection Problem", arXiv:2508.10589v1, https://arxiv.org/abs/2508.10589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10589.DiscreteTransport
public import Papers.arxiv_2508_10589.NearbyFlow
public import Papers.arxiv_2508_10589.ProjectionProblem
public import Papers.arxiv_2508_10589.TruncatedProjection

/-!
# The Climbing Algorithm, Counterexample, and Grid Models

This module formalizes Section 4 of Auricchio, Loli, and Veneroni, *On the computation of the
infinity Wasserstein distance and the Wasserstein Projection Problem* (`arXiv:2508.10589v1`),
developing the Climbing Algorithm, a four-point counterexample to threshold-image search under the
complementary cost utility, and the pixel-grid and padded-projection models.

## Main declarations

1. **Climbing Algorithm (`nearbyMaxMass`, `climbingSearch`, `climbingSearchTol`)**:
   - Exact saturation search `climbingSearch` and tolerance-stopping loops `climbingSearchTol` /
     `climbingSearchTolWhile` over finite threshold lists.
   - Soundness, completeness, and attainment of `minSaturationThreshold` on strictly ascending
     nonnegative lists, plus guaranteed exactness on `costImageList c` for `constUtility`.
   - Sufficient conditions for tolerance-stopping exactness and explicit `Fin 2` witnesses for the
     `δ = 0` non-stopping and large-`δ` premature-stopping edge cases.
2. **Four-point counterexample for `compCostUtility`**:
   - `counterFourSet`, `counterFourMu`, `counterFourNu`, `counterFourCost`, showing that
     `minSaturationThreshold = 19 / 10` lies outside the ground-cost image, so cost-image search
     cannot return the minimal saturation threshold.
3. **Pixel-grid and padded-projection structures**:
   - `pixelCoord`, `pixelGridCost`, `paddedPixelCoord`, `paddedPixelCost`, `padMeasureWithOffset`,
     `padImageMeasure`, and `projGridBound`.
   - Nonemptiness of `upperBoundedProbSet (projGridBound (padImageMeasure μ) θ)` for `1 / 4 ≤ θ`
     and `1 ≤ N`, `minSaturationThreshold_constUtility_cost_eq_sInf_upperBoundedProbSet`, plus the
     positive lower bound `(N : ℝ)⁻¹ ≤ minSaturationThreshold` (and on `W_∞`-projections) for
     `0 < θ < 1`.

## Source correspondence

- `main.tex` (Section 4, lines 1522–1684):
  - Section 4.1 (Algorithm 1, lines 1532–1576): `climbingSearch`, `climbingSearchTol`,
    `climbingSearchTolWhile`.
  - Section 4.1 (`main.tex:1550`): four-point counterexample under complementary cost utility.
  - Section 4.2–4.3 (Eq. (29), lines 1579–1684): pixel grid metric, `N/2` zero-padding,
    projection constraint set `K_{θ,μ}`, and `1/N` minimal positive threshold bound.

## Formalization notes

- At `main.tex:1550`, the paper remarks that when `T` is the image
  of `c`, the Climbing Algorithm always returns `τ_s(μ, ν)`. While this holds for `constUtility`
  (`minSaturationThreshold_constUtility_mem_range`, `climbingSearch_costImageList_constUtility`),
  it fails for `compCostUtility`: on `{-1, 0, 1/10, 11/10} ⊂ ℝ` with
  `μ = (1/2) δ_0 + (1/2) δ_{11/10}` and `ν = (1/2) δ_{-1} + (1/2) δ_{1/10}`,
  `minSaturationThreshold = 19 / 10` lies outside `Im(c) = {0, 1/10, 1, 11/10, 21/10}`
  (`minSaturationThreshold_counterFour`, `nineteen_tenths_notMem_range_counterFourCost`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2508_10589

/-! ### 1. Optimal nearby-flow mass and the Climbing Algorithm -/

section ClimbingAlgorithm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The supremal total mass `sup {matrixMass η | IsMaxNearbyFlow c t s μ ν η}` attained over
optimal nearby flows for threshold `t`, utility `s`, and marginal upper bounds `μ, ν`. -/
def nearbyMaxMass (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) : ℝ :=
  sSup (matrixMass '' {η | IsMaxNearbyFlow c t s μ ν η})

/-- Definitional equation for `nearbyMaxMass`. -/
theorem nearbyMaxMass_def (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    nearbyMaxMass c t s μ ν = sSup (matrixMass '' {η | IsMaxNearbyFlow c t s μ ν η}) := rfl

private lemma continuous_matrixMass : Continuous (matrixMass : (ι → κ → ℝ) → ℝ) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_apply j).comp (continuous_apply i)

private lemma isCompact_setOf_isMaxNearbyFlow (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) :
    IsCompact {η : ι → κ → ℝ | IsMaxNearbyFlow c t s μ ν η} := by
  have heq : {η : ι → κ → ℝ | IsMaxNearbyFlow c t s μ ν η} =
      {η | IsNearbyFlow c t μ ν η} ∩
        {η | nearbyObjective c t s η = nearbyMaxValue c t s μ ν} := by
    ext η; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isMaxNearbyFlow_iff]
    exact ⟨fun ⟨hη, hopt⟩ ↦ ⟨hη, IsMaxNearbyFlow.nearbyObjective_eq ⟨hη, hopt⟩⟩,
      fun ⟨hη, heq⟩ ↦ ⟨hη, fun η' hη' ↦ heq ▸ nearbyObjective_le_nearbyMaxValue hη'⟩⟩
  rw [heq]
  exact (isCompact_setOf_isNearbyFlow c t μ ν).inter_right
    (isClosed_eq (continuous_nearbyObjective c t s) continuous_const)

/-- Attainment of `nearbyMaxMass` by an optimal nearby flow for nonnegative `μ, ν`. -/
theorem exists_isMaxNearbyFlow_matrixMass_eq_nearbyMaxMass (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    ∃ η, IsMaxNearbyFlow c t s μ ν η ∧ matrixMass η = nearbyMaxMass c t s μ ν := by
  have hne : {η : ι → κ → ℝ | IsMaxNearbyFlow c t s μ ν η}.Nonempty :=
    exists_isMaxNearbyFlow c t s hμ hν
  have hcomp := (isCompact_setOf_isMaxNearbyFlow c t s μ ν).image continuous_matrixMass
  obtain ⟨η, hη, hmax⟩ := (isCompact_setOf_isMaxNearbyFlow c t s μ ν).exists_isMaxOn hne
    continuous_matrixMass.continuousOn
  refine ⟨η, hη, le_antisymm (le_csSup hcomp.bddAbove ⟨η, hη, rfl⟩)
    (csSup_le (hne.image _) ?_)⟩
  rintro _ ⟨η', hη', rfl⟩; exact isMaxOn_iff.1 hmax η' hη'

/-- Any optimal nearby flow has total mass at most `nearbyMaxMass`. -/
theorem matrixMass_le_nearbyMaxMass {c : ι → κ → ℝ} {t : ℝ} {s : ι → κ → ℝ} {μ : ι → ℝ}
    {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsMaxNearbyFlow c t s μ ν η) :
    matrixMass η ≤ nearbyMaxMass c t s μ ν :=
  le_csSup ((isCompact_setOf_isMaxNearbyFlow c t s μ ν).image continuous_matrixMass).bddAbove
    ⟨η, hη, rfl⟩

/-- When `μ` is a weight vector and `ν` is nonnegative, `nearbyMaxMass ≤ 1`. -/
theorem nearbyMaxMass_le_one (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) : nearbyMaxMass c t s μ ν ≤ 1 := by
  obtain ⟨η, hη, heq⟩ := exists_isMaxNearbyFlow_matrixMass_eq_nearbyMaxMass c t s hμ.nonneg hν
  rw [← heq, matrixMass_def]; exact hη.isNearbyFlow.sum_le_one hμ

/-- When `μ` and `ν` are nonnegative, `0 ≤ nearbyMaxMass`. -/
theorem nearbyMaxMass_nonneg (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) : 0 ≤ nearbyMaxMass c t s μ ν := by
  obtain ⟨η, hη, heq⟩ := exists_isMaxNearbyFlow_matrixMass_eq_nearbyMaxMass c t s hμ hν
  rw [← heq, matrixMass_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hη.isNearbyFlow.nonneg i j

/-- Characterization of unit-mass optimal nearby flows via `nearbyMaxMass = 1`. -/
theorem nearbyMaxMass_eq_one_iff (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) :
    nearbyMaxMass c t s μ ν = 1 ↔ ∃ η, IsMaxNearbyFlow c t s μ ν η ∧ matrixMass η = 1 := by
  refine ⟨fun heq ↦ ?_, fun ⟨η, hη, hmass⟩ ↦
    le_antisymm (nearbyMaxMass_le_one c t s hμ hν) (hmass ▸ matrixMass_le_nearbyMaxMass hη)⟩
  obtain ⟨η, hη, hmass⟩ := exists_isMaxNearbyFlow_matrixMass_eq_nearbyMaxMass c t s hμ.nonneg hν
  exact ⟨η, hη, hmass.trans heq⟩

/-- Under `constUtility`, `nearbyMaxMass` coincides with `nearbyMaxValue`. -/
theorem nearbyMaxMass_constUtility_eq (c : ι → κ → ℝ) (t : ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    nearbyMaxMass c t constUtility μ ν = nearbyMaxValue c t constUtility μ ν := by
  obtain ⟨η, hη, hmass⟩ := exists_isMaxNearbyFlow_matrixMass_eq_nearbyMaxMass c t constUtility hμ hν
  rw [← hmass, ← hη.nearbyObjective_eq, matrixMass_def,
    nearbyObjective_constUtility_of_isNearbyFlow hη.isNearbyFlow]

/-- Characterization of membership in `saturationThresholds` via `nearbyMaxMass = 1`. -/
theorem mem_saturationThresholds_iff_nearbyMaxMass (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (t : ℝ) :
    t ∈ saturationThresholds c s μ ν ↔ 0 ≤ t ∧ nearbyMaxMass c t (s t) μ ν = 1 := by
  rw [mem_saturationThresholds_iff, nearbyMaxMass_eq_one_iff c t (s t) hμ hν]; rfl

/-- Exact-saturation Climbing Algorithm search over a list `T` of candidate thresholds: returns
the first threshold `t ∈ T` admitting an optimal nearby flow of unit total mass. -/
def climbingSearch (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    List ℝ → Option ℝ
  | [] => none
  | t :: ts => by
      classical
      exact if ∃ η, IsMaxNearbyFlow c t (s t) μ ν η ∧ matrixMass η = 1 then some t
        else climbingSearch c s μ ν ts

/-- Empty-list evaluation of `climbingSearch`. -/
@[simp] theorem climbingSearch_nil (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    climbingSearch c s μ ν [] = none := rfl

/-- Cons step of `climbingSearch` when `t` admits a unit-mass optimal nearby flow. -/
theorem climbingSearch_cons_of_pos (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    {t : ℝ} {ts : List ℝ} (ht : ∃ η, IsMaxNearbyFlow c t (s t) μ ν η ∧ matrixMass η = 1) :
    climbingSearch c s μ ν (t :: ts) = some t := by rw [climbingSearch]; split_ifs; rfl

/-- Cons step of `climbingSearch` when `t` admits no unit-mass optimal nearby flow. -/
theorem climbingSearch_cons_of_neg (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    {t : ℝ} {ts : List ℝ} (ht : ¬ ∃ η, IsMaxNearbyFlow c t (s t) μ ν η ∧ matrixMass η = 1) :
    climbingSearch c s μ ν (t :: ts) = climbingSearch c s μ ν ts := by
  rw [climbingSearch]; split_ifs; rfl

/-- Any value returned by `climbingSearch` belongs to the input threshold list. -/
theorem mem_of_climbingSearch_eq_some {c : ι → κ → ℝ} {s : ℝ → ι → κ → ℝ} {μ : ι → ℝ}
    {ν : κ → ℝ} {T : List ℝ} {τ : ℝ} (hres : climbingSearch c s μ ν T = some τ) : τ ∈ T := by
  induction T with
  | nil => simp at hres
  | cons a ts ih =>
      by_cases ha : ∃ η, IsMaxNearbyFlow c a (s a) μ ν η ∧ matrixMass η = 1
      · rw [climbingSearch_cons_of_pos c s μ ν ha] at hres
        obtain rfl := Option.some.inj hres; exact List.mem_cons_self
      · rw [climbingSearch_cons_of_neg c s μ ν ha] at hres
        exact List.mem_cons_of_mem a (ih hres)

/-- Characterization of `climbingSearch` returning `none`. -/
theorem climbingSearch_eq_none_iff (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (T : List ℝ) :
    climbingSearch c s μ ν T = none ↔
      ∀ t ∈ T, ¬ ∃ η, IsMaxNearbyFlow c t (s t) μ ν η ∧ matrixMass η = 1 := by
  induction T with
  | nil => simp
  | cons a ts ih =>
      by_cases ha : ∃ η, IsMaxNearbyFlow c a (s a) μ ν η ∧ matrixMass η = 1
      · rw [climbingSearch_cons_of_pos c s μ ν ha]
        exact ⟨fun h ↦ by simp at h, fun h ↦ absurd ha (h a List.mem_cons_self)⟩
      · rw [climbingSearch_cons_of_neg c s μ ν ha, ih]
        exact ⟨fun h t ht ↦ (List.mem_cons.1 ht).elim (fun e ↦ e ▸ ha) (h t),
          fun h t ht ↦ h t (List.mem_cons_of_mem a ht)⟩

/-- **Soundness of `climbingSearch`.** On any strictly ascending list `T` of nonnegative
thresholds, if `climbingSearch` returns `some τ`, then `τ ∈ T`, `τ` is a saturation threshold, and
`τ` is the least saturation threshold in `T`. -/
theorem climbingSearch_sound {c : ι → κ → ℝ} {s : ℝ → ι → κ → ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {T : List ℝ} (hsort : T.Pairwise (· < ·)) (hnonneg : ∀ t ∈ T, 0 ≤ t) {τ : ℝ}
    (hres : climbingSearch c s μ ν T = some τ) :
    τ ∈ T ∧ τ ∈ saturationThresholds c s μ ν ∧
      ∀ t ∈ T, t ∈ saturationThresholds c s μ ν → τ ≤ t := by
  induction T with
  | nil => simp at hres
  | cons a ts ih =>
      rw [List.pairwise_cons] at hsort
      by_cases ha : ∃ η, IsMaxNearbyFlow c a (s a) μ ν η ∧ matrixMass η = 1
      · rw [climbingSearch_cons_of_pos c s μ ν ha] at hres
        obtain rfl := Option.some.inj hres
        exact ⟨List.mem_cons_self, ⟨hnonneg _ List.mem_cons_self, ha⟩, fun t ht _ ↦
          (List.mem_cons.1 ht).elim (fun e ↦ e ▸ le_rfl) fun hts ↦ (hsort.1 t hts).le⟩
      · rw [climbingSearch_cons_of_neg c s μ ν ha] at hres
        obtain ⟨hτ_mem, hτ_sat, hleast⟩ :=
          ih hsort.2 (fun t ht ↦ hnonneg t (List.mem_cons_of_mem a ht)) hres
        exact ⟨List.mem_cons_of_mem a hτ_mem, hτ_sat, fun t ht htsat ↦
          (List.mem_cons.1 ht).elim (fun e ↦ absurd (e ▸ htsat).2 ha) fun hts ↦ hleast t hts htsat⟩

/-- **Completeness of `climbingSearch` on a finite list.** Whenever `T` is strictly ascending and
nonnegative and contains a saturation threshold, `climbingSearch` returns the least one in `T`. -/
theorem climbingSearch_eq_some_of_exists_mem {c : ι → κ → ℝ} {s : ℝ → ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {T : List ℝ} (hsort : T.Pairwise (· < ·))
    (hnonneg : ∀ t ∈ T, 0 ≤ t) (hex : ∃ t ∈ T, t ∈ saturationThresholds c s μ ν) :
    ∃ τ, climbingSearch c s μ ν T = some τ ∧ τ ∈ T ∧ τ ∈ saturationThresholds c s μ ν ∧
      ∀ t ∈ T, t ∈ saturationThresholds c s μ ν → τ ≤ t := by
  by_cases hnone : climbingSearch c s μ ν T = none
  · obtain ⟨t, ht, htsat⟩ := hex
    exact absurd htsat.2 ((climbingSearch_eq_none_iff c s μ ν T).1 hnone t ht)
  · obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 hnone
    exact ⟨τ, hτ, climbingSearch_sound hsort hnonneg hτ⟩

/-- **Exactness when `minSaturationThreshold ∈ T`.** On any strictly ascending list `T` of
nonnegative thresholds containing `τ := minSaturationThreshold c s μ ν`, if `τ` is attained in
`saturationThresholds c s μ ν`, then `climbingSearch` returns `some τ`. -/
theorem climbingSearch_eq_some_minSaturationThreshold {c : ι → κ → ℝ} {s : ℝ → ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {T : List ℝ} (hsort : T.Pairwise (· < ·))
    (hnonneg : ∀ t ∈ T, 0 ≤ t) (hmemT : minSaturationThreshold c s μ ν ∈ T)
    (hmemsat : minSaturationThreshold c s μ ν ∈ saturationThresholds c s μ ν) :
    climbingSearch c s μ ν T = some (minSaturationThreshold c s μ ν) := by
  obtain ⟨τ, hres, _, hτ_sat, hleast⟩ := climbingSearch_eq_some_of_exists_mem hsort hnonneg
    ⟨minSaturationThreshold c s μ ν, hmemT, hmemsat⟩
  rwa [le_antisymm (hleast _ hmemT hmemsat) (minSaturationThreshold_le hτ_sat)] at hres

/-- Exactness of `climbingSearch` for `constUtility` when `minSaturationThreshold ∈ T`. -/
theorem climbingSearch_eq_some_minSaturationThreshold_constUtility {c : ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (hν1 : 1 ≤ ∑ j, ν j)
    {T : List ℝ} (hsort : T.Pairwise (· < ·)) (hnonneg : ∀ t ∈ T, 0 ≤ t)
    (hmemT : minSaturationThreshold c (fun _ ↦ constUtility) μ ν ∈ T) :
    climbingSearch c (fun _ ↦ constUtility) μ ν T =
      some (minSaturationThreshold c (fun _ ↦ constUtility) μ ν) :=
  climbingSearch_eq_some_minSaturationThreshold hsort hnonneg hmemT
    (minSaturationThreshold_mem_saturationThresholds_constUtility c hμ hν hν1)

/-- Exactness of `climbingSearch` for `compCostUtility` when `minSaturationThreshold ∈ T`. -/
theorem climbingSearch_eq_some_minSaturationThreshold_compCost {c : ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (hν1 : 1 ≤ ∑ j, ν j)
    {T : List ℝ} (hsort : T.Pairwise (· < ·)) (hnonneg : ∀ t ∈ T, 0 ≤ t)
    (hmemT : minSaturationThreshold c (compCostUtility c) μ ν ∈ T) :
    climbingSearch c (compCostUtility c) μ ν T =
      some (minSaturationThreshold c (compCostUtility c) μ ν) :=
  climbingSearch_eq_some_minSaturationThreshold hsort hnonneg hmemT
    (minSaturationThreshold_mem_saturationThresholds_compCost c hμ hν hν1)

/-- The strictly increasing list of distinct ground-cost values `{c i j | i, j}`. -/
def costImageList (c : ι → κ → ℝ) : List ℝ := by
  classical
  exact ((Finset.univ : Finset (ι × κ)).image (fun p ↦ c p.1 p.2)).sort

/-- Membership characterization for `costImageList`. -/
@[simp, grind =]
theorem mem_costImageList_iff (c : ι → κ → ℝ) (t : ℝ) :
    t ∈ costImageList c ↔ ∃ i j, c i j = t := by
  classical
  change t ∈ ((Finset.univ : Finset (ι × κ)).image (fun p ↦ c p.1 p.2)).sort ↔ _
  rw [Finset.mem_sort, Finset.mem_image]
  exact ⟨fun ⟨p, _, hp⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨i, j, hij⟩ ↦ ⟨(i, j), Finset.mem_univ _, hij⟩⟩

/-- `costImageList c` is strictly increasing. -/
theorem pairwise_lt_costImageList (c : ι → κ → ℝ) : (costImageList c).Pairwise (· < ·) := by
  classical
  change (((Finset.univ : Finset (ι × κ)).image (fun p ↦ c p.1 p.2)).sort).Pairwise (· < ·)
  exact (Finset.sortedLT_sort _).pairwise

/-- When `c` is entrywise nonnegative, every element of `costImageList c` is nonnegative. -/
theorem nonneg_of_mem_costImageList {c : ι → κ → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    {t : ℝ} (ht : t ∈ costImageList c) : 0 ≤ t := by
  obtain ⟨i, j, rfl⟩ := (mem_costImageList_iff c t).1 ht; exact hc i j

/-- **Image attainment for `constUtility`.** For any nonnegative cost `c`, weight vector `μ`, and
nonnegative `ν` with `1 ≤ ∑ j, ν j`, the minimal saturation threshold for `constUtility` belongs
to `{c i j | i, j}`. -/
theorem minSaturationThreshold_constUtility_mem_range {c : ι → κ → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (hν1 : 1 ≤ ∑ j, ν j) :
    minSaturationThreshold c (fun _ ↦ constUtility) μ ν ∈ Set.range (Function.uncurry c) := by
  classical
  set τ : ℝ := minSaturationThreshold c (fun _ ↦ constUtility) μ ν
  obtain ⟨η, hη, hsum⟩ := exists_isMaxNearbyFlow_constUtility_minSaturationThreshold c hμ hν hν1
  let S : Finset (ι × κ) := Finset.univ.filter fun p ↦ 0 < η p.1 p.2
  have hSne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ i j, η i j = 0 := fun i j ↦ by
      have hnot : (i, j) ∉ S := h ▸ Finset.notMem_empty _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hη.isNearbyFlow.nonneg i j)
    have hsum0 : ∑ i, ∑ j, η i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hzero i j
    linarith
  set t' : ℝ := S.sup' hSne (fun p ↦ c p.1 p.2)
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup' hSne (fun p ↦ c p.1 p.2)
  have ht'_le_τ : t' ≤ τ := Finset.sup'_le hSne _ fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hlt; exact hp.ne' (hη.isNearbyFlow.eq_zero_of_lt (not_le.1 hlt))
  have ht'_nonneg : 0 ≤ t' := by dsimp [t']; rw [hp₀]; exact hc p₀.1 p₀.2
  have hη_flow' : IsNearbyFlow c t' μ ν η :=
    ⟨hη.isNearbyFlow.nonneg, fun i j hlt ↦ by
      by_contra hne0
      have hpos : 0 < η i j := lt_of_le_of_ne (hη.isNearbyFlow.nonneg i j) (Ne.symm hne0)
      exact (not_le_of_gt hlt) (Finset.le_sup' (fun p : ι × κ ↦ c p.1 p.2)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hpos⟩)),
      hη.isNearbyFlow.sum_fst_le, hη.isNearbyFlow.sum_snd_le⟩
  have hη_max' : IsMaxNearbyFlow c t' constUtility μ ν η := ⟨hη_flow', fun η' hη' ↦ by
    rw [nearbyObjective_constUtility_of_isNearbyFlow hη',
      nearbyObjective_constUtility_of_isNearbyFlow hη_flow', hsum]
    exact hη'.sum_le_one hμ⟩
  have hτ_le : τ ≤ t' := minSaturationThreshold_le ⟨ht'_nonneg, η, hη_max', hsum⟩
  exact ⟨p₀, hp₀.symm.trans (le_antisymm ht'_le_τ hτ_le)⟩

/-- **Exactness of `climbingSearch` on `costImageList c` for `constUtility`.** -/
theorem climbingSearch_costImageList_constUtility {c : ι → κ → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (hν1 : 1 ≤ ∑ j, ν j) :
    climbingSearch c (fun _ ↦ constUtility) μ ν (costImageList c) =
      some (minSaturationThreshold c (fun _ ↦ constUtility) μ ν) := by
  obtain ⟨⟨i₀, j₀⟩, hmem⟩ := minSaturationThreshold_constUtility_mem_range hc hμ hν hν1
  exact climbingSearch_eq_some_minSaturationThreshold_constUtility hμ hν hν1
    (pairwise_lt_costImageList c) (fun _ ht ↦ nonneg_of_mem_costImageList hc ht)
    ((mem_costImageList_iff c _).2 ⟨i₀, j₀, hmem⟩)

/-- For weight vectors `μ` and `ν`, `climbingSearch` on `costImageList c` with `constUtility`
returns `some (discreteWassersteinInfCost c μ ν)`. -/
theorem climbingSearch_costImageList_constUtility_eq_discreteWassersteinInfCost {c : ι → κ → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    climbingSearch c (fun _ ↦ constUtility) μ ν (costImageList c) =
      some (discreteWassersteinInfCost c μ ν) := by
  rw [climbingSearch_costImageList_constUtility hc hμ hν.nonneg hν.sum_eq_one.ge,
    minSaturationThreshold_constUtility_eq_discreteWassersteinInfCost hc hμ hν]

/-- For weight vectors `μ` and `ν` on a pseudometric space, `climbingSearch` on
`costImageList (fun i j ↦ dist (x i) (y j))` with `constUtility` returns
`some (discreteWassersteinInf x y μ ν)`. -/
theorem climbingSearch_costImageList_constUtility_eq_discreteWassersteinInf {α : Type*}
    [PseudoMetricSpace α] (x : ι → α) (y : κ → α) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    climbingSearch (fun i j ↦ dist (x i) (y j)) (fun _ ↦ constUtility) μ ν
        (costImageList (fun i j ↦ dist (x i) (y j))) =
      some (discreteWassersteinInf x y μ ν) :=
  climbingSearch_costImageList_constUtility_eq_discreteWassersteinInfCost
    (fun _ _ ↦ dist_nonneg) hμ hν

/-- Tolerance-based Climbing Algorithm search checking at each threshold `t ∈ T` whether the mass
deficit `1 - nearbyMaxMass c t (s t) μ ν < δ` (i.e. `¬ (1 - nearbyMaxMass ≥ δ)`). -/
def climbingSearchTol (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (δ : ℝ) : List ℝ → Option ℝ
  | [] => none
  | t :: ts => by
      classical
      exact if 1 - nearbyMaxMass c t (s t) μ ν < δ then some t
        else climbingSearchTol c s μ ν δ ts

/-- Empty-list evaluation of `climbingSearchTol`. -/
@[simp] theorem climbingSearchTol_nil (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ)
    (ν : κ → ℝ) (δ : ℝ) : climbingSearchTol c s μ ν δ [] = none := rfl

/-- Cons step of `climbingSearchTol` when `1 - nearbyMaxMass < δ`. -/
theorem climbingSearchTol_cons_of_lt (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (δ : ℝ) {t : ℝ} {ts : List ℝ} (hlt : 1 - nearbyMaxMass c t (s t) μ ν < δ) :
    climbingSearchTol c s μ ν δ (t :: ts) = some t := by rw [climbingSearchTol]; split_ifs; rfl

/-- Cons step of `climbingSearchTol` when `δ ≤ 1 - nearbyMaxMass`. -/
theorem climbingSearchTol_cons_of_le (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (δ : ℝ) {t : ℝ} {ts : List ℝ} (hle : δ ≤ 1 - nearbyMaxMass c t (s t) μ ν) :
    climbingSearchTol c s μ ν δ (t :: ts) = climbingSearchTol c s μ ν δ ts := by
  have hnot : ¬ 1 - nearbyMaxMass c t (s t) μ ν < δ := not_lt.2 hle
  rw [climbingSearchTol]; split_ifs; rfl

/-- Literal `while Δm ≥ δ` state-machine loop tracking the current threshold `τ` and mass deficit
`dm`, returning `none` if the list is exhausted while `dm ≥ δ`. -/
def climbingSearchTolLoop (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (δ : ℝ) (τ : Option ℝ) (dm : ℝ) : List ℝ → Option ℝ
  | [] => by
      classical
      exact if dm < δ then τ else none
  | t :: ts => by
      classical
      exact if dm < δ then τ
        else climbingSearchTolLoop c s μ ν δ (some t) (1 - nearbyMaxMass c t (s t) μ ν) ts

/-- Initialization of `climbingSearchTolLoop` with `τ = none` and `dm = 1`. -/
def climbingSearchTolWhile (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (δ : ℝ) (T : List ℝ) : Option ℝ :=
  climbingSearchTolLoop c s μ ν δ none 1 T

/-- Definitional equation for `climbingSearchTolWhile`. -/
theorem climbingSearchTolWhile_def (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (δ : ℝ) (T : List ℝ) :
    climbingSearchTolWhile c s μ ν δ T = climbingSearchTolLoop c s μ ν δ none 1 T := rfl

private lemma climbingSearchTolLoop_eq_of_ge {c : ι → κ → ℝ} {s : ℝ → ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {δ : ℝ} (τ : Option ℝ) {dm : ℝ} (hdm : δ ≤ dm) (T : List ℝ) :
    climbingSearchTolLoop c s μ ν δ τ dm T = climbingSearchTol c s μ ν δ T := by
  induction T generalizing τ dm with
  | nil =>
      have hnot : ¬ dm < δ := not_lt.2 hdm
      rw [climbingSearchTolLoop, climbingSearchTol_nil]; split_ifs; rfl
  | cons t ts ih =>
      have hnot : ¬ dm < δ := not_lt.2 hdm
      rw [climbingSearchTolLoop]; split_ifs
      by_cases hlt : 1 - nearbyMaxMass c t (s t) μ ν < δ
      · rw [climbingSearchTol_cons_of_lt c s μ ν δ hlt]
        cases ts with
        | nil => rw [climbingSearchTolLoop]; split_ifs; rfl
        | cons t' ts' => rw [climbingSearchTolLoop]; split_ifs; rfl
      · rw [climbingSearchTol_cons_of_le c s μ ν δ (not_lt.1 hlt)]
        exact ih (some t) (not_lt.1 hlt)

/-- Whenever `δ ≤ 1`, `climbingSearchTolWhile` agrees identically with `climbingSearchTol`. -/
theorem climbingSearchTolWhile_eq_climbingSearchTol (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) {δ : ℝ} (hδ : δ ≤ 1) (T : List ℝ) :
    climbingSearchTolWhile c s μ ν δ T = climbingSearchTol c s μ ν δ T :=
  climbingSearchTolLoop_eq_of_ge none hδ T

/-- **Sufficient conditions for `climbingSearchTol` to return `minSaturationThreshold`.** -/
theorem climbingSearchTol_eq_some_minSaturationThreshold {c : ι → κ → ℝ} {s : ℝ → ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j)
    {δ : ℝ} (hδ : 0 < δ) {T : List ℝ} (hsort : T.Pairwise (· < ·))
    (hmemT : minSaturationThreshold c s μ ν ∈ T)
    (hmemsat : minSaturationThreshold c s μ ν ∈ saturationThresholds c s μ ν)
    (hpre : ∀ t ∈ T, t < minSaturationThreshold c s μ ν →
      δ ≤ 1 - nearbyMaxMass c t (s t) μ ν) :
    climbingSearchTol c s μ ν δ T = some (minSaturationThreshold c s μ ν) := by
  set τ : ℝ := minSaturationThreshold c s μ ν
  induction T with
  | nil => simp at hmemT
  | cons a ts ih =>
      rw [List.pairwise_cons] at hsort
      rcases List.mem_cons.1 hmemT with hτa | hts
      · have hmass := (mem_saturationThresholds_iff_nearbyMaxMass c s hμ hν a).1
          (hτa ▸ hmemsat) |>.2
        rw [climbingSearchTol_cons_of_lt c s μ ν δ (by rw [hmass, sub_self]; exact hδ), hτa]
      · rw [climbingSearchTol_cons_of_le c s μ ν δ (hpre a List.mem_cons_self (hsort.1 τ hts))]
        exact ih hsort.2 hts fun t ht hlt ↦ hpre t (List.mem_cons_of_mem a ht) hlt

/-- Analogous exactness of `climbingSearchTolWhile` when `0 < δ ≤ 1`. -/
theorem climbingSearchTolWhile_eq_some_minSaturationThreshold {c : ι → κ → ℝ} {s : ℝ → ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {T : List ℝ} (hsort : T.Pairwise (· < ·))
    (hmemT : minSaturationThreshold c s μ ν ∈ T)
    (hmemsat : minSaturationThreshold c s μ ν ∈ saturationThresholds c s μ ν)
    (hpre : ∀ t ∈ T, t < minSaturationThreshold c s μ ν →
      δ ≤ 1 - nearbyMaxMass c t (s t) μ ν) :
    climbingSearchTolWhile c s μ ν δ T = some (minSaturationThreshold c s μ ν) := by
  rw [climbingSearchTolWhile_eq_climbingSearchTol c s μ ν hδ1 T]
  exact climbingSearchTol_eq_some_minSaturationThreshold hμ hν hδ0 hsort hmemT hmemsat hpre

/-- When `δ = 0`, `climbingSearchTol` never stops and returns `none`. -/
theorem climbingSearchTol_zero_eq_none (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) {μ : ι → ℝ}
    {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (T : List ℝ) :
    climbingSearchTol c s μ ν 0 T = none := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
      rw [climbingSearchTol_cons_of_le c s μ ν 0
        (sub_nonneg.2 (nearbyMaxMass_le_one c t (s t) hμ hν)), ih]

/-- When `δ = 0`, `climbingSearchTolWhile` drains any finite list and returns `none`. -/
theorem climbingSearchTolWhile_zero_eq_none (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) {μ : ι → ℝ}
    {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (T : List ℝ) :
    climbingSearchTolWhile c s μ ν 0 T = none := by
  rw [climbingSearchTolWhile_eq_climbingSearchTol c s μ ν zero_le_one T]
  exact climbingSearchTol_zero_eq_none c s hμ hν T

/-- **Edge-case failure witness for `δ = 0`.** On `Fin 2` with uniform measures and `0/1`
off-diagonal cost, `climbingSearch` returns `some 0 = some τ`, whereas both `climbingSearchTol`
and `climbingSearchTolWhile` with `δ = 0` drain the list past saturation and return `none`. -/
theorem climbingSearchTol_zero_finTwo_witness :
    let c : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let μ : Fin 2 → ℝ := fun _ ↦ 2⁻¹
    let τ : ℝ := minSaturationThreshold c (fun _ ↦ constUtility) μ μ
    τ = 0 ∧
      climbingSearch c (fun _ ↦ constUtility) μ μ (costImageList c) = some τ ∧
      climbingSearchTol c (fun _ ↦ constUtility) μ μ 0 (costImageList c) ≠ some τ ∧
      climbingSearchTolWhile c (fun _ ↦ constUtility) μ μ 0 (costImageList c) ≠ some τ := by
  intro c μ τ
  have hμ : IsWeightVec μ := isWeightVec_uniform
  have hc : ∀ i j, 0 ≤ c i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [c]
  have h0_mem : (0 : ℝ) ∈ saturationThresholds c (fun _ ↦ constUtility) μ μ := by
    rw [saturationThresholds_constUtility_eq hc hμ hμ]
    exact ⟨fun i j ↦ if i = j then 2⁻¹ else 0, isDiscreteCoupling_diag hμ.nonneg,
      fun i j hlt ↦ by fin_cases i <;> fin_cases j <;> simp [c] at hlt ⊢⟩
  refine ⟨le_antisymm (minSaturationThreshold_le h0_mem)
      (minSaturationThreshold_nonneg c (fun _ ↦ constUtility) μ μ),
    climbingSearch_costImageList_constUtility hc hμ hμ.nonneg hμ.sum_eq_one.ge, ?_, ?_⟩
  · rw [climbingSearchTol_zero_eq_none c (fun _ ↦ constUtility) hμ hμ.nonneg]; simp
  · rw [climbingSearchTolWhile_zero_eq_none c (fun _ ↦ constUtility) hμ hμ.nonneg]; simp

/-- **Edge-case failure witness for large `δ > 0`.** On `Fin 2` with `μ = (2/3, 1/3)`,
`ν = (1, 0)`, and `0/1` off-diagonal cost, pre-saturation mass at `t = 0` is `2 / 3` while
`minSaturationThreshold = 1`; with `δ = 1 / 2`, tolerance loops stop prematurely at `some 0`. -/
theorem climbingSearchTol_large_tol_premature_finTwo_witness :
    let c : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let μ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 3
    let ν : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let τ : ℝ := minSaturationThreshold c (fun _ ↦ constUtility) μ ν
    τ = 1 ∧ nearbyMaxMass c 0 constUtility μ ν = 2 / 3 ∧
      climbingSearchTol c (fun _ ↦ constUtility) μ ν (1 / 2) [0, 1] = some 0 ∧
      climbingSearchTolWhile c (fun _ ↦ constUtility) μ ν (1 / 2) [0, 1] = some 0 ∧
      climbingSearchTol c (fun _ ↦ constUtility) μ ν (1 / 2) [0, 1] ≠ some τ := by
  intro c μ ν τ
  have hμ : IsWeightVec μ := ⟨fun i ↦ by fin_cases i <;> norm_num [μ], by
    simp [Fin.sum_univ_two, μ]; norm_num⟩
  have hν : IsWeightVec ν := ⟨fun j ↦ by fin_cases j <;> norm_num [ν], by simp [ν]⟩
  have hc : ∀ i j, 0 ≤ c i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [c]
  let W₁ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if j = 0 then μ i else 0
  have hW₁ : IsDiscreteCoupling μ ν W₁ :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W₁, μ],
      fun i ↦ by fin_cases i <;> simp [W₁, μ],
      fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_two, W₁, μ, ν]; norm_num⟩
  have hmem1 : (1 : ℝ) ∈ saturationThresholds c (fun _ ↦ constUtility) μ ν := by
    rw [saturationThresholds_constUtility_eq hc hμ hν]
    exact ⟨W₁, hW₁, fun i j hlt ↦ by fin_cases i <;> fin_cases j <;> norm_num [c] at hlt⟩
  have hge1 : 1 ≤ τ := by
    rw [show τ = minSaturationThreshold c (fun _ ↦ constUtility) μ ν from rfl,
      minSaturationThreshold_constUtility_eq_sInf hc hμ hν]
    refine le_csInf ⟨1, W₁, hW₁, fun i j hlt ↦ by
        fin_cases i <;> fin_cases j <;> norm_num [c] at hlt⟩ ?_
    rintro r ⟨W, hW, hsupp⟩; by_contra hlt; rw [not_le] at hlt
    have hW10 : W 1 0 = 0 := hsupp 1 0 (by norm_num [c]; linarith)
    have hν1 : ν 1 = 0 := by simp [ν]
    have hW11 : W 1 1 = 0 := by linarith [hW.le_right 1 1, hW.nonneg 1 1]
    have hrow1 := hW.sum_snd 1; simp [Fin.sum_univ_two, hW10, hW11, μ] at hrow1
  have hτ : τ = 1 := le_antisymm (minSaturationThreshold_le hmem1) hge1
  let η₀ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 2 / 3 else 0
  have hη₀_flow : IsNearbyFlow c 0 μ ν η₀ :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [η₀],
      fun i j hlt ↦ by fin_cases i <;> fin_cases j <;> simp [c, η₀] at hlt ⊢,
      fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, η₀, ν],
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, η₀, μ]⟩
  have hmass_ub : ∀ η, IsNearbyFlow c 0 μ ν η → matrixMass η ≤ 2 / 3 := fun η hη ↦ by
    have h01 := hη.eq_zero_of_lt (by norm_num [c] : (0 : ℝ) < c 0 1)
    have h10 := hη.eq_zero_of_lt (by norm_num [c] : (0 : ℝ) < c 1 0)
    have hν1 : ν 1 = 0 := by simp [ν]
    have h11 : η 1 1 = 0 := by linarith [hη.le_right 1 1, hη.nonneg 1 1]
    have h00 : η 0 0 ≤ 2 / 3 := by simpa [μ] using hη.le_left 0 0
    rw [matrixMass_def, Fin.sum_univ_two]; simp [Fin.sum_univ_two, h01, h10, h11, h00]
  have hη₀_max : IsMaxNearbyFlow c 0 constUtility μ ν η₀ := ⟨hη₀_flow, fun η' hη' ↦ by
    rw [nearbyObjective_constUtility_of_isNearbyFlow hη',
      nearbyObjective_constUtility_of_isNearbyFlow hη₀_flow]
    have hm' := hmass_ub η' hη'; rw [matrixMass_def] at hm'
    have hm0 : ∑ i, ∑ j, η₀ i j = 2 / 3 := by norm_num [Fin.sum_univ_two, η₀]
    linarith⟩
  have hmax_mass : nearbyMaxMass c 0 constUtility μ ν = 2 / 3 := by
    obtain ⟨η, hη, heq⟩ := exists_isMaxNearbyFlow_matrixMass_eq_nearbyMaxMass
      c 0 constUtility hμ.nonneg hν.nonneg
    have hm0 : matrixMass η₀ = 2 / 3 := by norm_num [matrixMass_def, Fin.sum_univ_two, η₀]
    linarith [heq, hmass_ub η hη.isNearbyFlow, hm0 ▸ matrixMass_le_nearbyMaxMass hη₀_max]
  have hres : climbingSearchTol c (fun _ ↦ constUtility) μ ν (1 / 2) [0, 1] = some 0 :=
    climbingSearchTol_cons_of_lt c (fun _ ↦ constUtility) μ ν (1 / 2) (by rw [hmax_mass]; norm_num)
  have hresW : climbingSearchTolWhile c (fun _ ↦ constUtility) μ ν (1 / 2) [0, 1] = some 0 := by
    rw [climbingSearchTolWhile_eq_climbingSearchTol c (fun _ ↦ constUtility) μ ν (by norm_num)]
    exact hres
  refine ⟨hτ, hmax_mass, hres, hresW, ?_⟩; rw [hres, hτ]; simp

end ClimbingAlgorithm

/-! ### 2. Four-point counterexample for complementary cost utility -/

section CounterFourExample

/-- The four-point support set `{-1, 0, 1/10, 11/10} ⊂ ℝ` embedded in
`EuclideanSpace ℝ (Fin 1)`. -/
def counterFourSet : Finset (EuclideanSpace ℝ (Fin 1)) :=
  {pt1D (-1), pt1D 0, pt1D (1 / 10), pt1D (11 / 10)}

/-- Ground Euclidean distance on `counterFourSet`. -/
def counterFourCost (a b : ↥counterFourSet) : ℝ := dist (a : EuclideanSpace ℝ (Fin 1)) b

/-- Definitional equation for `counterFourCost`. -/
theorem counterFourCost_def (a b : ↥counterFourSet) :
    counterFourCost a b = dist (a : EuclideanSpace ℝ (Fin 1)) b := rfl

private lemma pt1D_eq_iff (a b : ℝ) : pt1D a = pt1D b ↔ a = b := pt1D_injective.eq_iff
private def cfNegOne : ↥counterFourSet := ⟨pt1D (-1), by simp [counterFourSet]⟩
private def cfZero : ↥counterFourSet := ⟨pt1D 0, by simp [counterFourSet]⟩
private def cfTenth : ↥counterFourSet := ⟨pt1D (1 / 10), by simp [counterFourSet]⟩
private def cfElevenTenths : ↥counterFourSet := ⟨pt1D (11 / 10), by simp [counterFourSet]⟩

private def counterFourEquiv : Fin 4 ≃ ↥counterFourSet where
  toFun
    | 0 => cfNegOne
    | 1 => cfZero
    | 2 => cfTenth
    | 3 => cfElevenTenths
  invFun x := if x.1 0 = -1 then 0 else if x.1 0 = 0 then 1 else if x.1 0 = 1 / 10 then 2 else 3
  left_inv i := by fin_cases i <;> simp [cfNegOne, cfZero, cfTenth, cfElevenTenths] <;> norm_num
  right_inv x := by
    rcases x with ⟨v, hv⟩; simp only [counterFourSet, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      simp [cfNegOne, cfZero, cfTenth, cfElevenTenths] <;> norm_num

private lemma sum_counterFourSet (g : ↥counterFourSet → ℝ) :
    ∑ x : ↥counterFourSet, g x = g cfNegOne + g cfZero + g cfTenth + g cfElevenTenths := by
  rw [← Fintype.sum_equiv counterFourEquiv _ g (fun _ ↦ rfl), Fin.sum_univ_four]
  simp [counterFourEquiv, add_assoc]

/-- The source probability measure `μ = (1/2) δ_0 + (1/2) δ_{11/10}` on `counterFourSet`. -/
def counterFourMu (x : ↥counterFourSet) : ℝ :=
  if x.1 = pt1D 0 ∨ x.1 = pt1D (11 / 10) then 1 / 2 else 0

/-- Definitional equation for `counterFourMu`. -/
theorem counterFourMu_def (x : ↥counterFourSet) :
    counterFourMu x = if x.1 = pt1D 0 ∨ x.1 = pt1D (11 / 10) then 1 / 2 else 0 := rfl

/-- The target probability measure `ν = (1/2) δ_{-1} + (1/2) δ_{1/10}` on `counterFourSet`. -/
def counterFourNu (y : ↥counterFourSet) : ℝ :=
  if y.1 = pt1D (-1) ∨ y.1 = pt1D (1 / 10) then 1 / 2 else 0

/-- Definitional equation for `counterFourNu`. -/
theorem counterFourNu_def (y : ↥counterFourSet) :
    counterFourNu y = if y.1 = pt1D (-1) ∨ y.1 = pt1D (1 / 10) then 1 / 2 else 0 := rfl

private lemma cf_mu_vals :
    counterFourMu cfNegOne = 0 ∧ counterFourMu cfZero = 1 / 2 ∧
      counterFourMu cfTenth = 0 ∧ counterFourMu cfElevenTenths = 1 / 2 := by
  simp only [counterFourMu_def, cfNegOne, cfZero, cfTenth, cfElevenTenths, pt1D_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | norm_num at *

private lemma cf_nu_vals :
    counterFourNu cfNegOne = 1 / 2 ∧ counterFourNu cfZero = 0 ∧
      counterFourNu cfTenth = 1 / 2 ∧ counterFourNu cfElevenTenths = 0 := by
  simp only [counterFourNu_def, cfNegOne, cfZero, cfTenth, cfElevenTenths, pt1D_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | norm_num at *

/-- `counterFourMu` is a probability weight vector. -/
theorem isWeightVec_counterFourMu : MeasureTheory.IsWeightVec counterFourMu := by
  refine ⟨fun x ↦ by rw [counterFourMu_def]; split_ifs <;> norm_num, ?_⟩
  rw [sum_counterFourSet, cf_mu_vals.1, cf_mu_vals.2.1, cf_mu_vals.2.2.1, cf_mu_vals.2.2.2]
  norm_num

/-- `counterFourNu` is a probability weight vector. -/
theorem isWeightVec_counterFourNu : MeasureTheory.IsWeightVec counterFourNu := by
  refine ⟨fun y ↦ by rw [counterFourNu_def]; split_ifs <;> norm_num, ?_⟩
  rw [sum_counterFourSet, cf_nu_vals.1, cf_nu_vals.2.1, cf_nu_vals.2.2.1, cf_nu_vals.2.2.2]
  norm_num

private lemma cf_zero_eq_of_isNearbyFlow {t : ℝ} {η : ↥counterFourSet → ↥counterFourSet → ℝ}
    (hη : IsNearbyFlow counterFourCost t counterFourMu counterFourNu η) :
    (∀ b, η cfNegOne b = 0) ∧ (∀ b, η cfTenth b = 0) ∧
      (∀ a, η a cfZero = 0) ∧ (∀ a, η a cfElevenTenths = 0) :=
  ⟨fun b ↦ by linarith [hη.le_left cfNegOne b, hη.nonneg cfNegOne b, cf_mu_vals.1],
   fun b ↦ by linarith [hη.le_left cfTenth b, hη.nonneg cfTenth b, cf_mu_vals.2.2.1],
   fun a ↦ by linarith [hη.le_right a cfZero, hη.nonneg a cfZero, cf_nu_vals.2.1],
   fun a ↦ by linarith [hη.le_right a cfElevenTenths, hη.nonneg a cfElevenTenths, cf_nu_vals.2.2.2]⟩

private lemma cf_cost_values :
    counterFourCost cfZero cfNegOne = 1 ∧ counterFourCost cfZero cfTenth = 1 / 10 ∧
    counterFourCost cfElevenTenths cfNegOne = 21 / 10 ∧
    counterFourCost cfElevenTenths cfTenth = 1 := by
  simp only [counterFourCost_def, cfNegOne, cfZero, cfTenth, cfElevenTenths, dist_pt1D]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma cf_symm_vals :
    counterFourEquiv.symm cfNegOne = 0 ∧ counterFourEquiv.symm cfZero = 1 ∧
      counterFourEquiv.symm cfTenth = 2 ∧ counterFourEquiv.symm cfElevenTenths = 3 :=
  ⟨counterFourEquiv.left_inv 0, counterFourEquiv.left_inv 1,
    counterFourEquiv.left_inv 2, counterFourEquiv.left_inv 3⟩

/-- **Exact minimal saturation threshold on the four-point example.** Under complementary cost
utility `compCostUtility`, `minSaturationThreshold` equals `19 / 10`. -/
theorem minSaturationThreshold_counterFour :
    minSaturationThreshold counterFourCost (compCostUtility counterFourCost)
        counterFourMu counterFourNu = 19 / 10 := by
  obtain ⟨hc10, hc12, hc30, hc32⟩ := cf_cost_values
  let η₀ : ↥counterFourSet → ↥counterFourSet → ℝ := fun a b ↦
    if (counterFourEquiv.symm a = 1 ∧ counterFourEquiv.symm b = 0) ∨
       (counterFourEquiv.symm a = 3 ∧ counterFourEquiv.symm b = 2) then 1 / 2 else 0
  have hη₀_eval : η₀ cfZero cfNegOne = 1 / 2 ∧ η₀ cfZero cfTenth = 0 ∧
      η₀ cfElevenTenths cfNegOne = 0 ∧ η₀ cfElevenTenths cfTenth = 1 / 2 := by
    simp [η₀, cf_symm_vals]
  have hη₀_flow : IsNearbyFlow counterFourCost (19 / 10) counterFourMu counterFourNu η₀ := by
    refine ⟨fun a b ↦ by dsimp [η₀]; split_ifs <;> norm_num, fun a b hlt ↦ ?_,
      fun b ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := counterFourEquiv.surjective a
      obtain ⟨j, rfl⟩ := counterFourEquiv.surjective b
      dsimp [η₀]; rw [counterFourEquiv.symm_apply_apply, counterFourEquiv.symm_apply_apply]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · change (19 / 10 : ℝ) < counterFourCost cfZero cfNegOne at hlt; linarith [hc10]
        · change (19 / 10 : ℝ) < counterFourCost cfElevenTenths cfTenth at hlt; linarith [hc32]
      · rfl
    · obtain ⟨j, rfl⟩ := counterFourEquiv.surjective b; rw [sum_counterFourSet]
      fin_cases j <;> dsimp [counterFourEquiv] <;> simp only [η₀, cf_symm_vals, cf_nu_vals] <;>
        norm_num
    · obtain ⟨i, rfl⟩ := counterFourEquiv.surjective a; rw [sum_counterFourSet]
      fin_cases i <;> dsimp [counterFourEquiv] <;> simp only [η₀, cf_symm_vals, cf_mu_vals] <;>
        norm_num
  have hη₀_sum : ∑ a, ∑ b, η₀ a b = 1 := by
    rw [sum_counterFourSet]; simp_rw [sum_counterFourSet]; simp [η₀, cf_symm_vals]; norm_num
  have hη₀_max : IsMaxNearbyFlow counterFourCost (19 / 10)
      (compCostUtility counterFourCost (19 / 10)) counterFourMu counterFourNu η₀ := by
    refine ⟨hη₀_flow, fun η' hη' ↦ ?_⟩
    obtain ⟨hz0, hz2, hzc1, hzc3⟩ := cf_zero_eq_of_isNearbyFlow hη'
    have hη₀_zeros := cf_zero_eq_of_isNearbyFlow hη₀_flow
    have h30 : η' cfElevenTenths cfNegOne = 0 := hη'.eq_zero_of_lt (by linarith [hc30])
    have hrow1 : η' cfZero cfNegOne + η' cfZero cfTenth ≤ 1 / 2 := by
      have h := hη'.sum_snd_le cfZero
      rw [sum_counterFourSet, hzc1 cfZero, hzc3 cfZero, cf_mu_vals.2.1] at h; linarith
    have hcol2 : η' cfZero cfTenth + η' cfElevenTenths cfTenth ≤ 1 / 2 := by
      have h := hη'.sum_fst_le cfTenth
      rw [sum_counterFourSet, hz0 cfTenth, hz2 cfTenth, cf_nu_vals.2.2.1] at h; linarith
    rw [nearbyObjective_eq_sum_of_isNearbyFlow hη',
      nearbyObjective_eq_sum_of_isNearbyFlow hη₀_flow, sum_counterFourSet]
    simp_rw [sum_counterFourSet]
    simp only [compCostUtility_apply, hz0, hz2, hzc1, hzc3, h30, hη₀_zeros.1, hη₀_zeros.2.1,
      hη₀_zeros.2.2.1, hη₀_zeros.2.2.2, mul_zero, add_zero, zero_add, hc10, hc12, hc32,
      hη₀_eval.1, hη₀_eval.2.1, hη₀_eval.2.2.1, hη₀_eval.2.2.2]
    linarith
  have hmem : (19 / 10 : ℝ) ∈ saturationThresholds counterFourCost
      (compCostUtility counterFourCost) counterFourMu counterFourNu :=
    ⟨by norm_num, η₀, hη₀_max, hη₀_sum⟩
  have hge : 19 / 10 ≤ minSaturationThreshold counterFourCost (compCostUtility counterFourCost)
      counterFourMu counterFourNu := by
    rw [minSaturationThreshold_def]; refine le_csInf ⟨19 / 10, hmem⟩ ?_
    rintro t ⟨_, η, hη, hsum⟩; by_contra hlt; rw [not_le] at hlt
    obtain ⟨hz0, hz2, hzc1, hzc3⟩ := cf_zero_eq_of_isNearbyFlow hη.isNearbyFlow
    have h30 : η cfElevenTenths cfNegOne = 0 := hη.isNearbyFlow.eq_zero_of_lt (by linarith [hc30])
    have hrow1 : η cfZero cfNegOne + η cfZero cfTenth ≤ 1 / 2 := by
      have h := hη.isNearbyFlow.sum_snd_le cfZero
      rw [sum_counterFourSet, hzc1 cfZero, hzc3 cfZero, cf_mu_vals.2.1] at h; linarith
    have hrow3 : η cfElevenTenths cfTenth ≤ 1 / 2 := by
      have h := hη.isNearbyFlow.sum_snd_le cfElevenTenths
      rw [sum_counterFourSet, hzc1 cfElevenTenths, hzc3 cfElevenTenths, h30,
        cf_mu_vals.2.2.2] at h; linarith
    have hcol2 : η cfZero cfTenth + η cfElevenTenths cfTenth ≤ 1 / 2 := by
      have h := hη.isNearbyFlow.sum_fst_le cfTenth
      rw [sum_counterFourSet, hz0 cfTenth, hz2 cfTenth, cf_nu_vals.2.2.1] at h; linarith
    have hsum_simp : η cfZero cfNegOne + η cfZero cfTenth + η cfElevenTenths cfTenth = 1 := by
      rw [sum_counterFourSet] at hsum; simp_rw [sum_counterFourSet] at hsum
      simpa [hz0, hz2, hzc1, hzc3, h30] using hsum
    have ht_ge1 : 1 ≤ t := by
      by_contra ht1; rw [not_le] at ht1
      linarith [hη.isNearbyFlow.eq_zero_of_lt (by linarith [hc10]),
        hη.isNearbyFlow.eq_zero_of_lt (by linarith [hc32])]
    have h12_zero : η cfZero cfTenth = 0 := by linarith [hη.isNearbyFlow.nonneg cfZero cfTenth]
    have h10_eq : η cfZero cfNegOne = 1 / 2 := by linarith
    have h32_eq : η cfElevenTenths cfTenth = 1 / 2 := by linarith
    let η₁ : ↥counterFourSet → ↥counterFourSet → ℝ := fun a b ↦
      if counterFourEquiv.symm a = 1 ∧ counterFourEquiv.symm b = 2 then 1 / 2 else 0
    have hη₁_flow : IsNearbyFlow counterFourCost t counterFourMu counterFourNu η₁ := by
      refine ⟨fun a b ↦ by dsimp [η₁]; split_ifs <;> norm_num, fun a b hlt' ↦ ?_,
        fun b ↦ ?_, fun a ↦ ?_⟩
      · obtain ⟨i, rfl⟩ := counterFourEquiv.surjective a
        obtain ⟨j, rfl⟩ := counterFourEquiv.surjective b
        dsimp [η₁]; rw [counterFourEquiv.symm_apply_apply, counterFourEquiv.symm_apply_apply]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          change t < counterFourCost cfZero cfTenth at hlt'; linarith [hc12]
        · rfl
      · obtain ⟨j, rfl⟩ := counterFourEquiv.surjective b; rw [sum_counterFourSet]
        fin_cases j <;> dsimp [counterFourEquiv] <;> simp only [η₁, cf_symm_vals, cf_nu_vals] <;>
          norm_num
      · obtain ⟨i, rfl⟩ := counterFourEquiv.surjective a; rw [sum_counterFourSet]
        fin_cases i <;> dsimp [counterFourEquiv] <;> simp only [η₁, cf_symm_vals, cf_mu_vals] <;>
          norm_num
    have hopt := hη.le_objective hη₁_flow
    rw [nearbyObjective_eq_sum_of_isNearbyFlow hη₁_flow,
      nearbyObjective_eq_sum_of_isNearbyFlow hη.isNearbyFlow, sum_counterFourSet] at hopt
    simp_rw [sum_counterFourSet] at hopt
    have hη₁_zeros := cf_zero_eq_of_isNearbyFlow hη₁_flow
    have hη₁_eval : η₁ cfZero cfTenth = 1 / 2 ∧ η₁ cfZero cfNegOne = 0 ∧
        η₁ cfElevenTenths cfNegOne = 0 ∧ η₁ cfElevenTenths cfTenth = 0 := by
      simp [η₁, cf_symm_vals]
    simp only [compCostUtility_apply, hz0, hz2, hzc1, hzc3, h30, h12_zero, h10_eq, h32_eq,
      hη₁_zeros.1, hη₁_zeros.2.1, hη₁_zeros.2.2.1, hη₁_zeros.2.2.2,
      hη₁_eval.1, hη₁_eval.2.1, hη₁_eval.2.2.1, hη₁_eval.2.2.2,
      hc10, hc12, hc32, mul_zero, add_zero, zero_add] at hopt
    linarith
  exact le_antisymm (minSaturationThreshold_le hmem) hge

/-- `19 / 10` does not lie in the image of `counterFourCost`. -/
theorem nineteen_tenths_notMem_range_counterFourCost :
    (19 / 10 : ℝ) ∉ Set.range (Function.uncurry counterFourCost) := by
  rintro ⟨⟨a, b⟩, hab⟩
  obtain ⟨i, rfl⟩ := counterFourEquiv.surjective a
  obtain ⟨j, rfl⟩ := counterFourEquiv.surjective b
  fin_cases i <;> fin_cases j <;>
    simp only [Function.uncurry_apply_pair, counterFourEquiv, counterFourCost_def,
      cfNegOne, cfZero, cfTenth, cfElevenTenths] at hab <;> norm_num [dist_pt1D] at hab

/-- **Counterexample to general cost-image search.** Searching any threshold list `T` contained
in the image of `counterFourCost` with `compCostUtility` cannot return `minSaturationThreshold`. -/
theorem climbingSearch_counterFour_ne_of_subset {T : List ℝ}
    (hT : ∀ t ∈ T, t ∈ Set.range (Function.uncurry counterFourCost)) :
    climbingSearch counterFourCost (compCostUtility counterFourCost)
        counterFourMu counterFourNu T ≠
      some (minSaturationThreshold counterFourCost (compCostUtility counterFourCost)
        counterFourMu counterFourNu) := by
  intro heq; rw [minSaturationThreshold_counterFour] at heq
  exact nineteen_tenths_notMem_range_counterFourCost (hT _ (mem_of_climbingSearch_eq_some heq))

/-- In particular, `climbingSearch` on `costImageList counterFourCost` fails to return
`minSaturationThreshold` for `compCostUtility`. -/
theorem climbingSearch_counterFour_costImageList_ne :
    climbingSearch counterFourCost (compCostUtility counterFourCost)
        counterFourMu counterFourNu (costImageList counterFourCost) ≠
      some (minSaturationThreshold counterFourCost (compCostUtility counterFourCost)
        counterFourMu counterFourNu) :=
  climbingSearch_counterFour_ne_of_subset fun _ ht ↦
    let ⟨i, j, hij⟩ := (mem_costImageList_iff _ _).1 ht; ⟨(i, j), hij⟩

end CounterFourExample

/-! ### 3. Pixel-grid geometry, zero-padding, and projection lower bounds -/

section PixelGridAndProjection

/-- Scaled grid coordinate `(p.1 / N, p.2 / N)` in `EuclideanSpace ℝ (Fin 2)` for an `M × M`
pixel grid with step size `1 / N`. -/
def scaledPixelCoord (N M : ℕ) (p : Fin M × Fin M) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k ↦ if k = 0 then (p.1 : ℝ) / N else (p.2 : ℝ) / N

private lemma scaledPixelCoord_apply (N M : ℕ) (p : Fin M × Fin M) (k : Fin 2) :
    scaledPixelCoord N M p k = if k = 0 then (p.1 : ℝ) / N else (p.2 : ℝ) / N := rfl

/-- Scaled pixel distance `dist (scaledPixelCoord N M p) (scaledPixelCoord N M q)`. -/
def scaledPixelCost (N M : ℕ) (p q : Fin M × Fin M) : ℝ :=
  dist (scaledPixelCoord N M p) (scaledPixelCoord N M q)

/-- Pixel coordinate `(p.1 / N, p.2 / N)` in `EuclideanSpace ℝ (Fin 2)` on an `N × N` image. -/
def pixelCoord (N : ℕ) (p : Fin N × Fin N) : EuclideanSpace ℝ (Fin 2) :=
  scaledPixelCoord N N p

/-- Definitional equation for `pixelCoord`. -/
theorem pixelCoord_def (N : ℕ) (p : Fin N × Fin N) :
    pixelCoord N p = WithLp.toLp 2 fun k ↦ if k = 0 then (p.1 : ℝ) / N else (p.2 : ℝ) / N := rfl

/-- Evaluation of `pixelCoord` at coordinate `0` and `1`. -/
@[simp, grind =] theorem pixelCoord_apply_zero (N : ℕ) (p : Fin N × Fin N) :
    pixelCoord N p 0 = (p.1 : ℝ) / N := rfl

@[simp, grind =] theorem pixelCoord_apply_one (N : ℕ) (p : Fin N × Fin N) :
    pixelCoord N p 1 = (p.2 : ℝ) / N := rfl

/-- Pixel ground distance `dist (pixelCoord N p) (pixelCoord N q)` on an `N × N` grid. -/
def pixelGridCost (N : ℕ) (p q : Fin N × Fin N) : ℝ := scaledPixelCost N N p q

/-- Definitional equation for `pixelGridCost`. -/
theorem pixelGridCost_def (N : ℕ) (p q : Fin N × Fin N) :
    pixelGridCost N p q = dist (pixelCoord N p) (pixelCoord N q) := rfl

/-- Padded `2N × 2N` pixel coordinate `(p.1 / N, p.2 / N)` matching the `1/N` grid spacing. -/
def paddedPixelCoord (N : ℕ) (p : Fin (2 * N) × Fin (2 * N)) : EuclideanSpace ℝ (Fin 2) :=
  scaledPixelCoord N (2 * N) p

/-- Padded `2N × 2N` pixel ground distance with step size `1 / N`. -/
def paddedPixelCost (N : ℕ) (p q : Fin (2 * N) × Fin (2 * N)) : ℝ :=
  scaledPixelCost N (2 * N) p q

/-- Definitional equation for `paddedPixelCost`. -/
theorem paddedPixelCost_def (N : ℕ) (p q : Fin (2 * N) × Fin (2 * N)) :
    paddedPixelCost N p q = dist (paddedPixelCoord N p) (paddedPixelCoord N q) := rfl

/-- Injectivity of `scaledPixelCoord N M` whenever `0 < N`. -/
theorem scaledPixelCoord_injective {N M : ℕ} (hN : 0 < N) :
    Function.Injective (scaledPixelCoord N M) := by
  intro p q heq
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h0 : (p.1 : ℝ) / N = (q.1 : ℝ) / N := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
  have h1 : (p.2 : ℝ) / N = (q.2 : ℝ) / N := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
  exact Prod.ext (Fin.ext (Nat.cast_injective ((div_left_inj₀ hN0).1 h0)))
    (Fin.ext (Nat.cast_injective ((div_left_inj₀ hN0).1 h1)))

/-- Injectivity of `pixelCoord N` for all `N : ℕ`. -/
theorem pixelCoord_injective (N : ℕ) : Function.Injective (pixelCoord N) := by
  cases N with
  | zero => intro p; exact Fin.elim0 p.1
  | succ n => exact scaledPixelCoord_injective (Nat.succ_pos n)

/-- Exact closed form for `scaledPixelCost N M` whenever `0 < N`. -/
theorem scaledPixelCost_eq {N M : ℕ} (hN : 0 < N) (p q : Fin M × Fin M) :
    scaledPixelCost N M p q = (N : ℝ)⁻¹ * √(((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) := by
  rw [scaledPixelCost, euclideanDist_eq_sqrt_sum, Fin.sum_univ_two]
  have hcoord :
      (scaledPixelCoord N M p 0 - scaledPixelCoord N M q 0) ^ 2 +
          (scaledPixelCoord N M p 1 - scaledPixelCoord N M q 1) ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * (((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) := by
    simp only [scaledPixelCoord_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  rw [hcoord, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Exact Euclidean pixel-distance formula on an `N × N` grid (`0 < N`). -/
theorem pixelGridCost_eq {N : ℕ} (hN : 0 < N) (p q : Fin N × Fin N) :
    pixelGridCost N p q = (N : ℝ)⁻¹ * √(((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) :=
  scaledPixelCost_eq hN p q

/-- Exact Euclidean pixel-distance formula on a padded `2N × 2N` grid (`0 < N`). -/
theorem paddedPixelCost_eq {N : ℕ} (hN : 0 < N) (p q : Fin (2 * N) × Fin (2 * N)) :
    paddedPixelCost N p q = (N : ℝ)⁻¹ * √(((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) :=
  scaledPixelCost_eq hN p q

/-- Zero-cost characterization for `pixelGridCost N`. -/
theorem pixelGridCost_eq_zero_iff (N : ℕ) (p q : Fin N × Fin N) :
    pixelGridCost N p q = 0 ↔ p = q := by
  rw [pixelGridCost_def, dist_eq_zero, (pixelCoord_injective N).eq_iff]

/-- Minimum positive separation `(N : ℝ)⁻¹` between distinct grid points. -/
theorem inv_le_scaledPixelCost_of_ne {N M : ℕ} (hN : 0 < N) {p q : Fin M × Fin M} (hne : p ≠ q) :
    (N : ℝ)⁻¹ ≤ scaledPixelCost N M p q := by
  rw [scaledPixelCost_eq hN]
  have hsq : (1 : ℝ) ≤ ((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2 := by
    have hz : (1 : ℤ) ≤ ((p.1 : ℤ) - q.1) ^ 2 + ((p.2 : ℤ) - q.2) ^ 2 := by
      by_cases h1 : p.1 = q.1
      · have hnz : (p.2 : ℤ) - q.2 ≠ 0 :=
          sub_ne_zero.2 (Int.ofNat_inj.ne.2 (Fin.val_ne_of_ne fun h ↦ hne (Prod.ext h1 h)))
        nlinarith [Int.one_le_abs hnz, sq_abs ((p.2 : ℤ) - q.2), sq_nonneg ((p.1 : ℤ) - q.1)]
      · have hnz : (p.1 : ℤ) - q.1 ≠ 0 := sub_ne_zero.2 (Int.ofNat_inj.ne.2 (Fin.val_ne_of_ne h1))
        nlinarith [Int.one_le_abs hnz, sq_abs ((p.1 : ℤ) - q.1), sq_nonneg ((p.2 : ℤ) - q.2)]
    exact_mod_cast hz
  have hsqrt : (1 : ℝ) ≤ √(((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) := by
    simpa using Real.sqrt_le_sqrt hsq
  calc (N : ℝ)⁻¹ = (N : ℝ)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N : ℝ)⁻¹ * √(((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)

/-- Minimum positive separation `(N : ℝ)⁻¹` between distinct pixels on `Fin N × Fin N`. -/
theorem inv_le_pixelGridCost_of_ne {N : ℕ} {p q : Fin N × Fin N} (hne : p ≠ q) :
    (N : ℝ)⁻¹ ≤ pixelGridCost N p q := by
  cases N with
  | zero => exact Fin.elim0 p.1
  | succ n => exact inv_le_scaledPixelCost_of_ne (Nat.succ_pos n) hne

/-- The minimum positive pixel distance `(N : ℝ)⁻¹` is attained on adjacent pixels when
`2 ≤ N`. -/
theorem exists_pixelGridCost_eq_inv {N : ℕ} (hN : 2 ≤ N) :
    ∃ p q : Fin N × Fin N, p ≠ q ∧ pixelGridCost N p q = (N : ℝ)⁻¹ := by
  let p : Fin N × Fin N := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let q : Fin N × Fin N := (⟨1, by omega⟩, ⟨0, by omega⟩)
  refine ⟨p, q, fun h ↦ by have := congrArg (fun z : Fin N × Fin N ↦ z.1.1) h; simp [p, q] at this,
    ?_⟩
  rw [pixelGridCost_eq (by omega)]; simp [p, q]

/-- Zero-padding of an `N × N` grid measure into an `M × M` grid at offset `(k, k)`. -/
def padMeasureWithOffset (k : ℕ) {N : ℕ} (M : ℕ) (μ : Fin N × Fin N → ℝ) :
    Fin M × Fin M → ℝ := fun p ↦
  if h : k ≤ p.1.1 ∧ p.1.1 < k + N ∧ k ≤ p.2.1 ∧ p.2.1 < k + N then
    μ (⟨p.1.1 - k, by omega⟩, ⟨p.2.1 - k, by omega⟩)
  else 0

/-- Central `N / 2` zero-padding of an `N × N` image measure into a `2N × 2N` grid. -/
def padImageMeasure {N : ℕ} (μ : Fin N × Fin N → ℝ) : Fin (2 * N) × Fin (2 * N) → ℝ :=
  padMeasureWithOffset (N / 2) (2 * N) μ

/-- Definitional equation for `padImageMeasure`. -/
theorem padImageMeasure_def {N : ℕ} (μ : Fin N × Fin N → ℝ) :
    padImageMeasure μ = padMeasureWithOffset (N / 2) (2 * N) μ := rfl

private def embedGrid (k : ℕ) {N M : ℕ} (hk : k + N ≤ M) (q : Fin N × Fin N) :
    Fin M × Fin M := (⟨k + q.1.1, by omega⟩, ⟨k + q.2.1, by omega⟩)

private lemma padMeasureWithOffset_embed (k : ℕ) {N M : ℕ} (hk : k + N ≤ M)
    (μ : Fin N × Fin N → ℝ) (q : Fin N × Fin N) :
    padMeasureWithOffset k M μ (embedGrid k hk q) = μ q := by
  rw [padMeasureWithOffset]
  have hcond : k ≤ (embedGrid k hk q).1.1 ∧ (embedGrid k hk q).1.1 < k + N ∧
      k ≤ (embedGrid k hk q).2.1 ∧ (embedGrid k hk q).2.1 < k + N := by
    simp only [embedGrid]; omega
  split_ifs; congr 1
  exact Prod.ext (Fin.ext (by simp [embedGrid])) (Fin.ext (by simp [embedGrid]))

/-- `padMeasureWithOffset` preserves `IsPosMeasure`. -/
theorem isPosMeasure_padMeasureWithOffset (k : ℕ) {N : ℕ} (M : ℕ) {μ : Fin N × Fin N → ℝ}
    (hμ : IsPosMeasure μ) : IsPosMeasure (padMeasureWithOffset k M μ) := fun p ↦ by
  rw [padMeasureWithOffset]; split_ifs <;> [exact hμ.nonneg _; exact le_rfl]

/-- `padImageMeasure` preserves `IsPosMeasure`. -/
theorem isPosMeasure_padImageMeasure {N : ℕ} {μ : Fin N × Fin N → ℝ} (hμ : IsPosMeasure μ) :
    IsPosMeasure (padImageMeasure μ) := isPosMeasure_padMeasureWithOffset (N / 2) (2 * N) hμ

/-- `padMeasureWithOffset` preserves total mass `posMeasureMass`. -/
theorem posMeasureMass_padMeasureWithOffset (k : ℕ) {N M : ℕ} (hk : k + N ≤ M)
    (μ : Fin N × Fin N → ℝ) :
    posMeasureMass (padMeasureWithOffset k M μ) = posMeasureMass μ := by
  classical
  rw [posMeasureMass_def, posMeasureMass_def]
  let S : Finset (Fin M × Fin M) :=
    Finset.univ.filter fun p ↦ k ≤ p.1.1 ∧ p.1.1 < k + N ∧ k ≤ p.2.1 ∧ p.2.1 < k + N
  have hsub : ∑ p : Fin M × Fin M, padMeasureWithOffset k M μ p =
      ∑ p ∈ S, padMeasureWithOffset k M μ p := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [padMeasureWithOffset]; split_ifs; rfl
  rw [hsub]
  refine (Finset.sum_bij' (fun q _ ↦ embedGrid k hk q)
    (fun p hp ↦ (⟨p.1.1 - k, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩,
      ⟨p.2.1 - k, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩))
    ?_ ?_ ?_ ?_ ?_).symm
  · intro q _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, embedGrid]; omega
  · intro _ _; exact Finset.mem_univ _
  · intro q _; exact Prod.ext (Fin.ext (by simp [embedGrid])) (Fin.ext (by simp [embedGrid]))
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Prod.ext (Fin.ext (by simp [embedGrid]; omega)) (Fin.ext (by simp [embedGrid]; omega))
  · intro q _; exact (padMeasureWithOffset_embed k hk μ q).symm

/-- `padMeasureWithOffset` preserves `IsWeightVec` whenever `k + N ≤ M`. -/
theorem isWeightVec_padMeasureWithOffset (k : ℕ) {N M : ℕ} (hk : k + N ≤ M)
    {μ : Fin N × Fin N → ℝ} (hμ : IsWeightVec μ) :
    IsWeightVec (padMeasureWithOffset k M μ) := by
  rw [isWeightVec_iff_isPosMeasure_and_mass] at hμ ⊢
  exact ⟨isPosMeasure_padMeasureWithOffset k M hμ.1,
    (posMeasureMass_padMeasureWithOffset k hk μ).trans hμ.2⟩

/-- `padImageMeasure` preserves total mass `posMeasureMass`. -/
theorem posMeasureMass_padImageMeasure {N : ℕ} (μ : Fin N × Fin N → ℝ) :
    posMeasureMass (padImageMeasure μ) = posMeasureMass μ :=
  posMeasureMass_padMeasureWithOffset (N / 2) (by omega) μ

/-- `padImageMeasure` preserves `IsWeightVec`. -/
theorem isWeightVec_padImageMeasure {N : ℕ} {μ : Fin N × Fin N → ℝ} (hμ : IsWeightVec μ) :
    IsWeightVec (padImageMeasure μ) := isWeightVec_padMeasureWithOffset (N / 2) (by omega) hμ

/-- For a nonnegative `μ` on a nonempty `N × N` grid, `sSup` of the range of
`padMeasureWithOffset k M μ` equals `sSup (Set.range μ)`. -/
theorem sSup_range_padMeasureWithOffset {k N M : ℕ} (hN : 0 < N) (hk : k + N ≤ M)
    {μ : Fin N × Fin N → ℝ} (hμ : IsPosMeasure μ) :
    sSup (Set.range (padMeasureWithOffset k M μ)) = sSup (Set.range μ) := by
  have hbN := (Set.finite_range μ).bddAbove
  have hbM := (Set.finite_range (padMeasureWithOffset k M μ)).bddAbove
  have hneN : (Set.range μ).Nonempty := ⟨μ (⟨0, hN⟩, ⟨0, hN⟩), ⟨_, rfl⟩⟩
  have hneM : (Set.range (padMeasureWithOffset k M μ)).Nonempty :=
    ⟨padMeasureWithOffset k M μ (embedGrid k hk (⟨0, hN⟩, ⟨0, hN⟩)), ⟨_, rfl⟩⟩
  refine le_antisymm (csSup_le hneM ?_) (csSup_le hneN ?_)
  · rintro _ ⟨p, rfl⟩; rw [padMeasureWithOffset]; split_ifs
    · exact le_csSup hbN ⟨_, rfl⟩
    · exact (hμ.nonneg (⟨0, hN⟩, ⟨0, hN⟩)).trans (le_csSup hbN ⟨_, rfl⟩)
  · rintro _ ⟨q, rfl⟩; rw [← padMeasureWithOffset_embed k hk μ q]; exact le_csSup hbM ⟨_, rfl⟩

/-- `padImageMeasure` preserves `sSup (Set.range ·)` for nonnegative `N × N` measures (`0 < N`). -/
theorem sSup_range_padImageMeasure {N : ℕ} (hN : 0 < N) {μ : Fin N × Fin N → ℝ}
    (hμ : IsPosMeasure μ) : sSup (Set.range (padImageMeasure μ)) = sSup (Set.range μ) :=
  sSup_range_padMeasureWithOffset hN (by omega) hμ

/-- `padMeasureWithOffset` preserves `Finset.univ.sup'` on nonempty grids for nonnegative `μ`. -/
theorem sup'_padMeasureWithOffset {k N M : ℕ} (hN : 0 < N) (hk : k + N ≤ M)
    {μ : Fin N × Fin N → ℝ} (hμ : IsPosMeasure μ)
    (hneN : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (hneM : (Finset.univ : Finset (Fin M × Fin M)).Nonempty) :
    Finset.univ.sup' hneM (padMeasureWithOffset k M μ) = Finset.univ.sup' hneN μ := by
  refine le_antisymm (Finset.sup'_le hneM _ fun p _ ↦ ?_) (Finset.sup'_le hneN _ fun q _ ↦ ?_)
  · rw [padMeasureWithOffset]; split_ifs
    · exact Finset.le_sup' μ (Finset.mem_univ _)
    · exact (hμ.nonneg (⟨0, hN⟩, ⟨0, hN⟩)).trans (Finset.le_sup' μ (Finset.mem_univ _))
  · rw [← padMeasureWithOffset_embed k hk μ q]; exact Finset.le_sup' _ (Finset.mem_univ _)

/-- `padImageMeasure` preserves `Finset.univ.sup'` on nonempty `N × N` grids for nonnegative `μ`. -/
theorem sup'_padImageMeasure {N : ℕ} (hN : 0 < N) {μ : Fin N × Fin N → ℝ} (hμ : IsPosMeasure μ)
    (hneN : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (hne2N : (Finset.univ : Finset (Fin (2 * N) × Fin (2 * N))).Nonempty) :
    Finset.univ.sup' hne2N (padImageMeasure μ) = Finset.univ.sup' hneN μ :=
  sup'_padMeasureWithOffset hN (by omega) hμ hneN hne2N

/-- The uniform upper-bound function `p ↦ θ * max μ` defining `K_{θ, μ}`. -/
def projGridBound {ι : Type*} (μ : ι → ℝ) (θ : ℝ) : ι → ℝ :=
  fun _ ↦ θ * sSup (Set.range μ)

/-- Definitional equation for `projGridBound`. -/
theorem projGridBound_def {ι : Type*} (μ : ι → ℝ) (θ : ℝ) :
    projGridBound μ θ = fun _ ↦ θ * sSup (Set.range μ) := rfl

/-- Evaluation of `projGridBound`. -/
@[simp, grind =] theorem projGridBound_apply {ι : Type*} (μ : ι → ℝ) (θ : ℝ)
    (p : ι) : projGridBound μ θ p = θ * sSup (Set.range μ) := rfl

/-- On a nonempty finite index type, `projGridBound μ θ p` equals `θ * Finset.univ.sup' hne μ`. -/
theorem projGridBound_eq_mul_sup' {ι : Type*} [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    (μ : ι → ℝ) (θ : ℝ) (p : ι) : projGridBound μ θ p = θ * Finset.univ.sup' hne μ := by
  rw [projGridBound_apply]; congr 1
  obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' hne μ
  let _ : Nonempty ι := Finset.univ_nonempty_iff.1 hne
  refine le_antisymm (csSup_le (Set.range_nonempty μ) ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact Finset.le_sup' μ (Finset.mem_univ i)
  · rw [hq₀]; exact le_csSup (Set.finite_range μ).bddAbove ⟨q₀, rfl⟩

/-- `projGridBound μ θ` is a positive measure whenever `μ` is a weight vector and `0 ≤ θ`. -/
theorem isPosMeasure_projGridBound {ι : Type*} [Fintype ι] {μ : ι → ℝ} (hμ : IsWeightVec μ)
    {θ : ℝ} (hθ : 0 ≤ θ) : IsPosMeasure (projGridBound μ θ) := fun _ ↦ by
  obtain ⟨i₀⟩ := hμ.nonempty
  have hs : 0 ≤ sSup (Set.range μ) :=
    (hμ.nonneg i₀).trans (le_csSup (Set.finite_range μ).bddAbove ⟨i₀, rfl⟩)
  rw [projGridBound_apply]; exact mul_nonneg hθ hs

/-- Characterization of nonemptiness of `K_{θ, μ} = upperBoundedProbSet (projGridBound μ θ)`. -/
theorem nonempty_upperBoundedProbSet_projGridBound_iff {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : IsWeightVec μ) {θ : ℝ} (hθ : 0 ≤ θ) :
    (upperBoundedProbSet (projGridBound μ θ)).Nonempty ↔
      (Fintype.card ι : ℝ)⁻¹ ≤ θ * sSup (Set.range μ) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hμ.nonempty)
  rw [nonempty_upperBoundedProbSet_iff, posMeasureMass_def]
  simp only [projGridBound_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨fun ⟨_, hmass⟩ ↦ (inv_le_iff_one_le_mul₀' hcard).2 hmass,
    fun hle ↦ ⟨isPosMeasure_projGridBound hμ hθ, (inv_le_iff_one_le_mul₀' hcard).1 hle⟩⟩

/-- On an `M × M` zero-padded grid (`0 < N`, `k + N ≤ M`), `posMeasureMass` of
`projGridBound (padMeasureWithOffset k M μ) θ` is at least `1` whenever `(N : ℝ)^2 / M^2 ≤ θ`. -/
theorem one_le_posMeasureMass_projGridBound_padMeasureWithOffset {k N M : ℕ} (hN : 0 < N)
    (hk : k + N ≤ M) {μ : Fin N × Fin N → ℝ} (hμ : IsWeightVec μ) {θ : ℝ}
    (hθ : (N : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤ θ) :
    1 ≤ posMeasureMass (projGridBound (padMeasureWithOffset k M μ) θ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hsup : ((N : ℝ) ^ 2)⁻¹ ≤ sSup (Set.range μ) := by
    have hsum : (1 : ℝ) ≤ (N : ℝ) ^ 2 * sSup (Set.range μ) := by
      calc (1 : ℝ) = ∑ q : Fin N × Fin N, μ q := hμ.sum_eq_one.symm
        _ ≤ ∑ _q : Fin N × Fin N, sSup (Set.range μ) :=
          Finset.sum_le_sum fun q _ ↦ le_csSup (Set.finite_range μ).bddAbove ⟨q, rfl⟩
        _ = (N : ℝ) ^ 2 * sSup (Set.range μ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]; ring
    exact (inv_le_iff_one_le_mul₀' (by positivity)).2 hsum
  have hspad := sSup_range_padMeasureWithOffset hN hk hμ.nonneg
  rw [posMeasureMass_def]
  simp only [projGridBound_apply, hspad, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  have hcard_eq : ((M * M : ℕ) : ℝ) = (M : ℝ) ^ 2 := by push_cast; ring
  have h1 : (M : ℝ) ^ 2 * ((N : ℝ) ^ 2 / (M : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) = 1 := by
    have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hNpos.ne'
    have hM2 : (M : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hMpos.ne'
    field_simp
  have hθ0 : 0 ≤ θ := (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2 / (M : ℝ) ^ 2).trans hθ
  have hmul : (M : ℝ) ^ 2 * ((N : ℝ) ^ 2 / (M : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) ≤
      (M : ℝ) ^ 2 * (θ * sSup (Set.range μ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hθ hsup (by positivity) hθ0) (by positivity)
  rw [hcard_eq]; linarith

/-- On a `2N × 2N` zero-padded grid (`0 < N`), `posMeasureMass` of
`projGridBound (padImageMeasure μ) θ` is at least `1` whenever `IsWeightVec μ` and `1 / 4 ≤ θ`. -/
theorem one_le_posMeasureMass_projGridBound_padImageMeasure {N : ℕ} (hN : 0 < N)
    {μ : Fin N × Fin N → ℝ} (hμ : IsWeightVec μ) {θ : ℝ} (hθ : 1 / 4 ≤ θ) :
    1 ≤ posMeasureMass (projGridBound (padImageMeasure μ) θ) := by
  refine one_le_posMeasureMass_projGridBound_padMeasureWithOffset hN (by omega) hμ ?_
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hEq : (N : ℝ) ^ 2 / ((2 * N : ℕ) : ℝ) ^ 2 = 1 / 4 := by
    push_cast; field_simp; ring
  linarith

/-- Nonemptiness of `K_{θ, padImageMeasure μ}` on a `2N × 2N` padded grid for `0 < N` and
`1 / 4 ≤ θ`. -/
theorem nonempty_upperBoundedProbSet_projGridBound_padImageMeasure {N : ℕ} (hN : 0 < N)
    {μ : Fin N × Fin N → ℝ} (hμ : IsWeightVec μ) {θ : ℝ} (hθ : 1 / 4 ≤ θ) :
    (upperBoundedProbSet (projGridBound (padImageMeasure μ) θ)).Nonempty :=
  (nonempty_upperBoundedProbSet_iff _).2
    ⟨isPosMeasure_projGridBound (isWeightVec_padImageMeasure hμ) (by linarith),
      one_le_posMeasureMass_projGridBound_padImageMeasure hN hμ hθ⟩

/-- Exact link between `minSaturationThreshold` for `constUtility` against an upper bound `f` and
the infimum of `discreteWassersteinInfCost c μ ρ` over `ρ ∈ upperBoundedProbSet f`. -/
theorem minSaturationThreshold_constUtility_cost_eq_sInf_upperBoundedProbSet {ι : Type*}
    [Fintype ι] {c : ι → ι → ℝ} (hc : ∀ i j, 0 ≤ c i j) {μ f : ι → ℝ} (hμ : IsWeightVec μ)
    (hf : IsPosMeasure f) (hmass : 1 ≤ posMeasureMass f) :
    minSaturationThreshold c (fun _ ↦ constUtility) μ f =
      sInf ((fun ρ ↦ discreteWassersteinInfCost c μ ρ) '' upperBoundedProbSet f) ∧
    ∃ ρ ∈ upperBoundedProbSet f,
      discreteWassersteinInfCost c μ ρ = minSaturationThreshold c (fun _ ↦ constUtility) μ f := by
  set τ : ℝ := minSaturationThreshold c (fun _ ↦ constUtility) μ f
  obtain ⟨η, hη, hsum⟩ :=
    exists_isMaxNearbyFlow_constUtility_minSaturationThreshold c hμ hf.nonneg hmass
  obtain ⟨hW, hle_f⟩ := hη.isNearbyFlow.isDiscreteCoupling_marginals_of_sum_eq_one hμ hsum
  set ζ : ι → ℝ := fun j ↦ ∑ i, η i j
  have hζ_wt : IsWeightVec ζ :=
    ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ hη.isNearbyFlow.nonneg i j,
      by rw [Finset.sum_comm]; exact hsum⟩
  have hζ_mem : ζ ∈ upperBoundedProbSet f := ⟨hζ_wt, hle_f⟩
  have hζ_le : discreteWassersteinInfCost c μ ζ ≤ τ :=
    (discreteWassersteinInfCost_le_iff c hμ hζ_wt τ).2
      ⟨η, hW, fun i j hlt ↦ hη.isNearbyFlow.eq_zero_of_lt hlt⟩
  have hle_all : ∀ ρ ∈ upperBoundedProbSet f, τ ≤ discreteWassersteinInfCost c μ ρ := fun ρ hρ ↦ by
    obtain ⟨W, hW', hsupp⟩ := (discreteWassersteinInfCost_le_iff c hμ hρ.1 _).1 le_rfl
    have hflow : IsNearbyFlow c (discreteWassersteinInfCost c μ ρ) μ f W :=
      ⟨hW'.nonneg, hsupp, fun j ↦ (hW'.sum_fst j).le.trans (hρ.2 j), fun i ↦ (hW'.sum_snd i).le⟩
    have hsumW := hW'.sum_sum_eq_one hμ
    refine minSaturationThreshold_le ⟨discreteWassersteinInfCost_nonneg hc μ ρ, W,
      ⟨hflow, fun η' hη' ↦ ?_⟩, hsumW⟩
    rw [nearbyObjective_constUtility_of_isNearbyFlow hη',
      nearbyObjective_constUtility_of_isNearbyFlow hflow, hsumW]
    exact hη'.sum_le_one hμ
  have hζ_eq : discreteWassersteinInfCost c μ ζ = τ := le_antisymm hζ_le (hle_all ζ hζ_mem)
  refine ⟨le_antisymm (le_csInf ⟨_, ζ, hζ_mem, rfl⟩ ?_) (csInf_le ⟨0, ?_⟩ ⟨ζ, hζ_mem, hζ_eq⟩),
    ζ, hζ_mem, hζ_eq⟩
  · rintro _ ⟨ρ, hρ, rfl⟩; exact hle_all ρ hρ
  · rintro _ ⟨ρ, _, rfl⟩; exact discreteWassersteinInfCost_nonneg hc μ ρ

/-- **No saturation strictly below `(N : ℝ)⁻¹` on scaled pixel grids.** -/
theorem not_mem_saturationThresholds_lt_inv_scaledPixelCost {N M : ℕ} (hN : 0 < N)
    (s : ℝ → (Fin M × Fin M) → (Fin M × Fin M) → ℝ) {μ : Fin M × Fin M → ℝ} (hμ : IsWeightVec μ)
    {θ : ℝ} (hθ : θ < 1) {t : ℝ} (ht : t < (N : ℝ)⁻¹) :
    t ∉ saturationThresholds (scaledPixelCost N M) s μ (projGridBound μ θ) := by
  classical
  rintro ⟨_, η, hη, hsum⟩
  have hdiag : ∀ p q : Fin M × Fin M, p ≠ q → η p q = 0 := fun p q hne ↦
    hη.isNearbyFlow.eq_zero_of_lt (ht.trans_le (inv_le_scaledPixelCost_of_ne hN hne))
  obtain ⟨hW, hle_bound⟩ := hη.isNearbyFlow.isDiscreteCoupling_marginals_of_sum_eq_one hμ hsum
  have hle_diag : ∀ p : Fin M × Fin M, μ p ≤ θ * sSup (Set.range μ) := fun p ↦ by
    have hrow : μ p = η p p := by
      rw [← hW.sum_snd p, Finset.sum_eq_single p (fun q _ hne ↦ hdiag p q hne.symm)
        (fun h ↦ absurd (Finset.mem_univ p) h)]
    have hcol : ∑ q, η q p = η p p :=
      Finset.sum_eq_single p (fun q _ hne ↦ hdiag q p hne) (fun h ↦ absurd (Finset.mem_univ p) h)
    calc μ p = η p p := hrow
      _ = ∑ q, η q p := hcol.symm
      _ ≤ projGridBound μ θ p := hle_bound p
      _ = θ * sSup (Set.range μ) := rfl
  let _ : Nonempty (Fin M × Fin M) := hμ.nonempty
  obtain ⟨pstar, _, hpstar⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin M × Fin M)).Nonempty) μ
  have hsup_eq : sSup (Set.range μ) = μ pstar := by
    rw [← hpstar]
    refine le_antisymm (csSup_le (Set.range_nonempty μ) ?_)
      (le_csSup (Set.finite_range μ).bddAbove ⟨pstar, hpstar.symm⟩)
    rintro _ ⟨q, rfl⟩; exact Finset.le_sup' μ (Finset.mem_univ q)
  have hpos : 0 < μ pstar := by
    by_contra hle0
    have h0 : μ pstar = 0 := le_antisymm (not_lt.1 hle0) (hμ.nonneg pstar)
    have h1 : ∑ q, μ q = 0 := Finset.sum_eq_zero fun q _ ↦ by
      have hq : μ q ≤ μ pstar := hpstar ▸ Finset.le_sup' μ (Finset.mem_univ q)
      linarith [hμ.nonneg q]
    linarith [hμ.sum_eq_one]
  have hcontra := hle_diag pstar; rw [hsup_eq] at hcontra; nlinarith

/-- `0` is not a saturation threshold for `pixelGridCost N` against `projGridBound μ θ` when
`0 < N`, `IsWeightVec μ`, and `θ < 1`. -/
theorem zero_notMem_saturationThresholds_pixelGridCost {N : ℕ} (hN : 0 < N)
    (s : ℝ → (Fin N × Fin N) → (Fin N × Fin N) → ℝ) {μ : Fin N × Fin N → ℝ} (hμ : IsWeightVec μ)
    {θ : ℝ} (hθ : θ < 1) :
    (0 : ℝ) ∉ saturationThresholds (pixelGridCost N) s μ (projGridBound μ θ) :=
  not_mem_saturationThresholds_lt_inv_scaledPixelCost hN s hμ hθ (by positivity)

/-- On an `N × N` pixel grid (`0 < N`) with `IsWeightVec μ`, `θ < 1`, and an attained minimal
saturation threshold, `(N : ℝ)⁻¹ ≤ minSaturationThreshold` against `projGridBound μ θ`. -/
theorem inv_le_minSaturationThreshold_pixelGridCost {N : ℕ} (hN : 0 < N)
    (s : ℝ → (Fin N × Fin N) → (Fin N × Fin N) → ℝ) {μ : Fin N × Fin N → ℝ} (hμ : IsWeightVec μ)
    {θ : ℝ} (hθ : θ < 1)
    (hmem : minSaturationThreshold (pixelGridCost N) s μ (projGridBound μ θ) ∈
      saturationThresholds (pixelGridCost N) s μ (projGridBound μ θ)) :
    (N : ℝ)⁻¹ ≤ minSaturationThreshold (pixelGridCost N) s μ (projGridBound μ θ) := by
  by_contra hlt
  exact not_mem_saturationThresholds_lt_inv_scaledPixelCost hN s hμ hθ (not_le.1 hlt) hmem

/-- On a `2N × 2N` zero-padded pixel grid (`0 < N`) with `IsWeightVec μ` and `1 / 4 ≤ θ < 1`,
`(N : ℝ)⁻¹ ≤ minSaturationThreshold` for `constUtility` against `projGridBound`. -/
theorem inv_le_minSaturationThreshold_paddedPixelCost_padImageMeasure {N : ℕ} (hN : 0 < N)
    {μ : Fin N × Fin N → ℝ} (hμ : IsWeightVec μ) {θ : ℝ} (hθ_lo : 1 / 4 ≤ θ) (hθ_hi : θ < 1) :
    (N : ℝ)⁻¹ ≤ minSaturationThreshold (paddedPixelCost N) (fun _ ↦ constUtility)
      (padImageMeasure μ) (projGridBound (padImageMeasure μ) θ) := by
  have hpad := isWeightVec_padImageMeasure hμ
  have hmem := minSaturationThreshold_mem_saturationThresholds_constUtility (paddedPixelCost N)
    hpad (isPosMeasure_projGridBound hpad (by linarith)).nonneg
    (one_le_posMeasureMass_projGridBound_padImageMeasure hN hμ hθ_lo)
  by_contra hlt
  exact not_mem_saturationThresholds_lt_inv_scaledPixelCost hN (fun _ ↦ constUtility) hpad hθ_hi
    (not_le.1 hlt) hmem

/-- Analogous `(N : ℝ)⁻¹` lower bound on a `2N × 2N` zero-padded pixel grid (`0 < N`,
`1 / 4 ≤ θ < 1`) for the complementary cost utility `compCostUtility`. -/
theorem inv_le_minSaturationThreshold_paddedPixelCost_compCost {N : ℕ} (hN : 0 < N)
    {μ : Fin N × Fin N → ℝ} (hμ : IsWeightVec μ) {θ : ℝ} (hθ_lo : 1 / 4 ≤ θ) (hθ_hi : θ < 1) :
    (N : ℝ)⁻¹ ≤ minSaturationThreshold (paddedPixelCost N)
      (compCostUtility (paddedPixelCost N))
      (padImageMeasure μ) (projGridBound (padImageMeasure μ) θ) := by
  have hpad := isWeightVec_padImageMeasure hμ
  have hmem := minSaturationThreshold_mem_saturationThresholds_compCost (paddedPixelCost N)
    hpad (isPosMeasure_projGridBound hpad (by linarith)).nonneg
    (one_le_posMeasureMass_projGridBound_padImageMeasure hN hμ hθ_lo)
  by_contra hlt
  exact not_mem_saturationThresholds_lt_inv_scaledPixelCost hN (compCostUtility (paddedPixelCost N))
    hpad hθ_hi (not_le.1 hlt) hmem

/-- Every `ρ ∈ upperBoundedProbSet (projGridBound μ θ)` on an `N × N` pixel grid (`0 < N`,
`IsWeightVec μ`, `θ < 1`) satisfies `(N : ℝ)⁻¹ ≤ discreteWassersteinInfCost` from `μ` to `ρ`. -/
theorem inv_le_discreteWassersteinInfCost_upperBoundedProbSet_pixelGridCost {N : ℕ} (hN : 0 < N)
    {μ : Fin N × Fin N → ℝ} (hμ : IsWeightVec μ) {θ : ℝ} (hθ : θ < 1) {ρ : Fin N × Fin N → ℝ}
    (hρ : ρ ∈ upperBoundedProbSet (projGridBound μ θ)) :
    (N : ℝ)⁻¹ ≤ discreteWassersteinInfCost (pixelGridCost N) μ ρ := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨W, hW, hsupp⟩ :=
    (discreteWassersteinInfCost_le_iff (pixelGridCost N) hμ hρ.1 _).1 le_rfl
  have hflow : IsNearbyFlow (pixelGridCost N) (discreteWassersteinInfCost (pixelGridCost N) μ ρ)
      μ (projGridBound μ θ) W :=
    ⟨hW.nonneg, hsupp, fun q ↦ (hW.sum_fst q).le.trans (hρ.2 q), fun p ↦ (hW.sum_snd p).le⟩
  have hsum := hW.sum_sum_eq_one hμ
  have hmax : IsMaxNearbyFlow (pixelGridCost N) (discreteWassersteinInfCost (pixelGridCost N) μ ρ)
      constUtility μ (projGridBound μ θ) W := ⟨hflow, fun η' hη' ↦ by
    rw [nearbyObjective_constUtility_of_isNearbyFlow hη',
      nearbyObjective_constUtility_of_isNearbyFlow hflow, hsum]
    exact hη'.sum_le_one hμ⟩
  exact not_mem_saturationThresholds_lt_inv_scaledPixelCost hN (fun _ ↦ constUtility) hμ hθ hlt
    ⟨discreteWassersteinInfCost_nonneg (fun _ _ ↦ dist_nonneg) μ ρ, W, hmax, hsum⟩

end PixelGridAndProjection

end Papers.arxiv_2508_10589
