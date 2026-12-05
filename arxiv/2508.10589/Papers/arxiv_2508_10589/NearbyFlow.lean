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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

/-!
# The Maximum Nearby Flow Problem and Infinity Wasserstein Distance

This module formalizes Section 3 and Subsection 3.1 of Auricchio, Loli, and Veneroni,
*On the computation of the infinity Wasserstein distance and the Wasserstein Projection Problem*
(`arXiv:2508.10589v1`), developing the Maximum Nearby Flow (MNF) problem, the minimal saturation
threshold, and its equivalence with the infinity Wasserstein distance.

## Main declarations

- Nearby sets and balls: `nearbyPairs`, `nearbyBallLeft`, `nearbyBallRight`, `nearbyBall`,
  `euclidNearbyPairs`.
- Nearby flows and bounds: `IsNearbyFlow`, `zero_isNearbyFlow`, `IsNearbyFlow.sum_le_min`,
  `IsNearbyFlow.sum_le_one`, `IsNearbyFlow.sum_le_min_one`, `isCompact_setOf_isNearbyFlow`,
  `IsNearbyFlow.mono_threshold`, `IsNearbyFlow.isDiscreteCoupling_of_sum_eq_one`,
  `IsNearbyFlow.isDiscreteCoupling_marginals_of_sum_eq_one`.
- MNF problem, utilities, and saturation: `nearbyObjective`, `IsMaxNearbyFlow`, `nearbyMaxValue`,
  `exists_isMaxNearbyFlow`, `constUtility`, `nearbyMaxValue_constUtility_le_one`,
  `compCostUtility`, `exists_isMaxNearbyFlow_sum_eq_one_of_le`.
- Minimal saturation threshold and attainment: `saturationThresholds`, `minSaturationThreshold`,
  `saturationThresholds_nonempty`, `minSaturationThreshold_nonneg`,
  `minSaturationThreshold_mem_saturationThresholds`,
  `minSaturationThreshold_mem_saturationThresholds_constUtility`,
  `minSaturationThreshold_mem_saturationThresholds_compCost`.
- Infinity Wasserstein characterization: `minSaturationThreshold_constUtility_eq_sInf`,
  `exists_isDiscreteCoupling_minSaturationThreshold`,
  `ennreal_ofReal_minSaturationThreshold_constUtility_eq_wassersteinEDist_top`,
  `minSaturationThreshold_constUtility_eq_toReal_wassersteinEDist_top`,
  `ennreal_ofReal_minSaturationThreshold_constUtility_euclid_eq`,
  `ennreal_ofReal_minSaturationThreshold_constUtility_finset_euclid_eq`.

## Source correspondence

- `main.tex`, Section 3 (Eqs. (12)–(15), Definition 2 / Eq. (16)),
  and Subsection 3.1 (Theorem 1).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2508_10589

/-! ### 1. Nearby sets and radius-`t` balls -/

section NearbySets

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The set of nearby index pairs `(i, j)` whose ground cost `c i j` is at most threshold `t`. -/
def nearbyPairs (c : ι → κ → ℝ) (t : ℝ) : Finset (ι × κ) :=
  Finset.univ.filter fun p ↦ c p.1 p.2 ≤ t

/-- Definitional equation for `nearbyPairs`. -/
theorem nearbyPairs_def (c : ι → κ → ℝ) (t : ℝ) :
    nearbyPairs c t = Finset.univ.filter fun p ↦ c p.1 p.2 ≤ t :=
  rfl

/-- Membership characterization for `nearbyPairs`. -/
@[simp, grind =]
theorem mem_nearbyPairs (c : ι → κ → ℝ) (t : ℝ) (p : ι × κ) :
    p ∈ nearbyPairs c t ↔ c p.1 p.2 ≤ t := by
  simp [nearbyPairs_def]

/-- Monotonicity of `nearbyPairs` in the threshold `t`. -/
theorem nearbyPairs_mono (c : ι → κ → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    nearbyPairs c t₁ ⊆ nearbyPairs c t₂ := by
  intro p hp
  rw [mem_nearbyPairs] at hp ⊢
  exact hp.trans ht

/-- When the threshold dominates every ground cost, `nearbyPairs` equals `Finset.univ`. -/
theorem nearbyPairs_eq_univ_of_le (c : ι → κ → ℝ) {t : ℝ} (hct : ∀ i j, c i j ≤ t) :
    nearbyPairs c t = Finset.univ := by
  ext p
  simp [hct p.1 p.2]

end NearbySets

section NearbyBalls

/-- The outgoing radius-`t` ball of indices `j : κ` within cost `t` from `i : ι`. -/
def nearbyBallLeft {ι κ : Type*} [Fintype κ] (c : ι → κ → ℝ) (t : ℝ) (i : ι) : Finset κ :=
  Finset.univ.filter fun j ↦ c i j ≤ t

/-- Definitional equation for `nearbyBallLeft`. -/
theorem nearbyBallLeft_def {ι κ : Type*} [Fintype κ] (c : ι → κ → ℝ) (t : ℝ) (i : ι) :
    nearbyBallLeft c t i = Finset.univ.filter fun j ↦ c i j ≤ t :=
  rfl

/-- Membership characterization for `nearbyBallLeft`. -/
@[simp, grind =]
theorem mem_nearbyBallLeft {ι κ : Type*} [Fintype κ] (c : ι → κ → ℝ) (t : ℝ) (i : ι) (j : κ) :
    j ∈ nearbyBallLeft c t i ↔ c i j ≤ t := by
  simp [nearbyBallLeft_def]

/-- Monotonicity of `nearbyBallLeft` in the threshold `t`. -/
theorem nearbyBallLeft_mono {ι κ : Type*} [Fintype κ] (c : ι → κ → ℝ) (i : ι)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    nearbyBallLeft c t₁ i ⊆ nearbyBallLeft c t₂ i := by
  intro j hj
  rw [mem_nearbyBallLeft] at hj ⊢
  exact hj.trans ht

/-- The incoming radius-`t` ball of indices `i : ι` within cost `t` to `j : κ`. -/
def nearbyBallRight {ι κ : Type*} [Fintype ι] (c : ι → κ → ℝ) (t : ℝ) (j : κ) : Finset ι :=
  Finset.univ.filter fun i ↦ c i j ≤ t

/-- Definitional equation for `nearbyBallRight`. -/
theorem nearbyBallRight_def {ι κ : Type*} [Fintype ι] (c : ι → κ → ℝ) (t : ℝ) (j : κ) :
    nearbyBallRight c t j = Finset.univ.filter fun i ↦ c i j ≤ t :=
  rfl

/-- Membership characterization for `nearbyBallRight`. -/
@[simp, grind =]
theorem mem_nearbyBallRight {ι κ : Type*} [Fintype ι] (c : ι → κ → ℝ) (t : ℝ) (j : κ) (i : ι) :
    i ∈ nearbyBallRight c t j ↔ c i j ≤ t := by
  simp [nearbyBallRight_def]

/-- Monotonicity of `nearbyBallRight` in the threshold `t`. -/
theorem nearbyBallRight_mono {ι κ : Type*} [Fintype ι] (c : ι → κ → ℝ) (j : κ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    nearbyBallRight c t₁ j ⊆ nearbyBallRight c t₂ j := by
  intro i hi
  rw [mem_nearbyBallRight] at hi ⊢
  exact hi.trans ht

end NearbyBalls

section MetricNearbySets

/-- The radius-`t` ball inside a finite pseudometric subset `X` centered at `x : ↥X`. -/
def nearbyBall {α : Type*} [PseudoMetricSpace α] (X : Finset α) (t : ℝ) (x : ↥X) : Finset ↥X :=
  nearbyBallLeft (fun a b : ↥X ↦ dist (a : α) b) t x

/-- Definitional equation for `nearbyBall`. -/
theorem nearbyBall_def {α : Type*} [PseudoMetricSpace α] (X : Finset α) (t : ℝ) (x : ↥X) :
    nearbyBall X t x = nearbyBallLeft (fun a b : ↥X ↦ dist (a : α) b) t x :=
  rfl

/-- Membership characterization for `nearbyBall`. -/
@[simp, grind =]
theorem mem_nearbyBall {α : Type*} [PseudoMetricSpace α] (X : Finset α) (t : ℝ) (x y : ↥X) :
    y ∈ nearbyBall X t x ↔ dist (x : α) y ≤ t := by
  simp [nearbyBall_def]

/-- Symmetry of membership in `nearbyBall`. -/
theorem mem_nearbyBall_comm {α : Type*} [PseudoMetricSpace α] (X : Finset α) (t : ℝ) (x y : ↥X) :
    y ∈ nearbyBall X t x ↔ x ∈ nearbyBall X t y := by
  simp [dist_comm]

/-- On `↥X`, `nearbyBallLeft` for `dist` coincides with `nearbyBall`. -/
theorem nearbyBallLeft_dist_eq {α : Type*} [PseudoMetricSpace α] (X : Finset α) (t : ℝ)
    (x : ↥X) :
    nearbyBallLeft (fun a b : ↥X ↦ dist (a : α) b) t x = nearbyBall X t x :=
  rfl

/-- On `↥X`, `nearbyBallRight` for `dist` coincides with `nearbyBall`. -/
theorem nearbyBallRight_dist_eq {α : Type*} [PseudoMetricSpace α] (X : Finset α) (t : ℝ)
    (y : ↥X) :
    nearbyBallRight (fun a b : ↥X ↦ dist (a : α) b) t y = nearbyBall X t y := by
  ext x
  simp [dist_comm]

/-- The nearby pairs in a finite Euclidean point cloud `X ⊆ ℝⁿ` at threshold `t`. -/
def euclidNearbyPairs {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    Finset (↥X × ↥X) :=
  nearbyPairs (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t

/-- Definitional equation for `euclidNearbyPairs`. -/
theorem euclidNearbyPairs_def {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    euclidNearbyPairs X t =
      nearbyPairs (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b) t :=
  rfl

/-- Membership characterization for `euclidNearbyPairs`. -/
@[simp, grind =]
theorem mem_euclidNearbyPairs {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (p : ↥X × ↥X) :
    p ∈ euclidNearbyPairs X t ↔ dist (p.1 : EuclideanSpace ℝ (Fin n)) p.2 ≤ t := by
  simp [euclidNearbyPairs_def]

/-- Norm characterization of membership in `euclidNearbyPairs`. -/
theorem mem_euclidNearbyPairs_norm_iff {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (p : ↥X × ↥X) :
    p ∈ euclidNearbyPairs X t ↔ ‖(p.1 : EuclideanSpace ℝ (Fin n)) - p.2‖ ≤ t := by
  simp [dist_eq_norm]

end MetricNearbySets

/-! ### 2. Nearby flows and mass bounds -/

section NearbyFlowPred

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A real matrix `η : ι → κ → ℝ` is a **nearby flow** between `μ` and `ν` at threshold `t` if
all entries are nonnegative, entries outside `nearbyPairs c t` vanish, each column sum is bounded
above by `ν j`, and each row sum is bounded above by `μ i`. -/
def IsNearbyFlow (c : ι → κ → ℝ) (t : ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (η : ι → κ → ℝ) : Prop :=
  (∀ i j, 0 ≤ η i j) ∧ (∀ i j, t < c i j → η i j = 0) ∧
    (∀ j, ∑ i, η i j ≤ ν j) ∧ (∀ i, ∑ j, η i j ≤ μ i)

/-- Definitional equation for `IsNearbyFlow`. -/
theorem isNearbyFlow_def (c : ι → κ → ℝ) (t : ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (η : ι → κ → ℝ) :
    IsNearbyFlow c t μ ν η =
      ((∀ i j, 0 ≤ η i j) ∧ (∀ i j, t < c i j → η i j = 0) ∧
        (∀ j, ∑ i, η i j ≤ ν j) ∧ (∀ i, ∑ j, η i j ≤ μ i)) :=
  rfl

/-- Characterization of `IsNearbyFlow`. -/
@[simp, grind =]
theorem isNearbyFlow_iff (c : ι → κ → ℝ) (t : ℝ) (μ : ι → ℝ) (ν : κ → ℝ) (η : ι → κ → ℝ) :
    IsNearbyFlow c t μ ν η ↔
      (∀ i j, 0 ≤ η i j) ∧ (∀ i j, t < c i j → η i j = 0) ∧
        (∀ j, ∑ i, η i j ≤ ν j) ∧ (∀ i, ∑ j, η i j ≤ μ i) :=
  Iff.rfl

/-- Every entry of a nearby flow is nonnegative. -/
theorem IsNearbyFlow.nonneg {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ}
    (hη : IsNearbyFlow c t μ ν η) (i : ι) (j : κ) : 0 ≤ η i j :=
  hη.1 i j

/-- Entries of a nearby flow vanish whenever the cost strictly exceeds the threshold. -/
theorem IsNearbyFlow.eq_zero_of_lt {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) {i : ι} {j : κ} (hlt : t < c i j) :
    η i j = 0 :=
  hη.2.1 i j hlt

/-- Each column sum of a nearby flow is at most the corresponding entry of `ν`. -/
theorem IsNearbyFlow.sum_fst_le {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (j : κ) : ∑ i, η i j ≤ ν j :=
  hη.2.2.1 j

/-- Each row sum of a nearby flow is at most the corresponding entry of `μ`. -/
theorem IsNearbyFlow.sum_snd_le {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (i : ι) : ∑ j, η i j ≤ μ i :=
  hη.2.2.2 i

/-- Every entry of a nearby flow is bounded above by its row capacity `μ i`. -/
theorem IsNearbyFlow.le_left {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ}
    (hη : IsNearbyFlow c t μ ν η) (i : ι) (j : κ) : η i j ≤ μ i :=
  (Finset.single_le_sum (fun j' _ ↦ hη.nonneg i j') (Finset.mem_univ j)).trans (hη.sum_snd_le i)

/-- Every entry of a nearby flow is bounded above by its column capacity `ν j`. -/
theorem IsNearbyFlow.le_right {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ}
    (hη : IsNearbyFlow c t μ ν η) (i : ι) (j : κ) : η i j ≤ ν j :=
  (Finset.single_le_sum (fun i' _ ↦ hη.nonneg i' j) (Finset.mem_univ i)).trans (hη.sum_fst_le j)

/-- The zero flow is a valid nearby flow whenever `μ` and `ν` are entrywise nonnegative. -/
theorem zero_isNearbyFlow (c : ι → κ → ℝ) (t : ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    IsNearbyFlow c t μ ν 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun j ↦ by simp [hν j], fun i ↦ by simp [hμ i]⟩

/-- The outgoing sum from `i` over `nearbyBallLeft c t i` equals the full row sum of a nearby
flow. -/
theorem IsNearbyFlow.sum_nearbyBallLeft_eq {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (i : ι) :
    ∑ j ∈ nearbyBallLeft c t i, η i j = ∑ j, η i j := by
  rw [nearbyBallLeft_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  rw [Finset.mem_filter, not_and, not_le] at hj
  exact hη.eq_zero_of_lt (hj (Finset.mem_univ j))

/-- The outgoing sum over `nearbyBallLeft c t i` is bounded by `μ i`. -/
theorem IsNearbyFlow.sum_nearbyBallLeft_le {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (i : ι) :
    ∑ j ∈ nearbyBallLeft c t i, η i j ≤ μ i := by
  rw [hη.sum_nearbyBallLeft_eq i]
  exact hη.sum_snd_le i

/-- The incoming sum to `j` over `nearbyBallRight c t j` equals the full column sum of a nearby
flow. -/
theorem IsNearbyFlow.sum_nearbyBallRight_eq {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (j : κ) :
    ∑ i ∈ nearbyBallRight c t j, η i j = ∑ i, η i j := by
  rw [nearbyBallRight_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  rw [Finset.mem_filter, not_and, not_le] at hi
  exact hη.eq_zero_of_lt (hi (Finset.mem_univ i))

/-- The incoming sum over `nearbyBallRight c t j` is bounded by `ν j`. -/
theorem IsNearbyFlow.sum_nearbyBallRight_le {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (j : κ) :
    ∑ i ∈ nearbyBallRight c t j, η i j ≤ ν j := by
  rw [hη.sum_nearbyBallRight_eq j]
  exact hη.sum_fst_le j

/-- The sum over `nearbyPairs c t` of a nearby flow equals its total mass. -/
theorem IsNearbyFlow.sum_nearbyPairs_eq {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) :
    ∑ p ∈ nearbyPairs c t, η p.1 p.2 = ∑ i, ∑ j, η i j := by
  rw [nearbyPairs_def]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_).trans
    (Fintype.sum_prod_type _)
  rw [Finset.mem_filter, not_and, not_le] at hp
  exact hη.eq_zero_of_lt (hp (Finset.mem_univ p))

/-- Total mass of a nearby flow is bounded by the total mass of `μ`. -/
theorem IsNearbyFlow.sum_le_sum_left {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) :
    ∑ i, ∑ j, η i j ≤ ∑ i, μ i :=
  Finset.sum_le_sum fun i _ ↦ hη.sum_snd_le i

/-- Total mass of a nearby flow is bounded by the total mass of `ν`. -/
theorem IsNearbyFlow.sum_le_sum_right {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) :
    ∑ i, ∑ j, η i j ≤ ∑ j, ν j := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ ↦ hη.sum_fst_le j

/-- Total mass of a nearby flow is at most `min (∑ i, μ i) (∑ j, ν j)`. -/
theorem IsNearbyFlow.sum_le_min {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) :
    ∑ i, ∑ j, η i j ≤ min (∑ i, μ i) (∑ j, ν j) :=
  le_min hη.sum_le_sum_left hη.sum_le_sum_right

/-- When `μ` is a weight vector, every nearby flow has total mass at most `1`. -/
theorem IsNearbyFlow.sum_le_one {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (hμ : IsWeightVec μ) :
    ∑ i, ∑ j, η i j ≤ 1 :=
  hη.sum_le_sum_left.trans_eq hμ.sum_eq_one

/-- When `μ` is a weight vector, every nearby flow has total mass at most `min 1 (∑ j, ν j)`. -/
theorem IsNearbyFlow.sum_le_min_one {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (hμ : IsWeightVec μ) :
    ∑ i, ∑ j, η i j ≤ min 1 (∑ j, ν j) :=
  hμ.sum_eq_one ▸ hη.sum_le_min

/-- The polytope of nearby flows `{η : ι → κ → ℝ | IsNearbyFlow c t μ ν η}` is compact. -/
theorem isCompact_setOf_isNearbyFlow (c : ι → κ → ℝ) (t : ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    IsCompact {η : ι → κ → ℝ | IsNearbyFlow c t μ ν η} := by
  have hnonneg : IsClosed {η : ι → κ → ℝ | ∀ i j, 0 ≤ η i j} := by
    rw [show {η : ι → κ → ℝ | ∀ i j, 0 ≤ η i j} = ⋂ i, ⋂ j, {η | 0 ≤ η i j} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  have hsupp : IsClosed {η : ι → κ → ℝ | ∀ i j, t < c i j → η i j = 0} := by
    rw [show {η : ι → κ → ℝ | ∀ i j, t < c i j → η i j = 0} =
        ⋂ i, ⋂ j, {η | t < c i j → η i j = 0} by ext; simp]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    by_cases hlt : t < c i j
    · simp only [hlt, forall_true_left]
      exact isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
    · simp only [hlt, false_implies, ofPred_true, isClosed_univ]
  have hcols : IsClosed {η : ι → κ → ℝ | ∀ j, ∑ i, η i j ≤ ν j} := by
    rw [show {η : ι → κ → ℝ | ∀ j, ∑ i, η i j ≤ ν j} =
        ⋂ j, {η | ∑ i, η i j ≤ ν j} by ext; simp]
    exact isClosed_iInter fun j ↦ isClosed_le
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply j).comp (continuous_apply i))
      continuous_const
  have hrows : IsClosed {η : ι → κ → ℝ | ∀ i, ∑ j, η i j ≤ μ i} := by
    rw [show {η : ι → κ → ℝ | ∀ i, ∑ j, η i j ≤ μ i} =
        ⋂ i, {η | ∑ j, η i j ≤ μ i} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le
      (continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).comp (continuous_apply i))
      continuous_const
  have hclosed : IsClosed {η : ι → κ → ℝ | IsNearbyFlow c t μ ν η} := by
    rw [show {η : ι → κ → ℝ | IsNearbyFlow c t μ ν η} =
        {η | ∀ i j, 0 ≤ η i j} ∩ ({η | ∀ i j, t < c i j → η i j = 0} ∩
          ({η | ∀ j, ∑ i, η i j ≤ ν j} ∩ {η | ∀ i, ∑ j, η i j ≤ μ i})) by
      ext; simp [IsNearbyFlow]]
    exact hnonneg.inter (hsupp.inter (hcols.inter hrows))
  have hbox : IsCompact
      (Set.univ.pi fun i : ι ↦ Set.univ.pi fun _ : κ ↦ Set.Icc (0 : ℝ) (μ i)) :=
    isCompact_univ_pi fun i ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset hclosed fun η hη i _ j _ ↦ ⟨hη.nonneg i j, hη.le_left i j⟩

/-- Monotonicity of `IsNearbyFlow` in the threshold `t`: enlarging `t` preserves nearby flows. -/
theorem IsNearbyFlow.mono_threshold {c : ι → κ → ℝ} {t t' : ℝ} (ht : t ≤ t')
    {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) :
    IsNearbyFlow c t' μ ν η :=
  ⟨hη.nonneg, fun _ _ hlt ↦ hη.eq_zero_of_lt (ht.trans_lt hlt), hη.sum_fst_le, hη.sum_snd_le⟩

/-- Any discrete coupling supported on pairs of cost at most `t` is a nearby flow at threshold
`t`. -/
theorem isNearbyFlow_of_isDiscreteCoupling {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {W : ι → κ → ℝ} (hW : IsDiscreteCoupling μ ν W) (hsupp : ∀ i j, t < c i j → W i j = 0) :
    IsNearbyFlow c t μ ν W :=
  ⟨hW.nonneg, hsupp, fun j ↦ (hW.sum_fst j).le, fun i ↦ (hW.sum_snd i).le⟩

/-- A unit-mass nearby flow between two weight vectors `μ` and `ν` saturates all marginal
inequalities and is therefore a discrete coupling between `μ` and `ν`. -/
theorem IsNearbyFlow.isDiscreteCoupling_of_sum_eq_one {c : ι → κ → ℝ} {t : ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η)
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) (hsum : ∑ i, ∑ j, η i j = 1) :
    IsDiscreteCoupling μ ν η := by
  have hrow : ∀ i, ∑ j, η i j = μ i := fun i ↦ by
    have hdiff_sum : ∑ i' : ι, (μ i' - ∑ j, η i' j) = 0 := by
      rw [Finset.sum_sub_distrib, hμ.sum_eq_one, hsum, sub_self]
    have hdiff_nonneg : ∀ i' ∈ (Finset.univ : Finset ι), 0 ≤ μ i' - ∑ j, η i' j :=
      fun i' _ ↦ sub_nonneg.2 (hη.sum_snd_le i')
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).1 hdiff_sum i (Finset.mem_univ i)
    exact (sub_eq_zero.1 hzero).symm
  have hcol : ∀ j, ∑ i, η i j = ν j := fun j ↦ by
    have hsum' : ∑ j' : κ, ∑ i, η i j' = 1 := by rw [Finset.sum_comm]; exact hsum
    have hdiff_sum : ∑ j' : κ, (ν j' - ∑ i, η i j') = 0 := by
      rw [Finset.sum_sub_distrib, hν.sum_eq_one, hsum', sub_self]
    have hdiff_nonneg : ∀ j' ∈ (Finset.univ : Finset κ), 0 ≤ ν j' - ∑ i, η i j' :=
      fun j' _ ↦ sub_nonneg.2 (hη.sum_fst_le j')
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).1 hdiff_sum j (Finset.mem_univ j)
    exact (sub_eq_zero.1 hzero).symm
  exact ⟨hη.nonneg, hrow, hcol⟩

/-- When `μ` is a weight vector and `ν` has nonnegative entries, any unit-mass nearby flow `η`
saturates the `μ`-marginal and yields a discrete coupling between `μ` and its second marginal
`(fun j ↦ ∑ i, η i j) ≤ ν`. -/
theorem IsNearbyFlow.isDiscreteCoupling_marginals_of_sum_eq_one {c : ι → κ → ℝ} {t : ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η)
    (hμ : IsWeightVec μ) (hsum : ∑ i, ∑ j, η i j = 1) :
    IsDiscreteCoupling μ (fun j ↦ ∑ i, η i j) η ∧ ∀ j, (∑ i, η i j) ≤ ν j := by
  have hrow : ∀ i, ∑ j, η i j = μ i := fun i ↦ by
    have hdiff_sum : ∑ i' : ι, (μ i' - ∑ j, η i' j) = 0 := by
      rw [Finset.sum_sub_distrib, hμ.sum_eq_one, hsum, sub_self]
    have hdiff_nonneg : ∀ i' ∈ (Finset.univ : Finset ι), 0 ≤ μ i' - ∑ j, η i' j :=
      fun i' _ ↦ sub_nonneg.2 (hη.sum_snd_le i')
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).1 hdiff_sum i (Finset.mem_univ i)
    exact (sub_eq_zero.1 hzero).symm
  exact ⟨⟨hη.nonneg, hrow, fun _ ↦ rfl⟩, hη.sum_fst_le⟩

end NearbyFlowPred

/-! ### 3. Maximum Nearby Flow objective, utilities, and saturation -/

section NearbyObjectiveAndMNF

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Maximum Nearby Flow objective functional `∑ p ∈ nearbyPairs c t, s p.1 p.2 * η p.1 p.2`. -/
def nearbyObjective (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) (η : ι → κ → ℝ) : ℝ :=
  ∑ p ∈ nearbyPairs c t, s p.1 p.2 * η p.1 p.2

/-- Definitional equation for `nearbyObjective`. -/
theorem nearbyObjective_def (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) (η : ι → κ → ℝ) :
    nearbyObjective c t s η = ∑ p ∈ nearbyPairs c t, s p.1 p.2 * η p.1 p.2 :=
  rfl

/-- Indicator-sum expansion of `nearbyObjective` over `ι × κ`. -/
theorem nearbyObjective_eq_sum_ite (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) (η : ι → κ → ℝ) :
    nearbyObjective c t s η = ∑ i, ∑ j, if c i j ≤ t then s i j * η i j else 0 := by
  rw [nearbyObjective_def, nearbyPairs_def, Finset.sum_filter, Fintype.sum_prod_type]

/-- For a nearby flow `η`, `nearbyObjective` coincides with the unrestricted double sum
`∑ i, ∑ j, s i j * η i j`. -/
theorem nearbyObjective_eq_sum_of_isNearbyFlow {c : ι → κ → ℝ} {t : ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) (s : ι → κ → ℝ) :
    nearbyObjective c t s η = ∑ i, ∑ j, s i j * η i j := by
  rw [nearbyObjective_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hle
  · rfl
  · rw [hη.eq_zero_of_lt (not_le.1 hle), mul_zero]

/-- The objective of the zero flow is `0`. -/
@[simp]
theorem nearbyObjective_zero (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) :
    nearbyObjective c t s 0 = 0 := by
  simp [nearbyObjective_def]

/-- Nonnegativity of `nearbyObjective` when the utility is nonnegative on `nearbyPairs c t` and
the flow is entrywise nonnegative. -/
theorem nearbyObjective_nonneg {c : ι → κ → ℝ} {t : ℝ} {s : ι → κ → ℝ} {η : ι → κ → ℝ}
    (hs : ∀ i j, c i j ≤ t → 0 ≤ s i j) (hη : ∀ i j, 0 ≤ η i j) :
    0 ≤ nearbyObjective c t s η := by
  rw [nearbyObjective_def]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  rw [mem_nearbyPairs] at hp
  exact mul_nonneg (hs p.1 p.2 hp) (hη p.1 p.2)

/-- Continuity of `nearbyObjective c t s` in the flow matrix `η`. -/
theorem continuous_nearbyObjective (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) :
    Continuous (nearbyObjective c t s) := by
  unfold nearbyObjective
  refine continuous_finsetSum _ fun p _ ↦ ?_
  exact continuous_const.mul ((continuous_apply p.2).comp (continuous_apply p.1))

/-- Predicate asserting that `η` is an optimal solution to the Maximum Nearby Flow problem with
threshold `t`, utility `s`, and marginal upper bounds `μ, ν`. -/
def IsMaxNearbyFlow (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (η : ι → κ → ℝ) : Prop :=
  IsNearbyFlow c t μ ν η ∧ ∀ η', IsNearbyFlow c t μ ν η' →
    nearbyObjective c t s η' ≤ nearbyObjective c t s η

/-- Definitional equation for `IsMaxNearbyFlow`. -/
theorem isMaxNearbyFlow_def (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (η : ι → κ → ℝ) :
    IsMaxNearbyFlow c t s μ ν η =
      (IsNearbyFlow c t μ ν η ∧ ∀ η', IsNearbyFlow c t μ ν η' →
        nearbyObjective c t s η' ≤ nearbyObjective c t s η) :=
  rfl

/-- Characterization of `IsMaxNearbyFlow`. -/
@[simp, grind =]
theorem isMaxNearbyFlow_iff (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ)
    (η : ι → κ → ℝ) :
    IsMaxNearbyFlow c t s μ ν η ↔
      IsNearbyFlow c t μ ν η ∧ ∀ η', IsNearbyFlow c t μ ν η' →
        nearbyObjective c t s η' ≤ nearbyObjective c t s η :=
  Iff.rfl

/-- Every optimal nearby flow is feasible. -/
theorem IsMaxNearbyFlow.isNearbyFlow {c : ι → κ → ℝ} {t : ℝ} {s : ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsMaxNearbyFlow c t s μ ν η) :
    IsNearbyFlow c t μ ν η :=
  hη.1

/-- An optimal nearby flow maximizes `nearbyObjective` over all feasible nearby flows. -/
theorem IsMaxNearbyFlow.le_objective {c : ι → κ → ℝ} {t : ℝ} {s : ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsMaxNearbyFlow c t s μ ν η)
    {η' : ι → κ → ℝ} (hη' : IsNearbyFlow c t μ ν η') :
    nearbyObjective c t s η' ≤ nearbyObjective c t s η :=
  hη.2 η' hη'

/-- The optimal value of the Maximum Nearby Flow problem. -/
def nearbyMaxValue (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) : ℝ :=
  sSup (nearbyObjective c t s '' {η | IsNearbyFlow c t μ ν η})

/-- Definitional equation for `nearbyMaxValue`. -/
theorem nearbyMaxValue_def (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    nearbyMaxValue c t s μ ν = sSup (nearbyObjective c t s '' {η | IsNearbyFlow c t μ ν η}) :=
  rfl

/-- Any optimal nearby flow attains `nearbyMaxValue`. -/
theorem IsMaxNearbyFlow.nearbyObjective_eq {c : ι → κ → ℝ} {t : ℝ} {s : ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsMaxNearbyFlow c t s μ ν η) :
    nearbyObjective c t s η = nearbyMaxValue c t s μ ν := by
  rw [nearbyMaxValue_def]
  refine le_antisymm ?_ ?_
  · refine le_csSup ?_ ⟨η, hη.isNearbyFlow, rfl⟩
    exact ((isCompact_setOf_isNearbyFlow c t μ ν).image
      (continuous_nearbyObjective c t s)).bddAbove
  · refine csSup_le ⟨_, ⟨η, hη.isNearbyFlow, rfl⟩⟩ ?_
    rintro _ ⟨η', hη', rfl⟩
    exact hη.le_objective hη'

/-- Any feasible nearby flow has objective at most `nearbyMaxValue`. -/
theorem nearbyObjective_le_nearbyMaxValue {c : ι → κ → ℝ} {t : ℝ} {s : ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) :
    nearbyObjective c t s η ≤ nearbyMaxValue c t s μ ν := by
  rw [nearbyMaxValue_def]
  refine le_csSup ?_ ⟨η, hη, rfl⟩
  exact ((isCompact_setOf_isNearbyFlow c t μ ν).image
    (continuous_nearbyObjective c t s)).bddAbove

/-- Feasibility and attainment of the Maximum Nearby Flow problem for any nonnegative marginal
bounds `μ, ν`, threshold `t`, and utility `s`. -/
theorem exists_isMaxNearbyFlow (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j) :
    ∃ η, IsMaxNearbyFlow c t s μ ν η := by
  have hne : {η : ι → κ → ℝ | IsNearbyFlow c t μ ν η}.Nonempty :=
    ⟨0, zero_isNearbyFlow c t hμ hν⟩
  obtain ⟨η, hη, hmax⟩ := (isCompact_setOf_isNearbyFlow c t μ ν).exists_isMaxOn hne
    (continuous_nearbyObjective c t s).continuousOn
  exact ⟨η, hη, fun η' hη' ↦ isMaxOn_iff.1 hmax η' hη'⟩

end NearbyObjectiveAndMNF

section UtilityFunctions

variable {ι κ : Type*}

/-- The constant utility `s i j = 1`. -/
def constUtility : ι → κ → ℝ := fun _ _ ↦ 1

/-- Definitional equation for `constUtility`. -/
theorem constUtility_def : (constUtility : ι → κ → ℝ) = fun _ _ ↦ 1 := rfl

/-- Evaluation of `constUtility`. -/
@[simp, grind =]
theorem constUtility_apply (i : ι) (j : κ) : (constUtility : ι → κ → ℝ) i j = 1 := rfl

/-- The complementary cost utility `s i j = t - c i j`. -/
def compCostUtility (c : ι → κ → ℝ) (t : ℝ) : ι → κ → ℝ := fun i j ↦ t - c i j

/-- Definitional equation for `compCostUtility`. -/
theorem compCostUtility_def (c : ι → κ → ℝ) (t : ℝ) :
    compCostUtility c t = fun i j ↦ t - c i j :=
  rfl

/-- Evaluation of `compCostUtility`. -/
@[simp, grind =]
theorem compCostUtility_apply (c : ι → κ → ℝ) (t : ℝ) (i : ι) (j : κ) :
    compCostUtility c t i j = t - c i j :=
  rfl

end UtilityFunctions

section UtilityBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Under `constUtility`, the objective of any nearby flow equals its total mass. -/
theorem nearbyObjective_constUtility_of_isNearbyFlow {c : ι → κ → ℝ} {t : ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} {η : ι → κ → ℝ} (hη : IsNearbyFlow c t μ ν η) :
    nearbyObjective c t constUtility η = ∑ i, ∑ j, η i j := by
  simp [nearbyObjective_eq_sum_of_isNearbyFlow hη]

/-- When `μ` is a weight vector and `ν` is nonnegative, `nearbyMaxValue` for `constUtility` is
at most `1`. -/
theorem nearbyMaxValue_constUtility_le_one (c : ι → κ → ℝ) (t : ℝ) {μ : ι → ℝ} {ν : κ → ℝ}
    (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) :
    nearbyMaxValue c t constUtility μ ν ≤ 1 := by
  obtain ⟨η, hη⟩ := exists_isMaxNearbyFlow c t constUtility hμ.nonneg hν
  rw [← hη.nearbyObjective_eq, nearbyObjective_constUtility_of_isNearbyFlow hη.isNearbyFlow]
  exact hη.isNearbyFlow.sum_le_one hμ

/-- On `nearbyPairs c t`, `compCostUtility c t` is nonnegative. -/
theorem compCostUtility_nonneg_of_mem_nearbyPairs {c : ι → κ → ℝ} {t : ℝ} {p : ι × κ}
    (hp : p ∈ nearbyPairs c t) : 0 ≤ compCostUtility c t p.1 p.2 := by
  rw [mem_nearbyPairs] at hp
  simpa using hp

/-- Nonnegativity of `nearbyObjective` under `compCostUtility` for any entrywise nonnegative
flow. -/
theorem nearbyObjective_compCostUtility_nonneg {c : ι → κ → ℝ} {t : ℝ} {η : ι → κ → ℝ}
    (hη : ∀ i j, 0 ≤ η i j) :
    0 ≤ nearbyObjective c t (compCostUtility c t) η :=
  nearbyObjective_nonneg (fun _ _ h ↦ sub_nonneg.2 h) hη

/-- **Threshold saturation.** When `μ` is a weight vector, `ν` is nonnegative with total mass at
least `1`, the utility `s` is nonnegative on `nearbyPairs c t`, and `t` dominates every ground cost
`c i j`, there exists an optimal nearby flow with unit total mass `1`. -/
theorem exists_isMaxNearbyFlow_sum_eq_one_of_le (c : ι → κ → ℝ) (t : ℝ) (s : ι → κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (hν1 : 1 ≤ ∑ j, ν j)
    (hs : ∀ i j, c i j ≤ t → 0 ≤ s i j) (hct : ∀ i j, c i j ≤ t) :
    ∃ η, IsMaxNearbyFlow c t s μ ν η ∧ ∑ i, ∑ j, η i j = 1 := by
  obtain ⟨η₀, hη₀⟩ := exists_isMaxNearbyFlow c t s hμ.nonneg hν
  have hM_le : ∑ i, ∑ j, η₀ i j ≤ 1 := hη₀.isNearbyFlow.sum_le_one hμ
  rcases lt_or_eq_of_le hM_le with hM_lt | hM_eq
  · set M : ℝ := ∑ i, ∑ j, η₀ i j
    let r : ι → ℝ := fun i ↦ μ i - ∑ j, η₀ i j
    let q : κ → ℝ := fun j ↦ ν j - ∑ i, η₀ i j
    have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦ sub_nonneg.2 (hη₀.isNearbyFlow.sum_snd_le i)
    have hq_nonneg : ∀ j, 0 ≤ q j := fun j ↦ sub_nonneg.2 (hη₀.isNearbyFlow.sum_fst_le j)
    have hr_sum : ∑ i, r i = 1 - M := by
      simp only [r, Finset.sum_sub_distrib, hμ.sum_eq_one, M]
    have hq_sum : ∑ j, q j = (∑ j, ν j) - M := by
      simp only [q, Finset.sum_sub_distrib, M]
      rw [Finset.sum_comm]
    have hr_pos : 0 < ∑ i, r i := by rw [hr_sum]; linarith
    have hr_le_hq : ∑ i, r i ≤ ∑ j, q j := by
      rw [hr_sum, hq_sum]
      exact sub_le_sub_right hν1 M
    have hq_pos : 0 < ∑ j, q j := hr_pos.trans_le hr_le_hq
    let η : ι → κ → ℝ := fun i j ↦ η₀ i j + r i * (q j / ∑ j', q j')
    have hη_nonneg : ∀ i j, 0 ≤ η i j := fun i j ↦
      add_nonneg (hη₀.isNearbyFlow.nonneg i j)
        (mul_nonneg (hr_nonneg i) (div_nonneg (hq_nonneg j) hq_pos.le))
    have hη_supp : ∀ i j, t < c i j → η i j = 0 := fun i j hlt ↦ by
      linarith [hct i j]
    have hη_col : ∀ j, ∑ i, η i j ≤ ν j := fun j ↦ by
      have hsum_j : ∑ i, η i j = (∑ i, η₀ i j) + ((∑ i, r i) / ∑ j', q j') * q j := by
        simp only [η, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      rw [hsum_j]
      have hdiv_le : (∑ i, r i) / ∑ j', q j' ≤ 1 := (div_le_one hq_pos).2 hr_le_hq
      calc
        (∑ i, η₀ i j) + ((∑ i, r i) / ∑ j', q j') * q j
            ≤ (∑ i, η₀ i j) + 1 * q j :=
              add_le_add_right (mul_le_mul_of_nonneg_right hdiv_le (hq_nonneg j)) _
        _ = ν j := by simp [q]
    have hη_row : ∀ i, ∑ j, η i j = μ i := fun i ↦ by
      have hsum_i : ∑ j, η i j = (∑ j, η₀ i j) + r i * ((∑ j, q j) / ∑ j', q j') := by
        simp only [η, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rw [hsum_i, div_self hq_pos.ne', mul_one]
      simp [r]
    have hη_flow : IsNearbyFlow c t μ ν η :=
      ⟨hη_nonneg, hη_supp, hη_col, fun i ↦ (hη_row i).le⟩
    have hη_sum : ∑ i, ∑ j, η i j = 1 := by
      simp_rw [hη_row]
      exact hμ.sum_eq_one
    have hη₀_le_η : ∀ i j, η₀ i j ≤ η i j := fun i j ↦
      le_add_of_nonneg_right (mul_nonneg (hr_nonneg i) (div_nonneg (hq_nonneg j) hq_pos.le))
    have hobj_le : nearbyObjective c t s η₀ ≤ nearbyObjective c t s η := by
      rw [nearbyObjective_def, nearbyObjective_def]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [mem_nearbyPairs] at hp
      exact mul_le_mul_of_nonneg_left (hη₀_le_η p.1 p.2) (hs p.1 p.2 hp)
    refine ⟨η, ⟨hη_flow, fun η' hη' ↦ (hη₀.le_objective hη').trans hobj_le⟩, hη_sum⟩
  · exact ⟨η₀, hη₀, hM_eq⟩

end UtilityBounds

/-! ### 4. Minimal saturation threshold and minimum attainment -/

section MinimalSaturationThreshold

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The set of nonnegative saturation thresholds `t` for which an optimal nearby flow under
utility `s t` achieves total mass `1`. -/
def saturationThresholds (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ∃ η, IsMaxNearbyFlow c t (s t) μ ν η ∧ ∑ i, ∑ j, η i j = 1}

/-- Definitional equation for `saturationThresholds`. -/
theorem saturationThresholds_def (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    saturationThresholds c s μ ν =
      {t : ℝ | 0 ≤ t ∧ ∃ η, IsMaxNearbyFlow c t (s t) μ ν η ∧ ∑ i, ∑ j, η i j = 1} :=
  rfl

/-- Membership characterization for `saturationThresholds`. -/
@[simp, grind =]
theorem mem_saturationThresholds_iff (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ)
    (ν : κ → ℝ) (t : ℝ) :
    t ∈ saturationThresholds c s μ ν ↔
      0 ≤ t ∧ ∃ η, IsMaxNearbyFlow c t (s t) μ ν η ∧ ∑ i, ∑ j, η i j = 1 :=
  Iff.rfl

/-- The **minimal saturation threshold** `τ_s(μ, ν)` associated with ground cost `c` and
threshold-dependent utility family `s`. -/
def minSaturationThreshold (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) : ℝ :=
  sInf (saturationThresholds c s μ ν)

/-- Definitional equation for `minSaturationThreshold`. -/
theorem minSaturationThreshold_def (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ) (ν : κ → ℝ) :
    minSaturationThreshold c s μ ν = sInf (saturationThresholds c s μ ν) :=
  rfl

/-- `saturationThresholds c s μ ν` is bounded below by `0`. -/
theorem saturationThresholds_bddBelow (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ)
    (ν : κ → ℝ) :
    BddBelow (saturationThresholds c s μ ν) :=
  ⟨0, fun _ ht ↦ ht.1⟩

/-- The minimal saturation threshold is always nonnegative. -/
theorem minSaturationThreshold_nonneg (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) (μ : ι → ℝ)
    (ν : κ → ℝ) :
    0 ≤ minSaturationThreshold c s μ ν :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-- Any saturation threshold bounds `minSaturationThreshold` from above. -/
theorem minSaturationThreshold_le {c : ι → κ → ℝ} {s : ℝ → ι → κ → ℝ} {μ : ι → ℝ} {ν : κ → ℝ}
    {t : ℝ} (ht : t ∈ saturationThresholds c s μ ν) :
    minSaturationThreshold c s μ ν ≤ t :=
  csInf_le (saturationThresholds_bddBelow c s μ ν) ht

/-- Nonemptiness of `saturationThresholds`: the threshold `∑ p : ι × κ, max (c p.1 p.2) 0` is
always a valid saturation threshold when `μ` is a weight vector, `ν` is nonnegative with total
mass at least `1`, and `s t` is nonnegative on `nearbyPairs c t` for `t ≥ 0`. -/
theorem saturationThresholds_nonempty (c : ι → κ → ℝ) (s : ℝ → ι → κ → ℝ) {μ : ι → ℝ}
    {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (hν1 : 1 ≤ ∑ j, ν j)
    (hs : ∀ t, 0 ≤ t → ∀ i j, c i j ≤ t → 0 ≤ s t i j) :
    (saturationThresholds c s μ ν).Nonempty := by
  let tmax : ℝ := ∑ p : ι × κ, max (c p.1 p.2) 0
  have htmax_nonneg : 0 ≤ tmax := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hct : ∀ i j, c i j ≤ tmax := fun i j ↦
    (le_max_left _ 0).trans (Finset.single_le_sum (fun p _ ↦ le_max_right (c p.1 p.2) 0)
      (Finset.mem_univ (i, j)))
  obtain ⟨η, hη, hsum⟩ := exists_isMaxNearbyFlow_sum_eq_one_of_le c tmax (s tmax)
    hμ hν hν1 (hs tmax htmax_nonneg) hct
  exact ⟨tmax, htmax_nonneg, η, hη, hsum⟩

/-- When `c` is nonnegative, `Finset.univ.sup' hne (fun p : ι × κ ↦ c p.1 p.2)` belongs to
`saturationThresholds c s μ ν`. -/
theorem sup'_mem_saturationThresholds {c : ι → κ → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    (s : ℝ → ι → κ → ℝ) {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j)
    (hν1 : 1 ≤ ∑ j, ν j) (hs : ∀ t, 0 ≤ t → ∀ i j, c i j ≤ t → 0 ≤ s t i j)
    (hne : (Finset.univ : Finset (ι × κ)).Nonempty) :
    Finset.univ.sup' hne (fun p : ι × κ ↦ c p.1 p.2) ∈ saturationThresholds c s μ ν := by
  set tmax : ℝ := Finset.univ.sup' hne (fun p : ι × κ ↦ c p.1 p.2)
  have hct : ∀ i j, c i j ≤ tmax := fun i j ↦ Finset.le_sup' (fun p : ι × κ ↦ c p.1 p.2)
    (Finset.mem_univ (i, j))
  obtain ⟨⟨i₀, j₀⟩, _⟩ := hne
  have htmax_nonneg : 0 ≤ tmax := (hc i₀ j₀).trans (hct i₀ j₀)
  obtain ⟨η, hη, hsum⟩ := exists_isMaxNearbyFlow_sum_eq_one_of_le c tmax (s tmax)
    hμ hν hν1 (hs tmax htmax_nonneg) hct
  exact ⟨htmax_nonneg, η, hη, hsum⟩

private lemma exists_pos_nearbyPairs_eq_of_Ico {α β : Type*} [Finite α] [Finite β]
    (c : α → β → ℝ) (τ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, τ ≤ t → t < τ + δ →
      (∀ i j, c i j ≤ t ↔ c i j ≤ τ) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let G : Finset (α × β) := Finset.univ.filter fun p ↦ τ < c p.1 p.2
  by_cases hG : G.Nonempty
  · refine ⟨G.inf' hG (fun p ↦ c p.1 p.2) - τ, ?_, fun t ht_ge ht_lt i j ↦ ?_⟩
    · rw [sub_pos, Finset.lt_inf'_iff]
      intro p hp
      exact (Finset.mem_filter.1 hp).2
    · constructor
      · intro hct
        by_contra hlt
        rw [not_le] at hlt
        have hpG : (i, j) ∈ G := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
        have hinf : G.inf' hG (fun p ↦ c p.1 p.2) ≤ c i j :=
          Finset.inf'_le (fun p ↦ c p.1 p.2) hpG
        linarith
      · intro hcτ
        exact hcτ.trans ht_ge
  · refine ⟨1, zero_lt_one, fun t ht_ge _ i j ↦ ?_⟩
    constructor
    · intro _
      by_contra hlt
      rw [not_le] at hlt
      exact hG ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩
    · intro hcτ
      exact hcτ.trans ht_ge

/-- **Attainment of the minimal saturation threshold.** Whenever `saturationThresholds c s μ ν` is
nonempty and each utility coordinate `t ↦ s t i j` is right-continuous at
`τ := minSaturationThreshold c s μ ν`, the infimum `τ` is attained as a minimum. -/
theorem minSaturationThreshold_mem_saturationThresholds {c : ι → κ → ℝ} {s : ℝ → ι → κ → ℝ}
    {μ : ι → ℝ} {ν : κ → ℝ} (hS : (saturationThresholds c s μ ν).Nonempty)
    (hs : ∀ i j, ContinuousWithinAt (fun t ↦ s t i j)
      (Set.Ici (minSaturationThreshold c s μ ν)) (minSaturationThreshold c s μ ν)) :
    minSaturationThreshold c s μ ν ∈ saturationThresholds c s μ ν := by
  classical
  set τ : ℝ := minSaturationThreshold c s μ ν
  have hτ_nonneg : 0 ≤ τ := minSaturationThreshold_nonneg c s μ ν
  obtain ⟨δ, hδ_pos, hδ_iff⟩ := exists_pos_nearbyPairs_eq_of_Ico c τ
  have hex : ∀ n : ℕ, ∃ t ∈ saturationThresholds c s μ ν,
      τ ≤ t ∧ t < τ + min (δ / 2) (1 / (n + 1 : ℝ)) := fun n ↦ by
    have hlt : τ < τ + min (δ / 2) (1 / (n + 1 : ℝ)) := by
      have hmin : 0 < min (δ / 2) (1 / (n + 1 : ℝ)) := lt_min (by linarith) (by positivity)
      linarith
    obtain ⟨t, htS, ht_lt⟩ := (csInf_lt_iff (saturationThresholds_bddBelow c s μ ν) hS).1 hlt
    exact ⟨t, htS, minSaturationThreshold_le htS, ht_lt⟩
  choose t htS ht_ge ht_lt using hex
  have hstep : ∀ n : ℕ, τ ≤ t n ∧ t n < τ + δ := fun n ↦ by
    refine ⟨ht_ge n, (ht_lt n).trans_le ?_⟩
    have hle : min (δ / 2) (1 / (n + 1 : ℝ)) ≤ δ / 2 := min_le_left _ _
    linarith
  have hpair_eq : ∀ n : ℕ, nearbyPairs c (t n) = nearbyPairs c τ := fun n ↦ by
    ext p
    simp only [mem_nearbyPairs]
    exact hδ_iff (t n) (hstep n).1 (hstep n).2 p.1 p.2
  have hflow_iff : ∀ (n : ℕ) (ζ : ι → κ → ℝ),
      IsNearbyFlow c (t n) μ ν ζ ↔ IsNearbyFlow c τ μ ν ζ := fun n ζ ↦ by
    refine ⟨fun h ↦ ⟨h.nonneg, fun i j hlt ↦ h.eq_zero_of_lt ?_, h.sum_fst_le, h.sum_snd_le⟩,
      fun h ↦ h.mono_threshold (hstep n).1⟩
    rw [← not_le] at hlt ⊢
    exact mt (hδ_iff (t n) (hstep n).1 (hstep n).2 i j).1 hlt
  have hex_flow : ∀ n : ℕ,
      ∃ η, IsMaxNearbyFlow c (t n) (s (t n)) μ ν η ∧ ∑ i, ∑ j, η i j = 1 :=
    fun n ↦ (htS n).2
  choose η hη_max hη_sum using hex_flow
  have hη_mem : ∀ n : ℕ, η n ∈ {ζ : ι → κ → ℝ | IsNearbyFlow c τ μ ν ζ} :=
    fun n ↦ (hflow_iff n (η n)).1 (hη_max n).isNearbyFlow
  obtain ⟨η_lim, hη_lim_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_setOf_isNearbyFlow c τ μ ν).tendsto_subseq hη_mem
  have ht_lim : Tendsto t atTop (𝓝 τ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun n : ℕ ↦ τ + 1 / (n + 1 : ℝ)) ?_
      (Eventually.of_forall ht_ge) (Eventually.of_forall fun n ↦ ?_)
    · have hadd : Tendsto (fun n : ℕ ↦ τ + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (τ + 0)) :=
        (tendsto_const_nhds (x := τ)).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using hadd
    · exact ((ht_lt n).le).trans (add_le_add_right (min_le_right _ _) τ)
  have ht_sub_lim : Tendsto (fun n ↦ t (φ n)) atTop (𝓝[Set.Ici τ] τ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht_lim.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun n ↦ ht_ge (φ n))
  have hη_lim_sum : ∑ i, ∑ j, η_lim i j = 1 := by
    have hcont_sum : Continuous (fun ζ : ι → κ → ℝ ↦ ∑ i, ∑ j, ζ i j) :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).comp (continuous_apply i)
    have hlim_sum : Tendsto (fun n ↦ ∑ i, ∑ j, η (φ n) i j) atTop
        (𝓝 (∑ i, ∑ j, η_lim i j)) :=
      (hcont_sum.tendsto η_lim).comp hφ_lim
    have hconst : (fun n ↦ ∑ i, ∑ j, η (φ n) i j) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ hη_sum (φ n)
    rw [hconst] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  refine ⟨hτ_nonneg, η_lim, ⟨hη_lim_mem, fun η' hη' ↦ ?_⟩, hη_lim_sum⟩
  have hle_seq : ∀ n : ℕ,
      ∑ p ∈ nearbyPairs c τ, s (t (φ n)) p.1 p.2 * η' p.1 p.2 ≤
        ∑ p ∈ nearbyPairs c τ, s (t (φ n)) p.1 p.2 * η (φ n) p.1 p.2 := fun n ↦ by
    have hopt := (hη_max (φ n)).le_objective ((hflow_iff (φ n) η').2 hη')
    simpa only [nearbyObjective_def, hpair_eq (φ n)] using hopt
  have hlim_lhs : Tendsto (fun n ↦ ∑ p ∈ nearbyPairs c τ, s (t (φ n)) p.1 p.2 * η' p.1 p.2)
      atTop (𝓝 (nearbyObjective c τ (s τ) η')) := by
    rw [nearbyObjective_def]
    refine tendsto_finsetSum _ fun p _ ↦ ?_
    exact ((hs p.1 p.2).tendsto.comp ht_sub_lim).mul_const _
  have hlim_rhs :
      Tendsto (fun n ↦ ∑ p ∈ nearbyPairs c τ, s (t (φ n)) p.1 p.2 * η (φ n) p.1 p.2)
        atTop (𝓝 (nearbyObjective c τ (s τ) η_lim)) := by
    rw [nearbyObjective_def]
    refine tendsto_finsetSum _ fun p _ ↦ ?_
    have hcont_p : Continuous (fun ζ : ι → κ → ℝ ↦ ζ p.1 p.2) :=
      (continuous_apply p.2).comp (continuous_apply p.1)
    have hη_p : Tendsto (fun n ↦ η (φ n) p.1 p.2) atTop (𝓝 (η_lim p.1 p.2)) :=
      (hcont_p.tendsto η_lim).comp hφ_lim
    exact ((hs p.1 p.2).tendsto.comp ht_sub_lim).mul hη_p
  exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hle_seq

/-- Attainment of the minimal saturation threshold for `constUtility`. -/
theorem minSaturationThreshold_mem_saturationThresholds_constUtility (c : ι → κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (hν1 : 1 ≤ ∑ j, ν j) :
    minSaturationThreshold c (fun _ ↦ constUtility) μ ν ∈
      saturationThresholds c (fun _ ↦ constUtility) μ ν :=
  minSaturationThreshold_mem_saturationThresholds
    (saturationThresholds_nonempty c (fun _ ↦ constUtility) hμ hν hν1
      fun _ _ _ _ _ ↦ zero_le_one)
    (fun _ _ ↦ continuousWithinAt_const)

/-- Existence of an optimal unit-mass nearby flow at `minSaturationThreshold` for
`constUtility`. -/
theorem exists_isMaxNearbyFlow_constUtility_minSaturationThreshold (c : ι → κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (hν1 : 1 ≤ ∑ j, ν j) :
    ∃ η, IsMaxNearbyFlow c (minSaturationThreshold c (fun _ ↦ constUtility) μ ν)
        constUtility μ ν η ∧ ∑ i, ∑ j, η i j = 1 :=
  (minSaturationThreshold_mem_saturationThresholds_constUtility c hμ hν hν1).2

/-- Attainment of the minimal saturation threshold for `compCostUtility`. -/
theorem minSaturationThreshold_mem_saturationThresholds_compCost (c : ι → κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (hν1 : 1 ≤ ∑ j, ν j) :
    minSaturationThreshold c (compCostUtility c) μ ν ∈
      saturationThresholds c (compCostUtility c) μ ν :=
  minSaturationThreshold_mem_saturationThresholds
    (saturationThresholds_nonempty c (compCostUtility c) hμ hν hν1
      fun _ _ _ _ hle ↦ sub_nonneg.2 hle)
    (fun _ _ ↦ ((continuous_id.sub continuous_const).continuousAt).continuousWithinAt)

/-- Existence of an optimal unit-mass nearby flow at `minSaturationThreshold` for
`compCostUtility`. -/
theorem exists_isMaxNearbyFlow_compCost_minSaturationThreshold (c : ι → κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : ∀ j, 0 ≤ ν j) (hν1 : 1 ≤ ∑ j, ν j) :
    ∃ η, IsMaxNearbyFlow c (minSaturationThreshold c (compCostUtility c) μ ν)
        (compCostUtility c (minSaturationThreshold c (compCostUtility c) μ ν)) μ ν η ∧
        ∑ i, ∑ j, η i j = 1 :=
  (minSaturationThreshold_mem_saturationThresholds_compCost c hμ hν hν1).2

end MinimalSaturationThreshold

/-! ### 5. Characterizing `W_∞` via the minimal saturation threshold -/

section InfinityWassersteinCharacterization

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- For a nonnegative ground cost `c` and two weight vectors `μ, ν`, the saturation thresholds for
`constUtility` coincide with the real thresholds `r` admitting a discrete coupling supported on
`{p | c p.1 p.2 ≤ r}`. -/
theorem saturationThresholds_constUtility_eq {c : ι → κ → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    saturationThresholds c (fun _ ↦ constUtility) μ ν =
      {r : ℝ | ∃ W, IsDiscreteCoupling μ ν W ∧ ∀ i j, r < c i j → W i j = 0} := by
  ext r
  constructor
  · rintro ⟨_, η, hη, hsum⟩
    exact ⟨η, hη.isNearbyFlow.isDiscreteCoupling_of_sum_eq_one hμ hν hsum,
      fun i j hlt ↦ hη.isNearbyFlow.eq_zero_of_lt hlt⟩
  · rintro ⟨W, hW, hsupp⟩
    have hsum1 : ∑ i, ∑ j, W i j = 1 := hW.sum_sum_eq_one hμ
    have hnz : ∃ i₀ j₀, W i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      have hsum0 : ∑ i, ∑ j, W i j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ h i j
      linarith
    obtain ⟨i₀, j₀, hW_nz⟩ := hnz
    have hcr : c i₀ j₀ ≤ r := by
      by_contra hlt
      exact hW_nz (hsupp i₀ j₀ (not_le.1 hlt))
    have hr_nonneg : 0 ≤ r := (hc i₀ j₀).trans hcr
    have hflow : IsNearbyFlow c r μ ν W := isNearbyFlow_of_isDiscreteCoupling hW hsupp
    refine ⟨hr_nonneg, W, ⟨hflow, fun η' hη' ↦ ?_⟩, hsum1⟩
    rw [nearbyObjective_constUtility_of_isNearbyFlow hη',
      nearbyObjective_constUtility_of_isNearbyFlow hflow, hsum1]
    exact hη'.sum_le_one hμ

/-- **Theorem (MNF characterization of discrete `W_{c,∞}`).** For a nonnegative ground cost `c`
and two weight vectors `μ, ν`, the minimal saturation threshold under `constUtility` equals the
discrete infinity Wasserstein cost
`sInf {r : ℝ | ∃ W, IsDiscreteCoupling μ ν W ∧ ∀ i j, r < c i j → W i j = 0}`. -/
theorem minSaturationThreshold_constUtility_eq_sInf {c : ι → κ → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    minSaturationThreshold c (fun _ ↦ constUtility) μ ν =
      sInf {r : ℝ | ∃ W, IsDiscreteCoupling μ ν W ∧ ∀ i j, r < c i j → W i j = 0} := by
  rw [minSaturationThreshold_def, saturationThresholds_constUtility_eq hc hμ hν]

/-- The minimal saturation threshold for `constUtility` is realized by a discrete coupling `W`
between `μ` and `ν` supported on pairs of cost at most `τ`. -/
theorem exists_isDiscreteCoupling_minSaturationThreshold (c : ι → κ → ℝ)
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    ∃ W, IsDiscreteCoupling μ ν W ∧
      ∀ i j, minSaturationThreshold c (fun _ ↦ constUtility) μ ν < c i j → W i j = 0 := by
  obtain ⟨η, hη, hsum⟩ := exists_isMaxNearbyFlow_constUtility_minSaturationThreshold
    c hμ hν.nonneg hν.sum_eq_one.ge
  exact ⟨η, hη.isNearbyFlow.isDiscreteCoupling_of_sum_eq_one hμ hν hsum,
    fun i j hlt ↦ hη.isNearbyFlow.eq_zero_of_lt hlt⟩

section MetricAndEuclidean

variable {α : Type*} [PseudoMetricSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  [MeasurableSingletonClass α]

/-- **MNF characterization of `TauCeti.wassersteinEDist ∞` on Polish pseudometric spaces.** For
two finitely supported probability measures `finiteProbMeasure x μ` and `finiteProbMeasure y ν`,
`ENNReal.ofReal (minSaturationThreshold (fun i j ↦ dist (x i) (y j)) (fun _ ↦ constUtility) μ ν)`
equals `TauCeti.wassersteinEDist ∞ (finiteProbMeasure x μ) (finiteProbMeasure y ν)`. -/
theorem ennreal_ofReal_minSaturationThreshold_constUtility_eq_wassersteinEDist_top
    (x : ι → α) (y : κ → α) {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    ENNReal.ofReal
        (minSaturationThreshold (fun i j ↦ dist (x i) (y j)) (fun _ ↦ constUtility) μ ν) =
      TauCeti.wassersteinEDist ∞ (finiteProbMeasure x μ) (finiteProbMeasure y ν) := by
  set c : ι → κ → ℝ := fun i j ↦ dist (x i) (y j)
  set τ : ℝ := minSaturationThreshold c (fun _ ↦ constUtility) μ ν
  set wInf : ℝ≥0∞ := TauCeti.wassersteinEDist ∞ (finiteProbMeasure x μ) (finiteProbMeasure y ν)
  have hcoup : ∃ π, TauCeti.IsCoupling π (finiteProbMeasure x μ) (finiteProbMeasure y ν) :=
    ⟨discreteCouplingMeasure x y (fun i j ↦ μ i * ν j),
      isCoupling_discreteCouplingMeasure x y (isDiscreteCoupling_mul hμ hν)⟩
  have hτ_nonneg : 0 ≤ τ := minSaturationThreshold_nonneg c (fun _ ↦ constUtility) μ ν
  have hle_wInf : wInf ≤ ENNReal.ofReal τ := by
    obtain ⟨W, hW, hsupp⟩ := exists_isDiscreteCoupling_minSaturationThreshold c hμ hν
    refine (TauCeti.wassersteinEDist_top_le_iff _ _ hcoup).2 ?_
    refine ⟨discreteCouplingMeasure x y W, isCoupling_discreteCouplingMeasure x y hW, ?_⟩
    rw [ae_iff]
    rw [discreteCouplingMeasure_eq_finiteProbMeasure,
      finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : edist (x p.1) (y p.2) ≤ ENNReal.ofReal τ
    · simp [hp]
    · have hlt : ENNReal.ofReal τ < edist (x p.1) (y p.2) := not_le.1 hp
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτ_nonneg] at hlt
      simp [hsupp p.1 p.2 hlt]
  have hwInf_ne_top : wInf ≠ ⊤ := (hle_wInf.trans_lt ENNReal.ofReal_lt_top).ne
  have hge_wInf : ENNReal.ofReal τ ≤ wInf := by
    obtain ⟨π, hπ, hae⟩ := (TauCeti.wassersteinEDist_top_le_iff _ _ hcoup).1 (le_refl wInf)
    obtain ⟨W, hW, rfl⟩ := exists_isDiscreteCoupling_discreteCouplingMeasure_eq x y hμ hν hπ
    have hsupp : ∀ i j, wInf.toReal < dist (x i) (y j) → W i j = 0 := fun i j hlt ↦ by
      have hed_lt : wInf < edist (x i) (y j) := by
        rw [← ENNReal.ofReal_toReal hwInf_ne_top, edist_dist]
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.2 hlt
      have hnull : discreteCouplingMeasure x y W {z : α × α | ¬ edist z.1 z.2 ≤ wInf} = 0 :=
        mem_ae_iff.1 hae
      have hle_zero : ENNReal.ofReal (W i j) ≤ 0 := by
        calc
          ENNReal.ofReal (W i j)
              ≤ discreteCouplingMeasure x y W {(x i, y j)} := by
                rw [discreteCouplingMeasure_eq_finiteProbMeasure,
                  finiteProbMeasure_apply_of_measurableSingletonClass]
                refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
                  (Finset.mem_univ (i, j)))
                simp
          _ ≤ discreteCouplingMeasure x y W {z : α × α | ¬ edist z.1 z.2 ≤ wInf} :=
                measure_mono fun z hz ↦ by
                  rcases hz with rfl
                  exact not_le.2 hed_lt
          _ = 0 := hnull
      have hofReal0 : ENNReal.ofReal (W i j) = 0 := le_antisymm hle_zero zero_le
      exact le_antisymm (ENNReal.ofReal_eq_zero.1 hofReal0) (hW.nonneg i j)
    have hmem : wInf.toReal ∈ saturationThresholds c (fun _ ↦ constUtility) μ ν := by
      rw [saturationThresholds_constUtility_eq (fun i j ↦ dist_nonneg) hμ hν]
      exact ⟨W, hW, hsupp⟩
    calc
      ENNReal.ofReal τ ≤ ENNReal.ofReal wInf.toReal :=
        ENNReal.ofReal_le_ofReal (minSaturationThreshold_le hmem)
      _ = wInf := ENNReal.ofReal_toReal hwInf_ne_top
  exact le_antisymm hge_wInf hle_wInf

/-- Finiteness of `TauCeti.wassersteinEDist ∞` between two finitely supported probability
measures on a Polish pseudometric space. -/
theorem wassersteinEDist_top_finiteProbMeasure_ne_top
    (x : ι → α) (y : κ → α) {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    TauCeti.wassersteinEDist ∞ (finiteProbMeasure x μ) (finiteProbMeasure y ν) ≠ ⊤ := by
  rw [← ennreal_ofReal_minSaturationThreshold_constUtility_eq_wassersteinEDist_top x y hμ hν]
  exact ENNReal.ofReal_ne_top

/-- Real-valued MNF characterization of `TauCeti.wassersteinEDist ∞` on Polish pseudometric
spaces. -/
theorem minSaturationThreshold_constUtility_eq_toReal_wassersteinEDist_top
    (x : ι → α) (y : κ → α) {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    minSaturationThreshold (fun i j ↦ dist (x i) (y j)) (fun _ ↦ constUtility) μ ν =
      (TauCeti.wassersteinEDist ∞ (finiteProbMeasure x μ) (finiteProbMeasure y ν)).toReal := by
  rw [← ennreal_ofReal_minSaturationThreshold_constUtility_eq_wassersteinEDist_top x y hμ hν,
    ENNReal.toReal_ofReal (minSaturationThreshold_nonneg _ _ _ _)]

end MetricAndEuclidean

section EuclideanSpecialization

/-- **Euclidean MNF characterization of `W_∞` (`ℝ≥0∞` form).** For finite point clouds `x, y`
in `EuclideanSpace ℝ (Fin n)` with weight vectors `μ, ν`, `ENNReal.ofReal` of the minimal
saturation threshold for `constUtility` equals
`TauCeti.wassersteinEDist ∞ (finiteProbMeasure x μ) (finiteProbMeasure y ν)`. -/
theorem ennreal_ofReal_minSaturationThreshold_constUtility_euclid_eq {n : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin n)) (y : κ → EuclideanSpace ℝ (Fin n))
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    ENNReal.ofReal
        (minSaturationThreshold (fun i j ↦ dist (x i) (y j)) (fun _ ↦ constUtility) μ ν) =
      TauCeti.wassersteinEDist ∞ (finiteProbMeasure x μ) (finiteProbMeasure y ν) :=
  ennreal_ofReal_minSaturationThreshold_constUtility_eq_wassersteinEDist_top x y hμ hν

/-- **Euclidean MNF characterization of `W_∞` (`ℝ` form).** -/
theorem minSaturationThreshold_constUtility_euclid_eq {n : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin n)) (y : κ → EuclideanSpace ℝ (Fin n))
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    minSaturationThreshold (fun i j ↦ dist (x i) (y j)) (fun _ ↦ constUtility) μ ν =
      (TauCeti.wassersteinEDist ∞ (finiteProbMeasure x μ) (finiteProbMeasure y ν)).toReal :=
  minSaturationThreshold_constUtility_eq_toReal_wassersteinEDist_top x y hμ hν

/-- **MNF characterization of `W_∞` on a finite Euclidean support `X : Finset` (`ℝ≥0∞` form).** -/
theorem ennreal_ofReal_minSaturationThreshold_constUtility_finset_euclid_eq {n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) {μ ν : ↥X → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    ENNReal.ofReal (minSaturationThreshold
        (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
        (fun _ ↦ constUtility) μ ν) =
      TauCeti.wassersteinEDist ∞
        (finiteProbMeasure (Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) μ)
        (finiteProbMeasure (Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) ν) :=
  ennreal_ofReal_minSaturationThreshold_constUtility_euclid_eq
    (Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) Subtype.val hμ hν

/-- **MNF characterization of `W_∞` on a finite Euclidean support `X : Finset` (`ℝ` form).** -/
theorem minSaturationThreshold_constUtility_finset_euclid_eq {n : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin n))) {μ ν : ↥X → ℝ}
    (hμ : IsWeightVec μ) (hν : IsWeightVec ν) :
    minSaturationThreshold (fun a b : ↥X ↦ dist (a : EuclideanSpace ℝ (Fin n)) b)
        (fun _ ↦ constUtility) μ ν =
      (TauCeti.wassersteinEDist ∞
        (finiteProbMeasure (Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) μ)
        (finiteProbMeasure (Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) ν)).toReal :=
  minSaturationThreshold_constUtility_euclid_eq
    (Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) Subtype.val hμ hν

end EuclideanSpecialization

end InfinityWassersteinCharacterization

/-! ### 6. Non-vacuity and benchmark witnesses -/

section Witnesses

/-- Non-trivial two-point witness computing `minSaturationThreshold` for `constUtility` as `3`,
verifying exact non-vacuous agreement with the discrete `W_∞` transport cost on `Fin 2`. -/
theorem minSaturationThreshold_constUtility_finTwo_witness :
    let c : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = 0 then (if j = 0 then 1 else 5) else (if j = 0 then 1 else 3)
    let μ : Fin 2 → ℝ := fun _ ↦ 2⁻¹
    minSaturationThreshold c (fun _ ↦ constUtility) μ μ = 3 := by
  intro c μ
  have hc : ∀ i j, 0 ≤ c i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [c]
  have hμ : IsWeightVec μ := isWeightVec_uniform
  let W₀ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 2⁻¹ else 0
  have hW₀ : IsDiscreteCoupling μ μ W₀ := isDiscreteCoupling_diag hμ.nonneg
  have hW₀_supp : ∀ i j, (3 : ℝ) < c i j → W₀ i j = 0 := fun i j hlt ↦ by
    fin_cases i <;> fin_cases j
    · dsimp [c, W₀] at hlt ⊢; linarith
    · simp [W₀]
    · simp [W₀]
    · dsimp [c, W₀] at hlt ⊢; linarith
  have hmem3 : (3 : ℝ) ∈ saturationThresholds c (fun _ ↦ constUtility) μ μ := by
    rw [saturationThresholds_constUtility_eq hc hμ hμ]
    exact ⟨W₀, hW₀, hW₀_supp⟩
  have hle3 : minSaturationThreshold c (fun _ ↦ constUtility) μ μ ≤ 3 :=
    minSaturationThreshold_le hmem3
  have hge3 : 3 ≤ minSaturationThreshold c (fun _ ↦ constUtility) μ μ := by
    rw [minSaturationThreshold_constUtility_eq_sInf hc hμ hμ]
    refine le_csInf ⟨3, W₀, hW₀, hW₀_supp⟩ ?_
    rintro r ⟨W, hW, hsupp⟩
    by_contra hlt
    rw [not_le] at hlt
    have hW01 : W 0 1 = 0 := hsupp 0 1 (by norm_num [c]; linarith)
    have hW11 : W 1 1 = 0 := hsupp 1 1 (by norm_num [c]; linarith)
    have hcol1 := hW.sum_fst 1
    simp only [Fin.sum_univ_two, hW01, hW11, add_zero, μ] at hcol1
    norm_num at hcol1
  exact le_antisymm hle3 hge3

/-- Non-trivial witness for `compCostUtility` with target total mass `|ν| = 2 > 1`, showing
the minimal saturation threshold equals `1` when one target atom has capacity `1`. -/
theorem minSaturationThreshold_compCost_unbalanced_finTwo_witness :
    let c : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = 0 then (if j = 0 then 1 else 9) else (if j = 0 then 1 else 8)
    let μ : Fin 2 → ℝ := fun _ ↦ 2⁻¹
    let ν : Fin 2 → ℝ := fun _ ↦ 1
    minSaturationThreshold c (compCostUtility c) μ ν = 1 := by
  intro c μ ν
  have hμ : IsWeightVec μ := isWeightVec_uniform
  let η₀ : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 2⁻¹ else 0
  have hη₀_flow : IsNearbyFlow c 1 μ ν η₀ := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [η₀], fun i j hlt ↦ by
        fin_cases i <;> fin_cases j
        · dsimp [c, η₀] at hlt ⊢; linarith
        · simp [η₀]
        · dsimp [c, η₀] at hlt ⊢; linarith
        · simp [η₀],
      fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, η₀, ν],
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, η₀, μ]⟩
  have hη₀_sum : ∑ i, ∑ j, η₀ i j = 1 := by
    norm_num [Fin.sum_univ_two, η₀]
  have hη₀_max : IsMaxNearbyFlow c 1 (compCostUtility c 1) μ ν η₀ := by
    refine ⟨hη₀_flow, fun η' hη' ↦ ?_⟩
    have h01 : η' 0 1 = 0 := hη'.eq_zero_of_lt (by norm_num [c])
    have h11 : η' 1 1 = 0 := hη'.eq_zero_of_lt (by norm_num [c])
    rw [nearbyObjective_eq_sum_of_isNearbyFlow hη',
      nearbyObjective_eq_sum_of_isNearbyFlow hη₀_flow]
    simp only [Fin.sum_univ_two, compCostUtility_apply, c, η₀, h01, h11]
    norm_num
  have hmem1 : (1 : ℝ) ∈ saturationThresholds c (compCostUtility c) μ ν :=
    ⟨zero_le_one, η₀, hη₀_max, hη₀_sum⟩
  have hle1 : minSaturationThreshold c (compCostUtility c) μ ν ≤ 1 :=
    minSaturationThreshold_le hmem1
  have hge1 : 1 ≤ minSaturationThreshold c (compCostUtility c) μ ν := by
    rw [minSaturationThreshold_def]
    refine le_csInf ⟨1, hmem1⟩ ?_
    rintro t ⟨_, η, hη, hsum⟩
    by_contra hlt
    rw [not_le] at hlt
    have h00 : η 0 0 = 0 := hη.isNearbyFlow.eq_zero_of_lt (by norm_num [c]; linarith)
    have h01 : η 0 1 = 0 := hη.isNearbyFlow.eq_zero_of_lt (by norm_num [c]; linarith)
    have h10 : η 1 0 = 0 := hη.isNearbyFlow.eq_zero_of_lt (by norm_num [c]; linarith)
    have h11 : η 1 1 = 0 := hη.isNearbyFlow.eq_zero_of_lt (by norm_num [c]; linarith)
    simp [Fin.sum_univ_two, h00, h01, h10, h11] at hsum
  exact le_antisymm hle1 hge1

end Witnesses

end Papers.arxiv_2508_10589
