module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Papers.arxiv_2506_05037.Quasicontinuous.Localization

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Separated Nets, Partitions of Unity, and Discrete Net Smoothing

This module establishes bounded-overlap cardinality bounds for $\rho$-separated nets in doubling
metric measure spaces, constructs locally finite Lipschitz partitions of unity subordinate to open
net covers, and proves continuity, pointwise convexity bounds, and far/near Lipschitz-type
oscillation bounds for the resulting discrete net sums `smoothNetSum`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».separated_inter_ball_finite_card_le`:
  bounded-overlap cardinality estimate for intersections of $\rho$-separated nets with metric balls.
* `Papers.«arxiv-2506.05037».smoothNetSum`, `Papers.«arxiv-2506.05037».smoothNetSum_def`:
  partition-of-unity average of a net-indexed real family.
* `Papers.«arxiv-2506.05037».continuous_smoothNetSum`:
  continuity of `smoothNetSum`.
* `Papers.«arxiv-2506.05037».smoothNetSum_ge`, `Papers.«arxiv-2506.05037».smoothNetSum_le`,
  `Papers.«arxiv-2506.05037».abs_smoothNetSum_sub_le_far`,
  `Papers.«arxiv-2506.05037».abs_smoothNetSum_sub_le_near`:
  pointwise convexity bounds and far/near oscillation bounds for `smoothNetSum`.

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 4 part 2 (net smoothing
  machinery for `thm:quasicont repesent`).
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open MeasureTheory Set Filter ENNReal
open scoped NNReal Topology

noncomputable section

section SeparatedNetSmoothing

variable {X : Type*} [MetricSpace X]

/-- Any `ρ`-separated subset `Γ ⊆ X` (`0 < ρ`) has finite intersection with every open ball
`ball x R` (`0 < R`), with cardinality bounded by `c_μ ^ m` whenever
`2 * R + ρ / 2 ≤ 2 ^ m * (ρ / 2)`. -/
lemma separated_inter_ball_finite_card_le [MeasurableSpace X] [OpensMeasurableSpace X]
    {c_μ c_R κ : ℝ} {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    {Γ : Set X} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hsep : Metric.IsSeparatedBy ρ Γ)
    {m : ℕ} (hm : 2 * R + ρ / 2 ≤ (2 : ℝ) ^ m * (ρ / 2)) (x : X) :
    (Γ ∩ Metric.ball x R).Finite ∧
      ∀ F : Finset X, (↑F : Set X) ⊆ Γ ∩ Metric.ball x R → (F.card : ℝ) ≤ c_μ ^ m := by
  have hcard : ∀ F : Finset X, (↑F : Set X) ⊆ Γ ∩ Metric.ball x R → (F.card : ℝ) ≤ c_μ ^ m := by
    intro F hF
    have hdisj : (↑F : Set X).PairwiseDisjoint (fun y ↦ Metric.ball y (ρ / 2)) :=
      fun a ha b hb hab ↦ hsep.disjoint_ball (hF ha).1 (hF hb).1 hab (by linarith)
    have hsub : ∀ y ∈ F, Metric.ball y (ρ / 2) ⊆ Metric.ball x (R + ρ / 2) := fun y hy z hz ↦ by
      have hyx : dist y x < R := (hF hy).2
      rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z y x]
    have hvol : ∀ y ∈ F, μ (Metric.ball x (R + ρ / 2)) ≤
        ENNReal.ofReal (c_μ ^ m) * μ (Metric.ball y (ρ / 2)) := fun y hy ↦ by
      have hyx : dist y x < R := (hF hy).2
      have hsub2 : Metric.ball x (R + ρ / 2) ⊆ Metric.ball y ((2 : ℝ) ^ m * (ρ / 2)) := by
        intro z hz; rw [Metric.mem_ball] at hz ⊢
        have h1 : dist z y ≤ dist z x + dist x y := dist_triangle z x y
        rw [dist_comm x y] at h1; linarith
      exact (measure_mono hsub2).trans (hstand.measure_ball_two_pow_mul_le m y (half_pos hρ))
    have hsum : (F.card : ℝ≥0∞) * μ (Metric.ball x (R + ρ / 2)) ≤
        ENNReal.ofReal (c_μ ^ m) * μ (Metric.ball x (R + ρ / 2)) := calc
      (F.card : ℝ≥0∞) * μ (Metric.ball x (R + ρ / 2))
          = ∑ _y ∈ F, μ (Metric.ball x (R + ρ / 2)) := by simp
      _ ≤ ∑ y ∈ F, ENNReal.ofReal (c_μ ^ m) * μ (Metric.ball y (ρ / 2)) :=
          Finset.sum_le_sum fun y hy ↦ hvol y hy
      _ = ENNReal.ofReal (c_μ ^ m) * ∑ y ∈ F, μ (Metric.ball y (ρ / 2)) := by rw [Finset.mul_sum]
      _ = ENNReal.ofReal (c_μ ^ m) * μ (⋃ y ∈ F, Metric.ball y (ρ / 2)) := by
          rw [measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet]
      _ ≤ ENNReal.ofReal (c_μ ^ m) * μ (Metric.ball x (R + ρ / 2)) :=
          mul_le_mul_right (measure_mono (Set.iUnion₂_subset hsub)) _
    have hfin_ball := (ENNReal.mul_le_mul_iff_left
      (hstand.measure_ball_ne_zero x (by positivity))
      (hstand.measure_ball_ne_top x (by positivity))).mp hsum
    rw [← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (pow_nonneg hstand.c_μ_pos.le m)] at hfin_ball
    exact hfin_ball
  refine ⟨?_, hcard⟩
  by_contra hinf
  obtain ⟨F, hF_sub, hF_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (Nat.floor (c_μ ^ m) + 1)
  have hle := hcard F hF_sub; rw [hF_card] at hle
  exact (Nat.lt_succ_of_le le_rfl).not_ge (Nat.le_floor hle)

/-- Sum of plateau cutoff weights over a `ρ`-separated net `Γ`. -/
def netWeightSum (Γ : Set X) (ρ : ℝ) (x : X) : ℝ :=
  ∑ᶠ y : X, Γ.indicator (fun z ↦ plateauCutoff z ρ x) y

/-- Normalized partition-of-unity weight centered at `y` for the `ρ`-cover on `Γ`. -/
def netPartUnity (Γ : Set X) (ρ : ℝ) (y x : X) : ℝ :=
  Γ.indicator (fun z ↦ plateauCutoff z ρ x) y / netWeightSum Γ ρ x

/-- Locally finite partition-of-unity weighted average `∑ᶠ y, φ_y(x) a(y)` subordinate to the
`ρ`-cover centered at `Γ`. -/
def smoothNetSum (Γ : Set X) (ρ : ℝ) (a : X → ℝ) (x : X) : ℝ :=
  ∑ᶠ y : X, netPartUnity Γ ρ y x * a y

lemma smoothNetSum_def (Γ : Set X) (ρ : ℝ) (a : X → ℝ) (x : X) :
    smoothNetSum Γ ρ a x = ∑ᶠ y : X, netPartUnity Γ ρ y x * a y := rfl

private lemma net_support_subset {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ) (x : X)
    (S : Finset X) (hS : Γ ∩ Metric.ball x (2 * ρ) ⊆ ↑S) (f : X → ℝ) :
    Function.support (fun y ↦ Γ.indicator (fun z ↦ plateauCutoff z ρ x) y * f y) ⊆ ↑S := by
  intro y hy
  rw [Function.mem_support] at hy
  apply hS
  by_cases hyΓ : y ∈ Γ
  · refine ⟨hyΓ, ?_⟩
    by_contra hyB
    have hxy : x ∉ Metric.ball y (2 * ρ) := by rwa [Metric.mem_ball, dist_comm]
    rw [indicator_of_mem hyΓ, plateauCutoff_eq_zero hρ hxy, zero_mul] at hy
    exact hy rfl
  · rw [indicator_of_notMem hyΓ, zero_mul] at hy; exact (hy rfl).elim

private lemma netWeightSum_eq_sum {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ) {x : X}
    {S : Finset X} (hS : Γ ∩ Metric.ball x (2 * ρ) ⊆ ↑S) :
    netWeightSum Γ ρ x = ∑ y ∈ S, Γ.indicator (fun z ↦ plateauCutoff z ρ x) y := by
  have hsupp := net_support_subset hρ x S hS (fun _ ↦ 1)
  simp only [mul_one] at hsupp
  exact finsum_eq_sum_of_support_subset _ hsupp

private lemma smoothNetSum_eq_sum {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ) (a : X → ℝ) {x : X}
    {S : Finset X} (hS : Γ ∩ Metric.ball x (2 * ρ) ⊆ ↑S) :
    smoothNetSum Γ ρ a x = ∑ y ∈ S, netPartUnity Γ ρ y x * a y := by
  dsimp only [smoothNetSum]
  refine finsum_eq_sum_of_support_subset _ fun y hy ↦ ?_
  apply net_support_subset hρ x S hS a
  rw [Function.mem_support] at hy ⊢
  intro h; apply hy
  dsimp [netPartUnity]; rw [div_mul_eq_mul_div, h, zero_div]

private lemma netWeightSum_ge_one {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : Set.univ ⊆ ⋃ y ∈ Γ, Metric.ball y ρ) (hfin : ∀ x, (Γ ∩ Metric.ball x (2 * ρ)).Finite)
    (x : X) : 1 ≤ netWeightSum Γ ρ x := by
  obtain ⟨y₀, hy₀, hxy₀⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
  have hy₀_mem : y₀ ∈ (hfin x).toFinset := (hfin x).mem_toFinset.mpr ⟨hy₀, by
    rw [Metric.mem_ball, dist_comm]; exact (Metric.mem_ball.mp hxy₀).trans (by linarith)⟩
  rw [netWeightSum_eq_sum hρ (by rw [(hfin x).coe_toFinset])]
  calc (1 : ℝ) = Γ.indicator (fun z ↦ plateauCutoff z ρ x) y₀ := by
        rw [indicator_of_mem hy₀, plateauCutoff_eq_one hρ hxy₀]
    _ ≤ ∑ y ∈ (hfin x).toFinset, Γ.indicator (fun z ↦ plateauCutoff z ρ x) y :=
        Finset.single_le_sum (fun y _ ↦
          indicator_nonneg (fun z _ ↦ (plateauCutoff_bnd z ρ x).1) y) hy₀_mem

private lemma netPartUnity_nonneg {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : Set.univ ⊆ ⋃ y ∈ Γ, Metric.ball y ρ) (hfin2 : ∀ x, (Γ ∩ Metric.ball x (2 * ρ)).Finite)
    (y x : X) : 0 ≤ netPartUnity Γ ρ y x :=
  div_nonneg (indicator_nonneg (fun z _ ↦ (plateauCutoff_bnd z ρ x).1) y)
    (lt_of_lt_of_le zero_lt_one (netWeightSum_ge_one hρ hcov hfin2 x)).le

private lemma sum_netPartUnity_eq_one {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : Set.univ ⊆ ⋃ y ∈ Γ, Metric.ball y ρ) (hfin2 : ∀ x, (Γ ∩ Metric.ball x (2 * ρ)).Finite)
    {x : X} {S : Finset X} (hS : Γ ∩ Metric.ball x (2 * ρ) ⊆ ↑S) :
    ∑ y ∈ S, netPartUnity Γ ρ y x = 1 := by
  simp only [netPartUnity, ← Finset.sum_div, ← netWeightSum_eq_sum hρ hS]
  exact div_self (lt_of_lt_of_le zero_lt_one (netWeightSum_ge_one hρ hcov hfin2 x)).ne'

private lemma continuous_sum_finset {S : Finset X} {f : X → X → ℝ}
    (hf : ∀ y ∈ S, Continuous (f y)) : Continuous (fun x ↦ ∑ y ∈ S, f y x) := by
  classical
  induction S using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s has ih =>
    have hf' : Continuous (fun x ↦ f a x + ∑ y ∈ s, f y x) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))
    simpa only [Finset.sum_insert has] using hf'

/-- Continuity of `smoothNetSum Γ ρ a` under a `ρ`-covering with locally finite `3 * ρ`-overlap. -/
lemma continuous_smoothNetSum {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : Set.univ ⊆ ⋃ y ∈ Γ, Metric.ball y ρ) (hfin3 : ∀ x, (Γ ∩ Metric.ball x (3 * ρ)).Finite)
    (a : X → ℝ) : Continuous (smoothNetSum Γ ρ a) := by
  have hfin2 : ∀ x, (Γ ∩ Metric.ball x (2 * ρ)).Finite := fun x ↦
    (hfin3 x).subset (Set.inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith)))
  rw [continuous_iff_continuousAt]
  intro x₀
  let S : Finset X := (hfin3 x₀).toFinset
  have heq : ∀ x ∈ Metric.ball x₀ ρ, smoothNetSum Γ ρ a x =
      (∑ y ∈ S, Γ.indicator (fun z ↦ plateauCutoff z ρ x) y * a y) /
        (∑ y ∈ S, Γ.indicator (fun z ↦ plateauCutoff z ρ x) y) := fun x hx ↦ by
    have hsub : Γ ∩ Metric.ball x (2 * ρ) ⊆ ↑S := fun y hy ↦ by
      rw [Finset.mem_coe, (hfin3 x₀).mem_toFinset]
      refine ⟨hy.1, ?_⟩
      have hx' : dist x x₀ < ρ := hx
      have hy' : dist y x < 2 * ρ := hy.2
      rw [Metric.mem_ball]; linarith [dist_triangle y x x₀]
    rw [smoothNetSum_eq_sum hρ a hsub]
    simp only [netPartUnity, div_mul_eq_mul_div, ← Finset.sum_div, netWeightSum_eq_sum hρ hsub]
  refine (continuousAt_congr (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hρ) heq)).mpr ?_
  refine ContinuousAt.div ?_ ?_ ?_
  · refine (continuous_sum_finset fun y _ ↦ ?_).continuousAt
    by_cases hy : y ∈ Γ
    · simp only [indicator_of_mem hy]
      exact (continuous_plateauCutoff y ρ).mul continuous_const
    · simp only [indicator_of_notMem hy, zero_mul]; exact continuous_const
  · refine (continuous_sum_finset fun y _ ↦ ?_).continuousAt
    by_cases hy : y ∈ Γ
    · simp only [indicator_of_mem hy]; exact continuous_plateauCutoff y ρ
    · simp only [indicator_of_notMem hy]; exact continuous_const
  · have hsub₀ : Γ ∩ Metric.ball x₀ (2 * ρ) ⊆ ↑S := fun y hy ↦ by
      rw [Finset.mem_coe, (hfin3 x₀).mem_toFinset]
      exact ⟨hy.1, Metric.ball_subset_ball (by linarith) hy.2⟩
    rw [← netWeightSum_eq_sum hρ hsub₀]
    linarith [netWeightSum_ge_one hρ hcov hfin2 x₀]

/-- Convexity lower bound for `smoothNetSum`. -/
lemma smoothNetSum_ge {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : Set.univ ⊆ ⋃ y ∈ Γ, Metric.ball y ρ) (hfin2 : ∀ x, (Γ ∩ Metric.ball x (2 * ρ)).Finite)
    {a : X → ℝ} {x : X} {L : ℝ} (hL : ∀ y ∈ Γ, x ∈ Metric.ball y (2 * ρ) → L ≤ a y) :
    L ≤ smoothNetSum Γ ρ a x := by
  let S : Finset X := (hfin2 x).toFinset
  have hS : Γ ∩ Metric.ball x (2 * ρ) ⊆ ↑S := by rw [(hfin2 x).coe_toFinset]
  have h1 : ∑ y ∈ S, netPartUnity Γ ρ y x = 1 := sum_netPartUnity_eq_one hρ hcov hfin2 hS
  rw [smoothNetSum_eq_sum hρ a hS]
  calc L = ∑ y ∈ S, netPartUnity Γ ρ y x * L := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ y ∈ S, netPartUnity Γ ρ y x * a y := Finset.sum_le_sum fun y hy ↦ by
        have hy' := (hfin2 x).mem_toFinset.mp hy
        exact mul_le_mul_of_nonneg_left
          (hL y hy'.1 (by rw [Metric.mem_ball, dist_comm]; exact hy'.2))
          (netPartUnity_nonneg hρ hcov hfin2 y x)

/-- Convexity upper bound for `smoothNetSum`. -/
lemma smoothNetSum_le {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : Set.univ ⊆ ⋃ y ∈ Γ, Metric.ball y ρ) (hfin2 : ∀ x, (Γ ∩ Metric.ball x (2 * ρ)).Finite)
    {a : X → ℝ} {x : X} {M : ℝ} (hM : ∀ y ∈ Γ, x ∈ Metric.ball y (2 * ρ) → a y ≤ M) :
    smoothNetSum Γ ρ a x ≤ M := by
  let S : Finset X := (hfin2 x).toFinset
  have hS : Γ ∩ Metric.ball x (2 * ρ) ⊆ ↑S := by rw [(hfin2 x).coe_toFinset]
  have h1 : ∑ y ∈ S, netPartUnity Γ ρ y x = 1 := sum_netPartUnity_eq_one hρ hcov hfin2 hS
  rw [smoothNetSum_eq_sum hρ a hS]
  calc ∑ y ∈ S, netPartUnity Γ ρ y x * a y
      ≤ ∑ y ∈ S, netPartUnity Γ ρ y x * M := Finset.sum_le_sum fun y hy ↦ by
        have hy' := (hfin2 x).mem_toFinset.mp hy
        exact mul_le_mul_of_nonneg_left
          (hM y hy'.1 (by rw [Metric.mem_ball, dist_comm]; exact hy'.2))
          (netPartUnity_nonneg hρ hcov hfin2 y x)
    _ = M := by rw [← Finset.sum_mul, h1, one_mul]

/-- Far-point difference bound for `smoothNetSum`. -/
lemma abs_smoothNetSum_sub_le_far {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : Set.univ ⊆ ⋃ y ∈ Γ, Metric.ball y ρ) (hfin2 : ∀ x, (Γ ∩ Metric.ball x (2 * ρ)).Finite)
    {a : X → ℝ} {x z : X} {M : ℝ}
    (hM : ∀ y₁ ∈ Γ, x ∈ Metric.ball y₁ (2 * ρ) →
      ∀ y₂ ∈ Γ, z ∈ Metric.ball y₂ (2 * ρ) → |a y₁ - a y₂| ≤ M) :
    |smoothNetSum Γ ρ a x - smoothNetSum Γ ρ a z| ≤ M := by
  have hz : ∀ y₁ ∈ Γ, x ∈ Metric.ball y₁ (2 * ρ) →
      smoothNetSum Γ ρ a z - M ≤ a y₁ ∧ a y₁ ≤ smoothNetSum Γ ρ a z + M := fun y₁ hy₁ hxy₁ ↦ by
    have h1 := smoothNetSum_le hρ hcov hfin2 (a := a) (x := z) (M := a y₁ + M)
      fun y₂ hy₂ hzy₂ ↦ by linarith [(abs_sub_le_iff.mp (hM y₁ hy₁ hxy₁ y₂ hy₂ hzy₂)).2]
    have h2 := smoothNetSum_ge hρ hcov hfin2 (a := a) (x := z) (L := a y₁ - M)
      fun y₂ hy₂ hzy₂ ↦ by linarith [(abs_sub_le_iff.mp (hM y₁ hy₁ hxy₁ y₂ hy₂ hzy₂)).1]
    exact ⟨by linarith, by linarith⟩
  have h1 := smoothNetSum_le hρ hcov hfin2 (a := a) (x := x) (M := smoothNetSum Γ ρ a z + M)
    fun y₁ hy₁ hxy₁ ↦ (hz y₁ hy₁ hxy₁).2
  have h2 := smoothNetSum_ge hρ hcov hfin2 (a := a) (x := x) (L := smoothNetSum Γ ρ a z - M)
    fun y₁ hy₁ hxy₁ ↦ (hz y₁ hy₁ hxy₁).1
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Near-point Lipschitz difference bound for `smoothNetSum` when `dist x z < ρ`. -/
lemma abs_smoothNetSum_sub_le_near {Γ : Set X} {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : Set.univ ⊆ ⋃ y ∈ Γ, Metric.ball y ρ) (hfin3 : ∀ x, (Γ ∩ Metric.ball x (3 * ρ)).Finite)
    {a : X → ℝ} {x z : X} {M : ℝ} (hxz : dist x z < ρ)
    {y₀ : X} (_hy₀ : y₀ ∈ Γ) (_hxy₀ : x ∈ Metric.ball y₀ ρ)
    (hM : ∀ y ∈ Γ, y ∈ Metric.ball x (3 * ρ) → |a y - a y₀| ≤ M) :
    |smoothNetSum Γ ρ a x - smoothNetSum Γ ρ a z| ≤
      ((hfin3 x).toFinset.card : ℝ) * (1 + ((hfin3 x).toFinset.card : ℝ)) * (dist x z / ρ) * M := by
  have hfin2 : ∀ t, (Γ ∩ Metric.ball t (2 * ρ)).Finite := fun t ↦
    (hfin3 t).subset (Set.inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith)))
  let S : Finset X := (hfin3 x).toFinset
  have hSx : Γ ∩ Metric.ball x (2 * ρ) ⊆ ↑S := fun y hy ↦ by
    rw [Finset.mem_coe, (hfin3 x).mem_toFinset]
    exact ⟨hy.1, Metric.ball_subset_ball (by linarith) hy.2⟩
  have hSz : Γ ∩ Metric.ball z (2 * ρ) ⊆ ↑S := fun y hy ↦ by
    rw [Finset.mem_coe, (hfin3 x).mem_toFinset]; refine ⟨hy.1, ?_⟩
    have hyz : dist y z < 2 * ρ := hy.2
    rw [Metric.mem_ball]; rw [dist_comm] at hxz; linarith [dist_triangle y z x]
  have hWx := netWeightSum_ge_one hρ hcov hfin2 x
  have hWz := netWeightSum_ge_one hρ hcov hfin2 z
  have hWx_pos : 0 < netWeightSum Γ ρ x := by linarith
  have hWz_pos : 0 < netWeightSum Γ ρ z := by linarith
  have hsum_x := sum_netPartUnity_eq_one hρ hcov hfin2 hSx
  have hsum_z := sum_netPartUnity_eq_one hρ hcov hfin2 hSz
  rw [smoothNetSum_eq_sum hρ a hSx, smoothNetSum_eq_sum hρ a hSz]
  have hdiff_eq : (∑ y ∈ S, netPartUnity Γ ρ y x * a y) - ∑ y ∈ S, netPartUnity Γ ρ y z * a y =
      ∑ y ∈ S, (netPartUnity Γ ρ y x - netPartUnity Γ ρ y z) * (a y - a y₀) := by
    have h0 : ((∑ y ∈ S, netPartUnity Γ ρ y x) - ∑ y ∈ S, netPartUnity Γ ρ y z) * a y₀ = 0 := by
      rw [hsum_x, hsum_z, sub_self, zero_mul]
    rw [← Finset.sum_sub_distrib]
    calc ∑ y ∈ S, (netPartUnity Γ ρ y x * a y - netPartUnity Γ ρ y z * a y)
        = ∑ y ∈ S, ((netPartUnity Γ ρ y x - netPartUnity Γ ρ y z) * (a y - a y₀) +
            (netPartUnity Γ ρ y x - netPartUnity Γ ρ y z) * a y₀) :=
          Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ y ∈ S, (netPartUnity Γ ρ y x - netPartUnity Γ ρ y z) * (a y - a y₀) +
            ((∑ y ∈ S, netPartUnity Γ ρ y x) - ∑ y ∈ S, netPartUnity Γ ρ y z) * a y₀ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = _ := by rw [h0, add_zero]
  have hW_diff : |netWeightSum Γ ρ z - netWeightSum Γ ρ x| ≤ (S.card : ℝ) * (dist x z / ρ) := by
    rw [netWeightSum_eq_sum hρ hSz, netWeightSum_eq_sum hρ hSx, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ y ∈ S, |Γ.indicator (fun w ↦ plateauCutoff w ρ z) y -
            Γ.indicator (fun w ↦ plateauCutoff w ρ x) y|
        ≤ ∑ _y ∈ S, (dist x z / ρ) := Finset.sum_le_sum fun y _ ↦ by
          by_cases hy : y ∈ Γ
          · simp only [indicator_of_mem hy]
            exact (abs_plateauCutoff_sub_le y hρ z x).trans_eq (by rw [dist_comm])
          · simp only [indicator_of_notMem hy, sub_self, abs_zero]; positivity
      _ = (S.card : ℝ) * (dist x z / ρ) := by simp
  have hφ_diff : ∀ y ∈ S, |netPartUnity Γ ρ y x - netPartUnity Γ ρ y z| ≤
      (1 + (S.card : ℝ)) * (dist x z / ρ) := fun y _ ↦ by
    dsimp [netPartUnity]
    by_cases hy : y ∈ Γ
    · simp only [indicator_of_mem hy]
      rw [show plateauCutoff y ρ x / netWeightSum Γ ρ x - plateauCutoff y ρ z / netWeightSum Γ ρ z =
          (plateauCutoff y ρ x - plateauCutoff y ρ z) / netWeightSum Γ ρ x +
            plateauCutoff y ρ z * (netWeightSum Γ ρ z - netWeightSum Γ ρ x) /
              (netWeightSum Γ ρ x * netWeightSum Γ ρ z) by
        field_simp [hWx_pos.ne', hWz_pos.ne']; ring]
      refine (abs_add_le _ _).trans ?_
      have h1 : |(plateauCutoff y ρ x - plateauCutoff y ρ z) / netWeightSum Γ ρ x| ≤
          dist x z / ρ := by
        rw [abs_div, abs_of_pos hWx_pos]
        exact (div_le_self (abs_nonneg _) hWx).trans (abs_plateauCutoff_sub_le y hρ x z)
      have h2 : |plateauCutoff y ρ z * (netWeightSum Γ ρ z - netWeightSum Γ ρ x) /
          (netWeightSum Γ ρ x * netWeightSum Γ ρ z)| ≤ (S.card : ℝ) * (dist x z / ρ) := by
        rw [abs_div, abs_mul, abs_of_nonneg (plateauCutoff_bnd y ρ z).1,
          abs_of_pos (mul_pos hWx_pos hWz_pos)]
        refine (div_le_self (mul_nonneg (plateauCutoff_bnd y ρ z).1 (abs_nonneg _))
          (by nlinarith)).trans ?_
        calc plateauCutoff y ρ z * |netWeightSum Γ ρ z - netWeightSum Γ ρ x|
            ≤ 1 * ((S.card : ℝ) * (dist x z / ρ)) :=
              mul_le_mul (plateauCutoff_bnd y ρ z).2 hW_diff (abs_nonneg _) zero_le_one
          _ = (S.card : ℝ) * (dist x z / ρ) := one_mul _
      linarith
    · simp only [indicator_of_notMem hy, zero_div, sub_self, abs_zero]; positivity
  rw [hdiff_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ y ∈ S, |(netPartUnity Γ ρ y x - netPartUnity Γ ρ y z) * (a y - a y₀)|
      ≤ ∑ _y ∈ S, (1 + (S.card : ℝ)) * (dist x z / ρ) * M :=
        Finset.sum_le_sum fun y hy ↦ by
          rw [abs_mul]; have hy' := (hfin3 x).mem_toFinset.mp hy
          exact mul_le_mul (hφ_diff y hy) (hM y hy'.1 hy'.2) (abs_nonneg _) (by positivity)
    _ = (S.card : ℝ) * (1 + (S.card : ℝ)) * (dist x z / ρ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_assoc, mul_assoc]

end SeparatedNetSmoothing

end

end Papers.arxiv_2506_05037
