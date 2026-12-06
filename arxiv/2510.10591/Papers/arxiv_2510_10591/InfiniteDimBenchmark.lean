module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Selk, "Reweighting metric measure
   spaces and Onsager-Machlup", arXiv:2510.10591, https://arxiv.org/abs/2510.10591. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2510_10591.Corollaries

/-!
# Infinite-Dimensional Hilbert-Cube Geodesic Probability Benchmark

This module constructs an explicit infinite-dimensional geodesic probability space benchmark for
stretched-exponential small-ball asymptotics and conformal Onsager–Machlup rigidity on the
countable Hilbert cube `[0, 1]^ℕ` under standard Lean axioms:
1. **Weighted supremum geodesic metric**: `HilbertCube` (`ℕ → unitInterval`) with product topology,
   Borel measurable space, and `hilbertCubeDist x y = ⨆ k, |x_k - y_k| / (k + 1)` inducing the
   product topology definitionally and admitting affine geodesics (`TauCeti.IsGeodesicSpace`).
2. **Product uniform probability measure and dense core**: `hilbertCubeMeasure` via
   `MeasureTheory.Measure.infinitePi` of Lebesgue measure on `[0, 1]`, and the dense subset
   `hilbertCubeCore` of `(0, 1)^ℕ` sequences eventually equal to `1 / 2`, where small balls have
   measure `∏_{k < ⌊1 / (2 r)⌋₊} 2 (k + 1) r`, giving `OM₀ = 0` and
   `HasExpSmallBallAt hilbertCubeMeasure hilbertCubeCenter 1 (1 / 2)`.
3. **Conformal divergence and rigidity benchmarks**: conformal small-ball ratio divergence and
   Onsager–Machlup non-existence for `coordZeroPotential`, impossibility of polynomial small-ball
   scaling of any `p ∈ ℝ`, and global constancy of any locally uniformly continuous conformal
   potential `U` admitting an Onsager–Machlup functional on `hilbertCubeCore`.

## Main declarations
* `Papers.arxiv_2510_10591.HilbertCube`, `Papers.arxiv_2510_10591.hilbertCubeDist`,
  `Papers.arxiv_2510_10591.hilbertCubeGeodesic`, `Papers.arxiv_2510_10591.hilbertCubeMeasure`.
* `Papers.arxiv_2510_10591.hilbertCubeCenter`, `Papers.arxiv_2510_10591.hilbertCubeCore`,
  `Papers.arxiv_2510_10591.dense_hilbertCubeCore`,
  `Papers.arxiv_2510_10591.hilbertCubeMeasure_ball_center`,
  `Papers.arxiv_2510_10591.eventually_hilbertCubeMeasure_ball_eq_of_mem_core`.
* `Papers.arxiv_2510_10591.isOnsagerMachlupOn_hilbertCube`,
  `Papers.arxiv_2510_10591.hasExpSmallBallAt_hilbertCube`,
  `Papers.arxiv_2510_10591.not_hasPowerSmallBallAt_hilbertCube`.
* `Papers.arxiv_2510_10591.coordZeroPotential`,
  `Papers.arxiv_2510_10591.hilbertCube_not_onsagerMachlup_benchmark`,
  `Papers.arxiv_2510_10591.hilbertCube_conformal_rigidity_benchmark`.

## Source correspondence
* Stretched-exponential regime of Theorem 1.3 part (c) (`main.tex`, lines 59–64, 128–146) on
  an infinite-dimensional probability space with dense `Z`: `hasExpSmallBallAt_hilbertCube`,
  `hilbertCube_not_onsagerMachlup_benchmark`.
* Conformal rigidity corollary (Corollary 3.2, `main.tex`, lines 156–158) with dense `Z`:
  `hilbertCube_conformal_rigidity_benchmark`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2510_10591

open Filter Topology MeasureTheory Set
open scoped ENNReal unitInterval

/-! ### The Hilbert cube `[0, 1]^ℕ` and its weighted supremum geodesic metric -/

/-- Countable Hilbert cube `[0, 1]^ℕ`, modeled as sequences in `unitInterval` and equipped with the
product topology, Borel measurable structure, weighted supremum geodesic metric, and infinite
product uniform probability measure. -/
@[expose, nolint defsWithUnderscore]
def HilbertCube : Type := ℕ → I

@[nolint defsWithUnderscore]
instance : TopologicalSpace HilbertCube := Pi.topologicalSpace
instance : CompactSpace HilbertCube := inferInstanceAs (CompactSpace (ℕ → I))
@[nolint defsWithUnderscore]
instance : MeasurableSpace HilbertCube := MeasurableSpace.pi
instance : BorelSpace HilbertCube := inferInstanceAs (BorelSpace (ℕ → I))

/-- Extensionality principle for points of `HilbertCube`. -/
@[ext]
theorem HilbertCube.ext {x y : HilbertCube} (h : ∀ k : ℕ, x k = y k) : x = y := funext h

private lemma abs_sub_unitInterval_le_one (u v : I) : |(u : ℝ) - (v : ℝ)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [u.2.1, v.2.2], by linarith [u.2.2, v.2.1]⟩

private lemma bddAbove_hilbertCubeTerm (x y : HilbertCube) :
    BddAbove (Set.range fun k : ℕ ↦ |(x k : ℝ) - (y k : ℝ)| / ((k : ℝ) + 1)) := by
  refine ⟨1, fun _ ⟨k, hk_eq⟩ ↦ hk_eq ▸ (div_le_one (by positivity)).mpr ?_⟩
  exact (abs_sub_unitInterval_le_one (x k) (y k)).trans (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Weighted supremum distance `⨆ k : ℕ, |x_k - y_k| / (k + 1)` on `HilbertCube`, metrizing the
product topology via coordinatewise affine geodesics. -/
@[nolint defsWithUnderscore]
noncomputable def hilbertCubeDist (x y : HilbertCube) : ℝ :=
  ⨆ k : ℕ, |(x k : ℝ) - (y k : ℝ)| / ((k : ℝ) + 1)

/-- Unfolding formula for `hilbertCubeDist`. -/
theorem hilbertCubeDist_def (x y : HilbertCube) :
    hilbertCubeDist x y = ⨆ k : ℕ, |(x k : ℝ) - (y k : ℝ)| / ((k : ℝ) + 1) := by rfl

private lemma le_hilbertCubeDist (x y : HilbertCube) (k : ℕ) :
    |(x k : ℝ) - (y k : ℝ)| / ((k : ℝ) + 1) ≤ hilbertCubeDist x y :=
  le_ciSup (bddAbove_hilbertCubeTerm x y) k

private lemma hilbertCubeDist_self (x : HilbertCube) : hilbertCubeDist x x = 0 := by
  simp [hilbertCubeDist]

private lemma hilbertCubeDist_comm (x y : HilbertCube) :
    hilbertCubeDist x y = hilbertCubeDist y x := by simp_rw [hilbertCubeDist, abs_sub_comm]

private lemma hilbertCubeDist_triangle (x y z : HilbertCube) :
    hilbertCubeDist x z ≤ hilbertCubeDist x y + hilbertCubeDist y z :=
  ciSup_le fun k ↦ ((div_le_div_of_nonneg_right (abs_sub_le _ (y k : ℝ) _)
    (by positivity)).trans_eq (add_div _ _ _)).trans
    (add_le_add (le_hilbertCubeDist x y k) (le_hilbertCubeDist y z k))

private lemma eq_of_hilbertCubeDist_eq_zero {x y : HilbertCube} (h : hilbertCubeDist x y = 0) :
    x = y := HilbertCube.ext fun k ↦ Subtype.ext <| sub_eq_zero.mp <| abs_nonpos_iff.mp <| by
  have hk : |(x k : ℝ) - (y k : ℝ)| / ((k : ℝ) + 1) ≤ 0 := h ▸ le_hilbertCubeDist x y k
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact ((div_nonpos_iff.mp hk).resolve_left fun hge ↦ absurd hpos (not_lt.mpr hge.2)).1

/-- Finite-coordinate characterization of open balls for `hilbertCubeDist`: for `r > 0`,
`hilbertCubeDist y x < r` holds if and only if `|y_k - x_k| < (k + 1) r` for all
`k ≤ ⌊1 / r⌋₊`. -/
theorem hilbertCubeDist_lt_iff {x y : HilbertCube} {r : ℝ} (hr : 0 < r) :
    hilbertCubeDist y x < r ↔ ∀ k ≤ ⌊1 / r⌋₊, |(y k : ℝ) - (x k : ℝ)| < ((k : ℝ) + 1) * r := by
  refine ⟨fun h k _ ↦ ?_, fun h ↦ ?_⟩
  · have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp
      ((le_hilbertCubeDist y x k).trans_lt h)
    linarith
  · let K := ⌊1 / r⌋₊
    have hs_ne : (Finset.range (K + 1)).Nonempty :=
      Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K)
    let m₁ := (Finset.range (K + 1)).sup' hs_ne fun k ↦ |(y k : ℝ) - (x k : ℝ)| / ((k : ℝ) + 1)
    have hm₁ : m₁ < r := (Finset.sup'_lt_iff hs_ne).mpr fun k hk ↦
      (div_lt_iff₀ (by positivity)).mpr
        (by linarith [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))])
    have hm₂ : 1 / ((K : ℝ) + 1) < r := by
      have hmul : 1 < ((K : ℝ) + 1) * r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (1 / r))
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    refine lt_of_le_of_lt (ciSup_le fun k ↦ ?_) (max_lt hm₁ hm₂)
    by_cases hk : k ≤ K
    · exact (Finset.le_sup' (f := fun j ↦ |(y j : ℝ) - (x j : ℝ)| / ((j : ℝ) + 1))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)
    · have hk_gt : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (le_of_not_ge hk)
      exact ((div_le_div_of_nonneg_right (abs_sub_unitInterval_le_one (y k) (x k))
        (by positivity)).trans (one_div_le_one_div_of_le (by positivity) hk_gt)).trans
        (le_max_right _ _)

private lemma exists_common_ball_finset (J : Finset ℕ) (x : HilbertCube) (u : ℕ → Set I)
    (hu : ∀ k ∈ J, IsOpen (u k) ∧ x k ∈ u k) :
    ∃ δ > 0, ∀ k ∈ J, Metric.ball (x k) δ ⊆ u k := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ hk ↦ absurd hk (Finset.notMem_empty _)⟩
  | @insert j J hj ih =>
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp
      (hu j (Finset.mem_insert_self j J)).1 (x j) (hu j (Finset.mem_insert_self j J)).2
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := ih fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hkJ
    · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁
    · exact (Metric.ball_subset_ball (min_le_right _ _)).trans (hsub₂ k hkJ)

private lemma isOpen_iff_hilbertCubeDist (s : Set HilbertCube) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, hilbertCubeDist x y < ε → y ∈ s := by
  have hpi_open : IsOpen s ↔ ∀ x ∈ (s : Set (ℕ → I)), ∃ J : Finset ℕ, ∃ u : ℕ → Set I,
      (∀ k ∈ J, IsOpen (u k) ∧ x k ∈ u k) ∧ (J : Set ℕ).pi u ⊆ s := isOpen_pi_iff
  rw [hpi_open]
  refine ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩
  · obtain ⟨J, u, hu, hpi⟩ := hs x hx
    obtain ⟨δ, hδ, hball⟩ := exists_common_ball_finset J x u hu
    let M := J.sup id
    have hden : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    refine ⟨δ / ((M : ℝ) + 1), div_pos hδ hden, fun y hy ↦ hpi fun k hk ↦ hball k hk ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    have hk_le : (k : ℝ) + 1 ≤ (M : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Finset.le_sup (f := id) hk)
    have hmul : |(x k : ℝ) - (y k : ℝ)| < (δ / ((M : ℝ) + 1)) * ((k : ℝ) + 1) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp
        ((le_hilbertCubeDist x y k).trans_lt hy)
    exact hmul.trans_le ((mul_le_mul_of_nonneg_left hk_le (div_nonneg hδ.le hden.le)).trans_eq
      (div_mul_cancel₀ δ hden.ne'))
  · obtain ⟨ε, hε, hsub⟩ := hs x hx
    refine ⟨Finset.range (⌊1 / ε⌋₊ + 1), fun k ↦ Metric.ball (x k) (((k : ℝ) + 1) * ε),
      fun k _ ↦ ⟨Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩,
      fun (y : HilbertCube) hy ↦ hsub y ?_⟩
    rw [hilbertCubeDist_comm, hilbertCubeDist_lt_iff hε]
    intro k hk
    have hmem := hy k (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hmem

@[nolint defsWithUnderscore]
noncomputable instance : MetricSpace HilbertCube :=
  MetricSpace.ofDistTopology hilbertCubeDist (by exact hilbertCubeDist_self)
    (by exact hilbertCubeDist_comm) (by exact hilbertCubeDist_triangle)
    (by exact isOpen_iff_hilbertCubeDist) (by exact fun _ _ ↦ eq_of_hilbertCubeDist_eq_zero)

/-- The metric distance on `HilbertCube` coincides definitionally with `hilbertCubeDist`. -/
@[simp, grind =]
theorem HilbertCube.dist_eq (x y : HilbertCube) : dist x y = hilbertCubeDist x y := by rfl

/-- Coordinatewise affine curve joining `x` to `y` in `HilbertCube` (clamped outside `[0, 1]` via
`Set.projIcc`). -/
@[nolint defsWithUnderscore]
noncomputable def hilbertCubeGeodesic (x y : HilbertCube) (t : ℝ) : HilbertCube :=
  let s : I := projIcc 0 1 zero_le_one t
  fun k ↦ ⟨(1 - (s : ℝ)) * (x k : ℝ) + (s : ℝ) * (y k : ℝ),
    ⟨by nlinarith [s.2.1, s.2.2, (x k).2.1, (y k).2.1],
      by nlinarith [s.2.1, s.2.2, (x k).2.2, (y k).2.2]⟩⟩

/-- Evaluation formula for `hilbertCubeGeodesic` at parameter `t ∈ [0, 1]`. -/
@[simp, grind =]
theorem hilbertCubeGeodesic_apply_of_mem {x y : HilbertCube} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (k : ℕ) :
    (hilbertCubeGeodesic x y t k : ℝ) = (1 - t) * (x k : ℝ) + t * (y k : ℝ) := by
  simp [hilbertCubeGeodesic, projIcc_of_mem zero_le_one ht]

/-- For any `x, y : HilbertCube`, `hilbertCubeGeodesic x y` is a unit-speed geodesic segment from
`x` to `y`. -/
theorem isGeodesicSegment_hilbertCubeGeodesic (x y : HilbertCube) :
    TauCeti.IsGeodesicSegment (hilbertCubeGeodesic x y) x y where
  source := by ext k; rw [hilbertCubeGeodesic_apply_of_mem (left_mem_Icc.mpr zero_le_one)]; ring
  target := by ext k; rw [hilbertCubeGeodesic_apply_of_mem (right_mem_Icc.mpr zero_le_one)]; ring
  dist_eq s hs t ht := by
    rw [HilbertCube.dist_eq, HilbertCube.dist_eq, hilbertCubeDist, hilbertCubeDist,
      Real.mul_iSup_of_nonneg (abs_nonneg (s - t))]
    congr 1; ext k
    rw [hilbertCubeGeodesic_apply_of_mem hs, hilbertCubeGeodesic_apply_of_mem ht]
    have hdiff : ((1 - s) * (x k : ℝ) + s * (y k : ℝ)) -
        ((1 - t) * (x k : ℝ) + t * (y k : ℝ)) = (t - s) * ((x k : ℝ) - (y k : ℝ)) := by ring
    rw [hdiff, abs_mul, abs_sub_comm t s, mul_div_assoc]

instance : TauCeti.IsGeodesicSpace HilbertCube where
  exists_isGeodesicSegment x y :=
    ⟨hilbertCubeGeodesic x y, isGeodesicSegment_hilbertCubeGeodesic x y⟩

/-! ### Infinite product uniform probability measure and dense core -/

/-- Infinite product uniform probability measure on `HilbertCube`, constructed via
`MeasureTheory.Measure.infinitePi` of the canonical Lebesgue probability measure on
`unitInterval`. -/
@[nolint defsWithUnderscore]
noncomputable def hilbertCubeMeasure : MeasureTheory.Measure HilbertCube :=
  MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure I)

/-- Unfolding formula for `hilbertCubeMeasure`. -/
theorem hilbertCubeMeasure_def :
    hilbertCubeMeasure = MeasureTheory.Measure.infinitePi
      fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure I) := by rfl

instance : IsProbabilityMeasure hilbertCubeMeasure := by
  change IsProbabilityMeasure
    (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure I))
  infer_instance

private lemma hilbertCubeMeasure_pi (s : Finset ℕ) (t : ℕ → Set I)
    (ht : ∀ k ∈ s, MeasurableSet (t k)) :
    hilbertCubeMeasure ((s : Set ℕ).pi t) =
      ∏ k ∈ s, (MeasureTheory.volume : MeasureTheory.Measure I) (t k) :=
  Measure.infinitePi_pi (fun _ : ℕ ↦ (MeasureTheory.volume : MeasureTheory.Measure I)) ht

private noncomputable def hilbertCubeHalf : I := ⟨1 / 2, by norm_num⟩

private lemma coe_hilbertCubeHalf : (hilbertCubeHalf : ℝ) = 1 / 2 := rfl

/-- Constant midpoint sequence `(1 / 2, 1 / 2, …)` in `HilbertCube`. -/
@[nolint defsWithUnderscore]
noncomputable def hilbertCubeCenter : HilbertCube := fun _ ↦ ⟨1 / 2, by norm_num⟩

/-- Unfolding formula for `hilbertCubeCenter`. -/
theorem hilbertCubeCenter_def :
    hilbertCubeCenter = fun _ : ℕ ↦ (⟨1 / 2, by norm_num⟩ : I) := by rfl

/-- Coordinate evaluation of `hilbertCubeCenter`. -/
@[simp, grind =]
theorem hilbertCubeCenter_apply (k : ℕ) : hilbertCubeCenter k = ⟨1 / 2, by norm_num⟩ := by rfl

/-- Dense interior core of `HilbertCube`: sequences taking values strictly inside `(0, 1)` at every
coordinate and eventually equal to `1 / 2`. -/
@[nolint defsWithUnderscore]
def hilbertCubeCore : Set HilbertCube :=
  {z : HilbertCube | (∀ k : ℕ, 0 < (z k : ℝ) ∧ (z k : ℝ) < 1) ∧
    ∃ N : ℕ, ∀ k ≥ N, z k = ⟨1 / 2, by norm_num⟩}

/-- Membership characterization for `hilbertCubeCore`. -/
@[simp, grind =]
theorem mem_hilbertCubeCore_iff {z : HilbertCube} :
    z ∈ hilbertCubeCore ↔ (∀ k : ℕ, 0 < (z k : ℝ) ∧ (z k : ℝ) < 1) ∧
      ∃ N : ℕ, ∀ k ≥ N, z k = ⟨1 / 2, by norm_num⟩ := Iff.rfl

/-- `hilbertCubeCenter` belongs to `hilbertCubeCore`. -/
theorem hilbertCubeCenter_mem_core : hilbertCubeCenter ∈ hilbertCubeCore :=
  ⟨fun _ ↦ by norm_num [hilbertCubeCenter], 0, fun _ _ ↦ rfl⟩

/-- `hilbertCubeCore` is dense in `HilbertCube`. -/
theorem dense_hilbertCubeCore : Dense hilbertCubeCore := by
  rw [Metric.dense_iff]; intro x ε hε
  let N := ⌊1 / ε⌋₊ + 1
  let δ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_lt_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let clamp : I → I := fun u ↦ ⟨max δ (min (1 - δ) (u : ℝ)),
    ⟨le_trans hδ_pos.le (le_max_left _ _),
      max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩⟩
  let z : HilbertCube := fun k ↦ if k < N then clamp (x k) else hilbertCubeHalf
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_ball, HilbertCube.dist_eq]
    have hN_lt : 1 / ((N : ℝ) + 1) < ε := by
      have hN_gt : 1 / ε < (N : ℝ) + 1 := (Nat.lt_floor_add_one (1 / ε)).trans_le
        (by dsimp [N]; push_cast; linarith)
      have hmul : 1 < ((N : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hN_gt
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    refine lt_of_le_of_lt (ciSup_le fun k ↦ ?_) (max_lt hδ_lt_eps hN_lt)
    dsimp [z]; split_ifs with hk
    · have hu0 : 0 ≤ (x k : ℝ) := (x k).2.1
      have hu1 : (x k : ℝ) ≤ 1 := (x k).2.2
      have hlo : (x k : ℝ) - δ ≤ (clamp (x k) : ℝ) :=
        le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _)
      have hhi : (clamp (x k) : ℝ) ≤ (x k : ℝ) + δ :=
        max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))
      have habs : |(clamp (x k) : ℝ) - (x k : ℝ)| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact ((div_le_div₀ hδ_pos.le habs zero_lt_one hk1).trans_eq (div_one δ)).trans
        (le_max_left _ _)
    · have hkN : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (le_of_not_gt hk)
      exact ((div_le_div_of_nonneg_right (abs_sub_unitInterval_le_one _ _) (by positivity)).trans
        (one_div_le_one_div_of_le (by positivity) hkN)).trans (le_max_right _ _)
  · rw [mem_hilbertCubeCore_iff]
    refine ⟨fun k ↦ ?_, N, fun k hk ↦ by dsimp [z]; simp [not_lt.mpr hk, hilbertCubeHalf]⟩
    dsimp [z]; split_ifs with hk
    · exact ⟨lt_of_lt_of_le hδ_pos (le_max_left _ _),
        lt_of_le_of_lt (max_le (by linarith) (min_le_left _ _)) (by linarith)⟩
    · norm_num [hilbertCubeHalf]

/-! ### Exact small-ball measure formula and baseline Onsager–Machlup functional -/

private lemma unitInterval_volume_ball_eq {c : I} {ρ : ℝ}
    (hlo : 0 ≤ (c : ℝ) - ρ) (hhi : (c : ℝ) + ρ ≤ 1) :
    (MeasureTheory.volume : MeasureTheory.Measure I) {u : I | |(u : ℝ) - (c : ℝ)| < ρ} =
      ENNReal.ofReal (2 * ρ) := by
  rw [unitInterval.volume_apply]
  have himg : Subtype.val '' {u : I | |(u : ℝ) - (c : ℝ)| < ρ} =
      Set.Ioo ((c : ℝ) - ρ) ((c : ℝ) + ρ) := by
    ext t; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ioo]
    refine ⟨?_, fun ht ↦ ⟨⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩,
      abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩⟩
    rintro ⟨u, hu, rfl⟩; obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp hu; exact ⟨by linarith, by linarith⟩
  rw [himg, Real.volume_Ioo]; congr 1; ring

private lemma exists_interior_margin (z : HilbertCube)
    (hz : ∀ k : ℕ, 0 < (z k : ℝ) ∧ (z k : ℝ) < 1) :
    ∀ N : ℕ, ∃ δ > 0, ∀ k < N, δ ≤ (z k : ℝ) ∧ (z k : ℝ) ≤ 1 - δ
  | 0 => ⟨1 / 2, by norm_num, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | N + 1 => by
    obtain ⟨δ, hδ, hIH⟩ := exists_interior_margin z hz N
    let δ' := min δ (min (z N : ℝ) (1 - (z N : ℝ)))
    have hδ' : 0 < δ' := lt_min hδ (lt_min (hz N).1 (by linarith [(hz N).2]))
    have hle1 : δ' ≤ δ := min_le_left _ _
    have hle2 : δ' ≤ min (z N : ℝ) (1 - (z N : ℝ)) := min_le_right _ _
    refine ⟨δ', hδ', fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkN | rfl
    · obtain ⟨h1, h2⟩ := hIH k hkN; exact ⟨hle1.trans h1, by linarith⟩
    · have ha : min (z k : ℝ) (1 - (z k : ℝ)) ≤ (z k : ℝ) := min_le_left _ _
      have hb : min (z k : ℝ) (1 - (z k : ℝ)) ≤ 1 - (z k : ℝ) := min_le_right _ _
      exact ⟨hle2.trans ha, by linarith⟩

private lemma hilbertCube_ball_eq_cylinder {z : HilbertCube} {N : ℕ}
    (hz_tail : ∀ k ≥ N, z k = ⟨1 / 2, by norm_num⟩) {r : ℝ} (hr : 0 < r)
    (hNM : N ≤ ⌊1 / (2 * r)⌋₊) :
    Metric.ball z r = Set.pi (Finset.range ⌊1 / (2 * r)⌋₊)
      (fun k ↦ {u : I | |(u : ℝ) - (z k : ℝ)| < ((k : ℝ) + 1) * r}) := by
  let M := ⌊1 / (2 * r)⌋₊
  ext y; rw [Metric.mem_ball, HilbertCube.dist_eq]
  refine ⟨fun hy k hk ↦ ?_, fun hy ↦ ?_⟩
  · have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp
      ((le_hilbertCubeDist y z k).trans_lt hy)
    change |(y k : ℝ) - (z k : ℝ)| < ((k : ℝ) + 1) * r; linarith
  · have htail_lt : 1 / (2 * ((M : ℝ) + 1)) < r := by
      have hmul : 1 < ((M : ℝ) + 1) * (2 * r) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mp (Nat.lt_floor_add_one (1 / (2 * r)))
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have htail_le : ∀ k ≥ M,
        |(y k : ℝ) - (z k : ℝ)| / ((k : ℝ) + 1) ≤ 1 / (2 * ((M : ℝ) + 1)) := fun k hkM_nat ↦ by
      rw [hz_tail k (hNM.trans hkM_nat)]
      have hy_half : |(y k : ℝ) - 1 / 2| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [(y k).2.1], by linarith [(y k).2.2]⟩
      have hkM : (M : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkM_nat
      exact ((div_le_div_of_nonneg_right hy_half (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hkM)).trans_eq (by field_simp)
    rcases eq_or_ne M 0 with hM0 | hM_ne
    · exact lt_of_le_of_lt (ciSup_le fun k ↦ htail_le k (by omega)) htail_lt
    · have hs_ne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr hM_ne
      let m₁ := (Finset.range M).sup' hs_ne fun k ↦ |(y k : ℝ) - (z k : ℝ)| / ((k : ℝ) + 1)
      have hm₁ : m₁ < r := (Finset.sup'_lt_iff hs_ne).mpr fun k hk ↦ by
        have hyk : |(y k : ℝ) - (z k : ℝ)| < ((k : ℝ) + 1) * r := hy k (Finset.mem_coe.mpr hk)
        exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
      refine lt_of_le_of_lt (ciSup_le fun k ↦ ?_) (max_lt hm₁ htail_lt)
      by_cases hk : k < M
      · exact (Finset.le_sup' (f := fun j ↦ |(y j : ℝ) - (z j : ℝ)| / ((j : ℝ) + 1))
          (Finset.mem_range.mpr hk)).trans (le_max_left _ _)
      · exact (htail_le k (not_lt.mp hk)).trans (le_max_right _ _)

private lemma hilbertCubeMeasure_ball_eq_of_bounds {z : HilbertCube} {N : ℕ} {r : ℝ}
    (hr : 0 < r) (hNM : N ≤ ⌊1 / (2 * r)⌋₊) (hz_tail : ∀ k ≥ N, z k = ⟨1 / 2, by norm_num⟩)
    (hz_init : ∀ k < N,
      0 ≤ (z k : ℝ) - ((k : ℝ) + 1) * r ∧ (z k : ℝ) + ((k : ℝ) + 1) * r ≤ 1) :
    hilbertCubeMeasure (Metric.ball z r) =
      ENNReal.ofReal (∏ k ∈ Finset.range ⌊1 / (2 * r)⌋₊, (2 * ((k : ℝ) + 1) * r)) := by
  let M := ⌊1 / (2 * r)⌋₊
  rw [hilbertCube_ball_eq_cylinder hz_tail hr hNM, hilbertCubeMeasure_pi]
  · rw [ENNReal.ofReal_prod_of_nonneg fun k _ ↦ by positivity]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    by_cases hkN : k < N
    · obtain ⟨hlo, hhi⟩ := hz_init k hkN
      rw [unitInterval_volume_ball_eq hlo hhi]; congr 1; ring
    · have hk_le : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk : k + 1 ≤ M)
      have hrad_le : ((k : ℝ) + 1) * r ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right (hk_le.trans (Nat.floor_le (by positivity))) hr.le).trans_eq
          (by field_simp)
      rw [hz_tail k (not_lt.mp hkN), unitInterval_volume_ball_eq (by norm_num; linarith)
        (by norm_num; linarith)]
      congr 1; ring
  · intro k _
    have heq : {u : I | |(u : ℝ) - (z k : ℝ)| < ((k : ℝ) + 1) * r} =
        Metric.ball (z k) (((k : ℝ) + 1) * r) := by
      ext u; simp [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    rw [heq]; exact Metric.isOpen_ball.measurableSet

/-- **Exact ball-measure formula at `hilbertCubeCenter`.** For every `r > 0`, the open ball of
radius `r` around `hilbertCubeCenter` has measure
`∏ k ∈ Finset.range ⌊1 / (2 * r)⌋₊, (2 * (k + 1) * r)`. -/
theorem hilbertCubeMeasure_ball_center {r : ℝ} (hr : 0 < r) :
    hilbertCubeMeasure (Metric.ball hilbertCubeCenter r) =
      ENNReal.ofReal (∏ k ∈ Finset.range ⌊1 / (2 * r)⌋₊, (2 * ((k : ℝ) + 1) * r)) :=
  hilbertCubeMeasure_ball_eq_of_bounds hr (Nat.zero_le _) (fun _ _ ↦ hilbertCubeCenter_apply _)
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k))

/-- **Eventual small-ball measure formula across `hilbertCubeCore`.** For every
`z ∈ hilbertCubeCore`, sufficiently small metric balls `Metric.ball z r` have the exact
`z`-independent measure `∏ k ∈ Finset.range ⌊1 / (2 * r)⌋₊, (2 * (k + 1) * r)`. -/
theorem eventually_hilbertCubeMeasure_ball_eq_of_mem_core {z : HilbertCube}
    (hz : z ∈ hilbertCubeCore) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), hilbertCubeMeasure (Metric.ball z r) =
      ENNReal.ofReal (∏ k ∈ Finset.range ⌊1 / (2 * r)⌋₊, (2 * ((k : ℝ) + 1) * r)) := by
  obtain ⟨hz_int, N, hz_tail⟩ := mem_hilbertCubeCore_iff.mp hz
  obtain ⟨δ, hδ, hmargin⟩ := exists_interior_margin z hz_int N
  have hR : 0 < min δ (1 / 2) / ((N : ℝ) + 1) := div_pos (lt_min hδ (by norm_num)) (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r
    (hr : 0 < r) (hrR : r < _)
  have hNr_lt : ((N : ℝ) + 1) * r < min δ (1 / 2) := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mp hrR; linarith
  have hN_le_floor : N ≤ ⌊1 / (2 * r)⌋₊ := Nat.le_floor <| (le_div_iff₀ (by positivity)).mpr <| by
    have := hNr_lt.trans_le (min_le_right _ _); linarith
  refine hilbertCubeMeasure_ball_eq_of_bounds hr hN_le_floor hz_tail fun k hkN ↦ ?_
  obtain ⟨hlo_z, hhi_z⟩ := hmargin k hkN
  have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkN.le
  have hkr_lt :=
    (mul_le_mul_of_nonneg_right hk_le hr.le).trans_lt (hNr_lt.trans_le (min_le_left _ _))
  exact ⟨by linarith, by linarith⟩

/-- **Baseline Onsager–Machlup functional `0` on `hilbertCubeCore`.** Because small-ball measures
eventually agree across all points of `hilbertCubeCore`, the identically zero function `0` is an
Onsager–Machlup functional of `(HilbertCube, hilbertCubeMeasure)` on `hilbertCubeCore`. -/
theorem isOnsagerMachlupOn_hilbertCube :
    IsOnsagerMachlupOn hilbertCubeMeasure hilbertCubeCore 0 := by
  rw [isOnsagerMachlupOn_def]; intro x hx y hy
  simp only [Pi.zero_apply, sub_self, Real.exp_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_hilbertCubeMeasure_ball_eq_of_mem_core hx,
    eventually_hilbertCubeMeasure_ball_eq_of_mem_core hy] with r (hr : 0 < r) hxr hyr
  have hprod_pos : 0 < ∏ k ∈ Finset.range ⌊1 / (2 * r)⌋₊, (2 * ((k : ℝ) + 1) * r) :=
    Finset.prod_pos fun k _ ↦ by positivity
  simp only [Measure.real, hxr, hyr, ENNReal.toReal_ofReal hprod_pos.le]
  exact (div_self hprod_pos.ne').symm

/-! ### Stretched-exponential small-ball asymptotics (`α = 1`, `C = 1 / 2`) -/

private lemma stirling_step_bounds {j : ℕ} (hj : 1 ≤ j) :
    Real.log (j : ℝ) ≤ (((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) - ((j : ℝ) + 1)) -
      ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ)) ∧
    (((j : ℝ) + 1) * Real.log ((j : ℝ) + 1) - ((j : ℝ) + 1)) -
      ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ)) ≤ Real.log ((j : ℝ) + 1) := by
  have hj1_le : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  refine ⟨?_, ?_⟩
  · have hlog_le := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
    rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog_le
    have h1 : (j : ℝ) / ((j : ℝ) + 1) - 1 = -(1 / ((j : ℝ) + 1)) := by field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      1 / ((j : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) hj1_pos.le
    have hc : ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1)) = 1 := by field_simp
    linarith
  · have hlog_le := Real.log_le_sub_one_of_pos (div_pos hj1_pos hj_pos)
    rw [Real.log_div hj1_pos.ne' hj_pos.ne'] at hlog_le
    have h1 : (((j : ℝ) + 1) / (j : ℝ) - 1) = 1 / (j : ℝ) := by field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left (h1 ▸ hlog_le) hj_pos.le
    have hc : (j : ℝ) * (1 / (j : ℝ)) = 1 := by field_simp
    linarith

private lemma sum_log_succ_bounds {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 ≤ (∑ k ∈ Finset.range M, Real.log ((k : ℝ) + 1)) ∧
    (∑ k ∈ Finset.range M, Real.log ((k : ℝ) + 1)) ≤
      (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 + Real.log (M : ℝ) := by
  refine Nat.le_induction (by simp) (fun j hj ih ↦ ?_) M hM
  obtain ⟨hstep_lo, hstep_hi⟩ := stirling_step_bounds hj
  rw [Finset.sum_range_succ]; push_cast; exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.sq_sqrt hx.le, Real.log_pow]; norm_num
  linarith

private lemma hilbertCube_smallBall_log_sandwich {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) :
    -(1 / 2 : ℝ) ≤ r * Real.log (hilbertCubeMeasure.real (Metric.ball hilbertCubeCenter r)) ∧
      r * Real.log (hilbertCubeMeasure.real (Metric.ball hilbertCubeCenter r)) ≤
        -(1 / 2 : ℝ) + 2 * r + Real.sqrt (2 * r) := by
  let M := ⌊1 / (2 * r)⌋₊
  have hM_ge_two : 2 ≤ M :=
    Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by push_cast; linarith))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hprod_pos : 0 < ∏ k ∈ Finset.range M, (2 * ((k : ℝ) + 1) * r) :=
    Finset.prod_pos fun k _ ↦ by positivity
  have hreal : hilbertCubeMeasure.real (Metric.ball hilbertCubeCenter r) =
      ∏ k ∈ Finset.range M, (2 * ((k : ℝ) + 1) * r) := by
    rw [Measure.real, hilbertCubeMeasure_ball_center hr, ENNReal.toReal_ofReal hprod_pos.le]
  have hlog_eq : Real.log (hilbertCubeMeasure.real (Metric.ball hilbertCubeCenter r)) =
      (M : ℝ) * Real.log (2 * r) + ∑ k ∈ Finset.range M, Real.log ((k : ℝ) + 1) := by
    rw [hreal, Real.log_prod fun (k : ℕ) _ ↦ (by positivity : 2 * ((k : ℝ) + 1) * r ≠ 0)]
    have hterm : ∀ k ∈ Finset.range M, Real.log (2 * ((k : ℝ) + 1) * r) =
        Real.log (2 * r) + Real.log ((k : ℝ) + 1) := fun k _ ↦ by
      rw [show 2 * ((k : ℝ) + 1) * r = (2 * r) * ((k : ℝ) + 1) by ring,
        Real.log_mul (by positivity) (by positivity)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  obtain ⟨hsum_lo, hsum_hi⟩ := sum_log_succ_bounds (by omega : 1 ≤ M)
  have hM_le : (M : ℝ) ≤ 1 / (2 * r) := Nat.floor_le (by positivity)
  have hM_gt : 1 / (2 * r) < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / (2 * r))
  have hcomb : (M : ℝ) * Real.log (2 * r) + (M : ℝ) * Real.log (M : ℝ) =
      (M : ℝ) * Real.log (2 * r * (M : ℝ)) := by
    rw [Real.log_mul (by positivity) hM_pos.ne']; ring
  refine ⟨?_, ?_⟩
  · have h2rM_pos : 0 < 2 * r * (M : ℝ) := by positivity
    have hinv_le : (2 * r * (M : ℝ))⁻¹ ≤ ((M : ℝ) + 1) / (M : ℝ) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mp hM_gt
      rw [← one_div, div_le_div_iff₀ h2rM_pos hM_pos]; nlinarith
    have hlog_inv : Real.log ((2 * r * (M : ℝ))⁻¹) ≤ 1 / (M : ℝ) := by
      have hstep := Real.log_le_sub_one_of_pos (inv_pos.mpr h2rM_pos)
      have hsimpl : ((M : ℝ) + 1) / (M : ℝ) - 1 = 1 / (M : ℝ) := by field_simp; ring
      linarith
    rw [Real.log_inv] at hlog_inv
    have hmul := mul_le_mul_of_nonneg_left hlog_inv hM_pos.le
    have hcancel : (M : ℝ) * (1 / (M : ℝ)) = 1 := by field_simp
    have hL_ge : -(M : ℝ) ≤
        Real.log (hilbertCubeMeasure.real (Metric.ball hilbertCubeCenter r)) := by linarith
    exact ((show -(1 / 2 : ℝ) = r * (-(1 / (2 * r))) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left (neg_le_neg hM_le) hr.le)).trans
      (mul_le_mul_of_nonneg_left hL_ge hr.le)
  · have h2rM_le_one : 2 * r * (M : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hM_le (by positivity : (0 : ℝ) ≤ 2 * r)
      have hc : 2 * r * (1 / (2 * r)) = 1 := by field_simp
      linarith
    have hlog_2rM_nonpos : (M : ℝ) * Real.log (2 * r * (M : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hM_pos.le (Real.log_nonpos (by positivity) h2rM_le_one)
    have hL_le : Real.log (hilbertCubeMeasure.real (Metric.ball hilbertCubeCenter r)) ≤
        -(M : ℝ) + 1 + Real.log (M : ℝ) := by linarith
    have hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.sqrt (1 / (2 * r)) :=
      (log_le_two_mul_sqrt hM_pos).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM_le) (by norm_num))
    have hsqrt_id : r * (2 * Real.sqrt (1 / (2 * r))) = Real.sqrt (2 * r) := by
      rw [show r * (2 * Real.sqrt (1 / (2 * r))) =
        Real.sqrt ((2 * r) ^ 2) * Real.sqrt (1 / (2 * r)) by
          rw [Real.sqrt_sq (by positivity)]; ring, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp
    have hneg : -(M : ℝ) + 1 ≤ -(1 / (2 * r)) + 2 := by linarith
    have hlin_part : r * (-(M : ℝ) + 1) ≤ -(1 / 2 : ℝ) + 2 * r :=
      (mul_le_mul_of_nonneg_left hneg hr.le).trans_eq (by field_simp)
    calc
      r * Real.log (hilbertCubeMeasure.real (Metric.ball hilbertCubeCenter r))
        ≤ r * (-(M : ℝ) + 1) + r * Real.log (M : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hL_le hr.le]
      _ ≤ (-(1 / 2 : ℝ) + 2 * r) + r * (2 * Real.sqrt (1 / (2 * r))) :=
            add_le_add hlin_part (mul_le_mul_of_nonneg_left hlogM_le hr.le)
      _ = -(1 / 2 : ℝ) + 2 * r + Real.sqrt (2 * r) := by rw [hsqrt_id]

/-- **Stretched-exponential small-ball asymptotics on the Hilbert cube (`α = 1`, `C = 1 / 2`).**
As `r → 0⁺`, `r * log (hilbertCubeMeasure.real (Metric.ball hilbertCubeCenter r)) → -1 / 2`. -/
theorem hasExpSmallBallAt_hilbertCube :
    HasExpSmallBallAt hilbertCubeMeasure hilbertCubeCenter 1 (1 / 2) := by
  rw [hasExpSmallBallAt_def]
  have hupper_lim : Filter.Tendsto (fun r : ℝ ↦ -(1 / 2 : ℝ) + 2 * r + Real.sqrt (2 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / 2 : ℝ))) := by
    have hcont : Continuous (fun r : ℝ ↦ -(1 / 2 : ℝ) + 2 * r + Real.sqrt (2 * r)) := by fun_prop
    have h0 : -(1 / 2 : ℝ) + 2 * 0 + Real.sqrt (2 * 0) = -(1 / 2 : ℝ) := by simp
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at hlim
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), -(1 / 2 : ℝ) ≤ r ^ (1 : ℝ) *
      Real.log (hilbertCubeMeasure.real (Metric.ball hilbertCubeCenter r)) ∧
    r ^ (1 : ℝ) * Real.log (hilbertCubeMeasure.real (Metric.ball hilbertCubeCenter r)) ≤
      -(1 / 2 : ℝ) + 2 * r + Real.sqrt (2 * r) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with r (hr : 0 < r) hr4
    rw [Real.rpow_one]; exact hilbertCube_smallBall_log_sandwich hr hr4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-! ### Concrete conformal divergence and rigidity benchmarks on `HilbertCube` -/

/-- Coordinate-zero potential `x ↦ x_0` on `HilbertCube`. -/
@[nolint defsWithUnderscore]
def coordZeroPotential (x : HilbertCube) : ℝ := (x 0 : ℝ)

/-- Unfolding formula for `coordZeroPotential`. -/
theorem coordZeroPotential_def (x : HilbertCube) : coordZeroPotential x = (x 0 : ℝ) := by rfl

/-- Evaluation simp lemma for `coordZeroPotential`. -/
@[simp, grind =]
theorem coordZeroPotential_apply (x : HilbertCube) : coordZeroPotential x = (x 0 : ℝ) := by rfl

/-- `coordZeroPotential` is `1`-Lipschitz with respect to `hilbertCubeDist`. -/
theorem lipschitzWith_coordZeroPotential : LipschitzWith 1 coordZeroPotential :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, HilbertCube.dist_eq, coordZeroPotential_apply,
      coordZeroPotential_apply]
    simpa using le_hilbertCubeDist x y 0

/-- Continuity of `coordZeroPotential` on `HilbertCube`. -/
theorem continuous_coordZeroPotential : Continuous coordZeroPotential :=
  lipschitzWith_coordZeroPotential.continuous

/-- Local uniform continuity of `coordZeroPotential` on `HilbertCube`. -/
theorem isLocallyUniformContinuous_coordZeroPotential :
    IsLocallyUniformContinuous coordZeroPotential :=
  .of_uniformContinuous lipschitzWith_coordZeroPotential.uniformContinuous

/-- `coordZeroPotential` is nonconstant on `HilbertCube` (and on `hilbertCubeCore`). -/
theorem exists_ne_coordZeroPotential :
    ∃ x₁ x₂ : HilbertCube, coordZeroPotential x₁ ≠ coordZeroPotential x₂ := by
  let z₁ : HilbertCube := fun k ↦ if k = 0 then ⟨1 / 4, by norm_num⟩ else hilbertCubeHalf
  refine ⟨hilbertCubeCenter, z₁, ?_⟩
  have h0 : coordZeroPotential hilbertCubeCenter = 1 / 2 := by simp
  have h1 : coordZeroPotential z₁ = 1 / 4 := by
    change ((if (0 : ℕ) = 0 then (⟨1 / 4, by norm_num⟩ : I) else hilbertCubeHalf : I) : ℝ) = 1 / 4
    simp
  linarith

/-- **Infinite-dimensional conformal divergence and non-existence benchmark on `HilbertCube`.**
Under the conformally rescaled metric `e^{-coordZeroPotential} d₀` on `HilbertCube`, conformal
small-ball measure ratios diverge to `0` or `Filter.atTop` from every point of the dense subset
`hilbertCubeCore`, and `(HilbertCube, e^{-coordZeroPotential} d₀, hilbertCubeMeasure)` admits no
Onsager–Machlup functional on `hilbertCubeCore`. -/
theorem hilbertCube_not_onsagerMachlup_benchmark :
    (∀ x ∈ hilbertCubeCore, ∃ y ∈ hilbertCubeCore,
      Filter.Tendsto (fun r ↦ hilbertCubeMeasure.real (conformalBall coordZeroPotential x r) /
        hilbertCubeMeasure.real (conformalBall coordZeroPotential y r)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∨
      Filter.Tendsto (fun r ↦ hilbertCubeMeasure.real (conformalBall coordZeroPotential x r) /
        hilbertCubeMeasure.real (conformalBall coordZeroPotential y r)) (𝓝[>] (0 : ℝ))
        Filter.atTop) ∧
    ¬ ∃ OM : HilbertCube → ℝ, IsOnsagerMachlupWith
      (conformalMetricSpace isLocallyUniformContinuous_coordZeroPotential.continuous)
      hilbertCubeMeasure hilbertCubeCore OM := by
  have hV₀ : IsLocallyUniformContinuous (0 : HilbertCube → ℝ) := isLocallyUniformContinuous_const
  have h := conformal_not_onsagerMachlup_of_expSmallBall_of_dense
    isOnsagerMachlupOn_hilbertCube isLocallyUniformContinuous_coordZeroPotential hV₀
    hilbertCubeCenter_mem_core (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
    hasExpSmallBallAt_hilbertCube dense_hilbertCubeCore exists_ne_coordZeroPotential
  simpa only [reweightMeasure_zero] using h

/-- `hilbertCubeMeasure` cannot satisfy polynomial small-ball scaling `HasPowerSmallBallAt` of any
real exponent `p ∈ ℝ` at `hilbertCubeCenter`. -/
theorem not_hasPowerSmallBallAt_hilbertCube (p : ℝ) :
    ¬ HasPowerSmallBallAt hilbertCubeMeasure hilbertCubeCenter p := fun hpow ↦ by
  have hV₀ : IsLocallyUniformContinuous (0 : HilbertCube → ℝ) := isLocallyUniformContinuous_const
  have hOM := isOnsagerMachlupWith_conformal_of_powerSmallBall
    isOnsagerMachlupOn_hilbertCube isLocallyUniformContinuous_coordZeroPotential hV₀
    hilbertCubeCenter_mem_core hpow
  rw [reweightMeasure_zero] at hOM
  exact hilbertCube_not_onsagerMachlup_benchmark.2 ⟨_, hOM⟩

/-- **Infinite-dimensional conformal rigidity benchmark on `HilbertCube`.** For any locally
uniformly continuous conformal potential `U : HilbertCube → ℝ`, if
`(HilbertCube, e^{-U} d₀, hilbertCubeMeasure)` admits an Onsager–Machlup functional `OM` on the
dense subset `hilbertCubeCore`, then `U` is globally constant on `HilbertCube`, `0` remains an
Onsager–Machlup functional on `hilbertCubeCore`, and `OM` is constant across `hilbertCubeCore`. -/
theorem hilbertCube_conformal_rigidity_benchmark
    {U OM : HilbertCube → ℝ} (hU : IsLocallyUniformContinuous U)
    (hOM : IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
      hilbertCubeMeasure hilbertCubeCore OM) :
    (∀ x y : HilbertCube, U x = U y) ∧
    IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
      hilbertCubeMeasure hilbertCubeCore 0 ∧
    ∃ c : ℝ, ∀ z ∈ hilbertCubeCore, OM z = c := by
  obtain ⟨hU_const, hOM₀, c, hc⟩ := conformal_onsagerMachlup_eq_of_expSmallBall_of_dense
    isOnsagerMachlupOn_hilbertCube hilbertCubeCenter_mem_core
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one hasExpSmallBallAt_hilbertCube
    dense_hilbertCubeCore hU hOM
  exact ⟨hU_const, hOM₀, c, fun z hz ↦ by simpa using hc z hz⟩

end Papers.arxiv_2510_10591
end
