module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_20288.Defs

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit Cube Measure and Nearest-Neighbor Smoothed Lower Bound (`arXiv:2510.20288`, Section 5.2)

Defines the `d`-dimensional unit cube `unitCube d ⊆ EuclideanSpace ℝ (Fin d)` and its canonical
Lebesgue uniform probability measure `uniformCubeMeasure d := volume.restrict (unitCube d)`,
proves ball and interval volume bounds, and establishes **Lemma `lemma:near-neigh-dist`**
(`near_neigh_dist_lb`, Lemma 15 in Yang et al. 2024) together with the resulting lower bound on
the expected offline optimal matching cost (`opt_lb_smooth_near_neigh`, covering all `d ≥ 2` in
**Lemma `lem:lb-smooth`**).

## Main definitions

* `Papers.arxiv_2510_20288.unitCube`: the `d`-dimensional unit hypercube `[0, 1]^d`.
* `Papers.arxiv_2510_20288.uniformCubeMeasure`: Lebesgue probability measure on `[0, 1]^d`.
* `Papers.arxiv_2510_20288.nearestServerDist`: nearest-server distance `min_j ‖S_j - r‖₂`.

## Main results

* `Papers.arxiv_2510_20288.near_neigh_dist_lb`: **Lemma `lemma:near-neigh-dist`**.
* `Papers.arxiv_2510_20288.opt_lb_smooth_near_neigh`: `d ≥ 2` case of **Lemma `lem:lb-smooth`**.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### Unit Cube `[0, 1]^d` and Uniform Lebesgue Measure -/

section UnitCube

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hrew : (fun x ↦ (insert a t).inf' hs fun i ↦ f i x) =
          fun x ↦ min (f a x) (t.inf' ht fun i ↦ f i x) := by
        funext x; exact Finset.inf'_insert ht _
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.1 ht
      subst ht0
      change Continuous fun x ↦ ({a} : Finset ι).inf' hs fun i ↦ f i x
      have hrew : (fun x ↦ ({a} : Finset ι).inf' hs fun i ↦ f i x) = f a := by
        funext x; exact Finset.inf'_singleton (f := fun i ↦ f i x)
      rw [hrew]
      exact hf a (Finset.mem_singleton_self a)

/-- The `d`-dimensional unit cube `[0, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

lemma mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have h : unitCube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc 0 1 := by
    ext x; simp [unitCube]
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma volume_box_eq {d : ℕ} (a b : Fin d → ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)} =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.Icc a b := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
      MeasurableEquiv.toLp_symm_apply]
    exact forall_and
  rw [hpre]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  rw [hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

lemma volume_unitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) = 1 := by
  have h := volume_box_eq (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ))
  simpa [unitCube] using h

/-- Canonical uniform probability measure on `[0, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uniformCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d)

lemma uniformCubeMeasure_eq (d : ℕ) :
    uniformCubeMeasure d = (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d) := by
  rfl

instance isProbabilityMeasure_uniformCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure d) := by
  constructor
  rw [uniformCubeMeasure_eq, Measure.restrict_apply_univ, volume_unitCube]

lemma uniformCubeMeasure_unitCube (d : ℕ) : uniformCubeMeasure d (unitCube d) = 1 := by
  rw [uniformCubeMeasure_eq, Measure.restrict_apply_self, volume_unitCube]

lemma uniformCubeMeasure_compl_unitCube (d : ℕ) : uniformCubeMeasure d (unitCube d)ᶜ = 0 := by
  rw [uniformCubeMeasure_eq, Measure.restrict_apply (measurableSet_unitCube d).compl,
    Set.compl_inter_self, measure_empty]

lemma isSmooth_measure_compl_unitCube {d : ℕ} {σ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hsm : IsSmooth σ μ (uniformCubeMeasure d)) :
    μ (unitCube d)ᶜ = 0 := by
  have h := hsm.measure_le (measurableSet_unitCube d).compl
  rw [uniformCubeMeasure_compl_unitCube, mul_zero] at h
  exact le_antisymm h zero_le

lemma isSmooth_measure_unitCube {d : ℕ} {σ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hsm : IsSmooth σ μ (uniformCubeMeasure d)) :
    μ (unitCube d) = 1 := by
  have hcompl := isSmooth_measure_compl_unitCube hsm
  have hadd := measure_add_measure_compl (μ := μ) (measurableSet_unitCube d)
  rw [hcompl, add_zero, measure_univ] at hadd
  exact hadd

lemma isSmooth_ae_mem_unitCube {d : ℕ} {σ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hsm : IsSmooth σ μ (uniformCubeMeasure d)) :
    ∀ᵐ x ∂μ, x ∈ unitCube d :=
  ae_iff.2 (isSmooth_measure_compl_unitCube hsm)

lemma uniformCubeMeasure_closedBall_le (d : ℕ) (s : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    uniformCubeMeasure d (Metric.closedBall s r) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
  have hsub : Metric.closedBall s r ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (s i - r) (s i + r)} := by
    intro x hx i
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq] at hx
    have hsq_le : dist (x i) (s i) ^ 2 ≤ ∑ j : Fin d, dist (x j) (s j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin d ↦ dist (x j) (s j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hdist_le : dist (x i) (s i) ≤ r := by
      have h1 : dist (x i) (s i) ≤ Real.sqrt (∑ j : Fin d, dist (x j) (s j) ^ 2) := by
        rw [← Real.sqrt_sq dist_nonneg]
        exact Real.sqrt_le_sqrt hsq_le
      exact h1.trans hx
    rw [Real.dist_eq, abs_sub_le_iff] at hdist_le
    exact ⟨by linarith, by linarith⟩
  calc
    uniformCubeMeasure d (Metric.closedBall s r)
      ≤ (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall s r) :=
        Measure.restrict_apply_le _ _
    _ ≤ (volume : Measure (EuclideanSpace ℝ (Fin d)))
          {x | ∀ i : Fin d, x i ∈ Set.Icc (s i - r) (s i + r)} := measure_mono hsub
    _ = ∏ i : Fin d, ENNReal.ofReal ((s i + r) - (s i - r)) := volume_box_eq _ _
    _ = ∏ _i : Fin d, ENNReal.ofReal (2 * r) := by
        refine Finset.prod_congr rfl fun i _ ↦ by ring_nf
    _ = (ENNReal.ofReal (2 * r)) ^ d := by simp [Finset.prod_const]
    _ = ENNReal.ofReal ((2 * r) ^ d) := (ENNReal.ofReal_pow (by positivity) d).symm

lemma uniformCubeMeasure_d1_Icc_le (a b : ℝ) :
    uniformCubeMeasure 1 {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} ≤
      ENNReal.ofReal (b - a) := by
  have hset : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} =
      {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc a b} := by
    ext x
    constructor
    · intro h i; rw [Subsingleton.elim i 0]; exact h
    · intro h; exact h 0
  calc
    uniformCubeMeasure 1 {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}
      ≤ (volume : Measure (EuclideanSpace ℝ (Fin 1)))
          {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc a b} := by
        rw [hset]; exact Measure.restrict_apply_le _ _
    _ = ∏ _i : Fin 1, ENNReal.ofReal (b - a) := volume_box_eq (fun _ ↦ a) (fun _ ↦ b)
    _ = ENNReal.ofReal (b - a) := by simp

lemma dist_le_sqrt_dim_of_mem_unitCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    dist x y ≤ Real.sqrt d := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin d, dist (x i) (y i) ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hxi := hx i
        have hyi := hy i
        rw [Real.dist_eq]
        have habs : |x i - y i| ≤ 1 :=
          abs_le.2 ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩
        nlinarith [abs_nonneg (x i - y i)]
    _ = (d : ℝ) := by simp

lemma dist_zero_le_sqrt_dim_of_mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) :
    dist x 0 ≤ Real.sqrt d :=
  dist_le_sqrt_dim_of_mem_unitCube hx (fun _ ↦ ⟨le_rfl, by norm_num⟩)

lemma ae_mem_unitCube_pi {d n : ℕ}
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    ∀ᵐ R ∂Measure.pi D, ∀ i : Fin n, R i ∈ unitCube d := by
  have hmeas : Measure.pi D (Set.univ.pi fun _ : Fin n ↦ unitCube d) = 1 := by
    rw [Measure.pi_pi]
    simp [hsupp]
  have hcompl : Measure.pi D (Set.univ.pi fun _ : Fin n ↦ unitCube d)ᶜ = 0 := by
    have hset : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ unitCube d) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_unitCube d
    have hadd := measure_add_measure_compl (μ := Measure.pi D) hset
    rw [hmeas, measure_univ] at hadd
    simpa using hadd
  refine ae_iff.2 ?_
  have heq : {R : Fin n → EuclideanSpace ℝ (Fin d) | ¬ ∀ i, R i ∈ unitCube d} =
      (Set.univ.pi fun _ : Fin n ↦ unitCube d)ᶜ := by
    ext R; simp
  rwa [heq]

lemma integrable_optCost_of_unitCube {d n : ℕ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsupp : ∀ i, D i (unitCube d) = 1) :
    Integrable (fun R ↦ optCost S R) (Measure.pi D) := by
  have hcont : Continuous (fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦ optCost S R) := by
    have hrew : (fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦ optCost S R) =
        fun R ↦ Finset.univ.inf' Finset.univ_nonempty (fun π : Equiv.Perm (Fin n) ↦
          matchingCost S R π) := by
      funext R
      apply le_antisymm
      · exact (Finset.le_inf'_iff _ _).2 fun π _ ↦ optCost_le_matchingCost S R π
      · exact (le_optCost_iff S R _).2 fun π ↦ Finset.inf'_le _ (Finset.mem_univ π)
    rw [hrew]
    refine continuous_finset_inf' Finset.univ_nonempty fun π _ ↦ ?_
    have hmc : (fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦ matchingCost S R π) =
        fun R ↦ ∑ i : Fin n, dist (S (π i)) (R i) := by
      funext R; exact matchingCost_eq S R π
    rw [hmc]
    fun_prop
  let C : ℝ := ∑ i : Fin n, (dist (S i) 0 + Real.sqrt d)
  refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_unitCube_pi D hsupp] with R hR
  rw [Real.norm_eq_abs, abs_of_nonneg (optCost_nonneg S R)]
  refine (optCost_le_matchingCost S R 1).trans ?_
  rw [matchingCost_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    dist (S ((1 : Equiv.Perm (Fin n)) i)) (R i)
      = dist (S i) (R i) := rfl
    _ ≤ dist (S i) 0 + dist 0 (R i) := dist_triangle _ _ _
    _ = dist (S i) 0 + dist (R i) 0 := by rw [dist_comm 0 (R i)]
    _ ≤ dist (S i) 0 + Real.sqrt d := by
        linarith [dist_zero_le_sqrt_dim_of_mem_unitCube (hR i)]

lemma integrable_optCost_of_smooth {d n : ℕ} {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure d)) :
    Integrable (fun R ↦ optCost S R) (Measure.pi D) :=
  integrable_optCost_of_unitCube S D fun i ↦ isSmooth_measure_unitCube (hsm i)

end UnitCube

/-! ### Nearest-Neighbor Lower Bound (`lemma:near-neigh-dist`) & `d ≥ 2` Lower Bound -/

section NearNeighbor

/-- Nearest-server distance `min_{j ∈ Fin n} ‖S_j - r‖₂` for `n ≥ 1`. -/
noncomputable def nearestServerDist {d n : ℕ} (hn : 1 ≤ n)
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) fun j : Fin n ↦ dist (S j) r

lemma nearestServerDist_nonneg {d n : ℕ} (hn : 1 ≤ n)
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (r : EuclideanSpace ℝ (Fin d)) :
    0 ≤ nearestServerDist hn S r :=
  (Finset.le_inf'_iff _ _).2 fun _ _ ↦ dist_nonneg

lemma nearestServerDist_le {d n : ℕ} (hn : 1 ≤ n)
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (r : EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    nearestServerDist hn S r ≤ dist (S j) r :=
  Finset.inf'_le _ (Finset.mem_univ j)

lemma continuous_nearestServerDist {d n : ℕ} (hn : 1 ≤ n)
    (S : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous (nearestServerDist hn S) :=
  continuous_finset_inf' _ fun _ _ ↦ continuous_const.dist continuous_id

lemma integrable_nearestServerDist_of_smooth {d n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hsm : IsSmooth σ μ (uniformCubeMeasure d)) :
    Integrable (nearestServerDist hn S) μ := by
  let C : ℝ := dist (S ⟨0, hn⟩) 0 + Real.sqrt d
  refine Integrable.of_bound (continuous_nearestServerDist hn S).aestronglyMeasurable C ?_
  filter_upwards [isSmooth_ae_mem_unitCube hsm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (nearestServerDist_nonneg hn S r)]
  calc
    nearestServerDist hn S r
      ≤ dist (S ⟨0, hn⟩) r := nearestServerDist_le hn S r ⟨0, hn⟩
    _ ≤ dist (S ⟨0, hn⟩) 0 + dist 0 r := dist_triangle _ _ _
    _ = dist (S ⟨0, hn⟩) 0 + dist r 0 := by rw [dist_comm 0 r]
    _ ≤ dist (S ⟨0, hn⟩) 0 + Real.sqrt d := by
        linarith [dist_zero_le_sqrt_dim_of_mem_unitCube hr]

/-- **Lemma `lemma:near-neigh-dist`** (Lemma 15 in Yang et al. 2024, `main.tex` lines 938–944):
for any `d ≥ 1`, `n ≥ 1`, `σ`-smooth probability measure `μ` over `[0, 1]^d`, and any `n` servers
`S`, `\E_{r ~ μ}[min_{j} ‖S_j - r‖₂] ≥ (1 / 8) * σ^(1/d) * n^(-1/d)`. -/
theorem near_neigh_dist_lb {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {σ : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hsm : IsSmooth σ μ (uniformCubeMeasure d))
    (S : Fin n → EuclideanSpace ℝ (Fin d)) :
    (1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤
      ∫ r, nearestServerDist hn S r ∂μ := by
  have hσ_pos : 0 < σ := hsm.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set r₀ : ℝ := (1 / 4 : ℝ) * (σ / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
  have hr₀_pos : 0 < r₀ := by positivity
  set B : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j : Fin n, Metric.closedBall (S j) r₀
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet
  have hpow_r₀ : (2 * r₀) ^ d ≤ (1 / 2 : ℝ) * (σ / (n : ℝ)) := by
    have h2r : 2 * r₀ = (1 / 2 : ℝ) * (σ / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
      dsimp only [r₀]; ring
    rw [h2r, mul_pow, ← Real.rpow_natCast ((σ / (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) d,
      ← Real.rpow_mul (by positivity)]
    have hexp : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel hd_pos.ne'
    rw [hexp, Real.rpow_one]
    have hhalf : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) := by
      calc
        (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
        _ = 1 / 2 := pow_one _
    exact mul_le_mul_of_nonneg_right hhalf (by positivity)
  have hμB_le : μ.real B ≤ 1 / 2 := by
    have h1 : μ B ≤ ∑ j : Fin n, μ (Metric.closedBall (S j) r₀) := by
      simpa [tsum_fintype] using
        measure_iUnion_le (μ := μ) (fun j : Fin n ↦ Metric.closedBall (S j) r₀)
    have h2 : ∀ j : Fin n, μ (Metric.closedBall (S j) r₀) ≤
        ENNReal.ofReal (σ⁻¹ * (2 * r₀) ^ d) := fun j ↦ by
      calc
        μ (Metric.closedBall (S j) r₀)
          ≤ ENNReal.ofReal σ⁻¹ * uniformCubeMeasure d (Metric.closedBall (S j) r₀) :=
            hsm.measure_le Metric.isClosed_closedBall.measurableSet
        _ ≤ ENNReal.ofReal σ⁻¹ * ENNReal.ofReal ((2 * r₀) ^ d) := by
            gcongr
            exact uniformCubeMeasure_closedBall_le d (S j) hr₀_pos.le
        _ = ENNReal.ofReal (σ⁻¹ * (2 * r₀) ^ d) := (ENNReal.ofReal_mul (by positivity)).symm
    have h3 : μ B ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
      calc
        μ B ≤ ∑ _j : Fin n, ENNReal.ofReal (σ⁻¹ * (2 * r₀) ^ d) :=
            h1.trans (Finset.sum_le_sum fun j _ ↦ h2 j)
        _ = (n : ℝ≥0∞) * ENNReal.ofReal (σ⁻¹ * (2 * r₀) ^ d) := by simp
        _ = ENNReal.ofReal ((n : ℝ) * (σ⁻¹ * (2 * r₀) ^ d)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hmul := mul_le_mul_of_nonneg_left hpow_r₀ (by positivity : 0 ≤ (n : ℝ) * σ⁻¹)
            have hrhs : (n : ℝ) * σ⁻¹ * ((1 / 2 : ℝ) * (σ / (n : ℝ))) = 1 / 2 := by
              field_simp [hn_pos.ne', hσ_pos.ne']
            linarith
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rw [ENNReal.toReal_ofReal (by norm_num)] at hto
    exact hto
  have hsub : Bᶜ ⊆ {r | r₀ ≤ nearestServerDist hn S r} := by
    intro r hr
    rw [Set.mem_compl_iff, Set.mem_iUnion] at hr
    push Not at hr
    change r₀ ≤ nearestServerDist hn S r
    refine (Finset.le_inf'_iff _ _).2 fun j _ ↦ ?_
    have hj := hr j
    rw [Metric.mem_closedBall, not_le] at hj
    rw [dist_comm]
    exact hj.le
  have hcompl_ge : (1 / 2 : ℝ) ≤ μ.real {r | r₀ ≤ nearestServerDist hn S r} := by
    have hcompl_eq : μ.real Bᶜ = 1 - μ.real B := by
      rw [probReal_compl_eq_one_sub hB_meas]
    have hmono : μ.real Bᶜ ≤ μ.real {r | r₀ ≤ nearestServerDist hn S r} :=
      measureReal_mono hsub
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun r ↦ nearestServerDist_nonneg hn S r)
    (integrable_nearestServerDist_of_smooth hn S hsm) r₀
  have hr₀_eq : r₀ * (1 / 2 : ℝ) =
      (1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    dsimp only [r₀]
    rw [Real.div_rpow hσ_pos.le hn_pos.le,
      div_eq_mul_inv (σ ^ ((1 : ℝ) / (d : ℝ))), ← Real.rpow_neg hn_pos.le, neg_div]
    ring
  calc
    (1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
      = r₀ * (1 / 2 : ℝ) := hr₀_eq.symm
    _ ≤ r₀ * μ.real {r | r₀ ≤ nearestServerDist hn S r} :=
        mul_le_mul_of_nonneg_left hcompl_ge hr₀_pos.le
    _ ≤ ∫ r, nearestServerDist hn S r ∂μ := hmarkov

/-- Lower bound for `expOptCost` for every dimension `d ≥ 1` (`d ≥ 2` case of **Lemma
`lem:lb-smooth`**, `main.tex` lines 946–952):
`expOptCost S (Measure.pi D) ≥ (1 / 8) * σ^(1/d) * n^(1 - 1/d)`. -/
theorem opt_lb_smooth_near_neigh {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure d)) :
    (1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
      expOptCost S (Measure.pi D) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpt : ∀ R : Fin n → EuclideanSpace ℝ (Fin d),
      ∑ i : Fin n, nearestServerDist hn S (R i) ≤ optCost S R := by
    intro R
    rw [le_optCost_iff]
    intro π
    rw [matchingCost_eq]
    exact Finset.sum_le_sum fun i _ ↦ nearestServerDist_le hn S (R i) (π i)
  have hint_i : ∀ i : Fin n,
      Integrable (fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦ nearestServerDist hn S (R i))
        (Measure.pi D) := by
    intro i
    let C : ℝ := dist (S ⟨0, hn⟩) 0 + Real.sqrt d
    refine Integrable.of_bound
      ((continuous_nearestServerDist hn S).comp (continuous_apply i)).aestronglyMeasurable C ?_
    filter_upwards [ae_mem_unitCube_pi D fun j ↦ isSmooth_measure_unitCube (hsm j)] with R hR
    rw [Real.norm_eq_abs, abs_of_nonneg (nearestServerDist_nonneg hn S (R i))]
    calc
      nearestServerDist hn S (R i)
        ≤ dist (S ⟨0, hn⟩) (R i) := nearestServerDist_le hn S (R i) ⟨0, hn⟩
      _ ≤ dist (S ⟨0, hn⟩) 0 + dist 0 (R i) := dist_triangle _ _ _
      _ = dist (S ⟨0, hn⟩) 0 + dist (R i) 0 := by rw [dist_comm 0 (R i)]
      _ ≤ dist (S ⟨0, hn⟩) 0 + Real.sqrt d := by
          linarith [dist_zero_le_sqrt_dim_of_mem_unitCube (hR i)]
  have hint_sum :
      Integrable (fun R : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin n, nearestServerDist hn S (R i)) (Measure.pi D) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_i i
  have hsum_int :
      ∫ R, (∑ i : Fin n, nearestServerDist hn S (R i)) ∂Measure.pi D =
        ∑ i : Fin n, ∫ r, nearestServerDist hn S r ∂(D i) := by
    rw [integral_finsetSum _ (fun i _ ↦ hint_i i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap := (measurePreserving_eval D i).map_eq
    rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
      (continuous_nearestServerDist hn S).aestronglyMeasurable]
  have hlb_sum :
      (1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
        ∑ i : Fin n, ∫ r, nearestServerDist hn S r ∂(D i) := by
    calc
      (1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))
        = (n : ℝ) * ((1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := by
          have hrpow : (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) =
              (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, neg_div]
          rw [hrpow]; ring
      _ = ∑ _i : Fin n,
            ((1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, ∫ r, nearestServerDist hn S r ∂(D i) :=
          Finset.sum_le_sum fun i _ ↦ near_neigh_dist_lb hd hn (hsm i) S
  rw [expOptCost_eq]
  calc
    (1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))
      ≤ ∑ i : Fin n, ∫ r, nearestServerDist hn S r ∂(D i) := hlb_sum
    _ = ∫ R, (∑ i : Fin n, nearestServerDist hn S (R i)) ∂Measure.pi D := hsum_int.symm
    _ ≤ ∫ R, optCost S R ∂Measure.pi D :=
        integral_mono hint_sum (integrable_optCost_of_smooth S D hsm) hpt

end NearNeighbor

end Papers.arxiv_2510_20288
