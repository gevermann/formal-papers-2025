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

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2510_10591.MainTheorem

/-!
# Corollaries on Euclidean Uniformization, Conformal Rigidity, and Gaussian Benchmarks

This module formalizes the Section 3 corollaries on finite- versus infinite-dimensional behavior of
Onsager–Machlup functionals under conformal metric changes, together with a sharpness witness for
the sign of the Euclidean uniformization exponent and non-degenerate two-dimensional Gaussian
benchmarks, under standard Lean axioms:

1. **Normed-space density of conformal Onsager–Machlup functionals on `ℝⁿ`**: for any continuous
   potential `f : ℝⁿ → ℝ` and any normed function space `B` on `ℝⁿ` in which locally uniformly
   continuous functions are dense, every `h ∈ B` can be approximated arbitrarily closely in norm by
   an Onsager–Machlup functional of `(ℝⁿ, e^{-U} d₀, e^{-f} λ)` for a locally uniformly continuous
   conformal potential `U : ℝⁿ → ℝ`.
2. **Conformal rigidity under stretched-exponential small-ball asymptotics**: on a geodesic metric
   measure space `(X, d₀, μ₀)` satisfying stretched-exponential small-ball asymptotics at some
   `q ∈ Z` with `Z ⊆ interior (closure Z)` (in particular when `Z` is dense in `X`), if a
   conformally equivalent metric `e^{-U} d₀` with locally uniformly continuous `U` admits an
   Onsager–Machlup functional `OM` for `μ₀` on `Z`, then `U` is constant on `closure Z` (and
   globally constant on `X` when `Z` is dense), `OM₀` remains an Onsager–Machlup functional for
   `(X, e^{-U} d₀, μ₀)` on `Z`, and `OM` agrees with `OM₀` on `Z` up to an additive constant.
3. **Euclidean uniformization metric**: for every continuous `f : ℝᵈ → ℝ`, the conformal metric
   `d_{\mathrm{uniform}} = e^{-f / d} d₀` (for `d ≥ 1`, and `d₀` for `d = 0`) makes the identically
   zero function `0` an Onsager–Machlup functional of `(ℝᵈ, d_{\mathrm{uniform}}, e^{-f} λ)` on all
   of `ℝᵈ`. On `ℝ¹` with `f(x) = x₀`, the sign-flipped conformal metric `e^{+f / 1} d₀` instead has
   Onsager–Machlup functional `x ↦ 2 x₀` and does not admit `0` as an Onsager–Machlup functional.
4. **Two-dimensional Gaussian and infinite-dimensional Banach space benchmarks**: explicit
   instantiation on `ℝ²` with `gaussianPotential2D x = ‖x‖ ^ 2 / 2`, the infinite-dimensional
   Banach space `EuclideanSpace ℝ (Fin 2) →ᵇ ℝ`, and its range submodule
   `boundedContinuousSubmodule 2` of bounded continuous real-valued functions on `ℝ²`.

## Main declarations

* `Papers.arxiv_2510_10591.exists_conformal_onsagerMachlup_approx_euclidean`,
  `Papers.arxiv_2510_10591.exists_metric_onsagerMachlup_approx_euclidean`,
  `Papers.arxiv_2510_10591.exists_conformal_onsagerMachlup_approx_euclidean_seminorm`:
  normed-space density of conformal Onsager–Machlup functionals on `ℝⁿ`.
* `Papers.arxiv_2510_10591.eqOn_of_isOnsagerMachlupWith_conformal_of_expSmallBall`,
  `Papers.arxiv_2510_10591.conformal_onsagerMachlup_eq_of_expSmallBall_of_subset_interior_closure`,
  `Papers.arxiv_2510_10591.conformal_onsagerMachlup_eq_of_expSmallBall_of_dense`,
  `Papers.arxiv_2510_10591.conformal_onsagerMachlup_eq_of_expSmallBall_univ`:
  conformal rigidity of Onsager–Machlup functionals under stretched-exponential small-ball scaling.
* `Papers.arxiv_2510_10591.isOnsagerMachlupWith_uniformization_euclidean`,
  `Papers.arxiv_2510_10591.exists_conformal_uniformization_euclidean`,
  `Papers.arxiv_2510_10591.exists_uniformization_metric_euclidean`:
  Euclidean uniformization metric making `OM = 0` on `ℝᵈ` for all `d : ℕ`.
* `Papers.arxiv_2510_10591.linearPotential`,
  `Papers.arxiv_2510_10591.isOnsagerMachlupWith_flipped_uniformization_linearPotential`,
  `Papers.arxiv_2510_10591.not_isOnsagerMachlupWith_flipped_uniformization_linearPotential_zero`:
  one-dimensional witness showing `e^{+f / d} d₀` yields `OM = 2 f` rather than `0`.
* `Papers.arxiv_2510_10591.gaussianPotential2D`,
  `Papers.arxiv_2510_10591.boundedContinuousSubmodule`,
  `Papers.arxiv_2510_10591.boundedContinuousSupNorm`,
  `Papers.arxiv_2510_10591.not_finiteDimensional_boundedContinuousSubmodule`,
  `Papers.arxiv_2510_10591.not_finiteDimensional_boundedContinuousFunction`,
  `Papers.arxiv_2510_10591.gaussian2D_conformal_onsagerMachlup_approx_benchmark`,
  `Papers.arxiv_2510_10591.gaussian2D_conformal_onsagerMachlup_approx_submodule_benchmark`,
  `Papers.arxiv_2510_10591.gaussian2D_powerSmallBall_reweight_benchmark`,
  `Papers.arxiv_2510_10591.gaussian2D_uniformization_benchmark`:
  non-degenerate `ℝ²` Gaussian and infinite-dimensional Banach space benchmarks.

## Source correspondence

* First Section 3 corollary (Corollary 3.1, `main.tex`, lines 150–155):
  `exists_conformal_onsagerMachlup_approx_euclidean`,
  `exists_metric_onsagerMachlup_approx_euclidean`,
  `exists_conformal_onsagerMachlup_approx_euclidean_seminorm`.
* Second Section 3 corollary (Corollary 3.2, `main.tex`, lines 156–158):
  `conformal_onsagerMachlup_eq_of_expSmallBall_of_subset_interior_closure`,
  `conformal_onsagerMachlup_eq_of_expSmallBall_of_dense`,
  `conformal_onsagerMachlup_eq_of_expSmallBall_univ`.
* Uniformization corollary (Corollary 3.3, `main.tex`, lines 162–169):
  `isOnsagerMachlupWith_uniformization_euclidean`, `exists_conformal_uniformization_euclidean`,
  `exists_uniformization_metric_euclidean`.

## Formalization Notes

In `arXiv:2510.10591v1`, the one-line proof of Corollary 3.3 (`main.tex`, line 168) writes
`d_{\mathrm{uniform}} = e^{f / d} d₀` instead of `d_{\mathrm{uniform}} = e^{-f / d} d₀` (matching
`d = e^{-U} d₀` with `U = f / d` so that `f - d · U = 0`); under `e^{+f / d} d₀` (`U = -f / d`),
the Onsager–Machlup functional is `2 f`, verified on `ℝ¹` for `f(x) = x₀` in
`isOnsagerMachlupWith_flipped_uniformization_linearPotential` and
`not_isOnsagerMachlupWith_flipped_uniformization_linearPotential_zero`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_10591

open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction

/-! ### Normed-space density of conformal Onsager–Machlup functionals on `ℝⁿ` -/

/-- On `EuclideanSpace ℝ (Fin 0)`, every real-valued function is an Onsager–Machlup functional on
`Set.univ` for `(ℝ⁰, e^{-0} d₀, e^{-f} λ)` when `f` is continuous. -/
private theorem isOnsagerMachlupWith_euclidean_zero
    {f : EuclideanSpace ℝ (Fin 0) → ℝ} (hf : Continuous f)
    (g : EuclideanSpace ℝ (Fin 0) → ℝ) :
    IsOnsagerMachlupWith
      (conformalMetricSpace
        (isLocallyUniformContinuous_const
          (X := EuclideanSpace ℝ (Fin 0)) (c := (0 : ℝ))).continuous)
      (reweightMeasure MeasureTheory.volume f) Set.univ g := by
  let μ₀ := reweightMeasure MeasureTheory.volume f
  have hOM₀ : IsOnsagerMachlupOn μ₀ Set.univ f := isOnsagerMachlupOn_euclidean_reweight hf
  have hU₀ : IsLocallyUniformContinuous (0 : EuclideanSpace ℝ (Fin 0) → ℝ) :=
    isLocallyUniformContinuous_const
  have hbase := isOnsagerMachlupWith_conformal_of_const hOM₀ hU₀ hU₀ (fun _ _ ↦ rfl)
  rw [reweightMeasure_zero] at hbase
  have hshift := hbase.add_const (g 0 - f 0)
  refine (IsOnsagerMachlupWith.congr_on (fun z _ ↦ ?_)).mp hshift
  rw [Subsingleton.elim z 0]
  simp only [Pi.add_apply, Pi.zero_apply]
  ring

/-- **Normed-space density of conformal Onsager–Machlup functionals on `ℝⁿ`.** Let
`f : EuclideanSpace ℝ (Fin n) → ℝ` be continuous and let `B` be a normed function space on `ℝⁿ`
whose locally uniformly continuous elements are dense in `B`. Then for every `h : B` and `ε > 0`,
there exist a locally uniformly continuous conformal potential `U : ℝⁿ → ℝ` and an element `OM : B`
such that `OM` is an Onsager–Machlup functional of `(ℝⁿ, e^{-U} d₀, e^{-f} λ)` on `Set.univ` and
`‖OM - h‖ < ε`. -/
theorem exists_conformal_onsagerMachlup_approx_euclidean
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {B : Type*} [NormedAddCommGroup B] [FunLike B (EuclideanSpace ℝ (Fin n)) ℝ]
    (hdense : Dense {g : B | IsLocallyUniformContinuous (g : EuclideanSpace ℝ (Fin n) → ℝ)})
    (h : B) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : EuclideanSpace ℝ (Fin n) → ℝ, ∃ hU : IsLocallyUniformContinuous U, ∃ OM : B,
      IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
        (reweightMeasure MeasureTheory.volume f) Set.univ
        (OM : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      ‖OM - h‖ < ε := by
  obtain ⟨OM, hOM_ball, hOM_uc⟩ := Metric.dense_iff.mp hdense h ε hε
  have hnorm : ‖OM - h‖ < ε := by
    rwa [Metric.mem_ball, dist_eq_norm] at hOM_ball
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨0, isLocallyUniformContinuous_const, OM, ?_, hnorm⟩
    exact isOnsagerMachlupWith_euclidean_zero hf OM
  · let U : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (f x - OM x) / (n : ℝ)
    have hU : IsLocallyUniformContinuous U :=
      ((IsLocallyUniformContinuous.of_continuous hf).sub hOM_uc).div_const (n : ℝ)
    refine ⟨U, hU, OM, ?_, hnorm⟩
    have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hOM₀ := isOnsagerMachlupOn_euclidean_reweight hf
    have hV₀ : IsLocallyUniformContinuous (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
      isLocallyUniformContinuous_const
    have hconf := isOnsagerMachlupWith_conformal_of_powerSmallBall hOM₀ hU hV₀
      (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) (hasPowerSmallBallAt_euclidean_reweight hf 0)
    rw [reweightMeasure_zero] at hconf
    refine (IsOnsagerMachlupWith.congr_on (fun x _ ↦ ?_)).mp hconf
    simp only [U, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      mul_div_cancel₀ _ hn_real]
    ring

/-- Topologically compatible `MetricSpace` formulation of
`exists_conformal_onsagerMachlup_approx_euclidean`: for every `h : B` and `ε > 0`, there exist a
metric `d` on `ℝⁿ` inducing the standard Euclidean topology and an element `OM : B` with
`‖OM - h‖ < ε` such that `OM` is an Onsager–Machlup functional of `(ℝⁿ, d, e^{-f} λ)` on all of
`ℝⁿ`. -/
theorem exists_metric_onsagerMachlup_approx_euclidean
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {B : Type*} [NormedAddCommGroup B] [FunLike B (EuclideanSpace ℝ (Fin n)) ℝ]
    (hdense : Dense {g : B | IsLocallyUniformContinuous (g : EuclideanSpace ℝ (Fin n) → ℝ)})
    (h : B) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : MetricSpace (EuclideanSpace ℝ (Fin n)), ∃ OM : B,
      d.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (EuclideanSpace ℝ (Fin n))) ∧
      IsOnsagerMachlupWith d (reweightMeasure MeasureTheory.volume f) Set.univ
        (OM : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      ‖OM - h‖ < ε := by
  obtain ⟨U, hU, OM, hOM, hnorm⟩ :=
    exists_conformal_onsagerMachlup_approx_euclidean hf hdense h hε
  exact ⟨conformalMetricSpace hU.continuous, OM,
    conformalMetricSpace_toTopologicalSpace hU.continuous, hOM, hnorm⟩

/-- Submodule-seminorm formulation of conformal Onsager–Machlup approximation on `ℝⁿ`: for any
linear subspace `B : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)` equipped with a real seminorm
`ν : Seminorm ℝ B` under which locally uniformly continuous functions are dense, every `h : B` and
`ε > 0` admit a conformal potential `U` and `OM : B` with `ν (OM - h) < ε`. -/
theorem exists_conformal_onsagerMachlup_approx_euclidean_seminorm
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {B : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)} (ν : Seminorm ℝ B)
    (hdense : @Dense B
      ν.toAddGroupSeminorm.toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      {g : B | IsLocallyUniformContinuous (g : EuclideanSpace ℝ (Fin n) → ℝ)})
    (h : B) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : EuclideanSpace ℝ (Fin n) → ℝ, ∃ hU : IsLocallyUniformContinuous U, ∃ OM : B,
      IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
        (reweightMeasure MeasureTheory.volume f) Set.univ
        (OM : EuclideanSpace ℝ (Fin n) → ℝ) ∧
      ν (OM - h) < ε := by
  let _ : SeminormedAddCommGroup B := ν.toAddGroupSeminorm.toSeminormedAddCommGroup
  obtain ⟨OM, hOM_ball, hOM_uc⟩ := Metric.dense_iff.mp hdense h ε hε
  have hnorm : ν (OM - h) < ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hOM_ball
    exact hOM_ball
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨0, isLocallyUniformContinuous_const, OM, ?_, hnorm⟩
    exact isOnsagerMachlupWith_euclidean_zero hf OM.1
  · let U : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (f x - OM.1 x) / (n : ℝ)
    have hU : IsLocallyUniformContinuous U :=
      ((IsLocallyUniformContinuous.of_continuous hf).sub hOM_uc).div_const (n : ℝ)
    refine ⟨U, hU, OM, ?_, hnorm⟩
    have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hOM₀ := isOnsagerMachlupOn_euclidean_reweight hf
    have hV₀ : IsLocallyUniformContinuous (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
      isLocallyUniformContinuous_const
    have hconf := isOnsagerMachlupWith_conformal_of_powerSmallBall hOM₀ hU hV₀
      (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) (hasPowerSmallBallAt_euclidean_reweight hf 0)
    rw [reweightMeasure_zero] at hconf
    refine (IsOnsagerMachlupWith.congr_on (fun x _ ↦ ?_)).mp hconf
    simp only [U, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      mul_div_cancel₀ _ hn_real]
    ring

/-! ### Conformal rigidity under stretched-exponential small-ball asymptotics -/

/-- Under stretched-exponential small-ball asymptotics on `(X, d₀, μ₀)` at `q ∈ Z`, if
`(X, e^{-U} d₀, μ₀)` admits an Onsager–Machlup functional on `Z` for a locally uniformly continuous
potential `U`, then `U` must be constant across `Z`. -/
theorem eqOn_of_isOnsagerMachlupWith_conformal_of_expSmallBall
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U OM : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    (hU : IsLocallyUniformContinuous U)
    (hOM : IsOnsagerMachlupWith (conformalMetricSpace hU.continuous) μ₀ Z OM) :
    ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, U z₁ = U z₂ := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  have hV₀ : IsLocallyUniformContinuous (0 : X → ℝ) := isLocallyUniformContinuous_const
  have hno := conformal_not_onsagerMachlup_of_expSmallBall hOM₀ hU hV₀ hq hC hα hest
    ⟨z₁, hz₁, z₂, hz₂, hne⟩
  rw [reweightMeasure_zero] at hno
  exact hno ⟨OM, hOM⟩

/-- **Sharp conformal rigidity of Onsager–Machlup functionals under stretched-exponential
small-ball asymptotics.** If `(X, d₀, μ₀)` is a geodesic metric measure space admitting an
Onsager–Machlup functional `OM₀` on `Z ⊆ interior (closure Z)` and satisfying
`HasExpSmallBallAt μ₀ q α C` at some `q ∈ Z` with `C > 0` and `α > 0`, and if `U : X → ℝ` is
locally uniformly continuous such that `(X, e^{-U} d₀, μ₀)` admits an Onsager–Machlup functional
`OM` on `Z`, then `U` is constant on `closure Z`, `OM₀` is also an Onsager–Machlup functional of
`(X, e^{-U} d₀, μ₀)` on `Z`, and `OM` agrees with `OM₀` on `Z` up to an additive constant. -/
theorem conformal_onsagerMachlup_eq_of_expSmallBall_of_subset_interior_closure
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U OM : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    (hZ : Z ⊆ interior (closure Z)) (hU : IsLocallyUniformContinuous U)
    (hOM : IsOnsagerMachlupWith (conformalMetricSpace hU.continuous) μ₀ Z OM) :
    (∀ x ∈ closure Z, ∀ y ∈ closure Z, U x = U y) ∧
    IsOnsagerMachlupWith (conformalMetricSpace hU.continuous) μ₀ Z OM₀ ∧
    ∃ c : ℝ, ∀ z ∈ Z, OM z = OM₀ z + c := by
  have hU_on_Z : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, U z₁ = U z₂ :=
    eqOn_of_isOnsagerMachlupWith_conformal_of_expSmallBall hOM₀ hq hC hα hest hU hOM
  have hU_closure : ∀ w ∈ closure Z, U w = U q := by
    have hclosed : IsClosed {w : X | U w = U q} := isClosed_eq hU.continuous continuous_const
    exact closure_minimal (fun z hz ↦ hU_on_Z z hz q hq) hclosed
  have hU_eq_closure : ∀ x ∈ closure Z, ∀ y ∈ closure Z, U x = U y :=
    fun x hx y hy ↦ (hU_closure x hx).trans (hU_closure y hy).symm
  have hball_eq : ∀ z ∈ Z, ∃ R₀ > 0, ∀ r, 0 < r → r < R₀ →
      conformalBall U z r = Metric.ball z (Real.exp (U q) * r) := by
    intro z hz
    have hnhds : closure Z ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp (hZ hz)
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
    have hbound : ∀ w ∈ Metric.closedBall z r₀, |U w - U z| ≤ 0 := fun w hw ↦ by
      rw [hU_closure w (hsub hw), hU_closure z (subset_closure hz), sub_self, abs_zero]
    refine ⟨r₀ * Real.exp (-U q), mul_pos hr₀ (Real.exp_pos _), fun r hr hrR₀ ↦ ?_⟩
    have hr_exp : Real.exp (U q) * r < r₀ := by
      calc Real.exp (U q) * r < Real.exp (U q) * (r₀ * Real.exp (-U q)) :=
            mul_lt_mul_of_pos_left hrR₀ (Real.exp_pos _)
        _ = r₀ * (Real.exp (U q) * Real.exp (-U q)) := by ring
        _ = r₀ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    ext y
    rw [mem_conformalBall, Metric.mem_ball, conformalDist_comm]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hlow := le_conformalDist_min_of_closedBall hU.continuous y hr₀ hbound
      rw [hU_closure z (subset_closure hz), sub_zero] at hlow
      have hmin_lt : min (dist z y) r₀ < Real.exp (U q) * r := by
        have hmul := mul_lt_mul_of_pos_left (hlow.trans_lt hy) (Real.exp_pos (U q))
        calc min (dist z y) r₀
            = (Real.exp (U q) * Real.exp (-U q)) * min (dist z y) r₀ := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          _ = Real.exp (U q) * (Real.exp (-U q) * min (dist z y) r₀) := by ring
          _ < Real.exp (U q) * r := hmul
      have hdist_lt_r₀ : dist z y < r₀ := by
        by_contra h_ge
        linarith [min_eq_right (not_lt.mp h_ge)]
      rw [min_eq_left hdist_lt_r₀.le] at hmin_lt
      rwa [dist_comm]
    · have hy_cb : y ∈ Metric.closedBall z r₀ := by
        rw [Metric.mem_closedBall]
        exact (hy.trans hr_exp).le
      have hhi := conformalDist_le_of_closedBall hU.continuous hbound hy_cb
      rw [hU_closure z (subset_closure hz), add_zero] at hhi
      calc conformalDist U z y ≤ Real.exp (-U q) * dist z y := hhi
        _ = Real.exp (-U q) * dist y z := by rw [dist_comm]
        _ < Real.exp (-U q) * (Real.exp (U q) * r) :=
            mul_lt_mul_of_pos_left hy (Real.exp_pos _)
        _ = (Real.exp (-U q) * Real.exp (U q)) * r := by ring
        _ = r := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hOM₀_conf : IsOnsagerMachlupWith (conformalMetricSpace hU.continuous) μ₀ Z OM₀ := by
    rw [isOnsagerMachlupWith_conformalMetricSpace_iff]
    intro x hx y hy
    obtain ⟨Rx, hRx, hbx⟩ := hball_eq x hx
    obtain ⟨Ry, hRy, hby⟩ := hball_eq y hy
    refine (hOM₀.tendsto_comp_mul_pos hx hy (Real.exp_pos (U q))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hRx hRy)] with r hr
    rw [hbx r hr.1 (hr.2.trans_le (min_le_left _ _)),
      hby r hr.1 (hr.2.trans_le (min_le_right _ _))]
  exact ⟨hU_eq_closure, hOM₀_conf, hOM₀_conf.exists_eq_add_const hOM⟩

/-- **Conformal rigidity of Onsager–Machlup functionals under stretched-exponential small-ball
asymptotics.** Let `(X, d₀, μ₀)` be a geodesic metric measure space admitting an Onsager–Machlup
functional `OM₀` on a dense subset `Z ⊆ X`, and suppose `μ₀` satisfies stretched-exponential
small-ball asymptotics `HasExpSmallBallAt μ₀ q α C` at some `q ∈ Z` with `C > 0` and `α > 0`. If
`U : X → ℝ` is locally uniformly continuous and `(X, e^{-U} d₀, μ₀)` admits an Onsager–Machlup
functional `OM` on `Z`, then `U` is globally constant on `X`, `OM₀` is also an Onsager–Machlup
functional of `(X, e^{-U} d₀, μ₀)` on `Z`, and `OM` agrees with `OM₀` on `Z` up to an additive
constant. -/
theorem conformal_onsagerMachlup_eq_of_expSmallBall_of_dense
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ U OM : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hq : q ∈ Z) (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    (hZ : Dense Z) (hU : IsLocallyUniformContinuous U)
    (hOM : IsOnsagerMachlupWith (conformalMetricSpace hU.continuous) μ₀ Z OM) :
    (∀ x y : X, U x = U y) ∧
    IsOnsagerMachlupWith (conformalMetricSpace hU.continuous) μ₀ Z OM₀ ∧
    ∃ c : ℝ, ∀ z ∈ Z, OM z = OM₀ z + c := by
  have hZ_sub : Z ⊆ interior (closure Z) := by
    rw [hZ.closure_eq, interior_univ]
    exact Set.subset_univ Z
  obtain ⟨hU_cl, hOM₀_conf, hc⟩ :=
    conformal_onsagerMachlup_eq_of_expSmallBall_of_subset_interior_closure
      hOM₀ hq hC hα hest hZ_sub hU hOM
  exact ⟨fun x y ↦ hU_cl x (hZ x) y (hZ y), hOM₀_conf, hc⟩

/-- Global (`Z = Set.univ`) specialization of
`conformal_onsagerMachlup_eq_of_expSmallBall_of_dense`, requiring no separate density
assumption. -/
theorem conformal_onsagerMachlup_eq_of_expSmallBall_univ
    {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {OM₀ U OM : X → ℝ} {q : X} {α C : ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Set.univ OM₀)
    (hC : 0 < C) (hα : 0 < α) (hest : HasExpSmallBallAt μ₀ q α C)
    (hU : IsLocallyUniformContinuous U)
    (hOM : IsOnsagerMachlupWith (conformalMetricSpace hU.continuous) μ₀ Set.univ OM) :
    (∀ x y : X, U x = U y) ∧
    IsOnsagerMachlupWith (conformalMetricSpace hU.continuous) μ₀ Set.univ OM₀ ∧
    ∃ c : ℝ, ∀ x : X, OM x = OM₀ x + c := by
  obtain ⟨hU_const, hOM₀_conf, c, hc⟩ :=
    conformal_onsagerMachlup_eq_of_expSmallBall_of_dense hOM₀ (Set.mem_univ q) hC hα hest
      dense_univ hU hOM
  exact ⟨hU_const, hOM₀_conf, c, fun x ↦ hc x (Set.mem_univ x)⟩

/-! ### Euclidean uniformization metric and sign-sharpness witness -/

/-- **Explicit Euclidean uniformization metric (`d ≥ 1`).** For any `d ≥ 1` and any continuous
potential `f : EuclideanSpace ℝ (Fin d) → ℝ`, the conformally rescaled metric `e^{-f / d} d₀`
(with conformal potential `U(x) = f(x) / d`) makes the identically zero function `0` an
Onsager–Machlup functional of `(ℝᵈ, e^{-f / d} d₀, e^{-f} λ)` on `Set.univ`. -/
theorem isOnsagerMachlupWith_uniformization_euclidean
    {d : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IsOnsagerMachlupWith
      (conformalMetricSpace
        (((IsLocallyUniformContinuous.of_continuous hf).div_const (d : ℝ)).continuous))
      (reweightMeasure MeasureTheory.volume f) Set.univ 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
  let hU : IsLocallyUniformContinuous (fun x : EuclideanSpace ℝ (Fin d) ↦ f x / (d : ℝ)) :=
    (IsLocallyUniformContinuous.of_continuous hf).div_const (d : ℝ)
  have hV₀ : IsLocallyUniformContinuous (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
    isLocallyUniformContinuous_const
  have hconf := isOnsagerMachlupWith_conformal_of_powerSmallBall
    (isOnsagerMachlupOn_euclidean_reweight hf) hU hV₀
    (Set.mem_univ (0 : EuclideanSpace ℝ (Fin d))) (hasPowerSmallBallAt_euclidean_reweight hf 0)
  rw [reweightMeasure_zero] at hconf
  refine (IsOnsagerMachlupWith.congr_on (fun x _ ↦ ?_)).mp hconf
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero,
    mul_div_cancel₀ _ hd_ne, sub_self]

/-- **Conformal Euclidean uniformization across all dimensions `d : ℕ`.** For every dimension
`d : ℕ` and every continuous potential `f : EuclideanSpace ℝ (Fin d) → ℝ`, there exists a locally
uniformly continuous conformal potential `U : ℝᵈ → ℝ` such that `0` is an Onsager–Machlup
functional of `(ℝᵈ, e^{-U} d₀, e^{-f} λ)` on all of `ℝᵈ`. -/
theorem exists_conformal_uniformization_euclidean
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    ∃ U : EuclideanSpace ℝ (Fin d) → ℝ, ∃ hU : IsLocallyUniformContinuous U,
      IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
        (reweightMeasure MeasureTheory.volume f) Set.univ 0 := by
  rcases eq_or_ne d 0 with rfl | hd_ne
  · exact ⟨0, isLocallyUniformContinuous_const, isOnsagerMachlupWith_euclidean_zero hf 0⟩
  · exact ⟨fun x ↦ f x / (d : ℝ), (IsLocallyUniformContinuous.of_continuous hf).div_const (d : ℝ),
      isOnsagerMachlupWith_uniformization_euclidean (Nat.one_le_iff_ne_zero.mpr hd_ne) hf⟩

/-- **Euclidean uniformization metric across all dimensions `d : ℕ`.** For every dimension `d : ℕ`
and every continuous potential `f : EuclideanSpace ℝ (Fin d) → ℝ`, there exists a metric
`d_uniform` on `ℝᵈ` inducing the standard Euclidean topology such that `0` is an Onsager–Machlup
functional of `(ℝᵈ, d_uniform, e^{-f} λ)` on `Set.univ`. -/
theorem exists_uniformization_metric_euclidean
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    ∃ d_uniform : MetricSpace (EuclideanSpace ℝ (Fin d)),
      d_uniform.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (EuclideanSpace ℝ (Fin d))) ∧
      IsOnsagerMachlupWith d_uniform (reweightMeasure MeasureTheory.volume f) Set.univ 0 := by
  obtain ⟨U, hU, hOM⟩ := exists_conformal_uniformization_euclidean hf
  exact ⟨conformalMetricSpace hU.continuous,
    conformalMetricSpace_toTopologicalSpace hU.continuous, hOM⟩

/-- Coordinate linear potential `x ↦ x 0` on one-dimensional Euclidean space `ℝ¹`, used to witness
sign sharpness of the conformal uniformization exponent `e^{-f / d} d₀` versus `e^{+f / d} d₀`. -/
@[nolint defsWithUnderscore]
def linearPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0

/-- Unfolding formula for `linearPotential`. -/
theorem linearPotential_def (x : EuclideanSpace ℝ (Fin 1)) :
    linearPotential x = x 0 := by
  rfl

/-- Evaluation simp lemma for `linearPotential`. -/
@[simp, grind =]
theorem linearPotential_apply (x : EuclideanSpace ℝ (Fin 1)) :
    linearPotential x = x 0 := by
  rfl

/-- Continuity of `linearPotential` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_linearPotential : Continuous linearPotential :=
  (EuclideanSpace.proj (0 : Fin 1)).continuous

/-- Under the sign-flipped conformal metric `e^{+f} d₀ = e^{-(-f)} d₀` (`U = -linearPotential`) on
`ℝ¹`, the Onsager–Machlup functional of `(ℝ¹, e^{+f} d₀, e^{-f} λ)` on `Set.univ` is `x ↦ 2 * x 0`
rather than `0`. -/
theorem isOnsagerMachlupWith_flipped_uniformization_linearPotential :
    IsOnsagerMachlupWith
      (conformalMetricSpace
        (IsLocallyUniformContinuous.of_continuous continuous_linearPotential.neg).continuous)
      (reweightMeasure MeasureTheory.volume linearPotential) Set.univ
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ 2 * x 0) := by
  let hU := IsLocallyUniformContinuous.of_continuous continuous_linearPotential.neg
  have hV₀ : IsLocallyUniformContinuous (0 : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    isLocallyUniformContinuous_const
  have hconf := isOnsagerMachlupWith_conformal_of_powerSmallBall
    (isOnsagerMachlupOn_euclidean_reweight continuous_linearPotential) hU hV₀
    (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1)))
    (hasPowerSmallBallAt_euclidean_reweight continuous_linearPotential 0)
  rw [reweightMeasure_zero] at hconf
  refine (IsOnsagerMachlupWith.congr_on (fun x _ ↦ ?_)).mp hconf
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
    linearPotential_apply, Nat.cast_one, smul_eq_mul]
  ring

/-- On `ℝ¹` with `f = linearPotential`, the sign-flipped conformal metric `e^{+f} d₀` (`U = -f`)
does *not* uniformize `e^{-f} λ`: the identically zero function `0` is not an Onsager–Machlup
functional on `Set.univ`. -/
theorem not_isOnsagerMachlupWith_flipped_uniformization_linearPotential_zero :
    ¬ IsOnsagerMachlupWith
      (conformalMetricSpace
        (IsLocallyUniformContinuous.of_continuous continuous_linearPotential.neg).continuous)
      (reweightMeasure MeasureTheory.volume linearPotential) Set.univ 0 := by
  intro h0
  obtain ⟨C, hC⟩ :=
    h0.exists_eq_add_const isOnsagerMachlupWith_flipped_uniformization_linearPotential
  have h_at_zero := hC 0 (Set.mem_univ _)
  have h_at_one := hC (EuclideanSpace.single 0 1) (Set.mem_univ _)
  simp only [Pi.zero_apply, PiLp.zero_apply, PiLp.single_eq_same] at h_at_zero h_at_one
  linarith

/-! ### Concrete two-dimensional Gaussian and infinite-dimensional Banach space benchmarks -/

/-- Standard two-dimensional quadratic Gaussian potential `x ↦ ‖x‖ ^ 2 / 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianPotential2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x‖ ^ 2 / 2

/-- Unfolding formula for `gaussianPotential2D`. -/
theorem gaussianPotential2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianPotential2D x = ‖x‖ ^ 2 / 2 := by
  rfl

/-- Evaluation simp lemma for `gaussianPotential2D`. -/
@[simp, grind =]
theorem gaussianPotential2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianPotential2D x = ‖x‖ ^ 2 / 2 := by
  rfl

/-- Continuity of the two-dimensional Gaussian potential `gaussianPotential2D`. -/
theorem continuous_gaussianPotential2D : Continuous gaussianPotential2D :=
  (continuous_norm.pow 2).div_const 2

/-- Local uniform continuity of `gaussianPotential2D` on `ℝ²`. -/
theorem isLocallyUniformContinuous_gaussianPotential2D :
    IsLocallyUniformContinuous gaussianPotential2D :=
  IsLocallyUniformContinuous.of_continuous continuous_gaussianPotential2D

/-- `gaussianPotential2D` is nonconstant on `ℝ²` (vanishing at `0` and taking value `1 / 2` at the
first standard basis vector). -/
theorem exists_ne_gaussianPotential2D :
    ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2), gaussianPotential2D x₁ ≠ gaussianPotential2D x₂ := by
  refine ⟨0, EuclideanSpace.single 0 1, ?_⟩
  have h0 : gaussianPotential2D 0 = 0 := by simp
  have h1 : gaussianPotential2D (EuclideanSpace.single 0 1) = 1 / 2 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  linarith

/-- Injective `ℝ`-linear coercion map sending a bounded continuous function on `ℝⁿ` to its
underlying function `EuclideanSpace ℝ (Fin n) → ℝ`. -/
@[nolint defsWithUnderscore]
def boundedContinuousCoeLinearMap (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →ᵇ ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) where
  toFun f := ⇑f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation simp lemma for `boundedContinuousCoeLinearMap`. -/
@[simp, grind =]
theorem boundedContinuousCoeLinearMap_apply (n : ℕ) (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    boundedContinuousCoeLinearMap n f x = f x := by
  rfl

/-- The `ℝ`-linear subspace `boundedContinuousSubmodule n` of `EuclideanSpace ℝ (Fin n) → ℝ`
consisting of all bounded continuous real-valued functions on `ℝⁿ`. -/
@[nolint defsWithUnderscore]
def boundedContinuousSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) :=
  LinearMap.range (boundedContinuousCoeLinearMap n)

/-- Unfolding characterization of `boundedContinuousSubmodule`. -/
theorem boundedContinuousSubmodule_def (n : ℕ) :
    boundedContinuousSubmodule n = LinearMap.range (boundedContinuousCoeLinearMap n) := by
  rfl

/-- A function `g : ℝⁿ → ℝ` belongs to `boundedContinuousSubmodule n` if and only if `g` is
continuous and has bounded range in `ℝ`. -/
@[simp, grind =]
theorem mem_boundedContinuousSubmodule_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    g ∈ boundedContinuousSubmodule n ↔ Continuous g ∧ Bornology.IsBounded (Set.range g) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.continuous, f.isBounded_range⟩
  · rintro ⟨hg_cont, hg_bdd⟩
    obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp hg_bdd
    exact ⟨BoundedContinuousFunction.mkOfBound ⟨g, hg_cont⟩ C hC, rfl⟩

/-- Canonical `ℝ`-linear equivalence between the Banach space `EuclideanSpace ℝ (Fin n) →ᵇ ℝ` and
its range submodule `boundedContinuousSubmodule n`. -/
@[nolint defsWithUnderscore]
noncomputable def boundedContinuousLinearEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) →ᵇ ℝ) ≃ₗ[ℝ] boundedContinuousSubmodule n :=
  LinearEquiv.ofInjective (boundedContinuousCoeLinearMap n) DFunLike.coe_injective

/-- Coercion of `boundedContinuousLinearEquiv n f` to a function on `ℝⁿ` recovers `⇑f`. -/
@[simp, grind =]
theorem coe_boundedContinuousLinearEquiv (n : ℕ) (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    ((boundedContinuousLinearEquiv n f : boundedContinuousSubmodule n) :
      EuclideanSpace ℝ (Fin n) → ℝ) = ⇑f := by
  rfl

/-- Pointwise evaluation characterization of `boundedContinuousLinearEquiv`. -/
theorem boundedContinuousLinearEquiv_apply (n : ℕ) (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((boundedContinuousLinearEquiv n f : boundedContinuousSubmodule n) :
      EuclideanSpace ℝ (Fin n) → ℝ) x = f x := by
  simp [coe_boundedContinuousLinearEquiv]

/-- Supremum norm on `boundedContinuousSubmodule n` pulled back from the Banach space
`EuclideanSpace ℝ (Fin n) →ᵇ ℝ` as a `Seminorm ℝ (boundedContinuousSubmodule n)`. -/
@[nolint defsWithUnderscore]
noncomputable def boundedContinuousSupNorm (n : ℕ) :
    Seminorm ℝ (boundedContinuousSubmodule n) :=
  Seminorm.of (fun g ↦ ‖(boundedContinuousLinearEquiv n).symm g‖)
    (fun _ _ ↦ by rw [map_add]; exact norm_add_le _ _)
    (fun _ _ ↦ by rw [map_smul, norm_smul])

/-- Evaluation formula for `boundedContinuousSupNorm`. -/
@[simp, grind =]
theorem boundedContinuousSupNorm_apply (n : ℕ) (g : boundedContinuousSubmodule n) :
    boundedContinuousSupNorm n g = ‖(boundedContinuousLinearEquiv n).symm g‖ := by
  rfl

/-- `boundedContinuousSupNorm n` is a definite norm on `boundedContinuousSubmodule n` (vanishing
if and only if `g = 0`). -/
theorem boundedContinuousSupNorm_eq_zero_iff {n : ℕ} {g : boundedContinuousSubmodule n} :
    boundedContinuousSupNorm n g = 0 ↔ g = 0 := by
  rw [boundedContinuousSupNorm_apply, norm_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- Every element of the Banach space `EuclideanSpace ℝ (Fin n) →ᵇ ℝ` is locally uniformly
continuous on `ℝⁿ`, so locally uniformly continuous elements form a dense subset (`Set.univ`). -/
theorem dense_locallyUniformContinuous_boundedContinuousFunction (n : ℕ) :
    Dense {g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ |
      IsLocallyUniformContinuous (g : EuclideanSpace ℝ (Fin n) → ℝ)} := by
  have heq : {g : EuclideanSpace ℝ (Fin n) →ᵇ ℝ |
      IsLocallyUniformContinuous (g : EuclideanSpace ℝ (Fin n) → ℝ)} = Set.univ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact IsLocallyUniformContinuous.of_continuous g.continuous
  rw [heq]
  exact dense_univ

/-- Every element of `boundedContinuousSubmodule n` is locally uniformly continuous on `ℝⁿ`, so
locally uniformly continuous elements are dense with respect to `boundedContinuousSupNorm n`. -/
theorem dense_locallyUniformContinuous_boundedContinuousSubmodule (n : ℕ) :
    @Dense (boundedContinuousSubmodule n)
      ((boundedContinuousSupNorm n).toAddGroupSeminorm.toSeminormedAddCommGroup
        |>.toUniformSpace.toTopologicalSpace)
      {g : boundedContinuousSubmodule n |
        IsLocallyUniformContinuous (g : EuclideanSpace ℝ (Fin n) → ℝ)} := by
  have heq : {g : boundedContinuousSubmodule n |
      IsLocallyUniformContinuous (g : EuclideanSpace ℝ (Fin n) → ℝ)} = Set.univ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact IsLocallyUniformContinuous.of_continuous
      ((mem_boundedContinuousSubmodule_iff.mp g.2).1)
  rw [heq]
  exact @dense_univ (boundedContinuousSubmodule n)
    ((boundedContinuousSupNorm n).toAddGroupSeminorm.toSeminormedAddCommGroup
      |>.toUniformSpace.toTopologicalSpace)

/-- Compactly supported tent function centered at `(k, 0, …, 0) ∈ ℝⁿ` (`n ≥ 1`), used to exhibit an
infinite linearly independent family in `boundedContinuousSubmodule n`. -/
private noncomputable def unitTentAtNat {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (1 - 2 * ‖x - EuclideanSpace.single ⟨0, hn⟩ (k : ℝ)‖)

private theorem unitTentAtNat_mem_boundedContinuousSubmodule {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    unitTentAtNat hn k ∈ boundedContinuousSubmodule n := by
  rw [mem_boundedContinuousSubmodule_iff]
  refine ⟨?_, ?_⟩
  · unfold unitTentAtNat
    exact continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_norm.comp
        (continuous_id.sub continuous_const))))
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hnn : 0 ≤ unitTentAtNat hn k x := le_max_left 0 _
    have hle : unitTentAtNat hn k x ≤ 1 := by
      unfold unitTentAtNat
      have hd_nn : 0 ≤ ‖x - EuclideanSpace.single ⟨0, hn⟩ (k : ℝ)‖ := norm_nonneg _
      exact max_le zero_le_one (by linarith)
    rw [Real.norm_of_nonneg hnn]
    exact hle

/-- For every `n ≥ 1` (in particular for `n = 2`), `boundedContinuousSubmodule n` is genuinely
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_boundedContinuousSubmodule {n : ℕ} (hn : 1 ≤ n) :
    ¬ FiniteDimensional ℝ (boundedContinuousSubmodule n) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e : ℕ → boundedContinuousSubmodule n := fun k ↦
    ⟨unitTentAtNat hn k, unitTentAtNat_mem_boundedContinuousSubmodule hn k⟩
  have heval_same : ∀ k : ℕ, (e k).1 (EuclideanSpace.single i₀ (k : ℝ)) = 1 := by
    intro k
    change max 0 (1 - 2 * ‖EuclideanSpace.single i₀ (k : ℝ) -
      EuclideanSpace.single i₀ (k : ℝ)‖) = 1
    simp
  have heval_ne : ∀ {k m : ℕ}, k ≠ m → (e k).1 (EuclideanSpace.single i₀ (m : ℝ)) = 0 := by
    intro k m hkm
    change max 0 (1 - 2 * ‖EuclideanSpace.single i₀ (m : ℝ) -
      EuclideanSpace.single i₀ (k : ℝ)‖) = 0
    have hdiff : EuclideanSpace.single i₀ (m : ℝ) - EuclideanSpace.single i₀ (k : ℝ) =
        EuclideanSpace.single i₀ ((m : ℝ) - (k : ℝ)) := by
      ext j
      simp [EuclideanSpace.single, PiLp.single_apply]
      split_ifs <;> ring
    have hnorm : ‖EuclideanSpace.single i₀ ((m : ℝ) - (k : ℝ))‖ = |(m : ℝ) - (k : ℝ)| := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    have habs : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
      have hne_int : (m : ℤ) ≠ (k : ℤ) := fun h ↦ hkm (Int.ofNat.inj h).symm
      have habs_int : (1 : ℤ) ≤ |(m : ℤ) - (k : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr hne_int)
      exact_mod_cast habs_int
    rw [hdiff, hnorm]
    exact max_eq_left (by linarith)
  have hlin : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s c hsum m hms
    have hat := congr_fun (congr_arg Subtype.val hsum) (EuclideanSpace.single i₀ (m : ℝ))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hat
    rw [Finset.sum_eq_single m
      (fun k _ hkm ↦ by rw [heval_ne hkm, mul_zero])
      (fun hm_not ↦ absurd hms hm_not), heval_same m, mul_one] at hat
    exact hat
  intro hfin
  exact hlin.finite.false

/-- For every `n ≥ 1` (in particular for `n = 2`), the Banach space
`EuclideanSpace ℝ (Fin n) →ᵇ ℝ` of bounded continuous functions on `ℝⁿ` is infinite-dimensional
over `ℝ`. -/
theorem not_finiteDimensional_boundedContinuousFunction {n : ℕ} (hn : 1 ≤ n) :
    ¬ FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) →ᵇ ℝ) := by
  intro
  exact not_finiteDimensional_boundedContinuousSubmodule hn
    (LinearEquiv.finiteDimensional (boundedContinuousLinearEquiv n))

/-- **Concrete `ℝ²` Gaussian + Banach-space benchmark for conformal Onsager–Machlup
approximation.** On `EuclideanSpace ℝ (Fin 2)` with the Gaussian measure `e^{-‖x‖² / 2} λ` and the
infinite-dimensional Banach space `EuclideanSpace ℝ (Fin 2) →ᵇ ℝ`, every bounded continuous target
`h` and tolerance `ε > 0` admit a locally uniformly continuous conformal potential `U` and a
bounded continuous Onsager–Machlup functional `OM` satisfying `‖OM - h‖ < ε`. -/
theorem gaussian2D_conformal_onsagerMachlup_approx_benchmark
    (h : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : EuclideanSpace ℝ (Fin 2) → ℝ, ∃ hU : IsLocallyUniformContinuous U,
      ∃ OM : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ,
        IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
          (reweightMeasure MeasureTheory.volume gaussianPotential2D) Set.univ
          (OM : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
        ‖OM - h‖ < ε :=
  exists_conformal_onsagerMachlup_approx_euclidean continuous_gaussianPotential2D
    (dense_locallyUniformContinuous_boundedContinuousFunction 2) h hε

/-- **Concrete `ℝ²` Gaussian + `boundedContinuousSubmodule 2` benchmark for conformal
Onsager–Machlup approximation.** Every `h ∈ boundedContinuousSubmodule 2` and `ε > 0` admit a
locally uniformly continuous conformal potential `U` and `OM ∈ boundedContinuousSubmodule 2` within
supremum distance `boundedContinuousSupNorm 2 (OM - h) < ε`. -/
theorem gaussian2D_conformal_onsagerMachlup_approx_submodule_benchmark
    (h : boundedContinuousSubmodule 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : EuclideanSpace ℝ (Fin 2) → ℝ, ∃ hU : IsLocallyUniformContinuous U,
      ∃ OM : boundedContinuousSubmodule 2,
        IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
          (reweightMeasure MeasureTheory.volume gaussianPotential2D) Set.univ
          (OM : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
        boundedContinuousSupNorm 2 (OM - h) < ε :=
  exists_conformal_onsagerMachlup_approx_euclidean_seminorm continuous_gaussianPotential2D
    (boundedContinuousSupNorm 2) (dense_locallyUniformContinuous_boundedContinuousSubmodule 2)
    h hε

/-- **Concrete `ℝ²` Gaussian joint metric-measure reweighting benchmark.** On `ℝ²` with baseline
Gaussian measure `e^{-‖x‖² / 2} λ` and any bounded continuous conformal and measure potentials
`U, V ∈ boundedContinuousSubmodule 2`, `(ℝ², e^{-U} d₀, e^{-V} (e^{-‖x‖² / 2} λ))` has
Onsager–Machlup functional `x ↦ ‖x‖ ^ 2 / 2 - 2 * U x + V x` on `Set.univ`. -/
theorem gaussian2D_powerSmallBall_reweight_benchmark
    (U V : boundedContinuousSubmodule 2) :
    IsOnsagerMachlupWith
      (conformalMetricSpace
        (IsLocallyUniformContinuous.of_continuous
          (mem_boundedContinuousSubmodule_iff.mp U.2).1).continuous)
      (reweightMeasure (reweightMeasure MeasureTheory.volume gaussianPotential2D) V.1) Set.univ
      (gaussianPotential2D - (2 : ℝ) • U.1 + V.1) :=
  isOnsagerMachlupWith_conformal_of_powerSmallBall
    (isOnsagerMachlupOn_euclidean_reweight continuous_gaussianPotential2D)
    (IsLocallyUniformContinuous.of_continuous (mem_boundedContinuousSubmodule_iff.mp U.2).1)
    (IsLocallyUniformContinuous.of_continuous (mem_boundedContinuousSubmodule_iff.mp V.2).1)
    (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
    (hasPowerSmallBallAt_euclidean_reweight continuous_gaussianPotential2D 0)

/-- **Concrete `ℝ²` Gaussian uniformization benchmark.** On `EuclideanSpace ℝ (Fin 2)`, the
conformal metric `e^{-‖x‖² / 4} d₀` (`U(x) = gaussianPotential2D x / 2 = ‖x‖² / 4`) uniformizes the
two-dimensional Gaussian measure `e^{-‖x‖² / 2} λ`, giving Onsager–Machlup functional `0` on all of
`ℝ²`. -/
theorem gaussian2D_uniformization_benchmark :
    IsOnsagerMachlupWith
      (conformalMetricSpace
        (((IsLocallyUniformContinuous.of_continuous continuous_gaussianPotential2D).div_const
          (2 : ℝ)).continuous))
      (reweightMeasure MeasureTheory.volume gaussianPotential2D) Set.univ 0 :=
  isOnsagerMachlupWith_uniformization_euclidean (by decide : 1 ≤ 2) continuous_gaussianPotential2D

end Papers.arxiv_2510_10591
end
