module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin David Shaffer, Brooks Kinch,
   Joseph Klobusicky, M. Ani Hsieh, Nathaniel Trask, "Physics-informed sensor coverage through
   structure preserving machine learning", arXiv:2509.10363 (v1),
   https://arxiv.org/abs/2509.10363v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Geometry.Euclidean.VoronoiDomainCell
public import Papers.arxiv_2509_10363.StructurePreservingModel

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Source Localization Convergence under Continuous Lloyd Dynamics

Exponential source-localization convergence of continuous Lloyd sensor trajectories on planar
domains from Shaffer, Kinch, Klobusicky, Hsieh, and Trask (`arXiv:2509.10363v1`, Section 5.8 and
Appendix D) under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2509_10363`:
* `closedDomainVoronoiCell`, `minSensorDist`, `voronoiCellCentroid`,
  `IsContinuousLloydTrajectory`, and their measurability, convexity, continuity, and Dirac APIs.
* `cot_eq_of_law_of_sines`, `radial_rate_eq_and_le_of_law_of_sines`,
  `hasDerivAt_norm_sub_source_le`, `minSensorDist_le_exp_mul_of_centroid_contraction`,
  `minSensorDist_le_exp_mul_of_global_centroid_contraction`.
* `centroid_dist_le_of_lipbound`, `source_convergence_of_contractive_centroids`,
  `counterexample_thm_conv_without_initial_bound`,
  `exists_two_sensor_contractive_convergence_witness`.

## Source correspondence & errata

* `methods.tex` and
  `sensor_convergence.tex`.
* Theorem 5.4 (`\label{thm:conv}`, `methods.tex:447-466`) states Condition 2 locally on
  `m₁, m₂ < m_c` while omitting `m(0) < m_c` (which is used in `sensor_convergence.tex:39`);
  `counterexample_thm_conv_without_initial_bound` proves `m(0) < m_c` is necessary, and
  `source_convergence_of_contractive_centroids` includes it.
-/

public section

namespace Papers.arxiv_2509_10363

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-! ### Closed Domain Voronoi Cells, Minimal Sensor Distance & Continuous Lloyd Trajectories -/

/-- Closed domain-restricted Voronoi cell $V_i(X) = \Omega \cap \mathrm{Pow}(X, 0, i)$. -/
noncomputable def closedDomainVoronoiCell (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Ω ∩ Metric.powerCell X 0 i

/-- Definitional unfolding of `closedDomainVoronoiCell`. -/
lemma closedDomainVoronoiCell_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    closedDomainVoronoiCell Ω X i = Ω ∩ Metric.powerCell X 0 i := by rfl

/-- Distance-inequality membership characterization of `closedDomainVoronoiCell`. -/
@[simp, grind =]
lemma mem_closedDomainVoronoiCell_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedDomainVoronoiCell Ω X i ↔ p ∈ Ω ∧ ∀ j : Fin N, dist p (X i) ≤ dist p (X j) := by
  simp only [closedDomainVoronoiCell, Set.mem_inter_iff, Metric.mem_powerCell_iff, Pi.zero_apply,
    Metric.laguerrePower_zero, sq_le_sq₀ dist_nonneg dist_nonneg]

/-- Borel measurability of `closedDomainVoronoiCell` when `Ω` is measurable. -/
theorem measurableSet_closedDomainVoronoiCell {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    MeasurableSet (closedDomainVoronoiCell Ω X i) :=
  hΩ.inter (Metric.measurableSet_powerCell X 0 i)

/-- Convexity of `closedDomainVoronoiCell` when `Ω` is convex. -/
theorem convex_closedDomainVoronoiCell {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Convex ℝ Ω)
    {N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    Convex ℝ (closedDomainVoronoiCell Ω X i) := hΩ.inter (Metric.convex_powerCell X 0 i)

/-- Index-swap bridge to `Metric.domainVoronoiCell Ω (X ∘ Equiv.swap 0 i) 0`. -/
theorem closedDomainVoronoiCell_eq_domainVoronoiCell_swap (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {N : ℕ} [NeZero N] (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    closedDomainVoronoiCell Ω X i =
      Metric.domainVoronoiCell Ω (X ∘ Equiv.swap ⟨0, NeZero.pos N⟩ i) ⟨0, NeZero.pos N⟩ :=
  (Metric.domainVoronoiCell_swap_zero_eq_inter_powerCell Ω X i).symm

/-- On convex `Ω`, `closedDomainVoronoiCell` agrees with the `domainGeodesicDist` Voronoi cell. -/
theorem closedDomainVoronoiCell_eq_geodesic_of_convex {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Convex ℝ Ω) {N : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hX : ∀ j : Fin N, X j ∈ Ω) (i : Fin N) :
    closedDomainVoronoiCell Ω X i =
      {p ∈ Ω | ∀ j : Fin N, domainGeodesicDist Ω p (X i) ≤ domainGeodesicDist Ω p (X j)} := by
  ext p; simp only [mem_closedDomainVoronoiCell_iff, Set.mem_sep_iff]
  exact and_congr_right fun hp ↦ forall_congr' fun j ↦ by
    rw [domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hp) (subset_closure (hX i)),
      domainGeodesicDist_eq_dist_of_convex hΩ (subset_closure hp) (subset_closure (hX j))]

/-- Minimal Euclidean distance $m(X) = \min_i \|X_i - x^*\|$ from any sensor to $x^*$. -/
noncomputable def minSensorDist {N : ℕ} [NeZero N] (x_star : EuclideanSpace ℝ (Fin 2))
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ ‖X i - x_star‖)

/-- Definitional unfolding of `minSensorDist`. -/
lemma minSensorDist_def {N : ℕ} [NeZero N] (x_star : EuclideanSpace ℝ (Fin 2))
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) : minSensorDist x_star X =
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ ‖X i - x_star‖) := by rfl

/-- Nonnegativity of `minSensorDist`. -/
theorem minSensorDist_nonneg {N : ℕ} [NeZero N] (x_star : EuclideanSpace ℝ (Fin 2))
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) : 0 ≤ minSensorDist x_star X :=
  Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ norm_nonneg _

/-- `minSensorDist x_star X` is at most `‖X i - x_star‖` for every sensor `i`. -/
theorem minSensorDist_le {N : ℕ} [NeZero N] (x_star : EuclideanSpace ℝ (Fin 2))
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) :
    minSensorDist x_star X ≤ ‖X i - x_star‖ := Finset.inf'_le _ (Finset.mem_univ i)

/-- Greatest-lower-bound characterization of `minSensorDist`. -/
theorem le_minSensorDist_iff {N : ℕ} [NeZero N] {x_star : EuclideanSpace ℝ (Fin 2)}
    {X : Fin N → EuclideanSpace ℝ (Fin 2)} {c : ℝ} :
    c ≤ minSensorDist x_star X ↔ ∀ i : Fin N, c ≤ ‖X i - x_star‖ := by simp [minSensorDist_def]

/-- Existence of a minimizing sensor achieving `‖X i - x_star‖ = minSensorDist x_star X`. -/
theorem exists_norm_sub_eq_minSensorDist {N : ℕ} [NeZero N] (x_star : EuclideanSpace ℝ (Fin 2))
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ∃ i : Fin N, ‖X i - x_star‖ = minSensorDist x_star X :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i : Fin N ↦ ‖X i - x_star‖
  ⟨i, hi.symm⟩

/-- `minSensorDist x_star X = 0` iff at least one sensor coincides with `x_star`. -/
@[simp, grind =]
theorem minSensorDist_eq_zero_iff {N : ℕ} [NeZero N] {x_star : EuclideanSpace ℝ (Fin 2)}
    {X : Fin N → EuclideanSpace ℝ (Fin 2)} :
    minSensorDist x_star X = 0 ↔ ∃ i : Fin N, X i = x_star := by
  refine ⟨fun h0 ↦ ?_, fun ⟨i, hi⟩ ↦ le_antisymm ?_ (minSensorDist_nonneg x_star X)⟩
  · obtain ⟨i, hi⟩ := exists_norm_sub_eq_minSensorDist x_star X
    rw [h0, norm_eq_zero, sub_eq_zero] at hi; exact ⟨i, hi⟩
  · simpa [hi] using minSensorDist_le x_star X i

/-- Minimizing sensors contain `x_star ∈ Ω` in their `closedDomainVoronoiCell`. -/
theorem mem_closedDomainVoronoiCell_of_norm_sub_eq_minSensorDist
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {x_star : EuclideanSpace ℝ (Fin 2)}
    (hx_star : x_star ∈ Ω) {N : ℕ} [NeZero N] {X : Fin N → EuclideanSpace ℝ (Fin 2)}
    {i : Fin N} (hi : ‖X i - x_star‖ = minSensorDist x_star X) :
    x_star ∈ closedDomainVoronoiCell Ω X i :=
  mem_closedDomainVoronoiCell_iff.mpr ⟨hx_star, fun j ↦ by
    simpa only [dist_comm x_star, dist_eq_norm, hi] using minSensorDist_le x_star X j⟩

private lemma continuous_finset_inf'_apply {Y ι : Type*} [TopologicalSpace Y] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Y → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ s.inf' hs fun i ↦ f i y) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ ht ih => simpa only [Finset.inf'_cons ht] using
      (hf a (Finset.mem_cons_self a t)).inf (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of `minSensorDist x_star` on `Fin N → EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_minSensorDist {N : ℕ} [NeZero N] (x_star : EuclideanSpace ℝ (Fin 2)) :
    Continuous (minSensorDist x_star : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ) :=
  continuous_finset_inf'_apply Finset.univ_nonempty fun i _ ↦
    ((continuous_apply i).sub continuous_const).norm

/-- Centroid $c_i(\mu, X) = \mathrm{cent}_\mu(V_i(X), X_i)$ of `closedDomainVoronoiCell Ω X i`. -/
noncomputable def voronoiCellCentroid (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  Metric.cellCentroid μ (closedDomainVoronoiCell Ω X i) (X i)

/-- Definitional unfolding of `voronoiCellCentroid`. -/
lemma voronoiCellCentroid_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) : voronoiCellCentroid Ω μ X i =
      Metric.cellCentroid μ (closedDomainVoronoiCell Ω X i) (X i) := by rfl

/-- Under `Measure.dirac x_star`, a measurable cell containing `x_star` has centroid `x_star`. -/
theorem voronoiCellCentroid_dirac_of_mem {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {x_star : EuclideanSpace ℝ (Fin 2)} {N : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N}
    (hmem : x_star ∈ closedDomainVoronoiCell Ω X i) :
    voronoiCellCentroid Ω (Measure.dirac x_star) X i = x_star := by
  classical
  have hm : (Measure.dirac x_star) (closedDomainVoronoiCell Ω X i) = 1 := by
    simp [Measure.dirac_apply' _ (measurableSet_closedDomainVoronoiCell hΩ X i), hmem]
  rw [voronoiCellCentroid_def, Metric.cellCentroid_of_measure_ne_zero (hm ▸ one_ne_zero),
    MeasureTheory.setIntegral_dirac (fun p ↦ p) x_star (closedDomainVoronoiCell Ω X i)]
  simp [Measure.real, hm, hmem]

private lemma voronoiCellCentroid_dirac_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {x_star : EuclideanSpace ℝ (Fin 2)} {N : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N}
    (hnotMem : x_star ∉ closedDomainVoronoiCell Ω X i) :
    voronoiCellCentroid Ω (Measure.dirac x_star) X i = X i := by
  have hm : (Measure.dirac x_star) (closedDomainVoronoiCell Ω X i) = 0 := by
    simp [Measure.dirac_apply' _ (measurableSet_closedDomainVoronoiCell hΩ X i), hnotMem]
  rw [voronoiCellCentroid_def, Metric.cellCentroid_of_measure_eq_zero hm]

/-- At `X₀ = fun _ ↦ x_star` with `x_star ∈ Ω`, every cell equals `Ω` with centroid `x_star`. -/
theorem voronoiCellCentroid_dirac_const {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {x_star : EuclideanSpace ℝ (Fin 2)} (hx_star : x_star ∈ Ω)
    {N : ℕ} (i : Fin N) : closedDomainVoronoiCell Ω (fun _ : Fin N ↦ x_star) i = Ω ∧
      voronoiCellCentroid Ω (Measure.dirac x_star) (fun _ : Fin N ↦ x_star) i = x_star :=
  have hcell : closedDomainVoronoiCell Ω (fun _ : Fin N ↦ x_star) i = Ω := by ext p; simp
  ⟨hcell, voronoiCellCentroid_dirac_of_mem hΩ (hcell.symm ▸ hx_star)⟩

/-- Continuous-time relaxed Lloyd trajectory $\dot{x}_i(t) = -\alpha(x_i(t) - c_i(\rho(x(t))))$
evolving inside $\Omega$ for $t \ge 0$. -/
def IsContinuousLloydTrajectory (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ}
    (ρ : (Fin N → EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2)))
    (α : ℝ) (x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ t, 0 ≤ t → ∀ i : Fin N, x t i ∈ Ω) ∧ ∀ t, 0 ≤ t → ∀ i : Fin N,
    HasDerivAt (fun s ↦ x s i) (-α • (x t i - voronoiCellCentroid Ω (ρ (x t)) (x t) i)) t

/-- Equivalence unfolding `IsContinuousLloydTrajectory`. -/
@[simp, grind =]
lemma isContinuousLloydTrajectory_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {ρ : (Fin N → EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2))}
    {α : ℝ} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} :
    IsContinuousLloydTrajectory Ω ρ α x ↔
      (∀ t, 0 ≤ t → ∀ i : Fin N, x t i ∈ Ω) ∧ ∀ t, 0 ≤ t → ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (-α • (x t i - voronoiCellCentroid Ω (ρ (x t)) (x t) i)) t :=
  Iff.rfl

/-! ### Planar Law of Sines, Cotangent Identity, Radial Derivative & Contraction ODE -/

/-- Planar law-of-sines cotangent identity for $\sin\theta = \ell\sin(\pi - \theta^* - \theta)$. -/
theorem cot_eq_of_law_of_sines {θ θ_star ℓ : ℝ}
    (hsin : Real.sin θ = ℓ * Real.sin (Real.pi - θ_star - θ))
    (hθ : Real.sin θ ≠ 0) (hθ_star : ℓ * Real.sin θ_star ≠ 0) :
    Real.cos θ / Real.sin θ = (1 - ℓ * Real.cos θ_star) / (ℓ * Real.sin θ_star) := by
  have hexp : Real.sin θ = ℓ * (Real.sin θ_star * Real.cos θ + Real.cos θ_star * Real.sin θ) := by
    simpa only [sub_sub, Real.sin_pi_sub, Real.sin_add] using hsin
  rw [div_eq_div_iff hθ hθ_star]; linarith

/-- Planar law-of-sines radial velocity identity and upper bound when $0 \le \ell \le r$. -/
theorem radial_rate_eq_and_le_of_law_of_sines {θ θ_star ℓ r α a m : ℝ}
    (hsin : Real.sin θ = ℓ * Real.sin (Real.pi - θ_star - θ))
    (hθ : Real.sin θ ≠ 0) (ha : a = (ℓ * Real.sin θ_star / Real.sin θ) * m)
    (hα : 0 ≤ α) (hm : 0 ≤ m) (hℓ_nonneg : 0 ≤ ℓ) (hℓ_le : ℓ ≤ r) :
    -α * a * Real.cos θ = -α * (1 - ℓ * Real.cos θ_star) * m ∧
      -α * a * Real.cos θ ≤ α * (r - 1) * m := by
  have hexp : Real.sin θ = ℓ * (Real.sin θ_star * Real.cos θ + Real.cos θ_star * Real.sin θ) := by
    simpa only [sub_sub, Real.sin_pi_sub, Real.sin_add] using hsin
  have hprod : ℓ * Real.sin θ_star * Real.cos θ = (1 - ℓ * Real.cos θ_star) * Real.sin θ := by
    linarith
  have heq : -α * a * Real.cos θ = -α * (1 - ℓ * Real.cos θ_star) * m := by
    rw [ha, show -α * ((ℓ * Real.sin θ_star / Real.sin θ) * m) * Real.cos θ =
      -α * (((1 - ℓ * Real.cos θ_star) * Real.sin θ) / Real.sin θ) * m by rw [← hprod]; ring,
      mul_div_cancel_right₀ _ hθ]
  have hcos : ℓ * Real.cos θ_star ≤ r :=
    (mul_le_mul_of_nonneg_left (Real.cos_le_one θ_star) hℓ_nonneg).trans (by rwa [mul_one])
  exact ⟨heq, (heq.trans (by ring : _ = α * (-(1 - ℓ * Real.cos θ_star)) * m)).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hα) hm)⟩

/-- Inner-product radial derivative identity and contraction inequality along `-α • (f t₀ - c)`. -/
theorem hasDerivAt_norm_sub_source_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E} {x_star c : E} {α r t₀ : ℝ}
    (hf : HasDerivAt f (-α • (f t₀ - c)) t₀) (hne : f t₀ ≠ x_star)
    (hα : 0 ≤ α) (hc : ‖c - x_star‖ ≤ r * ‖f t₀ - x_star‖) :
    HasDerivAt (fun s ↦ ‖f s - x_star‖)
        (⟪f t₀ - x_star, -α • (f t₀ - c)⟫_ℝ / ‖f t₀ - x_star‖) t₀ ∧
      ⟪f t₀ - x_star, -α • (f t₀ - c)⟫_ℝ / ‖f t₀ - x_star‖ ≤
        α * (r - 1) * ‖f t₀ - x_star‖ := by
  set u : E := f t₀ - x_star; set v : E := c - x_star
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hg : HasDerivAt (fun s ↦ f s - x_star) (-α • (f t₀ - c)) t₀ := hf.sub_const x_star
  have hinner : HasDerivAt (fun s ↦ ⟪f s - x_star, f s - x_star⟫_ℝ)
      (2 * ⟪u, -α • (f t₀ - c)⟫_ℝ) t₀ := by
    convert hg.inner ℝ hg using 1; rw [real_inner_comm (-α • (f t₀ - c)) u]; ring
  have hnorm : HasDerivAt (fun s ↦ ‖f s - x_star‖) (⟪u, -α • (f t₀ - c)⟫_ℝ / ‖u‖) t₀ := by
    have hsqrt := (Real.hasDerivAt_sqrt
      (by rw [real_inner_self_eq_norm_sq]; positivity)).comp t₀ hinner
    have hcomp : ((fun y ↦ Real.sqrt y) ∘ fun s ↦ ⟪f s - x_star, f s - x_star⟫_ℝ) =
        fun s ↦ ‖f s - x_star‖ := funext fun _ ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
    rw [hcomp] at hsqrt; convert hsqrt using 1
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq hu_pos.le]; field_simp [hu_pos.ne']
  refine ⟨hnorm, (div_le_iff₀ hu_pos).mpr ?_⟩
  have hcs : ⟪u, v⟫_ℝ ≤ r * ‖u‖ ^ 2 :=
    (real_inner_le_norm u v).trans ((mul_le_mul_of_nonneg_left hc hu_pos.le).trans_eq (by ring))
  rw [show f t₀ - c = u - v by simp [u, v], real_inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq]
  nlinarith

private lemma neBot_atTop_inf_principal_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    (Filter.atTop ⊓ Filter.principal A).NeBot := by
  rw [← Filter.frequently_iff_neBot]; by_contra hnot; rw [Filter.not_frequently] at hnot
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hnot
  refine hA ((Finset.finite_toSet (Finset.range N₀)).subset fun n hn ↦ ?_)
  rw [Finset.mem_coe, Finset.mem_range]; exact lt_of_not_ge fun hge ↦ hN₀ n hge hn

/-- **Core centering-contraction ODE convergence theorem**: exponential decay
`m(t) ≤ exp(α (r - 1) t) m(0)` and `m(t) → 0` under `m(0) < m_c` and local contractive centering.
-/
theorem minSensorDist_le_exp_mul_of_centroid_contraction {N : ℕ} [NeZero N]
    {x_star : EuclideanSpace ℝ (Fin 2)} {α r m_c : ℝ}
    {x c_traj : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} (hα : 0 < α) (hr : r < 1)
    (hderiv : ∀ t, 0 ≤ t → ∀ i : Fin N,
      HasDerivAt (fun s ↦ x s i) (-α • (x t i - c_traj t i)) t)
    (hm₀ : minSensorDist x_star (x 0) < m_c)
    (hcontr : ∀ t (i : Fin N), 0 ≤ t → 0 < minSensorDist x_star (x t) →
      minSensorDist x_star (x t) < m_c → ‖x t i - x_star‖ = minSensorDist x_star (x t) →
      ‖c_traj t i - x_star‖ ≤ r * minSensorDist x_star (x t)) :
    (∀ t, 0 ≤ t →
      minSensorDist x_star (x t) ≤ Real.exp (α * (r - 1) * t) * minSensorDist x_star (x 0)) ∧
      Filter.Tendsto (fun t ↦ minSensorDist x_star (x t)) Filter.atTop (nhds 0) := by
  set m : ℝ → ℝ := fun t ↦ minSensorDist x_star (x t); set k : ℝ := α * (1 - r)
  have hk_pos : 0 < k := mul_pos hα (sub_pos.mpr hr)
  have hm0_nn : 0 ≤ m 0 := minSensorDist_nonneg x_star (x 0)
  have hm_cont (t : ℝ) (ht : 0 ≤ t) : ContinuousAt m t :=
    (continuous_minSensorDist x_star).continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ (hderiv t ht i).continuousAt)
  have hbound : ∀ T, 0 ≤ T → m T ≤ Real.exp (α * (r - 1) * T) * m 0 := by
    intro T hT
    have heps : ∀ ε, 0 < ε → m 0 + ε < m_c → m T < m 0 * Real.exp (-k * T) + ε := by
      intro ε hε_pos hε_lt
      let U : ℝ → ℝ := fun t ↦ m 0 * Real.exp (-k * t) + ε * Real.exp (-(k / 2) * t)
      have hU_deriv (t : ℝ) : HasDerivAt U
          (-k * (m 0 * Real.exp (-k * t)) - (k / 2) * (ε * Real.exp (-(k / 2) * t))) t := by
        convert (((hasDerivAt_id' t).const_mul (-k)).exp.const_mul (m 0)).fun_add
          (((hasDerivAt_id' t).const_mul (-(k / 2))).exp.const_mul ε) using 1; ring
      have hU_cont : Continuous U :=
        continuous_iff_continuousAt.mpr fun t ↦ (hU_deriv t).continuousAt
      have hU_pos (t : ℝ) : 0 < U t := add_pos_of_nonneg_of_pos
        (mul_nonneg hm0_nn (Real.exp_pos _).le) (mul_pos hε_pos (Real.exp_pos _))
      have hU_lt_mc (t : ℝ) (ht : 0 ≤ t) : U t < m_c :=
        (add_le_add (mul_le_of_le_one_right hm0_nn (Real.exp_le_one_iff.mpr (by nlinarith)))
          (mul_le_of_le_one_right hε_pos.le (Real.exp_le_one_iff.mpr (by nlinarith)))).trans_lt
          hε_lt
      have hmT_lt_UT : m T < U T := by
        by_contra hge_neg
        let S : Set ℝ := {t ∈ Set.Icc 0 T | U t ≤ m t}
        have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
        have hS_closed : IsClosed S := by
          have hdiff : ContinuousOn (fun t ↦ m t - U t) (Set.Icc 0 T) :=
            ContinuousOn.sub (fun t ht ↦ (hm_cont t ht.1).continuousWithinAt) hU_cont.continuousOn
          exact (show S = Set.Icc 0 T ∩ (fun t ↦ m t - U t) ⁻¹' Set.Ici 0 by
            ext t; simp [S, sub_nonneg]) ▸
              hdiff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        set t₀ : ℝ := sInf S
        have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, not_lt.mp hge_neg⟩ hS_bdd
        have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
          have hU0 : U 0 ≤ m 0 := h0 ▸ ht₀_mem.2
          simp only [U, mul_zero, Real.exp_zero, mul_one] at hU0; linarith
        let seq : ℕ → ℝ := fun n ↦ t₀ - t₀ / ((n : ℝ) + 2)
        have hseq_bounds (n : ℕ) : 0 ≤ seq n ∧ seq n < t₀ := by
          have h1 : 0 < t₀ / ((n : ℝ) + 2) := div_pos ht₀_pos (by positivity)
          have h2 : t₀ / ((n : ℝ) + 2) ≤ t₀ / 2 := div_le_div_of_nonneg_left ht₀_pos.le
            (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact ⟨by linarith, by linarith⟩
        have hseq_lt_U (n : ℕ) : m (seq n) < U (seq n) :=
          lt_of_not_ge fun hle ↦ not_le_of_gt (hseq_bounds n).2
            (csInf_le hS_bdd ⟨⟨(hseq_bounds n).1, (hseq_bounds n).2.le.trans ht₀_mem.1.2⟩, hle⟩)
        have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds t₀) := by
          simpa [seq] using (tendsto_const_nhds (x := t₀)).sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hmt₀_eq : m t₀ = U t₀ := le_antisymm
          (le_of_tendsto_of_tendsto ((hm_cont t₀ ht₀_pos.le).tendsto.comp hseq_tendsto)
            (hU_cont.continuousAt.tendsto.comp hseq_tendsto)
            (Filter.Eventually.of_forall fun n ↦ (hseq_lt_U n).le)) ht₀_mem.2
        let idx : ℕ → Fin N := fun n ↦
          (exists_norm_sub_eq_minSensorDist x_star (x (seq n))).choose
        have hidx (n : ℕ) : ‖x (seq n) (idx n) - x_star‖ = m (seq n) :=
          (exists_norm_sub_eq_minSensorDist x_star (x (seq n))).choose_spec
        obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
        set A : Set ℕ := idx ⁻¹' {i₀}; let L : Filter ℕ := Filter.atTop ⊓ Filter.principal A
        have : L.NeBot := neBot_atTop_inf_principal_of_infinite (Set.infinite_coe_iff.mp hi₀_inf)
        have hseq_L : Filter.Tendsto seq L (nhds t₀) := hseq_tendsto.mono_left inf_le_left
        have hA_mem : A ∈ L := Filter.mem_inf_of_right (Filter.mem_principal_self A)
        have hnorm_t₀ : ‖x t₀ i₀ - x_star‖ = m t₀ := by
          have hxc := (((hderiv t₀ ht₀_pos.le i₀).continuousAt).sub
            (continuousAt_const (y := x_star))).norm
          refine tendsto_nhds_unique (hxc.tendsto.comp hseq_L)
            (((hm_cont t₀ ht₀_pos.le).tendsto.comp hseq_L).congr' ?_)
          filter_upwards [hA_mem] with n hn
          exact ((show idx n = i₀ by simpa [A] using hn) ▸ hidx n).symm
        have hmt₀_pos : 0 < m t₀ := (hU_pos t₀).trans_eq hmt₀_eq.symm
        have hne_star : x t₀ i₀ ≠ x_star := fun heq ↦ by
          rw [heq, sub_self, norm_zero] at hnorm_t₀; linarith
        have hc_bound : ‖c_traj t₀ i₀ - x_star‖ ≤ r * ‖x t₀ i₀ - x_star‖ := by
          rw [hnorm_t₀]
          exact hcontr t₀ i₀ ht₀_pos.le hmt₀_pos
            (hmt₀_eq.trans_lt (hU_lt_mc t₀ ht₀_pos.le)) hnorm_t₀
        obtain ⟨hd_norm, hd_le⟩ :=
          hasDerivAt_norm_sub_source_le (hderiv t₀ ht₀_pos.le i₀) hne_star hα.le hc_bound
        let g : ℝ → ℝ := fun s ↦ ‖x s i₀ - x_star‖ - U s
        set g' : ℝ := ⟪x t₀ i₀ - x_star, -α • (x t₀ i₀ - c_traj t₀ i₀)⟫_ℝ / ‖x t₀ i₀ - x_star‖ -
          (-k * (m 0 * Real.exp (-k * t₀)) - (k / 2) * (ε * Real.exp (-(k / 2) * t₀)))
        have hg'_neg : g' < 0 := by
          have hp : 0 < (k / 2) * (ε * Real.exp (-(k / 2) * t₀)) :=
            mul_pos (half_pos hk_pos) (mul_pos hε_pos (Real.exp_pos _))
          have h1 := hd_le.trans_eq (by rw [hnorm_t₀, hmt₀_eq]; ring : _ = -k * U t₀)
          dsimp only [g', U] at h1 ⊢; linarith
        have hgt₀ : g t₀ = 0 := by simp [g, hnorm_t₀, hmt₀_eq]
        have hslope_tendsto : Filter.Tendsto (fun n ↦ slope g t₀ (seq n)) L (nhds g') :=
          (hasDerivAt_iff_tendsto_slope.mp (hd_norm.sub (hU_deriv t₀))).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_L
              (Filter.Eventually.of_forall fun n ↦ (hseq_bounds n).2.ne))
        have hslope_nonneg : ∀ᶠ n in L, 0 ≤ slope g t₀ (seq n) := by
          filter_upwards [hA_mem] with n hn
          have hni : idx n = i₀ := by simpa [A] using hn
          have hgn : g (seq n) < 0 := by simp only [g, ← hni, hidx n]; linarith [hseq_lt_U n]
          rw [slope_def_field, hgt₀, sub_zero]
          exact div_nonneg_of_nonpos hgn.le (sub_nonpos.mpr (hseq_bounds n).2.le)
        linarith [ge_of_tendsto hslope_tendsto hslope_nonneg]
      linarith [mul_le_of_le_one_right hε_pos.le
        (Real.exp_le_one_iff.mpr (by nlinarith : -(k / 2) * T ≤ 0))]
    by_contra hgt_neg; have hgt := not_le.mp hgt_neg
    set b : ℝ := Real.exp (α * (r - 1) * T) * m 0
    have hb_eq : m 0 * Real.exp (-k * T) = b := by
      simp only [b, k, mul_comm (m 0)]; congr 2; ring
    have hlt := heps (min ((m_c - m 0) / 2) ((m T - b) / 2)) (lt_min (by linarith) (by linarith))
      (by linarith [min_le_left ((m_c - m 0) / 2) ((m T - b) / 2)])
    linarith [hb_eq, min_le_right ((m_c - m 0) / 2) ((m T - b) / 2)]
  refine ⟨hbound, squeeze_zero' (Filter.Eventually.of_forall fun t ↦
    minSensorDist_nonneg x_star (x t)) ((Filter.eventually_ge_atTop 0).mono hbound) ?_⟩
  simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg
    (mul_neg_of_pos_of_neg hα (sub_neg.mpr hr)))).mul_const (m 0)

/-- Global specialization of `minSensorDist_le_exp_mul_of_centroid_contraction` when the
contractive centroid bound holds for all `t ≥ 0` with `0 < minSensorDist x_star (x t)`. -/
theorem minSensorDist_le_exp_mul_of_global_centroid_contraction {N : ℕ} [NeZero N]
    {x_star : EuclideanSpace ℝ (Fin 2)} {α r : ℝ}
    {x c_traj : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} (hα : 0 < α) (hr : r < 1)
    (hderiv : ∀ t, 0 ≤ t → ∀ i : Fin N,
      HasDerivAt (fun s ↦ x s i) (-α • (x t i - c_traj t i)) t)
    (hcontr : ∀ t (i : Fin N), 0 ≤ t → 0 < minSensorDist x_star (x t) →
      ‖x t i - x_star‖ = minSensorDist x_star (x t) →
      ‖c_traj t i - x_star‖ ≤ r * minSensorDist x_star (x t)) :
    (∀ t, 0 ≤ t →
      minSensorDist x_star (x t) ≤ Real.exp (α * (r - 1) * t) * minSensorDist x_star (x 0)) ∧
      Filter.Tendsto (fun t ↦ minSensorDist x_star (x t)) Filter.atTop (nhds 0) :=
  minSensorDist_le_exp_mul_of_centroid_contraction (m_c := minSensorDist x_star (x 0) + 1) hα hr
    hderiv (lt_add_one _) fun t i ht hpos _ hi ↦ hcontr t i ht hpos hi

/-! ### Local Exponential Source Convergence under Contractive Centroid Bounds -/

/-- Derivation of the source-centering bound `‖c_i(ρ(X)) - x*‖ ≤ r m(X)` from Dirac collapse at
`m = 0` and local Lipschitz centroid contraction on `m < m_c`. -/
theorem centroid_dist_le_of_lipbound {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {x_star : EuclideanSpace ℝ (Fin 2)} (hx_star : x_star ∈ Ω)
    {N : ℕ} [NeZero N]
    {ρ : (Fin N → EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2))}
    {m_c r : ℝ} (hm_c : 0 < m_c)
    (h_dirac : ∀ X : Fin N → EuclideanSpace ℝ (Fin 2),
      (∀ j, X j ∈ Ω) → minSensorDist x_star X = 0 → ρ X = Measure.dirac x_star)
    (h_lip : ∀ (X₁ X₂ : Fin N → EuclideanSpace ℝ (Fin 2)) (i₁ i₂ : Fin N),
      (∀ j, X₁ j ∈ Ω) → (∀ j, X₂ j ∈ Ω) →
      minSensorDist x_star X₁ < m_c → minSensorDist x_star X₂ < m_c →
      ‖X₁ i₁ - x_star‖ = minSensorDist x_star X₁ →
      ‖X₂ i₂ - x_star‖ = minSensorDist x_star X₂ →
      ‖voronoiCellCentroid Ω (ρ X₁) X₁ i₁ - voronoiCellCentroid Ω (ρ X₂) X₂ i₂‖ ≤
        r * |minSensorDist x_star X₁ - minSensorDist x_star X₂|)
    {X : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N} (hX : ∀ j, X j ∈ Ω)
    (hm : minSensorDist x_star X < m_c) (hi : ‖X i - x_star‖ = minSensorDist x_star X) :
    ‖voronoiCellCentroid Ω (ρ X) X i - x_star‖ ≤ r * minSensorDist x_star X := by
  let X₂ : Fin N → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x_star
  have hm₂ : minSensorDist x_star X₂ = 0 := minSensorDist_eq_zero_iff.mpr ⟨i, rfl⟩
  have hc₂ : voronoiCellCentroid Ω (ρ X₂) X₂ i = x_star := by
    rw [h_dirac X₂ (fun _ ↦ hx_star) hm₂]; exact (voronoiCellCentroid_dirac_const hΩ hx_star i).2
  have hbound := h_lip X X₂ i i hX (fun _ ↦ hx_star) hm (hm₂ ▸ hm_c) hi (by simp [X₂, hm₂])
  rwa [hc₂, hm₂, sub_zero, abs_of_nonneg (minSensorDist_nonneg x_star X)] at hbound

/-- Exponential decay `m(t) ≤ exp(α (r - 1) t) m(0)` and convergence `m(t) → 0` under continuous
Lloyd dynamics, locally contractive centroids, and `m(0) < m_c` (on convex `Ω`,
`closedDomainVoronoiCell` agrees with the geodesic Voronoi cell by
`closedDomainVoronoiCell_eq_geodesic_of_convex`). -/
theorem source_convergence_of_contractive_centroids {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) {x_star : EuclideanSpace ℝ (Fin 2)} (hx_star : x_star ∈ Ω)
    {N : ℕ} [NeZero N]
    {ρ : (Fin N → EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2))}
    {α m_c r : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hm_c : 0 < m_c) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (h_dirac : ∀ X : Fin N → EuclideanSpace ℝ (Fin 2),
      (∀ j, X j ∈ Ω) → minSensorDist x_star X = 0 → ρ X = Measure.dirac x_star)
    (h_lip : ∀ (X₁ X₂ : Fin N → EuclideanSpace ℝ (Fin 2)) (i₁ i₂ : Fin N),
      (∀ j, X₁ j ∈ Ω) → (∀ j, X₂ j ∈ Ω) →
      minSensorDist x_star X₁ < m_c → minSensorDist x_star X₂ < m_c →
      ‖X₁ i₁ - x_star‖ = minSensorDist x_star X₁ →
      ‖X₂ i₂ - x_star‖ = minSensorDist x_star X₂ →
      ‖voronoiCellCentroid Ω (ρ X₁) X₁ i₁ - voronoiCellCentroid Ω (ρ X₂) X₂ i₂‖ ≤
        r * |minSensorDist x_star X₁ - minSensorDist x_star X₂|)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} (hx : IsContinuousLloydTrajectory Ω ρ α x)
    (hm₀ : minSensorDist x_star (x 0) < m_c) :
    (∀ t, 0 ≤ t →
      minSensorDist x_star (x t) ≤ Real.exp (α * (r - 1) * t) * minSensorDist x_star (x 0)) ∧
      Filter.Tendsto (fun t ↦ minSensorDist x_star (x t)) Filter.atTop (nhds 0) :=
  minSensorDist_le_exp_mul_of_centroid_contraction
    (c_traj := fun t i ↦ voronoiCellCentroid Ω (ρ (x t)) (x t) i)
    hα.1 hr.2 hx.2 hm₀ fun t _ ht _ hlt hi ↦
      centroid_dist_le_of_lipbound hΩ hx_star hm_c h_dirac h_lip (hx.1 t ht) hlt hi

/-! ### Initial-Distance Sharpness Counterexample & Joint Two-Sensor Non-Vacuity Witness -/

private lemma norm_planarPoint_zero (a : ℝ) : ‖EuclideanGeometry.planarPoint a 0‖ = |a| := by
  rw [← dist_zero_right, ← EuclideanGeometry.planarPoint_eta 0]
  rw [EuclideanGeometry.dist_planarPoint]; simp [Real.sqrt_sq_eq_abs]

private lemma cellCentroid_unif_of_ae_openRect {A : Set (EuclideanSpace ℝ (Fin 2))}
    {a b c d w : ℝ} (hab : a < b) (hcd : c < d) (hw : 0 < w)
    (hR_sub : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Ioo a b ∧ p 1 ∈ Set.Ioo c d} ⊆ A)
    (hdiff : A \ {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Ioo a b ∧ p 1 ∈ Set.Ioo c d} ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0})
    (s₀ : EuclideanSpace ℝ (Fin 2)) :
    Metric.cellCentroid (volume.withDensity (fun _ ↦ ENNReal.ofReal w)) A s₀ =
      EuclideanGeometry.planarPoint ((a + b) / 2) ((c + d) / 2) := by
  set R_set : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Set.Ioo a b ∧ p 1 ∈ Set.Ioo c d}
  set m_pt := EuclideanGeometry.planarPoint ((a + b) / 2) ((c + d) / 2)
  have hvolR : volume R_set = ENNReal.ofReal ((b - a) * (d - c)) := by
    rw [show R_set = EuclideanGeometry.planarMeasurableEquiv ⁻¹' (Set.Ioo a b ×ˢ Set.Ioo c d) by
        ext p; simp [R_set],
      EuclideanGeometry.volume_preserving_planarMeasurableEquiv.measure_preimage
        (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (sub_pos.mpr hab).le]
  have hvol_lt : volume R_set < ⊤ := hvolR ▸ ENNReal.ofReal_lt_top
  have hmeas : MeasurableSet R_set :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).measurableSet.inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)).measurableSet
  have hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p) R_set volume := by
    refine Integrable.mono'
      (integrableOn_const (hs := hvol_lt.ne) (C := max |a| |b| + max |c| |d|))
      continuous_id.aestronglyMeasurable ((ae_restrict_mem hmeas).mono fun p hp ↦ ?_)
    have hp0 : |p 0| ≤ max |a| |b| := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|,
      hp.1.1], by linarith [le_abs_self b, le_max_right |a| |b|, hp.1.2]⟩
    have hp1 : |p 1| ≤ max |c| |d| := abs_le.mpr ⟨by linarith [neg_abs_le c, le_max_left |c| |d|,
      hp.2.1], by linarith [le_abs_self d, le_max_right |c| |d|, hp.2.2]⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]; simp only [Real.norm_eq_abs]
    exact ⟨by positivity, by nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]⟩
  let T := (Homeomorph.subLeft ((2 : ℝ) • m_pt)).toMeasurableEquiv
  have hT_mp : MeasurePreserving T volume volume :=
    (show (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        (fun q ↦ q + (2 : ℝ) • m_pt) ∘ Neg.neg by ext p; simp [T, sub_eq_neg_add]) ▸
      (measurePreserving_add_right volume ((2 : ℝ) • m_pt)).comp
        (Measure.measurePreserving_neg volume)
  have hT_pre : (Homeomorph.subLeft ((2 : ℝ) • m_pt)) ⁻¹' R_set = R_set := by
    ext p; simp only [Set.mem_preimage, R_set, Set.mem_ofPred, Homeomorph.subLeft_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, m_pt,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
      Set.mem_Ioo]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hpos_area : 0 < (b - a) * (d - c) := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  have hint_eq : ∫ p in R_set, p ∂volume = ((b - a) * (d - c)) • m_pt := by
    have h1 := hT_mp.setIntegral_preimage_emb T.measurableEmbedding (fun p ↦ p) R_set
    simp only [T, Homeomorph.toMeasurableEquiv_coe, hT_pre, Homeomorph.subLeft_apply] at h1
    rw [integral_sub (integrableOn_const (hs := hvol_lt.ne)) hint, setIntegral_const,
      Measure.real, hvolR, ENNReal.toReal_ofReal hpos_area.le] at h1
    ext k; have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) h1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢; linarith
  set μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.withDensity (fun _ ↦ ENNReal.ofReal w)
  have hμ_eq : μ = ENNReal.ofReal w • volume := MeasureTheory.withDensity_const _
  have hae : R_set =ᵐ[volume] A := ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hR_sub],
    measure_mono_null hdiff (EuclideanGeometry.volume_vertical_line 0)⟩
  have hμA : μ A = ENNReal.ofReal (w * ((b - a) * (d - c))) := by
    rw [hμ_eq, smul_apply, smul_eq_mul, ← measure_congr hae, hvolR, ← ENNReal.ofReal_mul hw.le]
  have hμA_ne : μ A ≠ 0 := hμA ▸ (ENNReal.ofReal_pos.mpr (mul_pos hw hpos_area)).ne'
  rw [Metric.cellCentroid_of_measure_ne_zero hμA_ne, Measure.real, hμA,
    ENNReal.toReal_ofReal (mul_nonneg hw.le hpos_area.le), hμ_eq, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal hw.le, ← setIntegral_congr_set hae, hint_eq,
    smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_pos hw hpos_area).ne', one_smul]

private lemma centroid_lip_of_dirac_on_lt {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ω) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω) {N : ℕ} [NeZero N]
    {ρ : (Fin N → EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2))}
    {m_c r : ℝ} (hr : 0 ≤ r) (hρ : ∀ X, minSensorDist 0 X < m_c → ρ X = Measure.dirac 0) :
    ∀ (X₁ X₂ : Fin N → EuclideanSpace ℝ (Fin 2)) (i₁ i₂ : Fin N),
      (∀ j, X₁ j ∈ Ω) → (∀ j, X₂ j ∈ Ω) →
      minSensorDist 0 X₁ < m_c → minSensorDist 0 X₂ < m_c →
      ‖X₁ i₁ - 0‖ = minSensorDist 0 X₁ → ‖X₂ i₂ - 0‖ = minSensorDist 0 X₂ →
      ‖voronoiCellCentroid Ω (ρ X₁) X₁ i₁ - voronoiCellCentroid Ω (ρ X₂) X₂ i₂‖ ≤
        r * |minSensorDist 0 X₁ - minSensorDist 0 X₂| := by
  intro X₁ X₂ i₁ i₂ _ _ hm₁ hm₂ hi₁ hi₂
  rw [hρ X₁ hm₁, hρ X₂ hm₂,
    voronoiCellCentroid_dirac_of_mem hΩ
      (mem_closedDomainVoronoiCell_of_norm_sub_eq_minSensorDist h0 hi₁),
    voronoiCellCentroid_dirac_of_mem hΩ
      (mem_closedDomainVoronoiCell_of_norm_sub_eq_minSensorDist h0 hi₂), sub_self, norm_zero]
  exact mul_nonneg hr (abs_nonneg _)

/-- **Sharpness counterexample without `m(0) < m_c`**: on `Ω = (-2, 2) × (-1, 1)` with
`x_star = 0`, `N = 2` distinct sensors at `(±1, 0)`, `α = 1`, `m_c = 1/2`, and `r = 1/2`, Dirac
collapse at `m = 0`, local Lipschitz centroid contraction on `m < m_c`, and
`IsContinuousLloydTrajectory Ω ρ 1 x` hold, yet `exp(α (r - 1) t) m(0) < m(t)` for all `t > 0`. -/
theorem counterexample_thm_conv_without_initial_bound :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p 0 ∈ Set.Ioo (-2 : ℝ) 2 ∧ p 1 ∈ Set.Ioo (-1 : ℝ) 1}
    let ρ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun X ↦ if minSensorDist 0 X < 1 / 2 then Measure.dirac 0
        else volume.withDensity (fun _ ↦ ENNReal.ofReal (1 / 8))
    let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ![EuclideanGeometry.planarPoint (-1) 0, EuclideanGeometry.planarPoint 1 0]
    IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω ∧
      (∀ X, (∀ j, X j ∈ Ω) → minSensorDist 0 X = 0 → ρ X = Measure.dirac 0) ∧
      (∀ (X₁ X₂ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (i₁ i₂ : Fin 2),
        (∀ j, X₁ j ∈ Ω) → (∀ j, X₂ j ∈ Ω) →
        minSensorDist 0 X₁ < 1 / 2 → minSensorDist 0 X₂ < 1 / 2 →
        ‖X₁ i₁ - 0‖ = minSensorDist 0 X₁ → ‖X₂ i₂ - 0‖ = minSensorDist 0 X₂ →
        ‖voronoiCellCentroid Ω (ρ X₁) X₁ i₁ - voronoiCellCentroid Ω (ρ X₂) X₂ i₂‖ ≤
          (1 / 2 : ℝ) * |minSensorDist 0 X₁ - minSensorDist 0 X₂|) ∧
      IsContinuousLloydTrajectory Ω ρ 1 x ∧ x 0 0 ≠ x 0 1 ∧
      ∀ t, 0 < t →
        Real.exp (1 * (1 / 2 - 1) * t) * minSensorDist 0 (x 0) < minSensorDist 0 (x t) := by
  intro Ω ρ x
  have hΩ_open : IsOpen Ω := (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hΩ_conv : Convex ℝ Ω :=
    ((convex_Ioo (-2 : ℝ) 2).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
      ((convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj 1).toLinearMap)
  have hΩ_bdd : Bornology.IsBounded Ω := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨3, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_iff]; simp only [Real.norm_eq_abs, sq_abs]
    exact ⟨by norm_num, by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := ⟨by simp, by simp⟩
  let X₀ := ![EuclideanGeometry.planarPoint (-1) 0, EuclideanGeometry.planarPoint 1 0]
  have hnorm (i : Fin 2) : ‖X₀ i - 0‖ = 1 := by fin_cases i <;> simp [X₀, norm_planarPoint_zero]
  have hmX₀ : minSensorDist 0 X₀ = 1 := le_antisymm ((minSensorDist_le 0 X₀ 0).trans_eq (hnorm 0))
    (le_minSensorDist_iff.mpr fun i ↦ (hnorm i).ge)
  have hnot_lt : ¬ minSensorDist 0 X₀ < 1 / 2 := by linarith
  have hρX₀ : ρ X₀ = volume.withDensity (fun _ ↦ ENNReal.ofReal (1 / 8)) := by
    simp only [ρ, hnot_lt, ↓reduceIte]
  have hdist01 (p : EuclideanSpace ℝ (Fin 2)) : dist p (X₀ 0) ≤ dist p (X₀ 1) ↔ p 0 ≤ 0 := by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, EuclideanGeometry.dist_sq_eq,
      EuclideanGeometry.dist_sq_eq]
    simp only [X₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hdist10 (p : EuclideanSpace ℝ (Fin 2)) : dist p (X₀ 1) ≤ dist p (X₀ 0) ↔ 0 ≤ p 0 := by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, EuclideanGeometry.dist_sq_eq,
      EuclideanGeometry.dist_sq_eq]
    simp only [X₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hcent0 : voronoiCellCentroid Ω (ρ X₀) X₀ 0 = X₀ 0 := by
    have hc := cellCentroid_unif_of_ae_openRect (A := closedDomainVoronoiCell Ω X₀ 0)
      (a := -2) (b := 0) (c := -1) (d := 1) (w := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (fun p hp ↦ mem_closedDomainVoronoiCell_iff.mpr ⟨⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩,
        Fin.forall_fin_two.mpr ⟨le_rfl, (hdist01 p).mpr hp.1.2.le⟩⟩)
      (fun p ⟨hp, hnot⟩ ↦ by_contra fun hne ↦ by
        rcases mem_closedDomainVoronoiCell_iff.mp hp with ⟨⟨hp0, hp1⟩, hle⟩
        exact hnot ⟨⟨hp0.1, lt_of_le_of_ne ((hdist01 p).mp (hle 1)) hne⟩, hp1⟩) (X₀ 0)
    rw [voronoiCellCentroid_def, hρX₀, hc]; ext k; fin_cases k <;> simp [X₀]
  have hcent1 : voronoiCellCentroid Ω (ρ X₀) X₀ 1 = X₀ 1 := by
    have hc := cellCentroid_unif_of_ae_openRect (A := closedDomainVoronoiCell Ω X₀ 1)
      (a := 0) (b := 2) (c := -1) (d := 1) (w := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
      (fun p hp ↦ mem_closedDomainVoronoiCell_iff.mpr ⟨⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩,
        Fin.forall_fin_two.mpr ⟨(hdist10 p).mpr hp.1.1.le, le_rfl⟩⟩)
      (fun p ⟨hp, hnot⟩ ↦ by_contra fun hne ↦ by
        rcases mem_closedDomainVoronoiCell_iff.mp hp with ⟨⟨hp0, hp1⟩, hle⟩
        exact hnot ⟨⟨lt_of_le_of_ne ((hdist10 p).mp (hle 0)) (Ne.symm hne), hp0.2⟩, hp1⟩) (X₀ 1)
    rw [voronoiCellCentroid_def, hρX₀, hc]; ext k; fin_cases k <;> simp [X₀]
  have htraj : IsContinuousLloydTrajectory Ω ρ 1 x :=
    ⟨fun _ _ i ↦ by fin_cases i <;> simp [x, Ω] <;> norm_num, fun t _ i ↦ by
      fin_cases i
      · simpa [x, X₀, hcent0] using hasDerivAt_const t (X₀ 0)
      · simpa [x, X₀, hcent1] using hasDerivAt_const t (X₀ 1)⟩
  have hdist_ne : x 0 0 ≠ x 0 1 := fun heq ↦ by
    have := EuclideanGeometry.planarPoint_inj.mp heq; norm_num at this
  refine ⟨hΩ_open, hΩ_conv, hΩ_bdd, h0_mem, fun X _ hm0 ↦ ?_,
    centroid_lip_of_dirac_on_lt hΩ_open.measurableSet h0_mem (by norm_num)
      (fun X hm ↦ by simp only [ρ, hm, ↓reduceIte]), htraj, hdist_ne, fun t ht ↦ ?_⟩
  · have hm : minSensorDist 0 X < 1 / 2 := by linarith
    simp only [ρ, hm, ↓reduceIte]
  · change Real.exp (1 * (1 / 2 - 1) * t) * minSensorDist 0 X₀ < minSensorDist 0 X₀
    rw [hmX₀, mul_one]; exact Real.exp_lt_one_iff.mpr (by linarith)

/-- **Joint two-sensor non-vacuity witness** on `Ω = Metric.ball 0 2` with `x_star = 0`, `N = 2`
distinct sensors, `α = 1`, `m_c = 1`, `r = 1/2`, `ρ = fun _ ↦ Measure.dirac 0`, and
`x(t) = ![exp(-t) • (-1/2, 0), (3/4, 0)]`, verifying all hypotheses and conclusions of
`source_convergence_of_contractive_centroids` simultaneously. -/
theorem exists_two_sensor_contractive_convergence_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2)))
      (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ Convex ℝ Ω ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω ∧
      (∀ X, (∀ j, X j ∈ Ω) → minSensorDist 0 X = 0 → ρ X = Measure.dirac 0) ∧
      (∀ (X₁ X₂ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (i₁ i₂ : Fin 2),
        (∀ j, X₁ j ∈ Ω) → (∀ j, X₂ j ∈ Ω) →
        minSensorDist 0 X₁ < 1 → minSensorDist 0 X₂ < 1 →
        ‖X₁ i₁ - 0‖ = minSensorDist 0 X₁ → ‖X₂ i₂ - 0‖ = minSensorDist 0 X₂ →
        ‖voronoiCellCentroid Ω (ρ X₁) X₁ i₁ - voronoiCellCentroid Ω (ρ X₂) X₂ i₂‖ ≤
          (1 / 2 : ℝ) * |minSensorDist 0 X₁ - minSensorDist 0 X₂|) ∧
      IsContinuousLloydTrajectory Ω ρ 1 x ∧
      0 < minSensorDist 0 (x 0) ∧ minSensorDist 0 (x 0) < 1 ∧ x 0 0 ≠ x 0 1 ∧ x 1 ≠ x 0 ∧
      (∀ t, 0 ≤ t →
        minSensorDist 0 (x t) ≤ Real.exp (1 * (1 / 2 - 1) * t) * minSensorDist 0 (x 0)) ∧
      Filter.Tendsto (fun t ↦ minSensorDist 0 (x t)) Filter.atTop (nhds 0) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
  let ρ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ Measure.dirac 0
  let p₀ := EuclideanGeometry.planarPoint (-1 / 2) 0
  let p₁ := EuclideanGeometry.planarPoint (3 / 4) 0
  let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun t ↦ ![Real.exp (-t) • p₀, p₁]
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := Metric.mem_ball_self (by norm_num)
  have hp₀_norm : ‖p₀‖ = 1 / 2 := by rw [norm_planarPoint_zero]; norm_num
  have hp₁_norm : ‖p₁‖ = 3 / 4 := by rw [norm_planarPoint_zero]; norm_num
  have h_lip := centroid_lip_of_dirac_on_lt (N := 2) (ρ := ρ) (m_c := 1) (r := 1 / 2)
    hΩ_open.measurableSet h0_mem (by norm_num) (fun _ _ ↦ rfl)
  have htraj : IsContinuousLloydTrajectory Ω ρ 1 x := by
    refine ⟨fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, x, Matrix.cons_val_zero, Ω, Metric.mem_ball, dist_zero_right,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hp₀_norm]
        linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
      · simp only [Fin.mk_one, x, Matrix.cons_val_one, Matrix.cons_val_fin_one, Ω,
          Metric.mem_ball, dist_zero_right, hp₁_norm]; norm_num
    · have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hd0 : dist (0 : EuclideanSpace ℝ (Fin 2)) (x t 0) = Real.exp (-t) * (1 / 2) := by
        simp [x, dist_zero_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hp₀_norm]
      have hd1 : dist (0 : EuclideanSpace ℝ (Fin 2)) (x t 1) = 3 / 4 := by
        simp [x, dist_zero_left, hp₁_norm]
      fin_cases i
      · have hmem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedDomainVoronoiCell Ω (x t) 0 :=
          mem_closedDomainVoronoiCell_iff.mpr ⟨h0_mem, fun j ↦ by
            fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hd0, hd1] <;> linarith⟩
        simpa [x, ρ, voronoiCellCentroid_dirac_of_mem hΩ_open.measurableSet hmem0] using
          (((hasDerivAt_id' t).neg).exp).smul_const p₀
      · have hnot1 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ closedDomainVoronoiCell Ω (x t) 1 := by
          rw [mem_closedDomainVoronoiCell_iff]
          rintro ⟨_, hle⟩; have h10 := hle 0; rw [hd1, hd0] at h10; linarith
        simpa [x, ρ, voronoiCellCentroid_dirac_of_notMem hΩ_open.measurableSet hnot1] using
          hasDerivAt_const t p₁
  have hm0_eq : minSensorDist 0 (x 0) = 1 / 2 := by
    have hx00 : ‖x 0 0 - 0‖ = 1 / 2 := by simp [x, hp₀_norm]
    have hx01 : ‖x 0 1 - 0‖ = 3 / 4 := by simp [x, hp₁_norm]
    refine le_antisymm ((minSensorDist_le 0 (x 0) 0).trans_eq hx00)
      (le_minSensorDist_iff.mpr fun i ↦ ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hx00, hx01] <;> norm_num
  have hne_sensors : x 0 0 ≠ x 0 1 := fun heq ↦ by
    have h := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
    simp [x, p₀, p₁] at h; norm_num at h
  have hnonstat : x 1 ≠ x 0 := fun heq ↦ by
    have h := congrArg (fun X : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ X 0 0) heq
    simp only [x, Matrix.cons_val_zero, neg_zero, Real.exp_zero, one_smul, PiLp.smul_apply,
      smul_eq_mul, p₀, EuclideanGeometry.planarPoint_apply_zero] at h
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne (by linarith)
  have hconv := source_convergence_of_contractive_centroids hΩ_open.measurableSet h0_mem
    (α := 1) (m_c := 1) (r := 1 / 2) ⟨zero_lt_one, le_rfl⟩ zero_lt_one ⟨by norm_num, by norm_num⟩
    (fun _ _ _ ↦ rfl) h_lip htraj (by rw [hm0_eq]; norm_num)
  exact ⟨Ω, ρ, x, hΩ_open, convex_ball 0 2, h0_mem, fun _ _ _ ↦ rfl, h_lip, htraj,
    by rw [hm0_eq]; norm_num, by rw [hm0_eq]; norm_num, hne_sensors, hnonstat, hconv.1, hconv.2⟩

end Papers.arxiv_2509_10363

end
