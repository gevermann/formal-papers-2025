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

public import PaperLib.Geometry.Euclidean.VoronoiDomainCell
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Structure-Preserving Reduced-Order Model, FEEC Forms, and Intrinsic Geodesic Coverage

Sensing-degradation coverage functionals, reduced-order finite element exterior calculus (FEEC)
discretization, permutation-invariant sensor encoding, and $C^1$ domain geodesic / Euclidean
centroid foundations of Shaffer, Kinch, Klobusicky, Hsieh, and Trask (`arXiv:2509.10363v1`,
Sections 3, 5.2, 5.4, 5.5, and Appendix A) under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2509_10363`:

* `genericCoverageCost`, `genericCoverageCost_nonneg`, `genericCoverageCost_mono_degradation`,
  `genericCoverageCost_eq_sum_domainVoronoiCell_of_monotoneOn`,
  `genericCoverageCost_sq_eq_sum_domainVoronoiCell`
* `IsPartitionOfUnityOn`, `IsColumnStochastic`, `coarseZeroForm`,
  `isPartitionOfUnityOn_coarseZeroForm`, `finePullback`, `finePullback_nonneg`,
  `sum_finePullback_mul_basis`, `coarseNedelecForm`, `coarseNedelecForm_swap`,
  `fderiv_coarseExpansion_eq_half_sum_coarseNedelecForm`, `discreteConservationOp`,
  `discreteConservationResidual`, `dotProduct_discreteConservationOp_eq_zero_of_mulVec_eq_zero`,
  `dotProduct_mass_source_eq_zero_of_residual_eq_zero`
* `normalizedSourceDensity`, `normalizedSourceDensity_nonneg`,
  `setIntegral_normalizedSourceDensity_eq_one`, `attentionPoolWeight`,
  `attentionPoolWeight_pos_and_sum_eq_one`, `attentionPooledLatent`,
  `attentionPooledLatent_comp_equiv`
* `IsAdmissibleDomainPath`, `domainPathLength`, `domainGeodesicDist`, `affineSegment`,
  `affineSegment_eq_sub_smul`, `domainPathLength_affineSegment`, `dist_le_domainPathLength`,
  `domainGeodesicDist_eq_dist_of_convex`, `affineSegment_mem_domainVoronoiCell`,
  `euclideanCentroid`, `setIntegral_dist_sq_eq_centroid_add`,
  `setIntegral_dist_sq_le_iff_eq_euclideanCentroid`, `ball_two_model_nonvacuity`

## Source correspondence

* `problem_statement.tex` (`arXiv:2509.10363v1`): `genericCoverageCost`,
  `genericCoverageCost_nonneg`, `genericCoverageCost_mono_degradation`,
  `genericCoverageCost_eq_sum_domainVoronoiCell_of_monotoneOn`,
  `genericCoverageCost_sq_eq_sum_domainVoronoiCell`.
* `methods.tex`: `IsPartitionOfUnityOn`, `IsColumnStochastic`,
  `coarseZeroForm`, `isPartitionOfUnityOn_coarseZeroForm`, `finePullback`,
  `sum_finePullback_mul_basis`, `coarseNedelecForm`, `coarseNedelecForm_swap`,
  `fderiv_coarseExpansion_eq_half_sum_coarseNedelecForm`, `discreteConservationOp`,
  `discreteConservationResidual`, `dotProduct_discreteConservationOp_eq_zero_of_mulVec_eq_zero`,
  `dotProduct_mass_source_eq_zero_of_residual_eq_zero`.
* `methods.tex` and `appendix.tex`: `normalizedSourceDensity`, `normalizedSourceDensity_nonneg`,
  `setIntegral_normalizedSourceDensity_eq_one`, `attentionPoolWeight`, `attentionPooledLatent`,
  `attentionPooledLatent_comp_equiv`.
* `methods.tex`: `IsAdmissibleDomainPath`, `domainPathLength`,
  `domainGeodesicDist`, `domainPathLength_affineSegment`, `dist_le_domainPathLength`,
  `domainGeodesicDist_eq_dist_of_convex`, `affineSegment`, `affineSegment_eq_sub_smul`,
  `affineSegment_mem_domainVoronoiCell`, `euclideanCentroid`,
  `setIntegral_dist_sq_eq_centroid_add`, `setIntegral_dist_sq_le_iff_eq_euclideanCentroid`.
  (Intrinsic geodesic Voronoi cells, and `\label{alg:inner}` reside in
  `GeodesicLloyd.lean`.)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_10363

open MeasureTheory Metric Set
open scoped InnerProductSpace

/-! ### Section 3: Generic Sensing-Degradation Coverage Functional -/

section GenericCoverage

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Generic sensor coverage functional
$\mathcal{J}(s) = \int_\Omega \rho(q) \min_{1 \le i \le N} g(\mathrm{dist}(q, s_i))\,d\mu(q)$. -/
noncomputable def genericCoverageCost (Ω : Set X) (μ : Measure X) (ρ : X → ℝ) (g : ℝ → ℝ)
    {N : ℕ} [NeZero N] (s : Fin N → X) : ℝ :=
  ∫ q in Ω, ρ q * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ g (dist q (s i))) ∂μ
lemma genericCoverageCost_def (Ω : Set X) (μ : Measure X) (ρ : X → ℝ) (g : ℝ → ℝ)
    {N : ℕ} [NeZero N] (s : Fin N → X) :
    genericCoverageCost Ω μ ρ g s =
      ∫ q in Ω, ρ q * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ g (dist q (s i))) ∂μ := by
  rfl

/-- Nonnegativity of `genericCoverageCost` for nonnegative `ρ` on measurable `Ω` and `g ≥ 0` on
`[0, ∞)`. -/
theorem genericCoverageCost_nonneg {Ω : Set X} (hΩ : MeasurableSet Ω) (μ : Measure X)
    {ρ : X → ℝ} (hρ : ∀ q ∈ Ω, 0 ≤ ρ q) {g : ℝ → ℝ} (hg : ∀ d : ℝ, 0 ≤ d → 0 ≤ g d)
    {N : ℕ} [NeZero N] (s : Fin N → X) :
    0 ≤ genericCoverageCost Ω μ ρ g s :=
  setIntegral_nonneg hΩ fun q hq ↦ mul_nonneg (hρ q hq)
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hg (dist q (s i)) dist_nonneg)

private lemma integrableOn_mul_inf_degradation [OpensMeasurableSpace X] {Ω : Set X}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X} {ρ : X → ℝ}
    (hρ : IntegrableOn ρ Ω μ) {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ici 0))
    {N : ℕ} [NeZero N] (s : Fin N → X) :
    IntegrableOn
      (fun q ↦ ρ q * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ g (dist q (s i))))
      Ω μ := by
  have hg_mono : Monotone fun d : ℝ ↦ g (max 0 d) := fun a b hab ↦
    hg (le_max_left 0 a) (le_max_left 0 b) (max_le_max_left 0 hab)
  have hmeas_i : ∀ i : Fin N, Measurable fun q : X ↦ g (dist q (s i)) := fun i ↦ by
    have heq : (fun q : X ↦ g (dist q (s i))) = fun q : X ↦ g (max 0 (dist q (s i))) := by
      ext q; simp
    exact heq ▸ hg_mono.measurable.comp (continuous_id.dist continuous_const).measurable
  let m : X → ℝ := fun q ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ g (dist q (s i))
  have hm_meas : AEStronglyMeasurable m (μ.restrict Ω) := by
    have hm₀ : Measurable (Finset.univ.inf' Finset.univ_nonempty
        fun i (q : X) ↦ g (dist q (s i))) :=
      Finset.inf'_induction (p := Measurable) Finset.univ_nonempty
        (fun i q ↦ g (dist q (s i))) (fun _ h₁ _ h₂ ↦ h₁.inf h₂) (fun i _ ↦ hmeas_i i)
    have hm_eq : m = Finset.univ.inf' Finset.univ_nonempty fun i (q : X) ↦ g (dist q (s i)) := by
      ext q; simp [m, Finset.inf'_apply]
    exact (hm_eq ▸ hm₀).aestronglyMeasurable
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (s i₀)
  have hm_bdd : ∀ᵐ q ∂μ.restrict Ω, ‖m q‖ ≤ max |g 0| |g (max 0 R)| :=
    (ae_restrict_mem hΩ).mono fun q hq ↦ by
      have hlow : g 0 ≤ m q := Finset.le_inf' _ _ fun _ _ ↦ hg (le_refl 0) dist_nonneg dist_nonneg
      have hhigh : m q ≤ g (max 0 R) := (Finset.inf'_le _ (Finset.mem_univ i₀)).trans
        (hg dist_nonneg (le_max_left 0 R) ((mem_closedBall.mp (hR hq)).trans (le_max_right 0 R)))
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (g 0), le_max_left |g 0| |g (max 0 R)|],
        by linarith [le_abs_self (g (max 0 R)), le_max_right |g 0| |g (max 0 R)|]⟩
  simpa only [IntegrableOn, m, mul_comm (ρ _)] using hρ.bdd_mul hm_meas hm_bdd

/-- Pointwise comparison `g₁ ≤ g₂` on `[0, ∞)` between nondecreasing degradation functions
implies `genericCoverageCost Ω μ ρ g₁ s ≤ genericCoverageCost Ω μ ρ g₂ s` for nonnegative `ρ`. -/
theorem genericCoverageCost_mono_degradation [OpensMeasurableSpace X] {Ω : Set X}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X} {ρ : X → ℝ}
    (hρ_int : IntegrableOn ρ Ω μ) (hρ_nonneg : ∀ q ∈ Ω, 0 ≤ ρ q) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : MonotoneOn g₁ (Set.Ici 0)) (hg₂ : MonotoneOn g₂ (Set.Ici 0))
    (hle : ∀ d : ℝ, 0 ≤ d → g₁ d ≤ g₂ d) {N : ℕ} [NeZero N] (s : Fin N → X) :
    genericCoverageCost Ω μ ρ g₁ s ≤ genericCoverageCost Ω μ ρ g₂ s := by
  refine setIntegral_mono_on (integrableOn_mul_inf_degradation hΩ hΩ_bdd hρ_int hg₁ s)
    (integrableOn_mul_inf_degradation hΩ hΩ_bdd hρ_int hg₂ s) hΩ fun q hq ↦ ?_
  refine mul_le_mul_of_nonneg_left (Finset.le_inf' _ _ fun i _ ↦ ?_) (hρ_nonneg q hq)
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (hle (dist q (s i)) dist_nonneg)

/-- For any degradation function `g` nondecreasing on `[0, ∞)`, `genericCoverageCost` decomposes
over the domain-restricted lexicographic Voronoi partition `Metric.domainVoronoiCell Ω s`. -/
theorem genericCoverageCost_eq_sum_domainVoronoiCell_of_monotoneOn [OpensMeasurableSpace X]
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X}
    {ρ : X → ℝ} (hρ_int : IntegrableOn ρ Ω μ) {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ici 0))
    {N : ℕ} [NeZero N] (s : Fin N → X) :
    genericCoverageCost Ω μ ρ g s =
      ∑ i : Fin N, ∫ q in Metric.domainVoronoiCell Ω s i, ρ q * g (dist q (s i)) ∂μ := by
  have hint := integrableOn_mul_inf_degradation hΩ hΩ_bdd hρ_int hg s
  calc genericCoverageCost Ω μ ρ g s
      = ∫ q in ⋃ i : Fin N, Metric.domainVoronoiCell Ω s i,
          ρ q * Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N ↦ g (dist q (s j))) ∂μ := by
        rw [genericCoverageCost_def, Metric.iUnion_domainVoronoiCell Ω s]
    _ = ∑ i : Fin N, ∫ q in Metric.domainVoronoiCell Ω s i,
          ρ q * Finset.univ.inf' Finset.univ_nonempty (fun j : Fin N ↦ g (dist q (s j))) ∂μ :=
        integral_iUnion_fintype (Metric.measurableSet_domainVoronoiCell hΩ s)
          (Metric.pairwise_disjoint_domainVoronoiCell Ω s)
          fun i ↦ hint.mono_set (Metric.domainVoronoiCell_subset_domain Ω s i)
    _ = ∑ i : Fin N, ∫ q in Metric.domainVoronoiCell Ω s i, ρ q * g (dist q (s i)) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦
          setIntegral_congr_fun (Metric.measurableSet_domainVoronoiCell hΩ s i) fun q hq ↦ ?_
        have hle := (Metric.mem_domainVoronoiCell_dist_iff.mp hq).2.1
        rw [le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
          (Finset.le_inf' _ _ fun j _ ↦ hg dist_nonneg dist_nonneg (hle j))]

/-- Quadratic sensing-degradation specialization (`g(d) = d^2`): `genericCoverageCost` equals the
sum of squared-distance integrals over `Metric.domainVoronoiCell Ω s i`. -/
theorem genericCoverageCost_sq_eq_sum_domainVoronoiCell [OpensMeasurableSpace X] {Ω : Set X}
    (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {μ : Measure X} {ρ : X → ℝ}
    (hρ_int : IntegrableOn ρ Ω μ) {N : ℕ} [NeZero N] (s : Fin N → X) :
    genericCoverageCost Ω μ ρ (fun d ↦ d ^ 2) s =
      ∑ i : Fin N, ∫ q in Metric.domainVoronoiCell Ω s i, ρ q * dist q (s i) ^ 2 ∂μ :=
  genericCoverageCost_eq_sum_domainVoronoiCell_of_monotoneOn hΩ hΩ_bdd hρ_int
    (fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab 2) s

end GenericCoverage

/-! ### Section 5.2: Coarsened Whitney 0-Forms, Nédélec 1-Forms, and Discrete Conservation -/

section CoarsenedZeroForms

variable {E : Type*} {n_c n_f : ℕ}

/-- Predicate asserting that $\varphi : \mathrm{Fin}\,n \to E \to \mathbb{R}$ is nonnegative and
sums to $1$ at every point of $\Omega \subseteq E$. -/
def IsPartitionOfUnityOn {n : ℕ} (φ : Fin n → E → ℝ) (Ω : Set E) : Prop :=
  (∀ i, ∀ x ∈ Ω, 0 ≤ φ i x) ∧ ∀ x ∈ Ω, ∑ i : Fin n, φ i x = 1
@[simp, grind =]
lemma isPartitionOfUnityOn_iff {n : ℕ} {φ : Fin n → E → ℝ} {Ω : Set E} :
    IsPartitionOfUnityOn φ Ω ↔
      (∀ i, ∀ x ∈ Ω, 0 ≤ φ i x) ∧ ∀ x ∈ Ω, ∑ i : Fin n, φ i x = 1 := Iff.rfl

/-- Predicate asserting that $W \in \mathbb{R}^{n_c \times n_f}$ has nonnegative entries and unit
column sums $\sum_j W_{ji} = 1$ for all $i$. -/
def IsColumnStochastic (W : Matrix (Fin n_c) (Fin n_f) ℝ) : Prop :=
  (∀ j i, 0 ≤ W j i) ∧ ∀ i : Fin n_f, ∑ j : Fin n_c, W j i = 1
@[simp, grind =]
lemma isColumnStochastic_iff {W : Matrix (Fin n_c) (Fin n_f) ℝ} :
    IsColumnStochastic W ↔ (∀ j i, 0 ≤ W j i) ∧ ∀ i : Fin n_f, ∑ j : Fin n_c, W j i = 1 :=
  Iff.rfl

/-- Coarsened 0-form basis $\psi_j^0(x) = \sum_{i=1}^{n_f} W_{ji} \varphi_i^0(x)$. -/
def coarseZeroForm (W : Matrix (Fin n_c) (Fin n_f) ℝ) (φ : Fin n_f → E → ℝ)
    (j : Fin n_c) (x : E) : ℝ :=
  ∑ i : Fin n_f, W j i * φ i x
lemma coarseZeroForm_def (W : Matrix (Fin n_c) (Fin n_f) ℝ) (φ : Fin n_f → E → ℝ) :
    coarseZeroForm W φ = fun j x ↦ ∑ i : Fin n_f, W j i * φ i x := by rfl
@[simp, grind =]
lemma coarseZeroForm_apply (W : Matrix (Fin n_c) (Fin n_f) ℝ) (φ : Fin n_f → E → ℝ)
    (j : Fin n_c) (x : E) :
    coarseZeroForm W φ j x = ∑ i : Fin n_f, W j i * φ i x := by rfl

/-- Coarsening a partition of unity `φ` on `Ω` by a column-stochastic matrix `W` yields a coarse
partition of unity `coarseZeroForm W φ` on `Ω`. -/
theorem isPartitionOfUnityOn_coarseZeroForm {W : Matrix (Fin n_c) (Fin n_f) ℝ}
    {φ : Fin n_f → E → ℝ} {Ω : Set E} (hW : IsColumnStochastic W)
    (hφ : IsPartitionOfUnityOn φ Ω) :
    IsPartitionOfUnityOn (coarseZeroForm W φ) Ω := by
  refine ⟨fun j x hx ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hW.1 j i) (hφ.1 i x hx),
    fun x hx ↦ ?_⟩
  simp_rw [coarseZeroForm_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hW.2, one_mul]
  exact hφ.2 x hx

/-- Fine-scale coefficient pullback $u = W^\top \hat{u}$ mapping reduced 0-form degrees of freedom
$\hat{u} \in \mathbb{R}^{n_c}$ to fine-mesh nodal coefficients in $\mathbb{R}^{n_f}$. -/
def finePullback (W : Matrix (Fin n_c) (Fin n_f) ℝ) (û : Fin n_c → ℝ) : Fin n_f → ℝ :=
  W.transpose.mulVec û
lemma finePullback_def (W : Matrix (Fin n_c) (Fin n_f) ℝ) (û : Fin n_c → ℝ) :
    finePullback W û = W.transpose.mulVec û := by rfl
@[simp, grind =]
lemma finePullback_apply (W : Matrix (Fin n_c) (Fin n_f) ℝ) (û : Fin n_c → ℝ) (i : Fin n_f) :
    finePullback W û i = ∑ j : Fin n_c, W j i * û j := by
  simp [finePullback, Matrix.mulVec, dotProduct]

/-- Nonnegative coarsening weights and nonnegative reduced coefficients produce nonnegative
fine-scale pullback coefficients. -/
theorem finePullback_nonneg {W : Matrix (Fin n_c) (Fin n_f) ℝ} {û : Fin n_c → ℝ}
    (hW : ∀ j i, 0 ≤ W j i) (hû : ∀ j, 0 ≤ û j) (i : Fin n_f) :
    0 ≤ finePullback W û i := by
  rw [finePullback_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW j i) (hû j)

/-- Fine-scale basis expansion with pulled-back coefficients `finePullback W û` coincides with the
coarse-basis expansion against `coarseZeroForm W φ`. -/
theorem sum_finePullback_mul_basis (W : Matrix (Fin n_c) (Fin n_f) ℝ) (φ : Fin n_f → E → ℝ)
    (û : Fin n_c → ℝ) (x : E) :
    ∑ i : Fin n_f, finePullback W û i * φ i x =
      ∑ j : Fin n_c, û j * coarseZeroForm W φ j x := by
  simp_rw [finePullback_apply, coarseZeroForm_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end CoarsenedZeroForms

section CoarsenedOneForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n_c : ℕ}

/-- Coarsened Nédélec 1-form
$\psi^1_{ij}(x) = \psi^0_j(x) D\psi^0_i(x) - \psi^0_i(x) D\psi^0_j(x)$ in $E \to_L \mathbb{R}$. -/
noncomputable def coarseNedelecForm (ψ : Fin n_c → E → ℝ) (i j : Fin n_c) (x : E) : E →L[ℝ] ℝ :=
  ψ j x • fderiv ℝ (ψ i) x - ψ i x • fderiv ℝ (ψ j) x
lemma coarseNedelecForm_def (ψ : Fin n_c → E → ℝ) (i j : Fin n_c) :
    coarseNedelecForm ψ i j = fun x ↦ ψ j x • fderiv ℝ (ψ i) x - ψ i x • fderiv ℝ (ψ j) x := by
  rfl
@[simp, grind =]
lemma coarseNedelecForm_apply (ψ : Fin n_c → E → ℝ) (i j : Fin n_c) (x : E) :
    coarseNedelecForm ψ i j x = ψ j x • fderiv ℝ (ψ i) x - ψ i x • fderiv ℝ (ψ j) x := by rfl

/-- Skew-symmetry $\psi^1_{ji}(x) = -\psi^1_{ij}(x)$ of coarsened Nédélec 1-forms. -/
theorem coarseNedelecForm_swap (ψ : Fin n_c → E → ℝ) (i j : Fin n_c) (x : E) :
    coarseNedelecForm ψ j i x = -coarseNedelecForm ψ i j x := by
  simp [neg_sub]

/-- Exact FEEC coboundary / gradient identity: whenever `ψ` sums to `1` on an open neighborhood
`Ω` of `x` and is differentiable at `x`, the Fréchet derivative of `y ↦ ∑ i, û i * ψ i y` equals
`½ ∑ i, ∑ j, (û i - û j) • coarseNedelecForm ψ i j x`. -/
theorem fderiv_coarseExpansion_eq_half_sum_coarseNedelecForm {ψ : Fin n_c → E → ℝ} {Ω : Set E}
    {x : E} (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hsum : ∀ y ∈ Ω, ∑ j : Fin n_c, ψ j y = 1)
    (hdiff : ∀ j : Fin n_c, DifferentiableAt ℝ (ψ j) x) (û : Fin n_c → ℝ) :
    fderiv ℝ (fun y ↦ ∑ i : Fin n_c, û i * ψ i y) x =
      (1 / 2 : ℝ) • ∑ i : Fin n_c, ∑ j : Fin n_c, (û i - û j) • coarseNedelecForm ψ i j x := by
  have hsum_fderiv_zero : ∑ j : Fin n_c, fderiv ℝ (ψ j) x = 0 :=
    (HasFDerivAt.fun_sum fun j _ ↦ (hdiff j).hasFDerivAt).unique
      ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hsum))
  have hexp_fderiv : fderiv ℝ (fun y ↦ ∑ i : Fin n_c, û i * ψ i y) x =
      ∑ i : Fin n_c, û i • fderiv ℝ (ψ i) x :=
    (HasFDerivAt.fun_sum fun i _ ↦ (hdiff i).hasFDerivAt.const_mul (û i)).fderiv
  have hterm : ∀ i j : Fin n_c, (û i - û j) • coarseNedelecForm ψ i j x =
      ((û i * ψ j x) • fderiv ℝ (ψ i) x - (û i * ψ i x) • fderiv ℝ (ψ j) x) -
        ((û j * ψ j x) • fderiv ℝ (ψ i) x - (û j * ψ i x) • fderiv ℝ (ψ j) x) := fun i j ↦ by
    rw [coarseNedelecForm_apply]; ext v; simp; ring
  have hrow : ∑ a : Fin n_c, ∑ b : Fin n_c, (û a * ψ b x) • fderiv ℝ (ψ a) x =
      ∑ a : Fin n_c, û a • fderiv ℝ (ψ a) x := Finset.sum_congr rfl fun a _ ↦ by
    simp_rw [mul_smul, ← Finset.smul_sum, ← Finset.sum_smul, hsum x hx, one_smul]
  have hvan : ∑ a : Fin n_c, ∑ b : Fin n_c, (û a * ψ a x) • fderiv ℝ (ψ b) x = 0 := by
    simp_rw [← Finset.smul_sum, hsum_fderiv_zero, smul_zero, Finset.sum_const_zero]
  simp_rw [hexp_fderiv, hterm, Finset.sum_sub_distrib, hrow, hvan, sub_zero]
  rw [Finset.sum_comm (f := fun i j ↦ (û j * ψ j x) • fderiv ℝ (ψ i) x), hvan, zero_sub,
    Finset.sum_comm (f := fun i j ↦ (û j * ψ i x) • fderiv ℝ (ψ j) x), hrow, sub_neg_eq_add,
    ← two_smul ℝ, smul_smul]
  norm_num

end CoarsenedOneForms

section DiscreteConservation

variable {n₀ n₁ : ℕ}

/-- Reduced discrete conservation operator
$\mathcal{F}(\hat{u}) = \varepsilon \delta_0^\top M_1 \delta_0 \hat{u} +
\delta_0^\top M_1 \mathcal{N}(\hat{u})$. -/
def discreteConservationOp (ε : ℝ) (δ₀ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (M₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (N_flux : (Fin n₀ → ℝ) → (Fin n₁ → ℝ))
    (û : Fin n₀ → ℝ) : Fin n₀ → ℝ :=
  ε • (δ₀.transpose * M₁ * δ₀).mulVec û + (δ₀.transpose * M₁).mulVec (N_flux û)
lemma discreteConservationOp_def (ε : ℝ) (δ₀ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (M₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (N_flux : (Fin n₀ → ℝ) → (Fin n₁ → ℝ)) (û : Fin n₀ → ℝ) :
    discreteConservationOp ε δ₀ M₁ N_flux û =
      ε • (δ₀.transpose * M₁ * δ₀).mulVec û + (δ₀.transpose * M₁).mulVec (N_flux û) := by rfl

/-- Reduced PDE constraint residual $H(\hat{u}) = \mathcal{F}(\hat{u}) - M_0 \hat{f}$. -/
def discreteConservationResidual (ε : ℝ) (δ₀ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (M₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (M₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N_flux : (Fin n₀ → ℝ) → (Fin n₁ → ℝ)) (f_hat û : Fin n₀ → ℝ) : Fin n₀ → ℝ :=
  discreteConservationOp ε δ₀ M₁ N_flux û - M₀.mulVec f_hat
lemma discreteConservationResidual_def (ε : ℝ) (δ₀ : Matrix (Fin n₁) (Fin n₀) ℝ)
    (M₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (M₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N_flux : (Fin n₀ → ℝ) → (Fin n₁ → ℝ)) (f_hat û : Fin n₀ → ℝ) :
    discreteConservationResidual ε δ₀ M₀ M₁ N_flux f_hat û =
      discreteConservationOp ε δ₀ M₁ N_flux û - M₀.mulVec f_hat := by rfl

/-- Exact discrete conservation: `discreteConservationOp` is orthogonal to every coboundary kernel
vector `c` (`δ₀.mulVec c = 0`). -/
theorem dotProduct_discreteConservationOp_eq_zero_of_mulVec_eq_zero (ε : ℝ)
    (δ₀ : Matrix (Fin n₁) (Fin n₀) ℝ) (M₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (N_flux : (Fin n₀ → ℝ) → (Fin n₁ → ℝ)) (û : Fin n₀ → ℝ) {c : Fin n₀ → ℝ}
    (hc : δ₀.mulVec c = 0) :
    dotProduct c (discreteConservationOp ε δ₀ M₁ N_flux û) = 0 := by
  have hkern : ∀ v : Fin n₁ → ℝ, dotProduct c (δ₀.transpose.mulVec v) = 0 := fun v ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hc, zero_dotProduct]
  rw [discreteConservationOp_def, dotProduct_add, dotProduct_smul, Matrix.mul_assoc]
  simp_rw [← Matrix.mulVec_mulVec, hkern, smul_eq_mul, mul_zero, add_zero]

/-- Any discrete solution `discreteConservationResidual ε δ₀ M₀ M₁ N_flux f_hat û = 0` satisfies
exact global source balance `dotProduct c (M₀.mulVec f_hat) = 0` whenever `δ₀.mulVec c = 0`. -/
theorem dotProduct_mass_source_eq_zero_of_residual_eq_zero {ε : ℝ}
    {δ₀ : Matrix (Fin n₁) (Fin n₀) ℝ} {M₀ : Matrix (Fin n₀) (Fin n₀) ℝ}
    {M₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {N_flux : (Fin n₀ → ℝ) → (Fin n₁ → ℝ)}
    {f_hat û c : Fin n₀ → ℝ} (hc : δ₀.mulVec c = 0)
    (hres : discreteConservationResidual ε δ₀ M₀ M₁ N_flux f_hat û = 0) :
    dotProduct c (M₀.mulVec f_hat) = 0 := by
  rw [← sub_eq_zero.mp hres]
  exact dotProduct_discreteConservationOp_eq_zero_of_mulVec_eq_zero ε δ₀ M₁ N_flux û hc

end DiscreteConservation

/-! ### Section 5.4 & Appendix A: Normalized Source Density and Sensor Attention Pooling -/

section SourceAndEncoding

section SourceDensity

variable {X : Type*} [MeasurableSpace X]

/-- Normalized spatial source density $\rho(x) = f(x) / \int_\Omega f(y)\,d\mu(y)$. -/
noncomputable def normalizedSourceDensity (Ω : Set X) (μ : Measure X) (f : X → ℝ) (x : X) : ℝ :=
  f x / ∫ y in Ω, f y ∂μ
lemma normalizedSourceDensity_def (Ω : Set X) (μ : Measure X) (f : X → ℝ) :
    normalizedSourceDensity Ω μ f = fun x ↦ f x / ∫ y in Ω, f y ∂μ := by rfl
@[simp, grind =]
lemma normalizedSourceDensity_apply (Ω : Set X) (μ : Measure X) (f : X → ℝ) (x : X) :
    normalizedSourceDensity Ω μ f x = f x / ∫ y in Ω, f y ∂μ := by rfl

/-- When `f` is nonnegative on `Ω` with `0 < ∫ y in Ω, f y ∂μ`, `normalizedSourceDensity Ω μ f`
is nonnegative on `Ω`. -/
theorem normalizedSourceDensity_nonneg {Ω : Set X} {μ : Measure X} {f : X → ℝ}
    (hf : ∀ x ∈ Ω, 0 ≤ f x) (hpos : 0 < ∫ y in Ω, f y ∂μ) {x : X} (hx : x ∈ Ω) :
    0 ≤ normalizedSourceDensity Ω μ f x :=
  div_nonneg (hf x hx) hpos.le

/-- When `0 < ∫ y in Ω, f y ∂μ`, `normalizedSourceDensity Ω μ f` integrates to `1` over `Ω`. -/
theorem setIntegral_normalizedSourceDensity_eq_one {Ω : Set X} {μ : Measure X} {f : X → ℝ}
    (hpos : 0 < ∫ y in Ω, f y ∂μ) :
    ∫ x in Ω, normalizedSourceDensity Ω μ f x ∂μ = 1 := by
  simp_rw [normalizedSourceDensity_apply, integral_div]
  exact div_self hpos.ne'

end SourceDensity

section AttentionPooling

variable {N d_tok : ℕ} (w : Fin d_tok → ℝ) (H : Fin N → Fin d_tok → ℝ)

/-- Attention pooling weight $\alpha_i = (\sum_k \exp(w^\top h_k))^{-1} \exp(w^\top h_i)$. -/
noncomputable def attentionPoolWeight (i : Fin N) : ℝ :=
  (∑ k : Fin N, Real.exp (dotProduct w (H k)))⁻¹ * Real.exp (dotProduct w (H i))
lemma attentionPoolWeight_def : attentionPoolWeight w H =
    fun i ↦ (∑ k : Fin N, Real.exp (dotProduct w (H k)))⁻¹ * Real.exp (dotProduct w (H i)) := by
  rfl
@[simp, grind =]
lemma attentionPoolWeight_apply (i : Fin N) : attentionPoolWeight w H i =
    (∑ k : Fin N, Real.exp (dotProduct w (H k)))⁻¹ * Real.exp (dotProduct w (H i)) := by rfl

/-- For $N \ge 1$, every attention pooling weight is positive and the weights sum to `1`. -/
theorem attentionPoolWeight_pos_and_sum_eq_one [NeZero N] :
    (∀ i : Fin N, 0 < attentionPoolWeight w H i) ∧
      ∑ i : Fin N, attentionPoolWeight w H i = 1 := by
  have hsum : 0 < ∑ k : Fin N, Real.exp (dotProduct w (H k)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun i ↦ mul_pos (inv_pos.mpr hsum) (Real.exp_pos _), ?_⟩
  simp_rw [attentionPoolWeight_apply, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hsum.ne'

/-- Attention-pooled sensor latent
$\hat{z}_j = (\sum_i \exp(w^\top h_i))^{-1} \sum_i \exp(w^\top h_i) h_{ij}$. -/
noncomputable def attentionPooledLatent : Fin d_tok → ℝ := fun j ↦
  (∑ i : Fin N, Real.exp (dotProduct w (H i)))⁻¹ *
    ∑ i : Fin N, Real.exp (dotProduct w (H i)) * H i j
lemma attentionPooledLatent_def : attentionPooledLatent w H = fun j ↦
    (∑ i : Fin N, Real.exp (dotProduct w (H i)))⁻¹ *
      ∑ i : Fin N, Real.exp (dotProduct w (H i)) * H i j := by rfl
@[simp, grind =]
lemma attentionPooledLatent_apply (j : Fin d_tok) : attentionPooledLatent w H j =
    (∑ i : Fin N, Real.exp (dotProduct w (H i)))⁻¹ *
      ∑ i : Fin N, Real.exp (dotProduct w (H i)) * H i j := by rfl

/-- Reordering sensor tokens by `σ : Fin N ≃ Fin N` leaves `attentionPooledLatent` invariant. -/
theorem attentionPooledLatent_comp_equiv (σ : Fin N ≃ Fin N) :
    attentionPooledLatent w (H ∘ σ) = attentionPooledLatent w H := by
  ext j; simp only [attentionPooledLatent_apply, Function.comp_apply]
  rw [Equiv.sum_comp σ fun i ↦ Real.exp (dotProduct w (H i)),
    Equiv.sum_comp σ fun i ↦ Real.exp (dotProduct w (H i)) * H i j]

end AttentionPooling

end SourceAndEncoding

/-! ### Section 5.5: Intrinsic Geodesic Distance, Euclidean Centroids, and Geodesic Lloyd Steps -/

section NormedGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate for an admissible $C^1([0, 1], \overline{\Omega})$ path joining `x` to `y`. -/
def IsAdmissibleDomainPath (Ω : Set E) (x y : E) (γ : ℝ → E) : Prop :=
  ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closure Ω) ∧ γ 0 = x ∧ γ 1 = y
@[simp, grind =]
lemma isAdmissibleDomainPath_iff {Ω : Set E} {x y : E} {γ : ℝ → E} :
    IsAdmissibleDomainPath Ω x y γ ↔ ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closure Ω) ∧ γ 0 = x ∧ γ 1 = y := Iff.rfl

/-- Arc-length functional $\int_{[0, 1]} \|\gamma'(t)\|\,dt$ via `derivWithin γ (Set.Icc 0 1)`. -/
noncomputable def domainPathLength (γ : ℝ → E) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, ‖derivWithin γ (Set.Icc 0 1) t‖ ∂volume
lemma domainPathLength_def (γ : ℝ → E) :
    domainPathLength γ = ∫ t in Set.Icc (0 : ℝ) 1, ‖derivWithin γ (Set.Icc 0 1) t‖ ∂volume := by
  rfl

/-- Intrinsic geodesic distance $d_\Omega(x, y)$ as the infimum of `domainPathLength` over
admissible $C^1([0, 1], \overline{\Omega})$ paths joining `x` to `y`. -/
noncomputable def domainGeodesicDist (Ω : Set E) (x y : E) : ℝ :=
  sInf (domainPathLength '' {γ | IsAdmissibleDomainPath Ω x y γ})
lemma domainGeodesicDist_def (Ω : Set E) (x y : E) :
    domainGeodesicDist Ω x y =
      sInf (domainPathLength '' {γ | IsAdmissibleDomainPath Ω x y γ}) := by rfl

/-- Affine straight-line parameterization $\gamma(t) = (1 - t) x + t y$ from `x` to `y`. -/
def affineSegment (x y : E) (t : ℝ) : E := (1 - t) • x + t • y
lemma affineSegment_def (x y : E) : affineSegment x y = fun t ↦ (1 - t) • x + t • y := by rfl
@[simp, grind =]
lemma affineSegment_apply (x y : E) (t : ℝ) : affineSegment x y t = (1 - t) • x + t • y := by rfl

/-- Relaxation-step identity `(1 - α) • x + α • c = x - α • (x - c)` for continuous Lloyd flow. -/
theorem affineSegment_eq_sub_smul (x c : E) (α : ℝ) :
    affineSegment x c α = x - α • (x - c) := by rw [affineSegment_apply]; module

/-- Derivative of `affineSegment x y` within `[0, 1]` at every `t ∈ [0, 1]` equals `y - x`. -/
theorem derivWithin_affineSegment_of_mem_Icc (x y : E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (affineSegment x y) (Set.Icc 0 1) t = y - x := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t := by
    simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
  have hyeq : y - x = (-1 : ℝ) • x + (1 : ℝ) • y := by module
  have hderiv : HasDerivAt (affineSegment x y) (y - x) t :=
    hyeq ▸ h₁.add ((hasDerivAt_id t).smul_const y)
  exact hderiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Arc length of the straight affine segment `affineSegment x y` equals `dist x y`. -/
theorem domainPathLength_affineSegment (x y : E) :
    domainPathLength (affineSegment x y) = dist x y := by
  rw [domainPathLength_def, MeasureTheory.integral_Icc_eq_integral_Ioo]
  have hcongr : EqOn (fun t : ℝ ↦ ‖derivWithin (affineSegment x y) (Set.Icc 0 1) t‖)
      (fun _ : ℝ ↦ ‖y - x‖) (Set.Ioo 0 1) := fun t ht ↦ by
    dsimp only; rw [derivWithin_affineSegment_of_mem_Icc x y ⟨ht.1.le, ht.2.le⟩]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const]
  simp [Measure.real, Real.volume_Ioo, dist_eq_norm_sub']

/-- Every admissible $C^1$ path joining `x` to `y` has arc length at least `dist x y`. -/
theorem dist_le_domainPathLength {Ω : Set E} {x y : E} {γ : ℝ → E}
    (hγ : IsAdmissibleDomainPath Ω x y γ) :
    dist x y ≤ domainPathLength γ := by
  rcases eq_or_ne y x with rfl | hyx
  · rw [dist_self, domainPathLength_def]
    exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  obtain ⟨f, hf_norm, hf_apply⟩ :=
    exists_dual_vector ℝ (y - x) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx))
  have hcont_deriv : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hγ.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hint_f : IntervalIntegrable (fun t ↦ f (derivWithin γ (Set.Icc 0 1) t)) volume 0 1 :=
    (f.continuous.comp_continuousOn hcont_deriv).intervalIntegrable_of_Icc zero_le_one
  have hint_norm : IntervalIntegrable (fun t ↦ ‖derivWithin γ (Set.Icc 0 1) t‖) volume 0 1 :=
    (continuous_norm.comp_continuousOn hcont_deriv).intervalIntegrable_of_Icc zero_le_one
  have hhasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (f ∘ γ) (f (derivWithin γ (Set.Icc 0 1) t)) t := fun t ht ↦ by
    have hmem : Set.Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hd : HasDerivAt γ (derivWithin γ (Set.Icc 0 1) t) t := by
      rw [derivWithin_of_mem_nhds hmem]
      exact ((hγ.1.contDiffAt hmem).differentiableAt one_ne_zero).hasDerivAt
    exact f.hasFDerivAt.comp_hasDerivAt t hd
  have hftc : ∫ t in (0 : ℝ)..1, f (derivWithin γ (Set.Icc 0 1) t) = ‖y - x‖ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f.continuous.comp_continuousOn hγ.1.continuousOn) hhasDeriv hint_f]
    simp only [Function.comp_apply, hγ.2.2.1, hγ.2.2.2, ← map_sub, hf_apply,
      RCLike.ofReal_real_eq_id, id_eq]
  have hle : ∫ t in (0 : ℝ)..1, f (derivWithin γ (Set.Icc 0 1) t) ≤
      ∫ t in (0 : ℝ)..1, ‖derivWithin γ (Set.Icc 0 1) t‖ :=
    intervalIntegral.integral_mono_on zero_le_one hint_f hint_norm fun t _ ↦
      (le_abs_self _).trans ((f.le_opNorm _).trans_eq (by rw [hf_norm, one_mul]))
  rw [dist_comm, dist_eq_norm, ← hftc, domainPathLength_def,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact hle

/-- On any convex domain `Ω` in a real normed space `E`, the intrinsic $C^1$ geodesic distance
`domainGeodesicDist Ω x y` between any `x, y ∈ closure Ω` equals `dist x y`. -/
theorem domainGeodesicDist_eq_dist_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω) {x y : E}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    domainGeodesicDist Ω x y = dist x y := by
  have hcd : ContDiff ℝ 1 (affineSegment x y) :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hadm : IsAdmissibleDomainPath Ω x y (affineSegment x y) :=
    ⟨hcd.contDiffOn, fun t ht ↦ hΩ.closure hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t),
      by simp [affineSegment], by simp [affineSegment]⟩
  have hbdd : BddBelow (domainPathLength '' {γ | IsAdmissibleDomainPath Ω x y γ}) := ⟨0, by
    rintro _ ⟨γ, _, rfl⟩; exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _⟩
  refine le_antisymm (csInf_le hbdd ⟨affineSegment x y, hadm, domainPathLength_affineSegment x y⟩)
    (le_csInf ⟨dist x y, affineSegment x y, hadm, domainPathLength_affineSegment x y⟩ ?_)
  rintro _ ⟨γ, hγ, rfl⟩; exact dist_le_domainPathLength hγ

end NormedGeodesic

section EuclideanCentroidAndLloyd

/-- On a convex domain `Ω` in a real inner product space, advancing `s i ∈ V_i` towards `c ∈ V_i`
along `affineSegment` for `α ∈ [0, 1]` remains inside `V_i = Metric.domainVoronoiCell Ω s i`. -/
theorem affineSegment_mem_domainVoronoiCell {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E} (hΩ : Convex ℝ Ω) {N : ℕ} {s : Fin N → E} {i : Fin N}
    {c : E} {α : ℝ} (hs : s i ∈ Metric.domainVoronoiCell Ω s i)
    (hc : c ∈ Metric.domainVoronoiCell Ω s i) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    affineSegment (s i) c α ∈ Metric.domainVoronoiCell Ω s i :=
  (Metric.convex_domainVoronoiCell hΩ s i) hs hc (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)

private lemma integrableOn_dist_sq_mul_of_isBounded {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {V_cell : Set X} (hV_meas : MeasurableSet V_cell)
    (hV_bdd : Bornology.IsBounded V_cell) {μ : Measure X} {ρ : X → ℝ}
    (hρ_int : IntegrableOn ρ V_cell μ) (z : X) :
    IntegrableOn (fun q : X ↦ dist z q ^ 2 * ρ q) V_cell μ := by
  obtain ⟨R, hR⟩ := hV_bdd.subset_closedBall z
  refine hρ_int.bdd_mul (c := max 0 R ^ 2)
    (((continuous_const.dist continuous_id).pow 2).aestronglyMeasurable)
    ((ae_restrict_mem hV_meas).mono fun q hq ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), dist_comm]
  exact pow_le_pow_left₀ dist_nonneg ((mem_closedBall.mp (hR hq)).trans (le_max_right 0 R)) 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Density-weighted Euclidean centroid
$c = (\int_V \rho(q)\,d\mu(q))^{-1} \int_V \rho(q) q\,d\mu(q)$ of a region $V \subseteq E$. -/
noncomputable def euclideanCentroid (V_cell : Set E) (μ : Measure E) (ρ : E → ℝ) : E :=
  (∫ q in V_cell, ρ q ∂μ)⁻¹ • ∫ q in V_cell, ρ q • q ∂μ
lemma euclideanCentroid_def (V_cell : Set E) (μ : Measure E) (ρ : E → ℝ) :
    euclideanCentroid V_cell μ ρ = (∫ q in V_cell, ρ q ∂μ)⁻¹ • ∫ q in V_cell, ρ q • q ∂μ := by rfl

/-- Weighted Huygens--Steiner identity on a measurable bounded region `V_cell` in a complete
separable real inner product space: for `∫ q in V_cell, ρ q ∂μ ≠ 0`, expanding around
`c = euclideanCentroid V_cell μ ρ` decomposes `∫ q in V_cell, dist y q ^ 2 * ρ q ∂μ`. -/
theorem setIntegral_dist_sq_eq_centroid_add [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {V_cell : Set E} (hV_meas : MeasurableSet V_cell)
    (hV_bdd : Bornology.IsBounded V_cell) {μ : Measure E} {ρ : E → ℝ}
    (hρ_int : IntegrableOn ρ V_cell μ) (hM : ∫ q in V_cell, ρ q ∂μ ≠ 0) (y : E) :
    ∫ q in V_cell, dist y q ^ 2 * ρ q ∂μ =
      (∫ q in V_cell, dist (euclideanCentroid V_cell μ ρ) q ^ 2 * ρ q ∂μ) +
        dist y (euclideanCentroid V_cell μ ρ) ^ 2 * ∫ q in V_cell, ρ q ∂μ := by
  set M : ℝ := ∫ q in V_cell, ρ q ∂μ
  set c : E := euclideanCentroid V_cell μ ρ
  obtain ⟨R, hR⟩ := hV_bdd.subset_closedBall (0 : E)
  have hmom_int : IntegrableOn (fun q : E ↦ ρ q • q) V_cell μ := by
    refine Integrable.mono' (hρ_int.norm.const_mul (max 0 R))
      (hρ_int.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
      ((ae_restrict_mem hV_meas).mono fun q hq ↦ ?_)
    have hqR : ‖q‖ ≤ R := by simpa using mem_closedBall.mp (hR hq)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hqR.trans (le_max_right 0 R)) (norm_nonneg _)
  have hsub_int : IntegrableOn (fun q : E ↦ ρ q • (q - c)) V_cell μ := by
    convert hmom_int.sub (hρ_int.smul_const c) using 1
    ext q; exact smul_sub (ρ q) q c
  have hint_sub : ∫ q in V_cell, ρ q • (q - c) ∂μ = 0 := by
    have hsmul_c : ∫ q in V_cell, ρ q • c ∂μ = M • c := by
      simpa [M] using integral_smul_const (μ := μ.restrict V_cell) ρ c
    have hMc : M • c = ∫ q in V_cell, ρ q • q ∂μ := by
      simp [c, euclideanCentroid_def, M, smul_inv_smul₀ hM]
    simp_rw [smul_sub]
    rw [integral_sub hmom_int (hρ_int.smul_const c), hsmul_c, hMc, sub_self]
  have hcross_int : IntegrableOn (fun q : E ↦ 2 * ⟪c - y, ρ q • (q - c)⟫_ℝ) V_cell μ :=
    ((innerSL ℝ (c - y)).integrable_comp hsub_int).const_mul 2
  have hcross_zero : ∫ q in V_cell, 2 * ⟪c - y, ρ q • (q - c)⟫_ℝ ∂μ = 0 := by
    have hcomm : ∫ q in V_cell, ⟪c - y, ρ q • (q - c)⟫_ℝ ∂μ =
        ⟪c - y, ∫ q in V_cell, ρ q • (q - c) ∂μ⟫_ℝ :=
      (innerSL ℝ (c - y)).integral_comp_comm hsub_int
    rw [integral_const_mul, hcomm, hint_sub, inner_zero_right, mul_zero]
  have h₁ : IntegrableOn (fun q : E ↦ dist c q ^ 2 * ρ q) V_cell μ :=
    integrableOn_dist_sq_mul_of_isBounded hV_meas hV_bdd hρ_int c
  have h₁₂ : IntegrableOn
      (fun q : E ↦ dist c q ^ 2 * ρ q + 2 * ⟪c - y, ρ q • (q - c)⟫_ℝ) V_cell μ :=
    h₁.add hcross_int
  have hexpand : (fun q : E ↦ dist y q ^ 2 * ρ q) =
      fun q : E ↦ (dist c q ^ 2 * ρ q + 2 * ⟪c - y, ρ q • (q - c)⟫_ℝ) + dist y c ^ 2 * ρ q := by
    ext q
    have hsplit : q - y = (q - c) + (c - y) := by abel
    rw [dist_comm y q, dist_comm c q, dist_comm y c, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      hsplit, norm_add_sq_real, real_inner_smul_right, real_inner_comm (c - y) (q - c)]
    ring
  rw [hexpand, integral_add h₁₂ (hρ_int.const_mul (dist y c ^ 2)), integral_add h₁ hcross_int,
    hcross_zero, add_zero, integral_const_mul]

/-- Unique global minimality of `euclideanCentroid`: when `0 < ∫ q in V_cell, ρ q ∂μ`,
`c = euclideanCentroid V_cell μ ρ` is the unique global minimizer of
`y ↦ ∫ q in V_cell, dist y q ^ 2 * ρ q ∂μ`. -/
theorem setIntegral_dist_sq_le_iff_eq_euclideanCentroid [CompleteSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {V_cell : Set E} (hV_meas : MeasurableSet V_cell)
    (hV_bdd : Bornology.IsBounded V_cell) {μ : Measure E} {ρ : E → ℝ}
    (hρ_int : IntegrableOn ρ V_cell μ) (hM_pos : 0 < ∫ q in V_cell, ρ q ∂μ) (y : E) :
    (∫ q in V_cell, dist (euclideanCentroid V_cell μ ρ) q ^ 2 * ρ q ∂μ ≤
        ∫ q in V_cell, dist y q ^ 2 * ρ q ∂μ) ∧
      (∫ q in V_cell, dist y q ^ 2 * ρ q ∂μ ≤
          ∫ q in V_cell, dist (euclideanCentroid V_cell μ ρ) q ^ 2 * ρ q ∂μ ↔
        y = euclideanCentroid V_cell μ ρ) := by
  rw [setIntegral_dist_sq_eq_centroid_add hV_meas hV_bdd hρ_int hM_pos.ne' y]
  have hnonneg : 0 ≤ dist y (euclideanCentroid V_cell μ ρ) ^ 2 * ∫ q in V_cell, ρ q ∂μ :=
    mul_nonneg (sq_nonneg _) hM_pos.le
  refine ⟨by linarith, ⟨fun hle ↦ ?_, fun hy ↦ by simp [hy]⟩⟩
  rcases mul_eq_zero.mp (le_antisymm (by linarith) hnonneg) with hsq | hM0
  · exact dist_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · exact (hM_pos.ne' hM0).elim

end EuclideanCentroidAndLloyd

/-! ### Joint Planar Non-Vacuity Verification on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2` -/

section PlanarNonVacuity

/-- Concrete joint non-vacuity verification on `Ω = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2`
verifying `coarseZeroForm`, `coarseNedelecForm`, `normalizedSourceDensity`, and
`domainGeodesicDist_eq_dist_of_convex` simultaneously. -/
theorem ball_two_model_nonvacuity :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
    let φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun x ↦ (2 + x 0) / 8, fun x ↦ (2 + x 1) / 8, fun x ↦ (4 - x 0 - x 1) / 8]
    let W : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1 / 3, 0], ![0, 2 / 3, 1]]
    let ψ := coarseZeroForm W φ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 4 - ‖x‖ ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsPartitionOfUnityOn ψ Ω ∧
      coarseNedelecForm ψ 0 1 0 e₀ = 1 / 8 ∧
      (∀ û : Fin 2 → ℝ,
        fderiv ℝ (fun y ↦ ∑ i : Fin 2, û i * ψ i y) 0 =
          (1 / 2 : ℝ) • ∑ i : Fin 2, ∑ j : Fin 2, (û i - û j) • coarseNedelecForm ψ i j 0) ∧
      ∫ x in Ω, normalizedSourceDensity Ω volume f x ∂volume = 1 ∧
      domainGeodesicDist Ω 0 e₀ = 1 := by
  intro Ω φ W ψ f e₀
  have hW : IsColumnStochastic W := ⟨fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num [W],
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two, W]; norm_num⟩
  have hcoord : ∀ x ∈ Ω, ∀ k : Fin 2, |x k| < 2 := fun x hx k ↦
    (PiLp.norm_apply_le x k).trans_lt (by simpa [Ω] using hx)
  have hφ : IsPartitionOfUnityOn φ Ω := ⟨fun i x hx ↦ by
    have h0 := abs_lt.mp (hcoord x hx 0); have h1 := abs_lt.mp (hcoord x hx 1)
    fin_cases i <;> dsimp [φ] <;> linarith, fun x _ ↦ by simp [Fin.sum_univ_three, φ]; ring⟩
  have hψ_pou : IsPartitionOfUnityOn ψ Ω := isPartitionOfUnityOn_coarseZeroForm hW hφ
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hψ₀_eq : ψ 0 = fun x ↦ (1 / 3 : ℝ) + ((1 / 8 : ℝ) * L₀ x + (1 / 24 : ℝ) * L₁ x) := by
    ext x; simp [ψ, coarseZeroForm_apply, Fin.sum_univ_three, W, φ, L₀, L₁]; ring
  have hψ₁_eq : ψ 1 = fun x ↦ (2 / 3 : ℝ) + ((-1 / 8 : ℝ) * L₀ x + (-1 / 24 : ℝ) * L₁ x) := by
    ext x; simp [ψ, coarseZeroForm_apply, Fin.sum_univ_three, W, φ, L₀, L₁]; ring
  have hd₀ : HasFDerivAt (ψ 0) ((1 / 8 : ℝ) • L₀ + (1 / 24 : ℝ) • L₁) 0 := by
    rw [hψ₀_eq]; simpa using (hasFDerivAt_const (1 / 3 : ℝ) 0).fun_add
      ((L₀.hasFDerivAt.const_mul (1 / 8 : ℝ)).fun_add (L₁.hasFDerivAt.const_mul (1 / 24 : ℝ)))
  have hd₁ : HasFDerivAt (ψ 1) ((-1 / 8 : ℝ) • L₀ + (-1 / 24 : ℝ) • L₁) 0 := by
    rw [hψ₁_eq]; simpa using (hasFDerivAt_const (2 / 3 : ℝ) 0).fun_add
      ((L₀.hasFDerivAt.const_mul (-1 / 8 : ℝ)).fun_add (L₁.hasFDerivAt.const_mul (-1 / 24 : ℝ)))
  have hdiff : ∀ j : Fin 2, DifferentiableAt ℝ (ψ j) 0 := fun j ↦ by
    fin_cases j
    · exact hd₀.differentiableAt
    · exact hd₁.differentiableAt
  have hned : coarseNedelecForm ψ 0 1 0 e₀ = 1 / 8 := by
    have hψ00 : ψ 0 0 = 1 / 3 := by rw [hψ₀_eq]; simp [L₀, L₁]
    have hψ10 : ψ 1 0 = 2 / 3 := by rw [hψ₁_eq]; simp [L₀, L₁]
    rw [coarseNedelecForm_apply, hd₀.fderiv, hd₁.fderiv]
    simp [hψ00, hψ10, L₀, L₁, e₀]; norm_num
  have hf_int : IntegrableOn f Ω volume :=
    ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 2)).mono_set ball_subset_closedBall
  have hf_nonneg : ∀ x ∈ Ω, 0 ≤ f x := fun x hx ↦ by
    have hx_norm : ‖x‖ < 2 := by simpa [Ω] using hx
    dsimp [f]; nlinarith [norm_nonneg x]
  have hf_pos : 0 < ∫ y in Ω, f y ∂volume := by
    let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    have hsub : B₁ ⊆ Ω := Metric.ball_subset_ball (by norm_num)
    have hB₁_pos : 0 < (volume B₁).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    have hlow_B₁ : ∫ _ in B₁, (3 : ℝ) ∂volume ≤ ∫ y in B₁, f y ∂volume :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hf_int.mono_set hsub) measurableSet_ball fun y hy ↦ by
        have hy_norm : ‖y‖ < 1 := by simpa [B₁] using hy
        dsimp [f]; nlinarith [norm_nonneg y]
    have hmono_B₁ : ∫ y in B₁, f y ∂volume ≤ ∫ y in Ω, f y ∂volume :=
      setIntegral_mono_set hf_int ((ae_restrict_mem measurableSet_ball).mono hf_nonneg)
        hsub.eventuallySubset
    rw [setIntegral_const, smul_eq_mul] at hlow_B₁
    linarith [Measure.real_def volume B₁]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := mem_ball_self (by norm_num)
  refine ⟨hψ_pou, hned, fun û ↦ fderiv_coarseExpansion_eq_half_sum_coarseNedelecForm
    isOpen_ball h0_mem hψ_pou.2 hdiff û, setIntegral_normalizedSourceDensity_eq_one hf_pos, ?_⟩
  rw [domainGeodesicDist_eq_dist_of_convex (convex_ball 0 2) (subset_closure h0_mem)
    (subset_closure (by simp [he₀_norm])), dist_zero_left, he₀_norm]

end PlanarNonVacuity

end Papers.arxiv_2509_10363

end
