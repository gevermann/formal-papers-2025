module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krisanu Sarkar, "Learning Beyond Euclid:
   Curvature-Adaptive Generalization for Neural Networks on Manifolds", arXiv:2507.02999 (v1),
   https://arxiv.org/abs/2507.02999. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import PaperLib.Geometry.Riemannian.GuntherComparison
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Topology.MetricSpace.BoundedLipschitz
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Problem Setup and Intrinsic Learning-Theoretic Quantities (`arXiv:2507.02999v1`, §3.1)

Formalizes the geometric and statistical-learning setup of Krisanu Sarkar, *Learning Beyond Euclid:
Curvature-Adaptive Generalization for Neural Networks on Manifolds* (`arXiv:2507.02999v1`, Section
3.1–3.3), directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Compact smooth boundaryless $d$-dimensional Riemannian manifolds `(M, g)` (`[CompactSpace M]`,
  `[IsManifold I ∞ M]`, `[IsRiemannianManifold I M]`) with geodesic metric `dist`, total Riemannian
  volume `TauCeti.riemannianTotalVolume I M`, global injectivity radius
  `TauCeti.Manifold.injectivityRadius I M`, and probability measure `μ : Measure M`.
- Sectional curvature two-sided bounds `HasSectionalCurvatureBounds I M κ_min κ_max`
  ($\kappa_{\min} \le \sec \le \kappa_{\max}$).
- Euclidean unit-ball volume `euclideanUnitBallVolume d` ($\omega_d$) and infimal geodesic ball
  volume `minGeodesicBallVolume I M r` ($\inf_{x \in \mathcal{M}} \mathrm{Vol}_g(B(x, r))$).
- Bounded $L$-Lipschitz hypothesis classes `Metric.lipschitzBoundedBySet M L B`, uniform covering
  numbers `ProbabilityTheory.supCoveringNumber`, empirical and population Rademacher complexities,
  the Dudley entropy-integral objective `dudleyObjective`, the curvature penalty
  `curvaturePenalty` ($\psi(\kappa, L) = \sqrt{|\kappa|} / L$) and its negative-curvature variant
  `negCurvaturePenalty`, the explicit curvature-adaptive rate functional `rademacherRateTerm`, and
  population/empirical risks `populationRisk` / `empiricalRisk` (plus unary loss specializations).

## Main declarations (in `Papers.«arxiv-2507.02999»`)

- `HasSectionalCurvatureBounds`, `HasSectionalCurvatureBounds.le_max`,
  `HasSectionalCurvatureBounds.min_le`: two-sided sectional curvature bounds on `(M, g)`.
- `euclideanUnitBallVolume`, `minGeodesicBallVolume`: $\omega_d$ and
  $\inf_{x \in \mathcal{M}} \mathrm{Vol}_g(B(x, r))$, with positivity and comparison APIs.
- `curvaturePenalty`, `negCurvaturePenalty`, `dudleyObjective`, `rademacherRateTerm`: complexity
  and curvature-penalty functionals of Theorem 3.3 and Corollary 3.4.
- `populationRisk`, `empiricalRisk`, `unaryPopulationRisk`, `unaryEmpiricalRisk`: population and
  empirical risks for point-dependent and unary $L_\ell$-Lipschitz losses.

## Source correspondence

- `main.tex` (`arXiv:2507.02999v1`):
  - Lines 75–87 (§3.1 Problem Setup): `HasSectionalCurvatureBounds`,
    `compact_manifold_setup_properties`, `populationRisk`, `empiricalRisk`.
  - Lines 96, 105 (§3.2 Covering Numbers): `minGeodesicBallVolume`, `euclideanUnitBallVolume`.
  - Lines 128–145, 488, 561, 581 (§3.3 Rademacher & Generalization): `dudleyObjective`,
    `curvaturePenalty`, `negCurvaturePenalty`, `rademacherRateTerm`.

## Formalization notes

None in the foundational definitions; statement discrepancies in Theorem 3.2, the prose display on
line 117, the $d = 2$ Dudley evaluation in Theorem 3.3, and the unscaled confidence term in
Corollary 3.4 are documented in `README.md#formalization-notes` and `Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_02999

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module
  ProbabilityTheory Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace
  TauCeti Topology

/-! ### 1. Sectional Curvature Bounds and Standing Compact Manifold Properties -/

section GeometrySetup

/-- Two-sided sectional curvature bound $\kappa_{\min} \le \sec \le \kappa_{\max}$ on all
nondegenerate tangent $2$-planes of a smooth boundaryless Riemannian manifold `(M, g)`. -/
def HasSectionalCurvatureBounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (κ_min κ_max : ℝ) : Prop :=
  ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u w ∈ Icc κ_min κ_max

theorem hasSectionalCurvatureBounds_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (κ_min κ_max : ℝ) :
    HasSectionalCurvatureBounds I M κ_min κ_max =
      ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u w ∈ Icc κ_min κ_max := by
  rfl

@[simp]
theorem hasSectionalCurvatureBounds_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {κ_min κ_max : ℝ} :
    HasSectionalCurvatureBounds I M κ_min κ_max ↔
      ∀ (x : M) (u w : TangentSpace I x), LinearIndependent ℝ ![u, w] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u w ∈ Icc κ_min κ_max := by
  rfl

/-- Lower sectional curvature projection $\kappa_{\min} \le \sec$ from
`HasSectionalCurvatureBounds`. -/
theorem HasSectionalCurvatureBounds.min_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {κ_min κ_max : ℝ} (h : HasSectionalCurvatureBounds I M κ_min κ_max)
    (x : M) (u w : TangentSpace I x) (hli : LinearIndependent ℝ ![u, w]) :
    κ_min ≤ (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u w :=
  (h x u w hli).1

/-- Upper sectional curvature projection $\sec \le \kappa_{\max}$ from
`HasSectionalCurvatureBounds`. -/
theorem HasSectionalCurvatureBounds.le_max
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {κ_min κ_max : ℝ} (h : HasSectionalCurvatureBounds I M κ_min κ_max)
    (x : M) (u w : TangentSpace I x) (hli : LinearIndependent ℝ ![u, w]) :
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u w ≤ κ_max :=
  (h x u w hli).2

/-- Volume $\omega_d = \mathrm{Vol}(B_1(\mathbb{R}^d))$ of the unit ball in $\mathbb{R}^d$. -/
def euclideanUnitBallVolume (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

theorem euclideanUnitBallVolume_def (d : ℕ) :
    euclideanUnitBallVolume d =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  rfl

/-- Relation $\omega_d = \sigma_{d - 1} / d$ between the unit-ball volume in $\mathbb{R}^d$ and
the $(d - 1)$-sphere area `unitSphereVolume d` for $d \ge 1$. -/
theorem euclideanUnitBallVolume_eq_unitSphereVolume_div {d : ℕ} (hd : 1 ≤ d) :
    euclideanUnitBallVolume d = unitSphereVolume d / (d : ℝ) :=
  (Manifold.unitSphereVolume_div_eq_volume_ball hd).symm

/-- Strict positivity $\omega_d > 0$ of the Euclidean unit-ball volume for every $d \ge 1$. -/
theorem euclideanUnitBallVolume_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < euclideanUnitBallVolume d := by
  rw [euclideanUnitBallVolume_eq_unitSphereVolume_div hd]
  exact div_pos (unitSphereVolume_pos hd) (Nat.cast_pos.mpr (by omega))

@[simp]
theorem euclideanUnitBallVolume_nonneg (d : ℕ) :
    0 ≤ euclideanUnitBallVolume d :=
  ENNReal.toReal_nonneg

/-- Infimal Riemannian geodesic ball volume $\inf_{x \in \mathcal{M}} \mathrm{Vol}_g(B(x, r))$
across a Riemannian manifold `(M, g)`. -/
def minGeodesicBallVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (r : ℝ) : ℝ :=
  sInf (Set.range fun x : M ↦ (TauCeti.riemannianVolume I M).real (Metric.ball x r))

theorem minGeodesicBallVolume_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (r : ℝ) :
    minGeodesicBallVolume I M r =
      sInf (Set.range fun x : M ↦ (TauCeti.riemannianVolume I M).real (Metric.ball x r)) := by
  rfl

/-- Every geodesic ball of radius $r$ has volume at least `minGeodesicBallVolume I M r`. -/
theorem minGeodesicBallVolume_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x : M) (r : ℝ) :
    minGeodesicBallVolume I M r ≤ (TauCeti.riemannianVolume I M).real (Metric.ball x r) :=
  csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact measureReal_nonneg⟩ ⟨x, rfl⟩

/-- Greatest-lower-bound criterion for `minGeodesicBallVolume` on a nonempty manifold. -/
theorem le_minGeodesicBallVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {c r : ℝ}
    (h : ∀ x : M, c ≤ (TauCeti.riemannianVolume I M).real (Metric.ball x r)) :
    c ≤ minGeodesicBallVolume I M r :=
  le_csInf (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)

@[simp]
theorem minGeodesicBallVolume_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (r : ℝ) :
    0 ≤ minGeodesicBallVolume I M r :=
  Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact measureReal_nonneg)

/-- Verification of the Section 3.1 standing setup on any nonempty compact boundaryless smooth
Riemannian manifold `(M, g)`: the global injectivity radius is strictly positive, the Riemannian
volume measure has finite total mass, and `riemannianTotalVolume I M > 0`. -/
theorem compact_manifold_setup_properties
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [MetricSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    0 < injectivityRadius I M ∧
      TauCeti.riemannianVolume I M univ < ⊤ ∧
      0 < TauCeti.riemannianTotalVolume I M := by
  have hfin : TauCeti.riemannianVolume I M univ < ⊤ := by
    rw [← TauCeti.ofReal_riemannianTotalVolume (I := I) (M := M)]
    exact ENNReal.ofReal_lt_top
  exact ⟨injectivityRadius_pos_of_compactSpace (I := I) (M := M), hfin,
    TauCeti.riemannianTotalVolume_pos (I := I) (M := M)⟩

end GeometrySetup

/-! ### 2. Curvature Penalties, Dudley Objective, Rate Functional, and Risks -/

section LearningSetup

/-- Curvature penalty $\psi(\kappa, L) = \sqrt{|\kappa|} / L$ from Theorem 3.3 (`main.tex:134,
561`). -/
def curvaturePenalty (κ L : ℝ) : ℝ :=
  √|κ| / L

theorem curvaturePenalty_def (κ L : ℝ) :
    curvaturePenalty κ L = √|κ| / L := by
  rfl

@[simp]
theorem curvaturePenalty_zero_left (L : ℝ) :
    curvaturePenalty 0 L = 0 := by
  simp [curvaturePenalty]

theorem curvaturePenalty_nonneg {κ L : ℝ} (hL : 0 ≤ L) :
    0 ≤ curvaturePenalty κ L :=
  div_nonneg (Real.sqrt_nonneg _) hL

/-- One-sided negative-curvature penalty $\psi_-(\kappa, L) = \sqrt{\max(0, -\kappa)} / L$ from
Appendix Theorem 3 and Corollary 1 (`main.tex:488, 581, 632`), which vanishes when $\kappa \ge 0$
and coincides with `curvaturePenalty κ L` when $\kappa \le 0$. -/
def negCurvaturePenalty (κ L : ℝ) : ℝ :=
  √(max 0 (-κ)) / L

theorem negCurvaturePenalty_def (κ L : ℝ) :
    negCurvaturePenalty κ L = √(max 0 (-κ)) / L := by
  rfl

@[simp]
theorem negCurvaturePenalty_of_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (L : ℝ) :
    negCurvaturePenalty κ L = 0 := by
  rw [negCurvaturePenalty, max_eq_left (neg_nonpos.mpr hκ), Real.sqrt_zero, zero_div]

theorem negCurvaturePenalty_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) (L : ℝ) :
    negCurvaturePenalty κ L = curvaturePenalty κ L := by
  rw [negCurvaturePenalty, curvaturePenalty, max_eq_right (neg_nonneg.mpr hκ), abs_of_nonpos hκ]

theorem negCurvaturePenalty_le_curvaturePenalty {κ L : ℝ} (hL : 0 ≤ L) :
    negCurvaturePenalty κ L ≤ curvaturePenalty κ L := by
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) hL
  exact max_le (abs_nonneg κ) (neg_le_abs κ)

/-- The bracketed Dudley entropy-integral upper bound
$4\delta + \frac{12}{\sqrt{n}} \int_\delta^B \sqrt{\log N_\infty(\varepsilon, \mathcal{F})}
\,\mathrm{d}\varepsilon$ appearing inside $\inf_{\alpha > 0}$ in Theorem 3.3 (`main.tex:128,
497`). -/
def dudleyObjective {α : Type*} (ℱ : Set (α → ℝ)) (B : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  4 * δ + (12 / √(n : ℝ)) *
    ∫ ε in δ..B, √(Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ))

theorem dudleyObjective_def {α : Type*} (ℱ : Set (α → ℝ)) (B : ℝ) (n : ℕ) (δ : ℝ) :
    dudleyObjective ℱ B n δ =
      4 * δ + (12 / √(n : ℝ)) *
        ∫ ε in δ..B, √(Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ)) := by
  rfl

/-- Intrinsic curvature-adaptive rate functional
$\frac{\sqrt{d \log(L \sqrt{n}) + \psi(\kappa_{\max}, L)}}{n^{1/d}}$ from Theorem 3.3 and
Corollary 3.4 (`main.tex:132, 144`). -/
def rademacherRateTerm (d : ℕ) (κ_max L : ℝ) (n : ℕ) : ℝ :=
  √((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) /
    (n : ℝ) ^ (1 / (d : ℝ))

theorem rademacherRateTerm_def (d : ℕ) (κ_max L : ℝ) (n : ℕ) :
    rademacherRateTerm d κ_max L n =
      √((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) /
        (n : ℝ) ^ (1 / (d : ℝ)) := by
  rfl

/-- Zero-curvature Euclidean recovery identity for `rademacherRateTerm` (`main.tex:150, 633`). -/
@[simp]
theorem rademacherRateTerm_zero_curvature (d : ℕ) (L : ℝ) (n : ℕ) :
    rademacherRateTerm d 0 L n =
      √((d : ℝ) * Real.log (L * √(n : ℝ))) / (n : ℝ) ^ (1 / (d : ℝ)) := by
  simp [rademacherRateTerm]

theorem rademacherRateTerm_nonneg (d : ℕ) (κ_max L : ℝ) (n : ℕ) :
    0 ≤ rademacherRateTerm d κ_max L n :=
  div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Population risk $R(f) = \int_{\mathcal{M}} \ell(x, f(x))\,\mathrm{d}\mu(x)$ under a
point-dependent loss $\ell : \mathcal{M} \to \mathbb{R} \to \mathbb{R}$. -/
def populationRisk {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (ℓ : M → ℝ → ℝ) (f : M → ℝ) : ℝ :=
  ∫ x, ℓ x (f x) ∂μ

theorem populationRisk_def {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (ℓ : M → ℝ → ℝ) (f : M → ℝ) :
    populationRisk μ ℓ f = ∫ x, ℓ x (f x) ∂μ := by
  rfl

/-- Empirical risk $\hat{R}_n(S, f) = \frac{1}{n} \sum_{i = 0}^{n - 1} \ell(S_i, f(S_i))$ on an
$n$-point sample $S : \mathrm{Fin}\,n \to \mathcal{M}$. -/
def empiricalRisk {M : Type*} {n : ℕ} (S : Fin n → M)
    (ℓ : M → ℝ → ℝ) (f : M → ℝ) : ℝ :=
  empiricalExpectation S (fun x ↦ ℓ x (f x))

theorem empiricalRisk_def {M : Type*} {n : ℕ} (S : Fin n → M)
    (ℓ : M → ℝ → ℝ) (f : M → ℝ) :
    empiricalRisk S ℓ f = empiricalExpectation S (fun x ↦ ℓ x (f x)) := by
  rfl

theorem empiricalRisk_eq_sum {M : Type*} {n : ℕ} (S : Fin n → M)
    (ℓ : M → ℝ → ℝ) (f : M → ℝ) :
    empiricalRisk S ℓ f = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i) (f (S i)) := by
  simp [empiricalRisk, empiricalExpectation_def]

/-- Unary population risk $R(f) = \int_{\mathcal{M}} \ell(f(x))\,\mathrm{d}\mu(x)$ for a
prediction loss $\ell : \mathbb{R} \to \mathbb{R}$. -/
def unaryPopulationRisk {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (ℓ : ℝ → ℝ) (f : M → ℝ) : ℝ :=
  populationRisk μ (fun _ t ↦ ℓ t) f

theorem unaryPopulationRisk_def {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (ℓ : ℝ → ℝ) (f : M → ℝ) :
    unaryPopulationRisk μ ℓ f = ∫ x, ℓ (f x) ∂μ := by
  rfl

@[simp]
theorem populationRisk_const_left {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (ℓ : ℝ → ℝ) (f : M → ℝ) :
    populationRisk μ (fun _ t ↦ ℓ t) f = unaryPopulationRisk μ ℓ f := by
  rfl

/-- Unary empirical risk $\hat{R}_n(S, f) = \frac{1}{n} \sum_{i = 0}^{n - 1} \ell(f(S_i))$. -/
def unaryEmpiricalRisk {M : Type*} {n : ℕ} (S : Fin n → M)
    (ℓ : ℝ → ℝ) (f : M → ℝ) : ℝ :=
  empiricalRisk S (fun _ t ↦ ℓ t) f

theorem unaryEmpiricalRisk_def {M : Type*} {n : ℕ} (S : Fin n → M)
    (ℓ : ℝ → ℝ) (f : M → ℝ) :
    unaryEmpiricalRisk S ℓ f = empiricalExpectation S (fun x ↦ ℓ (f x)) := by
  rfl

@[simp]
theorem empiricalRisk_const_left {M : Type*} {n : ℕ} (S : Fin n → M)
    (ℓ : ℝ → ℝ) (f : M → ℝ) :
    empiricalRisk S (fun _ t ↦ ℓ t) f = unaryEmpiricalRisk S ℓ f := by
  rfl

/-- Centering invariance of the generalization gap $R(f) - \hat{R}_n(S, f)$ under subtracting a
constant offset $c$ from a unary integrable loss $\ell : \mathbb{R} \to \mathbb{R}$ when $n \ge 1$
and $\mu$ is a probability measure. -/
theorem unaryPopulationRisk_sub_unaryEmpiricalRisk_sub_const
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (S : Fin n → M) {ℓ : ℝ → ℝ} {f : M → ℝ}
    (hint : Integrable (fun x ↦ ℓ (f x)) μ) (c : ℝ) :
    unaryPopulationRisk μ (fun t ↦ ℓ t - c) f -
        unaryEmpiricalRisk S (fun t ↦ ℓ t - c) f =
      unaryPopulationRisk μ ℓ f - unaryEmpiricalRisk S ℓ f := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpop : unaryPopulationRisk μ (fun t ↦ ℓ t - c) f = unaryPopulationRisk μ ℓ f - c := by
    rw [unaryPopulationRisk_def, integral_sub hint (integrable_const c), integral_const,
      probReal_univ, one_smul, unaryPopulationRisk_def]
  have hemp : unaryEmpiricalRisk S (fun t ↦ ℓ t - c) f = unaryEmpiricalRisk S ℓ f - c := by
    rw [unaryEmpiricalRisk, empiricalRisk_eq_sum, unaryEmpiricalRisk, empiricalRisk_eq_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hn0]
  rw [hpop, hemp]
  ring

end LearningSetup

end Papers.arxiv_2507_02999

end
