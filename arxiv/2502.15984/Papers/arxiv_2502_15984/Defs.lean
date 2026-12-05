module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Johann S. Brauchart, "On the
   lower bounds for the spherical cap discrepancy", arXiv:2502.15984,
   https://arxiv.org/abs/2502.15984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.RingTheory.Binomial
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Core Definitions for Spherical Cap Discrepancy Lower Bounds

Formalizes the foundational mathematical objects, discrepancy functionals, Pochhammer symbols,
and explicit dimensional constants from Dmitriy Bilyk and Johann S. Brauchart, *On the lower
bounds for the spherical cap discrepancy* (`arXiv:2502.15984`).

## Main declarations

* `Papers.arxiv_2502_15984.SpherePt`, `Papers.arxiv_2502_15984.uniformSphere`:
  the Euclidean unit sphere $\mathbb{S}^d \subset \mathbb{R}^{d+1}$ and its normalized uniform
  surface area probability measure $\sigma_d$.
* `Papers.arxiv_2502_15984.sphericalCap`:
  the closed spherical cap $C(\mathbf{x}, t) = \{\mathbf{z} \in \mathbb{S}^d :
  \langle \mathbf{z}, \mathbf{x} \rangle \ge t\}$.
* `Papers.arxiv_2502_15984.sphericalCapDiscrepancy`,
  `Papers.arxiv_2502_15984.measureCapDiscrepancy`,
  `Papers.arxiv_2502_15984.hausdorffCapDiscrepancy`:
  the discrete $N$-point spherical cap $\mathbb{L}_2$-discrepancy $D_{\mathbb{L}_2}^{\mathrm{C}}$,
  the general Borel-measure cap $\mathbb{L}_2$-discrepancy, and the $s$-dimensional Hausdorff
  measure spherical cap $\mathbb{L}_2$-discrepancy $D_{\mathbb{L}_2, s}^{\mathrm{C}}$.
* `Papers.arxiv_2502_15984.IsLowerAhlforsDavidRegular`,
  `Papers.arxiv_2502_15984.IsRectifiableCurve`,
  `Papers.arxiv_2502_15984.curveLength`:
  lower Ahlfors–David regularity and rectifiable curves with Hausdorff length on $\mathbb{S}^d$.
* `Papers.arxiv_2502_15984.pochhammer`:
  rising factorial $(a)_n$ with binomial, Gamma, and Legendre duplication identities.
* `Papers.arxiv_2502_15984.stolarskyConst`,
  `Papers.arxiv_2502_15984.uniformBoundConst`,
  `Papers.arxiv_2502_15984.asympBoundConst`,
  `Papers.arxiv_2502_15984.powerDistDiscrepancy`,
  `Papers.arxiv_2502_15984.powerAsympConst`:
  the Stolarsky invariance constant $C_d$, the explicit uniform lower-bound constant $c_d^*$,
  the asymptotic constant $c_d^{***}$, the $\alpha$-power distance functional $S_\alpha$, and
  its asymptotic lower-bound constant $c_{\alpha, d}^{\mathrm{asymp}}$.

## Source correspondence

* `Lower_bound_spherical_discrepancy_d_sphere_03.tex` (`arXiv:2502.15984`):
  `\label{eq:discdef}`, `\label{eq:c.d.s.asymp}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_15984

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

/-! ### Unit sphere, normalized surface measure, and spherical caps -/

/-- A point on the unit sphere $\mathbb{S}^d \subset \mathbb{R}^{d+1}$. -/
abbrev SpherePt (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- The normalized uniform surface area probability measure $\sigma_d$ on $\mathbb{S}^d$. -/
def uniformSphere (d : ℕ) : Measure (SpherePt d) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

theorem uniformSphere_def (d : ℕ) :
    uniformSphere d =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rfl

/-- For every ambient sphere dimension $d \ge 0$, $\sigma_d$ is a probability measure on
$\mathbb{S}^d \subset \mathbb{R}^{d+1}$. -/
instance isProbabilityMeasure_uniformSphere (d : ℕ) :
    IsProbabilityMeasure (uniformSphere d) := by
  rw [uniformSphere_def]
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) := by infer_instance
  infer_instance

/-- Closed spherical cap $C(\mathbf{x}, t) = \{\mathbf{z} \in \mathbb{S}^d :
\langle \mathbf{z}, \mathbf{x} \rangle \ge t\}$ on $\mathbb{S}^d$. -/
def sphericalCap {d : ℕ} (x : SpherePt d) (t : ℝ) : Set (SpherePt d) :=
  {z : SpherePt d |
    t ≤ ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫}

theorem sphericalCap_def {d : ℕ} (x : SpherePt d) (t : ℝ) :
    sphericalCap x t =
      {z : SpherePt d |
        t ≤ ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫} := by
  rfl

@[simp]
theorem mem_sphericalCap {d : ℕ} {x z : SpherePt d} {t : ℝ} :
    z ∈ sphericalCap x t ↔
      t ≤ ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rfl

/-- Every spherical cap $C(\mathbf{x}, t)$ is a closed subset of $\mathbb{S}^d$. -/
theorem isClosed_sphericalCap {d : ℕ} (x : SpherePt d) (t : ℝ) :
    IsClosed (sphericalCap x t) := by
  rw [sphericalCap_def]
  exact isClosed_le continuous_const
    (Continuous.inner continuous_subtype_val continuous_const)

/-- Every spherical cap $C(\mathbf{x}, t)$ is Borel measurable in $\mathbb{S}^d$. -/
theorem measurableSet_sphericalCap {d : ℕ} (x : SpherePt d) (t : ℝ) :
    MeasurableSet (sphericalCap x t) :=
  (isClosed_sphericalCap x t).measurableSet

/-! ### Discrete, measure-theoretic, and Hausdorff spherical cap $\mathbb{L}_2$-discrepancy -/

/-- The spherical cap $\mathbb{L}_2$-discrepancy $D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1,
\dots, \mathbf{x}_N)$ of an $N$-point configuration on $\mathbb{S}^d$:
$$\sqrt{\int_{-1}^1 \int_{\mathbb{S}^d} \left| \frac{|\{k : \mathbf{x}_k \in C(\mathbf{x}, t)\}|}{N}
  - \sigma_d(C(\mathbf{x}, t)) \right|^2 d\sigma_d(\mathbf{x}) \, dt}.$$ -/
def sphericalCapDiscrepancy {d N : ℕ} (x : Fin N → SpherePt d) : ℝ :=
  Real.sqrt
    (∫ t in Icc (-1 : ℝ) 1,
      ∫ x₀ : SpherePt d,
        |(Nat.card {k : Fin N // x k ∈ sphericalCap x₀ t} : ℝ) / (N : ℝ) -
            (uniformSphere d).real (sphericalCap x₀ t)| ^ 2
        ∂uniformSphere d)

theorem sphericalCapDiscrepancy_def {d N : ℕ} (x : Fin N → SpherePt d) :
    sphericalCapDiscrepancy x =
      Real.sqrt
        (∫ t in Icc (-1 : ℝ) 1,
          ∫ x₀ : SpherePt d,
            |(Nat.card {k : Fin N // x k ∈ sphericalCap x₀ t} : ℝ) / (N : ℝ) -
                (uniformSphere d).real (sphericalCap x₀ t)| ^ 2
            ∂uniformSphere d) := by
  rfl

/-- The spherical cap $\mathbb{L}_2$-discrepancy is always nonnegative. -/
theorem sphericalCapDiscrepancy_nonneg {d N : ℕ} (x : Fin N → SpherePt d) :
    0 ≤ sphericalCapDiscrepancy x := by
  rw [sphericalCapDiscrepancy_def]
  exact Real.sqrt_nonneg _

/-- Empirical probability measure $\frac{1}{N} \sum_{k=1}^N \delta_{\mathbf{x}_k}$ on
$\mathbb{S}^d$ generated by $N$ points. -/
def empiricalSphereMeasure {d N : ℕ} (x : Fin N → SpherePt d) : Measure (SpherePt d) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ k : Fin N, Measure.dirac (x k)

theorem empiricalSphereMeasure_def {d N : ℕ} (x : Fin N → SpherePt d) :
    empiricalSphereMeasure x = ((N : ℝ≥0∞)⁻¹) • ∑ k : Fin N, Measure.dirac (x k) := by
  rfl

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (μ : α → Measure β) (t : Set β) :
    (∑ k ∈ s, μ k) t = ∑ k ∈ s, μ k t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.add_apply, ih]

/-- For $N \ge 1$, the empirical measure of $N$ points on $\mathbb{S}^d$ is a probability
measure. -/
theorem isProbabilityMeasure_empiricalSphereMeasure {d N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → SpherePt d) :
    IsProbabilityMeasure (empiricalSphereMeasure x) where
  measure_univ := by
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [empiricalSphereMeasure_def, _root_.smul_apply, finset_sum_measure_apply, smul_eq_mul]
    simp only [Measure.dirac_apply_of_mem (mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N)

/-- General Borel-measure spherical cap $\mathbb{L}_2$-discrepancy on $\mathbb{S}^d$:
$$\sqrt{\int_{-1}^1 \int_{\mathbb{S}^d} \left| \nu(C(\mathbf{x}, t)) - \sigma_d(C(\mathbf{x}, t))
  \right|^2 d\sigma_d(\mathbf{x}) \, dt}.$$ -/
def measureCapDiscrepancy {d : ℕ} (ν : Measure (SpherePt d)) : ℝ :=
  Real.sqrt
    (∫ t in Icc (-1 : ℝ) 1,
      ∫ x₀ : SpherePt d,
        |ν.real (sphericalCap x₀ t) - (uniformSphere d).real (sphericalCap x₀ t)| ^ 2
        ∂uniformSphere d)

theorem measureCapDiscrepancy_def {d : ℕ} (ν : Measure (SpherePt d)) :
    measureCapDiscrepancy ν =
      Real.sqrt
        (∫ t in Icc (-1 : ℝ) 1,
          ∫ x₀ : SpherePt d,
            |ν.real (sphericalCap x₀ t) - (uniformSphere d).real (sphericalCap x₀ t)| ^ 2
            ∂uniformSphere d) := by
  rfl

theorem measureCapDiscrepancy_nonneg {d : ℕ} (ν : Measure (SpherePt d)) :
    0 ≤ measureCapDiscrepancy ν := by
  rw [measureCapDiscrepancy_def]
  exact Real.sqrt_nonneg _

private lemma natCard_subtype_eq_sum_indicator {α : Type*} [Fintype α] (s : Set α) :
    (Nat.card {k : α // k ∈ s} : ℝ) = ∑ k : α, s.indicator (1 : α → ℝ) k := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ s)))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter] at hk
    simp [hk.2]
  · intro k _ hk
    rw [Finset.mem_filter] at hk
    have hns : k ∉ s := fun hks ↦ hk ⟨Finset.mem_univ k, hks⟩
    simp [hns]

/-- Real evaluation of `empiricalSphereMeasure` on a spherical cap equals the normalized point
count $|\{k : \mathbf{x}_k \in C(\mathbf{x}_0, t)\}| / N$. -/
theorem empiricalSphereMeasure_real_sphericalCap {d N : ℕ} (x : Fin N → SpherePt d)
    (x₀ : SpherePt d) (t : ℝ) :
    (empiricalSphereMeasure x).real (sphericalCap x₀ t) =
      (Nat.card {k : Fin N // x k ∈ sphericalCap x₀ t} : ℝ) / (N : ℝ) := by
  have hm := measurableSet_sphericalCap x₀ t
  rw [measureReal_def, empiricalSphereMeasure_def, _root_.smul_apply,
    finset_sum_measure_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul]
  congr 1
  have hcard := natCard_subtype_eq_sum_indicator {k : Fin N | x k ∈ sphericalCap x₀ t}
  simp only [Set.mem_ofPred_eq] at hcard
  rw [hcard, ENNReal.toReal_sum (fun k _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : x k ∈ sphericalCap x₀ t
  · rw [Measure.dirac_apply' _ hm, Set.indicator_of_mem hk,
      Set.indicator_of_mem (show k ∈ {k : Fin N | x k ∈ sphericalCap x₀ t} from hk)]
    simp
  · rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem hk,
      Set.indicator_of_notMem (show k ∉ {k : Fin N | x k ∈ sphericalCap x₀ t} from hk)]
    simp

/-- The discrete spherical cap $\mathbb{L}_2$-discrepancy agrees with `measureCapDiscrepancy`
evaluated at `empiricalSphereMeasure x`. -/
theorem sphericalCapDiscrepancy_eq_measureCapDiscrepancy {d N : ℕ} (x : Fin N → SpherePt d) :
    sphericalCapDiscrepancy x = measureCapDiscrepancy (empiricalSphereMeasure x) := by
  simp_rw [sphericalCapDiscrepancy_def, measureCapDiscrepancy_def,
    empiricalSphereMeasure_real_sphericalCap]

/-- The $s$-dimensional Hausdorff spherical cap $\mathbb{L}_2$-discrepancy
$D_{\mathbb{L}_2, s}^{\mathrm{C}}(\mathbf{X})$ of a subset $\mathbf{X} \subseteq \mathbb{S}^d$:
$$\sqrt{\int_{-1}^1 \int_{\mathbb{S}^d} \left|
  \frac{\mathcal{H}_s(\mathbf{X} \cap C(\mathbf{x}, t))}{\mathcal{H}_s(\mathbf{X})}
  - \sigma_d(C(\mathbf{x}, t)) \right|^2 d\sigma_d(\mathbf{x}) \, dt}.$$ -/
def hausdorffCapDiscrepancy {d : ℕ} (s : ℝ) (X : Set (SpherePt d)) : ℝ :=
  Real.sqrt
    (∫ t in Icc (-1 : ℝ) 1,
      ∫ x₀ : SpherePt d,
        |μH[s].real (X ∩ sphericalCap x₀ t) / μH[s].real X -
            (uniformSphere d).real (sphericalCap x₀ t)| ^ 2
        ∂uniformSphere d)

theorem hausdorffCapDiscrepancy_def {d : ℕ} (s : ℝ) (X : Set (SpherePt d)) :
    hausdorffCapDiscrepancy s X =
      Real.sqrt
        (∫ t in Icc (-1 : ℝ) 1,
          ∫ x₀ : SpherePt d,
            |μH[s].real (X ∩ sphericalCap x₀ t) / μH[s].real X -
                (uniformSphere d).real (sphericalCap x₀ t)| ^ 2
            ∂uniformSphere d) := by
  rfl

theorem hausdorffCapDiscrepancy_nonneg {d : ℕ} (s : ℝ) (X : Set (SpherePt d)) :
    0 ≤ hausdorffCapDiscrepancy s X := by
  rw [hausdorffCapDiscrepancy_def]
  exact Real.sqrt_nonneg _

/-- Probability measure $\mu_{\mathbf{X}} = \mathcal{H}_s(\mathbf{X})^{-1}
\mathcal{H}_s|_{\mathbf{X}}$ obtained by normalizing the $s$-dimensional Hausdorff measure
restricted to $\mathbf{X} \subseteq \mathbb{S}^d$. -/
def normalizedHausdorffMeasure {d : ℕ} (s : ℝ) (X : Set (SpherePt d)) : Measure (SpherePt d) :=
  (μH[s] X)⁻¹ • (μH[s].restrict X)

theorem normalizedHausdorffMeasure_def {d : ℕ} (s : ℝ) (X : Set (SpherePt d)) :
    normalizedHausdorffMeasure s X = (μH[s] X)⁻¹ • (μH[s].restrict X) := by
  rfl

/-- When $0 < \mathcal{H}_s(\mathbf{X}) < \infty$, `normalizedHausdorffMeasure s X` is a
probability measure on $\mathbb{S}^d$. -/
theorem isProbabilityMeasure_normalizedHausdorffMeasure {d : ℕ} {s : ℝ} {X : Set (SpherePt d)}
    (hpos : 0 < μH[s] X) (hfin : μH[s] X ≠ ⊤) :
    IsProbabilityMeasure (normalizedHausdorffMeasure s X) where
  measure_univ := by
    rw [normalizedHausdorffMeasure_def, _root_.smul_apply,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin

/-- For any subset $\mathbf{X} \subseteq \mathbb{S}^d$, `hausdorffCapDiscrepancy s X` coincides
with `measureCapDiscrepancy (normalizedHausdorffMeasure s X)`. -/
theorem hausdorffCapDiscrepancy_eq_measureCapDiscrepancy {d : ℕ} {s : ℝ} {X : Set (SpherePt d)} :
    hausdorffCapDiscrepancy s X = measureCapDiscrepancy (normalizedHausdorffMeasure s X) := by
  simp only [hausdorffCapDiscrepancy_def, measureCapDiscrepancy_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  have hm := measurableSet_sphericalCap x₀ t
  simp only [measureReal_def, normalizedHausdorffMeasure_def, _root_.smul_apply,
    Measure.restrict_apply hm, inter_comm, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]

/-- At $s = 0$, the $0$-dimensional Hausdorff spherical cap discrepancy of the image of $N \ge 1$
pairwise distinct points $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$ coincides with the
discrete spherical cap $\mathbb{L}_2$-discrepancy $D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1,
\dots, \mathbf{x}_N)$. -/
theorem hausdorffCapDiscrepancy_zero_range_eq {d N : ℕ} (hN : 1 ≤ N)
    {x : Fin N → SpherePt d} (hinj : Function.Injective x) :
    hausdorffCapDiscrepancy 0 (Set.range x) = sphericalCapDiscrepancy x := by
  classical
  have hcount : ∀ S : Finset (SpherePt d), μH[0] (S : Set (SpherePt d)) = S.card := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.coe_insert, ← singleton_union,
        measure_union (disjoint_singleton_left.mpr ha) (S.finite_toSet.isClosed.measurableSet),
        Measure.hausdorffMeasure_zero_singleton, ih, Finset.card_insert_of_notMem ha]
      push_cast; ring
  have hrange : Set.range x = (Finset.univ.image x : Set (SpherePt d)) := by
    ext y; simp
  have hcard_range : μH[0].real (Set.range x) = (N : ℝ) := by
    rw [measureReal_def, hrange, hcount, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_natCast]
  have hcap : ∀ (x₀ : SpherePt d) (t : ℝ),
      μH[0].real (Set.range x ∩ sphericalCap x₀ t) =
        (Nat.card {k : Fin N // x k ∈ sphericalCap x₀ t} : ℝ) := by
    intro x₀ t
    let F : Finset (Fin N) := Finset.univ.filter (fun k ↦ x k ∈ sphericalCap x₀ t)
    have hinter : Set.range x ∩ sphericalCap x₀ t = (F.image x : Set (SpherePt d)) := by
      ext y
      simp only [mem_inter_iff, mem_range, Finset.coe_image, mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨⟨k, rfl⟩, hy⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hy⟩, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, rfl⟩, (Finset.mem_filter.mp hk).2⟩
    rw [measureReal_def, hinter, hcount, Finset.card_image_of_injective _ hinj,
      ENNReal.toReal_natCast, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have _ := hN
  simp_rw [hausdorffCapDiscrepancy_def, sphericalCapDiscrepancy_def, hcard_range, hcap]

/-! ### Lower Ahlfors–David regularity and rectifiable curves -/

/-- A subset $\mathbf{X} \subseteq \mathbb{S}^d$ is lower Ahlfors–David regular of exponent $s$
with constant $a > 0$ if $\mathcal{H}_s(B_\varepsilon(\mathbf{x}) \cap \mathbf{X}) \ge a
\varepsilon^s$ for every $\mathbf{x} \in \mathbf{X}$ and every $\varepsilon \in (0, 1)$, where
$B_\varepsilon(\mathbf{x}) = \{\mathbf{y} \in \mathbb{S}^d : \|\mathbf{x} - \mathbf{y}\| <
\varepsilon\}$. -/
def IsLowerAhlforsDavidRegular {d : ℕ} (s a : ℝ) (X : Set (SpherePt d)) : Prop :=
  0 < a ∧ ∀ x ∈ X, ∀ ε ∈ Ioo (0 : ℝ) 1,
    ENNReal.ofReal (a * ε ^ s) ≤ μH[s] (Metric.ball x ε ∩ X)

theorem isLowerAhlforsDavidRegular_iff {d : ℕ} {s a : ℝ} {X : Set (SpherePt d)} :
    IsLowerAhlforsDavidRegular s a X ↔
      0 < a ∧ ∀ x ∈ X, ∀ ε ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (a * ε ^ s) ≤ μH[s] (Metric.ball x ε ∩ X) := by
  rfl

/-- Real-valued characterization of lower Ahlfors–David regularity when
$\mathcal{H}_s(\mathbf{X}) < \infty$. -/
theorem isLowerAhlforsDavidRegular_iff_real {d : ℕ} {s a : ℝ} {X : Set (SpherePt d)}
    (hfin : μH[s] X ≠ ⊤) :
    IsLowerAhlforsDavidRegular s a X ↔
      0 < a ∧ ∀ x ∈ X, ∀ ε ∈ Ioo (0 : ℝ) 1,
        a * ε ^ s ≤ μH[s].real (Metric.ball x ε ∩ X) := by
  rw [isLowerAhlforsDavidRegular_iff]
  constructor
  · rintro ⟨ha, hreg⟩
    refine ⟨ha, fun x hx ε hε ↦ ?_⟩
    have hlt : μH[s] (Metric.ball x ε ∩ X) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)
    have hnn : 0 ≤ a * ε ^ s := mul_nonneg ha.le (Real.rpow_nonneg hε.1.le _)
    have h := ENNReal.toReal_mono hlt (hreg x hx ε hε)
    rwa [ENNReal.toReal_ofReal hnn, ← measureReal_def] at h
  · rintro ⟨ha, hreg⟩
    refine ⟨ha, fun x hx ε hε ↦ ?_⟩
    have hlt : μH[s] (Metric.ball x ε ∩ X) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono inter_subset_right)
    rw [← ENNReal.ofReal_toReal hlt, ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hreg x hx ε hε)

/-- A subset $\Gamma \subseteq \mathbb{S}^d$ is a rectifiable curve if it is the image
$\gamma([0, 1])$ of a continuous map $\gamma : \mathbb{R} \to \mathbb{S}^d$ on $[0, 1]$ of finite
total variation. -/
def IsRectifiableCurve {d : ℕ} (Γ : Set (SpherePt d)) : Prop :=
  ∃ γ : ℝ → SpherePt d,
    ContinuousOn γ (Icc (0 : ℝ) 1) ∧ eVariationOn γ (Icc (0 : ℝ) 1) < ⊤ ∧ Γ = γ '' Icc (0 : ℝ) 1

theorem isRectifiableCurve_iff {d : ℕ} {Γ : Set (SpherePt d)} :
    IsRectifiableCurve Γ ↔
      ∃ γ : ℝ → SpherePt d,
        ContinuousOn γ (Icc (0 : ℝ) 1) ∧ eVariationOn γ (Icc (0 : ℝ) 1) < ⊤ ∧
          Γ = γ '' Icc (0 : ℝ) 1 := by
  rfl

/-- One-dimensional Hausdorff length $\ell(\Gamma) = \mathcal{H}_1(\Gamma)$ of a subset
$\Gamma \subseteq \mathbb{S}^d$. -/
def curveLength {d : ℕ} (Γ : Set (SpherePt d)) : ℝ :=
  μH[1].real Γ

theorem curveLength_def {d : ℕ} (Γ : Set (SpherePt d)) :
    curveLength Γ = μH[1].real Γ := by
  rfl

/-! ### Pochhammer rising factorial and identities -/

/-- The rising factorial (Pochhammer symbol) $(a)_n = a(a + 1)\cdots(a + n - 1)$. -/
def pochhammer (a : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval a

theorem pochhammer_def (a : ℝ) (n : ℕ) :
    pochhammer a n = (ascPochhammer ℝ n).eval a := by
  rfl

@[simp]
theorem pochhammer_zero (a : ℝ) : pochhammer a 0 = 1 := by
  simp [pochhammer_def]

@[simp]
theorem pochhammer_succ (a : ℝ) (n : ℕ) :
    pochhammer a (n + 1) = (a + (n : ℝ)) * pochhammer a n := by
  rw [pochhammer_def, pochhammer_def, ascPochhammer_succ_right, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, mul_comm]

theorem pochhammer_one (a : ℝ) : pochhammer a 1 = a := by
  simp

theorem pochhammer_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < pochhammer a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammer_succ]
    exact mul_pos (by positivity) ih

/-- Binomial-Pochhammer identity $\binom{a}{n} = (-1)^n \frac{(-a)_n}{n!}$. -/
theorem choose_eq_pochhammer (a : ℝ) (n : ℕ) :
    Ring.choose a n = (-1 : ℝ) ^ n * pochhammer (-a) n / (n ! : ℝ) := by
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfac]
  have h := Ring.descPochhammer_eq_factorial_smul_choose (R := ℝ) a n
  rw [nsmul_eq_mul, mul_comm (n ! : ℝ)] at h
  rw [← h]
  clear hfac h
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ih, pochhammer_succ, pow_succ]
    ring

/-- Equivalent signed form $(-1)^n \binom{a}{n} = \frac{(-a)_n}{n!}$. -/
theorem neg_one_pow_mul_choose_eq_pochhammer (a : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose a n = pochhammer (-a) n / (n ! : ℝ) := by
  rw [choose_eq_pochhammer, ← mul_div_assoc, ← mul_assoc, ← pow_add, ← two_mul,
    Even.neg_one_pow ⟨n, by ring⟩, one_mul]

/-- Gamma-Pochhammer identity $(a)_n = \frac{\Gamma(a + n)}{\Gamma(a)}$ whenever
$\forall k < n,\ a + k \neq 0$ and $\Gamma(a) \neq 0$. -/
theorem pochhammer_eq_gamma_div_gamma {a : ℝ} (n : ℕ)
    (ha : ∀ k < n, a + (k : ℝ) ≠ 0) (hGa : Real.Gamma a ≠ 0) :
    pochhammer a n = Real.Gamma (a + (n : ℝ)) / Real.Gamma a := by
  induction n with
  | zero => simp [div_self hGa]
  | succ n ih =>
    have hn : a + (n : ℝ) ≠ 0 := ha n (Nat.lt_succ_self n)
    rw [pochhammer_succ, ih (fun k hk ↦ ha k (Nat.lt_succ_of_lt hk)), Nat.cast_succ,
      ← add_assoc, Real.Gamma_add_one hn, mul_div_assoc]

/-- Legendre duplication identity for Pochhammer symbols:
$(a)_{2n} = 2^{2n} \left(\frac{a}{2}\right)_n \left(\frac{a + 1}{2}\right)_n$. -/
theorem pochhammer_two_mul (a : ℝ) (n : ℕ) :
    pochhammer a (2 * n) =
      (2 : ℝ) ^ (2 * n) * pochhammer (a / 2) n * pochhammer ((a + 1) / 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pochhammer_succ, pochhammer_succ, ih,
      pochhammer_succ, pochhammer_succ, show 2 * n + 1 + 1 = 2 * n + 2 by omega, pow_add]
    push_cast
    ring

/-! ### Stolarsky constant, explicit discrepancy constants, and power-distance functional -/

/-- Stolarsky's invariance constant
$$C_d = \frac{1}{d} \frac{\Gamma(\frac{d+1}{2})}{\sqrt{\pi}\,\Gamma(\frac{d}{2})}.$$ -/
def stolarskyConst (d : ℕ) : ℝ :=
  (1 / (d : ℝ)) * (Real.Gamma (((d : ℝ) + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2)))

theorem stolarskyConst_def (d : ℕ) :
    stolarskyConst d =
      (1 / (d : ℝ)) *
        (Real.Gamma (((d : ℝ) + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2))) := by
  rfl

/-- Strict positivity of $C_d$ for every $d \ge 1$. -/
theorem stolarskyConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < stolarskyConst d := by
  rw [stolarskyConst_def]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  exact mul_pos (div_pos one_pos hd_pos)
    (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity))))

/-- Surface-area ratio formula $C_d = \frac{1}{d} \frac{\omega_{d-1}}{\omega_d}$ for $d \ge 1$,
where $\omega_k = \mathrm{roundSphereVolume}(k)$ is the surface area of $\mathbb{S}^k$. -/
theorem stolarskyConst_eq_roundSphereVolume_ratio {d : ℕ} (hd : 1 ≤ d) :
    stolarskyConst d =
      (1 / (d : ℝ)) *
        (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsub : (((d - 1 : ℕ) : ℝ) + 1) / 2 = (d : ℝ) / 2 := by
    rw [Nat.cast_sub hd]; ring
  rw [stolarskyConst_def, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hsub]
  congr 1
  rw [show Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * Real.sqrt Real.pi by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring]
  have hG1 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hG1, hG2, hp, hsq]

/-- Exact evaluation $C_2 = \frac{1}{4}$ on $\mathbb{S}^2$. -/
@[simp]
theorem stolarskyConst_two : stolarskyConst 2 = 1 / 4 := by
  rw [stolarskyConst_def]
  have hG : Real.Gamma (((2 : ℕ) + 1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show ((2 : ℕ) + 1 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hG1 : Real.Gamma ((2 : ℕ) / (2 : ℝ)) = 1 := by
    rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_one]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hG, hG1]
  field_simp [hsq]
  norm_num

/-- Explicit uniform lower-bound constant
$$c_d^* = \sqrt{\frac{C_d}{2\sqrt{\pi}} \frac{1}{1 + \frac{1}{d}}
  \left(\frac{\Gamma(\frac{3}{2})}{\Gamma(\frac{d+3}{2})}\right)^{\frac{1}{d}}}.$$ -/
def uniformBoundConst (d : ℕ) : ℝ :=
  Real.sqrt
    ((stolarskyConst d / (2 * Real.sqrt Real.pi)) *
      (1 / (1 + 1 / (d : ℝ))) *
      (Real.Gamma (3 / 2 : ℝ) / Real.Gamma (((d : ℝ) + 3) / 2)) ^ (1 / (d : ℝ)))

theorem uniformBoundConst_def (d : ℕ) :
    uniformBoundConst d =
      Real.sqrt
        ((stolarskyConst d / (2 * Real.sqrt Real.pi)) *
          (1 / (1 + 1 / (d : ℝ))) *
          (Real.Gamma (3 / 2 : ℝ) / Real.Gamma (((d : ℝ) + 3) / 2)) ^ (1 / (d : ℝ))) := by
  rfl

theorem uniformBoundConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < uniformBoundConst d := by
  rw [uniformBoundConst_def]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hC : 0 < stolarskyConst d := stolarskyConst_pos hd
  refine Real.sqrt_pos.mpr (mul_pos (mul_pos ?_ ?_) ?_)
  · exact div_pos hC (mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos))
  · exact div_pos one_pos (by positivity)
  · exact Real.rpow_pos_of_pos
      (div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by positivity))) _

/-- Explicit asymptotic lower-bound constant
$$c_d^{***} = \sqrt{\frac{C_d}{\sqrt{\pi}} \frac{1}{1 + \frac{1}{d}}
  \left(\frac{2\Gamma(\frac{1}{2})}{\Gamma(\frac{d+1}{2})}\right)^{\frac{1}{d}}}.$$ -/
def asympBoundConst (d : ℕ) : ℝ :=
  Real.sqrt
    ((stolarskyConst d / Real.sqrt Real.pi) *
      (1 / (1 + 1 / (d : ℝ))) *
      (2 * Real.Gamma (1 / 2 : ℝ) / Real.Gamma (((d : ℝ) + 1) / 2)) ^ (1 / (d : ℝ)))

theorem asympBoundConst_def (d : ℕ) :
    asympBoundConst d =
      Real.sqrt
        ((stolarskyConst d / Real.sqrt Real.pi) *
          (1 / (1 + 1 / (d : ℝ))) *
          (2 * Real.Gamma (1 / 2 : ℝ) / Real.Gamma (((d : ℝ) + 1) / 2)) ^ (1 / (d : ℝ))) := by
  rfl

theorem asympBoundConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < asympBoundConst d := by
  rw [asympBoundConst_def]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hC : 0 < stolarskyConst d := stolarskyConst_pos hd
  refine Real.sqrt_pos.mpr (mul_pos (mul_pos ?_ ?_) ?_)
  · exact div_pos hC (Real.sqrt_pos.mpr Real.pi_pos)
  · exact div_pos one_pos (by positivity)
  · exact Real.rpow_pos_of_pos
      (div_pos (mul_pos two_pos (Real.Gamma_pos_of_pos (by norm_num)))
        (Real.Gamma_pos_of_pos (by positivity))) _

/-- The $\alpha$-power Euclidean distance discrepancy functional
$$S_\alpha(\mathbf{x}_1, \dots, \mathbf{x}_N) =
  \int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \|\mathbf{x} - \mathbf{y}\|^\alpha \,
    d\sigma_d(\mathbf{x}) \, d\sigma_d(\mathbf{y})
  - \frac{1}{N^2} \sum_{j=1}^N \sum_{k=1}^N \|\mathbf{x}_j - \mathbf{x}_k\|^\alpha.$$ -/
def powerDistDiscrepancy {d N : ℕ} (α : ℝ) (x : Fin N → SpherePt d) : ℝ :=
  (∫ u : SpherePt d, ∫ v : SpherePt d,
      ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α
      ∂uniformSphere d ∂uniformSphere d) -
    (1 / (N : ℝ) ^ 2) *
      ∑ j : Fin N, ∑ k : Fin N,
        ‖(x j : EuclideanSpace ℝ (Fin (d + 1))) - (x k : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α

theorem powerDistDiscrepancy_def {d N : ℕ} (α : ℝ) (x : Fin N → SpherePt d) :
    powerDistDiscrepancy α x =
      (∫ u : SpherePt d, ∫ v : SpherePt d,
          ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α
          ∂uniformSphere d ∂uniformSphere d) -
        (1 / (N : ℝ) ^ 2) *
          ∑ j : Fin N, ∑ k : Fin N,
            ‖(x j : EuclideanSpace ℝ (Fin (d + 1))) -
              (x k : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α := by
  rfl

/-- Asymptotic lower-bound constant for the $\alpha$-power distance discrepancy:
$$c_{\alpha, d}^{\mathrm{asymp}} = \frac{1}{\Gamma(1 - \frac{\alpha}{2})}
  \frac{1}{1 + \frac{\alpha}{d}}
  \left(\frac{2\Gamma(\frac{1}{2})}{\Gamma(\frac{d+1}{2})}\right)^{\frac{\alpha}{d}}.$$ -/
def powerAsympConst (α : ℝ) (d : ℕ) : ℝ :=
  (1 / Real.Gamma (1 - α / 2)) *
    (1 / (1 + α / (d : ℝ))) *
    (2 * Real.Gamma (1 / 2 : ℝ) / Real.Gamma (((d : ℝ) + 1) / 2)) ^ (α / (d : ℝ))

theorem powerAsympConst_def (α : ℝ) (d : ℕ) :
    powerAsympConst α d =
      (1 / Real.Gamma (1 - α / 2)) *
        (1 / (1 + α / (d : ℝ))) *
        (2 * Real.Gamma (1 / 2 : ℝ) / Real.Gamma (((d : ℝ) + 1) / 2)) ^ (α / (d : ℝ)) := by
  rfl

theorem powerAsympConst_pos {α : ℝ} {d : ℕ} (hα0 : 0 < α) (hα2 : α < 2) (hd : 1 ≤ d) :
    0 < powerAsympConst α d := by
  rw [powerAsympConst_def]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine mul_pos (mul_pos ?_ ?_) ?_
  · exact div_pos one_pos (Real.Gamma_pos_of_pos (by linarith))
  · exact div_pos one_pos (by positivity)
  · exact Real.rpow_pos_of_pos
      (div_pos (mul_pos two_pos (Real.Gamma_pos_of_pos (by norm_num)))
        (Real.Gamma_pos_of_pos (by positivity))) _

end Papers.arxiv_2502_15984
