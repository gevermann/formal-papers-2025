module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2508_08562.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Canonical Metric Structure and Covering Number Bounds on $\mathbb{S}^2$

Endows closed geodesic balls $\overline{B}_r(x) \subset \mathbb{S}^2$ with the canonical
$L^2(\mathbb{P})$ metric $d_T$ (`CanonicalMetricBall`), establishes compactness and
separability for small radii, proves the Talagrand doubling bounds for
$\Psi(\varepsilon) = C_{\mathrm{cov}} \psi(r, \varepsilon)$, and proves the covering number upper
bound $N(\overline{B}_r(x), d_T, \varepsilon) \le C_{\mathrm{cov}} \psi(r, \varepsilon)$ for
all sufficiently small $r$ and $\varepsilon$.

## Main declarations

* `Papers.arxiv_2508_08562.CanonicalMetricBall`,
  `Papers.arxiv_2508_08562.canonicalMetric_triangle`,
  `Papers.arxiv_2508_08562.canonicalMetricBallPseudoMetric`,
  `Papers.arxiv_2508_08562.canonicalMetricBallMetric`,
  `Papers.arxiv_2508_08562.compactSpace_canonicalMetricBall`: canonical $L^2(\mathbb{P})$ metric
  structure and compactness on closed geodesic balls.
* `Papers.arxiv_2508_08562.psi_doubling_bounds`,
  `Papers.arxiv_2508_08562.exists_canonicalMetric_covering_bound`: Talagrand doubling condition
  and canonical-metric covering number bound on $\overline{B}_r(x)$.

## Source correspondence

* `Final_Paper.tex`:
  - Section 2.1 (`\label{lemma.talagrand}`, lines 144–158):
    `psi_doubling_bounds`.
  - Section 3.1 (`\label{prop.weak.SD}`, lines 313–346):
    `exists_canonicalMetric_covering_bound` (part (i) covering number bound).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-! ### 1. Canonical Metric Structure on Closed Geodesic Balls -/

/-- The closed geodesic ball $\overline{B}_r(x) \subset \mathbb{S}^2$ equipped as a carrier for
the canonical $L^2(\mathbb{P})$ metric $d_T$ of a spherical random field $T$. -/
structure CanonicalMetricBall {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x : Sphere2) (r : ℝ) where
  /-- The underlying point on the unit 2-sphere $\mathbb{S}^2$. -/
  val : Sphere2
  /-- Proof that the point lies in $\overline{B}_r(x)$. -/
  mem : val ∈ closedGeodesicBall x r

/-- Extensionality for `CanonicalMetricBall`. -/
@[ext] theorem CanonicalMetricBall.ext {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Sphere2 → Ω → ℝ} {x : Sphere2} {r : ℝ}
    {a b : CanonicalMetricBall P T x r} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [CanonicalMetricBall.mk.injEq]; exact h

/-- The center $x$ viewed as an element of `CanonicalMetricBall P T x r` for $r \ge 0$. -/
@[expose] def CanonicalMetricBall.center {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x : Sphere2) {r : ℝ} (hr : 0 ≤ r) :
    CanonicalMetricBall P T x r :=
  ⟨x, by simp [hr]⟩

/-- Unfolding of `CanonicalMetricBall.center`. -/
theorem CanonicalMetricBall.center_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x : Sphere2) {r : ℝ} (hr : 0 ≤ r) :
    CanonicalMetricBall.center P T x hr = ⟨x, by simp [hr]⟩ := rfl

/-- Underlying sphere point of `CanonicalMetricBall.center`. -/
@[simp] theorem CanonicalMetricBall.val_center {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x : Sphere2) {r : ℝ} (hr : 0 ≤ r) :
    (CanonicalMetricBall.center P T x hr).val = x := rfl

/-- Triangle inequality for the canonical $L^2(\mathbb{P})$ metric $d_T$ of an isotropic
spherical Gaussian field. -/
theorem canonicalMetric_triangle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (x y z : Sphere2) :
    canonicalMetric P T x z ≤ canonicalMetric P T x y + canonicalMetric P T y z := by
  let f : Ω → ℝ := fun ω ↦ T x ω - T y ω
  let g : Ω → ℝ := fun ω ↦ T y ω - T z ω
  have hf : MemLp f 2 P := (hT.memLp_two x).sub (hT.memLp_two y)
  have hg : MemLp g 2 P := (hT.memLp_two y).sub (hT.memLp_two z)
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P := by
    convert hf.integrable_mul hf using 1; ext ω; simp [sq]
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P := by
    convert hg.integrable_mul hg using 1; ext ω; simp [sq]
  have hfg : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  set A : ℝ := ∫ ω, f ω ^ 2 ∂P
  set B : ℝ := ∫ ω, f ω * g ω ∂P
  set D₀ : ℝ := ∫ ω, g ω ^ 2 ∂P
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hD0 : 0 ≤ D₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + D₀ := fun t ↦ by
    have hint : Integrable
        (fun ω ↦ (t ^ 2 * f ω ^ 2 + 2 * t * (f ω * g ω)) + g ω ^ 2) P :=
      ((hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))).add hg2
    have hnn : 0 ≤ ∫ ω, (t ^ 2 * f ω ^ 2 + 2 * t * (f ω * g ω)) + g ω ^ 2 ∂P := by
      convert integral_nonneg (μ := P) fun ω ↦ sq_nonneg (t * f ω + g ω) using 2 with ω; ring
    have hint1 := integral_add ((hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))) hg2
    have hint2 := integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    dsimp only [Pi.add_apply] at hint1
    rw [integral_const_mul, integral_const_mul] at hint2
    change _ = (∫ ω, t ^ 2 * f ω ^ 2 + 2 * t * (f ω * g ω) ∂P) + D₀ at hint1
    change _ = t ^ 2 * A + 2 * t * B at hint2
    linarith only [hnn, hint1, hint2]
  have hcs : B ≤ Real.sqrt A * Real.sqrt D₀ := by
    by_cases hA_eq : A = 0
    · have hB0 : B = 0 := by
        by_contra hB_ne
        have h1 := hquad (-D₀ / (2 * B) - 1); have h2 := hquad (-D₀ / (2 * B) + 1)
        rw [hA_eq, mul_zero, zero_add] at h1 h2
        have hc1 : 2 * (-D₀ / (2 * B) - 1) * B + D₀ = -2 * B := by field_simp [hB_ne]; ring
        have hc2 : 2 * (-D₀ / (2 * B) + 1) * B + D₀ = 2 * B := by field_simp [hB_ne]; ring
        rw [hc1] at h1; rw [hc2] at h2
        have hb1 : B ≤ 0 := by linarith only [h1]
        have hb2 : 0 ≤ B := by linarith only [h2]
        exact hB_ne (le_antisymm hb1 hb2)
      rw [hB0]; positivity
    · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_eq)
      have h1 := hquad (-B / A)
      have hdisc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + D₀ = D₀ - B ^ 2 / A := by
        field_simp [hA_pos.ne']; ring
      rw [hdisc] at h1
      have hdiv : B ^ 2 / A ≤ D₀ := sub_nonneg.mp h1
      have hBsq : B ^ 2 ≤ A * D₀ := mul_comm D₀ A ▸ (div_le_iff₀ hA_pos).mp hdiv
      have hsq_eq : (Real.sqrt A * Real.sqrt D₀) ^ 2 = A * D₀ := by
        rw [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hD0]
      have hprod_nn : 0 ≤ Real.sqrt A * Real.sqrt D₀ :=
        mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg D₀)
      by_contra hlt; push Not at hlt
      have hsq_lt : (Real.sqrt A * Real.sqrt D₀) ^ 2 < B ^ 2 := by
        nlinarith only [hlt, hprod_nn]
      linarith only [hBsq, hsq_eq, hsq_lt]
  have hsum_sq : ∫ ω, (T x ω - T z ω) ^ 2 ∂P ≤ (Real.sqrt A + Real.sqrt D₀) ^ 2 := by
    have heq : ∫ ω, (T x ω - T z ω) ^ 2 ∂P =
        ∫ ω, (f ω ^ 2 + 2 * (f ω * g ω)) + g ω ^ 2 ∂P := by
      congr 1 with ω; dsimp only [f, g]; ring
    have hint1 := integral_add (hf2.add (hfg.const_mul 2)) hg2
    have hint2 := integral_add hf2 (hfg.const_mul 2)
    dsimp only [Pi.add_apply] at hint1
    rw [integral_const_mul] at hint2
    change _ = (∫ ω, f ω ^ 2 + 2 * (f ω * g ω) ∂P) + D₀ at hint1
    change _ = A + 2 * B at hint2
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0
    have hsqD : Real.sqrt D₀ ^ 2 = D₀ := Real.sq_sqrt hD0
    nlinarith only [heq, hint1, hint2, hcs, hsqA, hsqD, Real.sqrt_nonneg A, Real.sqrt_nonneg D₀]
  rw [canonicalMetric_def, canonicalMetric_def, canonicalMetric_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_sq⟩

/-- Pseudo-metric space structure on `CanonicalMetricBall P T x r` induced by `canonicalMetric`. -/
@[expose, instance_reducible] def canonicalMetricBallPseudoMetric
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (x : Sphere2) (r : ℝ) : PseudoMetricSpace (CanonicalMetricBall P T x r) where
  dist a b := canonicalMetric P T a.val b.val
  dist_self a := canonicalMetric_self P T a.val
  dist_comm a b := canonicalMetric_symm P T a.val b.val
  dist_triangle a b c := canonicalMetric_triangle hT a.val b.val c.val
  edist_dist a b := (ENNReal.ofReal_eq_coe_nnreal (canonicalMetric_nonneg P T a.val b.val)).symm

/-- Distance in `canonicalMetricBallPseudoMetric` equals `canonicalMetric`. -/
@[simp] theorem dist_canonicalMetricBallPseudoMetric
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (x : Sphere2) (r : ℝ) (a b : CanonicalMetricBall P T x r) :
    @dist _ (canonicalMetricBallPseudoMetric hT x r).toDist a b =
      canonicalMetric P T a.val b.val := rfl

/-- Genuine `MetricSpace` structure on `CanonicalMetricBall P T x r` when $2r \le \varepsilon_1 < 1$
and $d_T^2(y, z) \ge D^{-1} \rho^2(d_{\mathbb{S}^2}(y, z))$ for
$d_{\mathbb{S}^2}(y, z) \le \varepsilon_1$. -/
@[instance_reducible] def canonicalMetricBallMetric
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {D ε₁ : ℝ} (hD : 0 < D) (hε₁1 : ε₁ < 1)
    (h_lb : ∀ y z : Sphere2, geodesicDist y z ≤ ε₁ →
      D⁻¹ * rho (geodesicDist y z) ^ 2 ≤ canonicalMetric P T y z ^ 2)
    (x : Sphere2) {r : ℝ} (hr : 2 * r ≤ ε₁) :
    MetricSpace (CanonicalMetricBall P T x r) :=
  let : PseudoMetricSpace (CanonicalMetricBall P T x r) :=
    canonicalMetricBallPseudoMetric hT x r
  @MetricSpace.ofT0PseudoMetricSpace (CanonicalMetricBall P T x r)
    (canonicalMetricBallPseudoMetric hT x r)
    ⟨fun {a b} hab ↦ by
      rw [@inseparable_iff (CanonicalMetricBall P T x r)
        (canonicalMetricBallPseudoMetric hT x r)] at hab
      have hgeod_le : geodesicDist a.val b.val ≤ ε₁ := by
        have htri := geodesicDist_triangle a.val x b.val
        rw [geodesicDist_comm a.val x] at htri
        linarith [mem_closedGeodesicBall.mp a.mem, mem_closedGeodesicBall.mp b.mem]
      have hlb := h_lb a.val b.val hgeod_le
      have hdist0 : canonicalMetric P T a.val b.val = 0 := hab
      rw [hdist0] at hlb
      have hrho0 : rho (geodesicDist a.val b.val) = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by have := inv_pos.mpr hD; nlinarith) (sq_nonneg _))
      rcases eq_or_lt_of_le (geodesicDist_nonneg a.val b.val) with h0 | hpos
      · exact CanonicalMetricBall.ext (geodesicDist_eq_zero.mp h0.symm)
      · exfalso
        have hlog_neg := Real.log_neg hpos (lt_of_le_of_lt hgeod_le hε₁1)
        rw [rho_of_pos hpos] at hrho0
        have := mul_pos hpos (Real.sqrt_pos.mpr (abs_pos.mpr hlog_neg.ne))
        linarith⟩

private lemma rho_le_sqrt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : rho t ≤ Real.sqrt t := by
  have hlog : |Real.log t| ≤ t⁻¹ := by
    rw [abs_of_neg (Real.log_neg ht0 ht1), ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)).trans (by linarith)
  rw [rho_of_pos ht0]
  calc t * Real.sqrt |Real.log t| ≤ t * Real.sqrt t⁻¹ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) ht0.le
    _ = Real.sqrt t := by
        rw [Real.sqrt_inv]
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
        have hpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
        field_simp [hpos.ne']; linarith

private lemma continuous_val_symm_canonicalMetricBall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {D ε₁ : ℝ} (hD : 0 < D)
    (h_ub : ∀ y z : Sphere2, geodesicDist y z ≤ ε₁ →
      canonicalMetric P T y z ^ 2 ≤ D * rho (geodesicDist y z) ^ 2)
    (x : Sphere2) {r : ℝ} (hr : 2 * r ≤ ε₁) :
    @Continuous (closedGeodesicBall x r) (CanonicalMetricBall P T x r)
      inferInstance (canonicalMetricBallPseudoMetric hT x r).toUniformSpace.toTopologicalSpace
      (fun y ↦ ⟨y.1, y.2⟩) := by
  let : PseudoMetricSpace (CanonicalMetricBall P T x r) := canonicalMetricBallPseudoMetric hT x r
  rw [Metric.continuous_iff]; intro y ε hε
  have hsqrt_lim : Tendsto (fun t : ℝ ↦ Real.sqrt D * Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.sqrt D * Real.sqrt t) (𝓝 (0 : ℝ))
        (𝓝 (Real.sqrt D * Real.sqrt 0)) :=
      ((continuous_const.mul Real.continuous_sqrt).continuousAt (x := (0 : ℝ))).tendsto
    rw [Real.sqrt_zero, mul_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsqrt_lim ε hε
  set η := min η₀ 1
  have hcont_geod : Continuous (fun z : closedGeodesicBall x r ↦ geodesicDist y.1 z.1) := by
    rw [show (fun z : closedGeodesicBall x r ↦ geodesicDist y.1 z.1) =
        fun z : closedGeodesicBall x r ↦ Metric.sphericalDist y.1 z.1 from
      funext fun z ↦ by rw [geodesicDist_def, Metric.sphericalDist_def]]
    exact Metric.continuous_sphericalDist.comp (continuous_const.prodMk continuous_subtype_val)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont_geod.continuousAt η (lt_min hη₀_pos zero_lt_one)
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  rw [dist_canonicalMetricBallPseudoMetric]
  have hgeod_le : geodesicDist y.1 z.1 ≤ ε₁ := by
    have htri := geodesicDist_triangle y.1 x z.1; rw [geodesicDist_comm y.1 x] at htri
    linarith [mem_closedGeodesicBall.mp y.2, mem_closedGeodesicBall.mp z.2]
  have hub := h_ub y.1 z.1 hgeod_le
  have hcanon_le : canonicalMetric P T y.1 z.1 ≤ Real.sqrt D * rho (geodesicDist y.1 z.1) := by
    have hsq : (Real.sqrt D * rho (geodesicDist y.1 z.1)) ^ 2 =
        D * rho (geodesicDist y.1 z.1) ^ 2 := by rw [mul_pow, Real.sq_sqrt hD.le]
    have hmr : 0 ≤ Real.sqrt D * rho (geodesicDist y.1 z.1) :=
      mul_nonneg (Real.sqrt_nonneg _) (rho_nonneg _)
    nlinarith [canonicalMetric_nonneg P T y.1 z.1]
  rcases eq_or_lt_of_le (geodesicDist_nonneg y.1 z.1) with h0 | hpos
  · rw [← h0, rho_zero, mul_zero] at hcanon_le
    change canonicalMetric P T z.1 y.1 < ε
    rw [canonicalMetric_symm]; linarith [canonicalMetric_nonneg P T y.1 z.1]
  · have hlt_η : geodesicDist y.1 z.1 < η := by
      have h1 := hδ hz
      rwa [Real.dist_eq, geodesicDist_self, sub_zero, abs_of_nonneg (geodesicDist_nonneg _ _)] at h1
    have h1 := hη₀ hpos (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (geodesicDist_nonneg _ _)]
      exact lt_of_lt_of_le hlt_η (min_le_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 := rho_le_sqrt hpos (lt_of_lt_of_le hlt_η (min_le_right _ _))
    have h3 : Real.sqrt D * rho (geodesicDist y.1 z.1) ≤
        Real.sqrt D * Real.sqrt (geodesicDist y.1 z.1) :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    change canonicalMetric P T z.1 y.1 < ε
    rw [canonicalMetric_symm]; linarith

/-- Compactness of `CanonicalMetricBall P T x r` under the canonical $L^2(\mathbb{P})$ metric
when $2r \le \varepsilon_1$. -/
theorem compactSpace_canonicalMetricBall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {D ε₁ : ℝ} (hD : 0 < D)
    (h_ub : ∀ y z : Sphere2, geodesicDist y z ≤ ε₁ →
      canonicalMetric P T y z ^ 2 ≤ D * rho (geodesicDist y z) ^ 2)
    (x : Sphere2) {r : ℝ} (hr : 2 * r ≤ ε₁) :
    @CompactSpace (CanonicalMetricBall P T x r)
      (canonicalMetricBallPseudoMetric hT x r).toUniformSpace.toTopologicalSpace := by
  let : TopologicalSpace (CanonicalMetricBall P T x r) :=
    (canonicalMetricBallPseudoMetric hT x r).toUniformSpace.toTopologicalSpace
  have : CompactSpace (closedGeodesicBall x r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedGeodesicBall x r)
  let φ : closedGeodesicBall x r → CanonicalMetricBall P T x r := fun y ↦ ⟨y.1, y.2⟩
  have hφ_surj : Function.Surjective φ := fun a ↦ ⟨⟨a.val, a.mem⟩, rfl⟩
  rw [← isCompact_univ_iff, ← hφ_surj.range_eq]
  exact isCompact_range (continuous_val_symm_canonicalMetricBall hT hD h_ub x hr)

/-! ### 2. Spherical Cap Measure, Doubling, and Canonical-Metric Covering Bounds -/

private def unitSphereTwoArea : ℝ :=
  2 * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℕ) / 2)

private lemma unitSphereTwoArea_pos : 0 < unitSphereTwoArea := by
  dsimp [unitSphereTwoArea]
  have hpi : 0 < Real.pi ^ ((2 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hgam : 0 < Real.Gamma (((2 : ℕ) : ℝ) / 2) := by norm_num
  positivity

private lemma toSphere_closedGeodesicBall_eq (x₀ : Sphere2) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρpi : ρ ≤ Real.pi / 2) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (closedGeodesicBall x₀ ρ) =
      ENNReal.ofReal (unitSphereTwoArea * (1 - Real.cos ρ)) := by
  let W := (ℝ ∙ (x₀ : EuclideanSpace ℝ (Fin 3)))ᗮ
  have hE3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by omega
  have hW_finrank : Module.finrank ℝ W = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x₀ : EuclideanSpace ℝ (Fin 3)))
    have hline : Module.finrank ℝ (ℝ ∙ (x₀ : EuclideanSpace ℝ (Fin 3))) = 1 :=
      finrank_span_singleton fun h0 ↦ by
        have hn := mem_sphere_zero_iff_norm.mp x₀.2; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    linarith only [h1, hE3, hline]
  have hmeas_ball : MeasurableSet (closedGeodesicBall x₀ ρ) := by
    have h1 : closedGeodesicBall x₀ ρ = {y : Sphere2 | Metric.sphericalDist x₀ y ≤ ρ} := by
      ext y; simp [geodesicDist_def, Metric.sphericalDist_def]
    rw [h1]; exact (isClosed_le (Metric.continuous_sphericalDist.comp
      (continuous_const.prodMk continuous_id)) continuous_const).measurableSet
  rw [← lintegral_indicator_one hmeas_ball,
    Metric.lintegral_toSphere_eq_lintegral_polar hd x₀ (measurable_one.indicator hmeas_ball)]
  have hinner : ∀ θ : sphere (0 : W) 1,
      (∫⁻ t in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 2)) *
          (closedGeodesicBall x₀ ρ).indicator (1 : Sphere2 → ℝ≥0∞)
            (Metric.polarSphere x₀ (θ, t))) = ENNReal.ofReal (1 - Real.cos ρ) := by
    intro θ
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 2 = 1 by omega]
    simp_rw [pow_one]
    have h_eq_fn : EqOn
        (fun t : ℝ ↦ ENNReal.ofReal (Real.sin t) *
          (closedGeodesicBall x₀ ρ).indicator (1 : Sphere2 → ℝ≥0∞)
            (Metric.polarSphere x₀ (θ, t)))
        ((Ioc 0 ρ).indicator (fun t ↦ ENNReal.ofReal (Real.sin t))) (Ioo (0 : ℝ) Real.pi) := by
      intro t ht
      have hdist : geodesicDist x₀ (Metric.polarSphere x₀ (θ, t)) = t := by
        rw [geodesicDist_comm, geodesicDist_def, ← Metric.sphericalDist_def]
        exact Metric.sphericalDist_polarSphere_self x₀ θ ht.1.le ht.2.le
      by_cases ht_ioc : t ≤ ρ
      · simp [mem_Ioc.mpr ⟨ht.1, ht_ioc⟩, mem_closedGeodesicBall.mpr (hdist.le.trans ht_ioc)]
      · simp [show t ∉ Ioc 0 ρ from fun h ↦ ht_ioc h.2,
          show Metric.polarSphere x₀ (θ, t) ∉ closedGeodesicBall x₀ ρ from
            fun h ↦ ht_ioc (hdist ▸ mem_closedGeodesicBall.mp h)]
    have hsub : Ioc (0 : ℝ) ρ ⊆ Ioo (0 : ℝ) Real.pi :=
      fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith [Real.pi_pos])⟩
    rw [setLIntegral_congr_fun measurableSet_Ioo h_eq_fn, lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
      ← ofReal_integral_eq_lintegral_ofReal
        (Real.continuous_sin.intervalIntegrable 0 ρ).1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans (by linarith [Real.pi_pos]))),
      ← intervalIntegral.integral_of_le hρ0.le, integral_sin, Real.cos_zero]
  rw [lintegral_congr hinner, lintegral_const, TauCeti.toSphere_volume_apply_univ, hW_finrank]
  have hposA : 0 ≤ unitSphereTwoArea := unitSphereTwoArea_pos.le
  have hcos_nn : 0 ≤ 1 - Real.cos ρ := sub_nonneg.mpr (Real.cos_le_one ρ)
  dsimp [unitSphereTwoArea] at hposA ⊢
  rw [← ENNReal.ofReal_mul hcos_nn, mul_comm (1 - Real.cos ρ)]

private lemma one_sub_cos_bounds {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρpi : ρ ≤ Real.pi / 2) :
    (2 / Real.pi ^ 2) * ρ ^ 2 ≤ 1 - Real.cos ρ ∧ 1 - Real.cos ρ ≤ (1 / 2) * ρ ^ 2 := by
  have hcos_eq : 1 - Real.cos ρ = 2 * Real.sin (ρ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (ρ / 2); rw [show 2 * (ρ / 2) = ρ by ring] at h1
    linarith [Real.cos_sq_add_sin_sq (ρ / 2)]
  have hsin_nn : 0 ≤ Real.sin (ρ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [hcos_eq]; constructor
  · have hjord := Real.mul_le_sin (by linarith : 0 ≤ ρ / 2) (by linarith)
    have hsq : ((2 / Real.pi) * (ρ / 2)) ^ 2 ≤ Real.sin (ρ / 2) ^ 2 := by
      nlinarith [show 0 ≤ (2 / Real.pi) * (ρ / 2) by positivity]
    calc (2 / Real.pi ^ 2) * ρ ^ 2 = 2 * ((2 / Real.pi) * (ρ / 2)) ^ 2 := by ring
      _ ≤ 2 * Real.sin (ρ / 2) ^ 2 := by linarith
  · have hsin_le : Real.sin (ρ / 2) ≤ ρ / 2 := Real.sin_le (by linarith)
    have hsq : Real.sin (ρ / 2) ^ 2 ≤ (ρ / 2) ^ 2 := by nlinarith
    calc 2 * Real.sin (ρ / 2) ^ 2 ≤ 2 * (ρ / 2) ^ 2 := by linarith
      _ = (1 / 2) * ρ ^ 2 := by ring

private lemma finset_geodesic_separated_card_le {x : Sphere2} {r δ : ℝ}
    (hr4 : r < 1 / 4) (hδ0 : 0 < δ) (hδr : δ ≤ r)
    {S : Finset Sphere2} (hS_sub : (S : Set Sphere2) ⊆ closedGeodesicBall x r)
    (hS_sep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ < geodesicDist y z) :
    (S.card : ℝ) ≤ 4 * Real.pi ^ 2 * (r / δ) ^ 2 := by
  let μ : Measure Sphere2 := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  have hdisj : (S : Set Sphere2).PairwiseDisjoint (fun y ↦ closedGeodesicBall y (δ / 2)) := by
    intro y hy z hz hyz; change Disjoint _ _; rw [Set.disjoint_left]; intro w hwy hwz
    have htri := geodesicDist_triangle y w z; rw [geodesicDist_comm w z] at htri
    linarith [mem_closedGeodesicBall.mp hwy, mem_closedGeodesicBall.mp hwz, hS_sep y hy z hz hyz]
  have hsub_union : (⋃ y ∈ S, closedGeodesicBall y (δ / 2)) ⊆ closedGeodesicBall x (2 * r) := by
    intro w hw; rcases Set.mem_iUnion₂.mp hw with ⟨y, hy, hwy⟩
    rw [mem_closedGeodesicBall]; linarith [geodesicDist_triangle x y w,
      mem_closedGeodesicBall.mp (hS_sub hy), mem_closedGeodesicBall.mp hwy]
  have hmeas_ball : ∀ y : Sphere2, MeasurableSet (closedGeodesicBall y (δ / 2)) := fun y ↦ by
    have h1 : closedGeodesicBall y (δ / 2) = {z : Sphere2 | Metric.sphericalDist y z ≤ δ / 2} := by
      ext z; simp [geodesicDist_def, Metric.sphericalDist_def]
    rw [h1]; exact (isClosed_le (Metric.continuous_sphericalDist.comp
      (continuous_const.prodMk continuous_id)) continuous_const).measurableSet
  have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have h2r_pi : 2 * r ≤ Real.pi / 2 := by linarith
  have hδ2_pi : δ / 2 ≤ Real.pi / 2 := by linarith
  have hcard_enn : (S.card : ℝ≥0∞) *
      ENNReal.ofReal (unitSphereTwoArea * ((2 / Real.pi ^ 2) * (δ / 2) ^ 2)) ≤
      ENNReal.ofReal (unitSphereTwoArea * ((1 / 2) * (2 * r) ^ 2)) := by
    calc (S.card : ℝ≥0∞) *
          ENNReal.ofReal (unitSphereTwoArea * ((2 / Real.pi ^ 2) * (δ / 2) ^ 2))
        = ∑ _y ∈ S, ENNReal.ofReal (unitSphereTwoArea * ((2 / Real.pi ^ 2) * (δ / 2) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ S, μ (closedGeodesicBall y (δ / 2)) := Finset.sum_le_sum fun y _ ↦ by
          rw [toSphere_closedGeodesicBall_eq y (by linarith) hδ2_pi]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (one_sub_cos_bounds (by linarith) hδ2_pi).1 unitSphereTwoArea_pos.le)
      _ ≤ μ (closedGeodesicBall x (2 * r)) := by
          rw [← measure_biUnion_finset hdisj (fun y _ ↦ hmeas_ball y)]
          exact measure_mono hsub_union
      _ ≤ ENNReal.ofReal (unitSphereTwoArea * ((1 / 2) * (2 * r) ^ 2)) := by
          rw [toSphere_closedGeodesicBall_eq x (by linarith) h2r_pi]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (one_sub_cos_bounds (by linarith) h2r_pi).2 unitSphereTwoArea_pos.le)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg unitSphereTwoArea_pos.le (by positivity))] at hcard_enn
  have hA := unitSphereTwoArea_pos; have hpi := Real.pi_pos
  have hdiv : (S.card : ℝ) * ((2 / Real.pi ^ 2) * (δ / 2) ^ 2) ≤ (1 / 2) * (2 * r) ^ 2 := by
    nlinarith [show 0 ≤ (S.card : ℝ) * ((2 / Real.pi ^ 2) * (δ / 2) ^ 2) by positivity]
  have hstep : (S.card : ℝ) * δ ^ 2 ≤ 4 * Real.pi ^ 2 * r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2)
    have hlhs : 2 * Real.pi ^ 2 * ((S.card : ℝ) * ((2 / Real.pi ^ 2) * (δ / 2) ^ 2)) =
        (S.card : ℝ) * δ ^ 2 := by field_simp [hpi.ne']
    have hrhs : 2 * Real.pi ^ 2 * ((1 / 2) * (2 * r) ^ 2) = 4 * Real.pi ^ 2 * r ^ 2 := by ring
    linarith
  rw [div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hδ0)]; exact hstep

/-- Doubling property for
$\Psi(\varepsilon) = C_{\mathrm{cov}} \psi(r, \varepsilon)$ on $(0, 1/2)$ with $a_1 = 2$ and
$a_2 = 8$. -/
theorem psi_doubling_bounds {C_cov : ℝ} (hC : 0 < C_cov) (r : ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    2 * (C_cov * psi r ε) ≤ C_cov * psi r (ε / 2) ∧
      C_cov * psi r (ε / 2) ≤ 8 * (C_cov * psi r ε) := by
  have hε0 : 0 < ε := hε.1; have hε1 : ε < 1 := by linarith [hε.2]
  have hlog_ε : Real.log ε < -Real.log 2 := by
    have h1 := Real.log_lt_log hε0 hε.2; rwa [one_div, Real.log_inv] at h1
  have habs_ε : |Real.log ε| = -Real.log ε := abs_of_neg (Real.log_neg hε0 hε1)
  have habs_ε2 : |Real.log (ε / 2)| = |Real.log ε| + Real.log 2 := by
    rw [abs_of_neg (Real.log_neg (by linarith) (by linarith)),
      Real.log_div hε0.ne' two_ne_zero, habs_ε]; ring
  have hpsi_half : psi r (ε / 2) = 4 * (1 + Real.log 2 / |Real.log ε|) * psi r ε := by
    rw [psi_eq_mul, psi_eq_mul, habs_ε2]
    have habs_ne : |Real.log ε| ≠ 0 := by linarith [Real.log_pos one_lt_two]
    field_simp [hε0.ne', habs_ne]; ring
  have hratio_lt1 : Real.log 2 / |Real.log ε| < 1 := by
    rw [div_lt_one (by linarith [Real.log_pos one_lt_two])]; linarith
  have hratio_pos : 0 < Real.log 2 / |Real.log ε| :=
    div_pos (Real.log_pos one_lt_two) (by linarith [Real.log_pos one_lt_two])
  have hpsi_nn : 0 ≤ psi r ε := by rw [psi_eq_mul]; positivity
  refine ⟨?_, ?_⟩
  · calc 2 * (C_cov * psi r ε) = C_cov * (2 * psi r ε) := by ring
      _ ≤ C_cov * (4 * (1 + Real.log 2 / |Real.log ε|) * psi r ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hpsi_nn) hC.le
      _ = C_cov * psi r (ε / 2) := by rw [hpsi_half]
  · calc C_cov * psi r (ε / 2) = C_cov * (4 * (1 + Real.log 2 / |Real.log ε|) * psi r ε) := by
          rw [hpsi_half]
      _ ≤ C_cov * (8 * psi r ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hpsi_nn) hC.le
      _ = 8 * (C_cov * psi r ε) := by ring

private lemma modulus_geodesic_scale_bound {M ε : ℝ} (hM : 1 ≤ M)
    (hε0 : 0 < ε) (hε_le : ε ≤ min (Real.exp (-1)) (((4 * M)⁻¹) ^ 2)) :
    M * rho (((4 * M)⁻¹) * ε / Real.sqrt |Real.log ε|) ≤ ε / 2 := by
  set cδ : ℝ := (4 * M)⁻¹
  have hcδ0 : 0 < cδ := by dsimp [cδ]; positivity
  have hcδ_lt1 : cδ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hε_exp : ε ≤ Real.exp (-1) := hε_le.trans (min_le_left _ _)
  have hε_cδ : ε ≤ cδ ^ 2 := hε_le.trans (min_le_right _ _)
  have hlog_ε : Real.log ε ≤ -1 := by
    have := Real.log_le_log hε0 hε_exp; rwa [Real.log_exp] at this
  have habs_ε : |Real.log ε| = -Real.log ε := abs_of_neg (by linarith)
  have hsqrt_ge1 : 1 ≤ Real.sqrt |Real.log ε| := Real.one_le_sqrt.mpr (by linarith)
  set δ_g : ℝ := cδ * ε / Real.sqrt |Real.log ε|
  have hδg_pos : 0 < δ_g := by positivity
  have habs_le_inv : |Real.log ε| ≤ ε⁻¹ := by
    rw [habs_ε, ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)).trans (by linarith)
  have hsqrt_le_inv : Real.sqrt |Real.log ε| ≤ ε⁻¹ :=
    (Real.sqrt_le_sqrt habs_le_inv).trans (by
      have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr (lt_of_le_of_lt hε_exp
        (Real.exp_lt_one_iff.mpr (by norm_num))).le
      nlinarith [Real.sqrt_nonneg ε⁻¹, Real.sq_sqrt (inv_nonneg.mpr hε0.le)])
  have hδg_ge : cδ * ε ^ 2 ≤ δ_g := by
    rw [show δ_g = cδ * ε / Real.sqrt |Real.log ε| from rfl, le_div_iff₀ (by positivity)]
    calc cδ * ε ^ 2 * Real.sqrt |Real.log ε| ≤ cδ * ε ^ 2 * ε⁻¹ :=
          mul_le_mul_of_nonneg_left hsqrt_le_inv (by positivity)
      _ = cδ * ε := by field_simp [hε0.ne']
  have hδg_lt1 : δ_g < 1 := by
    calc δ_g ≤ 1 * ε / 1 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hcδ_lt1.le hε0.le) zero_lt_one hsqrt_ge1
      _ = ε := by ring
      _ < 1 := lt_of_le_of_lt hε_exp (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlog_cδ : -Real.log cδ ≤ (1 / 2) * |Real.log ε| := by
    have h1 := Real.log_le_log hε0 hε_cδ
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have habs_δg : |Real.log δ_g| ≤ 4 * |Real.log ε| := by
    rw [abs_of_neg (Real.log_neg hδg_pos hδg_lt1)]
    have h1 := Real.log_le_log (by positivity) hδg_ge
    rw [Real.log_mul hcδ0.ne' (pow_ne_zero 2 hε0.ne'), Real.log_pow] at h1
    push_cast at h1; linarith
  have hsqrt_δg : Real.sqrt |Real.log δ_g| ≤ 2 * Real.sqrt |Real.log ε| := by
    calc Real.sqrt |Real.log δ_g| ≤ Real.sqrt (4 * |Real.log ε|) := Real.sqrt_le_sqrt habs_δg
      _ = 2 * Real.sqrt |Real.log ε| := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  rw [rho_of_pos hδg_pos]
  calc M * (δ_g * Real.sqrt |Real.log δ_g|)
      ≤ M * (δ_g * (2 * Real.sqrt |Real.log ε|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_δg hδg_pos.le) (by linarith)
    _ = ε / 2 := by
        dsimp [δ_g, cδ]
        field_simp [show M ≠ 0 by linarith, show Real.sqrt |Real.log ε| ≠ 0 by linarith]
        ring

/-- Existence of small-scale radii and covering constant $C_{\mathrm{cov}} > 0$ such that on every
closed geodesic ball $\overline{B}_r(x)$ ($0 < r < r_0$) equipped with the canonical metric $d_T$,
the space is compact and separable, has $d_T$-diameter at most $\delta(r) \le \varepsilon_0 < 1/2$,
and satisfies $N(\overline{B}_r(x), d_T, \varepsilon) \le C_{\mathrm{cov}} \psi(r, \varepsilon)$ for
all $\varepsilon \in (0, \delta(r))$. -/
theorem exists_canonicalMetric_covering_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) :
    ∃ (r₀ : ℝ) (ε₀ : ℝ) (δ : ℝ → ℝ) (C_cov : ℝ),
      r₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      0 < C_cov ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) r₀, 0 < δ r ∧ δ r ≤ ε₀) ∧
      (∀ (x : Sphere2) {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) r₀ →
        ∃ m : MetricSpace (CanonicalMetricBall P T x r),
          (∀ a b : CanonicalMetricBall P T x r,
            @dist _ m.toDist a b = canonicalMetric P T a.val b.val) ∧
          @CompactSpace (CanonicalMetricBall P T x r) m.toUniformSpace.toTopologicalSpace ∧
          (∃ D₀ : Set (CanonicalMetricBall P T x r),
            D₀.Countable ∧ @Dense _ m.toUniformSpace.toTopologicalSpace D₀) ∧
          (∀ a b : CanonicalMetricBall P T x r, @dist _ m.toDist a b ≤ δ r) ∧
          (∀ ε ∈ Set.Ioo (0 : ℝ) (δ r),
            ((@Metric.coveringNumber (CanonicalMetricBall P T x r)
              m.toPseudoEMetricSpace (Real.toNNReal ε) Set.univ).toNat : ℝ) ≤
              C_cov * psi r ε)) := by
  obtain ⟨D, hD, ε₁, hε₁, hequiv⟩ := canonicalMetric_equiv_rho hT hC
  have hD_pos : 0 < D := by linarith
  let M : ℝ := Real.sqrt D
  have hM : 1 ≤ M := Real.one_le_sqrt.mpr hD
  let cδ : ℝ := (4 * M)⁻¹
  have hcδ0 : 0 < cδ := by dsimp [cδ]; positivity
  let ε₀ : ℝ := min (Real.exp (-1)) (cδ ^ 2)
  have hexp1_lt_half : Real.exp (-1) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 1) zero_lt_two]; exact h1
  have hε₀_mem : ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (Real.exp_pos (-1)) (sq_pos_of_pos hcδ0),
      lt_of_le_of_lt (min_le_left _ _) hexp1_lt_half⟩
  let U : ℝ := 4 * max 1 (Real.log M) + 4
  have hU_gt2 : 2 ≤ U := by
    have : 1 ≤ max 1 (Real.log M) := le_max_left _ _; dsimp [U]; linarith
  let r₀ : ℝ := min (min (ε₁ / 2) (Real.exp (-U) / 2)) (ε₀ ^ 2 / (2 * M) ^ 2)
  have hr₀0 : 0 < r₀ := by
    dsimp [r₀]; refine lt_min (lt_min ?_ ?_) ?_ <;> positivity [hε₁.1, hε₀_mem.1]
  have hr₀_half : r₀ < 1 / 2 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith [hε₁.2])
  let δ : ℝ → ℝ := fun r ↦ M * rho (2 * r)
  let C_cov : ℝ := 4 * Real.pi ^ 2 * cδ⁻¹ ^ 2
  have hδ_le_ε₀ : ∀ r ∈ Set.Ioo (0 : ℝ) r₀, 0 < δ r ∧ δ r ≤ ε₀ := by
    intro r hr
    have h2r_pos : 0 < 2 * r := by linarith [hr.1]
    have h2r_le_U : 2 * r ≤ Real.exp (-U) := by
      have : r ≤ Real.exp (-U) / 2 := hr.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    have h2r_lt1 : 2 * r < 1 :=
      lt_of_le_of_lt h2r_le_U (Real.exp_lt_one_iff.mpr (by linarith))
    have hδ_pos : 0 < δ r := by
      dsimp [δ]; rw [rho_of_pos h2r_pos]
      exact mul_pos (by linarith)
        (mul_pos h2r_pos (Real.sqrt_pos.mpr (abs_pos.mpr (Real.log_neg h2r_pos h2r_lt1).ne)))
    have h2r_le_sq : 2 * r ≤ (ε₀ / M) ^ 2 := by
      have h1 : r ≤ ε₀ ^ 2 / (2 * M) ^ 2 := hr.2.le.trans (min_le_right _ _)
      have h2 : 2 * r ≤ 2 * (ε₀ ^ 2 / (2 * M) ^ 2) := by linarith
      have hsq_eq : 2 * (ε₀ ^ 2 / (2 * M) ^ 2) = (ε₀ / M) ^ 2 / 2 := by ring
      have hnn : 0 ≤ (ε₀ / M) ^ 2 := sq_nonneg _
      linarith
    refine ⟨hδ_pos, ?_⟩
    calc δ r = M * rho (2 * r) := rfl
      _ ≤ M * Real.sqrt (2 * r) :=
          mul_le_mul_of_nonneg_left (rho_le_sqrt h2r_pos h2r_lt1) (by linarith)
      _ ≤ M * Real.sqrt ((ε₀ / M) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2r_le_sq) (by linarith)
      _ = ε₀ := by rw [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ (by linarith)]
  refine ⟨r₀, ε₀, δ, C_cov, ⟨hr₀0, hr₀_half⟩, hε₀_mem, by positivity, hδ_le_ε₀, ?_⟩
  intro x r hr
  have h2r_le_ε₁ : 2 * r ≤ ε₁ := by
    have : r ≤ ε₁ / 2 := hr.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have h2r_le_U : 2 * r ≤ Real.exp (-U) := by
    have : r ≤ Real.exp (-U) / 2 := hr.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have h2r_le_exp1 : 2 * r ≤ Real.exp (-1) :=
    h2r_le_U.trans (Real.exp_le_exp.mpr (by linarith))
  let m : MetricSpace (CanonicalMetricBall P T x r) :=
    canonicalMetricBallMetric hT hD_pos hε₁.2 (fun y z hzy ↦ (hequiv y z hzy).1) x h2r_le_ε₁
  have hcanon_ub : ∀ a b : CanonicalMetricBall P T x r,
      canonicalMetric P T a.val b.val ≤ M * rho (geodesicDist a.val b.val) := by
    intro a b
    have hgeod_le_2r : geodesicDist a.val b.val ≤ 2 * r := by
      have htri := geodesicDist_triangle a.val x b.val; rw [geodesicDist_comm a.val x] at htri
      linarith [mem_closedGeodesicBall.mp a.mem, mem_closedGeodesicBall.mp b.mem]
    have hub := (hequiv a.val b.val (hgeod_le_2r.trans h2r_le_ε₁)).2
    have hsq : (M * rho (geodesicDist a.val b.val)) ^ 2 =
        D * rho (geodesicDist a.val b.val) ^ 2 := by
      dsimp [M]; rw [mul_pow, Real.sq_sqrt hD_pos.le]
    have hmr : 0 ≤ M * rho (geodesicDist a.val b.val) := mul_nonneg (by linarith) (rho_nonneg _)
    nlinarith [canonicalMetric_nonneg P T a.val b.val]
  refine ⟨m, fun a b ↦ by dsimp [m, canonicalMetricBallMetric],
    compactSpace_canonicalMetricBall hT hD_pos (fun y z hzy ↦ (hequiv y z hzy).2) x h2r_le_ε₁,
    ?_, ?_, ?_⟩
  · let instTop : TopologicalSpace (CanonicalMetricBall P T x r) :=
      m.toUniformSpace.toTopologicalSpace
    have : Nonempty (closedGeodesicBall x r) := ⟨⟨x, by simp [hr.1.le]⟩⟩
    obtain ⟨D_std, hD_count, hD_dense⟩ :=
      TopologicalSpace.exists_countable_dense (closedGeodesicBall x r)
    let φ : closedGeodesicBall x r → CanonicalMetricBall P T x r := fun y ↦ ⟨y.1, y.2⟩
    have hφ_surj : Function.Surjective φ := fun a ↦ ⟨⟨a.val, a.mem⟩, rfl⟩
    have hdense_img : @Dense _ instTop (φ '' D_std) :=
      @DenseRange.dense_image _ _ _ instTop D_std φ hφ_surj.denseRange
        (continuous_val_symm_canonicalMetricBall hT hD_pos
          (fun y z hzy ↦ (hequiv y z hzy).2) x h2r_le_ε₁) hD_dense
    exact ⟨φ '' D_std, hD_count.image φ, hdense_img⟩
  · intro a b
    have hgeod_le_2r : geodesicDist a.val b.val ≤ 2 * r := by
      have htri := geodesicDist_triangle a.val x b.val; rw [geodesicDist_comm a.val x] at htri
      linarith [mem_closedGeodesicBall.mp a.mem, mem_closedGeodesicBall.mp b.mem]
    have hmono := strictMonoOn_rho.monotoneOn
      ⟨geodesicDist_nonneg a.val b.val, hgeod_le_2r.trans h2r_le_exp1⟩
      ⟨by linarith [hr.1], h2r_le_exp1⟩ hgeod_le_2r
    have hdist_eq : @dist _ m.toDist a b = canonicalMetric P T a.val b.val := by
      dsimp [m, canonicalMetricBallMetric]
    rw [hdist_eq]
    exact (hcanon_ub a b).trans (mul_le_mul_of_nonneg_left hmono (by linarith))
  · intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε_le_ε₀ : ε ≤ ε₀ := hε.2.le.trans (hδ_le_ε₀ r hr).2
    have hε_exp : ε ≤ Real.exp (-1) := hε_le_ε₀.trans (min_le_left _ _)
    let δ_g : ℝ := cδ * ε / Real.sqrt |Real.log ε|
    have hlog_ε_le : Real.log ε ≤ -1 := by
      have := Real.log_le_log hε0 hε_exp; rwa [Real.log_exp] at this
    have habs_ε : |Real.log ε| = -Real.log ε := abs_of_neg (by linarith)
    have hsqrt_ge1 : 1 ≤ Real.sqrt |Real.log ε| := Real.one_le_sqrt.mpr (by linarith)
    have hδg_pos : 0 < δ_g := div_pos (mul_pos hcδ0 hε0) (by linarith)
    have hδg_le_r : δ_g ≤ r := by
      by_cases hε_le_2r : ε ≤ 2 * r
      · calc δ_g ≤ cδ * (2 * r) / 1 := div_le_div₀
              (mul_nonneg hcδ0.le (by linarith [hr.1]))
              (mul_le_mul_of_nonneg_left hε_le_2r hcδ0.le) zero_lt_one hsqrt_ge1
          _ = (2 * M)⁻¹ * r := by dsimp [cδ]; field_simp [show M ≠ 0 by linarith]; ring
          _ ≤ 1 * r := mul_le_mul_of_nonneg_right
              (inv_le_one_of_one_le₀ (by linarith)) hr.1.le
          _ = r := one_mul r
      · push Not at hε_le_2r
        have h2r_pos : 0 < 2 * r := by linarith [hr.1]
        have h2r_lt1 : 2 * r < 1 :=
          lt_of_le_of_lt h2r_le_exp1 (Real.exp_lt_one_iff.mpr (by norm_num))
        set u := -Real.log (2 * r)
        have hu_ge : U ≤ u := by
          have := Real.log_le_log h2r_pos h2r_le_U; rw [Real.log_exp] at this; linarith
        have hu_pos : 0 < u := by linarith
        have hlog_M_le : Real.log M ≤ u / 4 := by
          have : Real.log M ≤ max 1 (Real.log M) := le_max_right _ _
          dsimp [U] at hu_ge; linarith
        have hlog_u_le : Real.log u ≤ u / 2 := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 4)
          have h2 : Real.log u = Real.log (u / 4) + Real.log 4 := by
            rw [← Real.log_mul (by positivity) four_ne_zero]; congr 1; ring
          have h3 : Real.log 4 ≤ 3 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
          have : 1 ≤ max 1 (Real.log M) := le_max_left _ _
          dsimp [U] at hu_ge; linarith
        have hM_sqrt_u : M * Real.sqrt u ≤ Real.exp (u / 2) := by
          rw [← Real.exp_log (show 0 < M * Real.sqrt u by positivity), Real.exp_le_exp,
            Real.log_mul (by linarith) (Real.sqrt_pos.mpr hu_pos).ne', Real.log_sqrt hu_pos.le]
          linarith
        have hε_lt_exp : ε < Real.exp (-u / 2) := by
          have h2r_eq : 2 * r = Real.exp (-u) := by dsimp [u]; rw [neg_neg, Real.exp_log h2r_pos]
          calc ε < δ r := hε.2
            _ = (2 * r) * (M * Real.sqrt u) := by
                dsimp [δ, u]
                rw [rho_of_pos h2r_pos, abs_of_neg (Real.log_neg h2r_pos h2r_lt1)]; ring
            _ ≤ Real.exp (-u) * Real.exp (u / 2) := by
                rw [h2r_eq]; exact mul_le_mul_of_nonneg_left hM_sqrt_u (Real.exp_nonneg _)
            _ = Real.exp (-u / 2) := by rw [← Real.exp_add]; congr 1; ring
        have hsqrt_ε_gt : Real.sqrt (u / 2) ≤ Real.sqrt |Real.log ε| := by
          have := Real.log_lt_log hε0 hε_lt_exp; rw [Real.log_exp] at this
          exact Real.sqrt_le_sqrt (by linarith)
        have hsqrt_pos : 0 < Real.sqrt (u / 2) := Real.sqrt_pos.mpr (by linarith)
        have hδ_lt_M : δ r ≤ M * (2 * r) * Real.sqrt u := by
          dsimp [δ, u]
          rw [rho_of_pos h2r_pos, abs_of_neg (Real.log_neg h2r_pos h2r_lt1)]; linarith
        calc δ_g ≤ cδ * (M * (2 * r) * Real.sqrt u) / Real.sqrt (u / 2) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (hε.2.le.trans hδ_lt_M) hcδ0.le)
                hsqrt_pos hsqrt_ε_gt
          _ = ((1 / 2) * (Real.sqrt u / Real.sqrt (u / 2))) * r := by
              dsimp [cδ]; field_simp [show M ≠ 0 by linarith, hsqrt_pos.ne']; ring
          _ ≤ ((1 / 2) * 2) * r := by
              have hratio : Real.sqrt u / Real.sqrt (u / 2) ≤ 2 := by
                rw [div_le_iff₀ hsqrt_pos]
                have hsq : u ≤ (2 * Real.sqrt (u / 2)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
                nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg (u / 2), Real.sq_sqrt hu_pos.le]
              exact mul_le_mul_of_nonneg_right (by linarith) hr.1.le
          _ = r := by ring
    have hδg_le_exp1 : δ_g ≤ Real.exp (-1) :=
      hδg_le_r.trans ((by linarith [hr.1] : r ≤ 2 * r).trans h2r_le_exp1)
    have hpack_bound :=
      @TauCeti.packingNumber_le_of_forall_finset_card_le (CanonicalMetricBall P T x r)
        m.toPseudoMetricSpace.toPseudoEMetricSpace (Real.toNNReal ε) Set.univ
        (ENNReal.ofReal (C_cov * psi r ε)) ENNReal.ofReal_ne_top fun F _ hF_sep ↦ by
      let S : Finset Sphere2 := F.image CanonicalMetricBall.val
      have hS_sep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ_g < geodesicDist y z := by
        intro y hy z hz hyz
        rcases Finset.mem_image.mp hy with ⟨a, haF, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨b, hbF, rfl⟩
        have hed : (Real.toNNReal ε : ℝ≥0∞) <
            @edist _ m.toPseudoMetricSpace.toPseudoEMetricSpace.toEDist a b :=
          hF_sep haF hbF (fun h ↦ hyz (congrArg CanonicalMetricBall.val h))
        rw [@edist_dist (CanonicalMetricBall P T x r) m.toPseudoMetricSpace a b,
          ← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _),
          Real.coe_toNNReal ε hε0.le] at hed
        have hε_lt : ε < canonicalMetric P T a.val b.val := hed
        have hM_rho_le : M * rho δ_g ≤ ε / 2 :=
          modulus_geodesic_scale_bound hM hε0 hε_le_ε₀
        have hrho_lt : rho δ_g < rho (geodesicDist a.val b.val) := by
          have h1 := hcanon_ub a b
          have h2 : M * rho δ_g < M * rho (geodesicDist a.val b.val) := by linarith
          exact lt_of_mul_lt_mul_left h2 (by linarith : 0 ≤ M)
        by_contra hle; push Not at hle
        have := strictMonoOn_rho.monotoneOn
          ⟨geodesicDist_nonneg a.val b.val, hle.trans hδg_le_exp1⟩
          ⟨hδg_pos.le, hδg_le_exp1⟩ hle
        linarith
      have hcard_le := finset_geodesic_separated_card_le
        (by linarith : r < 1 / 4) hδg_pos hδg_le_r
        (fun y hy ↦ by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨a, _, rfl⟩; exact a.mem)
        hS_sep
      rw [Finset.card_image_of_injective F fun a b hab ↦ CanonicalMetricBall.ext hab] at hcard_le
      have hpsi_eq : (r / δ_g) ^ 2 = cδ⁻¹ ^ 2 * psi r ε := by
        dsimp [δ_g]; rw [psi_eq_mul]
        have hsq : Real.sqrt |Real.log ε| ^ 2 = |Real.log ε| := Real.sq_sqrt (by linarith)
        have habs_ne : |Real.log ε| ≠ 0 := by linarith
        rw [div_pow, div_pow, hsq]; field_simp [hcδ0.ne', hε0.ne', habs_ne]
      rw [← ENNReal.ofReal_natCast]; refine ENNReal.ofReal_le_ofReal (hcard_le.trans ?_)
      rw [hpsi_eq]; dsimp [C_cov]; ring_nf; exact le_rfl
    have hcov_le_pack := @Metric.coveringNumber_le_packingNumber (CanonicalMetricBall P T x r)
      m.toPseudoMetricSpace.toPseudoEMetricSpace (Real.toNNReal ε) Set.univ
    cases hp : @Metric.packingNumber (CanonicalMetricBall P T x r)
        m.toPseudoMetricSpace.toPseudoEMetricSpace (Real.toNNReal ε) Set.univ with
    | top =>
        rw [hp] at hpack_bound; simp at hpack_bound
    | coe k =>
        rw [hp] at hcov_le_pack hpack_bound
        have htoNat_le : (@Metric.coveringNumber (CanonicalMetricBall P T x r)
            m.toPseudoMetricSpace.toPseudoEMetricSpace (Real.toNNReal ε) Set.univ).toNat ≤ k :=
          ENat.toNat_le_toNat hcov_le_pack (ENat.natCast_ne_top k)
        have hk_le : (k : ℝ) ≤ C_cov * psi r ε := by
          have hk_cast : ((k : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := by
            simp [ENNReal.ofReal_natCast]
          have hpsi_nn : 0 ≤ C_cov * psi r ε :=
            mul_nonneg (by positivity) (by rw [psi_eq_mul]; positivity)
          rw [hk_cast, ENNReal.ofReal_le_ofReal_iff hpsi_nn] at hpack_bound
          exact hpack_bound
        exact (Nat.cast_le.mpr htoNat_le).trans hk_le

end Papers.arxiv_2508_08562
