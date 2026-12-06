module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karen Habermann, Emmanuel Hartman,
   "Brownian motion on spaces of discrete regular curves", arXiv:2510.24593,
   https://arxiv.org/abs/2510.24593v1, DOI: https://doi.org/10.1214/26-ECP768. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.GrigoryanCriterion
public import Papers.arxiv_2510_24593.Defs
public import Papers.arxiv_2510_24593.EdgeRational

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2510_24593.GeodesicCompleteness
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Geodesic Ball Volume Growth and Stochastic Completeness

This module formalizes the geodesic ball volume growth bounds, Grigor'yan's volume-growth
integral criterion, global scaling invariance, unbounded geodesic ball volume, and stochastic
completeness for spaces of discrete regular curves in Habermann and Hartman, *Brownian motion on
spaces of discrete regular curves* (`arXiv:2510.24593v1`, DOI `10.1214/26-ECP768`).

All declarations in this module—including `grigoryan_stochastic_completeness`,
`isStochasticallyComplete_regularCurveManifold`, `regularPolygon_completeness_witness`, and
`regularPolygon_stochasticCompleteness_witness`—are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), invoking the proved `PaperLib` theorem
`ProbabilityTheory.isStochasticallyComplete_of_tendsto_integral_div_log_geodesicBallVolume`
(derived from `ProbabilityTheory.isStochasticallyComplete_of_grigoryan` in
`PaperLib.Probability.Diffusion.GrigoryanCriterion`).

## Main declarations

- `sobolevGeodesicBallVolume`, `geodesicBallVolume_ofCurve_eq`,
  `sqrt_det_sobolevMetricMatrix_le_on_geodesicBall`,
  `sobolevGeodesicBallVolume_le_pow_mul_exp`, and
  `geodesicBallVolume_regularCurveManifold_le_pow_mul_exp`: polynomial-exponential upper bounds
  on the Riemannian volume $V_{g^m}(v_0, r)$ of geodesic balls for $m \ge 2$.
- `grigoryan_stochastic_completeness`: Grigor'yan's unclamped logarithmic integral criterion for
  stochastic completeness of geodesically complete finite-dimensional Riemannian manifolds.
- `sobolevForm_smul`, `tendsto_geodesicBallVolume_regularCurveManifold_atTop`, and
  `tendsto_integral_div_log_geodesicBallVolume_regularCurveManifold`: positive homothety
  invariance of $g^m$, divergence of $V_{g^m}(v_0, r) \to \infty$ as $r \to \infty$, and
  divergence of $\int_a^\infty \frac{r}{\log V_{g^m}(v_0, r)}\,\mathrm{d}r = \infty$ for $m \ge 2$.
- `isStochasticallyComplete_regularCurveManifold`, `regularPolygon_completeness_witness`, and
  `regularPolygon_stochasticCompleteness_witness`: stochastic completeness of
  $(\mathbb{R}_*^{d \times n}, g^m)$ for all $d \ge 2$, $n \ge 3$, and $m \ge 2$, together with
  concrete intended-domain regular-polygon witnesses.

## Source correspondence

Informal source: `main.tex` (`arXiv:2510.24593v1`):

- Theorem 2 (`main.tex:159-161`; proof at `main.tex:309-316`):
  `tendsto_integral_div_log_geodesicBallVolume_regularCurveManifold`,
  `isStochasticallyComplete_regularCurveManifold`, `regularPolygon_completeness_witness`,
  `regularPolygon_stochasticCompleteness_witness`.
- Theorem 3 (`main.tex:166-172`): `grigoryan_stochastic_completeness`.
- Proposition 7 (`main.tex:267-305`): `sobolevGeodesicBallVolume`,
  `sqrt_det_sobolevMetricMatrix_le_on_geodesicBall`,
  `sobolevGeodesicBallVolume_le_pow_mul_exp`,
  `geodesicBallVolume_regularCurveManifold_le_pow_mul_exp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_24593

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

/-! ### 1. Geodesic Ball Volume Growth Control for `m ≥ 2` -/

/-- Real Riemannian volume $V_{g^m}(v_0, r)$ of the geodesic ball $B_{g^m}(v_0, r)$ in
`SobolevCurveSpace d n m`. -/
@[nolint defsWithUnderscore]
def sobolevGeodesicBallVolume {d n : ℕ} (m : ℕ) (v₀ : DiscreteRegularCurves d n) (r : ℝ) : ℝ :=
  (TauCeti.riemannianVolume 𝓘(ℝ, CurveAmbient d n) (SobolevCurveSpace d n m)
    (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) '' geodesicBall m v₀ r)).toReal

theorem sobolevGeodesicBallVolume_def {d n : ℕ} (m : ℕ) (v₀ : DiscreteRegularCurves d n) :
    sobolevGeodesicBallVolume m v₀ = fun r ↦
      (TauCeti.riemannianVolume 𝓘(ℝ, CurveAmbient d n) (SobolevCurveSpace d n m)
        (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) '' geodesicBall m v₀ r)).toReal := by
  rfl

@[simp]
theorem sobolevGeodesicBallVolume_apply {d n : ℕ} (m : ℕ) (v₀ : DiscreteRegularCurves d n)
    (r : ℝ) :
    sobolevGeodesicBallVolume m v₀ r =
      (TauCeti.riemannianVolume 𝓘(ℝ, CurveAmbient d n) (SobolevCurveSpace d n m)
        (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) '' geodesicBall m v₀ r)).toReal := by
  rfl

/-- Agreement between `ProbabilityTheory.geodesicBallVolume` on `RegularCurveManifold hd hn m`
and `sobolevGeodesicBallVolume`. -/
theorem geodesicBallVolume_ofCurve_eq {d n m : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n)
    (v₀ : DiscreteRegularCurves d n) (r : ℝ) :
    ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient d n)
        (RegularCurveManifold.ofCurve hd hn m v₀) r =
      sobolevGeodesicBallVolume m v₀ r := by
  rw [ProbabilityTheory.geodesicBallVolume_eq_toReal_riemannianVolume,
    riemannianVolume_ball_regularCurveManifold_eq_lintegral,
    sobolevGeodesicBallVolume_apply,
    riemannianVolume_geodesicBall_sobolevCurveSpace_eq_lintegral]

/-- Uniform exponential upper bound on the Riemannian volume density
$\sqrt{\det \mathbf{G}^m(v)}$ over geodesic balls $B_{g^m}(v_0, r)$ for $m \ge 2$. -/
theorem sqrt_det_sobolevMetricMatrix_le_on_geodesicBall {d n m : ℕ} (hm : 2 ≤ m)
    (v₀ : DiscreteRegularCurves d n) :
    ∃ B₀ > 0, ∃ B₁ > 0, ∀ r > 0, ∀ v ∈ geodesicBall m v₀ r,
      Real.sqrt (sobolevMetricMatrix m (v : CurveAmbient d n)).det ≤
        B₀ * Real.exp (B₁ * r) := by
  obtain ⟨P₁, P₂, _, hP₂_mem, hrat⟩ := det_sobolevMetricMatrix_le_pos_edgeRational d n m
  obtain ⟨C₀, hC₀, C₁, hC₁, hedge⟩ := edgeLength_bounds_on_geodesicBall hm v₀
  obtain ⟨D₂, k₂, hD₂, hk₂, hlow⟩ :=
    exists_exp_neg_mul_le_eval_of_mem_edgeDenomSubmonoid hP₂_mem hC₀
  obtain ⟨D₄, k₁, hD₄, hk₁, hhigh⟩ := exists_eval_le_exp_mul n P₁ hC₁
  let D₃ : ℝ := (k₂ : ℝ) / (2 : ℝ) ^ (m - 1)
  let D₅ : ℝ := (k₁ : ℝ) / (2 : ℝ) ^ (m - 1)
  have hk₂_pos : (0 : ℝ) < k₂ := Nat.cast_pos.mpr (by omega)
  have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (by omega)
  have hD₃ : 0 < D₃ := by positivity
  have hD₅ : 0 < D₅ := by positivity
  let B₀ : ℝ := Real.sqrt (D₄ / D₂)
  let B₁ : ℝ := (D₅ + D₃) / 2
  have hB₀ : 0 < B₀ := Real.sqrt_pos.mpr (div_pos hD₄ hD₂)
  have hB₁ : 0 < B₁ := by positivity
  refine ⟨B₀, hB₀, B₁, hB₁, fun r hr v hv ↦ ?_⟩
  let α : ℝ := r / (2 : ℝ) ^ (m - 1)
  have hα : 0 ≤ α := by positivity
  have hx_low : ∀ i : Fin n,
      C₀ * Real.exp (-α) ≤ edgeLengthTuple (v : CurveAmbient d n) i := fun i ↦ by
    rw [edgeLengthTuple_apply, show -α = -r / (2 : ℝ) ^ (m - 1) by dsimp [α]; ring]
    exact (hedge r hr v hv i).1
  have hx_high : ∀ i : Fin n,
      0 ≤ edgeLengthTuple (v : CurveAmbient d n) i ∧
        edgeLengthTuple (v : CurveAmbient d n) i ≤ C₁ * Real.exp α := fun i ↦
    ⟨edgeLengthTuple_nonneg _ i, by rw [edgeLengthTuple_apply]; exact (hedge r hr v hv i).2⟩
  have hP₂_ge : D₂ * Real.exp (-D₃ * r) ≤
      MvPolynomial.eval (edgeLengthTuple (v : CurveAmbient d n)) P₂ := by
    have h := hlow (edgeLengthTuple (v : CurveAmbient d n)) α hα hx_low
    rwa [show -(k₂ : ℝ) * α = -D₃ * r by dsimp [α, D₃]; ring] at h
  have hP₁_le : MvPolynomial.eval (edgeLengthTuple (v : CurveAmbient d n)) P₁ ≤
      D₄ * Real.exp (D₅ * r) := by
    have h := hhigh (edgeLengthTuple (v : CurveAmbient d n)) α hα hx_high
    rwa [show (k₁ : ℝ) * α = D₅ * r by dsimp [α, D₅]; ring] at h
  have hdet_le : (sobolevMetricMatrix m (v : CurveAmbient d n)).det ≤
      (D₄ / D₂) * Real.exp ((D₅ + D₃) * r) := by
    calc (sobolevMetricMatrix m (v : CurveAmbient d n)).det
        ≤ MvPolynomial.eval (edgeLengthTuple (v : CurveAmbient d n)) P₁ /
            MvPolynomial.eval (edgeLengthTuple (v : CurveAmbient d n)) P₂ := (hrat v).2.2
      _ ≤ (D₄ * Real.exp (D₅ * r)) /
            MvPolynomial.eval (edgeLengthTuple (v : CurveAmbient d n)) P₂ :=
          div_le_div_of_nonneg_right hP₁_le (hrat v).2.1.le
      _ ≤ (D₄ * Real.exp (D₅ * r)) / (D₂ * Real.exp (-D₃ * r)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hP₂_ge
      _ = (D₄ / D₂) * (Real.exp (D₅ * r) * Real.exp (D₃ * r)) := by
          rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, show -(-D₃ * r) = D₃ * r by ring]
          ring
      _ = (D₄ / D₂) * Real.exp ((D₅ + D₃) * r) := by
          rw [← Real.exp_add, ← add_mul]
  calc Real.sqrt (sobolevMetricMatrix m (v : CurveAmbient d n)).det
      ≤ Real.sqrt ((D₄ / D₂) * Real.exp ((D₅ + D₃) * r)) := Real.sqrt_le_sqrt hdet_le
    _ = B₀ * Real.sqrt ((Real.exp (B₁ * r)) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), ← Real.exp_nat_mul]
          dsimp only [B₀, B₁]
          congr 3
          ring
    _ = B₀ * Real.exp (B₁ * r) := by rw [Real.sqrt_sq (Real.exp_pos _).le]

private theorem volume_closedBall_curveAmbient_le {d n : ℕ} (w₀ : CurveAmbient d n)
    {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume (Metric.closedBall w₀ R) ≤ ENNReal.ofReal ((2 * R) ^ (d * n)) := by
  let e₁ : CurveAmbient d n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
    (curveStdOrthonormalBasis d n).repr
  let e₂ : EuclideanSpace ℝ (Fin n × Fin d) ≃ᵐ (Fin n × Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin n × Fin d → ℝ)).symm
  let φ : CurveAmbient d n → (Fin n × Fin d → ℝ) := e₂ ∘ e₁
  have hmp : MeasurePreserving φ volume volume :=
    MeasurePreserving.comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n × Fin d))
      e₁.measurePreserving
  let a : Fin n × Fin d → ℝ := fun p ↦ φ w₀ p - R
  let b : Fin n × Fin d → ℝ := fun p ↦ φ w₀ p + R
  have hsub : Metric.closedBall w₀ R ⊆ φ ⁻¹' Icc a b := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · have hcoord : |e₁ (w - w₀) p| ≤ R := by
        calc |e₁ (w - w₀) p| = ‖e₁ (w - w₀) p‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖e₁ (w - w₀)‖ := PiLp.norm_apply_le (e₁ (w - w₀)) p
          _ = ‖w - w₀‖ := e₁.norm_map (w - w₀)
          _ ≤ R := hw
      have hdiff : e₁ (w - w₀) p = φ w p - φ w₀ p := by
        simp [φ, e₁, e₂, map_sub]
      linarith [(abs_le.mp (hdiff ▸ hcoord)).1]
    · have hcoord : |e₁ (w - w₀) p| ≤ R := by
        calc |e₁ (w - w₀) p| = ‖e₁ (w - w₀) p‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖e₁ (w - w₀)‖ := PiLp.norm_apply_le (e₁ (w - w₀)) p
          _ = ‖w - w₀‖ := e₁.norm_map (w - w₀)
          _ ≤ R := hw
      have hdiff : e₁ (w - w₀) p = φ w p - φ w₀ p := by
        simp [φ, e₁, e₂, map_sub]
      linarith [(abs_le.mp (hdiff ▸ hcoord)).2]
  calc MeasureTheory.volume (Metric.closedBall w₀ R)
      ≤ MeasureTheory.volume (φ ⁻¹' Icc a b) := measure_mono hsub
    _ = MeasureTheory.volume (Icc a b) :=
          hmp.measure_preimage isClosed_Icc.measurableSet.nullMeasurableSet
    _ = ∏ p : Fin n × Fin d, ENNReal.ofReal (b p - a p) := Real.volume_Icc_pi
    _ = ∏ _p : Fin n × Fin d, ENNReal.ofReal (2 * R) := by
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          dsimp [a, b]
          ring_nf
    _ = ENNReal.ofReal ((2 * R) ^ (d * n)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, Nat.mul_comm n d, ENNReal.ofReal_pow (by positivity)]

/-- Polynomial-exponential upper bound on the Riemannian volume $V_{g^m}(v_0, r)$ of geodesic
balls in `SobolevCurveSpace d n m` for $m \ge 2$. -/
theorem sobolevGeodesicBallVolume_le_pow_mul_exp {d n m : ℕ} (hm : 2 ≤ m)
    (v₀ : DiscreteRegularCurves d n) :
    ∃ D₀ > 0, ∃ D₁ > 0, ∀ r > 0,
      sobolevGeodesicBallVolume m v₀ r ≤
        (2 * r) ^ (d * n) * D₀ * Real.exp (D₁ * r) := by
  obtain ⟨B₀, hB₀, B₁, hB₁, hdens⟩ := sqrt_det_sobolevMetricMatrix_le_on_geodesicBall hm v₀
  obtain ⟨K₀, hK₀, K₁, hK₁, hdisp⟩ := norm_sub_le_on_geodesicBall hm v₀
  let D₀ : ℝ := K₀ ^ (d * n) * B₀
  let D₁ : ℝ := ((d * n : ℕ) : ℝ) * K₁ + B₁
  have hD₀ : 0 < D₀ := by positivity
  have hD₁ : 0 < D₁ := by positivity
  refine ⟨D₀, hD₀, D₁, hD₁, fun r hr ↦ ?_⟩
  let S : Set (CurveAmbient d n) := DiscreteRegularCurves.coe '' geodesicBall m v₀ r
  let R : ℝ := K₀ * r * Real.exp (K₁ * r)
  have hR_pos : 0 < R := by positivity
  have hS_sub : S ⊆ Metric.closedBall (v₀ : CurveAmbient d n) R := by
    rintro x ⟨v, hv, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hdisp r hr v hv
  have hlint :
      ∫⁻ x in S, ENNReal.ofReal (Real.sqrt (sobolevMetricMatrix m x).det) ∂volume ≤
        ENNReal.ofReal ((2 * r) ^ (d * n) * D₀ * Real.exp (D₁ * r)) := by
    calc ∫⁻ x in S, ENNReal.ofReal (Real.sqrt (sobolevMetricMatrix m x).det) ∂volume
        ≤ ∫⁻ _x in S, ENNReal.ofReal (B₀ * Real.exp (B₁ * r)) ∂volume := by
            refine setLIntegral_mono measurable_const fun x hx ↦ ?_
            rcases hx with ⟨v, hv, rfl⟩
            exact ENNReal.ofReal_le_ofReal (hdens r hr v hv)
      _ = ENNReal.ofReal (B₀ * Real.exp (B₁ * r)) * volume S := by
            rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (B₀ * Real.exp (B₁ * r)) *
            volume (Metric.closedBall (v₀ : CurveAmbient d n) R) :=
          mul_le_mul_of_nonneg_left (measure_mono hS_sub) zero_le
      _ ≤ ENNReal.ofReal (B₀ * Real.exp (B₁ * r)) * ENNReal.ofReal ((2 * R) ^ (d * n)) :=
          mul_le_mul_of_nonneg_left
            (volume_closedBall_curveAmbient_le (v₀ : CurveAmbient d n) hR_pos.le) zero_le
      _ = ENNReal.ofReal ((2 * R) ^ (d * n) * (B₀ * Real.exp (B₁ * r))) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
      _ = ENNReal.ofReal ((2 * r) ^ (d * n) * D₀ * Real.exp (D₁ * r)) := by
          congr 1
          have hpow : (2 * R) ^ (d * n) =
              (2 * r) ^ (d * n) * K₀ ^ (d * n) * Real.exp (((d * n : ℕ) : ℝ) * (K₁ * r)) := by
            dsimp only [R]
            rw [show 2 * (K₀ * r * Real.exp (K₁ * r)) =
                (2 * r) * K₀ * Real.exp (K₁ * r) by ring,
              mul_pow, mul_pow, ← Real.exp_nat_mul]
          rw [hpow]
          dsimp only [D₀, D₁]
          rw [show (((d * n : ℕ) : ℝ) * K₁ + B₁) * r =
              ((d * n : ℕ) : ℝ) * (K₁ * r) + B₁ * r by ring, Real.exp_add]
          ring
  rw [sobolevGeodesicBallVolume_apply, riemannianVolume_geodesicBall_sobolevCurveSpace_eq_lintegral]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Polynomial-exponential upper bound on the Riemannian geodesic ball volume on
`RegularCurveManifold hd hn m` for $d \ge 2$, $n \ge 3$, and $m \ge 2$. -/
theorem geodesicBallVolume_regularCurveManifold_le_pow_mul_exp {d n m : ℕ}
    (hd : 2 ≤ d) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (p₀ : RegularCurveManifold hd hn m) :
    ∃ D₀ > 0, ∃ D₁ > 0, ∀ r > 0,
      ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient d n) p₀ r ≤
        (2 * r) ^ (d * n) * D₀ * Real.exp (D₁ * r) := by
  obtain ⟨D₀, hD₀, D₁, hD₁, hbd⟩ := sobolevGeodesicBallVolume_le_pow_mul_exp hm p₀.toCurve
  refine ⟨D₀, hD₀, D₁, hD₁, fun r hr ↦ ?_⟩
  rw [← RegularCurveManifold.ofCurve_toCurve p₀, geodesicBallVolume_ofCurve_eq]
  exact hbd r hr

/-! ### 2. Grigor'yan's Volume-Growth Criterion for Stochastic Completeness -/

/-- Grigor'yan's volume-growth integral criterion for stochastic completeness of geodesically
complete finite-dimensional Riemannian manifolds. -/
theorem grigoryan_stochastic_completeness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hcomplete : ∀ p : M, TauCeti.Manifold.IsGeodesicallyCompleteAt I M p)
    {x : M} {a : ℝ} (ha : 0 < a)
    (hvol : Filter.Tendsto
      (fun R : ℝ ↦ ∫ r in a..R,
        r / Real.log (ProbabilityTheory.geodesicBallVolume I x r))
      Filter.atTop Filter.atTop) :
    ProbabilityTheory.IsStochasticallyComplete I M :=
  ProbabilityTheory.isStochasticallyComplete_of_tendsto_integral_div_log_geodesicBallVolume
    hcomplete ha hvol

/-! ### 3. Homothety Invariance, Unbounded Ball Volume & Stochastic Completeness -/

private theorem edgeLength_smul_of_nonneg {d n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v : CurveAmbient d n) (i : Fin n) :
    edgeLength (c • v) i = c * edgeLength v i := by
  rw [edgeLength_apply, curveEdge_apply, PiLp.smul_apply, PiLp.smul_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hc, ← curveEdge_apply, ← edgeLength_apply]

private theorem curveLength_smul_of_nonneg {d n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v : CurveAmbient d n) :
    curveLength (c • v) = c * curveLength v := by
  simp_rw [curveLength_apply, edgeLength_smul_of_nonneg hc, ← Finset.mul_sum]

private theorem sobolevWeight_smul_of_nonneg {d n : ℕ} (m : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (v : CurveAmbient d n) (i : Fin n) :
    sobolevWeight m (c • v) i = c * sobolevWeight m v i := by
  rw [sobolevWeight_apply, sobolevWeight_apply]
  split_ifs
  · exact edgeLength_smul_of_nonneg hc v i
  · rw [edgeLength_smul_of_nonneg hc, edgeLength_smul_of_nonneg hc]
    ring

private theorem arcLengthDeriv_smul_curve_smul {d n : ℕ} (m : ℕ) {c : ℝ} (hc : 0 < c)
    (v h : CurveAmbient d n) :
    arcLengthDeriv m (c • v) (c • h) = c ^ (1 - (m : ℤ)) • arcLengthDeriv m v h := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    ext i j
    rw [arcLengthDeriv_succ_apply, PiLp.smul_apply, arcLengthDeriv_succ_apply, ih]
    have hexp : c⁻¹ * c ^ (1 - (m : ℤ)) = c ^ (1 - ((m + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hc.ne']
      congr 1
      push_cast
      ring
    split_ifs
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, edgeLength_smul_of_nonneg hc.le,
        mul_inv]
      calc c⁻¹ * (edgeLength v i)⁻¹ *
            (c ^ (1 - (m : ℤ)) * arcLengthDeriv m v h (cyclicNext i) j -
              c ^ (1 - (m : ℤ)) * arcLengthDeriv m v h i j)
          = (c⁻¹ * c ^ (1 - (m : ℤ))) * ((edgeLength v i)⁻¹ *
              (arcLengthDeriv m v h (cyclicNext i) j - arcLengthDeriv m v h i j)) := by ring
        _ = c ^ (1 - ((m + 1 : ℕ) : ℤ)) * ((edgeLength v i)⁻¹ *
              (arcLengthDeriv m v h (cyclicNext i) j - arcLengthDeriv m v h i j)) := by rw [hexp]
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, edgeLength_smul_of_nonneg hc.le]
      have havg : ((c * edgeLength v i + c * edgeLength v (cyclicPrev i)) / 2)⁻¹ =
          c⁻¹ * (((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹) := by
        rw [show (c * edgeLength v i + c * edgeLength v (cyclicPrev i)) / 2 =
            c * ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2) by ring, mul_inv]
      rw [havg]
      calc c⁻¹ * ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹ *
            (c ^ (1 - (m : ℤ)) * arcLengthDeriv m v h i j -
              c ^ (1 - (m : ℤ)) * arcLengthDeriv m v h (cyclicPrev i) j)
          = (c⁻¹ * c ^ (1 - (m : ℤ))) * (((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹ *
              (arcLengthDeriv m v h i j - arcLengthDeriv m v h (cyclicPrev i) j)) := by ring
        _ = c ^ (1 - ((m + 1 : ℕ) : ℤ)) * (((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹ *
              (arcLengthDeriv m v h i j - arcLengthDeriv m v h (cyclicPrev i) j)) := by rw [hexp]

/-- Scale invariance of the discrete Sobolev metric $g^m$: simultaneous dilation of the curve $v$
and tangent vectors $h, k$ by any factor $c > 0$ preserves $g_v^m(h, k)$. -/
theorem sobolevForm_smul {d n : ℕ} (m : ℕ) {c : ℝ} (hc : 0 < c)
    (v h k : CurveAmbient d n) :
    sobolevForm m (c • v) (c • h) (c • k) = sobolevForm m v h k := by
  rw [sobolevForm_apply, sobolevForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc0 : c ≠ 0 := hc.ne'
  have ht1 : ⟪(c • h) i, (c • k) i⟫_ℝ / curveLength (c • v) ^ 3 *
      ((edgeLength (c • v) i + edgeLength (c • v) (cyclicPrev i)) / 2) =
      ⟪h i, k i⟫_ℝ / curveLength v ^ 3 *
        ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2) := by
    rw [PiLp.smul_apply, PiLp.smul_apply, real_inner_smul_left, real_inner_smul_right,
      curveLength_smul_of_nonneg hc.le, edgeLength_smul_of_nonneg hc.le,
      edgeLength_smul_of_nonneg hc.le, mul_pow]
    have havg : (c * edgeLength v i + c * edgeLength v (cyclicPrev i)) / 2 =
        c * ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2) := by ring
    rw [havg]
    calc (c * (c * ⟪h i, k i⟫_ℝ)) / (c ^ 3 * curveLength v ^ 3) *
          (c * ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2))
        = (c ^ 3 / c ^ 3) * (⟪h i, k i⟫_ℝ / curveLength v ^ 3 *
            ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)) := by ring
      _ = ⟪h i, k i⟫_ℝ / curveLength v ^ 3 *
            ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2) := by
          rw [div_self (pow_ne_zero 3 hc0), one_mul]
  have ht2 : ⟪arcLengthDeriv m (c • v) (c • h) i, arcLengthDeriv m (c • v) (c • k) i⟫_ℝ /
      curveLength (c • v) ^ ((3 : ℤ) - 2 * (m : ℤ)) * sobolevWeight m (c • v) i =
      ⟪arcLengthDeriv m v h i, arcLengthDeriv m v k i⟫_ℝ /
        curveLength v ^ ((3 : ℤ) - 2 * (m : ℤ)) * sobolevWeight m v i := by
    rw [arcLengthDeriv_smul_curve_smul m hc, arcLengthDeriv_smul_curve_smul m hc,
      PiLp.smul_apply, PiLp.smul_apply, real_inner_smul_left, real_inner_smul_right,
      curveLength_smul_of_nonneg hc.le, mul_zpow, sobolevWeight_smul_of_nonneg m hc.le]
    let e : ℤ := (3 : ℤ) - 2 * (m : ℤ)
    let a : ℝ := c ^ (1 - (m : ℤ))
    have hfac : a * a * c * (c ^ e)⁻¹ = 1 := by
      have ha2 : a * a = c ^ (2 - 2 * (m : ℤ)) := by
        dsimp only [a]
        rw [← zpow_add₀ hc0]
        congr 1
        ring
      have ha2c : a * a * c = c ^ e := by
        rw [ha2, ← zpow_add_one₀ hc0]
        congr 1
        dsimp only [e]
        ring
      rw [ha2c, mul_inv_cancel₀ (zpow_ne_zero e hc0)]
    calc (a * (a * ⟪arcLengthDeriv m v h i, arcLengthDeriv m v k i⟫_ℝ)) /
          (c ^ e * curveLength v ^ e) * (c * sobolevWeight m v i)
        = (a * a * c * (c ^ e)⁻¹) *
            (⟪arcLengthDeriv m v h i, arcLengthDeriv m v k i⟫_ℝ /
              curveLength v ^ e * sobolevWeight m v i) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ = ⟪arcLengthDeriv m v h i, arcLengthDeriv m v k i⟫_ℝ /
            curveLength v ^ e * sobolevWeight m v i := by rw [hfac, one_mul]
  rw [ht1, ht2]

private def scaleRegularCurve {d n : ℕ} (c : ℝ) (hc : c ≠ 0) (v : DiscreteRegularCurves d n) :
    DiscreteRegularCurves d n :=
  DiscreteRegularCurves.mk (c • (v : CurveAmbient d n)) fun i heq ↦
    v.vertex_ne_next i ((smul_right_injective _ hc) heq)

private theorem contMDiff_scaleRegularCurve {d n : ℕ} (c : ℝ) (hc : c ≠ 0) :
    ContMDiff 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) ∞
      (scaleRegularCurve (d := d) (n := n) c hc) := by
  rw [← DiscreteRegularCurves.contMDiff_coe_comp_iff]
  have hfn : DiscreteRegularCurves.coe ∘ scaleRegularCurve (d := d) (n := n) c hc =
      (c • ContinuousLinearMap.id ℝ (CurveAmbient d n)) ∘ DiscreteRegularCurves.coe := by
    ext v i j
    simp [scaleRegularCurve]
  rw [hfn]
  exact ((c • ContinuousLinearMap.id ℝ (CurveAmbient d n)).contDiff.contMDiff).comp
    DiscreteRegularCurves.contMDiff_coe

private def scaleDiffeomorph {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (c : ℝ) (hc : 0 < c) :
    RegularCurveManifold hd hn m ≃ₘ^∞⟮𝓘(ℝ, CurveAmbient d n), 𝓘(ℝ, CurveAmbient d n)⟯
      RegularCurveManifold hd hn m where
  toEquiv :=
    { toFun := fun x ↦ RegularCurveManifold.ofCurve hd hn m (scaleRegularCurve c hc.ne' x.toCurve)
      invFun := fun x ↦ RegularCurveManifold.ofCurve hd hn m
        (scaleRegularCurve c⁻¹ (inv_ne_zero hc.ne') x.toCurve)
      left_inv := fun x ↦ by
        apply RegularCurveManifold.ext
        apply DiscreteRegularCurves.ext
        simp [scaleRegularCurve, inv_smul_smul₀ hc.ne']
      right_inv := fun x ↦ by
        apply RegularCurveManifold.ext
        apply DiscreteRegularCurves.ext
        simp [scaleRegularCurve, smul_inv_smul₀ hc.ne'] }
  contMDiff_toFun :=
    (RegularCurveManifold.contMDiff_ofCurve hd hn m).comp
      ((contMDiff_scaleRegularCurve c hc.ne').comp RegularCurveManifold.contMDiff_toCurve)
  contMDiff_invFun :=
    (RegularCurveManifold.contMDiff_ofCurve hd hn m).comp
      ((contMDiff_scaleRegularCurve c⁻¹ (inv_ne_zero hc.ne')).comp
        RegularCurveManifold.contMDiff_toCurve)

private theorem scaleDiffeomorph_apply {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (c : ℝ) (hc : 0 < c) (x : RegularCurveManifold hd hn m) :
    scaleDiffeomorph hd hn m c hc x =
      RegularCurveManifold.ofCurve hd hn m (scaleRegularCurve c hc.ne' x.toCurve) := by
  rfl

private def scaleRiemannianIsometry {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (c : ℝ) (hc : 0 < c) :
    TauCeti.RiemannianIsometry 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n)
      (RegularCurveManifold hd hn m) (RegularCurveManifold hd hn m) where
  toDiffeomorph := scaleDiffeomorph hd hn m c hc
  inner_mfderiv' x v w := by
    let Φ := scaleDiffeomorph hd hn m c hc
    have hmdiff : MDifferentiableAt 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) Φ x :=
      (Φ.contMDiff_toFun x).mdifferentiableAt (by simp)
    have hcast : ∀ u : TangentSpace 𝓘(ℝ, CurveAmbient d n) x,
        tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) (Φ x)
          (mfderiv 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) Φ x u) =
          c • tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) x u := fun u ↦ by
      have h1 := hmdiff.tangentSpaceCastModel_mfderiv_apply u
      have hx_tgt : extChartAt 𝓘(ℝ, CurveAmbient d n) x x ∈
          (extChartAt 𝓘(ℝ, CurveAmbient d n) x).target :=
        mem_extChartAt_target x
      have hev :
          writtenInExtChartAt 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) x Φ =ᶠ[
            𝓝 (extChartAt 𝓘(ℝ, CurveAmbient d n) x x)]
          ⇑(c • ContinuousLinearMap.id ℝ (CurveAmbient d n)) := by
        refine Filter.eventuallyEq_of_mem
          ((isOpen_extChartAt_target x).mem_nhds hx_tgt) fun z hz ↦ ?_
        have hright : (((extChartAt 𝓘(ℝ, CurveAmbient d n) x).symm z).toCurve : CurveAmbient d n) =
            z := by
          rw [← RegularCurveManifold.extChartAt_apply x]
          exact (extChartAt 𝓘(ℝ, CurveAmbient d n) x).right_inv hz
        change extChartAt 𝓘(ℝ, CurveAmbient d n) (Φ x)
            (Φ ((extChartAt 𝓘(ℝ, CurveAmbient d n) x).symm z)) =
          (c • ContinuousLinearMap.id ℝ (CurveAmbient d n)) z
        rw [RegularCurveManifold.extChartAt_apply, scaleDiffeomorph_apply,
          RegularCurveManifold.toCurve_ofCurve]
        dsimp only [scaleRegularCurve]
        rw [DiscreteRegularCurves.coe_mk, hright]
        rfl
      rw [hev.fderiv_eq, ContinuousLinearMap.fderiv] at h1
      simpa using h1
    rw [RegularCurveManifold.inner_def, RegularCurveManifold.inner_def, hcast v, hcast w]
    have hx_coe : ((Φ x).toCurve : CurveAmbient d n) = c • (x.toCurve : CurveAmbient d n) := by
      rw [scaleDiffeomorph_apply]
      simp [scaleRegularCurve]
    rw [hx_coe]
    exact sobolevForm_smul m hc _ _ _

private theorem scaleRiemannianIsometry_apply {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ)
    (c : ℝ) (hc : 0 < c) (x : RegularCurveManifold hd hn m) :
    scaleRiemannianIsometry hd hn m c hc x =
      RegularCurveManifold.ofCurve hd hn m (scaleRegularCurve c hc.ne' x.toCurve) := by
  rfl

/-- Unbounded Riemannian volume of geodesic balls: for $d \ge 2$, $n \ge 3$, and $m \ge 2$,
$V_{g^m}(p_0, r) \to \infty$ as $r \to \infty$. -/
theorem tendsto_geodesicBallVolume_regularCurveManifold_atTop {d n m : ℕ}
    (hd : 2 ≤ d) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (p₀ : RegularCurveManifold hd hn m) :
    Filter.Tendsto
      (fun r : ℝ ↦ ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient d n) p₀ r)
      Filter.atTop Filter.atTop := by
  have hp₀_comp : TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, CurveAmbient d n)
      (RegularCurveManifold hd hn m) p₀ :=
    (isGeodesicallyComplete_regularCurveManifold_iff hd hn m).mpr hm p₀
  let L : RegularCurveManifold hd hn m → ℝ := fun p ↦ curveLength (p.toCurve : CurveAmbient d n)
  have hL_cont : Continuous L := by
    have hamb : Continuous (curveLength (d := d) (n := n)) := by
      have hfn : curveLength (d := d) (n := n) =
          fun v ↦ ∑ i ∈ Finset.univ, ‖curveEdgeCLM d n i v‖ := by
        ext v
        simp [curveLength_apply]
      rw [hfn]
      refine Finset.univ.induction_on (by simpa using continuous_const) fun i s hi ih ↦ ?_
      simp_rw [Finset.sum_insert hi]
      exact (curveEdgeCLM d n i).continuous.norm.add ih
    exact hamb.comp (DiscreteRegularCurves.isOpenEmbedding_coe.continuous.comp
      (RegularCurveManifold.contMDiff_toCurve (k := 0)).continuous)
  let L₀ : ℝ := L p₀
  have hL₀_pos : 0 < L₀ := curveLength_pos (by omega) p₀.toCurve
  have hnhds : L ⁻¹' Ioo (L₀ / 2) (2 * L₀) ∈ 𝓝 p₀ :=
    hL_cont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ε, hε, hball_L⟩ := Metric.mem_nhds_iff.mp hnhds
  let Φ : ℕ → TauCeti.RiemannianIsometry 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n)
      (RegularCurveManifold hd hn m) (RegularCurveManifold hd hn m) :=
    fun k ↦ scaleRiemannianIsometry hd hn m ((4 : ℝ) ^ k) (by positivity)
  have hΦ_toCurve : ∀ (k : ℕ) (p : RegularCurveManifold hd hn m),
      ((Φ k p).toCurve : CurveAmbient d n) = (4 : ℝ) ^ k • (p.toCurve : CurveAmbient d n) :=
    fun k p ↦ by simp [Φ, scaleRiemannianIsometry_apply, scaleRegularCurve]
  have hΦ_zero : Φ 0 p₀ = p₀ := by
    apply RegularCurveManifold.ext
    apply DiscreteRegularCurves.ext
    simp [hΦ_toCurve]
  have hΦ_succ : ∀ k : ℕ, Φ (k + 1) p₀ = Φ k (Φ 1 p₀) := fun k ↦ by
    apply RegularCurveManifold.ext
    apply DiscreteRegularCurves.ext
    rw [hΦ_toCurve, hΦ_toCurve, hΦ_toCurve, smul_smul, pow_succ, pow_one]
  let C : ℝ := dist (Φ 1 p₀) p₀
  have hC_nonneg : 0 ≤ C := dist_nonneg
  have hdist_k : ∀ k : ℕ, dist (Φ k p₀) p₀ ≤ (k : ℝ) * C := by
    intro k
    induction k with
    | zero => simp [hΦ_zero]
    | succ k ih =>
      rw [hΦ_succ k]
      calc dist (Φ k (Φ 1 p₀)) p₀
          ≤ dist (Φ k (Φ 1 p₀)) (Φ k p₀) + dist (Φ k p₀) p₀ := dist_triangle _ _ _
        _ = C + dist (Φ k p₀) p₀ := by rw [(IsometryClass.isometry (Φ k)).dist_eq]
        _ ≤ C + (k : ℝ) * C := add_le_add_right ih C
        _ = ((k + 1 : ℕ) : ℝ) * C := by push_cast; ring
  let U : ℕ → Set (RegularCurveManifold hd hn m) := fun k ↦ Metric.ball (Φ k p₀) ε
  have hU_img : ∀ k : ℕ, U k = (Φ k).symm ⁻¹' Metric.ball p₀ ε := fun k ↦ by
    ext q
    simp only [U, mem_preimage, Metric.mem_ball]
    rw [← (IsometryClass.isometry (Φ k).symm).dist_eq, (Φ k).symm_apply_apply]
  have hU_L : ∀ (k : ℕ) {q : RegularCurveManifold hd hn m}, q ∈ U k →
      (4 : ℝ) ^ k * (L₀ / 2) < L q ∧ L q < (4 : ℝ) ^ k * (2 * L₀) := by
    intro k q hq
    rw [hU_img k, mem_preimage] at hq
    have hp := hball_L hq
    have hq_eq : Φ k ((Φ k).symm q) = q := (Φ k).apply_symm_apply q
    have hLq : L q = (4 : ℝ) ^ k * L ((Φ k).symm q) := by
      conv_lhs => rw [← hq_eq]
      dsimp only [L]
      rw [hΦ_toCurve, curveLength_smul_of_nonneg (by positivity)]
    rw [hLq]
    exact ⟨mul_lt_mul_of_pos_left hp.1 (by positivity),
      mul_lt_mul_of_pos_left hp.2 (by positivity)⟩
  have hdisj : Pairwise fun j k : ℕ ↦ Disjoint (U j) (U k) := by
    have hlt_disj : ∀ {j k : ℕ}, j < k → Disjoint (U j) (U k) := fun {j k} hjk ↦ by
      rw [Set.disjoint_left]
      intro q hqj hqk
      have hj := (hU_L j hqj).2
      have hk := (hU_L k hqk).1
      have hpow : (4 : ℝ) ^ (j + 1) ≤ (4 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) hjk
      have hmid : (4 : ℝ) ^ j * (2 * L₀) ≤ (4 : ℝ) ^ k * (L₀ / 2) := by
        calc (4 : ℝ) ^ j * (2 * L₀)
            = (4 : ℝ) ^ (j + 1) * (L₀ / 2) := by rw [pow_succ]; ring
          _ ≤ (4 : ℝ) ^ k * (L₀ / 2) := mul_le_mul_of_nonneg_right hpow (by positivity)
      linarith
    intro j k hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_disj h
    · exact (hlt_disj h).symm
  let μ := TauCeti.riemannianVolume 𝓘(ℝ, CurveAmbient d n) (RegularCurveManifold hd hn m)
  have hU_vol : ∀ k : ℕ, μ (U k) = μ (Metric.ball p₀ ε) := fun k ↦ by
    rw [hU_img k]
    exact ((Φ k).symm.measurePreserving_riemannianVolume).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
  let δ : ℝ := ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient d n) p₀ ε
  have hδ_pos : 0 < δ :=
    ProbabilityTheory.geodesicBallVolume_pos_of_isGeodesicallyCompleteAt hp₀_comp hε
  have hmono :=
    ProbabilityTheory.geodesicBallVolume_mono_of_isGeodesicallyCompleteAt hp₀_comp p₀
  have hN_bound : ∀ N : ℕ,
      (N : ℝ) * δ ≤
        ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient d n) p₀ ((N : ℝ) * C + ε) := by
    intro N
    let R_N : ℝ := (N : ℝ) * C + ε
    have hsub_N : (⋃ k ∈ Finset.range N, U k) ⊆ Metric.ball p₀ R_N := by
      intro q hq
      simp only [mem_iUnion, Finset.mem_range] at hq
      rcases hq with ⟨k, hkN, hqk⟩
      rw [Metric.mem_ball] at hqk ⊢
      have hk_le : (k : ℝ) * C ≤ (N : ℝ) * C :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN.le) hC_nonneg
      calc dist q p₀
          ≤ dist q (Φ k p₀) + dist (Φ k p₀) p₀ := dist_triangle _ _ _
        _ < ε + (k : ℝ) * C := add_lt_add_of_lt_of_le hqk (hdist_k k)
        _ ≤ R_N := by dsimp [R_N]; linarith
    have hmeas_union : μ (⋃ k ∈ Finset.range N, U k) = (N : ℝ≥0∞) * μ (Metric.ball p₀ ε) := by
      rw [measure_biUnion_finset (hdisj.set_pairwise _) fun _ _ ↦ Metric.isOpen_ball.measurableSet]
      simp_rw [hU_vol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hle_μ : (N : ℝ≥0∞) * μ (Metric.ball p₀ ε) ≤ μ (Metric.ball p₀ R_N) := by
      rw [← hmeas_union]
      exact measure_mono hsub_N
    have hfin_RN : μ (Metric.ball p₀ R_N) ≠ ⊤ :=
      (ProbabilityTheory.riemannianVolume_ball_lt_top_of_isGeodesicallyCompleteAt
        hp₀_comp p₀ R_N).ne
    have hfin_ε : μ (Metric.ball p₀ ε) ≠ ⊤ :=
      (ProbabilityTheory.riemannianVolume_ball_lt_top_of_isGeodesicallyCompleteAt
        hp₀_comp p₀ ε).ne
    have htoReal := ENNReal.toReal_mono hfin_RN hle_μ
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ← ProbabilityTheory.geodesicBallVolume_eq_toReal_riemannianVolume,
      ← ProbabilityTheory.geodesicBallVolume_eq_toReal_riemannianVolume] at htoReal
    exact htoReal
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (b / δ)
  refine ⟨(N : ℝ) * C + ε, fun r hr ↦ ?_⟩
  have hbN : b ≤ (N : ℝ) * δ := le_of_lt ((div_lt_iff₀ hδ_pos).mp hN)
  exact hbN.trans ((hN_bound N).trans (hmono hr))

/-- Divergence of the linear-logarithmic comparison integral
$\int_a^R \frac{r}{D_1 r + d n \log(2r) + \log D_0}\,\mathrm{d}r \to \infty$ as $R \to \infty$
whenever $a \ge 1$, $D_0 > 0$, $D_1 > 0$, and the denominator is positive on $[a, \infty)$. -/
theorem tendsto_integral_div_linear_add_log {d n : ℕ} {D₀ D₁ a : ℝ}
    (_hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (ha : 1 ≤ a)
    (hden_pos : ∀ r ≥ a, 0 < D₁ * r + (d * n : ℝ) * Real.log (2 * r) + Real.log D₀) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ r in a..R,
        r / (D₁ * r + (d * n : ℝ) * Real.log (2 * r) + Real.log D₀))
      Filter.atTop Filter.atTop := by
  let φ : ℝ → ℝ := fun r ↦ D₁ * r + (d * n : ℝ) * Real.log (2 * r) + Real.log D₀
  let M : ℝ := D₁ + 2 * (d * n : ℝ) + |Real.log D₀|
  have hdn_nonneg : 0 ≤ (d * n : ℝ) := by positivity
  have hM_pos : 0 < M := by positivity
  have hφ_le : ∀ r ≥ a, φ r ≤ M * r := fun r hr ↦ by
    have hr1 : 1 ≤ r := ha.trans hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hlog2r : Real.log (2 * r) ≤ 2 * r :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlogD₀ : Real.log D₀ ≤ |Real.log D₀| * r :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hr1)
    have hmul_log : (d * n : ℝ) * Real.log (2 * r) ≤ (d * n : ℝ) * (2 * r) :=
      mul_le_mul_of_nonneg_left hlog2r hdn_nonneg
    dsimp only [φ, M]
    linarith
  have hlower : ∀ R ≥ a, (R - a) * M⁻¹ ≤ ∫ r in a..R, r / φ r := fun R haR ↦ by
    have hφ_cont : ContinuousOn φ (uIcc a R) := by
      rw [uIcc_of_le haR]
      refine ((continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.mul ?_)).add continuousOn_const
      exact Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id)
        fun r hr ↦ (by linarith [ha.trans hr.1] : 2 * r ≠ 0)
    have hquot_cont : ContinuousOn (fun r : ℝ ↦ r / φ r) (uIcc a R) := by
      refine continuousOn_id.div hφ_cont fun r hr ↦ ?_
      rw [uIcc_of_le haR] at hr
      exact (hden_pos r hr.1).ne'
    have hmono_int : ∫ _r in a..R, M⁻¹ ≤ ∫ r in a..R, r / φ r := by
      refine intervalIntegral.integral_mono_on haR intervalIntegrable_const
        hquot_cont.intervalIntegrable fun r hr ↦ ?_
      have hr_pos : 0 < r := zero_lt_one.trans_le (ha.trans hr.1)
      rw [show M⁻¹ = r / (M * r) by field_simp]
      exact div_le_div_of_nonneg_left hr_pos.le (hden_pos r hr.1) (hφ_le r hr.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono_int
  have htend_lin : Filter.Tendsto (fun R : ℝ ↦ (R - a) * M⁻¹) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun R : ℝ ↦ R - a) Filter.atTop Filter.atTop := by
      simpa [sub_eq_add_neg] using
        Filter.tendsto_atTop_add_const_right Filter.atTop (-a) Filter.tendsto_id
    exact h1.atTop_mul_const (inv_pos.mpr hM_pos)
  exact Filter.tendsto_atTop_mono' Filter.atTop ((Filter.eventually_ge_atTop a).mono hlower)
    htend_lin

/-- Divergence of the unclamped Grigor'yan geodesic ball volume integral on
`RegularCurveManifold hd hn m` for $d \ge 2$, $n \ge 3$, and $m \ge 2$. -/
theorem tendsto_integral_div_log_geodesicBallVolume_regularCurveManifold {d n m : ℕ}
    (hd : 2 ≤ d) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (p₀ : RegularCurveManifold hd hn m) :
    ∃ a > 0, Filter.Tendsto
      (fun R : ℝ ↦ ∫ r in a..R,
        r / Real.log (ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient d n) p₀ r))
      Filter.atTop Filter.atTop := by
  let V : ℝ → ℝ := ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient d n) p₀
  have hp₀_comp : TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, CurveAmbient d n)
      (RegularCurveManifold hd hn m) p₀ :=
    (isGeodesicallyComplete_regularCurveManifold_iff hd hn m).mpr hm p₀
  have hV_mono : Monotone V :=
    ProbabilityTheory.geodesicBallVolume_mono_of_isGeodesicallyCompleteAt hp₀_comp p₀
  obtain ⟨D₀, hD₀, D₁, hD₁, hV_le⟩ :=
    geodesicBallVolume_regularCurveManifold_le_pow_mul_exp hd hn hm p₀
  have htend_V := tendsto_geodesicBallVolume_regularCurveManifold_atTop hd hn hm p₀
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (htend_V.eventually_gt_atTop 1)
  let a : ℝ := max 1 R₁
  have ha1 : 1 ≤ a := le_max_left 1 R₁
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have hV_gt_one : ∀ r ≥ a, 1 < V r := fun r hr ↦ hR₁ r ((le_max_right 1 R₁).trans hr)
  let φ : ℝ → ℝ := fun r ↦ D₁ * r + (d * n : ℝ) * Real.log (2 * r) + Real.log D₀
  have hlogV_le_φ : ∀ r ≥ a, Real.log (V r) ≤ φ r := fun r hr ↦ by
    have hr_pos : 0 < r := ha_pos.trans_le hr
    have hV_pos : 0 < V r := zero_lt_one.trans (hV_gt_one r hr)
    have h1 : Real.log (V r) ≤ Real.log ((2 * r) ^ (d * n) * D₀ * Real.exp (D₁ * r)) :=
      Real.log_le_log hV_pos (hV_le r hr_pos)
    have h2 : Real.log ((2 * r) ^ (d * n) * D₀ * Real.exp (D₁ * r)) = φ r := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) hD₀.ne', Real.log_pow, Real.log_exp, Nat.cast_mul]
      dsimp only [φ]
      ring
    exact h1.trans_eq h2
  have hφ_pos : ∀ r ≥ a, 0 < φ r := fun r hr ↦
    (Real.log_pos (hV_gt_one r hr)).trans_le (hlogV_le_φ r hr)
  refine ⟨a, ha_pos, ?_⟩
  have htend_φ := tendsto_integral_div_linear_add_log hD₀ hD₁ ha1 hφ_pos
  let d_fn : ℝ → ℝ := fun r ↦ Real.log (V (max r a))
  have hd_mono : Monotone d_fn := fun r₁ r₂ hr ↦ by
    have hm1 : 0 < V (max r₁ a) := zero_lt_one.trans (hV_gt_one _ (le_max_right r₁ a))
    exact Real.log_le_log hm1 (hV_mono (max_le_max_right a hr))
  have hVa_log_pos : 0 < Real.log (V a) := Real.log_pos (hV_gt_one a le_rfl)
  have hcomp : ∀ R ≥ a, ∫ r in a..R, r / φ r ≤ ∫ r in a..R, r / Real.log (V r) := fun R haR ↦ by
    have hφ_cont : ContinuousOn (fun r : ℝ ↦ r / φ r) (uIcc a R) := by
      rw [uIcc_of_le haR]
      have hcφ : ContinuousOn φ (Icc a R) :=
        (((continuousOn_const.mul continuousOn_id).add
          (continuousOn_const.mul
            (Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id)
              fun r hr ↦ (by linarith [ha_pos.trans_le hr.1] : 2 * r ≠ 0)))).add
          continuousOn_const)
      exact continuousOn_id.div hcφ fun r hr ↦ (hφ_pos r hr.1).ne'
    have hint_V : IntervalIntegrable (fun r : ℝ ↦ r / Real.log (V r)) volume a R := by
      have hmeas : Measurable (fun r : ℝ ↦ r / d_fn r) := measurable_id.div hd_mono.measurable
      have : Fact (volume (Ioc a R) < ⊤) := ⟨measure_Ioc_lt_top⟩
      have hon : IntegrableOn (fun r : ℝ ↦ r / d_fn r) (Ioc a R) volume := by
        refine Integrable.of_bound hmeas.aestronglyMeasurable.restrict
          (R / Real.log (V a)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr_pos : 0 < r := ha_pos.trans hr.1
        have hd_ge : Real.log (V a) ≤ d_fn r := by
          dsimp only [d_fn]
          rw [max_eq_left hr.1.le]
          exact Real.log_le_log (zero_lt_one.trans (hV_gt_one a le_rfl)) (hV_mono hr.1.le)
        have hd_pos : 0 < d_fn r := hVa_log_pos.trans_le hd_ge
        rw [Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hd_pos)]
        exact (div_le_div_of_nonneg_left hr_pos.le hVa_log_pos hd_ge).trans
          (div_le_div_of_nonneg_right hr.2 hVa_log_pos.le)
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le haR).mpr
        (hon.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc)
      dsimp only [d_fn]
      rw [max_eq_left hr.1.le]
    refine intervalIntegral.integral_mono_on haR hφ_cont.intervalIntegrable hint_V fun r hr ↦ ?_
    have hr_pos : 0 < r := ha_pos.trans_le hr.1
    exact div_le_div_of_nonneg_left hr_pos.le (Real.log_pos (hV_gt_one r hr.1))
      (hlogV_le_φ r hr.1)
  exact Filter.tendsto_atTop_mono' Filter.atTop ((Filter.eventually_ge_atTop a).mono hcomp)
    htend_φ

/-- Stochastic completeness of the space of discrete regular curves $(\mathbb{R}_*^{d \times n},
g^m)$ for all $d \ge 2$, $n \ge 3$, and $m \ge 2$. -/
theorem isStochasticallyComplete_regularCurveManifold {d n m : ℕ}
    (hd : 2 ≤ d) (hn : 3 ≤ n) (hm : 2 ≤ m) :
    ProbabilityTheory.IsStochasticallyComplete 𝓘(ℝ, CurveAmbient d n)
      (RegularCurveManifold hd hn m) := by
  have hcomplete := (isGeodesicallyComplete_regularCurveManifold_iff hd hn m).mpr hm
  let p₀ : RegularCurveManifold hd hn m :=
    RegularCurveManifold.ofCurve hd hn m (regularPolygon hd hn)
  obtain ⟨a, ha, htend⟩ :=
    tendsto_integral_div_log_geodesicBallVolume_regularCurveManifold hd hn hm p₀
  exact grigoryan_stochastic_completeness hcomplete ha htend

/-- Joint completeness and volume-growth witness centered at `regularPolygon hd hn` for general
$d \ge 2$, $n \ge 3$, and $m \ge 2$. -/
theorem regularPolygon_completeness_witness {d n m : ℕ}
    (hd : 2 ≤ d) (hn : 3 ≤ n) (hm : 2 ≤ m) :
    let p₀ := RegularCurveManifold.ofCurve hd hn m (regularPolygon hd hn)
    (∀ p : RegularCurveManifold hd hn m,
      TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, CurveAmbient d n)
        (RegularCurveManifold hd hn m) p) ∧
    (∃ D₀ > 0, ∃ D₁ > 0, ∀ r > 0,
      ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient d n) p₀ r ≤
        (2 * r) ^ (d * n) * D₀ * Real.exp (D₁ * r)) ∧
    Filter.Tendsto
      (fun r : ℝ ↦ ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient d n) p₀ r)
      Filter.atTop Filter.atTop ∧
    (∃ a > 0, Filter.Tendsto
      (fun R : ℝ ↦ ∫ r in a..R,
        r / Real.log (ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient d n) p₀ r))
      Filter.atTop Filter.atTop) ∧
    ProbabilityTheory.IsStochasticallyComplete 𝓘(ℝ, CurveAmbient d n)
      (RegularCurveManifold hd hn m) :=
  ⟨(isGeodesicallyComplete_regularCurveManifold_iff hd hn m).mpr hm,
    geodesicBallVolume_regularCurveManifold_le_pow_mul_exp hd hn hm _,
    tendsto_geodesicBallVolume_regularCurveManifold_atTop hd hn hm _,
    tendsto_integral_div_log_geodesicBallVolume_regularCurveManifold hd hn hm _,
    isStochasticallyComplete_regularCurveManifold hd hn hm⟩

/-- Concrete intended-domain non-vacuity witness at $(d, n, m) = (2, 3, 2)$ centered at the
planar equilateral triangle `regularPolygon`, simultaneously certifying geodesic completeness,
polynomial-exponential ball volume control, infinite total volume, divergence of Grigor'yan's
integral, existence of a global Riemannian Brownian motion, and almost sure non-explosion. -/
theorem regularPolygon_stochasticCompleteness_witness :
    let p₀ := RegularCurveManifold.ofCurve (le_rfl : 2 ≤ 2) (le_rfl : 3 ≤ 3) 2
      (regularPolygon (le_rfl : 2 ≤ 2) (le_rfl : 3 ≤ 3))
    (∀ p : RegularCurveManifold (le_rfl : 2 ≤ 2) (le_rfl : 3 ≤ 3) 2,
      TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, CurveAmbient 2 3)
        (RegularCurveManifold (le_rfl : 2 ≤ 2) (le_rfl : 3 ≤ 3) 2) p) ∧
    (∃ D₀ > 0, ∃ D₁ > 0, ∀ r > 0,
      ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient 2 3) p₀ r ≤
        (2 * r) ^ 6 * D₀ * Real.exp (D₁ * r)) ∧
    Filter.Tendsto
      (fun r : ℝ ↦ ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient 2 3) p₀ r)
      Filter.atTop Filter.atTop ∧
    (∃ a > 0, Filter.Tendsto
      (fun R : ℝ ↦ ∫ r in a..R,
        r / Real.log (ProbabilityTheory.geodesicBallVolume 𝓘(ℝ, CurveAmbient 2 3) p₀ r))
      Filter.atTop Filter.atTop) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ)
      (B : ℝ≥0 → Ω → RegularCurveManifold (le_rfl : 2 ≤ 2) (le_rfl : 3 ≤ 3) 2),
      ProbabilityTheory.IsRiemannianBrownianMotion 𝓘(ℝ, CurveAmbient 2 3) p₀ ℱ B P) ∧
    (∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (X : ℝ≥0 → Ω → OnePoint (RegularCurveManifold (le_rfl : 2 ≤ 2) (le_rfl : 3 ≤ 3) 2)),
      ProbabilityTheory.IsExplodingRiemannianBrownianMotion 𝓘(ℝ, CurveAmbient 2 3) p₀ ℱ X P →
      ∀ᵐ s ∂P, ProbabilityTheory.explosionTime X s = ⊤) := by
  let p₀ := RegularCurveManifold.ofCurve (le_rfl : 2 ≤ 2) (le_rfl : 3 ≤ 3) 2
    (regularPolygon (le_rfl : 2 ≤ 2) (le_rfl : 3 ≤ 3))
  obtain ⟨hgeo, hvol, htendV, hint, hsc⟩ :=
    regularPolygon_completeness_witness (le_rfl : 2 ≤ 2) (le_rfl : 3 ≤ 3) (le_rfl : 2 ≤ 2)
  have hsc_p₀ := (ProbabilityTheory.isStochasticallyComplete_iff.mp hsc) p₀
  exact ⟨hgeo, hvol, htendV, hint, hsc_p₀.1, hsc_p₀.2⟩

end

end Papers.arxiv_2510_24593
