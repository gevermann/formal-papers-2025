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

public import PaperLib.Analysis.SpecialFunctions.LegendrePoly
public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance

/-!
# Definitions and Canonical Metric Asymptotics for Critical Spherical Gaussian Fields

Formalizes the unit 2-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$, its geodesic distance
$d_{\mathbb{S}^2}(x, y) = \arccos\langle x, y\rangle$ and $\mathrm{SO}(3)$-invariance, the
critical modulus $\rho(t) = t\sqrt{|\ln t|}$, the LIL normalization $\phi(r)$, the small-ball
rate $\psi(r, \varepsilon)$, the local radial supremum $M_r(x)$, isotropic centered Gaussian
spherical random fields with angular power spectrum $\{C_\ell\}_{\ell \ge 0}$, Assumption 2.2
(critical $\ell^{-4}$ spectrum decay and strong local nondeterminism), and the two-sided
equivalence $d_T^2(x, y) \asymp \rho^2(d_{\mathbb{S}^2}(x, y))$ for small geodesic distances.

## Main declarations

* `Papers.arxiv_2508_08562.Sphere2`, `Papers.arxiv_2508_08562.geodesicDist`,
  `Papers.arxiv_2508_08562.geodesicBall`, `Papers.arxiv_2508_08562.closedGeodesicBall`:
  unit 2-sphere, geodesic metric, $\mathrm{SO}(3)$-invariance, chordal bounds, and geodesic balls.
* `Papers.arxiv_2508_08562.rho`, `Papers.arxiv_2508_08562.phi`,
  `Papers.arxiv_2508_08562.psi`, `Papers.arxiv_2508_08562.ballSup`: critical modulus,
  Chung LIL normalization, small-ball rate, and local supremum functional $M_r(x)$.
* `Papers.arxiv_2508_08562.canonicalMetric`,
  `Papers.arxiv_2508_08562.IsotropicSphericalGaussianField`,
  `Papers.arxiv_2508_08562.exists_isotropicSphericalGaussianField`: canonical $L^2$ metric,
  isotropic Gaussian spherical random fields, $\mathrm{SO}(3)$-invariance of finite-dimensional
  laws, Legendre series expansion of $d_T^2(x, y)$, and non-vacuity witness.
* `Papers.arxiv_2508_08562.HasCriticalPowerSpectrum`,
  `Papers.arxiv_2508_08562.HasCriticalStrongLocalNondeterminism`,
  `Papers.arxiv_2508_08562.CriticalSphericalFieldAssumption`,
  `Papers.arxiv_2508_08562.canonicalMetric_equiv_rho`: Assumption 2.2 and two-sided critical
  canonical metric bounds.

## Source correspondence

* `Final_Paper.tex` (Section 2, lines 134–291):
  - Equation `\label{eqn.canonical.metric}`: `canonicalMetric`.
  - Section 2.2 (`\label{field}`, lines 163–214): `Sphere2`, `geodesicDist`,
    `IsotropicSphericalGaussianField`, `IsotropicSphericalGaussianField.so3_invariant_law`,
    `IsotropicSphericalGaussianField.canonicalMetric_sq_eq`.
  - Assumption 2.2: `HasCriticalPowerSpectrum`,
    `HasCriticalStrongLocalNondeterminism`, `CriticalSphericalFieldAssumption`, `rho`.
  - Line 238 (`\cite[Lemma 4]{MXL}`): `canonicalMetric_equiv_rho`.
  - Notation 2.3 & Equation `\label{eqn.psi}`:
    `geodesicBall`, `closedGeodesicBall`, `ballSup`, `phi`, `psi`.

## Formalization notes

None. -/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-! ### 1. Unit 2-Sphere and Geodesic Geometry -/

/-- The unit 2-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
abbrev Sphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Action of $\mathrm{SO}(3)$ on $\mathbb{S}^2$ by linear isometries. -/
scoped instance instSMulSpecialOrthogonalGroupSphere2 :
    SMul (Matrix.specialOrthogonalGroup (Fin 3) ℝ) Sphere2 where
  smul g x := Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ • x

private lemma smul_so3_coe (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Sphere2) :
    ((g • x : Sphere2) : EuclideanSpace ℝ (Fin 3)) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ x.1 := by
  change ((Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ • x : Sphere2) :
      EuclideanSpace ℝ (Fin 3)) = _
  simp
/-- Geodesic distance $d_{\mathbb{S}^2}(x, y) = \arccos\langle x, y\rangle$ on $\mathbb{S}^2$. -/
@[expose] def geodesicDist (x y : Sphere2) : ℝ := Real.arccos (@inner ℝ _ _ x.1 y.1)
/-- Definitional unfolding of `geodesicDist`. -/
theorem geodesicDist_def (x y : Sphere2) :
    geodesicDist x y = Real.arccos (@inner ℝ _ _ x.1 y.1) := rfl

private lemma geodesicDist_eq_sphericalDist (x y : Sphere2) :
    geodesicDist x y = Metric.sphericalDist x y := by
  rw [geodesicDist_def, Metric.sphericalDist_def]
/-- Geodesic distance on $\mathbb{S}^2$ is nonnegative. -/
theorem geodesicDist_nonneg (x y : Sphere2) : 0 ≤ geodesicDist x y :=
  geodesicDist_eq_sphericalDist x y ▸ Metric.sphericalDist_nonneg x y
/-- Geodesic distance on $\mathbb{S}^2$ is bounded above by $\pi$. -/
theorem geodesicDist_le_pi (x y : Sphere2) : geodesicDist x y ≤ Real.pi :=
  geodesicDist_eq_sphericalDist x y ▸ Metric.sphericalDist_le_pi x y
/-- Geodesic distance from a point to itself is zero. -/
@[simp] theorem geodesicDist_self (x : Sphere2) : geodesicDist x x = 0 :=
  geodesicDist_eq_sphericalDist x x ▸ Metric.sphericalDist_self x
/-- Geodesic distance on $\mathbb{S}^2$ is symmetric. -/
theorem geodesicDist_comm (x y : Sphere2) : geodesicDist x y = geodesicDist y x := by
  simp only [geodesicDist_eq_sphericalDist]; exact Metric.sphericalDist_comm x y
/-- Two points on $\mathbb{S}^2$ have zero geodesic distance if and only if they are equal. -/
@[simp] theorem geodesicDist_eq_zero {x y : Sphere2} : geodesicDist x y = 0 ↔ x = y :=
  geodesicDist_eq_sphericalDist x y ▸ Metric.sphericalDist_eq_zero_iff x y
/-- Cosine of the geodesic distance equals the Euclidean inner product $\langle x, y\rangle$. -/
@[simp] theorem cos_geodesicDist (x y : Sphere2) :
    Real.cos (geodesicDist x y) = @inner ℝ _ _ x.1 y.1 :=
  geodesicDist_eq_sphericalDist x y ▸ Metric.cos_sphericalDist x y
/-- Triangle inequality for the geodesic distance on $\mathbb{S}^2$. -/
theorem geodesicDist_triangle (x y z : Sphere2) :
    geodesicDist x z ≤ geodesicDist x y + geodesicDist y z := by
  simp only [geodesicDist_eq_sphericalDist]; exact Metric.sphericalDist_triangle x y z
/-- Invariance of geodesic distance under the action of $\mathrm{SO}(3)$. -/
theorem geodesicDist_so3 (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : Sphere2) :
    geodesicDist (g • x) (g • y) = geodesicDist x y := by
  simp only [geodesicDist_def, smul_so3_coe, LinearIsometryEquiv.inner_map_map]

private lemma norm_sub_sq_eq_four_sin_sq (x y : Sphere2) :
    ‖x.1 - y.1‖ ^ 2 = (2 * Real.sin (geodesicDist x y / 2)) ^ 2 := by
  have h1 := Metric.dist_sq_unitSphere_eq x y
  rw [Subtype.dist_eq, dist_eq_norm, ← cos_geodesicDist,
    show geodesicDist x y = 2 * (geodesicDist x y / 2) by ring, Real.cos_two_mul] at h1
  linarith [Real.cos_sq_add_sin_sq (geodesicDist x y / 2)]

/-- Chordal distance on $\mathbb{S}^2$ is bounded above by geodesic distance. -/
theorem norm_sub_le_geodesicDist (x y : Sphere2) : ‖x.1 - y.1‖ ≤ geodesicDist x y := by
  have hd0 := geodesicDist_nonneg x y
  have hsin_le : 2 * Real.sin (geodesicDist x y / 2) ≤ geodesicDist x y := by
    linarith [Real.sin_le (by linarith : 0 ≤ geodesicDist x y / 2)]
  have hsq : ‖x.1 - y.1‖ ^ 2 ≤ geodesicDist x y ^ 2 := by
    rw [norm_sub_sq_eq_four_sin_sq]; nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      ((div_le_self hd0 one_le_two).trans (geodesicDist_le_pi x y))]
  nlinarith [norm_nonneg (x.1 - y.1)]

/-- Chordal distance on $\mathbb{S}^2$ bounds geodesic distance from above. -/
theorem two_div_pi_mul_geodesicDist_le_norm_sub (x y : Sphere2) :
    (2 / Real.pi) * geodesicDist x y ≤ ‖x.1 - y.1‖ := by
  have hd0 := geodesicDist_nonneg x y
  have hjordan : (2 / Real.pi) * geodesicDist x y ≤ 2 * Real.sin (geodesicDist x y / 2) := by
    linarith [Real.mul_le_sin (by linarith : 0 ≤ geodesicDist x y / 2)
      (div_le_div_of_nonneg_right (geodesicDist_le_pi x y) zero_le_two)]
  have hsq : ((2 / Real.pi) * geodesicDist x y) ^ 2 ≤ ‖x.1 - y.1‖ ^ 2 := by
    rw [norm_sub_sq_eq_four_sin_sq]
    nlinarith [show 0 ≤ (2 / Real.pi) * geodesicDist x y by positivity]
  nlinarith [norm_nonneg (x.1 - y.1), Real.pi_pos]

/-- Open geodesic ball $B_r(x) = \{y \in \mathbb{S}^2 : d_{\mathbb{S}^2}(x, y) < r\}$. -/
@[expose] def geodesicBall (x : Sphere2) (r : ℝ) : Set Sphere2 := {y | geodesicDist x y < r}
/-- Definitional unfolding of `geodesicBall`. -/
theorem geodesicBall_def (x : Sphere2) (r : ℝ) :
    geodesicBall x r = {y | geodesicDist x y < r} := rfl
/-- Membership in `geodesicBall x r`. -/
@[simp] theorem mem_geodesicBall {x y : Sphere2} {r : ℝ} :
    y ∈ geodesicBall x r ↔ geodesicDist x y < r := Iff.rfl

/-- Closed geodesic ball
$\overline{B}_r(x) = \{y \in \mathbb{S}^2 : d_{\mathbb{S}^2}(x, y) \le r\}$. -/
@[expose] def closedGeodesicBall (x : Sphere2) (r : ℝ) : Set Sphere2 :=
  {y | geodesicDist x y ≤ r}
/-- Definitional unfolding of `closedGeodesicBall`. -/
theorem closedGeodesicBall_def (x : Sphere2) (r : ℝ) :
    closedGeodesicBall x r = {y | geodesicDist x y ≤ r} := rfl
/-- Membership in `closedGeodesicBall x r`. -/
@[simp] theorem mem_closedGeodesicBall {x y : Sphere2} {r : ℝ} :
    y ∈ closedGeodesicBall x r ↔ geodesicDist x y ≤ r := Iff.rfl

private lemma continuous_geodesicDist_left (x : Sphere2) :
    Continuous (fun y : Sphere2 ↦ geodesicDist x y) := by
  rw [show (fun y : Sphere2 ↦ geodesicDist x y) = fun y ↦ Metric.sphericalDist x y from
    funext (geodesicDist_eq_sphericalDist x)]
  exact Metric.continuous_sphericalDist.comp (continuous_const.prodMk continuous_id)
/-- Every open geodesic ball on $\mathbb{S}^2$ is open. -/
theorem isOpen_geodesicBall (x : Sphere2) (r : ℝ) : IsOpen (geodesicBall x r) :=
  isOpen_lt (continuous_geodesicDist_left x) continuous_const
/-- Every closed geodesic ball on $\mathbb{S}^2$ is compact. -/
theorem isCompact_closedGeodesicBall (x : Sphere2) (r : ℝ) :
    IsCompact (closedGeodesicBall x r) := by
  have : CompactSpace Sphere2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  exact (isClosed_le (continuous_geodesicDist_left x) continuous_const).isCompact
/-- Every open geodesic ball of positive radius contains its center and is nonempty. -/
theorem nonempty_geodesicBall (x : Sphere2) {r : ℝ} (hr : 0 < r) :
    (geodesicBall x r).Nonempty := ⟨x, by simp [hr]⟩
/-- Any open geodesic ball of radius strictly greater than $\pi$ is the whole sphere. -/
theorem geodesicBall_eq_univ_of_pi_lt (x : Sphere2) {r : ℝ} (hr : Real.pi < r) :
    geodesicBall x r = Set.univ := by
  ext y; simp only [mem_geodesicBall, mem_univ, iff_true]
  exact lt_of_le_of_lt (geodesicDist_le_pi x y) hr

/-! ### 2. Rate Functions and Local Supremum -/

/-- Critical modulus $\rho(t) = t\sqrt{|\ln t|}$ for $t > 0$ and $\rho(0) = 0$. -/
@[expose] def rho (t : ℝ) : ℝ := if 0 < t then t * Real.sqrt |Real.log t| else 0
/-- Definitional unfolding of `rho`. -/
theorem rho_def (t : ℝ) : rho t = if 0 < t then t * Real.sqrt |Real.log t| else 0 := rfl
/-- Value of `rho` at zero. -/
@[simp] theorem rho_zero : rho 0 = 0 := by simp [rho]
/-- Value of `rho` at one. -/
@[simp] theorem rho_one : rho 1 = 0 := by simp [rho]
/-- Formula for `rho t` at positive arguments $t > 0$. -/
theorem rho_of_pos {t : ℝ} (ht : 0 < t) : rho t = t * Real.sqrt |Real.log t| :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h
/-- Nonnegativity of `rho`. -/
theorem rho_nonneg (t : ℝ) : 0 ≤ rho t := by
  rw [rho_def]; split_ifs with ht
  · exact mul_nonneg ht.le (Real.sqrt_nonneg _)
  · exact le_rfl

private lemma strictMonoOn_rho_sq_Ioc :
    StrictMonoOn (fun t : ℝ ↦ t ^ 2 * (-Real.log t)) (Set.Ioc 0 (Real.exp (-1))) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 * (-Real.log t)) (Set.Ioc 0 (Real.exp (-1))) :=
    (continuousOn_id.pow 2).mul
      (Real.continuousOn_log.mono fun s (hs : s ∈ Set.Ioc 0 (Real.exp (-1))) ↦ ne_of_gt hs.1).neg
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.exp (-1))) hcont fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (-Real.log s))
      (2 * t * (-Real.log t) + t ^ 2 * (-t⁻¹)) t :=
    (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).mul
      (Real.hasDerivAt_log ht.1.ne').neg
  rw [hd.deriv, show 2 * t * (-Real.log t) + t ^ 2 * (-t⁻¹) = t * (-2 * Real.log t - 1) by
    field_simp [ht.1.ne']; ring]
  have hlog : Real.log t < -1 := by
    have := Real.log_lt_log ht.1 ht.2; rwa [Real.log_exp] at this
  exact mul_pos ht.1 (by linarith)

/-- Strict monotonicity of $\rho$ on $[0, e^{-1}]$. -/
theorem strictMonoOn_rho : StrictMonoOn rho (Set.Icc 0 (Real.exp (-1))) := by
  have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); intro s hs t ht hst
  have ht_pos : 0 < t := lt_of_le_of_lt hs.1 hst; have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 hexp1
  have hrho_t : 0 < rho t := by
    rw [rho_of_pos ht_pos]
    exact mul_pos ht_pos (Real.sqrt_pos.mpr (abs_pos.mpr (Real.log_neg ht_pos ht_lt1).ne))
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simpa using hrho_t
  · have hsq : ∀ u : ℝ, 0 < u → u < 1 → rho u ^ 2 = u ^ 2 * (-Real.log u) := fun u hu0 hu1 ↦ by
      rw [rho_of_pos hu0, mul_pow, Real.sq_sqrt (abs_nonneg _),
        abs_of_neg (Real.log_neg hu0 hu1)]
    have hsq_lt : rho s ^ 2 < rho t ^ 2 := by
      rw [hsq s hs_pos (lt_trans hst ht_lt1), hsq t ht_pos ht_lt1]
      exact strictMonoOn_rho_sq_Ioc ⟨hs_pos, hs.2⟩ ⟨ht_pos, ht.2⟩ hst
    nlinarith [rho_nonneg s]

/-- Chung's LIL normalization $\phi(r) = \sqrt{\frac{\ln|\ln r|}{r^2 |\ln r|}}$. -/
@[expose] def phi (r : ℝ) : ℝ := Real.sqrt (Real.log |Real.log r| / (r ^ 2 * |Real.log r|))
/-- Definitional unfolding of `phi`. -/
theorem phi_def (r : ℝ) :
    phi r = Real.sqrt (Real.log |Real.log r| / (r ^ 2 * |Real.log r|)) := rfl

/-- Positivity of $\phi(r)$ for $0 < r < e^{-e}$. -/
theorem phi_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < Real.exp (-Real.exp 1)) : 0 < phi r := by
  have hlog_r : Real.log r < -Real.exp 1 := by
    have := Real.log_lt_log hr0 hr1; rwa [Real.log_exp] at this
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have habs_gt1 : 1 < |Real.log r| := by rw [abs_of_neg (by linarith)]; linarith
  rw [phi_def]; exact Real.sqrt_pos.mpr
    (div_pos (Real.log_pos habs_gt1) (mul_pos (sq_pos_of_pos hr0) (by linarith)))

private lemma strictMonoOn_exp_two_mul_log_div :
    StrictMonoOn (fun u : ℝ ↦ Real.exp (2 * u) * (Real.log u / u)) (Set.Ioi 1) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (2 * u) * (Real.log u / u)) (Set.Ioi 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Real.continuousOn_log.mono fun s (hs : s ∈ Set.Ioi 1) ↦
        show s ≠ 0 by linarith [mem_Ioi.mp hs]).div
        continuousOn_id fun s (hs : s ∈ Set.Ioi 1) ↦ by linarith [mem_Ioi.mp hs])
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) hcont fun u hu ↦ ?_; rw [interior_Ioi] at hu
  have hu_gt1 : 1 < u := mem_Ioi.mp hu; have hu0 : 0 < u := by linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * u) * (2 * 1)) u :=
    (Real.hasDerivAt_exp (2 * u)).comp u ((hasDerivAt_id' u).const_mul 2)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.log s / s) ((u⁻¹ * u - Real.log u * 1) / u ^ 2) u :=
    (Real.hasDerivAt_log hu0.ne').div (hasDerivAt_id' u) hu0.ne'
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s) * (Real.log s / s))
      (Real.exp (2 * u) * (2 * 1) * (Real.log u / u) +
        Real.exp (2 * u) * ((u⁻¹ * u - Real.log u * 1) / u ^ 2)) u := h1.mul h2
  rw [hd.deriv, show Real.exp (2 * u) * (2 * 1) * (Real.log u / u) +
      Real.exp (2 * u) * ((u⁻¹ * u - Real.log u * 1) / u ^ 2) =
      (Real.exp (2 * u) / u ^ 2) * ((2 * u - 1) * Real.log u + 1) by field_simp [hu0.ne']; ring]
  exact mul_pos (div_pos (Real.exp_pos _) (sq_pos_of_pos hu0))
    (by nlinarith [Real.log_pos hu_gt1])

/-- Strict antitonicity of $\phi(r)$ on $(0, e^{-e}]$. -/
theorem strictAntiOn_phi : StrictAntiOn phi (Set.Ioc 0 (Real.exp (-Real.exp 1))) := by
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one; intro r₁ hr₁ r₂ hr₂ hrlt
  have hlog1 : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁.1 hrlt
  have hlog2 : Real.log r₂ ≤ -Real.exp 1 := by
    have := Real.log_le_log hr₂.1 hr₂.2; rwa [Real.log_exp] at this
  have hsq_eq : ∀ r : ℝ, 0 < r → Real.log r < -1 →
      phi r ^ 2 = Real.exp (2 * (-Real.log r)) * (Real.log (-Real.log r) / (-Real.log r)) := by
    intro r hr0 hlr; have habs : |Real.log r| = -Real.log r := abs_of_neg (by linarith)
    have hnn : 0 ≤ Real.log |Real.log r| / (r ^ 2 * |Real.log r|) := by
      rw [habs]
      exact div_nonneg (Real.log_pos (by linarith)).le (mul_nonneg (sq_nonneg r) (by linarith))
    have hexp : Real.exp (2 * (-Real.log r)) = (r ^ 2)⁻¹ := by
      rw [show 2 * (-Real.log r) = -(2 * Real.log r) by ring, Real.exp_neg,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hr0]
    rw [phi_def, Real.sq_sqrt hnn, habs, hexp]; ring
  have hsq_lt : phi r₂ ^ 2 < phi r₁ ^ 2 := by
    rw [hsq_eq r₂ hr₂.1 (by linarith), hsq_eq r₁ hr₁.1 (by linarith)]
    exact strictMonoOn_exp_two_mul_log_div
      (show 1 < -Real.log r₂ by linarith) (show 1 < -Real.log r₁ by linarith) (by linarith)
  exact lt_of_pow_lt_pow_left₀ 2 (by rw [phi_def]; exact Real.sqrt_nonneg _) hsq_lt

/-- Small-deviation rate function
$\psi(r, \varepsilon) = \frac{r^2}{\varepsilon^2 |\ln\varepsilon|^{-1}}$. -/
@[expose] def psi (r ε : ℝ) : ℝ := r ^ 2 / (ε ^ 2 * |Real.log ε|⁻¹)
/-- Definitional unfolding of `psi`. -/
theorem psi_def (r ε : ℝ) : psi r ε = r ^ 2 / (ε ^ 2 * |Real.log ε|⁻¹) := rfl
/-- Multiplicative form $\psi(r, \varepsilon) = r^2 |\ln\varepsilon| / \varepsilon^2$. -/
theorem psi_eq_mul (r ε : ℝ) : psi r ε = r ^ 2 * |Real.log ε| / ε ^ 2 := by
  rw [psi_def, div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]; ring
/-- Right endpoint value $\psi(r, 1) = 0$. -/
@[simp] theorem psi_one_right (r : ℝ) : psi r 1 = 0 := by simp [psi]

/-- Local radial supremum $M_r(x)(\omega) = \sup_{y \in B_r(x)} |T(y, \omega) - T(x, \omega)|$. -/
@[expose] def ballSup {Ω : Type*} (T : Sphere2 → Ω → ℝ) (x : Sphere2) (r : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun y ↦ |T y ω - T x ω|) '' geodesicBall x r)
/-- Definitional unfolding of `ballSup`. -/
theorem ballSup_def {Ω : Type*} (T : Sphere2 → Ω → ℝ) (x : Sphere2) (r : ℝ) (ω : Ω) :
    ballSup T x r ω = sSup ((fun y ↦ |T y ω - T x ω|) '' geodesicBall x r) := rfl
/-- Nonnegativity of `ballSup` for any radius $r > 0$. -/
theorem ballSup_nonneg {Ω : Type*} (T : Sphere2 → Ω → ℝ) (x : Sphere2) {r : ℝ} (hr : 0 < r)
    (ω : Ω) : 0 ≤ ballSup T x r ω := by
  by_cases hbdd : BddAbove ((fun y ↦ |T y ω - T x ω|) '' geodesicBall x r)
  · exact le_csSup hbdd ⟨x, by simp [hr], by simp⟩
  · rw [ballSup_def, Real.sSup_of_not_bddAbove hbdd]

private lemma exists_unit_ortho (x : Sphere2) : ∃ e : Sphere2, @inner ℝ _ _ x.1 e.1 = 0 := by
  have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hnot_all : ¬ ∀ i : Fin 3, @inner ℝ _ _ x.1 (b i) = 0 := by
    intro hall
    have hnorm_sq : @inner ℝ _ _ x.1 x.1 = 0 := by
      have hrepr : @inner ℝ _ _ x.1 x.1 = @inner ℝ _ _ (∑ i, b.repr x.1 i • b i) x.1 := by
        rw [b.sum_repr]
      rw [hrepr, sum_inner]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_comm, hall i, mul_zero]
    rw [real_inner_self_eq_norm_sq, hx1] at hnorm_sq; norm_num at hnorm_sq
  push Not at hnot_all; obtain ⟨i, hi⟩ := hnot_all
  by_cases hcol : b i - (@inner ℝ _ _ x.1 (b i)) • x.1 = 0
  · let j : Fin 3 := i + 1
    have hij : i ≠ j := by fin_cases i <;> decide
    have hinner : @inner ℝ _ _ (b i) (b j) = 0 := b.orthonormal.2 hij
    rw [sub_eq_zero.mp hcol, real_inner_smul_left] at hinner
    exact ⟨⟨b j, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 j)⟩,
      (mul_eq_zero.mp hinner).resolve_left hi⟩
  · set v := b i - (@inner ℝ _ _ x.1 (b i)) • x.1
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr hcol
    refine ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
    · rw [real_inner_smul_right,
        show @inner ℝ _ _ x.1 v = 0 by
          simp only [v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx1]
          ring,
        mul_zero]

private lemma exists_seq_tendsto_sphere2 {x y : Sphere2} (hr : 0 < geodesicDist x y) :
    ∃ u : ℕ → Sphere2, (∀ n, geodesicDist x (u n) < geodesicDist x y) ∧
      Tendsto u atTop (𝓝 y) := by
  set θ : ℝ := geodesicDist x y; have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hcos_θ : @inner ℝ _ _ x.1 y.1 = Real.cos θ := (cos_geodesicDist x y).symm
  have hex_orth : ∃ e : Sphere2,
      @inner ℝ _ _ x.1 e.1 = 0 ∧ y.1 = Real.cos θ • x.1 + Real.sin θ • e.1 := by
    rcases eq_or_lt_of_le (geodesicDist_le_pi x y) with hpi | hlt_pi
    · have hpi' : θ = Real.pi := hpi
      obtain ⟨e, he⟩ := exists_unit_ortho x
      have hnorm : ‖x.1 + y.1‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hx1, hy1, hcos_θ, hpi', Real.cos_pi]; ring
      exact ⟨e, he, by
        rw [hpi', Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul, add_zero]
        exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))⟩
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hr hlt_pi
      set w := y.1 - Real.cos θ • x.1
      have hw_norm : ‖w‖ = Real.sin θ := by
        have hsq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
          simp only [w, norm_sub_sq_real, norm_smul, hx1, hy1, real_inner_smul_right,
            Real.norm_eq_abs, sq_abs, mul_one]
          rw [real_inner_comm, hcos_θ]; linarith [Real.cos_sq_add_sin_sq θ]
        nlinarith [norm_nonneg w]
      refine ⟨⟨(Real.sin θ)⁻¹ • w, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_pos), hw_norm,
          inv_mul_cancel₀ hsin_pos.ne']
      · rw [real_inner_smul_right,
          show @inner ℝ _ _ x.1 w = 0 by
            simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
              hx1, hcos_θ]; ring,
          mul_zero]
      · simp only [w, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, add_sub_cancel]
  obtain ⟨e, he, hy_decomp⟩ := hex_orth; have he1 : ‖e.1‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
  let γ : ℝ → Sphere2 := fun t ↦
    ⟨Real.cos t • x.1 + Real.sin t • e.1, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖Real.cos t • x.1 + Real.sin t • e.1‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hx1, he1, real_inner_smul_left,
          real_inner_smul_right, he]
        simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero]; linarith [Real.cos_sq_add_sin_sq t]
      nlinarith [norm_nonneg (Real.cos t • x.1 + Real.sin t • e.1)]⟩
  let tSeq : ℕ → ℝ := fun n ↦ θ - θ / ((n : ℝ) + 2)
  refine ⟨fun n ↦ γ (tSeq n), fun n ↦ ?_, ?_⟩
  · have hm : 2 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < θ / ((n : ℝ) + 2) := by positivity
    have hdiv_lt : θ / ((n : ℝ) + 2) < θ := div_lt_self hr (by linarith)
    have hinner : @inner ℝ _ _ x.1 (γ (tSeq n)).1 = Real.cos (tSeq n) := by
      simp only [γ, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx1, he]
      ring
    rw [geodesicDist_def, hinner,
      Real.arccos_cos (by linarith) (by linarith [geodesicDist_le_pi x y])]
    dsimp [tSeq]; linarith
  · rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto tSeq atTop (𝓝 θ) := by
      rw [show tSeq = fun n : ℕ ↦ θ - θ * (1 / (((n + 1 : ℕ) : ℝ) + 1)) by
        ext n; dsimp [tSeq]; push_cast; ring]
      simpa using
        tendsto_const_nhds.sub (tendsto_const_nhds.mul (h1.comp (tendsto_add_atTop_nat 1)))
    have hcont : Continuous (fun t : ℝ ↦ Real.cos t • x.1 + Real.sin t • e.1) :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    rw [hy_decomp]; exact (hcont.continuousAt.tendsto).comp hlim

/-- For continuous sample paths and $r > 0$, the supremum over the open geodesic ball $B_r(x)$
agrees with the supremum over the closed geodesic ball $\overline{B}_r(x)$. -/
theorem ballSup_eq_closedGeodesicBall {Ω : Type*} (T : Sphere2 → Ω → ℝ) (x : Sphere2)
    {r : ℝ} (hr : 0 < r) (ω : Ω) (hcont : Continuous (fun y : Sphere2 ↦ T y ω)) :
    ballSup T x r ω = sSup ((fun y ↦ |T y ω - T x ω|) '' closedGeodesicBall x r) := by
  have hcont_diff : Continuous (fun y : Sphere2 ↦ |T y ω - T x ω|) :=
    (hcont.sub continuous_const).abs
  have hbdd_closed : BddAbove ((fun y ↦ |T y ω - T x ω|) '' closedGeodesicBall x r) :=
    ((isCompact_closedGeodesicBall x r).image hcont_diff).bddAbove
  have hsub : geodesicBall x r ⊆ closedGeodesicBall x r :=
    fun _ hy ↦ mem_closedGeodesicBall.mpr (le_of_lt (mem_geodesicBall.mp hy))
  have hbdd_open : BddAbove ((fun y ↦ |T y ω - T x ω|) '' geodesicBall x r) :=
    hbdd_closed.mono (Set.image_mono hsub)
  refine le_antisymm
    (csSup_le_csSup hbdd_closed ⟨|T x ω - T x ω|, ⟨x, by simp [hr], rfl⟩⟩ (Set.image_mono hsub))
    (csSup_le ⟨|T x ω - T x ω|, ⟨x, by simp [hr.le], rfl⟩⟩ ?_)
  rintro _ ⟨y, hy, rfl⟩; rcases lt_or_eq_of_le (mem_closedGeodesicBall.mp hy) with hlt | heq
  · exact le_csSup hbdd_open ⟨y, mem_geodesicBall.mpr hlt, rfl⟩
  · obtain ⟨u, hu_lt, hu_lim⟩ := exists_seq_tendsto_sphere2 (lt_of_lt_of_eq hr heq.symm)
    exact le_of_tendsto' ((hcont_diff.continuousAt.tendsto).comp hu_lim) fun n ↦
      le_csSup hbdd_open ⟨u n, mem_geodesicBall.mpr (lt_of_lt_of_eq (hu_lt n) heq), rfl⟩

/-- Measurability of $M_r(x)(\omega)$ when $T$ has measurable marginals and continuous sample
paths. -/
theorem measurable_ballSup {Ω : Type*} [MeasurableSpace Ω] (T : Sphere2 → Ω → ℝ)
    (x : Sphere2) (r : ℝ) (hmeas : ∀ y : Sphere2, Measurable (T y))
    (hcont : ∀ ω : Ω, Continuous (fun y : Sphere2 ↦ T y ω)) :
    Measurable (ballSup T x r) := by
  by_cases hr : r ≤ 0
  · have hempty : geodesicBall x r = ∅ := by
      ext y; simp only [mem_geodesicBall, mem_empty_iff_false, iff_false, not_lt]
      exact hr.trans (geodesicDist_nonneg x y)
    rw [show ballSup T x r = fun _ ↦ 0 from funext fun _ ↦ by simp [ballSup_def, hempty]]
    exact measurable_const
  · push Not at hr
    have : Nonempty (geodesicBall x r) := (nonempty_geodesicBall x hr).to_subtype
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (geodesicBall x r)
    have : Nonempty D := hD_dense.nonempty.to_subtype; have : Countable D := hD_count.to_subtype
    have : CompactSpace Sphere2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    have hsupp_eq : ∀ ω : Ω, ballSup T x r ω = ⨆ d : D, |T d.1.1 ω - T x ω| := by
      intro ω
      have hcont_diff : Continuous (fun y : Sphere2 ↦ |T y ω - T x ω|) :=
        ((hcont ω).sub continuous_const).abs
      have hbdd_sphere : BddAbove (Set.range fun y : Sphere2 ↦ |T y ω - T x ω|) := by
        rw [← Set.image_univ]; exact (isCompact_univ.image hcont_diff).bddAbove
      have hbdd_D : BddAbove (Set.range fun d : D ↦ |T d.1.1 ω - T x ω|) := hbdd_sphere.mono
          (Set.range_comp_subset_range (fun d : D ↦ d.1.1) fun y : Sphere2 ↦ |T y ω - T x ω|)
      have hbdd_open : BddAbove ((fun y ↦ |T y ω - T x ω|) '' geodesicBall x r) :=
        hbdd_sphere.mono (Set.image_subset_range _ _)
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨|T x ω - T x ω|, ⟨x, by simp [hr], rfl⟩⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        have hclosed : IsClosed {z : geodesicBall x r |
            |T z.1 ω - T x ω| ≤ ⨆ d : D, |T d.1.1 ω - T x ω|} :=
          isClosed_le (hcont_diff.comp continuous_subtype_val) continuous_const
        exact (hclosed.closure_subset_iff.mpr fun z hz ↦ le_ciSup hbdd_D ⟨z, hz⟩)
          (hD_dense ⟨y, hy⟩)
      · exact ciSup_le fun d ↦ le_csSup hbdd_open ⟨d.1.1, d.1.2, rfl⟩
    rw [show ballSup T x r = fun ω ↦ ⨆ d : D, |T d.1.1 ω - T x ω| from funext hsupp_eq]
    exact Measurable.iSup fun d ↦ ((hmeas d.1.1).sub (hmeas x)).norm

/-- For $r > \pi$, the local supremum $M_r(x)$ stabilizes at radius $2\pi$. -/
theorem ballSup_eq_of_pi_lt {Ω : Type*} (T : Sphere2 → Ω → ℝ) (x : Sphere2) {r : ℝ}
    (hr : Real.pi < r) (ω : Ω) :
    ballSup T x r ω = ballSup T x (2 * Real.pi) ω := by
  rw [ballSup_def, ballSup_def, geodesicBall_eq_univ_of_pi_lt x hr,
    geodesicBall_eq_univ_of_pi_lt x (by linarith [Real.pi_pos])]

/-! ### 3. Canonical Metric and Isotropic Spherical Gaussian Random Fields -/

/-- Canonical $L^2(\mathbb{P})$ metric $d_T(x, y) = \sqrt{\mathbb{E}[(T(x) - T(y))^2]}$. -/
@[expose] def canonicalMetric {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x y : Sphere2) : ℝ := Real.sqrt (∫ ω, (T x ω - T y ω) ^ 2 ∂P)
/-- Definitional unfolding of `canonicalMetric`. -/
theorem canonicalMetric_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x y : Sphere2) :
    canonicalMetric P T x y = Real.sqrt (∫ ω, (T x ω - T y ω) ^ 2 ∂P) := rfl
/-- Squared canonical metric $d_T^2(x, y) = \mathbb{E}[(T(x) - T(y))^2]$. -/
@[simp] theorem canonicalMetric_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x y : Sphere2) :
    canonicalMetric P T x y ^ 2 = ∫ ω, (T x ω - T y ω) ^ 2 ∂P :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
/-- Nonnegativity of the canonical metric. -/
theorem canonicalMetric_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x y : Sphere2) : 0 ≤ canonicalMetric P T x y := Real.sqrt_nonneg _
/-- Symmetry of the canonical metric. -/
theorem canonicalMetric_symm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x y : Sphere2) :
    canonicalMetric P T x y = canonicalMetric P T y x := by
  simp only [canonicalMetric_def]; congr 2 with ω; ring
/-- Vanishing of the canonical metric on the diagonal. -/
@[simp] theorem canonicalMetric_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) (x : Sphere2) : canonicalMetric P T x x = 0 := by
  simp [canonicalMetric_def]

/-- Sample-continuous centered isotropic Gaussian random field on $\mathbb{S}^2$ with angular
power spectrum $\{C_\ell\}_{\ell \ge 0}$. -/
structure IsotropicSphericalGaussianField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Sphere2 → Ω → ℝ) (C : ℕ → ℝ) : Prop where
  measurable : ∀ x : Sphere2, Measurable (T x)
  continuous_paths : ∀ ω : Ω, Continuous (fun x : Sphere2 ↦ T x ω)
  centered_gaussian : ∀ F : Finset Sphere2, ∃ S : Matrix F F ℝ,
    P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T i.1 ω)) =
      ProbabilityTheory.multivariateGaussian 0 S
  spectrum_nonneg : ∀ ℓ : ℕ, 0 ≤ C ℓ
  spectrum_summable : Summable (fun ℓ : ℕ ↦ C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)))
  covariance_eq : ∀ x y : Sphere2,
    ∫ ω, T x ω * T y ω ∂P =
      ∑' ℓ : ℕ, C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 y.1)

/-- Every marginal $T(x)$ of an isotropic spherical Gaussian field belongs to $L^2(\mathbb{P})$. -/
theorem IsotropicSphericalGaussianField.memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (x : Sphere2) : MemLp (T x) 2 P := by
  let F : Finset Sphere2 := {x}; obtain ⟨S, hS⟩ := hT.centered_gaussian F
  let Φ : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T i.1 ω)
  have hΦ_meas : Measurable Φ := (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hT.measurable i.1)
  let i₀ : F := ⟨x, Finset.mem_singleton_self x⟩
  let L₀ : StrongDual ℝ (EuclideanSpace ℝ F) :=
    (ContinuousLinearMap.proj i₀).comp (EuclideanSpace.equiv F ℝ).toContinuousLinearMap
  have h1 : MemLp L₀ 2 (P.map Φ) := by
    rw [hS]; exact L₀.comp_memLp' IsGaussian.memLp_two_id
  have h2 : MemLp (fun ω ↦ L₀ (Φ ω)) 2 P :=
    (memLp_map_measure_iff L₀.continuous.aestronglyMeasurable hΦ_meas.aemeasurable).mp h1
  simpa [L₀, Φ, i₀] using h2

/-- Every marginal $T(x)$ of a centered isotropic spherical Gaussian field has zero mean. -/
theorem IsotropicSphericalGaussianField.integral_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (x : Sphere2) : ∫ ω, T x ω ∂P = 0 := by
  let F : Finset Sphere2 := {x}; obtain ⟨S, hS⟩ := hT.centered_gaussian F
  let Φ : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T i.1 ω)
  have hΦ_meas : Measurable Φ := (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hT.measurable i.1)
  let i₀ : F := ⟨x, Finset.mem_singleton_self x⟩
  let L₀ : StrongDual ℝ (EuclideanSpace ℝ F) :=
    (ContinuousLinearMap.proj i₀).comp (EuclideanSpace.equiv F ℝ).toContinuousLinearMap
  change ∫ ω, L₀ (Φ ω) ∂P = 0
  rw [← integral_map hΦ_meas.aemeasurable L₀.continuous.aestronglyMeasurable]
  change ∫ u, L₀ u ∂(P.map Φ) = 0
  rw [hS, L₀.integral_comp_comm IsGaussian.integrable_fun_id,
    integral_id_multivariateGaussian, map_zero]

/-- Isotropy of finite-dimensional distributions under the action of $\mathrm{SO}(3)$. -/
theorem IsotropicSphericalGaussianField.so3_invariant_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F : Finset Sphere2) :
    P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T (g • i.1) ω)) =
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T i.1 ω)) := by
  classical
  let Φ : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T i.1 ω)
  let Φg : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ T (g • i.1) ω)
  have hΦ_meas : Measurable Φ := (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hT.measurable i.1)
  have hΦg_meas : Measurable Φg := (EuclideanSpace.equiv F ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hT.measurable (g • i.1))
  obtain ⟨S, hS⟩ := hT.centered_gaussian F; have hG1 : IsGaussian (P.map Φ) := hS ▸ inferInstance
  let F' : Finset Sphere2 := F.image (fun x ↦ g • x)
  obtain ⟨S', hS'⟩ := hT.centered_gaussian F'
  let Φ' : Ω → EuclideanSpace ℝ F' := fun ω ↦ WithLp.toLp 2 (fun i : F' ↦ T i.1 ω)
  have hΦ'_meas : Measurable Φ' := (EuclideanSpace.equiv F' ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hT.measurable i.1)
  have hinv_so3 : ∀ x : Sphere2, g⁻¹ • (g • x) = x := fun x ↦ by
    apply Subtype.ext; rw [smul_so3_coe, smul_so3_coe]
    simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
      Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hinv_so3' : ∀ x : Sphere2, g • (g⁻¹ • x) = x := fun x ↦ by
    apply Subtype.ext; rw [smul_so3_coe, smul_so3_coe]
    simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one,
      Matrix.one_mulVec, WithLp.toLp_ofLp]
  let e : F ≃ F' :=
    { toFun := fun i ↦ ⟨g • i.1, Finset.mem_image_of_mem _ i.2⟩
      invFun := fun j ↦ ⟨g⁻¹ • j.1, by
        obtain ⟨x, hx, hxj⟩ := Finset.mem_image.mp j.2; rw [← hxj, hinv_so3]; exact hx⟩
      left_inv := fun i ↦ Subtype.ext (hinv_so3 i.1)
      right_inv := fun j ↦ Subtype.ext (hinv_so3' j.1) }
  let L : EuclideanSpace ℝ F' →L[ℝ] EuclideanSpace ℝ F := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      e.symm).toContinuousLinearEquiv.toContinuousLinearMap
  have hLΦ' : L ∘ Φ' = Φg := by
    ext ω i; simp [L, Φ', Φg, e, LinearIsometryEquiv.piLpCongrLeft_apply]
  have hG2 : IsGaussian (P.map Φg) := by
    rw [← hLΦ', ← Measure.map_map L.continuous.measurable hΦ'_meas, hS']; infer_instance
  change P.map Φg = P.map Φ; refine IsGaussian.ext ?_ ?_
  · rw [← hLΦ', ← Measure.map_map L.continuous.measurable hΦ'_meas, hS',
      integral_map L.continuous.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]; rw [L.integral_comp_comm IsGaussian.integrable_fun_id,
      integral_id_multivariateGaussian, map_zero, hS, integral_id_multivariateGaussian]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun F ℝ).toBasis fun i j ↦ ?_
    have hcoord_g (k : F) : (fun u : EuclideanSpace ℝ F ↦
        @inner ℝ _ _ ((EuclideanSpace.basisFun F ℝ).toBasis k) u) ∘ Φg =
        fun ω ↦ T (g • k.1) ω := by ext ω; simp [Φg, PiLp.inner_apply]
    have hcoord (k : F) : (fun u : EuclideanSpace ℝ F ↦
        @inner ℝ _ _ ((EuclideanSpace.basisFun F ℝ).toBasis k) u) ∘ Φ =
        fun ω ↦ T k.1 ω := by ext ω; simp [Φ, PiLp.inner_apply]
    have haesm (k : F) (μ : Measure (EuclideanSpace ℝ F)) :
        AEStronglyMeasurable (fun u : EuclideanSpace ℝ F ↦
          @inner ℝ _ _ ((EuclideanSpace.basisFun F ℝ).toBasis k) u) μ :=
      (continuous_const.inner continuous_id).aestronglyMeasurable
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov hG2.memLp_two_id,
      covarianceBilin_apply_eq_cov hG1.memLp_two_id,
      covariance_map (haesm i _) (haesm j _) hΦg_meas.aemeasurable,
      covariance_map (haesm i _) (haesm j _) hΦ_meas.aemeasurable,
      hcoord_g, hcoord_g, hcoord, hcoord,
      covariance_eq_sub (hT.memLp_two _) (hT.memLp_two _),
      covariance_eq_sub (hT.memLp_two _) (hT.memLp_two _),
      hT.integral_eq_zero (g • i.1), hT.integral_eq_zero i.1,
      zero_mul, zero_mul, sub_zero, sub_zero]
    simp only [Pi.mul_apply]; rw [hT.covariance_eq, hT.covariance_eq]; congr 1 with ℓ
    simp only [smul_so3_coe, LinearIsometryEquiv.inner_map_map]

/-- Legendre series expansion for the squared canonical metric:
$d_T^2(x, y) = \sum_{\ell = 1}^\infty C_\ell \frac{2\ell + 1}{2\pi}
(1 - P_\ell(\cos d_{\mathbb{S}^2}(x, y)))$. -/
theorem IsotropicSphericalGaussianField.canonicalMetric_sq_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (x y : Sphere2) :
    canonicalMetric P T x y ^ 2 =
      ∑' ℓ : ℕ, C (ℓ + 1) * ((2 * ((ℓ + 1 : ℕ) : ℝ) + 1) / (2 * Real.pi)) *
        (1 - (Polynomial.legendre (ℓ + 1)).eval (Real.cos (geodesicDist x y))) := by
  have hxL2 := hT.memLp_two x; have hyL2 := hT.memLp_two y
  have hint_xx : Integrable (fun ω ↦ T x ω * T x ω) P := hxL2.integrable_mul hxL2
  have hint_xy : Integrable (fun ω ↦ T x ω * T y ω) P := hxL2.integrable_mul hyL2
  have hint_yy : Integrable (fun ω ↦ T y ω * T y ω) P := hyL2.integrable_mul hyL2
  have hsq_exp : ∫ ω, (T x ω - T y ω) ^ 2 ∂P =
      (∫ ω, T x ω * T x ω ∂P) + (∫ ω, T y ω * T y ω ∂P) - 2 * (∫ ω, T x ω * T y ω ∂P) := by
    rw [show (fun ω ↦ (T x ω - T y ω) ^ 2) =
        fun ω ↦ (T x ω * T x ω + T y ω * T y ω) - 2 * (T x ω * T y ω) from funext fun _ ↦ by ring]
    refine (integral_sub (hint_xx.add hint_yy) (hint_xy.const_mul 2)).trans ?_
    dsimp only [Pi.add_apply]; rw [integral_add hint_xx hint_yy, integral_const_mul]
  let w : ℕ → ℝ := fun ℓ ↦ C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi))
  have hsumm_xy :
      Summable (fun ℓ : ℕ ↦ w ℓ * (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 y.1)) := by
    refine Summable.of_norm_bounded hT.spectrum_summable fun ℓ ↦ ?_
    have hw0 : 0 ≤ w ℓ := mul_nonneg (hT.spectrum_nonneg ℓ) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0, ← cos_geodesicDist]
    exact mul_le_of_le_one_right hw0
      (Polynomial.abs_legendre_eval_le_one ℓ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hinner_xx : @inner ℝ _ _ x.1 x.1 = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]
  have hinner_yy : @inner ℝ _ _ y.1 y.1 = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp y.2, one_pow]
  rw [canonicalMetric_sq, hsq_exp, hT.covariance_eq x x, hT.covariance_eq y y,
    hT.covariance_eq x y]
  simp only [hinner_xx, hinner_yy, Polynomial.legendre_eval_one, mul_one, ← cos_geodesicDist]
  have hsumm_2xy : Summable fun ℓ : ℕ ↦
      2 * (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (Real.cos (geodesicDist x y))) := by
    simpa [w, cos_geodesicDist] using hsumm_xy.mul_left 2
  rw [← hT.spectrum_summable.tsum_add hT.spectrum_summable, ← tsum_mul_left,
    ← (hT.spectrum_summable.add hT.spectrum_summable).tsum_sub hsumm_2xy]
  let term : ℕ → ℝ := fun ℓ ↦
    C ℓ * ((2 * (ℓ : ℝ) + 1) / (2 * Real.pi)) *
      (1 - (Polynomial.legendre ℓ).eval (Real.cos (geodesicDist x y)))
  have hterm_eq : (fun ℓ : ℕ ↦
      (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) + C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi))) -
      2 * (C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (Real.cos (geodesicDist x y)))) = term := by
    ext ℓ; simp only [term]; ring
  have hsumm_term : Summable term := by
    rw [← hterm_eq]; exact (hT.spectrum_summable.add hT.spectrum_summable).sub hsumm_2xy
  rw [hterm_eq, hsumm_term.tsum_eq_zero_add]; simp [term]

/-- Non-vacuity witness: the dipole Gaussian field $T(x, \omega) = \langle \omega, x\rangle$
under `stdGaussian (EuclideanSpace ℝ (Fin 3))` is an isotropic spherical Gaussian field with
$C_1 = \frac{4\pi}{3}$ and $C_\ell = 0$ for $\ell \ne 1$. -/
theorem exists_isotropicSphericalGaussianField :
    ∃ (C : ℕ → ℝ),
      IsotropicSphericalGaussianField
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
        (fun x ω ↦ @inner ℝ _ _ ω x.1) C := by
  classical
  set P := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))
  have hGP : IsGaussian P := inferInstance
  let C : ℕ → ℝ := fun ℓ ↦ if ℓ = 1 then (4 * Real.pi) / 3 else 0
  refine ⟨C, fun x ↦ (continuous_id.inner continuous_const).measurable,
    fun _ ↦ continuous_const.inner continuous_subtype_val, ?_, ?_, ?_, ?_⟩
  · intro F
    let B : Matrix (Fin 3) F ℝ := Matrix.of fun k (i : F) ↦ i.1.1.ofLp k
    let S : Matrix F F ℝ := Matrix.conjTranspose B * B
    refine ⟨S, ?_⟩
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ F :=
      { toFun := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ @inner ℝ _ _ ω i.1.1)
        map_add' := fun u v ↦ by ext i; simp [inner_add_left]
        map_smul' := fun r u ↦ by ext i; simp [real_inner_smul_left]
        cont := (EuclideanSpace.equiv F ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ continuous_id.inner continuous_const) }
    have hS_psd : S.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
    have hG1 : IsGaussian (P.map L) := inferInstance; change P.map L = multivariateGaussian 0 S
    refine IsGaussian.ext ?_ ?_
    · rw [integral_map L.continuous.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq]; rw [L.integral_comp_comm IsGaussian.integrable_fun_id,
        integral_id_stdGaussian, map_zero, integral_id_multivariateGaussian]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun F ℝ).toBasis fun i j ↦ ?_
      have hcoord (k : F) : (fun u : EuclideanSpace ℝ F ↦
          @inner ℝ _ _ ((EuclideanSpace.basisFun F ℝ).toBasis k) u) ∘ L =
          fun ω ↦ @inner ℝ _ _ k.1.1 ω := by
        ext ω
        simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, PiLp.inner_apply,
          Finset.univ_eq_attach, PiLp.single_apply, RCLike.inner_apply,
          MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_attach, ↓reduceIte, conj_trivial, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, L]
        exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
      have haesm (k : F) : AEStronglyMeasurable (fun u : EuclideanSpace ℝ F ↦
          @inner ℝ _ _ ((EuclideanSpace.basisFun F ℝ).toBasis k) u) (P.map L) :=
        (continuous_const.inner continuous_id).aestronglyMeasurable
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov hG1.memLp_two_id,
        covariance_map (haesm i) (haesm j) L.continuous.aemeasurable, hcoord, hcoord,
        ← covarianceBilin_apply_eq_cov hGP.memLp_two_id,
        covarianceBilin_stdGaussian, covarianceBilin_multivariateGaussian hS_psd]
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
        Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, Matrix.col_apply,
        one_mul, S, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      rw [innerSL_apply_apply]; simp [PiLp.inner_apply, mul_comm]
  · intro ℓ; dsimp [C]; split_ifs
    · positivity
    · exact le_refl 0
  · refine summable_of_ne_finset_zero (s := {1}) fun ℓ hℓ ↦ ?_
    simp only [Finset.mem_singleton] at hℓ; simp [C, hℓ]
  · intro x y
    have hmem_x : MemLp (fun ω ↦ @inner ℝ _ _ x.1 ω) 2 P :=
      (innerSL ℝ x.1).comp_memLp' hGP.memLp_two_id
    have hmem_y : MemLp (fun ω ↦ @inner ℝ _ _ y.1 ω) 2 P :=
      (innerSL ℝ y.1).comp_memLp' hGP.memLp_two_id
    have hcov : ∫ ω, @inner ℝ _ _ ω x.1 * @inner ℝ _ _ ω y.1 ∂P =
        cov[fun ω ↦ @inner ℝ _ _ x.1 ω, fun ω ↦ @inner ℝ _ _ y.1 ω; P] := by
      rw [covariance_eq_sub hmem_x hmem_y]
      have hint_x : ∫ ω, @inner ℝ _ _ x.1 ω ∂P = 0 := by
        simpa using integral_strongDual_stdGaussian (innerSL ℝ x.1)
      rw [hint_x, zero_mul, sub_zero]; congr 1 with ω; dsimp only [Pi.mul_apply]
      rw [real_inner_comm x.1 ω, real_inner_comm y.1 ω]
    rw [hcov, ← covarianceBilin_apply_eq_cov hGP.memLp_two_id,
      covarianceBilin_stdGaussian, innerSL_apply_apply, tsum_eq_single (1 : ℕ)]
    · simp only [C, ↓reduceIte, Nat.cast_one, Polynomial.legendre_one, Polynomial.eval_X]
      field_simp [Real.pi_ne_zero]; ring
    · intro ℓ hℓ; simp [C, hℓ]

/-! ### 4. Assumption 2.2 and Canonical Metric Equivalence -/

/-- Critical $\ell^{-4}$ angular power spectrum decay:
$c^{-1} \ell^{-4} \le C_\ell \le c \ell^{-4}$ for all $\ell \ge 1$. -/
@[expose] def HasCriticalPowerSpectrum (C : ℕ → ℝ) : Prop := ∃ c ≥ 1, ∀ ℓ : ℕ, 1 ≤ ℓ →
    c⁻¹ * (ℓ : ℝ) ^ (-4 : ℝ) ≤ C ℓ ∧ C ℓ ≤ c * (ℓ : ℝ) ^ (-4 : ℝ)
/-- Definitional unfolding of `HasCriticalPowerSpectrum`. -/
theorem hasCriticalPowerSpectrum_def (C : ℕ → ℝ) :
    HasCriticalPowerSpectrum C =
      ∃ c ≥ 1, ∀ ℓ : ℕ, 1 ≤ ℓ →
        c⁻¹ * (ℓ : ℝ) ^ (-4 : ℝ) ≤ C ℓ ∧ C ℓ ≤ c * (ℓ : ℝ) ^ (-4 : ℝ) := rfl

/-- Strong local nondeterminism in the critical regime:
$\mathrm{Var}(T(x_0) \mid T(x_1), \ldots, T(x_n)) \ge c_2 \min_{1 \le k \le n}
\rho(d_{\mathbb{S}^2}(x_0, x_k))^2$ whenever
$\min_{1 \le k \le n} d_{\mathbb{S}^2}(x_0, x_k) \le \varepsilon_0$. -/
@[expose] def HasCriticalStrongLocalNondeterminism {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Sphere2 → Ω → ℝ) : Prop :=
  ∃ c₂ > 0, ∃ ε₀ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x₀ : Sphere2) (x : Fin n → Sphere2),
    let hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (Finset.univ.inf' (@Finset.univ_nonempty (Fin n) inferInstance hne)
      fun k : Fin n ↦ geodesicDist x₀ (x k)) ≤ ε₀ →
    ∀ᵐ ω ∂P,
      c₂ * (Finset.univ.inf' (@Finset.univ_nonempty (Fin n) inferInstance hne) fun k : Fin n ↦
        rho (geodesicDist x₀ (x k)) ^ 2) ≤
        ProbabilityTheory.condVar
          (MeasurableSpace.comap (fun ω' (k : Fin n) ↦ T (x k) ω') inferInstance)
          (T x₀) P ω

/-- Definitional unfolding of `HasCriticalStrongLocalNondeterminism`. -/
theorem hasCriticalStrongLocalNondeterminism_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Sphere2 → Ω → ℝ) :
    HasCriticalStrongLocalNondeterminism P T =
      ∃ c₂ > 0, ∃ ε₀ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x₀ : Sphere2) (x : Fin n → Sphere2),
        let hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
        (Finset.univ.inf' (@Finset.univ_nonempty (Fin n) inferInstance hne)
          fun k : Fin n ↦ geodesicDist x₀ (x k)) ≤ ε₀ →
        ∀ᵐ ω ∂P,
          c₂ * (Finset.univ.inf' (@Finset.univ_nonempty (Fin n) inferInstance hne) fun k : Fin n ↦
            rho (geodesicDist x₀ (x k)) ^ 2) ≤
            ProbabilityTheory.condVar
              (MeasurableSpace.comap (fun ω' (k : Fin n) ↦ T (x k) ω') inferInstance)
              (T x₀) P ω := rfl

/-- Assumption 2.2: isotropic spherical Gaussian field with critical $\ell^{-4}$ angular power
spectrum and critical strong local nondeterminism. -/
structure CriticalSphericalFieldAssumption {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Sphere2 → Ω → ℝ) (C : ℕ → ℝ) : Prop where
  toIsotropicSphericalGaussianField : IsotropicSphericalGaussianField P T C
  critical_power_spectrum : HasCriticalPowerSpectrum C
  strong_local_nondeterminism : HasCriticalStrongLocalNondeterminism P T

/-- Two-sided equivalence $D^{-1} \rho^2(d_{\mathbb{S}^2}(x, y)) \le d_T^2(x, y) \le
D \rho^2(d_{\mathbb{S}^2}(x, y))$ for small geodesic distances under the critical $\ell^{-4}$
power spectrum condition. -/
theorem canonicalMetric_equiv_rho
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C)
    (hC : HasCriticalPowerSpectrum C) :
    ∃ D ≥ 1, ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : Sphere2,
      geodesicDist x y ≤ ε₁ →
      D⁻¹ * rho (geodesicDist x y) ^ 2 ≤ canonicalMetric P T x y ^ 2 ∧
        canonicalMetric P T x y ^ 2 ≤ D * rho (geodesicDist x y) ^ 2 := by
  obtain ⟨c, hc, hC_bound⟩ := hC
  obtain ⟨D, hD, ε₁, hε₁, hasymp⟩ := Polynomial.exists_legendre_crit_series_asymp (C := C) hc
    (fun ℓ ↦ (hC_bound (ℓ + 1) (by omega)).1)
    (fun ℓ ↦ (hC_bound (ℓ + 1) (by omega)).2)
  refine ⟨D, hD, ε₁, hε₁, fun x y hxy ↦ ?_⟩; set θ : ℝ := geodesicDist x y
  rcases eq_or_lt_of_le (geodesicDist_nonneg x y) with hθ0 | hθ_pos
  · rw [show θ = 0 from hθ0.symm, geodesicDist_eq_zero.mp hθ0.symm]; simp
  · have hrho_sq : rho θ ^ 2 = θ ^ 2 * |Real.log θ| := by
      rw [rho_of_pos hθ_pos, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    rw [hrho_sq, hT.canonicalMetric_sq_eq x y]; exact hasymp θ ⟨hθ_pos, hxy⟩

end Papers.arxiv_2508_08562
