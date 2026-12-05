module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namu Kroupa, Gábor Csányi, Will Handley,
   "Resonances in reflective Hamiltonian Monte Carlo", arXiv:2504.12374 (v1),
   https://arxiv.org/abs/2504.12374v1, DOI: https://doi.org/10.1103/PhysRevE.111.045308. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_12374.Defs
import PaperLib.MeasureTheory.Integral.SphereRescaling
import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Induced Circle Probability Density and Angular Concentration on High-Dimensional Spheres

This module formalizes the projection of the uniform probability distribution on the unit sphere
$S^{n-1} \subset \mathbb{R}^n$ onto the unit circle $S^1$ parameterized by the angle
$\theta(\mathbf{x}) = \mathrm{sgn}(x_2)\arccos(x_1) \in [-\pi, \pi]$, together with its exact
normalization, cosine-squared variance decay $O(1/n)$ around $\theta = \pm\pi/2$, and pushforward
integration identity.

## Main declarations

* `sphereSurfaceArea`, `sphereSurfaceArea_eq`, `sphereSurfaceArea_pos`: Surface area
  $|S^k| = (k + 1)\,\pi^{(k+1)/2} / \Gamma((k + 1)/2 + 1)$ of the unit $k$-sphere.
* `circleInducedDensity`, `circleAngleMap`: Induced angular density
  $p(\theta) = \frac{1}{2}\frac{|S^{n-2}|}{|S^{n-1}|}|\sin\theta|^{n-2}$ and planar angle map.
* `integral_abs_sin_pow_pi`, `sphereSurfaceArea_ratio_eq`: Symmetry and Wallis-integral ratio
  identities for consecutive sphere surface areas.
* `circleInducedDensity_nonneg`, `circleInducedDensity_integral_eq_one`,
  `circleInducedDensity_cos_sq_moment`: Non-negativity, exact probability normalization
  $\int_{-\pi}^{\pi} p(\theta)\,\mathrm{d}\theta = 1$, and angular variance
  $\int_{-\pi}^{\pi} \cos^2\theta\,p(\theta)\,\mathrm{d}\theta = 1/n$.
* `uniformSphereMeasure`, `isProbabilityMeasure_uniformSphereMeasure`,
  `circleInducedDensity_pushforward`: Uniform spherical probability measure and pushforward
  identity $\int_{S^{n-1}} g(\theta(\mathbf{x}))\,\mathrm{d}\mu_{\mathrm{unif}}(\mathbf{x}) =
  \int_{-\pi}^{\pi} g(\theta)\,p(\theta)\,\mathrm{d}\theta$ for $n \ge 3$.

## Source correspondence

* `arXiv:2504.12374v1` (`gmc_problems.tex`): Section
  `sec:sphere-lossless-two-dimensional-representation` (angular concentration around
  $\phi = \pm\pi/2$) and Appendix `sec:appendix-derivation-circle-density` (Eqs. (B1)–(B10)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12374

open MeasureTheory intervalIntegral

noncomputable section

/-! ### 1. Sphere Surface Area & Induced Circle Density Definitions -/

/-- Surface area $|S^k|$ of the unit $k$-sphere $S^k \subset \mathbb{R}^{k+1}$, defined as the
total real mass of Mathlib's spherical measure `MeasureTheory.Measure.toSphere`. -/
@[expose]
def sphereSurfaceArea (k : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere.real Set.univ

/-- Definitional unfolding of `sphereSurfaceArea`. -/
theorem sphereSurfaceArea_def (k : ℕ) :
    sphereSurfaceArea k =
      (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere.real Set.univ :=
  rfl

/-- Closed-form Gamma-function formula for the surface area of the unit $k$-sphere:
$|S^k| = (k + 1)\,\pi^{(k+1)/2} / \Gamma((k + 1)/2 + 1)$. -/
theorem sphereSurfaceArea_eq (k : ℕ) :
    sphereSurfaceArea k =
      ((k + 1 : ℕ) : ℝ) *
        (Real.sqrt Real.pi ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2 + 1)) := by
  rw [sphereSurfaceArea_def, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hnonneg :
      0 ≤ Real.sqrt Real.pi ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2 + 1) := by
    have hgamma : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity
  rw [ENNReal.toReal_ofReal hnonneg]

/-- Positivity $|S^k| > 0$ of the unit $k$-sphere surface area for every $k \in \mathbb{N}$. -/
theorem sphereSurfaceArea_pos (k : ℕ) : 0 < sphereSurfaceArea k := by
  rw [sphereSurfaceArea_eq]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgamma : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Induced angular probability density
$p(\theta) = \frac{1}{2}\frac{|S^{n-2}|}{|S^{n-1}|}|\sin\theta|^{n-2}$ on $[-\pi, \pi]$
obtained by projecting the uniform distribution on $S^{n-1}$ onto the unit circle
($n \ge 2$). -/
@[expose]
def circleInducedDensity (n : ℕ) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (sphereSurfaceArea (n - 2) / sphereSurfaceArea (n - 1)) *
    |Real.sin θ| ^ (n - 2)

/-- Definitional unfolding of `circleInducedDensity`. -/
theorem circleInducedDensity_def (n : ℕ) (θ : ℝ) :
    circleInducedDensity n θ =
      (1 / 2 : ℝ) * (sphereSurfaceArea (n - 2) / sphereSurfaceArea (n - 1)) *
        |Real.sin θ| ^ (n - 2) :=
  rfl

/-- Angle map $\theta(\mathbf{x}) = \mathrm{sgn}(x_2)\arccos(x_1)$ projecting a unit vector
$\mathbf{x} \in S^{n-1}$ ($n \ge 2$) onto $[-\pi, \pi]$. -/
@[expose]
def circleAngleMap {n : ℕ} (hn : 2 ≤ n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  Real.sign (x.1 ⟨1, by omega⟩) * Real.arccos (x.1 ⟨0, by omega⟩)

/-- Definitional unfolding of `circleAngleMap`. -/
theorem circleAngleMap_def {n : ℕ} (hn : 2 ≤ n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    circleAngleMap hn x = Real.sign (x.1 ⟨1, by omega⟩) * Real.arccos (x.1 ⟨0, by omega⟩) :=
  rfl

/-! ### 2. Exact Normalization & Trigonometric Moment Identities -/

private lemma integral_zero_pi_abs_sin_pow (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| ^ m = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ m := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with θ hθ
  rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)]

/-- Symmetry identity $\int_{-\pi}^{\pi} |\sin\theta|^m\,\mathrm{d}\theta =
2 \int_0^{\pi} \sin^m\theta\,\mathrm{d}\theta$ for every $m \in \mathbb{N}$. -/
theorem integral_abs_sin_pow_pi (m : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, |Real.sin θ| ^ m =
      2 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ m := by
  have hcont : Continuous (fun θ : ℝ ↦ |Real.sin θ| ^ m) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)]
  have hleft :
      ∫ θ in (-Real.pi)..0, |Real.sin θ| ^ m = ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| ^ m := by
    have hcomp := intervalIntegral.integral_comp_neg (fun θ : ℝ ↦ |Real.sin θ| ^ m)
      (a := -Real.pi) (b := 0)
    simpa [Real.sin_neg, abs_neg] using hcomp
  rw [hleft, integral_zero_pi_abs_sin_pow, two_mul]

private lemma sphereSurfaceArea_two_step (k : ℕ) :
    sphereSurfaceArea (k + 2) = (2 * Real.pi / ((k : ℝ) + 1)) * sphereSurfaceArea k := by
  rw [sphereSurfaceArea_eq (k + 2), sphereSurfaceArea_eq k]
  have harg : (((k + 2 + 1 : ℕ) : ℝ) / 2 + 1) = (((k + 1 : ℕ) : ℝ) / 2 + 1) + 1 := by
    push_cast
    ring
  have hpos : 0 < ((k + 1 : ℕ) : ℝ) / 2 + 1 := by positivity
  rw [harg, Real.Gamma_add_one hpos.ne']
  have hpow : Real.sqrt Real.pi ^ (k + 2 + 1) = Real.pi * Real.sqrt Real.pi ^ (k + 1) := by
    have h1 : k + 2 + 1 = 2 + (k + 1) := by omega
    rw [h1, pow_add, Real.sq_sqrt Real.pi_pos.le]
  rw [hpow]
  have hgamma_ne : Real.Gamma (((k + 1 : ℕ) : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos hpos).ne'
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk3 : (((k + 2 + 1 : ℕ) : ℝ)) = (k : ℝ) + 3 := by push_cast; ring
  have hcast1 : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
  rw [hk3, hcast1]
  field_simp [hgamma_ne, hk1]
  ring

private lemma integral_sin_pow_zero_pi_two_step (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (m + 2) =
      (((m : ℝ) + 1) / ((m : ℝ) + 2)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ m := by
  rw [integral_sin_pow, Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero m)]
  ring

private lemma sphereSurfaceArea_zero_eq : sphereSurfaceArea 0 = 2 := by
  rw [sphereSurfaceArea_eq 0]
  have h12 : (((0 + 1 : ℕ) : ℝ) / 2 + 1) = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h12, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simp only [zero_add, Nat.cast_one, pow_one, one_mul]
  field_simp [hpi]

private lemma sphereSurfaceArea_one_eq : sphereSurfaceArea 1 = 2 * Real.pi := by
  rw [sphereSurfaceArea_eq 1]
  have h2 : (((1 + 1 : ℕ) : ℝ) / 2 + 1) = (1 : ℝ) + 1 := by norm_num
  rw [h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, Real.sq_sqrt Real.pi_pos.le]
  norm_num

private lemma integral_sin_pow_mul_sphereSurfaceArea (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ m) * sphereSurfaceArea m =
      sphereSurfaceArea (m + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [sphereSurfaceArea_zero_eq, sphereSurfaceArea_one_eq]
      ring
    · have h2 : sphereSurfaceArea 2 = 4 * Real.pi := by
        have hstep := sphereSurfaceArea_two_step 0
        rw [sphereSurfaceArea_zero_eq] at hstep
        norm_num at hstep
        linarith
      have hsin1 : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 1 = 2 := by
        norm_num [integral_sin]
      simp only [Nat.zero_add]
      have h11 : (1 : ℕ) + 1 = 2 := by norm_num
      rw [hsin1, sphereSurfaceArea_one_eq, h11, h2]
      ring
    · rw [integral_sin_pow_zero_pi_two_step k, sphereSurfaceArea_two_step k,
        sphereSurfaceArea_two_step (k + 1)]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      calc
        (((k : ℝ) + 1) / ((k : ℝ) + 2) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k) *
            (2 * Real.pi / ((k : ℝ) + 1) * sphereSurfaceArea k)
          = (2 * Real.pi / ((k : ℝ) + 2)) *
              ((∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k) * sphereSurfaceArea k) := by
            field_simp [hk1, hk2]
        _ = (2 * Real.pi / ((k : ℝ) + 2)) * sphereSurfaceArea (k + 1) := by
            rw [ih k (by omega)]

/-- Ratio of consecutive unit-sphere surface areas in terms of the Wallis sine integral:
$|S^{n-2}| / |S^{n-1}| = \left(\int_0^{\pi} \sin^{n-2}\theta\,\mathrm{d}\theta\right)^{-1}$
for every $n \ge 2$. -/
theorem sphereSurfaceArea_ratio_eq {n : ℕ} (hn : 2 ≤ n) :
    sphereSurfaceArea (n - 2) / sphereSurfaceArea (n - 1) =
      1 / ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (n - 2) := by
  have hsub : n - 1 = (n - 2) + 1 := by omega
  rw [hsub]
  have harea : 0 < sphereSurfaceArea ((n - 2) + 1) := sphereSurfaceArea_pos _
  have hint : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (n - 2) := integral_sin_pow_pos _
  rw [div_eq_div_iff harea.ne' hint.ne', one_mul, mul_comm,
    integral_sin_pow_mul_sphereSurfaceArea (n - 2)]

/-- Non-negativity $p(\theta) \ge 0$ of the induced circle density for all $n \in \mathbb{N}$
and $\theta \in \mathbb{R}$. -/
theorem circleInducedDensity_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ circleInducedDensity n θ := by
  rw [circleInducedDensity_def]
  have h1 : 0 < sphereSurfaceArea (n - 2) := sphereSurfaceArea_pos _
  have h2 : 0 < sphereSurfaceArea (n - 1) := sphereSurfaceArea_pos _
  positivity

/-- Exact probability normalisation $\int_{-\pi}^{\pi} p(\theta)\,\mathrm{d}\theta = 1$
of the circle density for every $n \ge 2$. -/
theorem circleInducedDensity_integral_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ∫ θ in (-Real.pi)..Real.pi, circleInducedDensity n θ = 1 := by
  simp only [circleInducedDensity_def]
  rw [intervalIntegral.integral_const_mul, integral_abs_sin_pow_pi (n - 2),
    sphereSurfaceArea_ratio_eq hn]
  have hint : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (n - 2)) ≠ 0 :=
    (integral_sin_pow_pos _).ne'
  field_simp [hint]

/-- Second cosine moment
$\int_{-\pi}^{\pi} \cos^2\theta \, p(\theta)\,\mathrm{d}\theta = \frac{1}{n}$
for every $n \ge 2$, showing that the angular distribution concentrates around $\theta = \pm\pi/2$
with variance $O(1/n)$ as $n \to \infty$. -/
theorem circleInducedDensity_cos_sq_moment {n : ℕ} (hn : 2 ≤ n) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2 * circleInducedDensity n θ = 1 / (n : ℝ) := by
  have hpoint :
      (fun θ : ℝ ↦ Real.cos θ ^ 2 * circleInducedDensity n θ) =
        fun θ : ℝ ↦ ((1 / 2 : ℝ) * (sphereSurfaceArea (n - 2) / sphereSurfaceArea (n - 1))) *
          (|Real.sin θ| ^ (n - 2) - |Real.sin θ| ^ (n - 2 + 2)) := by
    ext θ
    rw [circleInducedDensity_def, Real.cos_sq' θ, pow_add, sq_abs]
    ring
  rw [hpoint, intervalIntegral.integral_const_mul]
  have hint1 :
      IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ (n - 2)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ |Real.sin θ| ^ (n - 2)).intervalIntegrable _ _
  have hint2 :
      IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ (n - 2 + 2)) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ |Real.sin θ| ^ (n - 2 + 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2, integral_abs_sin_pow_pi (n - 2),
    integral_abs_sin_pow_pi (n - 2 + 2), integral_sin_pow_zero_pi_two_step (n - 2),
    sphereSurfaceArea_ratio_eq hn]
  have hint_pos : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (n - 2)) ≠ 0 :=
    (integral_sin_pow_pos _).ne'
  have hn_sub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn
  have hn_cast1 : (((n - 2 : ℕ) : ℝ) + 1) = (n : ℝ) - 1 := by linarith
  have hn_cast2 : (((n - 2 : ℕ) : ℝ) + 2) = (n : ℝ) := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hn_cast1, hn_cast2]
  field_simp [hint_pos, hn_ne]
  ring

/-! ### 3. Pushforward of Uniform Spherical Measure onto $[-π, π]$ -/

/-- Normalized uniform probability measure $\frac{1}{|S^{n-1}|}\,\mathrm{d}S^{n-1}$ on the unit
sphere $S^{n-1} \subset \mathbb{R}^n$. -/
@[expose]
def uniformSphereMeasure (n : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.ofReal (sphereSurfaceArea (n - 1))⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `uniformSphereMeasure`. -/
theorem uniformSphereMeasure_def (n : ℕ) :
    uniformSphereMeasure n =
      ENNReal.ofReal (sphereSurfaceArea (n - 1))⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  rfl

/-- For every positive dimension $n \ge 1$, `uniformSphereMeasure n` is a probability measure on
$S^{n-1}$. -/
theorem isProbabilityMeasure_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformSphereMeasure n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_⟩
  rw [uniformSphereMeasure_def, smul_apply, smul_eq_mul, Nat.add_sub_cancel]
  have huniv :
      (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere Set.univ =
        ENNReal.ofReal (sphereSurfaceArea k) := by
    rw [sphereSurfaceArea_def, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ Set.univ)]
  rw [huniv, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sphereSurfaceArea_pos _).le),
    inv_mul_cancel₀ (sphereSurfaceArea_pos k).ne', ENNReal.ofReal_one]

private lemma continuous_euclidean_coord {d : ℕ} (i : Fin (d + 1)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x i) :=
  (EuclideanSpace.proj i).continuous

private lemma toSphere_eq_zero_of_coord_eq_zero {d : ℕ} (i : Fin (d + 1)) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | η.1 i = 0} = 0 := by
  set S₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    {η | η.1 i = 0}
  have hmeas : MeasurableSet S₀ :=
    isClosed_eq ((continuous_euclidean_coord i).comp continuous_subtype_val) continuous_const
      |>.measurableSet
  rw [Measure.toSphere_apply' _ hmeas, ← Set.image2_smul]
  suffices hvol :
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
        (Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1) (Subtype.val '' S₀)) = 0 by
    rw [hvol, mul_zero]
  let L : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsub :
      Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1) (Subtype.val '' S₀) ⊆
        (LinearMap.ker L : Set _) := by
    rintro _ ⟨r, _, _, ⟨η, hη, rfl⟩, rfl⟩
    change (r • (η : EuclideanSpace ℝ (Fin (d + 1)))) i = 0
    have hη' : (η : EuclideanSpace ℝ (Fin (d + 1))) i = 0 := hη
    simp [hη']
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker L := by
      rw [htop]
      trivial
    change (EuclideanSpace.single i (1 : ℝ)) i = 0 at hmem
    simp at hmem
  exact measure_mono_null hsub (Measure.addHaar_submodule volume (LinearMap.ker L) hker)

private lemma cone_pos_eq_ball_inter {d : ℕ} (i : Fin (d + 1)) :
    Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1)
        (Subtype.val ''
          {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | 0 < η.1 i}) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ∩ {x | 0 < x i} := by
  refine Set.ext fun x ↦ ?_
  simp only [Set.mem_image2, Set.mem_Ioo, Set.mem_image, Metric.mem_ball, dist_zero_right,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨η, hη_pos, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mem_sphere_zero_iff_norm.mp η.2, mul_one]
      exact hr1
    · change 0 < r * (η : EuclideanSpace ℝ (Fin (d + 1))) i
      exact mul_pos hr0 hη_pos
  · rintro ⟨hx_norm, hx_pos⟩
    have hx_ne : x ≠ 0 := by
      intro h0
      simp [h0] at hx_pos
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    refine ⟨‖x‖, ⟨hnorm_pos, hx_norm⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, ?_, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    · change 0 < ‖x‖⁻¹ * x i
      exact mul_pos (inv_pos.mpr hnorm_pos) hx_pos
    · rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]

private lemma cone_neg_eq_ball_inter {d : ℕ} (i : Fin (d + 1)) :
    Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1)
        (Subtype.val ''
          {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | η.1 i < 0}) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ∩ {x | x i < 0} := by
  refine Set.ext fun x ↦ ?_
  simp only [Set.mem_image2, Set.mem_Ioo, Set.mem_image, Metric.mem_ball, dist_zero_right,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨η, hη_neg, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mem_sphere_zero_iff_norm.mp η.2, mul_one]
      exact hr1
    · change r * (η : EuclideanSpace ℝ (Fin (d + 1))) i < 0
      exact mul_neg_of_pos_of_neg hr0 hη_neg
  · rintro ⟨hx_norm, hx_neg⟩
    have hx_ne : x ≠ 0 := by
      intro h0
      simp [h0] at hx_neg
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    refine ⟨‖x‖, ⟨hnorm_pos, hx_norm⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, ?_, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    · change ‖x‖⁻¹ * x i < 0
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hnorm_pos) hx_neg
    · rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]

private lemma toSphere_half_sphere_eq {d : ℕ} (i : Fin (d + 1)) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
        {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | 0 < η.1 i} =
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
        {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | η.1 i < 0} := by
  have hcont_i :
      Continuous (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ η.1 i) :=
    (continuous_euclidean_coord i).comp continuous_subtype_val
  have hm_pos :
      MeasurableSet {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | 0 < η.1 i} :=
    isOpen_lt continuous_const hcont_i |>.measurableSet
  have hm_neg :
      MeasurableSet {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | η.1 i < 0} :=
    isOpen_lt hcont_i continuous_const |>.measurableSet
  rw [Measure.toSphere_apply' _ hm_pos, Measure.toSphere_apply' _ hm_neg, ← Set.image2_smul,
    ← Set.image2_smul, cone_pos_eq_ball_inter i, cone_neg_eq_ball_inter i]
  congr 1
  have hm_ball_neg :
      MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ∩ {x | x i < 0}) :=
    Metric.isOpen_ball.measurableSet.inter
      (isOpen_lt (continuous_euclidean_coord i) continuous_const).measurableSet
  have hpre :
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ -x) ⁻¹'
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ∩ {x | x i < 0}) =
        Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ∩ {x | 0 < x i} := by
    ext x
    simp
  have hmp :
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
          ((fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ -x) ⁻¹'
            (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ∩ {x | x i < 0})) =
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ∩ {x | x i < 0}) :=
    (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))).measure_preimage
        hm_ball_neg.nullMeasurableSet
  rw [← hpre, hmp]

private lemma toSphere_real_half_sphere_pos {d : ℕ} (i : Fin (d + 1)) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.real
        {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | 0 < η.1 i} =
      (1 / 2 : ℝ) * sphereSurfaceArea d := by
  let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  set S_pos : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := {η | 0 < η.1 i}
  set S_neg : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := {η | η.1 i < 0}
  set S_zero : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := {η | η.1 i = 0}
  have hcont_i :
      Continuous (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ η.1 i) :=
    (continuous_euclidean_coord i).comp continuous_subtype_val
  have hm_neg : MeasurableSet S_neg := isOpen_lt hcont_i continuous_const |>.measurableSet
  have hm_zero : MeasurableSet S_zero := isClosed_eq hcont_i continuous_const |>.measurableSet
  have huniv_eq : S_pos ∪ S_neg ∪ S_zero = Set.univ := by
    ext η
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S_pos, S_neg, S_zero]
    rcases lt_trichotomy (η.1 i) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inl hgt)
  have hdisj1 : Disjoint S_pos S_neg :=
    Set.disjoint_left.mpr fun η h1 h2 ↦
      lt_asymm (show 0 < η.1 i from h1) (show η.1 i < 0 from h2)
  have hdisj2 : Disjoint (S_pos ∪ S_neg) S_zero :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1
      · exact (ne_of_gt h1) h2
      · exact (ne_of_lt h1) h2
  have hsum : μ Set.univ = μ S_pos + μ S_neg + μ S_zero := by
    rw [← huniv_eq, measure_union hdisj2 hm_zero, measure_union hdisj1 hm_neg]
  have hpos_eq_neg : μ S_pos = μ S_neg := toSphere_half_sphere_eq i
  have hzero0 : μ S_zero = 0 := toSphere_eq_zero_of_coord_eq_zero i
  have hreal_sum : μ.real Set.univ = μ.real S_pos + μ.real S_neg := by
    have hfin_neg : μ S_neg ≠ ⊤ := measure_ne_top μ S_neg
    rw [Measure.real, hsum, hpos_eq_neg, hzero0, add_zero, ENNReal.toReal_add hfin_neg hfin_neg,
      Measure.real, Measure.real, hpos_eq_neg]
  have hreal_pos_neg : μ.real S_pos = μ.real S_neg := by
    rw [Measure.real, Measure.real, hpos_eq_neg]
  have huniv_area : μ.real Set.univ = sphereSurfaceArea d := rfl
  linarith

private lemma toSphere_real_half_sphere_neg {d : ℕ} (i : Fin (d + 1)) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.real
        {η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | η.1 i < 0} =
      (1 / 2 : ℝ) * sphereSurfaceArea d := by
  rw [← toSphere_real_half_sphere_pos i, Measure.real, Measure.real, toSphere_half_sphere_eq i]

private lemma integral_toSphere_sign_mul {d : ℕ} (i : Fin (d + 1)) (g : ℝ → ℝ) (θ : ℝ) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        g (Real.sign (η.1 i) * θ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      (1 / 2 : ℝ) * sphereSurfaceArea d * (g θ + g (-θ)) := by
  let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  set S_pos : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := {η | 0 < η.1 i}
  set S_neg : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := {η | η.1 i < 0}
  set S_zero : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := {η | η.1 i = 0}
  have hcont_i :
      Continuous (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ η.1 i) :=
    (continuous_euclidean_coord i).comp continuous_subtype_val
  have hm_pos : MeasurableSet S_pos := isOpen_lt continuous_const hcont_i |>.measurableSet
  have hm_neg : MeasurableSet S_neg := isOpen_lt hcont_i continuous_const |>.measurableSet
  have hm_zero : MeasurableSet S_zero := isClosed_eq hcont_i continuous_const |>.measurableSet
  have huniv_eq : S_pos ∪ S_neg ∪ S_zero = Set.univ := by
    ext η
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S_pos, S_neg, S_zero]
    rcases lt_trichotomy (η.1 i) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inl hgt)
  have hdisj1 : Disjoint S_pos S_neg :=
    Set.disjoint_left.mpr fun η h1 h2 ↦
      lt_asymm (show 0 < η.1 i from h1) (show η.1 i < 0 from h2)
  have hdisj2 : Disjoint (S_pos ∪ S_neg) S_zero :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1
      · exact (ne_of_gt h1) h2
      · exact (ne_of_lt h1) h2
  have hint_pos : IntegrableOn (fun η ↦ g (Real.sign (η.1 i) * θ)) S_pos μ := by
    have hc :
        IntegrableOn (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ g θ)
          S_pos μ := integrableOn_const (measure_ne_top μ S_pos)
    refine hc.congr_fun ?_ hm_pos
    intro η hη
    have hη' : 0 < η.1 i := hη
    dsimp only
    rw [Real.sign_of_pos hη', one_mul]
  have hint_neg : IntegrableOn (fun η ↦ g (Real.sign (η.1 i) * θ)) S_neg μ := by
    have hc :
        IntegrableOn (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ g (-θ))
          S_neg μ := integrableOn_const (measure_ne_top μ S_neg)
    refine hc.congr_fun ?_ hm_neg
    intro η hη
    have hη' : η.1 i < 0 := hη
    dsimp only
    rw [Real.sign_of_neg hη', neg_one_mul]
  have hzero0 : μ S_zero = 0 := toSphere_eq_zero_of_coord_eq_zero i
  have hint_zero : IntegrableOn (fun η ↦ g (Real.sign (η.1 i) * θ)) S_zero μ := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hzero0]
    exact integrable_zero_measure
  rw [← setIntegral_univ, ← huniv_eq, setIntegral_union hdisj2 hm_zero (hint_pos.union hint_neg)
    hint_zero, setIntegral_union hdisj1 hm_neg hint_pos hint_neg]
  have h1 : ∫ η in S_pos, g (Real.sign (η.1 i) * θ) ∂μ = μ.real S_pos * g θ := by
    have hcongr :
        ∫ η in S_pos, g (Real.sign (η.1 i) * θ) ∂μ = ∫ _ in S_pos, g θ ∂μ := by
      refine setIntegral_congr_fun hm_pos fun η hη ↦ ?_
      have hη' : 0 < η.1 i := hη
      rw [Real.sign_of_pos hη', one_mul]
    rw [hcongr, setIntegral_const, smul_eq_mul]
  have h2 : ∫ η in S_neg, g (Real.sign (η.1 i) * θ) ∂μ = μ.real S_neg * g (-θ) := by
    have hcongr :
        ∫ η in S_neg, g (Real.sign (η.1 i) * θ) ∂μ = ∫ _ in S_neg, g (-θ) ∂μ := by
      refine setIntegral_congr_fun hm_neg fun η hη ↦ ?_
      have hη' : η.1 i < 0 := hη
      rw [Real.sign_of_neg hη', neg_one_mul]
    rw [hcongr, setIntegral_const, smul_eq_mul]
  have h3 : ∫ η in S_zero, g (Real.sign (η.1 i) * θ) ∂μ = 0 := by
    rw [setIntegral_measure_zero _ hzero0]
  rw [h1, h2, h3, add_zero, toSphere_real_half_sphere_pos i, toSphere_real_half_sphere_neg i]
  ring

private lemma measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact measurable_const.ite measurableSet_Iio
    (measurable_const.ite measurableSet_Ioi measurable_const)

private lemma sign_mul_of_pos {c y : ℝ} (hc : 0 < c) : Real.sign (c * y) = Real.sign y := by
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hlt), Real.sign_of_neg hlt]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc hgt), Real.sign_of_pos hgt]

private lemma angle_mem_Icc_pi (y z : ℝ) :
    Real.sign y * Real.arccos z ∈ Set.Icc (-Real.pi) Real.pi := by
  have h0 : 0 ≤ Real.arccos z := Real.arccos_nonneg z
  have hpi : Real.arccos z ≤ Real.pi := Real.arccos_le_pi z
  rcases lt_trichotomy y 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg hlt]
    exact ⟨by linarith, by linarith⟩
  · rw [heq, Real.sign_zero, zero_mul]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  · rw [Real.sign_of_pos hgt]
    exact ⟨by linarith, by linarith⟩

private lemma integral_neg_pi_pi_mul_abs_sin_pow {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ θ in (-Real.pi)..Real.pi, g θ * |Real.sin θ| ^ d =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ d * (g θ + g (-θ)) := by
  have hcont : Continuous (fun θ : ℝ ↦ g θ * |Real.sin θ| ^ d) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)]
  have hleft :
      ∫ θ in (-Real.pi)..0, g θ * |Real.sin θ| ^ d =
        ∫ θ in (0 : ℝ)..Real.pi, g (-θ) * Real.sin θ ^ d := by
    have hcomp := intervalIntegral.integral_comp_neg (fun θ : ℝ ↦ g (-θ) * |Real.sin θ| ^ d)
      (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg, Real.sin_neg, abs_neg] at hcomp
    rw [hcomp]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with θ hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)]
  have hright :
      ∫ θ in (0 : ℝ)..Real.pi, g θ * |Real.sin θ| ^ d =
        ∫ θ in (0 : ℝ)..Real.pi, g θ * Real.sin θ ^ d := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with θ hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)]
  rw [hleft, hright, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun θ : ℝ ↦ g (-θ) * Real.sin θ ^ d).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ ↦ g θ * Real.sin θ ^ d).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  ring

/-- Pushforward integration formula (Appendix B) along the angle map
$\theta(\mathbf{x}) = \mathrm{sgn}(x_2)\arccos(x_1)$: for every $n \ge 3$ and every continuous
test function $g : \mathbb{R} \to \mathbb{R}$,
$\int_{S^{n-1}} g(\theta(\mathbf{x}))\,\mathrm{d}\mu_{\mathrm{unif}}(\mathbf{x}) =
\int_{-\pi}^{\pi} g(\theta)\,p(\theta)\,\mathrm{d}\theta$. -/
theorem circleInducedDensity_pushforward {n : ℕ} (hn : 3 ≤ n) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g (circleAngleMap (by omega) x) ∂(uniformSphereMeasure n) =
      ∫ θ in (-Real.pi)..Real.pi, g θ * circleInducedDensity n θ := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 1 ≤ d ∧ n = d + 2 := ⟨n - 2, by omega, by omega⟩
  have hn2 : d + 2 - 2 = d := by omega
  have hn1 : d + 2 - 1 = d + 1 := by omega
  rw [uniformSphereMeasure_def, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sphereSurfaceArea_pos _).le)]
  simp only [circleInducedDensity_def, hn2, hn1, smul_eq_mul]
  have hfactor_rhs :
      (fun θ : ℝ ↦
        g θ * ((1 / 2 : ℝ) * (sphereSurfaceArea d / sphereSurfaceArea (d + 1)) *
          |Real.sin θ| ^ d)) =
        fun θ : ℝ ↦
          ((1 / 2 : ℝ) * (sphereSurfaceArea d / sphereSurfaceArea (d + 1))) *
            (g θ * |Real.sin θ| ^ d) := by
    ext θ
    ring
  rw [hfactor_rhs, intervalIntegral.integral_const_mul]
  suffices hsphere :
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
          g (circleAngleMap (by omega) x)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).toSphere =
        (1 / 2 : ℝ) * sphereSurfaceArea d *
          ∫ θ in (-Real.pi)..Real.pi, g θ * |Real.sin θ| ^ d by
    rw [hsphere]
    ring
  let i₁ : Fin (d + 2) := ⟨1, by omega⟩
  let j₁ : Fin (d + 1) := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin (d + 2)) := Equiv.swap (0 : Fin (d + 2)) (Fin.last (d + 1))
  have hσ_zero : σ.symm (0 : Fin (d + 2)) = Fin.last (d + 1) := by
    simp [σ]
  have hσ_one : σ.symm i₁ = i₁ := by
    have h01 : i₁ ≠ (0 : Fin (d + 2)) := by
      intro h
      have := congrArg Fin.val h
      simp [i₁] at this
    have hl1 : i₁ ≠ Fin.last (d + 1) := by
      intro h
      have := congrArg Fin.val h
      simp [i₁] at this
      omega
    simp [σ, Equiv.swap_apply_of_ne_of_ne h01 hl1]
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 → ℝ :=
    fun ξ ↦ g (Real.sign (ξ.1 i₁) * Real.arccos (ξ.1 (Fin.last (d + 1))))
  have hperm :
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
          g (circleAngleMap (by omega) x)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).toSphere =
        ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1, f ξ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).toSphere := by
    rw [← MeasureTheory.integral_toSphere_comp_piLpCongrLeft σ
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
        g (circleAngleMap (by omega) x))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [f, circleAngleMap_def, Subtype.map_coe, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply]
    change g (Real.sign (ξ.1 (σ.symm i₁)) * Real.arccos (ξ.1 (σ.symm 0))) =
      g (Real.sign (ξ.1 i₁) * Real.arccos (ξ.1 (Fin.last (d + 1))))
    rw [hσ_zero, hσ_one]
  rw [hperm]
  have hf_meas : Measurable f := by
    have hc1 :
        Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦ ξ.1 i₁) :=
      (continuous_euclidean_coord i₁).comp continuous_subtype_val
    have hc2 :
        Continuous
          (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
            ξ.1 (Fin.last (d + 1))) :=
      (continuous_euclidean_coord (Fin.last (d + 1))).comp continuous_subtype_val
    exact hg.measurable.comp
      ((measurable_real_sign.comp hc1.measurable).mul
        (Real.continuous_arccos.measurable.comp hc2.measurable))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hf_int : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin (d + 2)))).toSphere :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ξ ↦ hC _ (angle_mem_Icc_pi _ _))
  rw [MeasureTheory.integral_toSphere_fin_succ_real d hf_int]
  have hslice :
      ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ d *
          ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, f (sphereSlice η s)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
        ∫ s in (-Real.pi / 2)..(Real.pi / 2),
          Real.cos s ^ d * ((1 / 2 : ℝ) * sphereSurfaceArea d *
            (g (Real.pi / 2 - s) + g (-(Real.pi / 2 - s)))) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hlt : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    filter_upwards with s hs
    rw [Set.uIoc_of_le hlt] at hs
    by_cases hs_top : s = Real.pi / 2
    · subst hs_top
      simp [Real.cos_pi_div_two, zero_pow (by omega : d ≠ 0)]
    · have hs_lt : s < Real.pi / 2 := lt_of_le_of_ne hs.2 hs_top
      have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs_lt⟩
      have harccos : Real.arccos (Real.sin s) = Real.pi / 2 - s := by
        rw [← Real.cos_pi_div_two_sub]
        exact Real.arccos_cos (by linarith [hs.1, hs_lt]) (by linarith [hs.1, hs_lt])
      have hinner :
          ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, f (sphereSlice η s)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
            (1 / 2 : ℝ) * sphereSurfaceArea d *
              (g (Real.pi / 2 - s) + g (-(Real.pi / 2 - s))) := by
        have hcongr :
            (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ f (sphereSlice η s)) =
              fun η ↦ g (Real.sign (η.1 j₁) * (Real.pi / 2 - s)) := by
          ext η
          have hj_cast : j₁.castSucc = i₁ := rfl
          simp only [f, MeasureTheory.sphereSlice_last, ← hj_cast,
            MeasureTheory.sphereSlice_castSucc, harccos, sign_mul_of_pos hcos_pos]
        rw [hcongr, integral_toSphere_sign_mul j₁ g (Real.pi / 2 - s)]
      rw [hinner]
  rw [hslice]
  have hsub_int :
      ∫ s in (-Real.pi / 2)..(Real.pi / 2),
          Real.cos s ^ d * ((1 / 2 : ℝ) * sphereSurfaceArea d *
            (g (Real.pi / 2 - s) + g (-(Real.pi / 2 - s)))) =
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin θ ^ d * ((1 / 2 : ℝ) * sphereSurfaceArea d * (g θ + g (-θ))) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ Real.sin θ ^ d * ((1 / 2 : ℝ) * sphereSurfaceArea d * (g θ + g (-θ))))
      (Real.pi / 2) (a := -Real.pi / 2) (b := Real.pi / 2)
    have ha : Real.pi / 2 - Real.pi / 2 = 0 := by ring
    have hb : Real.pi / 2 - -Real.pi / 2 = Real.pi := by ring
    rw [ha, hb] at hcomp
    simpa only [Real.sin_pi_div_two_sub] using hcomp
  rw [hsub_int, integral_neg_pi_pi_mul_abs_sin_pow hg]
  have hfactor :
      (fun θ : ℝ ↦ Real.sin θ ^ d * ((1 / 2 : ℝ) * sphereSurfaceArea d * (g θ + g (-θ)))) =
        fun θ : ℝ ↦ ((1 / 2 : ℝ) * sphereSurfaceArea d) * (Real.sin θ ^ d * (g θ + g (-θ))) := by
    ext θ
    ring
  rw [hfactor, intervalIntegral.integral_const_mul]

end

end Papers.arxiv_2504_12374
