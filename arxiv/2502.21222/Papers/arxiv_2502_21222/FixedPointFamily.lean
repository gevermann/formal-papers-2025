module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gert Heckman, "Exercises on the Kepler
   ellipses through a fixed point in space, after Otto Laporte", arXiv:2502.21222,
   https://arxiv.org/abs/2502.21222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21222.HarmonicLaw

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Family of Kepler Ellipses Through a Fixed Point in Space

Formalization of the focus locus, eccentricity bounds, radial fall, and swept-region envelope in
Section 4 ("All Kepler ellipses through a fixed point", lines 321–365) of Gert Heckman,
*Exercises on the Kepler ellipses through a fixed point in space, after Otto Laporte*
(`arXiv:2502.21222v1`), on `EuclideanSpace ℝ (Fin 3)`.

Fixing negative energy $H < 0$ (major axis $2a = -k / H$) and a position
$\mathbf{r} \neq \mathbf{0}$ inside the fall circle ($0 < \lVert\mathbf{r}\rVert < 2a$), we
establish:

1. **Focus locus $\mathcal{T}$**: the second focus $\mathbf{t} = \mathrm{reflectedFocus}\ k\ H\
   \mathbf{r}\ \mathbf{p}$ lies on the sphere of center $\mathbf{r}$ and radius
   $2a - \lVert\mathbf{r}\rVert$, and conversely every non-collinear point $\mathbf{t}$ on this
   circle in an orbital plane $P \ni \mathbf{r}$ is realized as the second focus of an elliptical
   Kepler trajectory of energy $H$ passing through $\mathbf{r}$.
2. **Eccentricity bounds, extreme orbits, and finite-time radial fall**: for
   $\lVert\mathbf{r}\rVert \le a$, the eccentricity satisfies
   $e \ge 1 + 2 H \lVert\mathbf{r}\rVert / k = (a - \lVert\mathbf{r}\rVert)/a$, attained precisely
   when $\mathbf{r}$ is at perihelion and $\mathbf{r} - \mathbf{s}$ is at aphelion; the maximal
   eccentricity $e = 1$ corresponds to rectilinear fall from standstill at $\mathbf{s}$, reaching
   the origin in finite time $T / 2$ with diverging speed.
3. **Swept-region envelope $\mathcal{B}$**: the union of all Kepler ellipses of energy $H$ through
   $\mathbf{r}$ in a plane $P \ni \mathbf{r}$ equals the closed bifocal disk with foci $\mathbf{0}$
   and $\mathbf{r}$ and major axis $4a - \lVert\mathbf{r}\rVert$, bounded by the bifocal ellipse
   $\mathcal{B}$.

## Main declarations

* `Dynamics.reflectedFocus_mem_sphere`, `Dynamics.exists_keplerOrbit_reflectedFocus_eq`:
  second-focus locus $\mathcal{T}$ of center $\mathbf{r}$ and radius $2a - \lVert\mathbf{r}\rVert$.
* `Dynamics.keplerEccentricity_ge_abs_one_add`, `Dynamics.keplerEccentricity_ge_one_add_of_norm_le`,
  `Dynamics.keplerEccentricity_eq_one_add_iff`, `Dynamics.radialFallParam`,
  `Dynamics.radialFallOrbit`, `Dynamics.isKeplerSolution_radialFallOrbit`: minimal eccentricity
  $1 + 2Hr/k$ at perihelion $\mathbf{r}$ / aphelion $\mathbf{r} - \mathbf{s}$ and maximal
  eccentricity $e = 1$ radial fall from standstill in time $T / 2$.
* `Dynamics.mem_bifocalDisk_sweptEnvelope`, `Dynamics.mem_bifocalEllipse_sweptEnvelope_iff`,
  `Dynamics.iUnion_bifocalEllipse_eq_sweptDisk`: swept-region bifocal disk and outer boundary
  $\mathcal{B}$ with foci $\mathbf{0}, \mathbf{r}$ and major axis $4a - \lVert\mathbf{r}\rVert$.

## Source correspondence

* Section 4 (, lines 321–365 of
  `arXiv:2502.21222v1`):
  * Lines 334–339: `Dynamics.reflectedFocus_mem_sphere`,
    `Dynamics.exists_keplerOrbit_reflectedFocus_eq`.
  * Lines 339–344: `Dynamics.keplerEccentricity_ge_abs_one_add`,
    `Dynamics.keplerEccentricity_ge_one_add_of_norm_le`,
    `Dynamics.keplerEccentricity_eq_one_add_iff`, `Dynamics.radialFallParam`,
    `Dynamics.radialFallOrbit`, `Dynamics.isKeplerSolution_radialFallOrbit`.
  * Lines 353–365: `Dynamics.mem_bifocalDisk_sweptEnvelope`,
    `Dynamics.mem_bifocalEllipse_sweptEnvelope_iff`, `Dynamics.iUnion_bifocalEllipse_eq_sweptDisk`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_21222

open scoped InnerProductSpace Topology

namespace Dynamics

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Part 1: Locus of the Second Focus Through a Fixed Point -/

/-- For `0 ≤ μ`, `r ≠ 0`, and `H = keplerEnergy μ k r p < 0`, the reflected second focus
`reflectedFocus k H r p` lies on `Metric.sphere r (2 * a - ‖r‖)` where
`a = keplerSemiMajorAxis μ k r p`. -/
theorem reflectedFocus_mem_sphere {μ k : ℝ} {r p : ℝ³} (hμ : 0 ≤ μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    reflectedFocus k (keplerEnergy μ k r p) r p ∈
      Metric.sphere r (2 * keplerSemiMajorAxis μ k r p - ‖r‖) := by
  rw [Metric.mem_sphere, dist_eq_norm, norm_reflectedFocus_sub_self hμ hr hH,
    two_mul_keplerSemiMajorAxis]

private lemma exists_orthonormal_plane_basis {P : Submodule ℝ ℝ³}
    (hP : Module.finrank ℝ P = 2) {e₁ : ℝ³} (he₁P : e₁ ∈ P) (he₁_norm : ‖e₁‖ = 1) :
    ∃ e₂ : ℝ³, e₂ ∈ P ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      ∀ z ∈ P, z = ⟪z, e₁⟫_ℝ • e₁ + ⟪z, e₂⟫_ℝ • e₂ := by
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_pos (by omega)
  let b : OrthonormalBasis (Fin 2) ℝ P :=
    (stdOrthonormalBasis ℝ P).reindex (Fintype.equivFinOfCardEq (by simp [hP]))
  let e₁P : P := ⟨e₁, he₁P⟩
  let x : EuclideanSpace ℝ (Fin 2) := b.repr e₁P
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have hn : ‖x‖ ^ 2 = 1 := by
      calc
        ‖x‖ ^ 2 = ‖e₁‖ ^ 2 := by simp [x, e₁P]
        _ = 1 := by rw [he₁_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x 1, x 0]
  let e₂P : P := b.repr.symm y
  have hy_norm : ‖y‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg y) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linarith
  have he₂_norm : ‖(e₂P : ℝ³)‖ = 1 := by change ‖e₂P‖ = 1; simpa [e₂P] using hy_norm
  have hinner2 : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp; ring
  have he₁₂ : ⟪e₁, (e₂P : ℝ³)⟫_ℝ = 0 := by
    change ⟪e₁P, e₂P⟫_ℝ = 0
    rw [← b.repr.inner_map_map e₁P e₂P, b.repr.apply_symm_apply y, hinner2]
    change x 0 * (-x 1) + x 1 * x 0 = 0; ring
  refine ⟨e₂P.1, e₂P.2, he₂_norm, he₁₂, fun z hzP ↦ ?_⟩
  let zP : P := ⟨z, hzP⟩
  let u : EuclideanSpace ℝ (Fin 2) := b.repr zP
  have hze₁ : ⟪z, e₁⟫_ℝ = u 0 * x 0 + u 1 * x 1 := by
    change ⟪zP, e₁P⟫_ℝ = _
    rw [← b.repr.inner_map_map zP e₁P, hinner2]
  have hze₂ : ⟪z, (e₂P : ℝ³)⟫_ℝ = -u 0 * x 1 + u 1 * x 0 := by
    change ⟪zP, e₂P⟫_ℝ = _
    rw [← b.repr.inner_map_map zP e₂P, b.repr.apply_symm_apply y, hinner2]
    change u 0 * (-x 1) + u 1 * x 0 = _; ring
  have hu_eq : u = ⟪z, e₁⟫_ℝ • x + ⟪z, (e₂P : ℝ³)⟫_ℝ • y := by
    ext i; fin_cases i
    · change u 0 = ⟪z, e₁⟫_ℝ * x 0 + ⟪z, (e₂P : ℝ³)⟫_ℝ * (-x 1)
      rw [hze₁, hze₂]; linear_combination -(u 0) * hx_sq
    · change u 1 = ⟪z, e₁⟫_ℝ * x 1 + ⟪z, (e₂P : ℝ³)⟫_ℝ * x 0
      rw [hze₁, hze₂]; linear_combination -(u 1) * hx_sq
  have hzP_eq : zP = ⟪z, e₁⟫_ℝ • e₁P + ⟪z, (e₂P : ℝ³)⟫_ℝ • e₂P := by
    apply b.repr.injective
    rw [map_add, map_smul, map_smul, b.repr.apply_symm_apply]
    exact hu_eq
  exact congrArg Subtype.val hzP_eq

private lemma hasDerivAt_planeFrameOrbit {μ k a c : ℝ} {e₁ e₂ : ℝ³} (hμ : 0 < μ) (hk : 0 < k)
    (hc : 0 ≤ c) (hca : c < a) (he₁_norm : ‖e₁‖ = 1) (he₂_norm : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) :
    let q : ℝ → ℝ³ := fun t ↦
      let E := eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)
      (a * Real.cos E - c) • e₁ + (Real.sqrt (a ^ 2 - c ^ 2) * Real.sin E) • e₂
    IsKeplerSolution μ k q Set.univ ∧
    (∀ t : ℝ, ‖q t‖ =
      a - c * Real.cos (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t))) ∧
    (∀ t : ℝ,
      let ω := Real.sqrt (k / (μ * a ^ 3))
      let E := eccentricAnomaly (c / a) (ω * t)
      deriv q t =
        (-a ^ 2 * ω * Real.sin E / (a - c * Real.cos E)) • e₁ +
          (a * Real.sqrt (a ^ 2 - c ^ 2) * ω * Real.cos E / (a - c * Real.cos E)) • e₂) := by
  intro q
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have hnorm_q : ∀ t : ℝ, ‖q t‖ =
      a - c * Real.cos (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)) := fun t ↦ by
    have hnorm3 := norm_keplerEllipticOrbit (μ := μ) (k := k) hc hca t
    have hsq3 : ‖keplerEllipticOrbit μ k a c t‖ ^ 2 =
        (a - c * Real.cos (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t))) ^ 2 := by
      rw [hnorm3]
    rw [keplerEllipticOrbit_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.norm_eq_abs, sq_abs] at hsq3
    norm_num at hsq3
    have hpos : 0 <
        a - c * Real.cos (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)) := by
      rw [← hnorm3]
      exact (isKeplerSolution_keplerEllipticOrbit hμ hk hc hca).isNewtonSolution.norm_pos
        (Set.mem_univ t)
    refine (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp ?_
    dsimp [q]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₁_norm,
      he₂_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      he₁₂]
    linarith
  have hd1 : ∀ t : ℝ,
      let ω := Real.sqrt (k / (μ * a ^ 3))
      let E := eccentricAnomaly (c / a) (ω * t)
      HasDerivAt q
        ((-a ^ 2 * ω * Real.sin E / (a - c * Real.cos E)) • e₁ +
          (a * Real.sqrt (a ^ 2 - c ^ 2) * ω * Real.cos E / (a - c * Real.cos E)) • e₂) t := by
    intro t
    have h3 := hasDerivAt_keplerEllipticOrbit (μ := μ) (k := k) hc hca t
    have hcomp0 : HasDerivAt (fun s ↦ (keplerEllipticOrbit μ k a c s).ofLp 0)
        (-a ^ 2 * Real.sqrt (k / (μ * a ^ 3)) *
          Real.sin (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)) /
          (a - c * Real.cos (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)))) t := by
      have h0 := (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t h3
      simpa only [Function.comp_def, PiLp.proj_apply, keplerEllipticOrbit_def, Fin.isValue,
        Matrix.cons_val_zero] using h0
    have hcomp1 : HasDerivAt (fun s ↦ (keplerEllipticOrbit μ k a c s).ofLp 1)
        (a * Real.sqrt (a ^ 2 - c ^ 2) * Real.sqrt (k / (μ * a ^ 3)) *
          Real.cos (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)) /
          (a - c * Real.cos (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)))) t := by
      have h1 := (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t h3
      dsimp only [Function.comp_def, PiLp.proj_apply, keplerEllipticOrbit_def, Fin.isValue,
        Matrix.cons_val_one, Matrix.vecHead] at h1
      exact h1
    have hq_eq : q = fun s ↦
        (keplerEllipticOrbit μ k a c s).ofLp 0 • e₁ +
          (keplerEllipticOrbit μ k a c s).ofLp 1 • e₂ := by
      ext s; dsimp [q, keplerEllipticOrbit_def]
    rw [hq_eq]
    exact (hcomp0.smul_const e₁).add (hcomp1.smul_const e₂)
  refine ⟨fun t _ ↦ ?_, hnorm_q, fun t ↦ (hd1 t).deriv⟩
  have hr_pos : 0 < ‖q t‖ := by
    rw [hnorm_q t, ← norm_keplerEllipticOrbit (μ := μ) (k := k) hc hca t]
    exact (isKeplerSolution_keplerEllipticOrbit hμ hk hc hca).isNewtonSolution.norm_pos
      (Set.mem_univ t)
  have hd_fun : deriv q = fun s ↦
      (deriv (keplerEllipticOrbit μ k a c) s).ofLp 0 • e₁ +
        (deriv (keplerEllipticOrbit μ k a c) s).ofLp 1 • e₂ := by
    ext s
    rw [(hd1 s).deriv, (hasDerivAt_keplerEllipticOrbit (μ := μ) (k := k) hc hca s).deriv]
    simp
  have h3_2 := hasDerivAt_deriv_keplerEllipticOrbit hμ hk hc hca t
  have hcomp0_2 : HasDerivAt (fun s ↦ (deriv (keplerEllipticOrbit μ k a c) s).ofLp 0)
      ((-(k / (μ * ‖keplerEllipticOrbit μ k a c t‖ ^ 3)) •
        keplerEllipticOrbit μ k a c t).ofLp 0) t :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t h3_2
  have hcomp1_2 : HasDerivAt (fun s ↦ (deriv (keplerEllipticOrbit μ k a c) s).ofLp 1)
      ((-(k / (μ * ‖keplerEllipticOrbit μ k a c t‖ ^ 3)) •
        keplerEllipticOrbit μ k a c t).ofLp 1) t :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t h3_2
  have hd2 : HasDerivAt (deriv q) (-(k / (μ * ‖q t‖ ^ 3)) • q t) t := by
    rw [hd_fun]
    refine ((hcomp0_2.smul_const e₁).add (hcomp1_2.smul_const e₂)).congr_deriv ?_
    have hn_eq : ‖keplerEllipticOrbit μ k a c t‖ = ‖q t‖ :=
      (norm_keplerEllipticOrbit (μ := μ) (k := k) hc hca t).trans (hnorm_q t).symm
    rw [hn_eq]
    dsimp only [q, keplerEllipticOrbit_def]
    simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    module
  refine ⟨norm_pos_iff.mp hr_pos, (hd1 t).differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd2.deriv, keplerForceField_apply, smul_smul]
  congr 1; field_simp [hμ.ne', hr_pos.ne']

/-- **Converse locus realization for $\mathcal{T}$.** In any two-dimensional plane `P` containing
`r` (`0 < ‖r‖ < 2 * a`, `a = -k / (2 * H)` with `0 < μ`, `0 < k`, `H < 0`), every non-collinear
point `t ∈ P ∩ Metric.sphere r (2 * a - ‖r‖)` (`t ≠ 0`, `r × t ≠ 0`) is the reflected second
focus of a global elliptical Kepler trajectory in `P` of energy `H` passing through `r`. -/
theorem exists_keplerOrbit_reflectedFocus_eq {μ k H : ℝ} (hμ : 0 < μ) (hk : 0 < k) (hH : H < 0)
    (P : Submodule ℝ ℝ³) (hP : Module.finrank ℝ P = 2) {r t : ℝ³} (hrP : r ∈ P) (hr0 : r ≠ 0)
    (hr_lt : ‖r‖ < 2 * (-k / (2 * H))) (htP : t ∈ P)
    (ht_sph : t ∈ Metric.sphere r (2 * (-k / (2 * H)) - ‖r‖))
    (ht0 : t ≠ 0) (hrt_nc : EuclideanSpace.cross3 r t ≠ 0) :
    ∃ (q : ℝ → ℝ³) (t₀ : ℝ),
      IsKeplerSolution μ k q Set.univ ∧
      q t₀ = r ∧
      (∀ s : ℝ, q s ∈ P) ∧
      angularMomentumVec (q t₀) (momentumVec μ (deriv q t₀)) ≠ 0 ∧
      keplerEnergy μ k (q t₀) (momentumVec μ (deriv q t₀)) = H ∧
      reflectedFocus k H (q t₀) (momentumVec μ (deriv q t₀)) = t := by
  set a : ℝ := -k / (2 * H)
  have ha_pos : 0 < a := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have htr_pos : 0 < 2 * a - ‖r‖ := sub_pos.mpr hr_lt
  have htr_norm : ‖t - r‖ = 2 * a - ‖r‖ := by simpa [Metric.mem_sphere, dist_eq_norm] using ht_sph
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have ht_lt_2a : ‖t‖ < 2 * a := by
    have hle : ‖t‖ ≤ ‖t - r‖ + ‖r‖ := by simpa using norm_add_le (t - r) r
    have hne : ‖t‖ ≠ ‖t - r‖ + ‖r‖ := by
      intro heq
      have hsr := norm_add_eq_iff_real.mp (show ‖(t - r) + r‖ = ‖t - r‖ + ‖r‖ by
        rw [sub_add_cancel, heq])
      have hcr : EuclideanSpace.cross3 r t = 0 := by
        have h1 : EuclideanSpace.cross3 r (‖r‖ • (t - r) - ‖t - r‖ • r) = 0 := by
          rw [hsr, sub_self, EuclideanSpace.cross3_zero_right]
        rw [EuclideanSpace.cross3_sub_right, EuclideanSpace.cross3_smul_right,
          EuclideanSpace.cross3_smul_right, EuclideanSpace.cross3_sub_right,
          EuclideanSpace.cross3_self, sub_zero, smul_zero,
          sub_zero, smul_eq_zero] at h1
        exact h1.resolve_left (norm_ne_zero_iff.mpr hr0)
      exact hrt_nc hcr
    linarith [lt_of_le_of_ne hle hne, htr_pos]
  set c : ℝ := ‖t‖ / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hca : c < a := by dsimp [c]; linarith
  set b : ℝ := Real.sqrt (a ^ 2 - c ^ 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr ((sq_lt_sq₀ hc_pos.le ha_pos.le).mpr hca))
  have hb_sq : b ^ 2 = a ^ 2 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  set e₁ : ℝ³ := -(1 / (2 * c)) • t
  have he₁P : e₁ ∈ P := by dsimp [e₁]; exact P.smul_mem (-(1 / (2 * c))) htP
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]
    rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (one_div_pos.mpr (by linarith)),
      show 1 / (2 * c) * ‖t‖ = ‖t‖ / (2 * c) by ring, div_eq_one_iff_eq (by linarith)]
    dsimp [c]; ring
  have ht_eq_e₁ : t = -(2 * c) • e₁ := by
    dsimp [e₁]
    rw [smul_smul, show -(2 * c) * -(1 / (2 * c)) = 1 by field_simp [hc_pos.ne'], one_smul]
  have ha_H : -k / (2 * a) = H := by dsimp [a]; field_simp [hH.ne]
  have ha_H_mul : 2 * a * H = -k := by
    have h := ha_H; rw [div_eq_iff (mul_ne_zero two_ne_zero ha_pos.ne')] at h; linarith
  clear_value a c b e₁
  obtain ⟨e₂, he₂P, he₂_norm, he₁₂, hdecomp⟩ := exists_orthonormal_plane_basis hP he₁P he₁_norm
  set x : ℝ := ⟪r, e₁⟫_ℝ; set y : ℝ := ⟪r, e₂⟫_ℝ
  have hr_xy : r = x • e₁ + y • e₂ := hdecomp r hrP
  clear_value x y
  have hd_sum : ‖r - t‖ + ‖r‖ = 2 * a := by rw [norm_sub_rev, htr_norm]; ring
  have hd₁_sq : ‖r - t‖ ^ 2 = ((x + c) + c) ^ 2 + y ^ 2 := by
    have hdiff : r - t = ((x + c) + c) • e₁ + y • e₂ := by
      rw [hr_xy, ht_eq_e₁, neg_smul, sub_neg_eq_add, add_right_comm, ← add_smul]
      congr 2; ring
    rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₁_norm, he₂_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, he₁₂]
    ring
  have hd₂_sq : ‖r‖ ^ 2 = ((x + c) - c) ^ 2 + y ^ 2 := by
    conv_lhs => rw [hr_xy]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₁_norm, he₂_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, he₁₂]
    ring
  have had₁ : a * ‖r - t‖ = a ^ 2 + c * (x + c) := by
    have h2 : ‖r‖ ^ 2 = (2 * a - ‖r - t‖) ^ 2 := by rw [show ‖r‖ = 2 * a - ‖r - t‖ by linarith]
    linarith [hd₁_sq, hd₂_sq, h2]
  have huv_r : ((x + c) / a) ^ 2 + (y / b) ^ 2 = 1 := by
    have hsq_eq : a ^ 2 * ‖r - t‖ ^ 2 = (a ^ 2 + c * (x + c)) ^ 2 := by
      linear_combination (a * ‖r - t‖ + a ^ 2 + c * (x + c)) * had₁
    rw [hd₁_sq] at hsq_eq
    have hpoly : b ^ 2 * (x + c) ^ 2 + a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2 := by
      linear_combination hsq_eq + ((x + c) ^ 2 - a ^ 2) * hb_sq
    field_simp [ha_pos.ne', hb_pos.ne']; linarith
  have hu_le : |(x + c) / a| ≤ 1 := by
    have h1 : ((x + c) / a) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (y / b)]
    simpa using sq_le_sq.mp h1
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu_le
  have hv_sq : Real.sqrt (1 - ((x + c) / a) ^ 2) = |y / b| := by
    rw [show 1 - ((x + c) / a) ^ 2 = (y / b) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  obtain ⟨E₀, hcos₀, hsin₀⟩ : ∃ E₀ : ℝ, Real.cos E₀ = (x + c) / a ∧ Real.sin E₀ = y / b := by
    rcases le_or_gt 0 (y / b) with hyb | hyb
    · refine ⟨Real.arccos ((x + c) / a), Real.cos_arccos hu1 hu2, ?_⟩
      rw [Real.sin_arccos, hv_sq, abs_of_nonneg hyb]
    · refine ⟨-Real.arccos ((x + c) / a), by rw [Real.cos_neg, Real.cos_arccos hu1 hu2], ?_⟩
      rw [Real.sin_neg, Real.sin_arccos, hv_sq, abs_of_neg hyb, neg_neg]
  set ω : ℝ := Real.sqrt (k / (μ * a ^ 3))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hω_sq : ω ^ 2 = k / (μ * a ^ 3) := Real.sq_sqrt (by positivity)
  set M₀ : ℝ := keplerMeanAnomalyFn (c / a) E₀
  set t₀ : ℝ := M₀ / ω
  have he_abs : |c / a| < 1 := by
    rw [abs_of_pos (div_pos hc_pos ha_pos), div_lt_one ha_pos]; exact hca
  obtain ⟨hq_sol, hq_norm, hq_deriv⟩ :=
    hasDerivAt_planeFrameOrbit (e₁ := e₁) (e₂ := e₂) hμ hk hc_pos.le hca he₁_norm he₂_norm he₁₂
  set q : ℝ → ℝ³ := fun s ↦
    let E := eccentricAnomaly (c / a) (ω * s)
    (a * Real.cos E - c) • e₁ + (Real.sqrt (a ^ 2 - c ^ 2) * Real.sin E) • e₂
  have hE₀_eq : eccentricAnomaly (c / a) (ω * t₀) = E₀ := by
    dsimp [t₀]
    rw [mul_div_cancel₀ _ hω_pos.ne']
    exact eccentricAnomaly_keplerMeanAnomalyFn he_abs E₀
  have hqt₀ : q t₀ = r := by
    dsimp [q]; rw [hE₀_eq, hcos₀, hsin₀, mul_div_cancel₀ _ ha_pos.ne', add_sub_cancel_right,
      show Real.sqrt (a ^ 2 - c ^ 2) = b from (Real.sqrt_eq_iff_mul_self_eq_of_pos hb_pos).mpr
        (by linarith [hb_sq]), mul_div_cancel₀ _ hb_pos.ne', ← hr_xy]
  have hqP : ∀ s : ℝ, q s ∈ P := fun s ↦ P.add_mem (P.smul_mem _ he₁P) (P.smul_mem _ he₂P)
  have hq_deriv' : ∀ t : ℝ,
      have E := eccentricAnomaly (c / a) (ω * t)
      deriv q t =
        (-a ^ 2 * ω * Real.sin E / (a - c * Real.cos E)) • e₁ +
          (a * b * ω * Real.cos E / (a - c * Real.cos E)) • e₂ := by
    intro t
    have h1 := hq_deriv t
    dsimp only at h1 ⊢
    rw [show Real.sqrt (a ^ 2 - c ^ 2) = b from
      (Real.sqrt_eq_iff_mul_self_eq_of_pos hb_pos).mpr (by linarith [hb_sq])] at h1
    exact h1
  have hq_norm' : ∀ t : ℝ, ‖q t‖ = a - c * Real.cos (eccentricAnomaly (c / a) (ω * t)) := hq_norm
  clear_value ω M₀ t₀ q
  set p₀ : ℝ³ := momentumVec μ (deriv q t₀)
  have hp₀_def : p₀ = momentumVec μ (deriv q t₀) := rfl
  clear_value p₀
  have hp₀_eq : p₀ =
      (μ * (-a ^ 2 * ω * Real.sin E₀ / (a - c * Real.cos E₀))) • e₁ +
        (μ * (a * b * ω * Real.cos E₀ / (a - c * Real.cos E₀))) • e₂ := by
    rw [hp₀_def, momentumVec_apply, hq_deriv' t₀, hE₀_eq, smul_add, smul_smul, smul_smul]
  have hden0 : a - c * Real.cos E₀ ≠ 0 := by
    have h1 : 0 < a - c * Real.cos E₀ := by nlinarith [Real.cos_le_one E₀]
    exact h1.ne'
  have hx_eq : x = a * Real.cos E₀ - c := by rw [hcos₀]; field_simp [ha_pos.ne']; ring
  have hy_eq : y = b * Real.sin E₀ := by rw [hsin₀]; field_simp [hb_pos.ne']
  have hL_cross : angularMomentumVec r p₀ =
      (μ * a * b * ω) • EuclideanSpace.cross3 e₁ e₂ := by
    rw [angularMomentumVec_apply, hr_xy, hp₀_eq, EuclideanSpace.cross3_add_left,
      EuclideanSpace.cross3_add_right, EuclideanSpace.cross3_add_right,
      EuclideanSpace.cross3_smul_left, EuclideanSpace.cross3_smul_right,
      EuclideanSpace.cross3_smul_left, EuclideanSpace.cross3_smul_right,
      EuclideanSpace.cross3_smul_left, EuclideanSpace.cross3_smul_right,
      EuclideanSpace.cross3_smul_left, EuclideanSpace.cross3_smul_right,
      EuclideanSpace.cross3_self, EuclideanSpace.cross3_self,
      EuclideanSpace.cross3_anticomm e₂ e₁, smul_zero, smul_zero, smul_zero, smul_zero,
      zero_add, add_zero, smul_neg, smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg,
      ← sub_smul]
    congr 1; rw [hx_eq, hy_eq]
    have hpyth := Real.cos_sq_add_sin_sq E₀
    generalize hd : a - c * Real.cos E₀ = d at hden0 ⊢
    field_simp [hden0]; rw [← hd]
    linear_combination a * hpyth
  have hcross12_norm : ‖EuclideanSpace.cross3 e₁ e₂‖ = 1 := by
    rw [EuclideanSpace.norm_cross3_of_inner_eq_zero he₁₂, he₁_norm, he₂_norm, mul_one]
  have hL_ne : angularMomentumVec (q t₀) (momentumVec μ (deriv q t₀)) ≠ 0 := by
    rw [hqt₀, ← hp₀_def, hL_cross, smul_ne_zero_iff]
    refine ⟨by positivity, fun h0 ↦ ?_⟩
    rw [h0, norm_zero] at hcross12_norm; norm_num at hcross12_norm
  have hr_norm_E : ‖r‖ = a - c * Real.cos E₀ := by
    have h1 := hq_norm' t₀; rwa [hqt₀, hE₀_eq] at h1
  have hω_lin : μ * a ^ 3 * ω ^ 2 = k := by rw [hω_sq]; field_simp [hμ.ne', ha_pos.ne']
  have hH_eq : keplerEnergy μ k (q t₀) (momentumVec μ (deriv q t₀)) = H := by
    rw [hqt₀, ← hp₀_def]
    have hp_sq : ‖p₀‖ ^ 2 = (μ * a * ω) ^ 2 * (a + c * Real.cos E₀) / (a - c * Real.cos E₀) := by
      rw [hp₀_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₁_norm, he₂_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, he₁₂]
      have hpyth := Real.cos_sq_add_sin_sq E₀
      generalize hd : a - c * Real.cos E₀ = d at hden0 ⊢
      field_simp [hden0]; rw [← hd]
      linear_combination Real.cos E₀ ^ 2 * hb_sq + a ^ 2 * hpyth
    rw [keplerEnergy_apply, hp_sq, hr_norm_E]
    have h1 : (μ * a * ω) ^ 2 * (a + c * Real.cos E₀) / (a - c * Real.cos E₀) / (2 * μ) -
        k / (a - c * Real.cos E₀) = -k / (2 * a) := by
      generalize hd : a - c * Real.cos E₀ = d at hden0 ⊢
      field_simp [hμ.ne', ha_pos.ne', hden0]; rw [← hd]
      linear_combination (a + c * Real.cos E₀) * hω_lin
    exact h1.trans ha_H
  have ht_foc : reflectedFocus k H (q t₀) (momentumVec μ (deriv q t₀)) = t := by
    rw [hqt₀, ← hp₀_def]
    have hHr : keplerEnergy μ k r p₀ = H := by rw [← hqt₀, hp₀_def]; exact hH_eq
    have hLr : angularMomentumVec r p₀ ≠ 0 := by rw [← hqt₀, hp₀_def]; exact hL_ne
    rw [← hHr, reflectedFocus_eq_lenzVec_div_of_angularMomentumVec_ne_zero hμ.ne' hLr
      (hHr.symm ▸ hH.ne), hHr, lenzVec_apply, hL_cross]
    have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
    have h22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
    have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁₂
    have hc1 : EuclideanSpace.cross3 e₁ (EuclideanSpace.cross3 e₁ e₂) = -e₂ := by
      rw [EuclideanSpace.cross3_cross3, h11, he₁₂, one_smul, zero_smul, zero_sub]
    have hc2 : EuclideanSpace.cross3 e₂ (EuclideanSpace.cross3 e₁ e₂) = e₁ := by
      rw [EuclideanSpace.cross3_cross3, h21, h22, one_smul, zero_smul, sub_zero]
    generalize hn : EuclideanSpace.cross3 e₁ e₂ = n at hc1 hc2 ⊢
    rw [hp₀_eq, hr_norm_E, hr_xy, EuclideanSpace.cross3_add_left, EuclideanSpace.cross3_smul_left,
      EuclideanSpace.cross3_smul_right, hc1, EuclideanSpace.cross3_smul_left,
      EuclideanSpace.cross3_smul_right, hc2, smul_add, hx_eq, hy_eq, ht_eq_e₁]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    rw [← ha_H]
    field_simp [hμ.ne', hk.ne', ha_pos.ne', hH.ne, hden0]
    linear_combination
      (-(a * b * Real.sin E₀ * e₂.ofLp i +
        (a ^ 2 - c ^ 2) * Real.cos E₀ * e₁.ofLp i)) * hω_lin -
      μ * a ^ 3 * ω ^ 2 * Real.cos E₀ * e₁.ofLp i * hb_sq
  exact ⟨q, t₀, hq_sol, hqt₀, hqP, hL_ne, hH_eq, ht_foc⟩

/-! ### Part 2: Eccentricity Bounds, Perihelion/Aphelion, and Half-Period Radial Fall -/

/-- **General eccentricity lower bound through `r`.** For `0 < μ`, `r ≠ 0`, and
`H = keplerEnergy μ k r p < 0`, the eccentricity satisfies `|1 + 2 * H * ‖r‖ / k| ≤ e`. -/
theorem keplerEccentricity_ge_abs_one_add {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    |1 + 2 * keplerEnergy μ k r p * ‖r‖ / k| ≤ keplerEccentricity μ k r p := by
  have hk : 0 < k := gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH
  have ha : 0 < keplerSemiMajorAxis μ k r p := keplerSemiMajorAxis_pos hμ.le hr hH
  have h2a : 2 * keplerSemiMajorAxis μ k r p = -k / keplerEnergy μ k r p :=
    two_mul_keplerSemiMajorAxis μ k r p
  have htri : |2 * keplerSemiMajorAxis μ k r p - 2 * ‖r‖| ≤
      2 * keplerFocalHalfDist μ k r p := by
    have h1 : |‖(1 / (μ * keplerEnergy μ k r p)) • lenzVec μ k r p - r‖ - ‖r‖| ≤
        ‖(1 / (μ * keplerEnergy μ k r p)) • lenzVec μ k r p‖ := by
      simpa [norm_neg] using
        abs_norm_sub_norm_le ((1 / (μ * keplerEnergy μ k r p)) • lenzVec μ k r p - r) (-r)
    rw [norm_lenzVec_div_sub_self hμ hr hH, ← h2a,
      show 2 * keplerSemiMajorAxis μ k r p - ‖r‖ - ‖r‖ =
        2 * keplerSemiMajorAxis μ k r p - 2 * ‖r‖ by ring,
      norm_smul, Real.norm_eq_abs,
      abs_of_neg (one_div_neg.mpr (mul_neg_of_pos_of_neg hμ hH)),
      show -(1 / (μ * keplerEnergy μ k r p)) * ‖lenzVec μ k r p‖ =
        2 * keplerFocalHalfDist μ k r p by
        rw [keplerFocalHalfDist_apply]; field_simp [hμ.ne', hH.ne]] at h1
    exact h1
  rw [keplerEccentricity_eq_div hμ hr hH, le_div_iff₀ ha,
    show |1 + 2 * keplerEnergy μ k r p * ‖r‖ / k| * keplerSemiMajorAxis μ k r p =
      |(1 + 2 * keplerEnergy μ k r p * ‖r‖ / k) * keplerSemiMajorAxis μ k r p| by
      rw [abs_mul, abs_of_pos ha]]
  have hid : 2 * ((1 + 2 * keplerEnergy μ k r p * ‖r‖ / k) * keplerSemiMajorAxis μ k r p) =
      2 * keplerSemiMajorAxis μ k r p - 2 * ‖r‖ := by
    set E := keplerEnergy μ k r p
    have hE : E ≠ 0 := hH.ne
    have ha_def : keplerSemiMajorAxis μ k r p = -k / (2 * E) := keplerSemiMajorAxis_apply μ k r p
    rw [ha_def]
    field_simp [hk.ne', hE]
    ring
  rw [← hid, abs_mul, abs_of_pos zero_lt_two] at htri
  linarith

/-- **Minimal eccentricity `e ≥ 1 + 2 * H * ‖r‖ / k` for `‖r‖ ≤ a`.** -/
theorem keplerEccentricity_ge_one_add_of_norm_le {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) (_hle : ‖r‖ ≤ keplerSemiMajorAxis μ k r p) :
    1 + 2 * keplerEnergy μ k r p * ‖r‖ / k ≤ keplerEccentricity μ k r p :=
  (le_abs_self _).trans (keplerEccentricity_ge_abs_one_add hμ hr hH)

/-- **Perihelion and aphelion at minimal eccentricity.** For `0 < μ`, `r ≠ 0`, `p ≠ 0`, `H < 0`,
and `‖r‖ < a`, the minimal eccentricity `e = 1 + 2 * H * ‖r‖ / k` is attained if and only if
`t = r - ((2 * a - ‖r‖) / ‖r‖) • r`, in which case `r` is the perihelion and `r - s` is the
aphelion of the orbital ellipse. -/
theorem keplerEccentricity_eq_one_add_iff {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hp : p ≠ 0) (hH : keplerEnergy μ k r p < 0) (hlt : ‖r‖ < keplerSemiMajorAxis μ k r p) :
    let H := keplerEnergy μ k r p
    let a := keplerSemiMajorAxis μ k r p
    let s := fallCircleProj k H r
    let t := reflectedFocus k H r p
    (keplerEccentricity μ k r p = 1 + 2 * H * ‖r‖ / k ↔ t = r - ((2 * a - ‖r‖) / ‖r‖) • r) ∧
    (keplerEccentricity μ k r p = 1 + 2 * H * ‖r‖ / k →
      r = EuclideanGeometry.bifocalPerihelion 0 t a ∧
      r - s = EuclideanGeometry.bifocalAphelion 0 t a) := by
  intro H a s t
  have hk : 0 < k := gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH
  have ha_pos : 0 < a := keplerSemiMajorAxis_pos hμ.le hr hH
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have ht_sub : ‖t - r‖ = 2 * a - ‖r‖ := by
    dsimp [t]; rw [norm_reflectedFocus_sub_self hμ.le hr hH, two_mul_keplerSemiMajorAxis]
  have h1add : 1 + 2 * H * ‖r‖ / k = (a - ‖r‖) / a := by
    set E := keplerEnergy μ k r p
    have hE : E ≠ 0 := hH.ne
    have ha_def : a = -k / (2 * E) := keplerSemiMajorAxis_apply μ k r p
    change 1 + 2 * E * ‖r‖ / k = (a - ‖r‖) / a
    rw [ha_def]
    field_simp [hk.ne', hE]
    ring
  have h2c : ‖t‖ = 2 * keplerFocalHalfDist μ k r p :=
    (two_mul_keplerFocalHalfDist_eq_norm_reflectedFocus hμ hr hp hH).symm
  have he_iff : keplerEccentricity μ k r p = 1 + 2 * H * ‖r‖ / k ↔ ‖t‖ = 2 * a - 2 * ‖r‖ := by
    rw [keplerEccentricity_eq_div hμ hr hH, h1add, div_eq_div_iff ha_pos.ne' ha_pos.ne']
    constructor
    · intro h; linarith [mul_right_cancel₀ ha_pos.ne' h]
    · intro h
      have h1 : 2 * keplerFocalHalfDist μ k r p * a = (2 * a - 2 * ‖r‖) * a := by rw [← h2c, h]
      linarith
  have hsub_one : ∀ c : ℝ, r - c • r = (1 - c) • r := fun c ↦ by rw [sub_smul, one_smul]
  have hvec_iff : ‖t‖ = 2 * a - 2 * ‖r‖ ↔ t = r - ((2 * a - ‖r‖) / ‖r‖) • r := by
    constructor
    · intro htn
      have hsr := norm_add_eq_iff_real.mp (show ‖r + (-t)‖ = ‖r‖ + ‖-t‖ by
        rw [← sub_eq_add_neg, norm_sub_rev, norm_neg, ht_sub, htn]; ring)
      rw [norm_neg, smul_neg] at hsr
      have hrt : ‖r‖ • t = -(‖t‖ • r) := calc
        ‖r‖ • t = -(-(‖r‖ • t)) := (neg_neg _).symm
        _ = -(‖t‖ • r) := by rw [← hsr]
      have ht_col : t = -((‖t‖ / ‖r‖) • r) := by
        apply smul_right_injective ℝ³ hr_pos.ne'; dsimp only
        rw [smul_neg, hrt, smul_smul, mul_div_cancel₀ _ hr_pos.ne']
      rw [ht_col, htn, hsub_one, ← neg_smul]
      congr 1; field_simp [hr_pos.ne']; ring
    · intro ht_eq
      rw [ht_eq, hsub_one]
      have hcoeff : 1 - (2 * a - ‖r‖) / ‖r‖ = (2 * ‖r‖ - 2 * a) / ‖r‖ := by
        field_simp [hr_pos.ne']; ring
      rw [hcoeff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr_pos, abs_of_neg (by linarith),
        div_mul_cancel₀ _ hr_pos.ne']
      ring
  refine ⟨he_iff.trans hvec_iff, fun heq ↦ ?_⟩
  have ht_eq : t = r - ((2 * a - ‖r‖) / ‖r‖) • r := (he_iff.trans hvec_iff).mp heq
  have htn : ‖t‖ = 2 * a - 2 * ‖r‖ := he_iff.mp heq
  have hsub_r : r - ((2 * a - ‖r‖) / ‖r‖) • r = (-((2 * a - 2 * ‖r‖) / ‖r‖)) • r := by
    rw [hsub_one]
    congr 1; field_simp [hr_pos.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [EuclideanGeometry.bifocalPerihelion_def, dist_zero_left, htn]
    simp only [zero_sub]
    have hcoeff : (a - (2 * a - 2 * ‖r‖) / 2) / (2 * a - 2 * ‖r‖) =
        ‖r‖ / (2 * a - 2 * ‖r‖) := by ring
    rw [hcoeff, ht_eq, hsub_r, sub_zero, smul_smul]
    have hne : 2 * a - 2 * ‖r‖ ≠ 0 := by linarith
    have hmul : (‖r‖ / (2 * a - 2 * ‖r‖)) * (-((2 * a - 2 * ‖r‖) / ‖r‖)) = -1 := by
      rw [mul_neg, div_mul_div_comm, mul_comm ‖r‖, div_self (mul_ne_zero hne hr_pos.ne')]
    rw [hmul, neg_one_smul, neg_neg]
  · rw [EuclideanGeometry.bifocalAphelion_def, dist_zero_left, htn]
    simp only [zero_add]
    have hcoeff : (a + (2 * a - 2 * ‖r‖) / 2) / (2 * a - 2 * ‖r‖) =
        (2 * a - ‖r‖) / (2 * a - 2 * ‖r‖) := by ring
    rw [hcoeff, ht_eq, hsub_r, sub_zero, smul_smul]
    have hne : 2 * a - 2 * ‖r‖ ≠ 0 := by linarith
    have hmul : ((2 * a - ‖r‖) / (2 * a - 2 * ‖r‖)) * (-((2 * a - 2 * ‖r‖) / ‖r‖)) =
        -((2 * a - ‖r‖) / ‖r‖) := by
      rw [mul_neg, div_mul_div_comm, mul_comm (2 * a - 2 * ‖r‖) ‖r‖, mul_div_mul_right _ _ hne]
    rw [hmul, neg_smul]
    dsimp [s, a, H]
    ext i
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr_pos.ne', hH.ne]
    ring

/-- Radial-fall mean-anomaly function `θ ↦ θ + sin θ`. -/
noncomputable def radialFallMeanFn (θ : ℝ) : ℝ := θ + Real.sin θ

theorem radialFallMeanFn_def (θ : ℝ) : radialFallMeanFn θ = θ + Real.sin θ := rfl

private lemma hasDerivAt_radialFallMeanFn (θ : ℝ) :
    HasDerivAt radialFallMeanFn (1 + Real.cos θ) θ := by
  have hfun : radialFallMeanFn = fun x ↦ x + Real.sin x := funext radialFallMeanFn_def
  rw [hfun]
  exact (hasDerivAt_id θ).add (Real.hasDerivAt_sin θ)

private lemma monotone_radialFallMeanFn : Monotone radialFallMeanFn := by
  refine monotone_of_deriv_nonneg
    (fun θ ↦ (hasDerivAt_radialFallMeanFn θ).differentiableAt) fun θ ↦ ?_
  rw [(hasDerivAt_radialFallMeanFn θ).deriv]
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]

private lemma injective_radialFallMeanFn : Function.Injective radialFallMeanFn := by
  suffices hlt : ∀ x y : ℝ, x < y → radialFallMeanFn x ≠ radialFallMeanFn y by
    intro x y hxy
    rcases lt_trichotomy x y with h | rfl | h
    · exact absurd hxy (hlt x y h)
    · rfl
    · exact absurd hxy.symm (hlt y x h)
  intro x y hxy heq
  have hconst : ∀ z ∈ Set.Icc x y, radialFallMeanFn z = radialFallMeanFn x := fun z hz ↦
    le_antisymm (heq ▸ monotone_radialFallMeanFn hz.2) (monotone_radialFallMeanFn hz.1)
  have hderiv0 : ∀ z ∈ Set.Ioo x y, 1 + Real.cos z = 0 := fun z hz ↦ by
    have hev : radialFallMeanFn =ᶠ[𝓝 z] fun _ ↦ radialFallMeanFn x :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) fun w hw ↦
        hconst w ⟨hw.1.le, hw.2.le⟩
    have hd0 : HasDerivAt radialFallMeanFn 0 z :=
      (hasDerivAt_const z (radialFallMeanFn x)).congr_of_eventuallyEq hev
    exact (hasDerivAt_radialFallMeanFn z).unique hd0
  set z₁ : ℝ := (2 * x + y) / 3
  set z₂ : ℝ := (x + 2 * y) / 3
  have hz₁ : z₁ ∈ Set.Ioo x y := ⟨by dsimp [z₁]; linarith, by dsimp [z₁]; linarith⟩
  have hz₂ : z₂ ∈ Set.Ioo x y := ⟨by dsimp [z₂]; linarith, by dsimp [z₂]; linarith⟩
  have hc₁ : Real.cos z₁ = -1 := by linarith [hderiv0 z₁ hz₁]
  have hc₂ : Real.cos z₂ = -1 := by linarith [hderiv0 z₂ hz₂]
  have hs₁ : Real.sin z₁ = 0 := by nlinarith [Real.sin_sq_add_cos_sq z₁, hc₁]
  have hs₂ : Real.sin z₂ = 0 := by nlinarith [Real.sin_sq_add_cos_sq z₂, hc₂]
  have h1 : radialFallMeanFn z₁ = radialFallMeanFn x := hconst z₁ ⟨hz₁.1.le, hz₁.2.le⟩
  have h2 : radialFallMeanFn z₂ = radialFallMeanFn x := hconst z₂ ⟨hz₂.1.le, hz₂.2.le⟩
  dsimp [radialFallMeanFn] at h1 h2
  dsimp [z₁, z₂] at h1 h2 hs₁ hs₂
  linarith

/-- Strict monotonicity of `θ ↦ θ + sin θ` on `ℝ`. -/
theorem strictMono_radialFallMeanFn : StrictMono radialFallMeanFn :=
  monotone_radialFallMeanFn.strictMono_of_injective injective_radialFallMeanFn

/-- Surjectivity of `θ ↦ θ + sin θ` onto `ℝ`. -/
theorem surjective_radialFallMeanFn : Function.Surjective radialFallMeanFn := by
  intro M
  let a := M - 2
  let b := M + 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcont : Continuous radialFallMeanFn := continuous_id.add Real.continuous_sin
  have ha_le : radialFallMeanFn a ≤ M := by
    dsimp [radialFallMeanFn, a]
    nlinarith [Real.sin_sq_add_cos_sq (M - 2), sq_nonneg (Real.cos (M - 2))]
  have hb_ge : M ≤ radialFallMeanFn b := by
    dsimp [radialFallMeanFn, b]
    nlinarith [Real.sin_sq_add_cos_sq (M + 2), sq_nonneg (Real.cos (M + 2))]
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha_le, hb_ge⟩
  exact ⟨θ, hθ⟩

/-- Order isomorphism `ℝ ≃o ℝ` induced by `θ ↦ θ + sin θ`. -/
noncomputable def radialFallMeanOrderIso : ℝ ≃o ℝ :=
  strictMono_radialFallMeanFn.orderIsoOfSurjective radialFallMeanFn surjective_radialFallMeanFn

/-- Auxiliary anomaly parameter `θ(M)` solving `θ + sin θ = M`. -/
noncomputable def radialFallParam (M : ℝ) : ℝ := radialFallMeanOrderIso.symm M

private lemma radialFallMeanFn_radialFallParam (M : ℝ) :
    radialFallMeanFn (radialFallParam M) = M :=
  radialFallMeanOrderIso.apply_symm_apply M

private lemma radialFallParam_radialFallMeanFn (θ : ℝ) :
    radialFallParam (radialFallMeanFn θ) = θ :=
  radialFallMeanOrderIso.symm_apply_apply θ

private lemma continuous_radialFallParam : Continuous radialFallParam :=
  radialFallMeanOrderIso.toHomeomorph.continuous_symm

/-- Rectilinear radial-fall Kepler trajectory `(a * (1 + cos θ(ω * t))) • u` starting from
standstill on the fall circle at `t = 0` (`e = 1`) and reaching the origin at `t = T / 2`. -/
noncomputable def radialFallOrbit (μ k H : ℝ) (u : ℝ³) (t : ℝ) : ℝ³ :=
  let a := -k / (2 * H)
  let ω := Real.sqrt (k / (μ * a ^ 3))
  (a * (1 + Real.cos (radialFallParam (ω * t)))) • u

theorem radialFallOrbit_def (μ k H : ℝ) (u : ℝ³) (t : ℝ) :
    radialFallOrbit μ k H u t =
      ((-k / (2 * H)) *
        (1 + Real.cos (radialFallParam (Real.sqrt (k / (μ * (-k / (2 * H)) ^ 3)) * t)))) •
        u := rfl

private lemma radialFallParam_mem_Ioo {M : ℝ} (hM0 : 0 < M) (hMpi : M < Real.pi) :
    radialFallParam M ∈ Set.Ioo 0 Real.pi := by
  have h0 : radialFallParam 0 = 0 := by
    simpa [radialFallMeanFn] using radialFallParam_radialFallMeanFn 0
  have hpi : radialFallParam Real.pi = Real.pi := by
    simpa [radialFallMeanFn] using radialFallParam_radialFallMeanFn Real.pi
  refine ⟨?_, ?_⟩
  · rw [← h0]
    exact radialFallMeanOrderIso.symm.strictMono hM0
  · rw [← hpi]
    exact radialFallMeanOrderIso.symm.strictMono hMpi

private lemma one_add_cos_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < 1 + Real.cos θ := by
  have hlt : Real.cos Real.pi < Real.cos θ :=
    Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  rw [Real.cos_pi] at hlt; linarith

/-- **Radial fall from standstill (`e = 1`) reaches the origin in finite time `T / 2`.** For
`0 < μ`, `0 < k`, `H < 0`, and a unit direction `u` (`‖u‖ = 1`), `radialFallOrbit μ k H u` solves
Newton's Kepler equation on `(0, T / 2)`, starts at `(2 * a) • u` with zero velocity as `t → 0⁺`,
and converges to `0` with diverging speed as `t → (T / 2)⁻`. -/
theorem isKeplerSolution_radialFallOrbit {μ k H : ℝ} (hμ : 0 < μ) (hk : 0 < k) (hH : H < 0)
    {u : ℝ³} (hu : ‖u‖ = 1) :
    let a := -k / (2 * H)
    let T := keplerOrbitalPeriod μ k H
    IsKeplerSolution μ k (radialFallOrbit μ k H u) (Set.Ioo 0 (T / 2)) ∧
    Filter.Tendsto (radialFallOrbit μ k H u) (𝓝[>] 0) (𝓝 ((2 * a) • u)) ∧
    Filter.Tendsto (deriv (radialFallOrbit μ k H u)) (𝓝[>] 0) (𝓝 0) ∧
    Filter.Tendsto (radialFallOrbit μ k H u) (𝓝[<] (T / 2)) (𝓝 0) ∧
    Filter.Tendsto (fun t ↦ ‖deriv (radialFallOrbit μ k H u) t‖) (𝓝[<] (T / 2)) Filter.atTop := by
  intro a T
  have ha_pos : 0 < a := div_pos_of_neg_of_neg (by linarith) (by linarith)
  set ω : ℝ := Real.sqrt (k / (μ * a ^ 3))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hω_sq : ω ^ 2 = k / (μ * a ^ 3) := Real.sq_sqrt (by positivity)
  have hT_eq : T = 2 * Real.pi / ω := by
    have hT0 : T = 2 * Real.pi * Real.sqrt (μ * a ^ 3 / k) := keplerOrbitalPeriod_apply μ k H
    rw [hT0]
    dsimp [ω]
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
    have h1 : 0 < Real.sqrt (μ * a ^ 3) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    field_simp [h1.ne', h2.ne']
  have hωt_Ioo : ∀ t ∈ Set.Ioo 0 (T / 2), ω * t ∈ Set.Ioo 0 Real.pi := fun t ht ↦ by
    refine ⟨mul_pos hω_pos ht.1, ?_⟩
    have ht1 : t < (2 * Real.pi / ω) / 2 := by rw [← hT_eq]; exact ht.2
    have hdiv : (2 * Real.pi / ω) / 2 = Real.pi / ω := by ring
    rw [hdiv] at ht1
    exact (lt_div_iff₀' hω_pos).mp ht1
  have hd_param : ∀ M ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt radialFallParam (1 / (1 + Real.cos (radialFallParam M))) M := fun M hM ↦ by
    have hθ := radialFallParam_mem_Ioo hM.1 hM.2
    have hd_mean : HasStrictDerivAt radialFallMeanFn
        (1 + Real.cos (radialFallParam M)) (radialFallParam M) :=
      (hasStrictDerivAt_id _).add (Real.hasStrictDerivAt_sin _)
    have hd := hd_mean.of_local_left_inverse continuous_radialFallParam.continuousAt
      (one_add_cos_pos_of_mem_Ioo hθ).ne' (.of_forall radialFallMeanFn_radialFallParam)
    rw [one_div]
    exact hd.hasDerivAt
  have hd1 : ∀ t ∈ Set.Ioo 0 (T / 2),
      HasDerivAt (radialFallOrbit μ k H u)
        ((-a * ω * Real.sin (radialFallParam (ω * t)) /
          (1 + Real.cos (radialFallParam (ω * t)))) • u) t := fun t ht ↦ by
    have hM := hωt_Ioo t ht
    have hθ := radialFallParam_mem_Ioo hM.1 hM.2
    have hden : 1 + Real.cos (radialFallParam (ω * t)) ≠ 0 :=
      (one_add_cos_pos_of_mem_Ioo hθ).ne'
    have hθ_d : HasDerivAt (fun s ↦ radialFallParam (ω * s))
        (ω / (1 + Real.cos (radialFallParam (ω * t)))) t := by
      refine ((hd_param (ω * t) hM).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv ?_
      ring
    have hsc := ((hasDerivAt_const t (1 : ℝ)).add hθ_d.cos).const_mul a
    refine (hsc.smul_const u).congr_deriv ?_
    congr 1; field_simp [hden]; ring
  have hd1_eq : ∀ t ∈ Set.Ioo 0 (T / 2),
      deriv (radialFallOrbit μ k H u) t =
        (-a * ω * Real.sin (radialFallParam (ω * t)) /
          (1 + Real.cos (radialFallParam (ω * t)))) • u := fun t ht ↦ (hd1 t ht).deriv
  have hd2 : ∀ t ∈ Set.Ioo 0 (T / 2),
      HasDerivAt (deriv (radialFallOrbit μ k H u))
        ((-a * ω ^ 2 / (1 + Real.cos (radialFallParam (ω * t))) ^ 2) • u) t := fun t ht ↦ by
    have hM := hωt_Ioo t ht
    have hθ := radialFallParam_mem_Ioo hM.1 hM.2
    have hden : 1 + Real.cos (radialFallParam (ω * t)) ≠ 0 :=
      (one_add_cos_pos_of_mem_Ioo hθ).ne'
    have hθ_d : HasDerivAt (fun s ↦ radialFallParam (ω * s))
        (ω / (1 + Real.cos (radialFallParam (ω * t)))) t := by
      refine ((hd_param (ω * t) hM).comp t ((hasDerivAt_id t).const_mul ω)).congr_deriv ?_
      ring
    have hnum : HasDerivAt (fun s ↦ -a * ω * Real.sin (radialFallParam (ω * s)))
        (-a * ω * (Real.cos (radialFallParam (ω * t)) *
          (ω / (1 + Real.cos (radialFallParam (ω * t)))))) t :=
      hθ_d.sin.const_mul (-a * ω)
    have hden_d : HasDerivAt (fun s ↦ 1 + Real.cos (radialFallParam (ω * s)))
        (0 + -Real.sin (radialFallParam (ω * t)) *
          (ω / (1 + Real.cos (radialFallParam (ω * t))))) t :=
      (hasDerivAt_const t (1 : ℝ)).add hθ_d.cos
    have hq := (hnum.div hden_d hden).smul_const u
    have hev : deriv (radialFallOrbit μ k H u) =ᶠ[𝓝 t]
        fun s ↦ (-a * ω * Real.sin (radialFallParam (ω * s)) /
          (1 + Real.cos (radialFallParam (ω * s)))) • u :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hd1_eq s hs
    refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
    congr 1
    set θ : ℝ := radialFallParam (ω * t)
    set d : ℝ := 1 + Real.cos θ
    have hwd : (ω / d) * d = ω := div_mul_cancel₀ ω hden
    have hpyth := Real.cos_sq_add_sin_sq θ
    have hnum_eq :
        -a * ω * (Real.cos θ * (ω / d)) * d -
          -a * ω * Real.sin θ * (0 + -Real.sin θ * (ω / d)) =
        -a * ω ^ 2 := by
      calc
        -a * ω * (Real.cos θ * (ω / d)) * d -
            -a * ω * Real.sin θ * (0 + -Real.sin θ * (ω / d)) =
          -a * ω * Real.cos θ * ((ω / d) * d) -
            a * ω * Real.sin θ ^ 2 * (ω / d) := by ring
        _ = -a * ω ^ 2 * Real.cos θ - a * ω ^ 2 * Real.sin θ ^ 2 * d⁻¹ := by
          rw [hwd, div_eq_mul_inv]; ring
        _ = -a * ω ^ 2 * (Real.cos θ * d + Real.sin θ ^ 2) * d⁻¹ := by
          rw [mul_assoc (-a * ω ^ 2), add_mul, mul_assoc (Real.cos θ),
            mul_inv_cancel₀ hden, mul_one]; ring
        _ = -a * ω ^ 2 * (d * d⁻¹) := by
          have hd_id : Real.cos θ * d + Real.sin θ ^ 2 = d := by
            dsimp [d]; linear_combination hpyth
          rw [hd_id]; ring
        _ = -a * ω ^ 2 := by rw [mul_inv_cancel₀ hden, mul_one]
    rw [hnum_eq]
  have hsol : IsKeplerSolution μ k (radialFallOrbit μ k H u) (Set.Ioo 0 (T / 2)) := by
    intro t ht
    have hM := hωt_Ioo t ht
    have hθ := radialFallParam_mem_Ioo hM.1 hM.2
    have h1cos : 0 < 1 + Real.cos (radialFallParam (ω * t)) := one_add_cos_pos_of_mem_Ioo hθ
    have hr_norm : ‖radialFallOrbit μ k H u t‖ = a * (1 + Real.cos (radialFallParam (ω * t))) := by
      dsimp [radialFallOrbit]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu, mul_one]
    have hr0 : radialFallOrbit μ k H u t ≠ 0 := by
      rw [← norm_ne_zero_iff, hr_norm]; positivity
    refine ⟨hr0, (hd1 t ht).differentiableAt, (hd2 t ht).differentiableAt, ?_⟩
    rw [(hd2 t ht).deriv, keplerForceField_apply, hr_norm]
    change μ • ((-a * ω ^ 2 / (1 + Real.cos (radialFallParam (ω * t))) ^ 2) • u) =
      -(k / (a * (1 + Real.cos (radialFallParam (ω * t)))) ^ 3) •
        ((a * (1 + Real.cos (radialFallParam (ω * t)))) • u)
    rw [smul_smul, smul_smul, hω_sq]
    congr 1; field_simp [hμ.ne', ha_pos.ne', h1cos.ne']
  have hcont_param : Continuous radialFallParam := continuous_radialFallParam
  have hparam0 : radialFallParam 0 = 0 := by
    simpa [radialFallMeanFn] using radialFallParam_radialFallMeanFn 0
  have hparampi : radialFallParam Real.pi = Real.pi := by
    simpa [radialFallMeanFn] using radialFallParam_radialFallMeanFn Real.pi
  have hlim0 : Filter.Tendsto (radialFallOrbit μ k H u) (𝓝[>] 0) (𝓝 ((2 * a) • u)) := by
    have hc : Continuous (radialFallOrbit μ k H u) := by
      rw [funext (radialFallOrbit_def μ k H u)]; fun_prop
    have h0 : radialFallOrbit μ k H u 0 = (2 * a) • u := by
      change ((-k / (2 * H)) * (1 + Real.cos (radialFallParam (ω * 0)))) • u = (2 * a) • u
      rw [mul_zero, hparam0, Real.cos_zero]
      congr 1; dsimp [a]; ring
    simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_half : Filter.Tendsto (radialFallOrbit μ k H u) (𝓝[<] (T / 2)) (𝓝 0) := by
    have hc : Continuous (radialFallOrbit μ k H u) := by
      rw [funext (radialFallOrbit_def μ k H u)]; fun_prop
    have hhalf : radialFallOrbit μ k H u (T / 2) = 0 := by
      dsimp [radialFallOrbit]
      have hωT : ω * (T / 2) = Real.pi := by rw [hT_eq]; field_simp [hω_pos.ne']
      rw [hωT, hparampi, Real.cos_pi]; simp
    simpa [hhalf] using (hc.tendsto (T / 2)).mono_left nhdsWithin_le_nhds
  have hlim_v0 : Filter.Tendsto (deriv (radialFallOrbit μ k H u)) (𝓝[>] 0) (𝓝 0) := by
    set g : ℝ → ℝ³ := fun t ↦
      (-a * ω * Real.sin (radialFallParam (ω * t)) /
        (1 + Real.cos (radialFallParam (ω * t)))) • u
    have hg_cont : ContinuousAt g 0 := by
      have hden0 : 1 + Real.cos (radialFallParam (ω * 0)) ≠ 0 := by
        rw [mul_zero, hparam0, Real.cos_zero]; norm_num
      dsimp [g]; fun_prop (disch := assumption)
    have hg0 : g 0 = 0 := by dsimp [g]; rw [mul_zero, hparam0, Real.sin_zero]; simp
    have hev : deriv (radialFallOrbit μ k H u) =ᶠ[𝓝[>] 0] g :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT (half_pos (keplerOrbitalPeriod_pos hμ hk hH)))
        fun t ht ↦ hd1_eq t ht
    exact (hg0 ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  have hlim_vinf : Filter.Tendsto (fun t ↦ ‖deriv (radialFallOrbit μ k H u) t‖)
      (𝓝[<] (T / 2)) Filter.atTop := by
    have hωT : ω * (T / 2) = Real.pi := by rw [hT_eq]; field_simp [hω_pos.ne']
    have hev : (fun t ↦ ‖deriv (radialFallOrbit μ k H u) t‖) =ᶠ[𝓝[<] (T / 2)]
        fun t ↦ (a * ω * Real.sin (radialFallParam (ω * t))) /
          (1 + Real.cos (radialFallParam (ω * t))) := by
      refine Filter.eventuallyEq_of_mem
        (Ioo_mem_nhdsLT (half_pos (keplerOrbitalPeriod_pos hμ hk hH))) fun t ht ↦ ?_
      have hM := hωt_Ioo t ht
      have hθ := radialFallParam_mem_Ioo hM.1 hM.2
      have hsin : 0 < Real.sin (radialFallParam (ω * t)) :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hden : 0 < 1 + Real.cos (radialFallParam (ω * t)) := one_add_cos_pos_of_mem_Ioo hθ
      rw [hd1_eq t ht, norm_smul, Real.norm_eq_abs, hu, mul_one,
        show -a * ω * Real.sin (radialFallParam (ω * t)) /
          (1 + Real.cos (radialFallParam (ω * t))) =
          -((a * ω * Real.sin (radialFallParam (ω * t))) /
            (1 + Real.cos (radialFallParam (ω * t)))) by ring,
        abs_neg, abs_of_pos (by positivity)]
    refine Filter.Tendsto.congr' hev.symm ?_
    have hnum_lim : Filter.Tendsto
        (fun t ↦ a * ω * Real.sin (radialFallParam (ω * t))) (𝓝[<] (T / 2)) (𝓝 0) := by
      have hc : Continuous (fun t ↦ a * ω * Real.sin (radialFallParam (ω * t))) := by fun_prop
      simpa [hωT, hparampi] using (hc.tendsto (T / 2)).mono_left nhdsWithin_le_nhds
    -- Compare via `sin θ / (1 + cos θ) = (1 - cos θ) / sin θ → 2 / 0⁺ = +∞` as `θ → π⁻`:
    have hev2 : (fun t ↦ (a * ω * Real.sin (radialFallParam (ω * t))) /
          (1 + Real.cos (radialFallParam (ω * t)))) =ᶠ[𝓝[<] (T / 2)]
        fun t ↦ (a * ω * (1 - Real.cos (radialFallParam (ω * t)))) *
          (Real.sin (radialFallParam (ω * t)))⁻¹ := by
      refine Filter.eventuallyEq_of_mem
        (Ioo_mem_nhdsLT (half_pos (keplerOrbitalPeriod_pos hμ hk hH))) fun t ht ↦ ?_
      have hM := hωt_Ioo t ht
      have hθ := radialFallParam_mem_Ioo hM.1 hM.2
      have hsin : Real.sin (radialFallParam (ω * t)) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
      have hden : 1 + Real.cos (radialFallParam (ω * t)) ≠ 0 :=
        (one_add_cos_pos_of_mem_Ioo hθ).ne'
      have hpyth := Real.cos_sq_add_sin_sq (radialFallParam (ω * t))
      have h1 : (a * ω * Real.sin (radialFallParam (ω * t))) *
          Real.sin (radialFallParam (ω * t)) =
          (a * ω * (1 - Real.cos (radialFallParam (ω * t)))) *
            (1 + Real.cos (radialFallParam (ω * t))) := by
        linear_combination a * ω * hpyth
      calc
        a * ω * Real.sin (radialFallParam (ω * t)) /
            (1 + Real.cos (radialFallParam (ω * t))) =
          (a * ω * Real.sin (radialFallParam (ω * t)) * Real.sin (radialFallParam (ω * t))) *
            ((1 + Real.cos (radialFallParam (ω * t)))⁻¹ *
              (Real.sin (radialFallParam (ω * t)))⁻¹) := by
          rw [div_eq_mul_inv, mul_assoc (a * ω * Real.sin _),
            mul_left_comm (Real.sin _) (1 + Real.cos _)⁻¹, mul_inv_cancel₀ hsin, mul_one]
        _ = (a * ω * (1 - Real.cos (radialFallParam (ω * t))) *
              (1 + Real.cos (radialFallParam (ω * t)))) *
            ((1 + Real.cos (radialFallParam (ω * t)))⁻¹ *
              (Real.sin (radialFallParam (ω * t)))⁻¹) := by rw [h1]
        _ = a * ω * (1 - Real.cos (radialFallParam (ω * t))) *
              (Real.sin (radialFallParam (ω * t)))⁻¹ := by
          rw [mul_assoc (a * ω * (1 - Real.cos _)), ← mul_assoc (1 + Real.cos _),
            mul_inv_cancel₀ hden, one_mul]
    refine Filter.Tendsto.congr' hev2.symm ?_
    have hnum2 : Filter.Tendsto (fun t ↦ a * ω * (1 - Real.cos (radialFallParam (ω * t))))
        (𝓝[<] (T / 2)) (𝓝 (2 * a * ω)) := by
      have hc : Continuous (fun t ↦ a * ω * (1 - Real.cos (radialFallParam (ω * t)))) := by
        fun_prop
      have hval : a * ω * (1 - Real.cos (radialFallParam (ω * (T / 2)))) = 2 * a * ω := by
        rw [hωT, hparampi, Real.cos_pi]; ring
      simpa [hval] using (hc.tendsto (T / 2)).mono_left nhdsWithin_le_nhds
    have hsin_gt : Filter.Tendsto (fun t ↦ Real.sin (radialFallParam (ω * t)))
        (𝓝[<] (T / 2)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem
        (Ioo_mem_nhdsLT (half_pos (keplerOrbitalPeriod_pos hμ hk hH))) fun t ht ↦ ?_⟩
      · have hc : Continuous (fun t ↦ Real.sin (radialFallParam (ω * t))) := by fun_prop
        simpa [hωT, hparampi] using (hc.tendsto (T / 2)).mono_left nhdsWithin_le_nhds
      · have hM := hωt_Ioo t ht
        have hθ := radialFallParam_mem_Ioo hM.1 hM.2
        exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    exact Filter.Tendsto.pos_mul_atTop (by positivity) hnum2 (tendsto_inv_nhdsGT_zero.comp hsin_gt)
  exact ⟨hsol, hlim0, hlim_v0, hlim_half, hlim_vinf⟩

/-! ### Part 3: Swept-Region Envelope $\mathcal{B}$ -/

/-- **Swept-region containment.** Every point `q` on a bifocal ellipse with foci `0` and `t` and
semi-major axis `a`, where `t ∈ Metric.sphere r (2 * a - ‖r‖)`, lies in the closed bifocal disk
with foci `0` and `r` and major axis `4 * a - ‖r‖`. -/
theorem mem_bifocalDisk_sweptEnvelope {r t q : ℝ³} {a : ℝ}
    (ht : t ∈ Metric.sphere r (2 * a - ‖r‖)) (hq : q ∈ EuclideanGeometry.bifocalEllipse 0 t a) :
    q ∈ EuclideanGeometry.bifocalDisk 0 r ((4 * a - ‖r‖) / 2) := by
  rw [EuclideanGeometry.mem_bifocalDisk_iff, dist_zero_right, dist_eq_norm,
    show 2 * ((4 * a - ‖r‖) / 2) = 4 * a - ‖r‖ by ring]
  have htr : ‖t - r‖ = 2 * a - ‖r‖ := by simpa [Metric.mem_sphere, dist_eq_norm] using ht
  have hqt : ‖q‖ + ‖q - t‖ = 2 * a := by
    have hs := EuclideanGeometry.mem_bifocalEllipse_iff.mp hq
    rwa [dist_zero_right, dist_eq_norm] at hs
  have htri : ‖q - r‖ ≤ ‖q - t‖ + ‖t - r‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (q - t) (t - r)
  linarith

/-- **Boundary equality on the swept envelope $\mathcal{B}$.** For
`t ∈ Metric.sphere r (2 * a - ‖r‖)` and `q ∈ bifocalEllipse 0 t a`, the point `q` lies on the outer
boundary ellipse `bifocalEllipse 0 r ((4 * a - ‖r‖) / 2)` if and only if `t` lies on
`segment ℝ q r`. -/
theorem mem_bifocalEllipse_sweptEnvelope_iff {r t q : ℝ³} {a : ℝ}
    (ht : t ∈ Metric.sphere r (2 * a - ‖r‖)) (hq : q ∈ EuclideanGeometry.bifocalEllipse 0 t a) :
    q ∈ EuclideanGeometry.bifocalEllipse 0 r ((4 * a - ‖r‖) / 2) ↔ t ∈ segment ℝ q r := by
  have htr : ‖t - r‖ = 2 * a - ‖r‖ := by simpa [Metric.mem_sphere, dist_eq_norm] using ht
  have hqt : ‖q‖ + ‖q - t‖ = 2 * a := by
    have hs := EuclideanGeometry.mem_bifocalEllipse_iff.mp hq
    rwa [dist_zero_right, dist_eq_norm] at hs
  rw [← EuclideanGeometry.bifocalEllipse_eq_segment_of_dist_eq
      (show dist q r = 2 * (dist q r / 2) by ring),
    EuclideanGeometry.mem_bifocalEllipse_iff, EuclideanGeometry.mem_bifocalEllipse_iff,
    dist_zero_right, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show 2 * ((4 * a - ‖r‖) / 2) = 4 * a - ‖r‖ by ring,
    show 2 * (‖q - r‖ / 2) = ‖q - r‖ by ring,
    norm_sub_rev t q, htr]
  constructor
  · intro heq; linarith
  · intro heq; linarith

/-- **Exact swept region of all ellipses through `r`.** In any two-dimensional plane `P`
containing `r` (`0 < ‖r‖ < 2 * a`), the union of `P ∩ bifocalEllipse 0 t a` as `t` ranges over
`P ∩ Metric.sphere r (2 * a - ‖r‖)` equals `P ∩ bifocalDisk 0 r ((4 * a - ‖r‖) / 2)`. -/
theorem iUnion_bifocalEllipse_eq_sweptDisk (P : Submodule ℝ ℝ³) (hP : Module.finrank ℝ P = 2)
    {r : ℝ³} {a : ℝ} (hrP : r ∈ P) (hr0 : r ≠ 0) (hra : ‖r‖ < 2 * a) :
    (⋃ t ∈ (P : Set ℝ³) ∩ Metric.sphere r (2 * a - ‖r‖),
        (P : Set ℝ³) ∩ EuclideanGeometry.bifocalEllipse 0 t a) =
      (P : Set ℝ³) ∩ EuclideanGeometry.bifocalDisk 0 r ((4 * a - ‖r‖) / 2) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro q ⟨_, ⟨t, rfl⟩, _, ⟨ht_mem, rfl⟩, hqP, hq_ell⟩
    exact ⟨hqP, mem_bifocalDisk_sweptEnvelope ht_mem.2 hq_ell⟩
  · rintro q ⟨hqP, hq_disk⟩
    have hq_sum : ‖q‖ + ‖q - r‖ ≤ 4 * a - ‖r‖ := by
      have hs := EuclideanGeometry.mem_bifocalDisk_iff.mp hq_disk
      rwa [dist_zero_right, dist_eq_norm, show 2 * ((4 * a - ‖r‖) / 2) = 4 * a - ‖r‖ by ring] at hs
    set ρ : ℝ := 2 * a - ‖r‖
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    set w : ℝ³ := if hqr : q = r then r else q - r
    have hwP : w ∈ P := by
      by_cases hqr : q = r <;> simp [w, hqr, hrP, P.sub_mem hqP hrP]
    have hw0 : w ≠ 0 := by
      by_cases hqr : q = r <;> simp [w, hqr, hr0, sub_ne_zero.mpr]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set e₁ : ℝ³ := (1 / ‖w‖) • w
    have he₁P : e₁ ∈ P := P.smul_mem _ hwP
    have he₁_norm : ‖e₁‖ = 1 := by
      dsimp [e₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw_pos),
        one_div_mul_cancel hw_pos.ne']
    have hqr_eq_e₁ : q - r = ‖q - r‖ • e₁ := by
      dsimp [e₁, w]; split_ifs with hqr
      · subst hqr; simp
      · rw [smul_smul, mul_one_div_cancel (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqr)), one_smul]
    obtain ⟨e₂, he₂P, he₂_norm, he₁₂, _⟩ := exists_orthonormal_plane_basis hP he₁P he₁_norm
    set γ : ℝ → ℝ³ := fun θ ↦ r + (ρ * Real.cos θ) • e₁ + (ρ * Real.sin θ) • e₂
    have hγP : ∀ θ : ℝ, γ θ ∈ P := fun θ ↦
      P.add_mem (P.add_mem hrP (P.smul_mem _ he₁P)) (P.smul_mem _ he₂P)
    have hγ_sph : ∀ θ : ℝ, γ θ ∈ Metric.sphere r ρ := fun θ ↦ by
      rw [Metric.mem_sphere, dist_eq_norm]
      refine (sq_eq_sq₀ (norm_nonneg _) hρ_pos.le).mp ?_
      have hsub : γ θ - r = (ρ * Real.cos θ) • e₁ + (ρ * Real.sin θ) • e₂ := by dsimp [γ]; abel
      rw [hsub, norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, he₁_norm, he₂_norm, mul_one, sq_abs,
        real_inner_smul_left, real_inner_smul_right, he₁₂]
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
    set g : ℝ → ℝ := fun θ ↦ ‖q‖ + ‖q - γ θ‖
    have hg_cont : Continuous g := by dsimp [g, γ]; fun_prop
    have hg0 : g 0 ≤ 2 * a := by
      dsimp [g, γ]
      have hsub0 : q - (r + (ρ * Real.cos 0) • e₁ + (ρ * Real.sin 0) • e₂) =
          (‖q - r‖ - ρ) • e₁ := by
        calc
          q - (r + (ρ * Real.cos 0) • e₁ + (ρ * Real.sin 0) • e₂) =
              (q - r) - ρ • e₁ := by rw [Real.cos_zero, Real.sin_zero]; module
          _ = ‖q - r‖ • e₁ - ρ • e₁ := by conv_lhs => rw [hqr_eq_e₁]
          _ = (‖q - r‖ - ρ) • e₁ := (sub_smul _ _ _).symm
      rw [hsub0, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one]
      rcases le_or_gt ρ ‖q - r‖ with hle | hlt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; dsimp [ρ] at hle ⊢; linarith
      · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        have htri : ‖q‖ ≤ ‖q - r‖ + ‖r‖ := by simpa using norm_add_le (q - r) r
        dsimp [ρ]; linarith
    have hgpi : 2 * a ≤ g Real.pi := by
      dsimp [g, γ]
      have hsubpi : q - (r + (ρ * Real.cos Real.pi) • e₁ + (ρ * Real.sin Real.pi) • e₂) =
          (‖q - r‖ + ρ) • e₁ := by
        calc
          q - (r + (ρ * Real.cos Real.pi) • e₁ + (ρ * Real.sin Real.pi) • e₂) =
              (q - r) + ρ • e₁ := by rw [Real.cos_pi, Real.sin_pi]; module
          _ = ‖q - r‖ • e₁ + ρ • e₁ := by conv_lhs => rw [hqr_eq_e₁]
          _ = (‖q - r‖ + ρ) • e₁ := (add_smul _ _ _).symm
      rw [hsubpi, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, abs_of_pos (by positivity)]
      have htri : ‖r‖ ≤ ‖q‖ + ‖q - r‖ := by
        simpa [norm_sub_rev] using norm_add_le q (r - q)
      dsimp [ρ]; linarith
    obtain ⟨θ₀, _, hθ₀⟩ := intermediate_value_Icc Real.pi_pos.le hg_cont.continuousOn ⟨hg0, hgpi⟩
    refine Set.mem_iUnion₂.mpr ⟨γ θ₀, ⟨hγP θ₀, hγ_sph θ₀⟩, hqP, ?_⟩
    rw [EuclideanGeometry.mem_bifocalEllipse_iff, dist_zero_right, dist_eq_norm]
    exact hθ₀


end Dynamics

end Papers.arxiv_2502_21222
