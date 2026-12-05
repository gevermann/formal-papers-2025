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

public import Papers.arxiv_2502_21222.ConicGeometry
public import Papers.arxiv_2502_21222.LenzFocus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kepler's Ellipse Law, Eccentric Anomaly, Universal Periodicity, and the Harmonic Law

Formalization of Section 3 (lines 260–320) and the simultaneous-return property of Section 4
(lines 344–348) of Gert Heckman, *Exercises on the Kepler ellipses through a fixed point in space,
after Otto Laporte* (`arXiv:2502.21222v1`), in `EuclideanSpace ℝ (Fin 3)`.

We connect the dynamical focus-focus laws (`LenzFocus`) to bifocal geometry (`ConicGeometry`),
invert Kepler's mean-anomaly equation $M = E - e \sin E$ (`keplerMeanAnomalyFn`, `eccentricAnomaly`)
and construct explicit elliptical trajectories `keplerEllipticOrbit` ($0 \le c < a$), and prove the
universal global periodicity, $[s, s + T)$ injectivity, full-ellipse surjectivity, planar area law
$\pi a b = \lVert L\rVert T / (2\mu)$, harmonic law $a^3 / T^2 = k / (4\pi^2 \mu) = G(m + M) /
(4\pi^2)$ with small-mass limit $G M / (4\pi^2)$, and simultaneous return at a fixed point.

## Main declarations

* `Dynamics.mem_bifocalEllipse_reflectedFocus`,
  `Dynamics.keplerFocalHalfDist_lt_keplerSemiMajorAxis`,
  `Dynamics.isPlanarTangentLine_orbitTangentLine`,
  `Dynamics.mem_planarBifocalEllipse_of_isKeplerSolution`.
* `Dynamics.keplerMeanAnomalyFn`, `Dynamics.eccentricAnomaly`,
  `Dynamics.hasStrictDerivAt_eccentricAnomaly`, `Dynamics.hasDerivAt_deriv_eccentricAnomaly`,
  `Dynamics.keplerEllipticOrbit`, `Dynamics.isKeplerSolution_keplerEllipticOrbit`,
  `Dynamics.exists_noncircular_elliptic_keplerSolution`.
* `Dynamics.keplerOrbitalPeriod`, `Dynamics.pi_mul_semiMajor_mul_semiMinor_eq`,
  `Dynamics.periodic_of_isKeplerSolution`, `Dynamics.periodic_deriv_of_isKeplerSolution`,
  `Dynamics.injOn_Ico_period_of_isKeplerSolution`,
  `Dynamics.eq_keplerOrbitalPeriod_of_periodic_injOn`,
  `Dynamics.image_Icc_period_eq_planarBifocalEllipse`, `Dynamics.range_eq_planarBifocalEllipse`.
* `Dynamics.measureReal_orbitalBifocalDisk_eq`,
  `Dynamics.measureReal_orbitalBifocalDisk_eq_sweptArea`, `Dynamics.kepler_harmonic_law`,
  `Dynamics.kepler_harmonic_law_twoBody`, `Dynamics.tendsto_harmonic_ratio_small_mass`,
  `Dynamics.simultaneous_return_of_same_energy`.

## Source correspondence

* Section 3 (, lines 217–320):
  * Lines 217–220 & 260–272:
    `Dynamics.mem_bifocalEllipse_reflectedFocus`, `Dynamics.isPlanarTangentLine_orbitTangentLine`,
    `Dynamics.mem_planarBifocalEllipse_of_isKeplerSolution`,
    `Dynamics.image_Icc_period_eq_planarBifocalEllipse`, `Dynamics.range_eq_planarBifocalEllipse`.
  * Lines 307–310 ($\pi a b = L T / (2\mu)$): `Dynamics.keplerOrbitalPeriod`,
    `Dynamics.pi_mul_semiMajor_mul_semiMinor_eq`, `Dynamics.periodic_of_isKeplerSolution`,
    `Dynamics.injOn_Ico_period_of_isKeplerSolution`,
    `Dynamics.eq_keplerOrbitalPeriod_of_periodic_injOn`,
    `Dynamics.measureReal_orbitalBifocalDisk_eq`,
    `Dynamics.measureReal_orbitalBifocalDisk_eq_sweptArea`.
  * Lines 311–318 ($a^3 / T^2 = k / (4\pi^2\mu) = G(m+M)/(4\pi^2)$, $m \to 0$):
    `Dynamics.kepler_harmonic_law`, `Dynamics.kepler_harmonic_law_twoBody`,
    `Dynamics.tendsto_harmonic_ratio_small_mass`.
* Section 4 (, lines 344–348):
  * Lines 344–348: `Dynamics.simultaneous_return_of_same_energy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_21222

open scoped InnerProductSpace Topology

namespace Dynamics

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {I : Set ℝ} (hI : IsPreconnected I)
    (hg : ∀ s ∈ I, HasDerivAt g 0 s) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    g t = g t₀ := by
  have hbound := (Real.convex_iff_isPreconnected.2 hI).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun _ ↦ 0) (C := 0) (fun s hs ↦ (hg s hs).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₀ ht
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using hbound))

private lemma hasDerivAt_euclidean3_iff {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

/-! ### Part 1: Bifocal ellipse membership and instantaneous planar tangency -/

/-- Every collision-free state `r ≠ 0` with `0 ≤ μ` and negative Kepler energy
`keplerEnergy μ k r p < 0` lies on `EuclideanGeometry.bifocalEllipse` with foci `0` and
`reflectedFocus` and semi-major axis `keplerSemiMajorAxis`. -/
theorem mem_bifocalEllipse_reflectedFocus {μ k : ℝ} {r p : ℝ³} (hμ : 0 ≤ μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    r ∈ EuclideanGeometry.bifocalEllipse 0
      (reflectedFocus k (keplerEnergy μ k r p) r p) (keplerSemiMajorAxis μ k r p) := by
  rw [EuclideanGeometry.mem_bifocalEllipse_iff, dist_zero_right, dist_comm r, dist_eq_norm,
    add_comm, norm_reflectedFocus_sub_add_norm hμ hr hH, two_mul_keplerSemiMajorAxis]

/-- For `0 < μ`, non-collinear angular momentum `angularMomentumVec r p ≠ 0`, and
`keplerEnergy μ k r p < 0`, the half-focal distance is strictly less than the semi-major axis. -/
theorem keplerFocalHalfDist_lt_keplerSemiMajorAxis {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ)
    (hL : angularMomentumVec r p ≠ 0) (hH : keplerEnergy μ k r p < 0) :
    keplerFocalHalfDist μ k r p < keplerSemiMajorAxis μ k r p := by
  have hr : r ≠ 0 := EuclideanSpace.cross3_ne_zero_left_ne_zero (angularMomentumVec_apply r p ▸ hL)
  have ha : 0 < keplerSemiMajorAxis μ k r p := keplerSemiMajorAxis_pos hμ.le hr hH
  have he : keplerEccentricity μ k r p < 1 := (keplerEccentricity_lt_one_iff hμ hr hH).mpr hL
  rwa [keplerEccentricity_eq_div hμ hr hH, div_lt_one ha] at he

/-- For `0 < μ`, `angularMomentumVec r p ≠ 0`, and `keplerEnergy μ k r p < 0`, the distance from
`0` to `reflectedFocus` is strictly less than `2 * keplerSemiMajorAxis μ k r p`. -/
theorem dist_zero_reflectedFocus_lt_two_mul_semiMajor {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ)
    (hL : angularMomentumVec r p ≠ 0) (hH : keplerEnergy μ k r p < 0) :
    dist (0 : ℝ³) (reflectedFocus k (keplerEnergy μ k r p) r p) <
      2 * keplerSemiMajorAxis μ k r p := by
  have hr : r ≠ 0 := EuclideanSpace.cross3_ne_zero_left_ne_zero (angularMomentumVec_apply r p ▸ hL)
  have hp : p ≠ 0 := EuclideanSpace.cross3_ne_zero_right_ne_zero (angularMomentumVec_apply r p ▸ hL)
  rw [dist_zero_left, ← two_mul_keplerFocalHalfDist_eq_norm_reflectedFocus hμ hr hp hH]
  linarith [keplerFocalHalfDist_lt_keplerSemiMajorAxis hμ hL hH]

/-- **Instantaneous planar tangency of `orbitTangentLine`.** For `0 < μ`,
`angularMomentumVec r p ≠ 0`, and `keplerEnergy μ k r p < 0`, `orbitTangentLine r p` is a planar
tangent line in `orbitalPlane (angularMomentumVec r p)` to the orbital bifocal ellipse. -/
theorem isPlanarTangentLine_orbitTangentLine {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ)
    (hL : angularMomentumVec r p ≠ 0) (hH : keplerEnergy μ k r p < 0) :
    EuclideanGeometry.IsPlanarTangentLine (orbitalPlane (angularMomentumVec r p))
      (orbitTangentLine r p)
      ((orbitalPlane (angularMomentumVec r p) : Set ℝ³) ∩
        EuclideanGeometry.bifocalEllipse 0
          (reflectedFocus k (keplerEnergy μ k r p) r p) (keplerSemiMajorAxis μ k r p)) := by
  have hr : r ≠ 0 := EuclideanSpace.cross3_ne_zero_left_ne_zero (angularMomentumVec_apply r p ▸ hL)
  have hp : p ≠ 0 := EuclideanSpace.cross3_ne_zero_right_ne_zero (angularMomentumVec_apply r p ▸ hL)
  set P := orbitalPlane (angularMomentumVec r p)
  set H := keplerEnergy μ k r p
  set s := fallCircleProj k H r
  set t := reflectedFocus k H r p
  set a := keplerSemiMajorAxis μ k r p
  have hs_dist : dist s 0 = 2 * a := by
    rw [dist_zero_right, norm_fallCircleProj hr (neg_div_keplerEnergy_pos hμ.le hr hH).le,
      two_mul_keplerSemiMajorAxis]
  have hTang := EuclideanGeometry.isPlanarTangentLine_perpBisector_inf_of_mem_sphere P
    (finrank_orbitalPlane hL) P.zero_mem (mem_orbitalPlane_reflectedFocus k H r p)
    (dist_zero_reflectedFocus_lt_two_mul_semiMajor hμ hL hH)
    (mem_orbitalPlane_fallCircleProj k H r p) hs_dist
  have hle_perp : orbitTangentLine r p ≤ AffineSubspace.perpBisector t s := by
    rw [show t = EuclideanGeometry.reflection (orbitTangentLine r p) s from
      reflectedFocus_def k H r p]
    exact EuclideanGeometry.le_perpBisector_reflection_self (orbitTangentLine r p) s
  have hle : orbitTangentLine r p ≤ AffineSubspace.perpBisector t s ⊓ P.toAffineSubspace :=
    le_inf hle_perp (orbitTangentLine_le_orbitalPlane r p)
  have hfin_orb : Module.finrank ℝ (orbitTangentLine r p).direction = 1 := by
    rw [direction_orbitTangentLine, finrank_span_singleton hp]
  have hfin_inf : Module.finrank ℝ
      (AffineSubspace.perpBisector t s ⊓ P.toAffineSubspace).direction = 1 :=
    (EuclideanGeometry.isPlanarTangentLine_iff.mp hTang).2.1
  have : FiniteDimensional ℝ (AffineSubspace.perpBisector t s ⊓ P.toAffineSubspace).direction :=
    Module.finite_of_finrank_pos (by omega)
  have heq : orbitTangentLine r p = AffineSubspace.perpBisector t s ⊓ P.toAffineSubspace := by
    rw [AffineSubspace.eq_iff_direction_eq_of_mem (self_mem_orbitTangentLine r p)
      (hle (self_mem_orbitTangentLine r p))]
    exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
      (hfin_orb.trans hfin_inf.symm)
  rwa [heq]

/-- **Kepler's first law (planar bifocal ellipse containment).** Along any non-collinear
negative-energy solution of `IsKeplerSolution μ k r I` with `0 < μ` on a preconnected time set `I`,
every position `r t` (`t ∈ I`) lies in the intersection of the initial orbital plane with the fixed
bifocal ellipse of foci `0` and `reflectedFocus` at `t₀`. -/
theorem mem_planarBifocalEllipse_of_isKeplerSolution {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³}
    {I : Set ℝ} (hI : IsPreconnected I) (h : IsKeplerSolution μ k r I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0) :
    r t ∈ (orbitalPlane (angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀))) : Set ℝ³) ∩
      EuclideanGeometry.bifocalEllipse 0
        (reflectedFocus k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)))
          (r t₀) (momentumVec μ (deriv r t₀)))
        (keplerSemiMajorAxis μ k (r t₀) (momentumVec μ (deriv r t₀))) := by
  obtain ⟨hmemP, hsum⟩ := norm_sub_reflectedFocus_init_add_norm_eq hμ hI h ht₀ ht hL₀ hH₀
  refine ⟨hmemP, ?_⟩
  rw [EuclideanGeometry.mem_bifocalEllipse_iff, dist_zero_right, dist_comm (r t), dist_eq_norm,
    add_comm, hsum, two_mul_keplerSemiMajorAxis]

/-! ### Part 2: Kepler's equation, eccentric anomaly, and explicit elliptical orbits -/

/-- Kepler's mean-anomaly function `M(E) = E - e * sin E` relating eccentric anomaly `E` to mean
anomaly `M` at eccentricity `e`. -/
noncomputable def keplerMeanAnomalyFn (e E : ℝ) : ℝ := E - e * Real.sin E

theorem keplerMeanAnomalyFn_def (e E : ℝ) : keplerMeanAnomalyFn e E = E - e * Real.sin E := rfl

@[simp, grind =]
theorem keplerMeanAnomalyFn_apply (e E : ℝ) : keplerMeanAnomalyFn e E = E - e * Real.sin E := rfl

/-- Shifting the eccentric anomaly by `2 * π` shifts `keplerMeanAnomalyFn e` by `2 * π`. -/
theorem keplerMeanAnomalyFn_add_two_pi (e E : ℝ) :
    keplerMeanAnomalyFn e (E + 2 * Real.pi) = keplerMeanAnomalyFn e E + 2 * Real.pi := by
  rw [keplerMeanAnomalyFn_apply, keplerMeanAnomalyFn_apply, Real.sin_add_two_pi]; ring

/-- Strict derivative of `keplerMeanAnomalyFn e` at `E` equals `1 - e * cos E`. -/
theorem hasStrictDerivAt_keplerMeanAnomalyFn (e E : ℝ) :
    HasStrictDerivAt (keplerMeanAnomalyFn e) (1 - e * Real.cos E) E :=
  (hasStrictDerivAt_id E).sub ((Real.hasStrictDerivAt_sin E).const_mul e)

/-- Pointwise derivative of `keplerMeanAnomalyFn e` at `E` equals `1 - e * cos E`. -/
theorem hasDerivAt_keplerMeanAnomalyFn (e E : ℝ) :
    HasDerivAt (keplerMeanAnomalyFn e) (1 - e * Real.cos E) E :=
  (hasStrictDerivAt_keplerMeanAnomalyFn e E).hasDerivAt

private lemma one_sub_mul_cos_pos {e : ℝ} (he : |e| < 1) (E : ℝ) : 0 < 1 - e * Real.cos E := by
  have hle : e * Real.cos E ≤ |e| * 1 := by
    calc
      e * Real.cos E ≤ |e * Real.cos E| := le_abs_self _
      _ = |e| * |Real.cos E| := abs_mul e (Real.cos E)
      _ ≤ |e| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one E) (abs_nonneg e)
  linarith

/-- For `|e| < 1`, `keplerMeanAnomalyFn e` is strictly increasing on `ℝ`. -/
theorem strictMono_keplerMeanAnomalyFn {e : ℝ} (he : |e| < 1) :
    StrictMono (keplerMeanAnomalyFn e) :=
  strictMono_of_deriv_pos fun E ↦ by
    rw [(hasDerivAt_keplerMeanAnomalyFn e E).deriv]
    exact one_sub_mul_cos_pos he E

/-- For `|e| < 1`, `keplerMeanAnomalyFn e` is surjective onto `ℝ`. -/
theorem surjective_keplerMeanAnomalyFn {e : ℝ} (_he : |e| < 1) :
    Function.Surjective (keplerMeanAnomalyFn e) := by
  intro M
  set a := M - |e| - 1
  set b := M + |e| + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith [abs_nonneg e]
  have hcont : Continuous (keplerMeanAnomalyFn e) := by
    rw [funext (keplerMeanAnomalyFn_apply e)]; fun_prop
  have hbound : ∀ x : ℝ, -|e| ≤ e * Real.sin x ∧ e * Real.sin x ≤ |e| := fun x ↦ by
    have h1 : |e * Real.sin x| ≤ |e| := by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (abs_nonneg e)
    exact abs_le.mp h1
  have ha_le : keplerMeanAnomalyFn e a ≤ M := by
    rw [keplerMeanAnomalyFn_apply]; dsimp [a]; linarith [(hbound a).1]
  have hb_ge : M ≤ keplerMeanAnomalyFn e b := by
    rw [keplerMeanAnomalyFn_apply]; dsimp [b]; linarith [(hbound b).2]
  obtain ⟨E, _, hE⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha_le, hb_ge⟩
  exact ⟨E, hE⟩

/-- Order isomorphism `ℝ ≃o ℝ` given by `keplerMeanAnomalyFn e` when `|e| < 1`. -/
noncomputable def keplerMeanAnomalyOrderIso {e : ℝ} (he : |e| < 1) : ℝ ≃o ℝ :=
  (strictMono_keplerMeanAnomalyFn he).orderIsoOfSurjective (keplerMeanAnomalyFn e)
    (surjective_keplerMeanAnomalyFn he)

/-- The **eccentric anomaly** `E(e, M)` solving Kepler's equation `E - e * sin E = M` for `|e| < 1`
(and defaulting to `M` when `1 ≤ |e|`). -/
noncomputable def eccentricAnomaly (e M : ℝ) : ℝ :=
  if he : |e| < 1 then (keplerMeanAnomalyOrderIso he).symm M else M

theorem eccentricAnomaly_def (e M : ℝ) :
    eccentricAnomaly e M =
      if he : |e| < 1 then (keplerMeanAnomalyOrderIso he).symm M else M := rfl

/-- Right-inverse identity `keplerMeanAnomalyFn e (eccentricAnomaly e M) = M` for `|e| < 1`. -/
theorem keplerMeanAnomalyFn_eccentricAnomaly {e : ℝ} (he : |e| < 1) (M : ℝ) :
    keplerMeanAnomalyFn e (eccentricAnomaly e M) = M := by
  have h : eccentricAnomaly e M = (keplerMeanAnomalyOrderIso he).symm M := by
    rw [eccentricAnomaly_def]; split_ifs; rfl
  rw [h]
  exact (keplerMeanAnomalyOrderIso he).apply_symm_apply M

/-- Left-inverse identity `eccentricAnomaly e (keplerMeanAnomalyFn e E) = E` for `|e| < 1`. -/
theorem eccentricAnomaly_keplerMeanAnomalyFn {e : ℝ} (he : |e| < 1) (E : ℝ) :
    eccentricAnomaly e (keplerMeanAnomalyFn e E) = E := by
  have h : eccentricAnomaly e (keplerMeanAnomalyFn e E) =
      (keplerMeanAnomalyOrderIso he).symm (keplerMeanAnomalyOrderIso he E) := by
    rw [eccentricAnomaly_def]; split_ifs; rfl
  rw [h]
  exact (keplerMeanAnomalyOrderIso he).symm_apply_apply E

/-- At zero mean anomaly, `eccentricAnomaly e 0 = 0`. -/
theorem eccentricAnomaly_zero (e : ℝ) : eccentricAnomaly e 0 = 0 := by
  by_cases he : |e| < 1
  · have h0 : keplerMeanAnomalyFn e 0 = 0 := by simp
    simpa [h0] using eccentricAnomaly_keplerMeanAnomalyFn he 0
  · simp [eccentricAnomaly_def, he]

/-- Strict monotonicity of `eccentricAnomaly e` for `|e| < 1`. -/
theorem strictMono_eccentricAnomaly {e : ℝ} (he : |e| < 1) : StrictMono (eccentricAnomaly e) := by
  have hfun : eccentricAnomaly e = (keplerMeanAnomalyOrderIso he).symm :=
    funext fun M ↦ by rw [eccentricAnomaly_def]; split_ifs; rfl
  rw [hfun]
  exact (keplerMeanAnomalyOrderIso he).symm.strictMono

/-- Continuity of `eccentricAnomaly e` for `|e| < 1`. -/
theorem continuous_eccentricAnomaly {e : ℝ} (he : |e| < 1) : Continuous (eccentricAnomaly e) := by
  have hfun : eccentricAnomaly e = (keplerMeanAnomalyOrderIso he).toHomeomorph.symm :=
    funext fun M ↦ by rw [eccentricAnomaly_def]; split_ifs; rfl
  rw [hfun]
  exact (keplerMeanAnomalyOrderIso he).toHomeomorph.continuous_symm

/-- Shifting mean anomaly by `2 * π` shifts `eccentricAnomaly e` by `2 * π` for `|e| < 1`. -/
theorem eccentricAnomaly_add_two_pi {e : ℝ} (he : |e| < 1) (M : ℝ) :
    eccentricAnomaly e (M + 2 * Real.pi) = eccentricAnomaly e M + 2 * Real.pi := by
  apply (strictMono_keplerMeanAnomalyFn he).injective
  rw [keplerMeanAnomalyFn_eccentricAnomaly he, keplerMeanAnomalyFn_add_two_pi,
    keplerMeanAnomalyFn_eccentricAnomaly he]

/-- Strict derivative of `eccentricAnomaly e` at `M` for `|e| < 1`:
`dE / dM = 1 / (1 - e * cos (eccentricAnomaly e M))`. -/
theorem hasStrictDerivAt_eccentricAnomaly {e : ℝ} (he : |e| < 1) (M : ℝ) :
    HasStrictDerivAt (eccentricAnomaly e)
      (1 / (1 - e * Real.cos (eccentricAnomaly e M))) M := by
  have hd := (hasStrictDerivAt_keplerMeanAnomalyFn e (eccentricAnomaly e M)).of_local_left_inverse
    (continuous_eccentricAnomaly he).continuousAt
    (one_sub_mul_cos_pos he (eccentricAnomaly e M)).ne'
    (.of_forall (keplerMeanAnomalyFn_eccentricAnomaly he))
  rwa [one_div]

/-- Pointwise derivative of `eccentricAnomaly e` at `M` for `|e| < 1`. -/
theorem hasDerivAt_eccentricAnomaly {e : ℝ} (he : |e| < 1) (M : ℝ) :
    HasDerivAt (eccentricAnomaly e) (1 / (1 - e * Real.cos (eccentricAnomaly e M))) M :=
  (hasStrictDerivAt_eccentricAnomaly he M).hasDerivAt

/-- Second derivative of `eccentricAnomaly e` at `M` for `|e| < 1`:
`d²E / dM² = -e * sin E / (1 - e * cos E) ^ 3`. -/
theorem hasDerivAt_deriv_eccentricAnomaly {e : ℝ} (he : |e| < 1) (M : ℝ) :
    HasDerivAt (deriv (eccentricAnomaly e))
      (-e * Real.sin (eccentricAnomaly e M) /
        (1 - e * Real.cos (eccentricAnomaly e M)) ^ 3) M := by
  have hfun : deriv (eccentricAnomaly e) =
      fun x ↦ (1 - e * Real.cos (eccentricAnomaly e x))⁻¹ := by
    ext x; rw [(hasDerivAt_eccentricAnomaly he x).deriv, one_div]
  rw [hfun]
  set E := eccentricAnomaly e M
  have hden : 1 - e * Real.cos E ≠ 0 := (one_sub_mul_cos_pos he E).ne'
  have hinner : HasDerivAt (fun x ↦ 1 - e * Real.cos (eccentricAnomaly e x))
      (e * Real.sin E * (1 / (1 - e * Real.cos E))) M := by
    have hcos := (hasDerivAt_eccentricAnomaly he M).cos
    refine ((hasDerivAt_const M (1 : ℝ)).sub (hcos.const_mul e)).congr_deriv ?_
    change 0 - e * (-Real.sin E * (1 / (1 - e * Real.cos E))) =
      e * Real.sin E * (1 / (1 - e * Real.cos E))
    ring
  refine ((hasDerivAt_inv hden).comp M hinner).congr_deriv ?_
  field_simp [hden]

/-- Explicit planar elliptical Kepler trajectory in `EuclideanSpace ℝ (Fin 3)` with parameters
`(μ, k, a, c)`, focus at `0`, second focus at `(-2 * c, 0, 0)`, semi-major axis `a`, and
half-focal distance `c`. -/
noncomputable def keplerEllipticOrbit (μ k a c : ℝ) (t : ℝ) : ℝ³ :=
  let E := eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)
  WithLp.toLp 2 ![a * Real.cos E - c, Real.sqrt (a ^ 2 - c ^ 2) * Real.sin E, 0]

theorem keplerEllipticOrbit_def (μ k a c t : ℝ) :
    keplerEllipticOrbit μ k a c t =
      WithLp.toLp 2
        ![a * Real.cos (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)) - c,
          Real.sqrt (a ^ 2 - c ^ 2) *
            Real.sin (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)),
          0] := rfl

private lemma abs_div_lt_one_of_nonneg_of_lt {c a : ℝ} (hc : 0 ≤ c) (hca : c < a) :
    |c / a| < 1 := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  rw [abs_of_nonneg (div_nonneg hc ha.le), div_lt_one ha]
  exact hca

/-- Radial norm identity `‖keplerEllipticOrbit μ k a c t‖ = a - c * cos E` for `0 ≤ c` and
`c < a`. -/
theorem norm_keplerEllipticOrbit {μ k a c : ℝ} (hc : 0 ≤ c) (hca : c < a) (t : ℝ) :
    ‖keplerEllipticOrbit μ k a c t‖ =
      a - c * Real.cos (eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)) := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have he : |c / a| < 1 := abs_div_lt_one_of_nonneg_of_lt hc hca
  set E := eccentricAnomaly (c / a) (Real.sqrt (k / (μ * a ^ 3)) * t)
  have hpos : 0 < a - c * Real.cos E := by
    have h1 := mul_pos ha (one_sub_mul_cos_pos he E)
    have h2 : a * (1 - c / a * Real.cos E) = a - c * Real.cos E := by field_simp [ha.ne']
    linarith
  have hb_sq : Real.sqrt (a ^ 2 - c ^ 2) ^ 2 = a ^ 2 - c ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ hc ha.le).mpr hca.le))
  refine (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp ?_
  rw [keplerEllipticOrbit_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Real.norm_eq_abs, sq_abs]
  change (a * Real.cos E - c) ^ 2 + (Real.sqrt (a ^ 2 - c ^ 2) * Real.sin E) ^ 2 + 0 ^ 2 =
    (a - c * Real.cos E) ^ 2
  rw [mul_pow, hb_sq]
  linear_combination (a ^ 2 - c ^ 2) * Real.cos_sq_add_sin_sq E

/-- First time derivative of `keplerEllipticOrbit μ k a c` for `0 ≤ c` and `c < a`. -/
theorem hasDerivAt_keplerEllipticOrbit {μ k a c : ℝ} (hc : 0 ≤ c) (hca : c < a) (t : ℝ) :
    let ω := Real.sqrt (k / (μ * a ^ 3))
    let E := eccentricAnomaly (c / a) (ω * t)
    HasDerivAt (keplerEllipticOrbit μ k a c)
      (WithLp.toLp 2
        ![-a ^ 2 * ω * Real.sin E / (a - c * Real.cos E),
          a * Real.sqrt (a ^ 2 - c ^ 2) * ω * Real.cos E / (a - c * Real.cos E),
          0]) t := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have he : |c / a| < 1 := abs_div_lt_one_of_nonneg_of_lt hc hca
  set ω := Real.sqrt (k / (μ * a ^ 3))
  set E := eccentricAnomaly (c / a) (ω * t)
  have hden : a - c * Real.cos E ≠ 0 := by
    have h1 := mul_pos ha (one_sub_mul_cos_pos he E)
    have h2 : a * (1 - c / a * Real.cos E) = a - c * Real.cos E := by field_simp [ha.ne']
    linarith
  have h1e : 1 - c / a * Real.cos E ≠ 0 := (one_sub_mul_cos_pos he E).ne'
  have hE : HasDerivAt (fun s ↦ eccentricAnomaly (c / a) (ω * s))
      (a * ω / (a - c * Real.cos E)) t := by
    have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    refine ((hasDerivAt_eccentricAnomaly he (ω * t)).comp t hωt).congr_deriv ?_
    change 1 / (1 - c / a * Real.cos E) * ω = a * ω / (a - c * Real.cos E)
    field_simp [ha.ne', hden, h1e]
  refine hasDerivAt_euclidean3_iff.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, keplerEllipticOrbit_def, Matrix.cons_val_zero]
    refine ((hE.cos.const_mul a).sub_const c).congr_deriv ?_
    change a * (-Real.sin E * (a * ω / (a - c * Real.cos E))) =
      -a ^ 2 * ω * Real.sin E / (a - c * Real.cos E)
    field_simp [hden]
  · simp only [Fin.mk_one, Fin.isValue, keplerEllipticOrbit_def, Matrix.cons_val_one]
    refine (hE.sin.const_mul (Real.sqrt (a ^ 2 - c ^ 2))).congr_deriv ?_
    change Real.sqrt (a ^ 2 - c ^ 2) * (Real.cos E * (a * ω / (a - c * Real.cos E))) =
      a * Real.sqrt (a ^ 2 - c ^ 2) * ω * Real.cos E / (a - c * Real.cos E)
    field_simp [hden]
  · simp only [Fin.reduceFinMk, Fin.isValue, keplerEllipticOrbit_def, Matrix.cons_val_two]
    have hc : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    simpa [Fin.isValue] using hc

/-- Second time derivative of `keplerEllipticOrbit μ k a c`: for `0 < μ`, `0 < k`, `0 ≤ c`, and
`c < a`, the acceleration equals `-(k / (μ * ‖r t‖ ^ 3)) • r t`. -/
theorem hasDerivAt_deriv_keplerEllipticOrbit {μ k a c : ℝ} (hμ : 0 < μ) (hk : 0 < k)
    (hc : 0 ≤ c) (hca : c < a) (t : ℝ) :
    HasDerivAt (deriv (keplerEllipticOrbit μ k a c))
      (-(k / (μ * ‖keplerEllipticOrbit μ k a c t‖ ^ 3)) • keplerEllipticOrbit μ k a c t) t := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have he : |c / a| < 1 := abs_div_lt_one_of_nonneg_of_lt hc hca
  set ω := Real.sqrt (k / (μ * a ^ 3))
  have hω_sq : ω ^ 2 = k / (μ * a ^ 3) := Real.sq_sqrt (by positivity)
  have hd_eq : deriv (keplerEllipticOrbit μ k a c) = fun s ↦
      let Es := eccentricAnomaly (c / a) (ω * s)
      WithLp.toLp 2
        ![-a ^ 2 * ω * Real.sin Es / (a - c * Real.cos Es),
          a * Real.sqrt (a ^ 2 - c ^ 2) * ω * Real.cos Es / (a - c * Real.cos Es), 0] :=
    funext fun s ↦ (hasDerivAt_keplerEllipticOrbit hc hca s).deriv
  rw [hd_eq, norm_keplerEllipticOrbit hc hca t]
  set E := eccentricAnomaly (c / a) (ω * t)
  have hden : a - c * Real.cos E ≠ 0 := by
    have h1 := mul_pos ha (one_sub_mul_cos_pos he E)
    have h2 : a * (1 - c / a * Real.cos E) = a - c * Real.cos E := by field_simp [ha.ne']
    linarith
  have h1e : 1 - c / a * Real.cos E ≠ 0 := (one_sub_mul_cos_pos he E).ne'
  have hE : HasDerivAt (fun s ↦ eccentricAnomaly (c / a) (ω * s))
      (a * ω / (a - c * Real.cos E)) t := by
    have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    refine ((hasDerivAt_eccentricAnomaly he (ω * t)).comp t hωt).congr_deriv ?_
    change 1 / (1 - c / a * Real.cos E) * ω = a * ω / (a - c * Real.cos E)
    field_simp [ha.ne', hden, h1e]
  have hnum_sin : HasDerivAt (fun s ↦ -a ^ 2 * ω * Real.sin (eccentricAnomaly (c / a) (ω * s)))
      (-a ^ 2 * ω * (Real.cos E * (a * ω / (a - c * Real.cos E)))) t :=
    (hE.sin.const_mul (-a ^ 2 * ω)).congr_deriv (by ring)
  have hnum_cos : HasDerivAt
      (fun s ↦ a * Real.sqrt (a ^ 2 - c ^ 2) * ω * Real.cos (eccentricAnomaly (c / a) (ω * s)))
      (a * Real.sqrt (a ^ 2 - c ^ 2) * ω * (-Real.sin E * (a * ω / (a - c * Real.cos E)))) t :=
    (hE.cos.const_mul (a * Real.sqrt (a ^ 2 - c ^ 2) * ω)).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun s ↦ a - c * Real.cos (eccentricAnomaly (c / a) (ω * s)))
      (c * Real.sin E * (a * ω / (a - c * Real.cos E))) t :=
    ((hasDerivAt_const t a).sub (hE.cos.const_mul c)).congr_deriv (by ring)
  have hpyth := Real.cos_sq_add_sin_sq E
  have hω_lin : μ * a ^ 3 * ω ^ 2 = k := by rw [hω_sq]; field_simp [hμ.ne', ha.ne']
  refine hasDerivAt_euclidean3_iff.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, keplerEllipticOrbit_def,
      Matrix.cons_val_zero]
    refine (hnum_sin.div hden_d hden).congr_deriv ?_
    change ((-a ^ 2 * ω * (Real.cos E * (a * ω / (a - c * Real.cos E))) * (a - c * Real.cos E) -
          -a ^ 2 * ω * Real.sin E * (c * Real.sin E * (a * ω / (a - c * Real.cos E)))) /
        (a - c * Real.cos E) ^ 2) =
      -(k / (μ * (a - c * Real.cos E) ^ 3)) * (a * Real.cos E - c)
    field_simp [hden, hμ.ne']
    have hsin_sq : Real.sin E ^ 2 = 1 - Real.cos E ^ 2 := by linarith
    rw [hsin_sq, ← hω_lin]
    ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, keplerEllipticOrbit_def,
      Matrix.cons_val_one]
    refine (hnum_cos.div hden_d hden).congr_deriv ?_
    change ((a * Real.sqrt (a ^ 2 - c ^ 2) * ω * (-Real.sin E * (a * ω / (a - c * Real.cos E))) *
            (a - c * Real.cos E) -
          a * Real.sqrt (a ^ 2 - c ^ 2) * ω * Real.cos E *
            (c * Real.sin E * (a * ω / (a - c * Real.cos E)))) /
        (a - c * Real.cos E) ^ 2) =
      -(k / (μ * (a - c * Real.cos E) ^ 3)) * (Real.sqrt (a ^ 2 - c ^ 2) * Real.sin E)
    field_simp [hden, hμ.ne']
    rw [← hω_lin]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply, smul_eq_mul, keplerEllipticOrbit_def,
      Matrix.cons_val_two]
    have hc : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    convert hc using 1 <;> simp

/-- **Global Kepler solution theorem for `keplerEllipticOrbit`.** For `0 < μ`, `0 < k`, `0 ≤ c`,
and `c < a`, `keplerEllipticOrbit μ k a c` solves `IsKeplerSolution μ k · Set.univ`. -/
theorem isKeplerSolution_keplerEllipticOrbit {μ k a c : ℝ} (hμ : 0 < μ) (hk : 0 < k)
    (hc : 0 ≤ c) (hca : c < a) :
    IsKeplerSolution μ k (keplerEllipticOrbit μ k a c) Set.univ := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have he : |c / a| < 1 := abs_div_lt_one_of_nonneg_of_lt hc hca
  intro t _
  set ω := Real.sqrt (k / (μ * a ^ 3))
  have hr_pos : 0 < ‖keplerEllipticOrbit μ k a c t‖ := by
    rw [norm_keplerEllipticOrbit hc hca t]
    have h1 := mul_pos ha (one_sub_mul_cos_pos he (eccentricAnomaly (c / a) (ω * t)))
    have h2 : a * (1 - c / a * Real.cos (eccentricAnomaly (c / a) (ω * t))) =
        a - c * Real.cos (eccentricAnomaly (c / a) (ω * t)) := by field_simp [ha.ne']
    linarith
  refine ⟨norm_pos_iff.mp hr_pos, (hasDerivAt_keplerEllipticOrbit hc hca t).differentiableAt,
    (hasDerivAt_deriv_keplerEllipticOrbit hμ hk hc hca t).differentiableAt, ?_⟩
  rw [(hasDerivAt_deriv_keplerEllipticOrbit hμ hk hc hca t).deriv, keplerForceField_apply,
    smul_smul]
  congr 1
  field_simp [hμ.ne', hr_pos.ne']

/-- Angular momentum of `keplerEllipticOrbit μ k a c` equals `(0, 0, √(μ * k * (a^2 - c^2) / a))`
for all `t : ℝ`. -/
theorem angularMomentumVec_keplerEllipticOrbit {μ k a c : ℝ} (hμ : 0 < μ) (hk : 0 < k)
    (hc : 0 ≤ c) (hca : c < a) (t : ℝ) :
    angularMomentumVec (keplerEllipticOrbit μ k a c t)
        (momentumVec μ (deriv (keplerEllipticOrbit μ k a c) t)) =
      WithLp.toLp 2 ![0, 0, Real.sqrt (μ * k * (a ^ 2 - c ^ 2) / a)] := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have hsub : 0 < a - c := sub_pos.mpr hca
  have hb2 : 0 ≤ a ^ 2 - c ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hc ha.le).mpr hca.le)
  have hsol := isKeplerSolution_keplerEllipticOrbit hμ hk hc hca
  rw [angularMomentumVec_conserved isPreconnected_univ hsol.isNewtonSolution_centralForceField
    (Set.mem_univ 0) (Set.mem_univ t)]
  rw [(hasDerivAt_keplerEllipticOrbit hc hca 0).deriv, keplerEllipticOrbit_def, mul_zero,
    eccentricAnomaly_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  ext i
  rw [angularMomentumVec_apply, momentumVec_apply]
  fin_cases i
  · simp [EuclideanSpace.cross3_apply_zero]
  · simp [EuclideanSpace.cross3_apply_one]
  · simp only [Fin.reduceFinMk, Fin.isValue, EuclideanSpace.cross3_apply_two, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hzero : -a ^ 2 * Real.sqrt (k / (μ * a ^ 3)) * 0 / (a - c * 1) = 0 := by ring
    change (a - c) * (μ * (a * Real.sqrt (a ^ 2 - c ^ 2) *
        Real.sqrt (k / (μ * a ^ 3)) * 1 / (a - c * 1))) -
        0 * (μ * (-a ^ 2 * Real.sqrt (k / (μ * a ^ 3)) * 0 / (a - c * 1))) =
      Real.sqrt (μ * k * (a ^ 2 - c ^ 2) / a)
    rw [hzero, mul_zero, mul_zero, sub_zero, mul_one, mul_one, mul_left_comm,
      mul_div_cancel₀ _ hsub.ne']
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hb2, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp [hμ.ne', ha.ne']

/-- Non-collinearity (`angularMomentumVec ≠ 0`) of `keplerEllipticOrbit μ k a c` for `0 < μ`,
`0 < k`, `0 ≤ c`, and `c < a`. -/
theorem angularMomentumVec_keplerEllipticOrbit_ne_zero {μ k a c : ℝ} (hμ : 0 < μ) (hk : 0 < k)
    (hc : 0 ≤ c) (hca : c < a) (t : ℝ) :
    angularMomentumVec (keplerEllipticOrbit μ k a c t)
        (momentumVec μ (deriv (keplerEllipticOrbit μ k a c) t)) ≠ 0 := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have hb2 : 0 < a ^ 2 - c ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hc ha.le).mpr hca)
  rw [angularMomentumVec_keplerEllipticOrbit hμ hk hc hca t]
  intro h0
  have h2 := congrArg (fun x : ℝ³ ↦ x.ofLp 2) h0
  simp only [Fin.isValue, Matrix.cons_val_two, PiLp.zero_apply] at h2
  exact (Real.sqrt_pos.mpr (by positivity)).ne' h2

/-- Total Kepler energy of `keplerEllipticOrbit μ k a c` equals `-k / (2 * a)` at all `t : ℝ`. -/
theorem keplerEnergy_keplerEllipticOrbit {μ k a c : ℝ} (hμ : 0 < μ) (hk : 0 < k)
    (hc : 0 ≤ c) (hca : c < a) (t : ℝ) :
    keplerEnergy μ k (keplerEllipticOrbit μ k a c t)
        (momentumVec μ (deriv (keplerEllipticOrbit μ k a c) t)) = -k / (2 * a) := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have hsub : 0 < a - c := sub_pos.mpr hca
  have hb2 : 0 ≤ a ^ 2 - c ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hc ha.le).mpr hca.le)
  have hsol := isKeplerSolution_keplerEllipticOrbit hμ hk hc hca
  rw [keplerEnergy_conserved hμ.ne' isPreconnected_univ hsol (Set.mem_univ 0) (Set.mem_univ t),
    keplerEnergy_apply, norm_keplerEllipticOrbit hc hca 0,
    (hasDerivAt_keplerEllipticOrbit hc hca 0).deriv, momentumVec_apply, norm_smul,
    Real.norm_eq_abs, abs_of_pos hμ, mul_zero, eccentricAnomaly_zero, Real.cos_zero, Real.sin_zero,
    mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Real.norm_eq_abs, sq_abs]
  change (μ ^ 2 *
      ((-a ^ 2 * Real.sqrt (k / (μ * a ^ 3)) * 0 / (a - c * 1)) ^ 2 +
        (a * Real.sqrt (a ^ 2 - c ^ 2) * Real.sqrt (k / (μ * a ^ 3)) * 1 / (a - c * 1)) ^ 2 +
        0 ^ 2)) / (2 * μ) - k / (a - c * 1) = -k / (2 * a)
  rw [show -a ^ 2 * Real.sqrt (k / (μ * a ^ 3)) * 0 / (a - c * 1) = 0 by ring,
    show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, add_zero, mul_one, mul_one,
    div_pow, mul_pow, mul_pow, Real.sq_sqrt hb2, Real.sq_sqrt (by positivity)]
  field_simp [hμ.ne', ha.ne', hsub.ne']
  ring

/-- Orbital parameters `(a, b, c, e)` of `keplerEllipticOrbit μ k a c` for `0 < μ`, `0 < k`,
`0 ≤ c`, and `c < a`. -/
theorem orbitalParams_keplerEllipticOrbit {μ k a c : ℝ} (hμ : 0 < μ) (hk : 0 < k)
    (hc : 0 ≤ c) (hca : c < a) (t : ℝ) :
    let r := keplerEllipticOrbit μ k a c t
    let p := momentumVec μ (deriv (keplerEllipticOrbit μ k a c) t)
    keplerSemiMajorAxis μ k r p = a ∧
      keplerSemiMinorAxis μ k r p = Real.sqrt (a ^ 2 - c ^ 2) ∧
      keplerFocalHalfDist μ k r p = c ∧
      keplerEccentricity μ k r p = c / a := by
  have ha : 0 < a := lt_of_le_of_lt hc hca
  have hb2 : 0 ≤ a ^ 2 - c ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hc ha.le).mpr hca.le)
  set r := keplerEllipticOrbit μ k a c t
  set p := momentumVec μ (deriv (keplerEllipticOrbit μ k a c) t)
  have hH : keplerEnergy μ k r p = -k / (2 * a) := keplerEnergy_keplerEllipticOrbit hμ hk hc hca t
  have hH_neg : keplerEnergy μ k r p < 0 := by
    rw [hH]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hr_ne : r ≠ 0 :=
    (isKeplerSolution_keplerEllipticOrbit hμ hk hc hca).isNewtonSolution.ne_zero (Set.mem_univ t)
  have ha_eq : keplerSemiMajorAxis μ k r p = a := by
    rw [keplerSemiMajorAxis_apply, hH]; field_simp [hk.ne', ha.ne']
  have hL_sq : ‖angularMomentumVec r p‖ ^ 2 = μ * k * (a ^ 2 - c ^ 2) / a := by
    rw [angularMomentumVec_keplerEllipticOrbit hμ hk hc hca t, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add]
    exact Real.sq_sqrt (by positivity)
  have hb_eq : keplerSemiMinorAxis μ k r p = Real.sqrt (a ^ 2 - c ^ 2) := by
    rw [keplerSemiMinorAxis_apply, hL_sq, hH]
    congr 1; field_simp [hμ.ne', hk.ne', ha.ne']
  have hc_nonneg : 0 ≤ keplerFocalHalfDist μ k r p := by
    rw [keplerFocalHalfDist_apply]
    exact div_nonneg (norm_nonneg _) (by linarith [mul_neg_of_pos_of_neg hμ hH_neg])
  have hc_eq : keplerFocalHalfDist μ k r p = c := by
    have hpyth := keplerSemiMajorAxis_sq_eq_add_sq hμ hr_ne hH_neg
    rw [ha_eq, hb_eq, Real.sq_sqrt hb2] at hpyth
    exact (sq_eq_sq₀ hc_nonneg hc).mp (by linarith)
  have he_eq : keplerEccentricity μ k r p = c / a := by
    rw [keplerEccentricity_eq_div hμ hr_ne hH_neg, hc_eq, ha_eq]
  exact ⟨ha_eq, hb_eq, hc_eq, he_eq⟩

/-- Non-vacuity witness: there exists a global solution of `IsKeplerSolution 1 1 · Set.univ` with
strictly negative energy, nonzero angular momentum, semi-major axis `2`, and strictly non-circular
eccentricity `1 / 2`. -/
theorem exists_noncircular_elliptic_keplerSolution :
    ∃ r : ℝ → ℝ³,
      IsKeplerSolution 1 1 r Set.univ ∧
      angularMomentumVec (r 0) (momentumVec 1 (deriv r 0)) ≠ 0 ∧
      keplerEnergy 1 1 (r 0) (momentumVec 1 (deriv r 0)) = -1 / 4 ∧
      keplerSemiMajorAxis 1 1 (r 0) (momentumVec 1 (deriv r 0)) = 2 ∧
      keplerEccentricity 1 1 (r 0) (momentumVec 1 (deriv r 0)) = 1 / 2 := by
  refine ⟨keplerEllipticOrbit 1 1 2 1,
    isKeplerSolution_keplerEllipticOrbit zero_lt_one zero_lt_one zero_le_one one_lt_two,
    angularMomentumVec_keplerEllipticOrbit_ne_zero zero_lt_one zero_lt_one zero_le_one one_lt_two 0,
    ?_, ?_, ?_⟩
  · rw [keplerEnergy_keplerEllipticOrbit zero_lt_one zero_lt_one zero_le_one one_lt_two 0]; norm_num
  · exact (orbitalParams_keplerEllipticOrbit zero_lt_one zero_lt_one zero_le_one one_lt_two 0).1
  · simpa using
      (orbitalParams_keplerEllipticOrbit zero_lt_one zero_lt_one zero_le_one one_lt_two 0).2.2.2

/-! ### Part 3: Universal global periodicity, full-ellipse range, area law, and harmonic law -/

/-- Orbital period `T = 2 * π * √(μ * (-k / (2 * H)) ^ 3 / k)` of a negative-energy Kepler orbit
with reduced mass `μ`, coupling constant `k`, and total energy `H < 0`. -/
noncomputable def keplerOrbitalPeriod (μ k H : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt (μ * (-k / (2 * H)) ^ 3 / k)

theorem keplerOrbitalPeriod_def (μ k H : ℝ) :
    keplerOrbitalPeriod μ k H = 2 * Real.pi * Real.sqrt (μ * (-k / (2 * H)) ^ 3 / k) := rfl

@[simp, grind =]
theorem keplerOrbitalPeriod_apply (μ k H : ℝ) :
    keplerOrbitalPeriod μ k H = 2 * Real.pi * Real.sqrt (μ * (-k / (2 * H)) ^ 3 / k) := rfl

/-- Strict positivity of `keplerOrbitalPeriod μ k H` for `0 < μ`, `0 < k`, and `H < 0`. -/
theorem keplerOrbitalPeriod_pos {μ k H : ℝ} (hμ : 0 < μ) (hk : 0 < k) (hH : H < 0) :
    0 < keplerOrbitalPeriod μ k H := by
  have ha : 0 < -k / (2 * H) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [keplerOrbitalPeriod_apply]
  exact mul_pos Real.two_pi_pos (Real.sqrt_pos.mpr (by positivity))

/-- Algebraic area–period identity `π * a * b = ‖L‖ * T / (2 * μ)` for `0 < μ` and
`H = keplerEnergy μ k r p < 0` with `r ≠ 0`. -/
theorem pi_mul_semiMajor_mul_semiMinor_eq {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    Real.pi * keplerSemiMajorAxis μ k r p * keplerSemiMinorAxis μ k r p =
      ‖angularMomentumVec r p‖ * keplerOrbitalPeriod μ k (keplerEnergy μ k r p) / (2 * μ) := by
  have hk : 0 < k := gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH
  have ha : 0 < keplerSemiMajorAxis μ k r p := keplerSemiMajorAxis_pos hμ.le hr hH
  have hT : 0 < keplerOrbitalPeriod μ k (keplerEnergy μ k r p) :=
    keplerOrbitalPeriod_pos hμ hk hH
  have hb_nonneg : 0 ≤ keplerSemiMinorAxis μ k r p := by
    rw [keplerSemiMinorAxis_apply]; exact Real.sqrt_nonneg _
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  have hb4 := four_mul_keplerSemiMinorAxis_sq hμ.le hH.le
  have hT_sq : keplerOrbitalPeriod μ k (keplerEnergy μ k r p) ^ 2 =
      4 * Real.pi ^ 2 * (μ * keplerSemiMajorAxis μ k r p ^ 3 / k) := by
    rw [keplerOrbitalPeriod_apply, ← keplerSemiMajorAxis_apply, mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  have ha_H : keplerEnergy μ k r p = -k / (2 * keplerSemiMajorAxis μ k r p) := by
    have h2 := two_mul_keplerSemiMajorAxis μ k r p
    have hH_ne : keplerEnergy μ k r p ≠ 0 := hH.ne
    field_simp [ha.ne', hH_ne] at h2 ⊢
    linarith
  have hb_sq : keplerSemiMinorAxis μ k r p ^ 2 =
      ‖angularMomentumVec r p‖ ^ 2 * keplerSemiMajorAxis μ k r p / (μ * k) := by
    rw [ha_H] at hb4
    field_simp [hμ.ne', hk.ne', ha.ne'] at hb4 ⊢
    linarith
  rw [mul_pow, mul_pow, div_pow, mul_pow, hb_sq, hT_sq]
  field_simp [hμ.ne', hk.ne']
  ring

private lemma exists_angle_of_sq_add_sq_eq_one {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = u ∧ Real.sin θ = v := by
  have hu_abs : |u| ≤ 1 := by
    have h1 : u ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg v]
    simpa using sq_le_sq.mp h1
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu_abs
  have hv_sq : Real.sqrt (1 - u ^ 2) = |v| := by
    rw [show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 v with hv | hv
  · refine ⟨Real.arccos u, Real.cos_arccos hu1 hu2, ?_⟩
    rw [Real.sin_arccos, hv_sq, abs_of_nonneg hv]
  · refine ⟨-Real.arccos u, by rw [Real.cos_neg, Real.cos_arccos hu1 hu2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hv_sq, abs_of_neg hv, neg_neg]

private lemma exists_unit_circle_lift {u v : ℝ → ℝ} (t₀ : ℝ)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hu' : Continuous (deriv u)) (hv' : Continuous (deriv v))
    (huv : ∀ t : ℝ, u t ^ 2 + v t ^ 2 = 1) :
    ∃ E : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt E (u t * deriv v t - v t * deriv u t) t) ∧
      (∀ t : ℝ, u t = Real.cos (E t) ∧ v t = Real.sin (E t)) := by
  obtain ⟨E₀, hcos₀, hsin₀⟩ := exists_angle_of_sq_add_sq_eq_one (huv t₀)
  set ω : ℝ → ℝ := fun τ ↦ u τ * deriv v τ - v τ * deriv u τ
  have hω_cont : Continuous ω := (hu.continuous.mul hv').sub (hv.continuous.mul hu')
  set E : ℝ → ℝ := fun t ↦ E₀ + ∫ τ in t₀..t, ω τ
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (ω t) t := fun t ↦ by
    have hi := intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable t₀ t)
      (hω_cont.stronglyMeasurableAtFilter _ _) hω_cont.continuousAt
    simpa [E] using hi.const_add E₀
  have horth : ∀ t : ℝ, u t * deriv u t + v t * deriv v t = 0 := fun t ↦ by
    have hd : HasDerivAt (fun s ↦ u s ^ 2 + v s ^ 2)
        (2 * (u t * deriv u t + v t * deriv v t)) t := by
      have h1 := ((hu t).hasDerivAt.pow 2).add ((hv t).hasDerivAt.pow 2)
      exact h1.congr_deriv (by ring)
    have hconst : HasDerivAt (fun s : ℝ ↦ u s ^ 2 + v s ^ 2) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (.of_forall fun s ↦ huv s)
    linarith [hd.unique hconst]
  have hu_ω : ∀ t : ℝ, deriv u t = -v t * ω t := fun t ↦ by
    have hu1 : u t ^ 2 + v t ^ 2 = 1 := huv t
    have h0 : u t * deriv u t + v t * deriv v t = 0 := horth t
    have hcalc : deriv u t - (-v t * ω t) =
        deriv u t * (1 - (u t ^ 2 + v t ^ 2)) + u t * (u t * deriv u t + v t * deriv v t) := by
      dsimp [ω]; ring
    rw [hu1, h0, sub_self, mul_zero, mul_zero, add_zero] at hcalc
    exact sub_eq_zero.mp hcalc
  have hv_ω : ∀ t : ℝ, deriv v t = u t * ω t := fun t ↦ by
    have hu1 : u t ^ 2 + v t ^ 2 = 1 := huv t
    have h0 : u t * deriv u t + v t * deriv v t = 0 := horth t
    have hcalc : deriv v t - u t * ω t =
        deriv v t * (1 - (u t ^ 2 + v t ^ 2)) + v t * (u t * deriv u t + v t * deriv v t) := by
      dsimp [ω]; ring
    rw [hu1, h0, sub_self, mul_zero, mul_zero, add_zero] at hcalc
    exact sub_eq_zero.mp hcalc
  set g₁ : ℝ → ℝ := fun t ↦ u t * Real.cos (E t) + v t * Real.sin (E t)
  set g₂ : ℝ → ℝ := fun t ↦ v t * Real.cos (E t) - u t * Real.sin (E t)
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ 0 t := fun t ↦ by
    refine (((hu t).hasDerivAt.mul (hE_deriv t).cos).add
      ((hv t).hasDerivAt.mul (hE_deriv t).sin)).congr_deriv ?_
    rw [hu_ω t, hv_ω t]; ring
  have hg₂_deriv : ∀ t : ℝ, HasDerivAt g₂ 0 t := fun t ↦ by
    refine (((hv t).hasDerivAt.mul (hE_deriv t).cos).sub
      ((hu t).hasDerivAt.mul (hE_deriv t).sin)).congr_deriv ?_
    rw [hu_ω t, hv_ω t]; ring
  have hE₀_at : E t₀ = E₀ := by simp [E]
  have hg₁_eq : ∀ t : ℝ, g₁ t = 1 := fun t ↦ by
    rw [eq_of_hasDerivAt_zero isPreconnected_univ (fun s _ ↦ hg₁_deriv s)
      (Set.mem_univ t₀) (Set.mem_univ t)]
    dsimp [g₁]; rw [hE₀_at, hcos₀, hsin₀, ← sq, ← sq]; exact huv t₀
  have hg₂_eq : ∀ t : ℝ, g₂ t = 0 := fun t ↦ by
    rw [eq_of_hasDerivAt_zero isPreconnected_univ (fun s _ ↦ hg₂_deriv s)
      (Set.mem_univ t₀) (Set.mem_univ t)]
    dsimp [g₂]; rw [hE₀_at, hcos₀, hsin₀]; ring
  refine ⟨E, hE_deriv, fun t ↦ ?_⟩
  have h1 := hg₁_eq t; have h2 := hg₂_eq t
  dsimp [g₁, g₂] at h1 h2
  have hpyth := Real.cos_sq_add_sin_sq (E t)
  exact ⟨by linear_combination Real.cos (E t) * h1 - Real.sin (E t) * h2 - u t * hpyth,
    by linear_combination Real.sin (E t) * h1 + Real.cos (E t) * h2 - v t * hpyth⟩

private lemma exists_aligned_orbital_frame {L₀ K₀ r₀ : ℝ³} (hL₀ : L₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (hK_mem : K₀ ∈ orbitalPlane L₀) (hr_mem : r₀ ∈ orbitalPlane L₀) :
    ∃ e₁ e₂ : ℝ³,
      e₁ ∈ orbitalPlane L₀ ∧ e₂ ∈ orbitalPlane L₀ ∧
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      K₀ = ‖K₀‖ • e₁ ∧
      EuclideanSpace.cross3 e₁ e₂ = (1 / ‖L₀‖) • L₀ ∧
      ∀ z ∈ orbitalPlane L₀, z = ⟪z, e₁⟫_ℝ • e₁ + ⟪z, e₂⟫_ℝ • e₂ := by
  have hL_pos : 0 < ‖L₀‖ := norm_pos_iff.mpr hL₀
  set n₀ : ℝ³ := (1 / ‖L₀‖) • L₀
  have hn₀_norm : ‖n₀‖ = 1 := by
    dsimp [n₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL_pos),
      one_div_mul_cancel hL_pos.ne']
  set e₁ : ℝ³ := if K₀ = 0 then (1 / ‖r₀‖) • r₀ else (1 / ‖K₀‖) • K₀
  have he₁_mem : e₁ ∈ orbitalPlane L₀ := by
    dsimp [e₁]; split_ifs
    · exact Submodule.smul_mem _ _ hr_mem
    · exact Submodule.smul_mem _ _ hK_mem
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]; split_ifs with hK
    · have hr_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr_pos),
        one_div_mul_cancel hr_pos.ne']
    · have hK_pos : 0 < ‖K₀‖ := norm_pos_iff.mpr hK
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hK_pos),
        one_div_mul_cancel hK_pos.ne']
  have hK_eq : K₀ = ‖K₀‖ • e₁ := by
    dsimp [e₁]; split_ifs with hK
    · simp [hK]
    · rw [smul_smul, mul_one_div_cancel (norm_ne_zero_iff.mpr hK), one_smul]
  have hn₀_e₁ : ⟪n₀, e₁⟫_ℝ = 0 := by
    dsimp [n₀]; rw [real_inner_smul_left, mem_orbitalPlane_iff.mp he₁_mem, mul_zero]
  set e₂ : ℝ³ := EuclideanSpace.cross3 n₀ e₁
  have he₂_mem : e₂ ∈ orbitalPlane L₀ := by
    rw [mem_orbitalPlane_iff]
    have h1 : ⟪n₀, e₂⟫_ℝ = 0 := EuclideanSpace.inner_self_cross3 n₀ e₁
    dsimp [n₀] at h1; rw [real_inner_smul_left] at h1
    exact (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero hL_pos.ne')
  have he₁_e₂ : ⟪e₁, e₂⟫_ℝ = 0 := EuclideanSpace.inner_cross3_self n₀ e₁
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]; rw [EuclideanSpace.norm_cross3_of_inner_eq_zero hn₀_e₁, hn₀_norm, he₁_norm, mul_one]
  have he₁_n₀ : ⟪e₁, n₀⟫_ℝ = 0 := by rw [real_inner_comm, hn₀_e₁]
  have hcross_e : EuclideanSpace.cross3 e₁ e₂ = n₀ := by
    dsimp [e₂]
    rw [EuclideanSpace.cross3_cross3, real_inner_self_eq_norm_sq, he₁_norm, he₁_n₀]
    simp
  refine ⟨e₁, e₂, he₁_mem, he₂_mem, he₁_norm, he₂_norm, he₁_e₂, hK_eq, hcross_e, fun z hz ↦ ?_⟩
  have hnz : ⟪n₀, z⟫_ℝ = 0 := by
    dsimp [n₀]; rw [real_inner_smul_left, mem_orbitalPlane_iff.mp hz, mul_zero]
  have hzn : ⟪z, n₀⟫_ℝ = 0 := by rw [real_inner_comm, hnz]
  have hz1 : EuclideanSpace.cross3 (EuclideanSpace.cross3 n₀ z) n₀ = z := by
    rw [EuclideanSpace.cross3_cross3_left, real_inner_self_eq_norm_sq, hn₀_norm, hzn]
    simp
  have hz2 : z = ⟪EuclideanSpace.cross3 n₀ z, e₂⟫_ℝ • e₁ -
      ⟪EuclideanSpace.cross3 n₀ z, e₁⟫_ℝ • e₂ := by
    conv_lhs => rw [← hz1, ← hcross_e]
    rw [EuclideanSpace.cross3_cross3, hcross_e]
  have hc1 : ⟪EuclideanSpace.cross3 n₀ z, e₂⟫_ℝ = ⟪z, e₁⟫_ℝ := by
    dsimp [e₂]
    rw [EuclideanSpace.inner_cross3_cross3, real_inner_self_eq_norm_sq, hn₀_norm, hn₀_e₁]
    ring
  have hc2 : -⟪EuclideanSpace.cross3 n₀ z, e₁⟫_ℝ = ⟪z, e₂⟫_ℝ := by
    rw [← EuclideanSpace.inner_cross3_eq, EuclideanSpace.cross3_anticomm z e₁, inner_neg_right,
      neg_neg, EuclideanSpace.inner_cross3_eq, real_inner_comm]
  exact hz2.trans (by rw [hc1, sub_eq_add_neg, ← neg_smul, hc2])

private lemma unit_ellipse_coords_of_isKeplerSolution {μ k : ℝ} (hμ : 0 < μ)
    {r : ℝ → ℝ³} (h : IsKeplerSolution μ k r Set.univ) (t₀ : ℝ)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0)
    {e₁ e₂ : ℝ³} (he₁_norm : ‖e₁‖ = 1) (he₂_norm : ‖e₂‖ = 1) (he₁_e₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (hK_eq : lenzVec μ k (r t₀) (momentumVec μ (deriv r t₀)) =
      ‖lenzVec μ k (r t₀) (momentumVec μ (deriv r t₀))‖ • e₁)
    (hcross_e : EuclideanSpace.cross3 e₁ e₂ =
      (1 / ‖angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀))‖) •
        angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)))
    (hdecomp : ∀ z ∈ orbitalPlane (angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀))),
      z = ⟪z, e₁⟫_ℝ • e₁ + ⟪z, e₂⟫_ℝ • e₂) :
    let p₀ := momentumVec μ (deriv r t₀)
    let H₀ := keplerEnergy μ k (r t₀) p₀
    let a₀ := keplerSemiMajorAxis μ k (r t₀) p₀
    let b₀ := keplerSemiMinorAxis μ k (r t₀) p₀
    let c₀ := keplerFocalHalfDist μ k (r t₀) p₀
    let T := keplerOrbitalPeriod μ k H₀
    let u := fun t ↦ (⟪r t, e₁⟫_ℝ + c₀) / a₀
    let v := fun t ↦ ⟪r t, e₂⟫_ℝ / b₀
    (∀ t : ℝ, u t ^ 2 + v t ^ 2 = 1) ∧
    (∀ t : ℝ, HasDerivAt u (⟪deriv r t, e₁⟫_ℝ / a₀) t) ∧
    (∀ t : ℝ, HasDerivAt v (⟪deriv r t, e₂⟫_ℝ / b₀) t) ∧
    (∀ t : ℝ, (1 - c₀ / a₀ * u t) * (u t * deriv v t - v t * deriv u t) = 2 * Real.pi / T) := by
  set p₀ := momentumVec μ (deriv r t₀)
  set L₀ := angularMomentumVec (r t₀) p₀
  set H₀ := keplerEnergy μ k (r t₀) p₀
  set K₀ := lenzVec μ k (r t₀) p₀
  set a₀ := keplerSemiMajorAxis μ k (r t₀) p₀
  set b₀ := keplerSemiMinorAxis μ k (r t₀) p₀
  set c₀ := keplerFocalHalfDist μ k (r t₀) p₀
  set T := keplerOrbitalPeriod μ k H₀
  have hr₀ : r t₀ ≠ 0 := h.isNewtonSolution.ne_zero (Set.mem_univ t₀)
  have hk : 0 < k := gravCoupling_pos_of_keplerEnergy_neg hμ.le hr₀ hH₀
  have ha₀ : 0 < a₀ := keplerSemiMajorAxis_pos hμ.le hr₀ hH₀
  have hb₀ : 0 < b₀ := keplerSemiMinorAxis_pos hμ hL₀ hH₀
  have hT_pos : 0 < T := keplerOrbitalPeriod_pos hμ hk hH₀
  have ha_H : H₀ = -k / (2 * a₀) := by
    have h2 : 2 * a₀ = -k / H₀ := two_mul_keplerSemiMajorAxis μ k (r t₀) p₀
    field_simp [ha₀.ne', hH₀.ne] at h2 ⊢; linarith
  have hpyth_abc : a₀ ^ 2 = b₀ ^ 2 + c₀ ^ 2 := keplerSemiMajorAxis_sq_eq_add_sq hμ hr₀ hH₀
  have hK_norm : ‖K₀‖ = k * μ * (c₀ / a₀) := by
    have hc_def : c₀ = ‖K₀‖ / (-2 * μ * H₀) := keplerFocalHalfDist_apply μ k (r t₀) p₀
    rw [ha_H] at hc_def; field_simp [hμ.ne', hk.ne', ha₀.ne'] at hc_def ⊢; linarith
  have hL_sq : ‖L₀‖ ^ 2 = k * μ * ((a₀ ^ 2 - c₀ ^ 2) / a₀) := by
    have hb4 : 4 * b₀ ^ 2 = -2 * ‖L₀‖ ^ 2 / (μ * H₀) :=
      four_mul_keplerSemiMinorAxis_sq hμ.le hH₀.le
    rw [show b₀ ^ 2 = a₀ ^ 2 - c₀ ^ 2 by linarith, ha_H] at hb4
    field_simp [hμ.ne', hk.ne', ha₀.ne'] at hb4 ⊢; linarith
  set u : ℝ → ℝ := fun t ↦ (⟪r t, e₁⟫_ℝ + c₀) / a₀
  set v : ℝ → ℝ := fun t ↦ ⟪r t, e₂⟫_ℝ / b₀
  have hx_eq : ∀ t : ℝ, ⟪r t, e₁⟫_ℝ = a₀ * u t - c₀ := fun t ↦ by
    dsimp [u]; field_simp [ha₀.ne']; ring
  have hy_eq : ∀ t : ℝ, ⟪r t, e₂⟫_ℝ = b₀ * v t := fun t ↦ by dsimp [v]; field_simp [hb₀.ne']
  have hr_norm : ∀ t : ℝ, ‖r t‖ = a₀ - c₀ * u t := fun t ↦ by
    have hinner := inner_self_lenzVec μ k (r t) (momentumVec μ (deriv r t))
    rw [angularMomentumVec_conserved isPreconnected_univ h.isNewtonSolution_centralForceField
        (Set.mem_univ t₀) (Set.mem_univ t),
      lenzVec_conserved isPreconnected_univ h (Set.mem_univ t₀) (Set.mem_univ t)] at hinner
    change ⟪r t, K₀⟫_ℝ = ‖L₀‖ ^ 2 - k * μ * ‖r t‖ at hinner
    rw [hK_eq, real_inner_smul_right, hK_norm, hL_sq, hx_eq t] at hinner
    have hdiv : (c₀ / a₀) * (a₀ * u t - c₀) = (a₀ ^ 2 - c₀ ^ 2) / a₀ - ‖r t‖ := by
      have hkμ : k * μ ≠ 0 := mul_ne_zero hk.ne' hμ.ne'
      apply mul_left_cancel₀ hkμ; linarith
    field_simp [ha₀.ne'] at hdiv
    exact mul_left_cancel₀ ha₀.ne' (by linarith)
  have huv_one : ∀ t : ℝ, u t ^ 2 + v t ^ 2 = 1 := fun t ↦ by
    have hr_mem : r t ∈ orbitalPlane L₀ :=
      (mem_orbitalPlane_of_isNewtonSolution isPreconnected_univ
        h.isNewtonSolution_centralForceField (Set.mem_univ t₀) (Set.mem_univ t)).1
    have hsq : ‖r t‖ ^ 2 = ⟪r t, e₁⟫_ℝ ^ 2 + ⟪r t, e₂⟫_ℝ ^ 2 := by
      conv_lhs => rw [hdecomp (r t) hr_mem]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₁_norm,
        he₂_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        he₁_e₂]
      ring
    rw [hr_norm t, hx_eq t, hy_eq t] at hsq
    have hb_fac : b₀ ^ 2 * (u t ^ 2 + v t ^ 2 - 1) = 0 := by
      linear_combination -hsq - hpyth_abc * (u t ^ 2 - 1)
    linarith [(mul_eq_zero.mp hb_fac).resolve_left (pow_ne_zero 2 hb₀.ne')]
  have hu_hd : ∀ t : ℝ, HasDerivAt u (⟪deriv r t, e₁⟫_ℝ / a₀) t := fun t ↦ by
    have hx_d : HasDerivAt (fun s ↦ ⟪r s, e₁⟫_ℝ) ⟪deriv r t, e₁⟫_ℝ t := by
      simpa using ((h.isNewtonSolution.differentiableAt (Set.mem_univ t)).hasDerivAt).inner ℝ
        (hasDerivAt_const t e₁)
    exact (hx_d.add_const c₀).div_const a₀
  have hv_hd : ∀ t : ℝ, HasDerivAt v (⟪deriv r t, e₂⟫_ℝ / b₀) t := fun t ↦ by
    have hy_d : HasDerivAt (fun s ↦ ⟪r s, e₂⟫_ℝ) ⟪deriv r t, e₂⟫_ℝ t := by
      simpa using ((h.isNewtonSolution.differentiableAt (Set.mem_univ t)).hasDerivAt).inner ℝ
        (hasDerivAt_const t e₂)
    exact hy_d.div_const b₀
  have harea_id := pi_mul_semiMajor_mul_semiMinor_eq hμ hr₀ hH₀
  have hrate : ‖L₀‖ / (μ * a₀ * b₀) = 2 * Real.pi / T := by
    change Real.pi * a₀ * b₀ = ‖L₀‖ * T / (2 * μ) at harea_id
    field_simp [hμ.ne', ha₀.ne', hb₀.ne', hT_pos.ne'] at harea_id ⊢; linarith
  refine ⟨huv_one, hu_hd, hv_hd, fun t ↦ ?_⟩
  have horth : u t * deriv u t + v t * deriv v t = 0 := by
    have hd : HasDerivAt (fun s ↦ u s ^ 2 + v s ^ 2)
        (2 * (u t * deriv u t + v t * deriv v t)) t := by
      have h1 := ((hu_hd t).pow 2).add ((hv_hd t).pow 2)
      refine h1.congr_deriv ?_
      rw [(hu_hd t).deriv, (hv_hd t).deriv]; ring
    have hconst : HasDerivAt (fun s : ℝ ↦ u s ^ 2 + v s ^ 2) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (.of_forall fun s ↦ huv_one s)
    linarith [hd.unique hconst]
  have hxy_ang : ⟪r t, e₁⟫_ℝ * (b₀ * deriv v t) - ⟪r t, e₂⟫_ℝ * (a₀ * deriv u t) = ‖L₀‖ / μ := by
    rw [(hu_hd t).deriv, (hv_hd t).deriv, mul_div_cancel₀ _ ha₀.ne', mul_div_cancel₀ _ hb₀.ne',
      ← EuclideanSpace.inner_cross3_cross3, hcross_e]
    have hL_cons := angularMomentumVec_conserved isPreconnected_univ
      h.isNewtonSolution_centralForceField (Set.mem_univ t₀) (Set.mem_univ t)
    rw [angularMomentumVec_apply, momentumVec_apply, EuclideanSpace.cross3_smul_right] at hL_cons
    have hcr : EuclideanSpace.cross3 (r t) (deriv r t) = (1 / μ) • L₀ := by
      change μ • EuclideanSpace.cross3 (r t) (deriv r t) = L₀ at hL_cons
      rw [← hL_cons, smul_smul, one_div_mul_cancel hμ.ne', one_smul]
    rw [hcr, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hμ.ne', norm_ne_zero_iff.mpr hL₀]
  have hpoly : ⟪r t, e₁⟫_ℝ * (b₀ * deriv v t) - ⟪r t, e₂⟫_ℝ * (a₀ * deriv u t) =
      a₀ * b₀ * (1 - c₀ / a₀ * u t) * (u t * deriv v t - v t * deriv u t) := by
    have h1 : a₀ * (1 - c₀ / a₀ * u t) = a₀ - c₀ * u t := by field_simp [ha₀.ne']
    have hmul : a₀ * b₀ * (1 - c₀ / a₀ * u t) * (u t * deriv v t - v t * deriv u t) =
        b₀ * (a₀ - c₀ * u t) * (u t * deriv v t - v t * deriv u t) := by
      rw [← h1]; ring
    have hu_sq : u t ^ 2 + v t ^ 2 = 1 := huv_one t
    have hh : u t * deriv u t + v t * deriv v t = 0 := horth
    have hcalc : (a₀ * u t - c₀) * (b₀ * deriv v t) - (b₀ * v t) * (a₀ * deriv u t) -
        b₀ * (a₀ - c₀ * u t) * (u t * deriv v t - v t * deriv u t) =
        b₀ * c₀ * (deriv v t * (u t ^ 2 + v t ^ 2 - 1) -
          v t * (u t * deriv u t + v t * deriv v t)) := by
      ring
    rw [hu_sq, hh, sub_self, mul_zero, mul_zero, sub_self, mul_zero] at hcalc
    rw [hx_eq t, hy_eq t, hmul]
    exact sub_eq_zero.mp hcalc
  rw [hpoly] at hxy_ang
  have hnorm_fac : a₀ * b₀ * (1 - c₀ / a₀ * u t) * (u t * deriv v t - v t * deriv u t) =
      ‖L₀‖ / μ := hxy_ang
  have h_eq : (1 - c₀ / a₀ * u t) * (u t * deriv v t - v t * deriv u t) = ‖L₀‖ / (μ * a₀ * b₀) := by
    apply mul_left_cancel₀ (mul_ne_zero ha₀.ne' hb₀.ne')
    calc
      a₀ * b₀ * ((1 - c₀ / a₀ * u t) * (u t * deriv v t - v t * deriv u t)) = ‖L₀‖ / μ := by
          linarith [hnorm_fac]
      _ = a₀ * b₀ * (‖L₀‖ / (μ * a₀ * b₀)) := by field_simp [hμ.ne', ha₀.ne', hb₀.ne']
  exact h_eq.trans hrate

private lemma exists_eccentricAnomaly_param_of_isKeplerSolution {μ k : ℝ} (hμ : 0 < μ)
    {r : ℝ → ℝ³} (h : IsKeplerSolution μ k r Set.univ) (t₀ : ℝ)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0) :
    let p₀ := momentumVec μ (deriv r t₀)
    let L₀ := angularMomentumVec (r t₀) p₀
    let H₀ := keplerEnergy μ k (r t₀) p₀
    let t₀_foc := reflectedFocus k H₀ (r t₀) p₀
    let a₀ := keplerSemiMajorAxis μ k (r t₀) p₀
    let b₀ := keplerSemiMinorAxis μ k (r t₀) p₀
    let c₀ := keplerFocalHalfDist μ k (r t₀) p₀
    let T := keplerOrbitalPeriod μ k H₀
    0 < a₀ ∧ 0 < b₀ ∧ 0 < T ∧ |c₀ / a₀| < 1 ∧
    ∃ (e₁ e₂ : ℝ³) (M₀ : ℝ),
      e₁ ∈ orbitalPlane L₀ ∧ e₂ ∈ orbitalPlane L₀ ∧
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      t₀_foc = -(2 * c₀) • e₁ ∧
      (∀ z ∈ orbitalPlane L₀, z = ⟪z, e₁⟫_ℝ • e₁ + ⟪z, e₂⟫_ℝ • e₂) ∧
      ∀ t : ℝ,
        r t =
          (a₀ * Real.cos (eccentricAnomaly (c₀ / a₀) (M₀ + (2 * Real.pi / T) * (t - t₀))) - c₀) •
              e₁ +
            (b₀ * Real.sin (eccentricAnomaly (c₀ / a₀) (M₀ + (2 * Real.pi / T) * (t - t₀)))) •
              e₂ := by
  set p₀ := momentumVec μ (deriv r t₀)
  set L₀ := angularMomentumVec (r t₀) p₀
  set H₀ := keplerEnergy μ k (r t₀) p₀
  set t₀_foc := reflectedFocus k H₀ (r t₀) p₀
  set a₀ := keplerSemiMajorAxis μ k (r t₀) p₀
  set b₀ := keplerSemiMinorAxis μ k (r t₀) p₀
  set c₀ := keplerFocalHalfDist μ k (r t₀) p₀
  set T := keplerOrbitalPeriod μ k H₀
  have hr₀ : r t₀ ≠ 0 := h.isNewtonSolution.ne_zero (Set.mem_univ t₀)
  have hk : 0 < k := gravCoupling_pos_of_keplerEnergy_neg hμ.le hr₀ hH₀
  have ha₀ : 0 < a₀ := keplerSemiMajorAxis_pos hμ.le hr₀ hH₀
  have hb₀ : 0 < b₀ := keplerSemiMinorAxis_pos hμ hL₀ hH₀
  have hc₀ : 0 ≤ c₀ := div_nonneg (norm_nonneg _) (by linarith [mul_neg_of_pos_of_neg hμ hH₀])
  have he_abs : |c₀ / a₀| < 1 :=
    abs_div_lt_one_of_nonneg_of_lt hc₀ (keplerFocalHalfDist_lt_keplerSemiMajorAxis hμ hL₀ hH₀)
  have hT_pos : 0 < T := keplerOrbitalPeriod_pos hμ hk hH₀
  have hr_mem : ∀ t : ℝ, r t ∈ orbitalPlane L₀ := fun t ↦
    (mem_orbitalPlane_of_isNewtonSolution isPreconnected_univ
      h.isNewtonSolution_centralForceField (Set.mem_univ t₀) (Set.mem_univ t)).1
  obtain ⟨e₁, e₂, he₁P, he₂P, he₁_norm, he₂_norm, he₁_e₂, hK_eq, hcross_e, hdecomp⟩ :=
    exists_aligned_orbital_frame hL₀ hr₀ (mem_orbitalPlane_lenzVec μ k (r t₀) p₀) (hr_mem t₀)
  have ht_foc_eq : t₀_foc = -(2 * c₀) • e₁ := by
    have hc_def : c₀ = ‖lenzVec μ k (r t₀) p₀‖ / (-2 * μ * H₀) :=
      keplerFocalHalfDist_apply μ k (r t₀) p₀
    dsimp [t₀_foc]
    rw [reflectedFocus_eq_lenzVec_div_of_angularMomentumVec_ne_zero hμ.ne' hL₀ hH₀.ne, hK_eq,
      smul_smul, hc_def]
    congr 1
    change (1 / (μ * H₀)) * ‖lenzVec μ k (r t₀) p₀‖ =
      -(2 * (‖lenzVec μ k (r t₀) p₀‖ / (-2 * μ * H₀)))
    field_simp [hμ.ne', hH₀.ne]
  obtain ⟨huv_one, hu_hd, hv_hd, hrate_eq⟩ :=
    unit_ellipse_coords_of_isKeplerSolution hμ h t₀ hL₀ hH₀ he₁_norm he₂_norm he₁_e₂ hK_eq
      hcross_e hdecomp
  have hr'_cont : Continuous (deriv r) :=
    continuous_iff_continuousAt.mpr
      (fun t ↦ (h.isNewtonSolution.differentiableAt_deriv (Set.mem_univ t)).continuousAt)
  have hu'_cont : Continuous (deriv fun t ↦ (⟪r t, e₁⟫_ℝ + c₀) / a₀) := by
    rw [funext fun t ↦ (hu_hd t).deriv]; exact (hr'_cont.inner continuous_const).div_const a₀
  have hv'_cont : Continuous (deriv fun t ↦ ⟪r t, e₂⟫_ℝ / b₀) := by
    rw [funext fun t ↦ (hv_hd t).deriv]; exact (hr'_cont.inner continuous_const).div_const b₀
  obtain ⟨E, hE_deriv, hE_uv⟩ := exists_unit_circle_lift t₀
    (fun t ↦ (hu_hd t).differentiableAt) (fun t ↦ (hv_hd t).differentiableAt)
    hu'_cont hv'_cont huv_one
  have hM_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ keplerMeanAnomalyFn (c₀ / a₀) (E s) - (2 * Real.pi / T) * (s - t₀))
        0 t := fun t ↦ by
    have h1 := (hasDerivAt_keplerMeanAnomalyFn (c₀ / a₀) (E t)).comp t (hE_deriv t)
    have h2 := ((hasDerivAt_id t).sub_const t₀).const_mul (2 * Real.pi / T)
    refine (h1.sub h2).congr_deriv ?_
    have hr_t := hrate_eq t
    have hcos_t : (⟪r t, e₁⟫_ℝ + c₀) / a₀ = Real.cos (E t) := (hE_uv t).1
    dsimp only at hr_t
    rw [hcos_t] at hr_t
    change (1 - c₀ / a₀ * Real.cos (E t)) *
        ((⟪r t, e₁⟫_ℝ + c₀) / a₀ * deriv (fun s ↦ ⟪r s, e₂⟫_ℝ / b₀) t -
          ⟪r t, e₂⟫_ℝ / b₀ * deriv (fun s ↦ (⟪r s, e₁⟫_ℝ + c₀) / a₀) t) -
        2 * Real.pi / T * 1 = 0
    rw [hcos_t, hr_t]; ring
  set M₀ := keplerMeanAnomalyFn (c₀ / a₀) (E t₀)
  refine ⟨ha₀, hb₀, hT_pos, he_abs, e₁, e₂, M₀, he₁P, he₂P, he₁_norm, he₂_norm, he₁_e₂,
    ht_foc_eq, hdecomp, fun t ↦ ?_⟩
  have h0 := eq_of_hasDerivAt_zero isPreconnected_univ (fun s _ ↦ hM_deriv s)
    (Set.mem_univ t₀) (Set.mem_univ t)
  have hM_eq : keplerMeanAnomalyFn (c₀ / a₀) (E t) = M₀ + (2 * Real.pi / T) * (t - t₀) := by
    have hM₀ : M₀ = keplerMeanAnomalyFn (c₀ / a₀) (E t₀) := rfl
    linarith
  have hE_eq : E t = eccentricAnomaly (c₀ / a₀) (M₀ + (2 * Real.pi / T) * (t - t₀)) := by
    rw [← hM_eq]
    exact (eccentricAnomaly_keplerMeanAnomalyFn he_abs (E t)).symm
  have hx_eq : ⟪r t, e₁⟫_ℝ = a₀ * Real.cos (E t) - c₀ := by
    have hu_t : (⟪r t, e₁⟫_ℝ + c₀) / a₀ = Real.cos (E t) := (hE_uv t).1
    have hmul : ⟪r t, e₁⟫_ℝ + c₀ = a₀ * Real.cos (E t) := by
      rw [← hu_t, mul_div_cancel₀ _ ha₀.ne']
    exact eq_sub_of_add_eq hmul
  have hy_eq : ⟪r t, e₂⟫_ℝ = b₀ * Real.sin (E t) := by
    have hv_t : ⟪r t, e₂⟫_ℝ / b₀ = Real.sin (E t) := (hE_uv t).2
    rw [← hv_t, mul_div_cancel₀ _ hb₀.ne']
  rw [hdecomp (r t) (hr_mem t), hx_eq, hy_eq, hE_eq]

/-- **Universal global periodicity of negative-energy Kepler orbits.** Every global solution
`IsKeplerSolution μ k r Set.univ` with `0 < μ`, nonzero angular momentum, and strictly negative
energy is periodic with period `keplerOrbitalPeriod μ k H₀`. -/
theorem periodic_of_isKeplerSolution {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³}
    (h : IsKeplerSolution μ k r Set.univ) (t₀ : ℝ)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0) :
    Function.Periodic r
      (keplerOrbitalPeriod μ k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)))) := by
  obtain ⟨_, _, hT_pos, he_abs, e₁, e₂, M₀, _, _, _, _, _, _, _, hr_param⟩ :=
    exists_eccentricAnomaly_param_of_isKeplerSolution hμ h t₀ hL₀ hH₀
  set T := keplerOrbitalPeriod μ k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)))
  intro t
  rw [hr_param (t + T), hr_param t]
  have hshift : M₀ + 2 * Real.pi / T * (t + T - t₀) =
      (M₀ + 2 * Real.pi / T * (t - t₀)) + 2 * Real.pi := by
    field_simp [hT_pos.ne']; ring
  rw [hshift, eccentricAnomaly_add_two_pi he_abs, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Periodicity of velocity `deriv r` with period `keplerOrbitalPeriod μ k H₀` along any global
non-collinear negative-energy Kepler solution. -/
theorem periodic_deriv_of_isKeplerSolution {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³}
    (h : IsKeplerSolution μ k r Set.univ) (t₀ : ℝ)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0) :
    Function.Periodic (deriv r)
      (keplerOrbitalPeriod μ k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)))) := by
  have hper := periodic_of_isKeplerSolution hμ h t₀ hL₀ hH₀
  set T := keplerOrbitalPeriod μ k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)))
  intro t
  have hshift : HasDerivAt (fun s ↦ s + T) 1 t := by
    simpa using (hasDerivAt_id t).add_const T
  have hd : HasDerivAt (fun s ↦ r (s + T)) (deriv r (t + T)) t := by
    have hr' := (h.isNewtonSolution.differentiableAt (Set.mem_univ (t + T))).hasDerivAt
    exact (hr'.scomp t hshift).congr_deriv (one_smul ℝ (deriv r (t + T)))
  rw [funext hper] at hd
  exact hd.unique (h.isNewtonSolution.differentiableAt (Set.mem_univ t)).hasDerivAt

private lemma ne_of_cos_eq_and_sin_eq_of_mem_Ioo {θ₁ θ₂ : ℝ} (hgt : θ₁ < θ₂)
    (hlt : θ₂ < θ₁ + 2 * Real.pi) (hcos : Real.cos θ₁ = Real.cos θ₂)
    (hsin : Real.sin θ₁ = Real.sin θ₂) : False := by
  have hcos_sub : Real.cos (θ₂ - θ₁) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ₂
  have hsin_half : 0 < Real.sin ((θ₂ - θ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsq := Real.sin_sq_eq_half_sub ((θ₂ - θ₁) / 2)
  rw [show 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ by ring, hcos_sub] at hsq
  nlinarith [sq_pos_of_pos hsin_half]

/-- **Injectivity on a single orbital period.** Along any global non-collinear negative-energy
Kepler solution with `0 < μ`, `r` is injective on `[s, s + T)` for every `s : ℝ`. -/
theorem injOn_Ico_period_of_isKeplerSolution {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³}
    (h : IsKeplerSolution μ k r Set.univ) (t₀ : ℝ)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0) (s : ℝ) :
    Set.InjOn r (Set.Ico s
      (s + keplerOrbitalPeriod μ k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀))))) := by
  obtain ⟨ha₀, hb₀, hT_pos, he_abs, e₁, e₂, M₀, _, _, he₁_norm, he₂_norm, he₁_e₂, _, _, hr_param⟩ :=
    exists_eccentricAnomaly_param_of_isKeplerSolution hμ h t₀ hL₀ hH₀
  set a₀ := keplerSemiMajorAxis μ k (r t₀) (momentumVec μ (deriv r t₀))
  set b₀ := keplerSemiMinorAxis μ k (r t₀) (momentumVec μ (deriv r t₀))
  set c₀ := keplerFocalHalfDist μ k (r t₀) (momentumVec μ (deriv r t₀))
  set T := keplerOrbitalPeriod μ k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)))
  set Efn : ℝ → ℝ := fun t ↦ eccentricAnomaly (c₀ / a₀) (M₀ + (2 * Real.pi / T) * (t - t₀))
  have hE_mono : StrictMono Efn := fun u v huv ↦ by
    apply strictMono_eccentricAnomaly he_abs
    have hlt : (2 * Real.pi / T) * (u - t₀) < (2 * Real.pi / T) * (v - t₀) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_right huv t₀) (div_pos Real.two_pi_pos hT_pos)
    linarith
  have hE_shift : ∀ t : ℝ, Efn (t + T) = Efn t + 2 * Real.pi := fun t ↦ by
    have hshift : M₀ + 2 * Real.pi / T * (t + T - t₀) =
        (M₀ + 2 * Real.pi / T * (t - t₀)) + 2 * Real.pi := by
      field_simp [hT_pos.ne']; ring
    change eccentricAnomaly (c₀ / a₀) (M₀ + 2 * Real.pi / T * (t + T - t₀)) =
      eccentricAnomaly (c₀ / a₀) (M₀ + 2 * Real.pi / T * (t - t₀)) + 2 * Real.pi
    rw [hshift, eccentricAnomaly_add_two_pi he_abs]
  have hcs_eq : ∀ t₁ t₂ : ℝ, r t₁ = r t₂ →
      Real.cos (Efn t₁) = Real.cos (Efn t₂) ∧ Real.sin (Efn t₁) = Real.sin (Efn t₂) := by
    intro t₁ t₂ hr_eq
    have h1 := congrArg (fun z : ℝ³ ↦ ⟪z, e₁⟫_ℝ) hr_eq
    have h2 := congrArg (fun z : ℝ³ ↦ ⟪z, e₂⟫_ℝ) hr_eq
    rw [hr_param t₁, hr_param t₂, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₁_norm] at h1
    have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁_e₂]
    rw [he₂₁] at h1
    rw [hr_param t₁, hr_param t₂, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₂_norm, he₁_e₂] at h2
    exact ⟨mul_left_cancel₀ ha₀.ne' (by linarith), mul_left_cancel₀ hb₀.ne' (by linarith)⟩
  intro t₁ ht₁ t₂ ht₂ hr_eq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨hc_eq, hs_eq⟩ := hcs_eq t₁ t₂ hr_eq
    have ht₂_lt : t₂ < t₁ + T := by linarith [ht₁.1, ht₂.2]
    exact False.elim (ne_of_cos_eq_and_sin_eq_of_mem_Ioo (hE_mono hlt)
      (by rw [← hE_shift t₁]; exact hE_mono ht₂_lt) hc_eq hs_eq)
  · rfl
  · obtain ⟨hc_eq, hs_eq⟩ := hcs_eq t₂ t₁ hr_eq.symm
    have ht₁_lt : t₁ < t₂ + T := by linarith [ht₂.1, ht₁.2]
    exact False.elim (ne_of_cos_eq_and_sin_eq_of_mem_Ioo (hE_mono hgt)
      (by rw [← hE_shift t₂]; exact hE_mono ht₁_lt) hc_eq hs_eq)

/-- **Uniqueness of the minimal positive orbital period.** Any `T' > 0` for which `r` is
`T'`-periodic and injective on `[t₀, t₀ + T')` equals `keplerOrbitalPeriod μ k H₀`. -/
theorem eq_keplerOrbitalPeriod_of_periodic_injOn {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³}
    (h : IsKeplerSolution μ k r Set.univ) (t₀ : ℝ)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0)
    {T' : ℝ} (hT'_pos : 0 < T') (hper' : Function.Periodic r T')
    (hinj' : Set.InjOn r (Set.Ico t₀ (t₀ + T'))) :
    T' = keplerOrbitalPeriod μ k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀))) := by
  set T := keplerOrbitalPeriod μ k (keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)))
  have hr₀ : r t₀ ≠ 0 := h.isNewtonSolution.ne_zero (Set.mem_univ t₀)
  have hT_pos : 0 < T :=
    keplerOrbitalPeriod_pos hμ (gravCoupling_pos_of_keplerEnergy_neg hμ.le hr₀ hH₀) hH₀
  have hper := periodic_of_isKeplerSolution hμ h t₀ hL₀ hH₀
  have hinj := injOn_Ico_period_of_isKeplerSolution hμ h t₀ hL₀ hH₀ t₀
  rcases lt_trichotomy T' T with hlt | heq | hgt
  · linarith [hinj ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (hper' t₀).symm]
  · exact heq
  · linarith [hinj' ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (hper t₀).symm]

/-- **Full-ellipse surjectivity over one period.** Along any global non-collinear negative-energy
Kepler solution with `0 < μ`, the image `r '' Set.Icc t₀ (t₀ + T)` equals the entire planar
bifocal ellipse `(orbitalPlane L₀ : Set ℝ³) ∩ bifocalEllipse 0 t₀_foc a₀`. -/
theorem image_Icc_period_eq_planarBifocalEllipse {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³}
    (h : IsKeplerSolution μ k r Set.univ) (t₀ : ℝ)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0) :
    let p₀ := momentumVec μ (deriv r t₀)
    let L₀ := angularMomentumVec (r t₀) p₀
    let H₀ := keplerEnergy μ k (r t₀) p₀
    r '' Set.Icc t₀ (t₀ + keplerOrbitalPeriod μ k H₀) =
      (orbitalPlane L₀ : Set ℝ³) ∩
        EuclideanGeometry.bifocalEllipse 0 (reflectedFocus k H₀ (r t₀) p₀)
          (keplerSemiMajorAxis μ k (r t₀) p₀) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, _, rfl⟩
    exact mem_planarBifocalEllipse_of_isKeplerSolution hμ isPreconnected_univ h
      (Set.mem_univ t₀) (Set.mem_univ t) hL₀ hH₀
  · obtain ⟨ha₀, hb₀, hT_pos, he_abs, e₁, e₂, M₀, _, _, he₁_norm, he₂_norm, he₁_e₂, ht_foc_eq,
        hdecomp, hr_param⟩ :=
      exists_eccentricAnomaly_param_of_isKeplerSolution hμ h t₀ hL₀ hH₀
    set p₀ := momentumVec μ (deriv r t₀)
    set H₀ := keplerEnergy μ k (r t₀) p₀
    set t₀_foc := reflectedFocus k H₀ (r t₀) p₀
    set a₀ := keplerSemiMajorAxis μ k (r t₀) p₀
    set b₀ := keplerSemiMinorAxis μ k (r t₀) p₀
    set c₀ := keplerFocalHalfDist μ k (r t₀) p₀
    set T := keplerOrbitalPeriod μ k H₀
    have hpyth_abc : a₀ ^ 2 = b₀ ^ 2 + c₀ ^ 2 :=
      keplerSemiMajorAxis_sq_eq_add_sq hμ (h.isNewtonSolution.ne_zero (Set.mem_univ t₀)) hH₀
    rintro q ⟨hqP, hq_ell⟩
    set x := ⟪q, e₁⟫_ℝ; set y := ⟪q, e₂⟫_ℝ
    have hq_xy : q = x • e₁ + y • e₂ := hdecomp q hqP
    have hd_sum : ‖q - t₀_foc‖ + ‖q‖ = 2 * a₀ := by
      have hs := EuclideanGeometry.mem_bifocalEllipse_iff.mp hq_ell
      rwa [dist_zero_right, dist_eq_norm, add_comm] at hs
    have hd₁_sq : ‖q - t₀_foc‖ ^ 2 = ((x + c₀) + c₀) ^ 2 + y ^ 2 := by
      have hdiff : q - t₀_foc = ((x + c₀) + c₀) • e₁ + y • e₂ := by
        rw [hq_xy, ht_foc_eq, neg_smul, sub_neg_eq_add, add_right_comm, ← add_smul]
        congr 2; ring
      rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₁_norm, he₂_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, he₁_e₂]
      ring
    have hd₂_sq : ‖q‖ ^ 2 = ((x + c₀) - c₀) ^ 2 + y ^ 2 := by
      conv_lhs => rw [hq_xy]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₁_norm,
        he₂_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        he₁_e₂]
      ring
    have had₁ : a₀ * ‖q - t₀_foc‖ = a₀ ^ 2 + c₀ * (x + c₀) := by
      have h2 : ‖q‖ ^ 2 = (2 * a₀ - ‖q - t₀_foc‖) ^ 2 := by
        rw [show ‖q‖ = 2 * a₀ - ‖q - t₀_foc‖ by linarith]
      linarith [hd₁_sq, hd₂_sq, h2]
    have huv_q : ((x + c₀) / a₀) ^ 2 + (y / b₀) ^ 2 = 1 := by
      have hsq_eq : a₀ ^ 2 * ‖q - t₀_foc‖ ^ 2 = (a₀ ^ 2 + c₀ * (x + c₀)) ^ 2 := by
        linear_combination (a₀ * ‖q - t₀_foc‖ + a₀ ^ 2 + c₀ * (x + c₀)) * had₁
      rw [hd₁_sq] at hsq_eq
      have hpoly : b₀ ^ 2 * (x + c₀) ^ 2 + a₀ ^ 2 * y ^ 2 = a₀ ^ 2 * b₀ ^ 2 := by
        linear_combination hsq_eq - ((x + c₀) ^ 2 - a₀ ^ 2) * hpyth_abc
      field_simp [ha₀.ne', hb₀.ne']; linarith
    obtain ⟨θ₀, hcos₀, hsin₀⟩ := exists_angle_of_sq_add_sq_eq_one huv_q
    set Efn : ℝ → ℝ := fun t ↦ eccentricAnomaly (c₀ / a₀) (M₀ + (2 * Real.pi / T) * (t - t₀))
    set m : ℤ := Int.floor ((θ₀ - Efn t₀) / (2 * Real.pi))
    set θ : ℝ := θ₀ - m * (2 * Real.pi)
    have hθ_ge : Efn t₀ ≤ θ := by
      have hm := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ₀ - Efn t₀) / (2 * Real.pi)))
      dsimp [θ]; linarith
    have hθ_le : θ ≤ Efn (t₀ + T) := by
      have hm := (div_lt_iff₀ Real.two_pi_pos).mp
        (Int.lt_floor_add_one ((θ₀ - Efn t₀) / (2 * Real.pi)))
      have hE_end : Efn (t₀ + T) = Efn t₀ + 2 * Real.pi := by
        dsimp [Efn]
        have hshift : M₀ + 2 * Real.pi / T * (t₀ + T - t₀) =
            (M₀ + 2 * Real.pi / T * (t₀ - t₀)) + 2 * Real.pi := by
          field_simp [hT_pos.ne']; ring
        rw [hshift, eccentricAnomaly_add_two_pi he_abs]
      rw [hE_end]; dsimp [θ]; linarith
    have hE_cont : Continuous Efn :=
      (continuous_eccentricAnomaly he_abs).comp
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc (by linarith : t₀ ≤ t₀ + T) hE_cont.continuousOn ⟨hθ_ge, hθ_le⟩
    refine ⟨t, ht_mem, ?_⟩
    rw [hr_param t, show eccentricAnomaly (c₀ / a₀) (M₀ + 2 * Real.pi / T * (t - t₀)) = θ from
      ht_eq, show Real.cos θ = (x + c₀) / a₀ by dsimp [θ]; rw [Real.cos_sub_int_mul_two_pi, hcos₀],
      show Real.sin θ = y / b₀ by dsimp [θ]; rw [Real.sin_sub_int_mul_two_pi, hsin₀],
      mul_div_cancel₀ _ ha₀.ne', add_sub_cancel_right, mul_div_cancel₀ _ hb₀.ne', ← hq_xy]

/-- **Global range of a negative-energy Kepler trajectory.** Along any global non-collinear
negative-energy Kepler solution with `0 < μ`, `Set.range r` equals the planar bifocal ellipse
`(orbitalPlane L₀ : Set ℝ³) ∩ bifocalEllipse 0 t₀_foc a₀`. -/
theorem range_eq_planarBifocalEllipse {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³}
    (h : IsKeplerSolution μ k r Set.univ) (t₀ : ℝ)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0) :
    let p₀ := momentumVec μ (deriv r t₀)
    let L₀ := angularMomentumVec (r t₀) p₀
    let H₀ := keplerEnergy μ k (r t₀) p₀
    Set.range r =
      (orbitalPlane L₀ : Set ℝ³) ∩
        EuclideanGeometry.bifocalEllipse 0 (reflectedFocus k H₀ (r t₀) p₀)
          (keplerSemiMajorAxis μ k (r t₀) p₀) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact mem_planarBifocalEllipse_of_isKeplerSolution hμ isPreconnected_univ h
      (Set.mem_univ t₀) (Set.mem_univ t) hL₀ hH₀
  · rw [← image_Icc_period_eq_planarBifocalEllipse hμ h t₀ hL₀ hH₀]
    exact Set.image_subset_range r _

/-- **Planar Lebesgue area of the orbital bifocal disk.** For `0 < μ`,
`L = angularMomentumVec r p ≠ 0`, and `H = keplerEnergy μ k r p < 0`, the planar Lebesgue measure
of the bounded elliptical disk in `orbitalPlane L` equals `π * a * b`. -/
theorem measureReal_orbitalBifocalDisk_eq {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ)
    (hL : angularMomentumVec r p ≠ 0) (hH : keplerEnergy μ k r p < 0) :
    MeasureTheory.volume.real
        {q : orbitalPlane (angularMomentumVec r p) |
          (q : ℝ³) ∈ EuclideanGeometry.bifocalDisk 0
            (reflectedFocus k (keplerEnergy μ k r p) r p) (keplerSemiMajorAxis μ k r p)} =
      Real.pi * keplerSemiMajorAxis μ k r p * keplerSemiMinorAxis μ k r p := by
  have hr : r ≠ 0 := EuclideanSpace.cross3_ne_zero_left_ne_zero (angularMomentumVec_apply r p ▸ hL)
  have hp : p ≠ 0 := EuclideanSpace.cross3_ne_zero_right_ne_zero (angularMomentumVec_apply r p ▸ hL)
  have hb : 0 < keplerSemiMinorAxis μ k r p := keplerSemiMinorAxis_pos hμ hL hH
  rw [EuclideanGeometry.measureReal_subtype_bifocalDisk (orbitalPlane (angularMomentumVec r p))
    (finrank_orbitalPlane hL) (Submodule.zero_mem _) (mem_orbitalPlane_reflectedFocus _ _ _ _)
    (dist_zero_reflectedFocus_lt_two_mul_semiMajor hμ hL hH)]
  have hc_eq : dist (0 : ℝ³) (reflectedFocus k (keplerEnergy μ k r p) r p) / 2 =
      keplerFocalHalfDist μ k r p := by
    rw [dist_zero_left, ← two_mul_keplerFocalHalfDist_eq_norm_reflectedFocus hμ hr hp hH]
    ring
  have hsub : keplerSemiMajorAxis μ k r p ^ 2 - keplerFocalHalfDist μ k r p ^ 2 =
      keplerSemiMinorAxis μ k r p ^ 2 := by
    linarith [keplerSemiMajorAxis_sq_eq_add_sq hμ hr hH]
  rw [hc_eq, hsub, Real.sqrt_sq hb.le]

/-- **Planar area–period and swept-area law.** Along any global non-collinear negative-energy
Kepler solution with `0 < μ`, the planar Lebesgue area of the bounded elliptical disk in
`orbitalPlane L₀` equals `‖L₀‖ * T / (2 * μ)` and equals the swept area
`(1 / 2) * ∫_{t₀}^{t₀ + T} ‖r × r'‖` over one period `T`. -/
theorem measureReal_orbitalBifocalDisk_eq_sweptArea {μ k : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ³}
    (h : IsKeplerSolution μ k r Set.univ) (t₀ : ℝ)
    (hL₀ : angularMomentumVec (r t₀) (momentumVec μ (deriv r t₀)) ≠ 0)
    (hH₀ : keplerEnergy μ k (r t₀) (momentumVec μ (deriv r t₀)) < 0) :
    let p₀ := momentumVec μ (deriv r t₀)
    let L₀ := angularMomentumVec (r t₀) p₀
    let H₀ := keplerEnergy μ k (r t₀) p₀
    let T := keplerOrbitalPeriod μ k H₀
    MeasureTheory.volume.real
        {q : orbitalPlane L₀ |
          (q : ℝ³) ∈ EuclideanGeometry.bifocalDisk 0 (reflectedFocus k H₀ (r t₀) p₀)
            (keplerSemiMajorAxis μ k (r t₀) p₀)} =
      ‖L₀‖ * T / (2 * μ) ∧
    MeasureTheory.volume.real
        {q : orbitalPlane L₀ |
          (q : ℝ³) ∈ EuclideanGeometry.bifocalDisk 0 (reflectedFocus k H₀ (r t₀) p₀)
            (keplerSemiMajorAxis μ k (r t₀) p₀)} =
      (1 / 2 : ℝ) * ∫ t in t₀..(t₀ + T), ‖EuclideanSpace.cross3 (r t) (deriv r t)‖ := by
  have hr₀ : r t₀ ≠ 0 := h.isNewtonSolution.ne_zero (Set.mem_univ t₀)
  have h1 : MeasureTheory.volume.real _ = _ :=
    (measureReal_orbitalBifocalDisk_eq hμ hL₀ hH₀).trans
      (pi_mul_semiMajor_mul_semiMinor_eq hμ hr₀ hH₀)
  refine ⟨h1, h1.trans ?_⟩
  rw [integral_arealVelocity_eq hμ isPreconnected_univ h.isNewtonSolution_centralForceField
    (Set.mem_univ t₀) (Set.mem_univ _), add_sub_cancel_left]

/-- **Kepler's third (harmonic) law.** For `0 < μ`, `r ≠ 0`, and `keplerEnergy μ k r p < 0`, the
ratio `a ^ 3 / T ^ 2` equals the orbit-independent constant `k / (4 * π ^ 2 * μ)`. -/
theorem kepler_harmonic_law {μ k : ℝ} {r p : ℝ³} (hμ : 0 < μ) (hr : r ≠ 0)
    (hH : keplerEnergy μ k r p < 0) :
    keplerSemiMajorAxis μ k r p ^ 3 /
        keplerOrbitalPeriod μ k (keplerEnergy μ k r p) ^ 2 =
      k / (4 * Real.pi ^ 2 * μ) := by
  have hk : 0 < k := gravCoupling_pos_of_keplerEnergy_neg hμ.le hr hH
  have ha : 0 < keplerSemiMajorAxis μ k r p := keplerSemiMajorAxis_pos hμ.le hr hH
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [keplerOrbitalPeriod_apply, ← keplerSemiMajorAxis_apply, mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp [hμ.ne', hk.ne', ha.ne', hpi]
  ring

/-- **Two-body form of Kepler's harmonic law.** For positive masses `0 < m`, `0 < M` and
gravitational constant `0 < G` (`μ = reducedMass m M`, `k = gravCoupling G m M`), any
negative-energy state satisfies `a ^ 3 / T ^ 2 = G * (m + M) / (4 * π ^ 2)`. -/
theorem kepler_harmonic_law_twoBody {G m M : ℝ} {r p : ℝ³} (hG : 0 < G) (hm : 0 < m) (hM : 0 < M)
    (hH : keplerEnergy (reducedMass m M) (gravCoupling G m M) r p < 0) :
    keplerSemiMajorAxis (reducedMass m M) (gravCoupling G m M) r p ^ 3 /
        keplerOrbitalPeriod (reducedMass m M) (gravCoupling G m M)
          (keplerEnergy (reducedMass m M) (gravCoupling G m M) r p) ^ 2 =
      G * (m + M) / (4 * Real.pi ^ 2) := by
  have hμ : 0 < reducedMass m M := reducedMass_pos hm hM
  have hk : 0 < gravCoupling G m M := gravCoupling_pos hG hm hM
  have ha : 0 < keplerSemiMajorAxis (reducedMass m M) (gravCoupling G m M) r p := by
    rw [keplerSemiMajorAxis_apply]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos hk) (mul_neg_of_pos_of_neg zero_lt_two hH)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [keplerOrbitalPeriod_apply, ← keplerSemiMajorAxis_apply, mul_pow,
    Real.sq_sqrt (by positivity), ← gravCoupling_div_reducedMass (G := G) hm.ne' hM.ne'
      (add_pos hm hM).ne']
  field_simp [hμ.ne', hk.ne', ha.ne', hpi]
  ring

/-- **Negligible-planet-mass limit of the harmonic ratio.** As the planet mass `m → 0`, the
harmonic ratio `G * (m + M) / (4 * π ^ 2)` converges to `G * M / (4 * π ^ 2)`, independent of the
planet. -/
theorem tendsto_harmonic_ratio_small_mass (G M : ℝ) :
    Filter.Tendsto (fun m : ℝ ↦ G * (m + M) / (4 * Real.pi ^ 2))
      (𝓝 0) (𝓝 (G * M / (4 * Real.pi ^ 2))) := by
  have hcont : Continuous (fun m : ℝ ↦ G * (m + M) / (4 * Real.pi ^ 2)) := by fun_prop
  simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto

/-- **Simultaneous return at a fixed point.** Any two global non-collinear Kepler solutions
`r₁, r₂` (`0 < μ`) passing through the same position `r₀` at time `t₀` with equal strictly negative
energy `H < 0` share the same semi-major axis `-k / (2 * H)` and minimal positive period
`T = keplerOrbitalPeriod μ k H`, and both return simultaneously to `r₀` at `t₀ + T`. -/
theorem simultaneous_return_of_same_energy {μ k H : ℝ} (hμ : 0 < μ) (hH : H < 0)
    {r₁ r₂ : ℝ → ℝ³} (h₁ : IsKeplerSolution μ k r₁ Set.univ)
    (h₂ : IsKeplerSolution μ k r₂ Set.univ) {t₀ : ℝ} {r₀ : ℝ³}
    (hr₁₀ : r₁ t₀ = r₀) (hr₂₀ : r₂ t₀ = r₀)
    (hL₁ : angularMomentumVec (r₁ t₀) (momentumVec μ (deriv r₁ t₀)) ≠ 0)
    (hL₂ : angularMomentumVec (r₂ t₀) (momentumVec μ (deriv r₂ t₀)) ≠ 0)
    (hH₁ : keplerEnergy μ k (r₁ t₀) (momentumVec μ (deriv r₁ t₀)) = H)
    (hH₂ : keplerEnergy μ k (r₂ t₀) (momentumVec μ (deriv r₂ t₀)) = H) :
    keplerSemiMajorAxis μ k (r₁ t₀) (momentumVec μ (deriv r₁ t₀)) = -k / (2 * H) ∧
      keplerSemiMajorAxis μ k (r₂ t₀) (momentumVec μ (deriv r₂ t₀)) = -k / (2 * H) ∧
      r₁ (t₀ + keplerOrbitalPeriod μ k H) = r₀ ∧
      r₂ (t₀ + keplerOrbitalPeriod μ k H) = r₀ := by
  have hp₁ := periodic_of_isKeplerSolution hμ h₁ t₀ hL₁ (hH₁.trans_lt hH) t₀
  have hp₂ := periodic_of_isKeplerSolution hμ h₂ t₀ hL₂ (hH₂.trans_lt hH) t₀
  rw [hH₁, hr₁₀] at hp₁
  rw [hH₂, hr₂₀] at hp₂
  exact ⟨by rw [keplerSemiMajorAxis_apply, hH₁], by rw [keplerSemiMajorAxis_apply, hH₂], hp₁, hp₂⟩

end Dynamics

end Papers.arxiv_2502_21222
