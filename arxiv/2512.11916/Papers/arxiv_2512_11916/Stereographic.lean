module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Daras, "Conformal
   dimensionality reduction / increase", arXiv:2512.11916 (v1),
   https://arxiv.org/abs/2512.11916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11916.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Generalized Stereographic Projection and One-Point Compactification

Formalization of Section 1 of Nicholas J. Daras, *Conformal dimensionality reduction / increase*
(`arXiv:2512.11916v1`): generalized stereographic projection $\mathcal{P}_D : \mathcal{S}^D
\setminus \{\mathsf{N}\} \to \mathbb{R}^D$, its inverse $\mathcal{P}_D^{-1}$, the last-coordinate
quadratic characterization, ray intersection, spherical inversion at $\mathsf{N}$ of radius
$\sqrt{2}$, the bridge to Mathlib's `stereoToFun`, homeomorphism and real-analytic diffeomorphism
equivalences, and the one-point compactification homeomorphism.

## Main declarations

* `Papers.arxiv_2512_11916.stereoInv`: inverse stereographic projection $\mathcal{P}_D^{-1}$.
* `Papers.arxiv_2512_11916.stereoInvAmbient_last_quadratic`,
  `Papers.arxiv_2512_11916.stereoInvAmbient_last_unique_of_quadratic`: quadratic characterization
  of the last coordinate of $\mathcal{P}_D^{-1}(x)$.
* `Papers.arxiv_2512_11916.stereoProj_lineMap_eq`,
  `Papers.arxiv_2512_11916.stereoProj_unique_ray_intersection`: ray intersection properties.
* `Papers.arxiv_2512_11916.stereoInvAmbient_eq_inversion`,
  `Papers.arxiv_2512_11916.equatorialEmbed_stereoProj_eq_inversion`,
  `Papers.arxiv_2512_11916.stereoToFun_northPole_eq`: spherical inversion and `stereoToFun`
  identifications.
* `Papers.arxiv_2512_11916.stereoHomeomorph`, `Papers.arxiv_2512_11916.stereoDiffeomorph`,
  `Papers.arxiv_2512_11916.onePointStereoHomeomorph`: topological, analytic, and one-point
  compactification equivalences.

## Formalization notes

* In Section 1 of `arXiv:2512.11916v1` (line 211), substituting
  $\chi_\nu = (1 - \chi_{D+1}) x_\nu$ into $\sum_{\nu=1}^D \chi_\nu^2 + \chi_{D+1}^2 = 1$
  yields $(1 + \|x\|^2)\chi_{D+1}^2 - 2\|x\|^2\chi_{D+1} + (\|x\|^2 - 1) = 0$; the source
  prints $(1 - \|x\|^2)$ instead of $(1 + \|x\|^2)$ as the leading coefficient.
* In Section 1 of `arXiv:2512.11916v1` (Eq. (5), line 220), substituting
  $\chi_{D+1} = 1 - 2/(1 + \|x\|^2)$ into (2) yields $\chi_\nu = 2 x_\nu / (\|x\|^2 + 1)$;
  the source prints $\|x\|^2$ instead of $\|x\|^2 + 1$ in the denominator (while printing
  $\|x\|^2 + 1$ in the displayed formula for $\mathcal{P}_D^{-1}$ immediately below).
-/

public section

noncomputable section

open Metric Set
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_11916

/-! ### North-Pole-Punctured Unit Hypersphere Lemmas -/

/-- A point on the unit hypersphere $\mathcal{S}^D$ differs from `northPole D` if and only if
its last coordinate differs from `1`. -/
theorem ne_northPole_iff_last_ne_one (D : ℕ) {χ : EuclideanSpace ℝ (Fin (D + 1))}
    (hχ : χ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) :
    χ ≠ northPole D ↔ χ (Fin.last D) ≠ 1 := by
  constructor
  · intro hne hlast
    apply hne
    have hsq : ∑ i : Fin (D + 1), (χ i) ^ 2 = 1 := by
      simpa [EuclideanSpace.sphere_zero_eq] using hχ
    rw [Fin.sum_univ_castSucc, hlast, one_pow, add_eq_right] at hsq
    have hzero : ∀ i : Fin D, χ (Fin.castSucc i) = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sq_nonneg (χ (Fin.castSucc j)))).mp hsq i (Finset.mem_univ i))
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simpa using hlast
    · intro j
      simpa using hzero j
  · rintro hne rfl
    exact hne (northPole_apply_last D)

/-- Every point on $\mathcal{S}^D \setminus \{\mathsf{N}\}$ has last coordinate strictly less
than `1`. -/
theorem last_lt_one_of_mem_sphere_ne_northPole (D : ℕ) {χ : EuclideanSpace ℝ (Fin (D + 1))}
    (hχ : χ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
    (hne : χ ≠ northPole D) :
    χ (Fin.last D) < 1 := by
  have hsq : ∑ i : Fin (D + 1), (χ i) ^ 2 = 1 := by
    simpa [EuclideanSpace.sphere_zero_eq] using hχ
  rw [Fin.sum_univ_castSucc] at hsq
  have hsum_nonneg : 0 ≤ ∑ i : Fin D, (χ (Fin.castSucc i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlast_sq : (χ (Fin.last D)) ^ 2 ≤ 1 := by linarith
  have hlast_le : χ (Fin.last D) ≤ 1 := by nlinarith
  exact lt_of_le_of_ne hlast_le ((ne_northPole_iff_last_ne_one D hχ).mp hne)

/-- For any point $\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$, the denominator
$1 - \chi_{D+1}$ is strictly positive. -/
theorem one_sub_last_pos (D : ℕ) {χ : EuclideanSpace ℝ (Fin (D + 1))}
    (hχ : χ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
    (hne : χ ≠ northPole D) :
    0 < 1 - χ (Fin.last D) :=
  sub_pos.mpr (last_lt_one_of_mem_sphere_ne_northPole D hχ hne)

private theorem puncturedSphere_one_sub_last_pos (D : ℕ) (χ : PuncturedSphere D) :
    0 < 1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) :=
  one_sub_last_pos D χ.1.2 χ.2

/-! ### Inverse Stereographic Projection and Last-Coordinate Quadratic -/

/-- Every image point `stereoInvAmbient D x` lies on the unit hypersphere $\mathcal{S}^D$. -/
theorem stereoInvAmbient_mem_sphere (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    stereoInvAmbient D x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 := by
  rw [EuclideanSpace.sphere_zero_eq _ zero_le_one, Set.mem_ofPred, Fin.sum_univ_castSucc]
  simp only [stereoInvAmbient_apply_castSucc, stereoInvAmbient_apply_last]
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hsum :
      ∑ i : Fin D, (2 * x i / (‖x‖ ^ 2 + 1)) ^ 2 = 4 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) ^ 2 := by
    have hterm : ∀ i : Fin D,
        (2 * x i / (‖x‖ ^ 2 + 1)) ^ 2 = (4 * (x i) ^ 2) / (‖x‖ ^ 2 + 1) ^ 2 := fun i ↦ by
      rw [div_pow]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div, ← Finset.mul_sum,
      ← EuclideanSpace.real_norm_sq_eq]
  rw [hsum]
  field_simp
  ring

/-- Every image point `stereoInvAmbient D x` differs from `northPole D`. -/
theorem stereoInvAmbient_ne_northPole (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    stereoInvAmbient D x ≠ northPole D := by
  intro h
  have hlast : stereoInvAmbient D x (Fin.last D) = northPole D (Fin.last D) :=
    congrArg (fun v ↦ v (Fin.last D)) h
  rw [stereoInvAmbient_apply_last, northPole_apply_last] at hlast
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hlt : (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
  exact hlt.ne hlast

/-- The inverse stereographic projection sends the origin of $\mathbb{R}^D$ to the South Pole
$-\mathsf{N}$. -/
@[simp]
theorem stereoInvAmbient_zero (D : ℕ) :
    stereoInvAmbient D 0 = -northPole D := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp

/-- The last coordinate $\chi_{D+1}$ of `stereoInvAmbient D x` satisfies the quadratic equation
$(\|x\|^2 + 1)\chi_{D+1}^2 - 2\|x\|^2\chi_{D+1} + (\|x\|^2 - 1) = 0$. -/
theorem stereoInvAmbient_last_quadratic (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    (‖x‖ ^ 2 + 1) * stereoInvAmbient D x (Fin.last D) ^ 2 -
      2 * ‖x‖ ^ 2 * stereoInvAmbient D x (Fin.last D) + (‖x‖ ^ 2 - 1) = 0 := by
  rw [stereoInvAmbient_apply_last]
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  field_simp
  ring

/-- The quadratic equation $(\|x\|^2 + 1)t^2 - 2\|x\|^2 t + (\|x\|^2 - 1) = 0$ has exact roots
$t = 1$ (corresponding to the North Pole) and $t = (\|x\|^2 - 1)/(\|x\|^2 + 1)$. -/
theorem stereoInvAmbient_last_unique_of_quadratic (D : ℕ) (x : EuclideanSpace ℝ (Fin D))
    (t : ℝ) :
    (‖x‖ ^ 2 + 1) * t ^ 2 - 2 * ‖x‖ ^ 2 * t + (‖x‖ ^ 2 - 1) = 0 ↔
      t = 1 ∨ t = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hfac :
      (‖x‖ ^ 2 + 1) * t ^ 2 - 2 * ‖x‖ ^ 2 * t + (‖x‖ ^ 2 - 1) =
        (t - 1) * ((‖x‖ ^ 2 + 1) * t - (‖x‖ ^ 2 - 1)) := by
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero, mul_comm (‖x‖ ^ 2 + 1) t,
    ← eq_div_iff hpos.ne']

/-- Substituting $\chi_\nu = (1 - t) x_\nu$ and $\chi_{D+1} = t$ into the unit sphere equation
yields the quadratic equation $(\|x\|^2 + 1)t^2 - 2\|x\|^2 t + (\|x\|^2 - 1) = 0$. -/
theorem sphere_ray_last_quadratic_iff (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    (1 - t) ^ 2 * ‖x‖ ^ 2 + t ^ 2 = 1 ↔
      (‖x‖ ^ 2 + 1) * t ^ 2 - 2 * ‖x‖ ^ 2 * t + (‖x‖ ^ 2 - 1) = 0 := by
  rw [← sub_eq_zero]
  have h :
      (1 - t) ^ 2 * ‖x‖ ^ 2 + t ^ 2 - 1 =
        (‖x‖ ^ 2 + 1) * t ^ 2 - 2 * ‖x‖ ^ 2 * t + (‖x‖ ^ 2 - 1) := by
    ring
  rw [h]

/-- Explicit counterexample showing the leading-coefficient sign variant $(1 - \|x\|^2)$ fails
on the unit-sphere ray point with $x = (2) \in \mathbb{R}^1$ and $t = 3/5$. -/
theorem printed_quadratic_counterexample :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let t : ℝ := 3 / 5
    (1 - t) ^ 2 * ‖x‖ ^ 2 + t ^ 2 = 1 ∧
      (1 - ‖x‖ ^ 2) * t ^ 2 - 2 * ‖x‖ ^ 2 * t + (‖x‖ ^ 2 - 1) ≠ 0 := by
  dsimp only
  have hnorm : ‖(WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
    norm_num
  rw [hnorm]
  norm_num

/-- Explicit counterexample showing the formula $2 x_\nu / \|x\|^2$ without the $+ 1$ denominator
term disagrees with `stereoInvAmbient 1 x (Fin.castSucc 0)` at $x = (1) \in \mathbb{R}^1$. -/
theorem printed_eq5_counterexample :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    stereoInvAmbient 1 x (Fin.castSucc 0) = 1 ∧ 2 * x 0 / ‖x‖ ^ 2 ≠ 1 := by
  dsimp only
  have hnorm : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  rw [stereoInvAmbient_apply_castSucc, hnorm]
  simp
  norm_num

/-- The inverse generalized stereographic projection
$\mathcal{P}_D^{-1} : \mathbb{R}^D \to \mathcal{S}^D \setminus \{\mathsf{N}\}$. -/
@[expose] def stereoInv (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) : PuncturedSphere D :=
  ⟨⟨stereoInvAmbient D x, stereoInvAmbient_mem_sphere D x⟩, stereoInvAmbient_ne_northPole D x⟩

/-- Unfolding lemma for `stereoInv`. -/
theorem stereoInv_def (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    stereoInv D x =
      ⟨⟨stereoInvAmbient D x, stereoInvAmbient_mem_sphere D x⟩,
        stereoInvAmbient_ne_northPole D x⟩ :=
  rfl

/-- Coercion of `stereoInv D x` to $\mathbb{R}^{D+1}$ equals `stereoInvAmbient D x`. -/
@[simp]
theorem coe_stereoInv (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    ((stereoInv D x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) :
      EuclideanSpace ℝ (Fin (D + 1))) = stereoInvAmbient D x :=
  rfl

/-! ### Ray Intersection, Spherical Inversion, and Mathlib Chart Bridge -/

/-- The equatorial embedding of any vector is orthogonal to `northPole D`. -/
theorem inner_equatorialEmbed_northPole (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    ⟪equatorialEmbed D x, northPole D⟫ = 0 := by
  rw [northPole_def, EuclideanSpace.inner_single_right]
  simp

/-- `northPole D` is orthogonal to the equatorial embedding of any vector. -/
theorem inner_northPole_equatorialEmbed (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    ⟪northPole D, equatorialEmbed D x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_equatorialEmbed_northPole]

/-- The self inner product of `northPole D` equals `1`. -/
theorem inner_northPole_self (D : ℕ) : ⟪northPole D, northPole D⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_northPole, one_pow]

/-- No point in the equatorial hyperplane equals `northPole D`. -/
theorem equatorialEmbed_ne_northPole (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    equatorialEmbed D x ≠ northPole D := by
  intro h
  have hlast : equatorialEmbed D x (Fin.last D) = northPole D (Fin.last D) :=
    congrArg (fun v ↦ v (Fin.last D)) h
  simp at hlast

/-- The equatorial image of $\mathcal{P}_D(\chi)$ lies on the ray from `northPole D` through
$\chi$ with dilation factor $(1 - \chi_{D+1})^{-1}$. -/
theorem stereoProj_lineMap_eq (D : ℕ) (χ : PuncturedSphere D) :
    equatorialEmbed D (stereoProj D χ) - northPole D =
      (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))⁻¹ •
        ((χ : EuclideanSpace ℝ (Fin (D + 1))) - northPole D) := by
  have hpos : 0 < 1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) :=
    puncturedSphere_one_sub_last_pos D χ
  have hne : 1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) ≠ 0 := hpos.ne'
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, equatorialEmbed_apply_last,
      northPole_apply_last, zero_sub]
    rw [← neg_sub (1 : ℝ), mul_neg, inv_mul_cancel₀ hne]
  · intro j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, equatorialEmbed_apply_castSucc,
      stereoProj_apply, northPole_apply_castSucc, sub_zero]
    rw [div_eq_inv_mul]

/-- The equatorial image of $\mathcal{P}_D(\chi)$ is the unique point on the line through
`northPole D` and $\chi$ lying in the hyperplane $\{y_{D+1} = 0\}$. -/
theorem stereoProj_unique_ray_intersection (D : ℕ) (χ : PuncturedSphere D)
    {y : EuclideanSpace ℝ (Fin (D + 1))} {t : ℝ}
    (hray : y - northPole D = t • ((χ : EuclideanSpace ℝ (Fin (D + 1))) - northPole D))
    (hy : y (Fin.last D) = 0) :
    t = (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))⁻¹ ∧
      y = equatorialEmbed D (stereoProj D χ) := by
  have hlast : (y - northPole D) (Fin.last D) =
      (t • ((χ : EuclideanSpace ℝ (Fin (D + 1))) - northPole D)) (Fin.last D) :=
    congrArg (fun v ↦ v (Fin.last D)) hray
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hy, northPole_apply_last,
    zero_sub] at hlast
  have hmul : t * (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) = 1 := by
    linarith
  have ht : t = (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  refine ⟨ht, ?_⟩
  rw [ht, ← stereoProj_lineMap_eq D χ] at hray
  exact sub_left_inj.mp hray

/-- For each $\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$, there exists a unique point
$y \in \mathbb{R}^{D+1}$ on the line through $\mathsf{N}$ and $\chi$ lying in the equatorial
hyperplane $\{y_{D+1} = 0\}$ (namely `equatorialEmbed D (stereoProj D χ)`). -/
theorem stereoProj_existsUnique_ray_intersection (D : ℕ) (χ : PuncturedSphere D) :
    ∃! y : EuclideanSpace ℝ (Fin (D + 1)),
      y (Fin.last D) = 0 ∧
        ∃ t : ℝ, y - northPole D = t • ((χ : EuclideanSpace ℝ (Fin (D + 1))) - northPole D) := by
  refine ⟨equatorialEmbed D (stereoProj D χ),
    ⟨equatorialEmbed_apply_last D _,
      (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))⁻¹,
      stereoProj_lineMap_eq D χ⟩, ?_⟩
  rintro y ⟨hy, t, hray⟩
  exact (stereoProj_unique_ray_intersection D χ hray hy).2

/-- The inverse stereographic projection `stereoInvAmbient D x` coincides with spherical
inversion centered at `northPole D` with radius $\sqrt{2}$ applied to `equatorialEmbed D x`. -/
theorem stereoInvAmbient_eq_inversion (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    stereoInvAmbient D x =
      EuclideanGeometry.inversion (northPole D) (Real.sqrt 2) (equatorialEmbed D x) := by
  rw [EuclideanGeometry.inversion_def]
  change stereoInvAmbient D x =
    (Real.sqrt 2 / dist (equatorialEmbed D x) (northPole D)) ^ 2 •
      (equatorialEmbed D x - northPole D) + northPole D
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hdist_sq : dist (equatorialEmbed D x) (northPole D) ^ 2 = ‖x‖ ^ 2 + 1 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_equatorialEmbed, norm_northPole,
      inner_equatorialEmbed_northPole]
    ring
  have hcoeff :
      (Real.sqrt 2 / dist (equatorialEmbed D x) (northPole D)) ^ 2 =
        2 / (‖x‖ ^ 2 + 1) := by
    rw [div_pow, Real.sq_sqrt zero_le_two, hdist_sq]
  rw [hcoeff]
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [stereoInvAmbient_apply_last, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, equatorialEmbed_apply_last, northPole_apply_last, zero_sub]
    field_simp
    ring
  · intro j
    simp only [stereoInvAmbient_apply_castSucc, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, equatorialEmbed_apply_castSucc, northPole_apply_castSucc, sub_zero, add_zero]
    ring

/-- The equatorial embedding of `stereoProj D χ` coincides with spherical inversion centered at
`northPole D` with radius $\sqrt{2}$ applied to $\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$.
-/
theorem equatorialEmbed_stereoProj_eq_inversion (D : ℕ) (χ : PuncturedSphere D) :
    equatorialEmbed D (stereoProj D χ) =
      EuclideanGeometry.inversion (northPole D) (Real.sqrt 2) χ.1.1 := by
  rw [EuclideanGeometry.inversion_def]
  change equatorialEmbed D (stereoProj D χ) =
    (Real.sqrt 2 / dist χ.1.1 (northPole D)) ^ 2 • (χ.1.1 - northPole D) + northPole D
  have hpos : 0 < 1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) :=
    puncturedSphere_one_sub_last_pos D χ
  have hnorm_chi : ‖(χ : EuclideanSpace ℝ (Fin (D + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp χ.1.2
  have hinner : ⟪(χ : EuclideanSpace ℝ (Fin (D + 1))), northPole D⟫ =
      (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) := by
    rw [northPole_def, EuclideanSpace.inner_single_right]
    simp
  have hdist_sq :
      dist χ.1.1 (northPole D) ^ 2 =
        2 * (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) := by
    rw [dist_eq_norm, norm_sub_sq_real, hnorm_chi, norm_northPole, hinner]
    ring
  have hcoeff :
      (Real.sqrt 2 / dist χ.1.1 (northPole D)) ^ 2 =
        (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))⁻¹ := by
    rw [div_pow, Real.sq_sqrt zero_le_two, hdist_sq]
    have hne : 1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) ≠ 0 := hpos.ne'
    field_simp
  rw [hcoeff, ← stereoProj_lineMap_eq D χ, sub_add_cancel]

/-- Bridge to Mathlib's `stereoToFun`: in ambient coordinates of $\mathbb{R}^{D+1}$,
`stereoToFun (northPole D) χ.1.1` equals `2 • equatorialEmbed D (stereoProj D χ)`. -/
theorem stereoToFun_northPole_eq (D : ℕ) (χ : PuncturedSphere D) :
    ((stereoToFun (northPole D) χ.1.1 : (ℝ ∙ northPole D)ᗮ) :
      EuclideanSpace ℝ (Fin (D + 1))) =
      (2 : ℝ) • equatorialEmbed D (stereoProj D χ) := by
  rw [stereoToFun_apply]
  have hinner :
      ⟪northPole D, (χ : EuclideanSpace ℝ (Fin (D + 1)))⟫ =
        (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) := by
    rw [northPole_def, EuclideanSpace.inner_single_left]
    simp
  have hproj :
      ((ℝ ∙ northPole D)ᗮ.orthogonalProjectionOnto χ.1.1 :
        EuclideanSpace ℝ (Fin (D + 1))) =
        (χ : EuclideanSpace ℝ (Fin (D + 1))) -
          (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) • northPole D := by
    simp only [Submodule.orthogonalProjectionOnto_orthogonal, Submodule.coe_mk,
      Submodule.starProjection_singleton, norm_northPole]
    norm_num
    rw [hinner]
  change (2 / (1 - ⟪northPole D, (χ : EuclideanSpace ℝ (Fin (D + 1)))⟫)) •
      ((ℝ ∙ northPole D)ᗮ.orthogonalProjectionOnto χ.1.1 :
        EuclideanSpace ℝ (Fin (D + 1))) =
    (2 : ℝ) • equatorialEmbed D (stereoProj D χ)
  rw [hinner, hproj]
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, northPole_apply_castSucc, mul_zero,
      sub_zero, equatorialEmbed_apply_castSucc, stereoProj_apply]
    ring

/-- Bridge to Mathlib's `stereographic`: in ambient coordinates of $\mathbb{R}^{D+1}$,
`stereographic (norm_northPole D) χ.1` equals `2 • equatorialEmbed D (stereoProj D χ)`. -/
theorem stereographic_northPole_eq (D : ℕ) (χ : PuncturedSphere D) :
    ((stereographic (norm_northPole D) χ.1 : (ℝ ∙ northPole D)ᗮ) :
      EuclideanSpace ℝ (Fin (D + 1))) =
      (2 : ℝ) • equatorialEmbed D (stereoProj D χ) :=
  stereoToFun_northPole_eq D χ

/-! ### Inverse Identities, Continuity, Smoothness, and Equivalences -/

/-- `stereoProj D` is a left inverse to `stereoInv D`. -/
@[simp]
theorem stereoProj_stereoInv (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    stereoProj D (stereoInv D x) = x := by
  apply (equatorialEmbed D).injective
  rw [equatorialEmbed_stereoProj_eq_inversion, coe_stereoInv, stereoInvAmbient_eq_inversion,
    EuclideanGeometry.inversion_inversion (northPole D) (Real.sqrt_ne_zero'.mpr zero_lt_two)]

/-- `stereoProjAmbient D` is a left inverse to `stereoInvAmbient D` on $\mathbb{R}^D$. -/
theorem stereoProjAmbient_stereoInvAmbient (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    stereoProjAmbient D (stereoInvAmbient D x) = x :=
  stereoProj_stereoInv D x

/-- `stereoInv D` is a left inverse to `stereoProj D`. -/
@[simp]
theorem stereoInv_stereoProj (D : ℕ) (χ : PuncturedSphere D) :
    stereoInv D (stereoProj D χ) = χ := by
  apply puncturedSphere_ext
  rw [coe_stereoInv, stereoInvAmbient_eq_inversion, equatorialEmbed_stereoProj_eq_inversion,
    EuclideanGeometry.inversion_inversion (northPole D) (Real.sqrt_ne_zero'.mpr zero_lt_two)]

/-- `stereoInvAmbient D` is real-analytic (`ContDiff ℝ ω`). -/
theorem contDiff_stereoInvAmbient (D : ℕ) :
    ContDiff ℝ ω (stereoInvAmbient D) := by
  refine contDiff_piLp' 2 fun j ↦ ?_
  have hnorm : ContDiff ℝ ω (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2) :=
    contDiff_norm_sq ℝ
  have hden_ne : ∀ x : EuclideanSpace ℝ (Fin D), ‖x‖ ^ 2 + 1 ≠ 0 := fun x ↦ by positivity
  refine Fin.lastCases ?_ ?_ j
  · simp only [stereoInvAmbient_apply_last]
    exact (hnorm.sub contDiff_const).div (hnorm.add contDiff_const) hden_ne
  · intro i
    simp only [stereoInvAmbient_apply_castSucc]
    exact (contDiff_const.mul (contDiff_piLp_apply (p := 2) (i := i))).div
      (hnorm.add contDiff_const) hden_ne

/-- The ambient stereographic projection `stereoProjAmbient D` is real-analytic (`ContDiffOn ℝ ω`)
away from the hyperplane $\{\chi_{D+1} = 1\}$. -/
theorem contDiffOn_stereoProjAmbient (D : ℕ) :
    ContDiffOn ℝ ω (stereoProjAmbient D) {χ | χ (Fin.last D) ≠ 1} := by
  refine contDiffOn_piLp' 2 fun i ↦ ?_
  exact (contDiffOn_piLp_apply (p := 2) (i := Fin.castSucc i)).div
    (contDiffOn_const.sub (contDiffOn_piLp_apply (p := 2) (i := Fin.last D)))
    fun χ hχ ↦ sub_ne_zero.mpr hχ.symm

/-- The generalized stereographic projection `stereoProj D` is continuous. -/
theorem continuous_stereoProj (D : ℕ) : Continuous (stereoProj D) :=
  (contDiffOn_stereoProjAmbient D).continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val)
    fun χ ↦ (ne_northPole_iff_last_ne_one D χ.1.2).mp χ.2

/-- The inverse generalized stereographic projection `stereoInv D` is continuous. -/
theorem continuous_stereoInv (D : ℕ) : Continuous (stereoInv D) :=
  continuous_induced_rng.2 (continuous_induced_rng.2 (contDiff_stereoInvAmbient D).continuous)

/-- The inverse generalized stereographic projection `stereoInv D` is real-analytic
(`ContMDiff (𝓡 D) (𝓡 D) ω`). -/
theorem contMDiff_stereoInv (D : ℕ) :
    ContMDiff (𝓡 D) (𝓡 D) ω (stereoInv D) := by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (D + 1))) = D + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : ContMDiff (𝓡 D) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D + 1))) ω (stereoInvAmbient D) :=
    (contDiff_stereoInvAmbient D).contMDiff
  have h2 : ContMDiff (𝓡 D) (𝓡 D) ω
      (fun x ↦ (⟨stereoInvAmbient D x, stereoInvAmbient_mem_sphere D x⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)) :=
    h1.codRestrict_sphere (stereoInvAmbient_mem_sphere D)
  intro x
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (stereoInv D) Set.univ x).mp (h2 x)

/-- The generalized stereographic projection `stereoProj D` is real-analytic
(`ContMDiff (𝓡 D) (𝓡 D) ω`). -/
theorem contMDiff_stereoProj (D : ℕ) :
    ContMDiff (𝓡 D) (𝓡 D) ω (stereoProj D) := by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (D + 1))) = D + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ContMDiff (𝓡 D) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D + 1))) ω
      (fun χ : PuncturedSphere D ↦ (χ : EuclideanSpace ℝ (Fin (D + 1)))) :=
    contMDiff_coe_sphere.comp contMDiff_subtype_val
  exact (contDiffOn_stereoProjAmbient D).contMDiffOn.comp_contMDiff hcoe
    fun χ ↦ (ne_northPole_iff_last_ne_one D χ.1.2).mp χ.2

/-! ### Equivalence and Homeomorphism API -/

/-- The generalized stereographic projection as a homeomorphism
$\mathcal{S}^D \setminus \{\mathsf{N}\} \simeq_t \mathbb{R}^D$. -/
def stereoHomeomorph (D : ℕ) : PuncturedSphere D ≃ₜ EuclideanSpace ℝ (Fin D) where
  toFun := stereoProj D
  invFun := stereoInv D
  left_inv := stereoInv_stereoProj D
  right_inv := stereoProj_stereoInv D
  continuous_toFun := continuous_stereoProj D
  continuous_invFun := continuous_stereoInv D

/-- Application of `stereoHomeomorph D` equals `stereoProj D`. -/
@[simp]
theorem stereoHomeomorph_apply (D : ℕ) (χ : PuncturedSphere D) :
    stereoHomeomorph D χ = stereoProj D χ := by
  unfold stereoHomeomorph
  rfl

/-- Inverse application of `stereoHomeomorph D` equals `stereoInv D`. -/
@[simp]
theorem stereoHomeomorph_symm_apply (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    (stereoHomeomorph D).symm x = stereoInv D x := by
  unfold stereoHomeomorph
  rfl

/-- The generalized stereographic projection as a real-analytic diffeomorphism
$\mathcal{S}^D \setminus \{\mathsf{N}\} \simeq_\omega \mathbb{R}^D$. -/
def stereoDiffeomorph (D : ℕ) :
    PuncturedSphere D ≃ₘ^ω⟮𝓡 D, 𝓡 D⟯ EuclideanSpace ℝ (Fin D) where
  toEquiv := (stereoHomeomorph D).toEquiv
  contMDiff_toFun := by
    change ContMDiff (𝓡 D) (𝓡 D) ω (stereoHomeomorph D)
    have h : (stereoHomeomorph D : PuncturedSphere D → EuclideanSpace ℝ (Fin D)) = stereoProj D :=
      funext (stereoHomeomorph_apply D)
    rw [h]
    exact contMDiff_stereoProj D
  contMDiff_invFun := by
    change ContMDiff (𝓡 D) (𝓡 D) ω (stereoHomeomorph D).symm
    have h : ((stereoHomeomorph D).symm : EuclideanSpace ℝ (Fin D) → PuncturedSphere D) =
        stereoInv D :=
      funext (stereoHomeomorph_symm_apply D)
    rw [h]
    exact contMDiff_stereoInv D

/-- Application of `stereoDiffeomorph D` equals `stereoProj D`. -/
@[simp]
theorem stereoDiffeomorph_apply (D : ℕ) (χ : PuncturedSphere D) :
    stereoDiffeomorph D χ = stereoProj D χ := by
  unfold stereoDiffeomorph
  exact stereoHomeomorph_apply D χ

/-- Inverse application of `stereoDiffeomorph D` equals `stereoInv D`. -/
@[simp]
theorem stereoDiffeomorph_symm_apply (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    (stereoDiffeomorph D).symm x = stereoInv D x := by
  unfold stereoDiffeomorph
  exact stereoHomeomorph_symm_apply D x

/-- Homeomorphism identifying the one-point compactification of $\mathbb{R}^D$ with the unit
hypersphere $\mathcal{S}^D$, sending `OnePoint.infty` to `northPole D` and each
$x \in \mathbb{R}^D$ to `stereoInv D x`. -/
def onePointStereoHomeomorph (D : ℕ) :
    OnePoint (EuclideanSpace ℝ (Fin D)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 :=
  OnePoint.equivOfIsEmbeddingOfRangeEq
    ⟨northPole D, northPole_mem_sphere D⟩
    (fun x ↦ (stereoInv D x).1)
    (by
      have hsub :
          (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) =
            Subtype.val ∘ (stereoHomeomorph D).symm := by
        ext x i
        simp
      rw [hsub]
      exact Topology.IsEmbedding.subtypeVal.comp (stereoHomeomorph D).symm.isEmbedding)
    (by
      ext χ
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl⟩ h
        exact (stereoInv D x).2 (congrArg Subtype.val h)
      · intro h
        have hne : (χ : EuclideanSpace ℝ (Fin (D + 1))) ≠ northPole D :=
          fun h' ↦ h (Subtype.ext h')
        refine ⟨stereoProj D ⟨χ, hne⟩, ?_⟩
        exact congrArg Subtype.val (stereoInv_stereoProj D ⟨χ, hne⟩))

/-- `onePointStereoHomeomorph D` sends `x : EuclideanSpace ℝ (Fin D)` to `(stereoInv D x).1`. -/
@[simp]
theorem onePointStereoHomeomorph_coe (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    onePointStereoHomeomorph D x = (stereoInv D x).1 := by
  unfold onePointStereoHomeomorph
  rfl

/-- `onePointStereoHomeomorph D` sends `OnePoint.infty` to the North Pole on $\mathcal{S}^D$. -/
@[simp]
theorem onePointStereoHomeomorph_infty (D : ℕ) :
    onePointStereoHomeomorph D OnePoint.infty = ⟨northPole D, northPole_mem_sphere D⟩ := by
  unfold onePointStereoHomeomorph
  rfl

/-- The inverse of `onePointStereoHomeomorph D` sends the North Pole on $\mathcal{S}^D$ to
`OnePoint.infty`. -/
@[simp]
theorem onePointStereoHomeomorph_symm_infty (D : ℕ) :
    (onePointStereoHomeomorph D).symm ⟨northPole D, northPole_mem_sphere D⟩ = OnePoint.infty :=
  (Homeomorph.symm_apply_eq (onePointStereoHomeomorph D)).2
    (onePointStereoHomeomorph_infty D).symm

/-- The inverse of `onePointStereoHomeomorph D` sends `(stereoInv D x).1` to
`OnePoint.some x`. -/
@[simp]
theorem onePointStereoHomeomorph_symm_stereoInv (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    (onePointStereoHomeomorph D).symm (stereoInv D x).1 = OnePoint.some x :=
  (Homeomorph.symm_apply_eq (onePointStereoHomeomorph D)).2
    (onePointStereoHomeomorph_coe D x).symm

/-- The inverse of `onePointStereoHomeomorph D` sends any
$\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$ to `OnePoint.some (stereoProj D χ)`. -/
theorem onePointStereoHomeomorph_symm_punctured (D : ℕ) (χ : PuncturedSphere D) :
    (onePointStereoHomeomorph D).symm χ.1 = OnePoint.some (stereoProj D χ) := by
  rw [Homeomorph.symm_apply_eq, onePointStereoHomeomorph_coe]
  exact congrArg Subtype.val (stereoInv_stereoProj D χ).symm

/-! ### Bijectivity, Ranges, and Point-at-Infinity Limits -/

/-- The generalized stereographic projection
$\mathcal{P}_D : \mathcal{S}^D \setminus \{\mathsf{N}\} \to \mathbb{R}^D$ is bijective. -/
theorem bijective_stereoProj (D : ℕ) : Function.Bijective (stereoProj D) :=
  (stereoHomeomorph D).bijective

/-- The inverse generalized stereographic projection
$\mathcal{P}_D^{-1} : \mathbb{R}^D \to \mathcal{S}^D \setminus \{\mathsf{N}\}$ is bijective. -/
theorem bijective_stereoInv (D : ℕ) : Function.Bijective (stereoInv D) :=
  (stereoHomeomorph D).symm.bijective

/-- The range of `stereoProj D` is all of $\mathbb{R}^D$. -/
theorem range_stereoProj (D : ℕ) : Set.range (stereoProj D) = Set.univ :=
  (bijective_stereoProj D).surjective.range_eq

/-- The range of `fun x ↦ (stereoInv D x).1` is the punctured unit hypersphere
$\mathcal{S}^D \setminus \{\mathsf{N}\}$. -/
theorem range_coe_stereoInv (D : ℕ) :
    Set.range (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) =
      ({⟨northPole D, northPole_mem_sphere D⟩}ᶜ :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)) := by
  ext χ
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩ h
    exact (stereoInv D x).2 (congrArg Subtype.val h)
  · intro h
    have hne : (χ : EuclideanSpace ℝ (Fin (D + 1))) ≠ northPole D :=
      fun h' ↦ h (Subtype.ext h')
    exact ⟨stereoProj D ⟨χ, hne⟩, congrArg Subtype.val (stereoInv_stereoProj D ⟨χ, hne⟩)⟩

/-- As $x \to \infty$ in $\mathbb{R}^D$, `onePointStereoHomeomorph D x` converges to the North
Pole on $\mathcal{S}^D$. -/
theorem tendsto_onePointStereoHomeomorph_cobounded (D : ℕ) :
    Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin D) ↦ onePointStereoHomeomorph D x)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin D)))
      (nhds ⟨northPole D, northPole_mem_sphere D⟩) := by
  have hcont :
      Filter.Tendsto (onePointStereoHomeomorph D) (nhds OnePoint.infty)
        (nhds ⟨northPole D, northPole_mem_sphere D⟩) := by
    simpa [onePointStereoHomeomorph_infty] using
      ((onePointStereoHomeomorph D).continuous.continuousAt (x := OnePoint.infty)).tendsto
  have hcoe :
      Filter.Tendsto (OnePoint.some : EuclideanSpace ℝ (Fin D) → OnePoint _)
        (Bornology.cobounded (EuclideanSpace ℝ (Fin D))) (nhds OnePoint.infty) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  exact hcont.comp hcoe

/-- As $x \to \infty$ in $\mathbb{R}^D$, `(stereoInv D x).1` converges to the North Pole on
$\mathcal{S}^D$. -/
theorem tendsto_stereoInv_cobounded (D : ℕ) :
    Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin D)))
      (nhds ⟨northPole D, northPole_mem_sphere D⟩) := by
  simpa only [onePointStereoHomeomorph_coe] using tendsto_onePointStereoHomeomorph_cobounded D

/-- As $\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$ approaches the North Pole,
`stereoProj D χ` diverges to infinity in $\mathbb{R}^D$. -/
theorem tendsto_stereoProj_nhdsWithin_northPole (D : ℕ) :
    Filter.Tendsto (stereoProj D)
      (Filter.comap (fun χ : PuncturedSphere D ↦ χ.1)
        (nhdsWithin ⟨northPole D, northPole_mem_sphere D⟩
          {⟨northPole D, northPole_mem_sphere D⟩}ᶜ))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin D))) := by
  rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
    ← OnePoint.comap_coe_nhds_infty, Filter.tendsto_comap_iff]
  have hcomp :
      (OnePoint.some ∘ stereoProj D) =
        fun χ : PuncturedSphere D ↦ (onePointStereoHomeomorph D).symm χ.1 := by
    funext χ
    symm
    dsimp only [Function.comp_apply]
    rw [Homeomorph.symm_apply_eq, onePointStereoHomeomorph_coe]
    exact congrArg Subtype.val (stereoInv_stereoProj D χ).symm
  rw [hcomp]
  have hcont :
      Filter.Tendsto (onePointStereoHomeomorph D).symm
        (nhds ⟨northPole D, northPole_mem_sphere D⟩) (nhds OnePoint.infty) := by
    have hsymm :
        (onePointStereoHomeomorph D).symm ⟨northPole D, northPole_mem_sphere D⟩ =
          OnePoint.infty :=
      (Homeomorph.symm_apply_eq (onePointStereoHomeomorph D)).2
        (onePointStereoHomeomorph_infty D).symm
    simpa [hsymm] using
      ((onePointStereoHomeomorph D).symm.continuous.continuousAt
        (x := ⟨northPole D, northPole_mem_sphere D⟩)).tendsto
  exact (hcont.mono_left nhdsWithin_le_nhds).comp Filter.tendsto_comap

end Papers.arxiv_2512_11916
