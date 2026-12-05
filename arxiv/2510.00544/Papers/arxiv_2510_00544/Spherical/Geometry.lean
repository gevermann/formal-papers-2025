module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpaceForm.ModelMetric
public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Curve Geometry and Polar Coordinates in $\mathbb{S}^2$

Foundational differential geometry of curves on the unit $2$-sphere $\mathbb{S}^2$ modeled on
`SpaceForm.SphereSpace 2 1` with ambient Euclidean space `EuclideanSpace ℝ (Fin 3)` and reference
north pole $N = (0, 0, 1)$, formalized under standard Lean axioms.

## Main declarations

* `Sphere2`, `Euc3`, `sphNorthPole`, `coe_sphNorthPole`: the unit $2$-sphere model and north pole.
* `upperHemisphere`, `lowerHemisphere`, `mem_upperHemisphere_iff_dist`,
  `mem_lowerHemisphere_iff_dist`: open upper and lower hemispheres and their geodesic distance
  characterizations.
* `sphPsiVec`, `sphPsiVec_mem_sphere`, `sphPsi`, `dist_sphPsi_northPole`,
  `exists_sphPsi_eq_of_ne_poles`, `contDiff_sphPsiVec`, `sphPsiVec_du`, `sphPsiVec_dv`,
  `inner_sphPsiVec_du_self`, `inner_sphPsiVec_dv_self`, `inner_sphPsiVec_du_dv`: polar
  parametrization $\Psi(u, v)$, distance to $N$, surjectivity onto
  $\mathbb{S}^2 \setminus \{N, -N\}$, smoothness, and first fundamental form coefficients.
* `sphSpeed`, `sphEnergy`, `sphSpeed_sphPsi`, `sphEnergy_sphPsi`: speed, $\alpha$-moment-of-inertia
  energy functional, and their coordinate expressions.
* `sphNormal`, `sphNormal_sphPsi`, `sphCurvature`, `sphCurvature_eq_tripleProd`,
  `sphCurvature_sphPsi`: unit normal vector, geodesic curvature, scalar triple-product formula,
  and coordinate expressions.
* `sphRayTangent`, `sphRayTangent_sphPsi`, `inner_sphNormal_sphRayTangent_sphPsi`: unit tangent
  vector along minimizing geodesics from $N$ and its inner product with the unit normal.

## Source correspondence

Formalizes the geometric setup of Section 3.1 (polar parametrization $\Psi$, energy
\eqref{en-s}, normal vector, geodesic curvature \eqref{k2}, and radial tangent vector $\xi$) and
Section 3.3 (open hemispheres $\mathbb{S}^2_+$ and $\mathbb{S}^2_-$) of Aydin, Bueno, and López,
`arXiv:2510.00544`.
-/

public section

namespace Papers.arxiv_2510_00544

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Ambient Model, North Pole, and Open Hemispheres -/

/-- The unit $2$-sphere $\mathbb{S}^2$ modeled as `SpaceForm.SphereSpace 2 1`. -/
abbrev Sphere2 : Type := SpaceForm.SphereSpace 2 1

/-- Ambient $3$-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Euc3 : Type := EuclideanSpace ℝ (Fin 3)

private lemma inner_euc3 (x y : Euc3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_three]

private lemma norm_sq_euc3 (x : Euc3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc3]
  ring

private lemma euc3_eq_basis_sum (a b c : ℝ) :
    (!₂[a, b, c] : Euc3) =
      a • (!₂[1, 0, 0] : Euc3) + b • (!₂[0, 1, 0] : Euc3) + c • (!₂[0, 0, 1] : Euc3) := by
  ext i
  fin_cases i <;> simp

private lemma hasDerivAt_euc3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ (!₂[f₀ s, f₁ s, f₂ s] : Euc3)) !₂[f₀', f₁', f₂'] t := by
  have heq : (fun s ↦ (!₂[f₀ s, f₁ s, f₂ s] : Euc3)) =
      fun s ↦ f₀ s • (!₂[1, 0, 0] : Euc3) + f₁ s • (!₂[0, 1, 0] : Euc3) +
        f₂ s • (!₂[0, 0, 1] : Euc3) :=
    funext fun s ↦ euc3_eq_basis_sum (f₀ s) (f₁ s) (f₂ s)
  rw [heq]
  exact (((h₀.smul_const (!₂[1, 0, 0] : Euc3)).fun_add
    (h₁.smul_const (!₂[0, 1, 0] : Euc3))).fun_add
    (h₂.smul_const (!₂[0, 0, 1] : Euc3))).congr_deriv (euc3_eq_basis_sum f₀' f₁' f₂').symm

private lemma cross_euc3 (a b : Euc3) :
    a.cross b = !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by
  ext i
  rw [EuclideanSpace.ofLp_cross]
  fin_cases i <;> simp [crossProduct]

/-- Reference north pole $N = (0, 0, 1) \in \mathbb{S}^2$. -/
@[expose] noncomputable def sphNorthPole : Sphere2 := SpaceForm.SphereSpace.northPole

/-- Definitional unfolding of `sphNorthPole`. -/
theorem sphNorthPole_def : sphNorthPole = SpaceForm.SphereSpace.northPole := rfl

/-- Ambient coordinate vector of `sphNorthPole`. -/
@[simp, grind =]
theorem coe_sphNorthPole : (sphNorthPole.val : Euc3) = !₂[0, 0, 1] := by
  rw [sphNorthPole_def, SpaceForm.SphereSpace.coe_val_northPole]
  ext i
  fin_cases i <;> simp

/-- Ambient coordinate vector of the south pole `-sphNorthPole`. -/
@[grind =]
theorem coe_neg_sphNorthPole : ((-sphNorthPole).val : Euc3) = !₂[0, 0, -1] := by
  rw [SpaceForm.SphereSpace.coe_val_neg, coe_sphNorthPole]
  ext i
  fin_cases i <;> simp

/-- Inner product of a point on $\mathbb{S}^2$ with `sphNorthPole` equals its $z$-coordinate. -/
@[grind =]
theorem inner_sphNorthPole (p : Sphere2) :
    ⟪(p.val : Euc3), (sphNorthPole.val : Euc3)⟫ = (p.val : Euc3) 2 := by
  rw [coe_sphNorthPole, inner_euc3]
  simp

private lemma abs_coord_two_le_one (p : Sphere2) : |(p.val : Euc3) 2| ≤ 1 := by
  have hsq : (p.val : Euc3) 2 ^ 2 ≤ 1 ^ 2 := by
    have h1 : ‖(p.val : Euc3)‖ ^ 2 = 1 := by rw [p.norm_val, one_pow]
    rw [norm_sq_euc3] at h1
    nlinarith [sq_nonneg ((p.val : Euc3) 0), sq_nonneg ((p.val : Euc3) 1)]
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using hsq)

/-- Intrinsic spherical distance from `p` to `sphNorthPole` equals $\arccos(p_z)$. -/
theorem dist_sphNorthPole (p : Sphere2) :
    dist p sphNorthPole = Real.arccos ((p.val : Euc3) 2) := by
  rw [SpaceForm.SphereSpace.dist_eq_of_pos zero_lt_one, Real.sqrt_one, div_one, inner_sphNorthPole]

/-- Cosine of the spherical distance from `p` to `sphNorthPole` equals $p_z$. -/
@[simp, grind =]
theorem cos_dist_sphNorthPole (p : Sphere2) :
    Real.cos (dist p sphNorthPole) = (p.val : Euc3) 2 := by
  have h := SpaceForm.SphereSpace.cos_sqrt_mul_dist zero_lt_one p sphNorthPole
  rw [Real.sqrt_one, one_mul, inner_sphNorthPole] at h
  exact h

/-- Open upper hemisphere $\mathbb{S}^2_+ = \{p \in \mathbb{S}^2 \mid p_z > 0\}$. -/
@[expose] def upperHemisphere : Set Sphere2 := {p | 0 < (p.val : Euc3) 2}

/-- Definitional unfolding of `upperHemisphere`. -/
theorem upperHemisphere_def : upperHemisphere = {p | 0 < (p.val : Euc3) 2} := rfl

/-- Membership characterization for `upperHemisphere`. -/
@[simp, grind =]
theorem mem_upperHemisphere {p : Sphere2} :
    p ∈ upperHemisphere ↔ 0 < (p.val : Euc3) 2 := Iff.rfl

/-- Open lower hemisphere $\mathbb{S}^2_- = \{p \in \mathbb{S}^2 \mid p_z < 0\}$. -/
@[expose] def lowerHemisphere : Set Sphere2 := {p | (p.val : Euc3) 2 < 0}

/-- Definitional unfolding of `lowerHemisphere`. -/
theorem lowerHemisphere_def : lowerHemisphere = {p | (p.val : Euc3) 2 < 0} := rfl

/-- Membership characterization for `lowerHemisphere`. -/
@[simp, grind =]
theorem mem_lowerHemisphere {p : Sphere2} :
    p ∈ lowerHemisphere ↔ (p.val : Euc3) 2 < 0 := Iff.rfl

/-- A point lies in `upperHemisphere` if and only if its distance to $N$ is less than $\pi/2$. -/
theorem mem_upperHemisphere_iff_dist (p : Sphere2) :
    p ∈ upperHemisphere ↔ dist p sphNorthPole < Real.pi / 2 := by
  rw [mem_upperHemisphere, dist_sphNorthPole, ← Real.arccos_zero]
  have hp : (p.val : Euc3) 2 ∈ Icc (-1 : ℝ) 1 := abs_le.mp (abs_coord_two_le_one p)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (Real.strictAntiOn_arccos.lt_iff_gt hp h0).symm

/-- A point lies in `lowerHemisphere` if and only if its distance to $N$ exceeds $\pi/2$. -/
theorem mem_lowerHemisphere_iff_dist (p : Sphere2) :
    p ∈ lowerHemisphere ↔ Real.pi / 2 < dist p sphNorthPole := by
  rw [mem_lowerHemisphere, dist_sphNorthPole, ← Real.arccos_zero]
  have hp : (p.val : Euc3) 2 ∈ Icc (-1 : ℝ) 1 := abs_le.mp (abs_coord_two_le_one p)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (Real.strictAntiOn_arccos.lt_iff_gt h0 hp).symm

/-! ### 2. Polar Parametrization $\Psi(u, v)$ -/

/-- Ambient Euclidean polar map $\Psi(u, v) = (\sin u \cos v, \sin u \sin v, \cos u)$. -/
@[expose] noncomputable def sphPsiVec (u v : ℝ) : Euc3 :=
  !₂[Real.sin u * Real.cos v, Real.sin u * Real.sin v, Real.cos u]

/-- Definitional unfolding of `sphPsiVec`. -/
theorem sphPsiVec_def (u v : ℝ) :
    sphPsiVec u v = !₂[Real.sin u * Real.cos v, Real.sin u * Real.sin v, Real.cos u] := rfl

@[simp, grind =]
theorem sphPsiVec_apply_zero (u v : ℝ) : sphPsiVec u v 0 = Real.sin u * Real.cos v := rfl

@[simp, grind =]
theorem sphPsiVec_apply_one (u v : ℝ) : sphPsiVec u v 1 = Real.sin u * Real.sin v := rfl

@[simp, grind =]
theorem sphPsiVec_apply_two (u v : ℝ) : sphPsiVec u v 2 = Real.cos u := rfl

/-- Every value `sphPsiVec u v` lies on the unit sphere in $\mathbb{R}^3$. -/
theorem sphPsiVec_mem_sphere (u v : ℝ) : sphPsiVec u v ∈ Metric.sphere (0 : Euc3) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖sphPsiVec u v‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_euc3, sphPsiVec_apply_zero, sphPsiVec_apply_one, sphPsiVec_apply_two]
    calc (Real.sin u * Real.cos v) ^ 2 + (Real.sin u * Real.sin v) ^ 2 + Real.cos u ^ 2
        = Real.sin u ^ 2 * (Real.cos v ^ 2 + Real.sin v ^ 2) + Real.cos u ^ 2 := by ring
      _ = Real.sin u ^ 2 * 1 + Real.cos u ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 ^ 2 := by rw [mul_one, Real.sin_sq_add_cos_sq, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Polar parametrization $\Psi : \mathbb{R}^2 \to \mathbb{S}^2$. -/
@[expose] noncomputable def sphPsi (u v : ℝ) : Sphere2 :=
  ⟨⟨sphPsiVec u v, by exact sphPsiVec_mem_sphere u v⟩⟩

/-- Definitional unfolding of `sphPsi`. -/
theorem sphPsi_def (u v : ℝ) :
    sphPsi u v = ⟨⟨sphPsiVec u v, sphPsiVec_mem_sphere u v⟩⟩ := rfl

/-- Ambient coordinate vector of `sphPsi u v`. -/
@[simp, grind =]
theorem coe_sphPsi (u v : ℝ) : ((sphPsi u v).val : Euc3) = sphPsiVec u v := rfl

/-- At $u = 0$, `sphPsi 0 v` evaluates to `sphNorthPole`. -/
@[simp, grind =]
theorem sphPsi_zero (v : ℝ) : sphPsi 0 v = sphNorthPole := by
  ext i
  fin_cases i <;> simp

/-- At $u = \pi$, `sphPsi π v` evaluates to the south pole `-sphNorthPole`. -/
@[simp, grind =]
theorem sphPsi_pi (v : ℝ) : sphPsi Real.pi v = -sphNorthPole := by
  ext i
  fin_cases i <;> simp

/-- For $u \in [0, \pi]$, the distance from `sphPsi u v` to `sphNorthPole` equals $u$. -/
theorem dist_sphPsi_northPole {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) (v : ℝ) :
    dist (sphPsi u v) sphNorthPole = u := by
  rw [dist_sphNorthPole, coe_sphPsi, sphPsiVec_apply_two, Real.arccos_cos hu0 hupi]

/-- Polar points with $u \in (0, \pi/2)$ lie in `upperHemisphere`. -/
theorem sphPsi_mem_upperHemisphere {u : ℝ} (hu0 : 0 < u) (hupi2 : u < Real.pi / 2) (v : ℝ) :
    sphPsi u v ∈ upperHemisphere := by
  rw [mem_upperHemisphere, coe_sphPsi, sphPsiVec_apply_two]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hupi2⟩

/-- Polar points with $u \in (\pi/2, \pi)$ lie in `lowerHemisphere`. -/
theorem sphPsi_mem_lowerHemisphere {u : ℝ} (hupi2 : Real.pi / 2 < u) (hupi : u < Real.pi)
    (v : ℝ) : sphPsi u v ∈ lowerHemisphere := by
  rw [mem_lowerHemisphere, coe_sphPsi, sphPsiVec_apply_two]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt hupi2 (by linarith [Real.pi_pos])

/-- Surjectivity of `sphPsi` onto $\mathbb{S}^2 \setminus \{N, -N\}$ with $u \in (0, \pi)$. -/
theorem exists_sphPsi_eq_of_ne_poles {p : Sphere2}
    (hpN : p ≠ sphNorthPole) (hpS : p ≠ -sphNorthPole) :
    ∃ u ∈ Set.Ioo 0 Real.pi, ∃ v : ℝ, sphPsi u v = p := by
  set x : ℝ := (p.val : Euc3) 0
  set y : ℝ := (p.val : Euc3) 1
  set z : ℝ := (p.val : Euc3) 2
  have hnorm : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have h1 : ‖(p.val : Euc3)‖ ^ 2 = 1 := by rw [p.norm_val, one_pow]
    rwa [norm_sq_euc3] at h1
  have hxy_of_zsq : z ^ 2 = 1 → x = 0 ∧ y = 0 := fun hzsq ↦ by
    have h0 : x ^ 2 + y ^ 2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y]),
      sq_eq_zero_iff.mp (by linarith [sq_nonneg x, sq_nonneg y])⟩
  have hz_ne_one : z ≠ 1 := fun hz1 ↦ hpN <| by
    have hxy := hxy_of_zsq (by rw [hz1]; norm_num)
    ext i
    fin_cases i <;> simp [x, y, z, hxy.1, hxy.2, hz1]
  have hz_ne_neg_one : z ≠ -1 := fun hzn1 ↦ hpS <| by
    have hxy := hxy_of_zsq (by rw [hzn1]; norm_num)
    ext i
    fin_cases i <;> simp [x, y, z, hxy.1, hxy.2, hzn1]
  have hz_Icc : z ∈ Icc (-1 : ℝ) 1 := abs_le.mp (abs_coord_two_le_one p)
  have hz_Ioo : z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hz_Icc.1 hz_ne_neg_one.symm, lt_of_le_of_ne hz_Icc.2 hz_ne_one⟩
  set u : ℝ := Real.arccos z
  have hu_mem : u ∈ Ioo 0 Real.pi := by
    refine ⟨?_, ?_⟩
    · rw [← Real.arccos_one]
      exact Real.strictAntiOn_arccos hz_Icc ⟨by norm_num, by norm_num⟩ hz_Ioo.2
    · rw [← Real.arccos_neg_one]
      exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ hz_Icc hz_Ioo.1
  have hcos_u : Real.cos u = z := Real.cos_arccos hz_Icc.1 hz_Icc.2
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_mem_Ioo hu_mem
  have hsin_sq : Real.sin u ^ 2 = x ^ 2 + y ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq u, show Real.cos u ^ 2 = z ^ 2 by rw [hcos_u]]
  set r : ℝ := Real.sin u
  set a : ℝ := x / r
  set b : ℝ := y / r
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hr0 : r ≠ 0 := hsin_pos.ne'
    calc a ^ 2 + b ^ 2 = (x ^ 2 + y ^ 2) / r ^ 2 := by ring
      _ = r ^ 2 / r ^ 2 := by rw [hsin_sq]
      _ = 1 := div_self (pow_ne_zero 2 hr0)
  have ha_Icc : a ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
    linarith [sq_nonneg b]
  set θ : ℝ := Real.arccos a
  have hcos_θ : Real.cos θ = a := Real.cos_arccos ha_Icc.1 ha_Icc.2
  have hsin_θ : Real.sin θ = |b| := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  obtain ⟨v, hcos_v, hsin_v⟩ : ∃ v : ℝ, Real.cos v = a ∧ Real.sin v = b := by
    rcases le_total 0 b with hb | hb
    · exact ⟨θ, hcos_θ, hsin_θ.trans (abs_of_nonneg hb)⟩
    · exact ⟨-θ, (Real.cos_neg θ).trans hcos_θ,
        (Real.sin_neg θ).trans (by rw [hsin_θ, abs_of_nonpos hb, neg_neg])⟩
  refine ⟨u, hu_mem, v, ?_⟩
  ext i
  fin_cases i
  · change Real.sin u * Real.cos v = x
    rw [hcos_v]
    exact mul_div_cancel₀ x hsin_pos.ne'
  · change Real.sin u * Real.sin v = y
    rw [hsin_v]
    exact mul_div_cancel₀ y hsin_pos.ne'
  · exact hcos_u

/-! ### 3. Smoothness and Partial Derivatives of $\Psi(u, v)$ -/

/-- Smoothness of `sphPsiVec` on $\mathbb{R}^2$. -/
theorem contDiff_sphPsiVec : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ sphPsiVec q.1 q.2) := by
  have hcomp : (fun q : ℝ × ℝ ↦ sphPsiVec q.1 q.2) = fun q ↦
      (Real.sin q.1 * Real.cos q.2) • (!₂[1, 0, 0] : Euc3) +
        (Real.sin q.1 * Real.sin q.2) • (!₂[0, 1, 0] : Euc3) +
        Real.cos q.1 • (!₂[0, 0, 1] : Euc3) := by
    ext q i
    fin_cases i <;> simp [sphPsiVec]
  rw [hcomp]
  fun_prop

/-- Partial derivative of `sphPsiVec` with respect to $u$. -/
theorem hasDerivAt_sphPsiVec_du (u v : ℝ) :
    HasDerivAt (fun s ↦ sphPsiVec s v)
      !₂[Real.cos u * Real.cos v, Real.cos u * Real.sin v, -Real.sin u] u :=
  hasDerivAt_euc3 ((Real.hasDerivAt_sin u).mul_const (Real.cos v))
    ((Real.hasDerivAt_sin u).mul_const (Real.sin v)) (Real.hasDerivAt_cos u)

/-- Formula for $\partial_u \Psi(u, v)$. -/
theorem sphPsiVec_du (u v : ℝ) :
    deriv (fun s ↦ sphPsiVec s v) u =
      !₂[Real.cos u * Real.cos v, Real.cos u * Real.sin v, -Real.sin u] :=
  (hasDerivAt_sphPsiVec_du u v).deriv

/-- Partial derivative of `sphPsiVec` with respect to $v$. -/
theorem hasDerivAt_sphPsiVec_dv (u v : ℝ) :
    HasDerivAt (fun t ↦ sphPsiVec u t)
      !₂[-Real.sin u * Real.sin v, Real.sin u * Real.cos v, 0] v := by
  have h0 : HasDerivAt (fun t ↦ Real.sin u * Real.cos t) (-Real.sin u * Real.sin v) v := by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos v).const_mul (Real.sin u)
  exact hasDerivAt_euc3 h0 ((Real.hasDerivAt_sin v).const_mul (Real.sin u))
    (hasDerivAt_const v (Real.cos u))

/-- Formula for $\partial_v \Psi(u, v)$. -/
theorem sphPsiVec_dv (u v : ℝ) :
    deriv (fun t ↦ sphPsiVec u t) v =
      !₂[-Real.sin u * Real.sin v, Real.sin u * Real.cos v, 0] :=
  (hasDerivAt_sphPsiVec_dv u v).deriv

/-- First fundamental form coefficient $E = \langle \Psi_u, \Psi_u \rangle = 1$. -/
theorem inner_sphPsiVec_du_self (u v : ℝ) :
    ⟪deriv (fun s ↦ sphPsiVec s v) u, deriv (fun s ↦ sphPsiVec s v) u⟫ = 1 := by
  rw [sphPsiVec_du, inner_euc3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (Real.cos u * Real.cos v) * (Real.cos u * Real.cos v) +
        (Real.cos u * Real.sin v) * (Real.cos u * Real.sin v) + (-Real.sin u) * (-Real.sin u)
      = Real.cos u ^ 2 * (Real.cos v ^ 2 + Real.sin v ^ 2) + Real.sin u ^ 2 := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq]

/-- First fundamental form coefficient $G = \langle \Psi_v, \Psi_v \rangle = \sin^2 u$. -/
theorem inner_sphPsiVec_dv_self (u v : ℝ) :
    ⟪deriv (fun t ↦ sphPsiVec u t) v, deriv (fun t ↦ sphPsiVec u t) v⟫ = Real.sin u ^ 2 := by
  rw [sphPsiVec_dv, inner_euc3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (-Real.sin u * Real.sin v) * (-Real.sin u * Real.sin v) +
        (Real.sin u * Real.cos v) * (Real.sin u * Real.cos v) + 0 * 0
      = Real.sin u ^ 2 * (Real.sin v ^ 2 + Real.cos v ^ 2) := by ring
    _ = Real.sin u ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- First fundamental form coefficient $F = \langle \Psi_u, \Psi_v \rangle = 0$. -/
theorem inner_sphPsiVec_du_dv (u v : ℝ) :
    ⟪deriv (fun s ↦ sphPsiVec s v) u, deriv (fun t ↦ sphPsiVec u t) v⟫ = 0 := by
  rw [sphPsiVec_du, sphPsiVec_dv, inner_euc3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### 4. Speed, Energy, Normal, Geodesic Curvature, and Ray Tangent -/

private lemma hasDerivAt_sphPsiVec_curve {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun s ↦ sphPsiVec (u s) (v s))
      !₂[deriv u t * Real.cos (u t) * Real.cos (v t) -
           deriv v t * Real.sin (u t) * Real.sin (v t),
         deriv u t * Real.cos (u t) * Real.sin (v t) +
           deriv v t * Real.sin (u t) * Real.cos (v t),
         -(deriv u t * Real.sin (u t))] t := by
  have hsu := (Real.hasDerivAt_sin (u t)).comp t hu.hasDerivAt
  have hcu := (Real.hasDerivAt_cos (u t)).comp t hu.hasDerivAt
  have hsv := (Real.hasDerivAt_sin (v t)).comp t hv.hasDerivAt
  have hcv := (Real.hasDerivAt_cos (v t)).comp t hv.hasDerivAt
  have h0 : HasDerivAt (fun s ↦ Real.sin (u s) * Real.cos (v s))
      (deriv u t * Real.cos (u t) * Real.cos (v t) -
        deriv v t * Real.sin (u t) * Real.sin (v t)) t :=
    (hsu.fun_mul hcv).congr_deriv (by dsimp; ring)
  have h1 : HasDerivAt (fun s ↦ Real.sin (u s) * Real.sin (v s))
      (deriv u t * Real.cos (u t) * Real.sin (v t) +
        deriv v t * Real.sin (u t) * Real.cos (v t)) t :=
    (hsu.fun_mul hsv).congr_deriv (by dsimp; ring)
  have h2 : HasDerivAt (fun s ↦ Real.cos (u s)) (-(deriv u t * Real.sin (u t))) t :=
    hcu.congr_deriv (by ring)
  exact hasDerivAt_euc3 h0 h1 h2

private lemma deriv_coe_sphPsi_of_eventuallyEq {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, γ s = sphPsi (u s) (v s))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ (γ s).val.1) t =
      !₂[deriv u t * Real.cos (u t) * Real.cos (v t) -
           deriv v t * Real.sin (u t) * Real.sin (v t),
         deriv u t * Real.cos (u t) * Real.sin (v t) +
           deriv v t * Real.sin (u t) * Real.cos (v t),
         -(deriv u t * Real.sin (u t))] := by
  have hev : (fun s ↦ (γ s).val.1) =ᶠ[𝓝 t] fun s ↦ sphPsiVec (u s) (v s) :=
    hγ.mono fun s hs ↦ congrArg (fun p : Sphere2 ↦ (p.val : Euc3)) hs
  rw [hev.deriv_eq]
  exact (hasDerivAt_sphPsiVec_curve hu hv).deriv

/-- Velocity vector $\gamma'(t) \in \mathbb{R}^3$ in polar coordinates. -/
theorem deriv_coe_sphPsi {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ s, γ s = sphPsi (u s) (v s))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ (γ s).val.1) t =
      !₂[deriv u t * Real.cos (u t) * Real.cos (v t) -
           deriv v t * Real.sin (u t) * Real.sin (v t),
         deriv u t * Real.cos (u t) * Real.sin (v t) +
           deriv v t * Real.sin (u t) * Real.cos (v t),
         -(deriv u t * Real.sin (u t))] :=
  deriv_coe_sphPsi_of_eventuallyEq (Eventually.of_forall hγ) hu hv

/-- Euclidean speed $|\gamma'(t)|$ of a curve $\gamma : \mathbb{R} \to \mathbb{S}^2$. -/
@[expose] noncomputable def sphSpeed (γ : ℝ → Sphere2) (t : ℝ) : ℝ :=
  ‖deriv (fun s ↦ (γ s).val.1) t‖

/-- Definitional unfolding of `sphSpeed`. -/
theorem sphSpeed_def (γ : ℝ → Sphere2) (t : ℝ) :
    sphSpeed γ t = ‖deriv (fun s ↦ (γ s).val.1) t‖ := rfl

/-- Speed is always nonnegative. -/
theorem sphSpeed_nonneg (γ : ℝ → Sphere2) (t : ℝ) : 0 ≤ sphSpeed γ t :=
  norm_nonneg _

/-- Intrinsic $\alpha$-moment-of-inertia energy $E_\alpha[\gamma]$ on $[a, b]$. -/
@[expose] noncomputable def sphEnergy (α : ℝ) (γ : ℝ → Sphere2) (a b : ℝ) : ℝ :=
  ∫ t in a..b, dist (γ t) sphNorthPole ^ α * sphSpeed γ t

/-- Definitional unfolding of `sphEnergy`. -/
theorem sphEnergy_def (α : ℝ) (γ : ℝ → Sphere2) (a b : ℝ) :
    sphEnergy α γ a b = ∫ t in a..b, dist (γ t) sphNorthPole ^ α * sphSpeed γ t := rfl

/-- Coordinate speed formula $|\gamma'(t)| = \sqrt{u'(t)^2 + \sin^2 u(t)\, v'(t)^2}$
from a local polar representation. -/
theorem sphSpeed_sphPsi_of_eventuallyEq {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, γ s = sphPsi (u s) (v s))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    sphSpeed γ t = Real.sqrt (deriv u t ^ 2 + Real.sin (u t) ^ 2 * deriv v t ^ 2) := by
  rw [sphSpeed_def, deriv_coe_sphPsi_of_eventuallyEq hγ hu hv, ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_euc3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hid :
      (deriv u t * Real.cos (u t) * Real.cos (v t) -
          deriv v t * Real.sin (u t) * Real.sin (v t)) ^ 2 +
        (deriv u t * Real.cos (u t) * Real.sin (v t) +
          deriv v t * Real.sin (u t) * Real.cos (v t)) ^ 2 +
        (-(deriv u t * Real.sin (u t))) ^ 2 =
      deriv u t ^ 2 * (Real.cos (u t) ^ 2 * (Real.cos (v t) ^ 2 + Real.sin (v t) ^ 2) +
          Real.sin (u t) ^ 2) +
        Real.sin (u t) ^ 2 * deriv v t ^ 2 * (Real.sin (v t) ^ 2 + Real.cos (v t) ^ 2) := by
    ring
  rw [hid, Real.cos_sq_add_sin_sq (v t), mul_one, Real.cos_sq_add_sin_sq (u t), mul_one,
    Real.sin_sq_add_cos_sq (v t), mul_one]

/-- Coordinate speed formula for a globally parametrized curve $\gamma(t) = \Psi(u(t), v(t))$. -/
theorem sphSpeed_sphPsi {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ s, γ s = sphPsi (u s) (v s))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    sphSpeed γ t = Real.sqrt (deriv u t ^ 2 + Real.sin (u t) ^ 2 * deriv v t ^ 2) :=
  sphSpeed_sphPsi_of_eventuallyEq (Eventually.of_forall hγ) hu hv

/-- Coordinate speed formula on $(a, b)$ for a curve parametrized on $[a, b]$. -/
theorem sphSpeed_sphPsi_on {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hγ : ∀ s ∈ Set.Icc a b, γ s = sphPsi (u s) (v s))
    (hu : DifferentiableOn ℝ u (Set.Icc a b)) (hv : DifferentiableOn ℝ v (Set.Icc a b)) :
    sphSpeed γ t = Real.sqrt (deriv u t ^ 2 + Real.sin (u t) ^ 2 * deriv v t ^ 2) := by
  have hnhds : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  exact sphSpeed_sphPsi_of_eventuallyEq (eventually_of_mem hnhds hγ)
    ((hu t (Ioo_subset_Icc_self ht)).differentiableAt hnhds)
    ((hv t (Ioo_subset_Icc_self ht)).differentiableAt hnhds)

/-- Coordinate energy formula on $[a, b]$ with $u(t) \in [0, \pi]$ (Eq. \eqref{en-s}). -/
theorem sphEnergy_sphPsi_Icc (α : ℝ) {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Set.Icc a b, γ t = sphPsi (u t) (v t))
    (hu_mem : ∀ t ∈ Set.Icc a b, u t ∈ Set.Icc 0 Real.pi)
    (hu : DifferentiableOn ℝ u (Set.Icc a b)) (hv : DifferentiableOn ℝ v (Set.Icc a b)) :
    sphEnergy α γ a b =
      ∫ t in a..b, u t ^ α * Real.sqrt (deriv u t ^ 2 + Real.sin (u t) ^ 2 * deriv v t ^ 2) := by
  rw [sphEnergy_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hne] with t htb ht_uIoc
  rw [uIoc_of_le hab] at ht_uIoc
  have ht : t ∈ Ioo a b := ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 htb⟩
  have htIcc := Ioo_subset_Icc_self ht
  have hut := hu_mem t htIcc
  rw [hγ t htIcc, dist_sphPsi_northPole hut.1 hut.2, sphSpeed_sphPsi_on ht hγ hu hv]

/-- Coordinate energy formula on $[a, b]$ (Eq. \eqref{en-s}). -/
theorem sphEnergy_sphPsi (α : ℝ) {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Set.Icc a b, γ t = sphPsi (u t) (v t))
    (hu_mem : ∀ t ∈ Set.Icc a b, u t ∈ Set.Ioo 0 Real.pi)
    (hu : DifferentiableOn ℝ u (Set.Icc a b)) (hv : DifferentiableOn ℝ v (Set.Icc a b)) :
    sphEnergy α γ a b =
      ∫ t in a..b, u t ^ α * Real.sqrt (deriv u t ^ 2 + Real.sin (u t) ^ 2 * deriv v t ^ 2) :=
  sphEnergy_sphPsi_Icc α hab hγ (fun t ht ↦ Ioo_subset_Icc_self (hu_mem t ht)) hu hv

/-- Coordinate energy formula for a globally parametrized curve $\gamma(t) = \Psi(u(t), v(t))$. -/
theorem sphEnergy_sphPsi_of_forall (α : ℝ) {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {a b : ℝ}
    (hγ : ∀ t, γ t = sphPsi (u t) (v t))
    (hu_mem : ∀ t ∈ Set.uIcc a b, u t ∈ Set.Icc 0 Real.pi)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    sphEnergy α γ a b =
      ∫ t in a..b, u t ^ α * Real.sqrt (deriv u t ^ 2 + Real.sin (u t) ^ 2 * deriv v t ^ 2) := by
  rw [sphEnergy_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hut := hu_mem t ht
  rw [hγ t, dist_sphPsi_northPole hut.1 hut.2, sphSpeed_sphPsi hγ (hu t) (hv t)]

/-- Unit normal vector $\mathbf{n}(t) = \frac{\gamma'(t) \times \gamma(t)}{|\gamma'(t)|}$. -/
@[expose] noncomputable def sphNormal (γ : ℝ → Sphere2) (t : ℝ) : Euc3 :=
  (sphSpeed γ t)⁻¹ • (deriv (fun s ↦ (γ s).val.1) t).cross (γ t).val.1

/-- Definitional unfolding of `sphNormal`. -/
theorem sphNormal_def (γ : ℝ → Sphere2) (t : ℝ) :
    sphNormal γ t = (sphSpeed γ t)⁻¹ • (deriv (fun s ↦ (γ s).val.1) t).cross (γ t).val.1 := rfl

/-- `sphNormal γ t` is orthogonal to the position vector $\gamma(t) \in \mathbb{R}^3$. -/
@[simp, grind =]
theorem inner_sphNormal_val (γ : ℝ → Sphere2) (t : ℝ) :
    ⟪sphNormal γ t, (γ t).val.1⟫ = 0 := by
  rw [sphNormal_def, real_inner_smul_left, real_inner_comm, EuclideanSpace.inner_cross_self,
    mul_zero]

/-- `sphNormal γ t` is orthogonal to the velocity vector $\gamma'(t) \in \mathbb{R}^3$. -/
@[simp, grind =]
theorem inner_sphNormal_deriv (γ : ℝ → Sphere2) (t : ℝ) :
    ⟪sphNormal γ t, deriv (fun s ↦ (γ s).val.1) t⟫ = 0 := by
  rw [sphNormal_def, real_inner_smul_left, real_inner_comm, EuclideanSpace.inner_self_cross,
    mul_zero]

/-- At any regular point ($|\gamma'(t)| \ne 0$) where $\gamma$ is differentiable, `sphNormal γ t`
is a unit vector. -/
theorem norm_sphNormal {γ : ℝ → Sphere2} {t : ℝ}
    (hspd : sphSpeed γ t ≠ 0) (hdiff : DifferentiableAt ℝ (fun s ↦ (γ s).val.1) t) :
    ‖sphNormal γ t‖ = 1 := by
  have horth : ⟪deriv (fun s ↦ (γ s).val.1) t, (γ t).val.1⟫ = 0 := by
    have hconst : HasDerivAt (fun s ↦ ⟪(γ s).val.1, (γ s).val.1⟫) 0 t := by
      have h1 : (fun s ↦ ⟪(γ s).val.1, (γ s).val.1⟫) = fun _ ↦ (1 : ℝ) := by
        ext s
        rw [real_inner_self_eq_norm_sq, (γ s).norm_val, one_pow]
      rw [h1]
      exact hasDerivAt_const t (1 : ℝ)
    have hinner := HasDerivAt.inner ℝ hdiff.hasDerivAt hdiff.hasDerivAt
    have heq := hconst.unique hinner
    rw [real_inner_comm] at heq
    linarith
  have hcross_sq : ‖(deriv (fun s ↦ (γ s).val.1) t).cross (γ t).val.1‖ ^ 2 =
      sphSpeed γ t ^ 2 := by
    rw [EuclideanSpace.norm_sq_cross, ← sphSpeed_def, (γ t).norm_val, horth]
    ring
  have hcross_norm : ‖(deriv (fun s ↦ (γ s).val.1) t).cross (γ t).val.1‖ = sphSpeed γ t :=
    (sq_eq_sq₀ (norm_nonneg _) (sphSpeed_nonneg γ t)).mp hcross_sq
  rw [sphNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sphSpeed_nonneg γ t)),
    hcross_norm, inv_mul_cancel₀ hspd]

/-- Coordinate formula for `sphNormal` from a local polar representation. -/
theorem sphNormal_sphPsi_of_eventuallyEq {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, γ s = sphPsi (u s) (v s))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    sphNormal γ t =
      !₂[(deriv u t * Real.sin (v t) +
            deriv v t * Real.sin (u t) * Real.cos (u t) * Real.cos (v t)) / sphSpeed γ t,
         (-deriv u t * Real.cos (v t) +
            deriv v t * Real.sin (u t) * Real.cos (u t) * Real.sin (v t)) / sphSpeed γ t,
         (-deriv v t * Real.sin (u t) ^ 2) / sphSpeed γ t] := by
  have hγt : (γ t).val.1 = sphPsiVec (u t) (v t) := by rw [hγ.self_of_nhds, coe_sphPsi]
  rw [sphNormal_def, deriv_coe_sphPsi_of_eventuallyEq hγ hu hv, hγt, cross_euc3]
  ext i
  fin_cases i <;>
    simp only [PiLp.smul_apply, smul_eq_mul, sphPsiVec_apply_zero, sphPsiVec_apply_one,
      sphPsiVec_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [inv_mul_eq_div]
    congr 1
    calc (deriv u t * Real.cos (u t) * Real.sin (v t) +
            deriv v t * Real.sin (u t) * Real.cos (v t)) * Real.cos (u t) -
          -(deriv u t * Real.sin (u t)) * (Real.sin (u t) * Real.sin (v t))
        = deriv u t * Real.sin (v t) * (Real.cos (u t) ^ 2 + Real.sin (u t) ^ 2) +
            deriv v t * Real.sin (u t) * Real.cos (u t) * Real.cos (v t) := by ring
      _ = deriv u t * Real.sin (v t) +
            deriv v t * Real.sin (u t) * Real.cos (u t) * Real.cos (v t) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
  · rw [inv_mul_eq_div]
    congr 1
    calc -(deriv u t * Real.sin (u t)) * (Real.sin (u t) * Real.cos (v t)) -
          (deriv u t * Real.cos (u t) * Real.cos (v t) -
            deriv v t * Real.sin (u t) * Real.sin (v t)) * Real.cos (u t)
        = -deriv u t * Real.cos (v t) * (Real.sin (u t) ^ 2 + Real.cos (u t) ^ 2) +
            deriv v t * Real.sin (u t) * Real.cos (u t) * Real.sin (v t) := by ring
      _ = -deriv u t * Real.cos (v t) +
            deriv v t * Real.sin (u t) * Real.cos (u t) * Real.sin (v t) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
  · rw [inv_mul_eq_div]
    congr 1
    calc (deriv u t * Real.cos (u t) * Real.cos (v t) -
            deriv v t * Real.sin (u t) * Real.sin (v t)) * (Real.sin (u t) * Real.sin (v t)) -
          (deriv u t * Real.cos (u t) * Real.sin (v t) +
            deriv v t * Real.sin (u t) * Real.cos (v t)) * (Real.sin (u t) * Real.cos (v t))
        = -deriv v t * Real.sin (u t) ^ 2 * (Real.sin (v t) ^ 2 + Real.cos (v t) ^ 2) := by ring
      _ = -deriv v t * Real.sin (u t) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Coordinate formula for `sphNormal` along $\gamma(t) = \Psi(u(t), v(t))$. -/
theorem sphNormal_sphPsi {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ s, γ s = sphPsi (u s) (v s))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    sphNormal γ t =
      !₂[(deriv u t * Real.sin (v t) +
            deriv v t * Real.sin (u t) * Real.cos (u t) * Real.cos (v t)) / sphSpeed γ t,
         (-deriv u t * Real.cos (v t) +
            deriv v t * Real.sin (u t) * Real.cos (u t) * Real.sin (v t)) / sphSpeed γ t,
         (-deriv v t * Real.sin (u t) ^ 2) / sphSpeed γ t] :=
  sphNormal_sphPsi_of_eventuallyEq (Eventually.of_forall hγ) hu hv

/-- Geodesic curvature
$\kappa(t) = \frac{\langle \gamma''(t), \mathbf{n}(t) \rangle}{|\gamma'(t)|^2}$
(Eq. \eqref{k2}). -/
@[expose] noncomputable def sphCurvature (γ : ℝ → Sphere2) (t : ℝ) : ℝ :=
  ⟪deriv (deriv (fun s ↦ (γ s).val.1)) t, sphNormal γ t⟫ / sphSpeed γ t ^ 2

/-- Definitional unfolding of `sphCurvature`. -/
theorem sphCurvature_def (γ : ℝ → Sphere2) (t : ℝ) :
    sphCurvature γ t =
      ⟪deriv (deriv (fun s ↦ (γ s).val.1)) t, sphNormal γ t⟫ / sphSpeed γ t ^ 2 := rfl

/-- Scalar triple-product formula
$\kappa(t) = \frac{\det(\gamma''(t), \gamma'(t), \gamma(t))}{|\gamma'(t)|^3}$ (Eq. \eqref{k2}). -/
theorem sphCurvature_eq_tripleProd (γ : ℝ → Sphere2) (t : ℝ) :
    sphCurvature γ t =
      EuclideanSpace.tripleProd (deriv (deriv (fun s ↦ (γ s).val.1)) t)
        (deriv (fun s ↦ (γ s).val.1) t) (γ t).val.1 / sphSpeed γ t ^ 3 := by
  rw [sphCurvature_def, sphNormal_def, real_inner_smul_right, EuclideanSpace.tripleProd_def]
  set v := sphSpeed γ t
  set d := ⟪deriv (deriv (fun s ↦ (γ s).val.1)) t,
    (deriv (fun s ↦ (γ s).val.1) t).cross (γ t).val.1⟫
  rcases eq_or_ne v 0 with hv0 | hv0
  · simp [hv0]
  · field_simp [hv0]

private lemma second_deriv_coe_sphPsi_of_eventuallyEq {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, γ s = sphPsi (u s) (v s))
    (hu1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u s) (hv1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ v s)
    (hu2 : DifferentiableAt ℝ (deriv u) t) (hv2 : DifferentiableAt ℝ (deriv v) t) :
    deriv (deriv (fun s ↦ (γ s).val.1)) t =
      !₂[deriv (deriv u) t * Real.cos (u t) * Real.cos (v t) -
           (deriv u t ^ 2 + deriv v t ^ 2) * Real.sin (u t) * Real.cos (v t) -
           2 * deriv u t * deriv v t * Real.cos (u t) * Real.sin (v t) -
           deriv (deriv v) t * Real.sin (u t) * Real.sin (v t),
         deriv (deriv u) t * Real.cos (u t) * Real.sin (v t) -
           (deriv u t ^ 2 + deriv v t ^ 2) * Real.sin (u t) * Real.sin (v t) +
           2 * deriv u t * deriv v t * Real.cos (u t) * Real.cos (v t) +
           deriv (deriv v) t * Real.sin (u t) * Real.cos (v t),
         -(deriv (deriv u) t * Real.sin (u t) + deriv u t ^ 2 * Real.cos (u t))] := by
  have hnhds : (fun s ↦ deriv (fun τ ↦ (γ τ).val.1) s) =ᶠ[𝓝 t]
      fun s ↦ !₂[deriv u s * Real.cos (u s) * Real.cos (v s) -
             deriv v s * Real.sin (u s) * Real.sin (v s),
           deriv u s * Real.cos (u s) * Real.sin (v s) +
             deriv v s * Real.sin (u s) * Real.cos (v s),
           -(deriv u s * Real.sin (u s))] := by
    filter_upwards [eventually_eventually_nhds.mpr hγ, hu1, hv1] with s hs hus hvs
    exact deriv_coe_sphPsi_of_eventuallyEq hs hus hvs
  rw [Filter.EventuallyEq.deriv_eq hnhds]
  have hu := hu1.self_of_nhds.hasDerivAt
  have hv := hv1.self_of_nhds.hasDerivAt
  have hu' := hu2.hasDerivAt
  have hv' := hv2.hasDerivAt
  have hsu := (Real.hasDerivAt_sin (u t)).comp t hu
  have hcu := (Real.hasDerivAt_cos (u t)).comp t hu
  have hsv := (Real.hasDerivAt_sin (v t)).comp t hv
  have hcv := (Real.hasDerivAt_cos (v t)).comp t hv
  have h0 : HasDerivAt
      (fun s ↦ deriv u s * Real.cos (u s) * Real.cos (v s) -
        deriv v s * Real.sin (u s) * Real.sin (v s))
      (deriv (deriv u) t * Real.cos (u t) * Real.cos (v t) -
        (deriv u t ^ 2 + deriv v t ^ 2) * Real.sin (u t) * Real.cos (v t) -
        2 * deriv u t * deriv v t * Real.cos (u t) * Real.sin (v t) -
        deriv (deriv v) t * Real.sin (u t) * Real.sin (v t)) t :=
    (((hu'.fun_mul hcu).fun_mul hcv).fun_sub ((hv'.fun_mul hsu).fun_mul hsv)).congr_deriv
      (by dsimp; ring)
  have h1 : HasDerivAt
      (fun s ↦ deriv u s * Real.cos (u s) * Real.sin (v s) +
        deriv v s * Real.sin (u s) * Real.cos (v s))
      (deriv (deriv u) t * Real.cos (u t) * Real.sin (v t) -
        (deriv u t ^ 2 + deriv v t ^ 2) * Real.sin (u t) * Real.sin (v t) +
        2 * deriv u t * deriv v t * Real.cos (u t) * Real.cos (v t) +
        deriv (deriv v) t * Real.sin (u t) * Real.cos (v t)) t :=
    (((hu'.fun_mul hcu).fun_mul hsv).fun_add ((hv'.fun_mul hsu).fun_mul hcv)).congr_deriv
      (by dsimp; ring)
  have h2 : HasDerivAt (fun s ↦ -(deriv u s * Real.sin (u s)))
      (-(deriv (deriv u) t * Real.sin (u t) + deriv u t ^ 2 * Real.cos (u t))) t :=
    (hu'.fun_mul hsu).fun_neg.congr_deriv (by dsimp; ring)
  exact (hasDerivAt_euc3 h0 h1 h2).deriv

/-- Coordinate geodesic curvature formula (Eq. \eqref{k2}) from a local polar representation. -/
theorem sphCurvature_sphPsi_of_eventuallyEq {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, γ s = sphPsi (u s) (v s))
    (hu1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u s) (hv1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ v s)
    (hu2 : DifferentiableAt ℝ (deriv u) t) (hv2 : DifferentiableAt ℝ (deriv v) t) :
    sphCurvature γ t =
      -(deriv v t * Real.cos (u t) *
          (2 * deriv u t ^ 2 + deriv v t ^ 2 * Real.sin (u t) ^ 2) +
        Real.sin (u t) * (deriv u t * deriv (deriv v) t - deriv (deriv u) t * deriv v t)) /
        sphSpeed γ t ^ 3 := by
  have hγt : (γ t).val.1 = sphPsiVec (u t) (v t) := by rw [hγ.self_of_nhds, coe_sphPsi]
  rw [sphCurvature_eq_tripleProd, EuclideanSpace.tripleProd_def,
    second_deriv_coe_sphPsi_of_eventuallyEq hγ hu1 hv1 hu2 hv2,
    deriv_coe_sphPsi_of_eventuallyEq hγ hu1.self_of_nhds hv1.self_of_nhds, hγt, cross_euc3,
    inner_euc3]
  simp only [sphPsiVec_apply_zero, sphPsiVec_apply_one, sphPsiVec_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  have hcu2 : Real.cos (u t) ^ 2 = 1 - Real.sin (u t) ^ 2 := Real.cos_sq' (u t)
  have hcu3 : Real.cos (u t) ^ 3 = Real.cos (u t) * (1 - Real.sin (u t) ^ 2) := by
    rw [← hcu2]; ring
  have hcv2 : Real.cos (v t) ^ 2 = 1 - Real.sin (v t) ^ 2 := Real.cos_sq' (v t)
  ring_nf
  simp only [hcu3, hcu2, hcv2]
  ring

/-- Coordinate geodesic curvature formula along $\gamma(t) = \Psi(u(t), v(t))$. -/
theorem sphCurvature_sphPsi {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ s, γ s = sphPsi (u s) (v s))
    (hu1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u s) (hv1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ v s)
    (hu2 : DifferentiableAt ℝ (deriv u) t) (hv2 : DifferentiableAt ℝ (deriv v) t) :
    sphCurvature γ t =
      -(deriv v t * Real.cos (u t) *
          (2 * deriv u t ^ 2 + deriv v t ^ 2 * Real.sin (u t) ^ 2) +
        Real.sin (u t) * (deriv u t * deriv (deriv v) t - deriv (deriv u) t * deriv v t)) /
        sphSpeed γ t ^ 3 :=
  sphCurvature_sphPsi_of_eventuallyEq (Eventually.of_forall hγ) hu1 hv1 hu2 hv2

private lemma eventually_differentiableAt_of_contDiffAt_two {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) t := by
  refine ⟨?_, (hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero⟩
  filter_upwards [hf.eventually (by simp)] with s hs
  exact hs.differentiableAt (by norm_num)

/-- Coordinate geodesic curvature formula under $C^2$ regularity of $u$ and $v$ at $t$. -/
theorem sphCurvature_sphPsi_contDiff {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ s, γ s = sphPsi (u s) (v s))
    (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) :
    sphCurvature γ t =
      -(deriv v t * Real.cos (u t) *
          (2 * deriv u t ^ 2 + deriv v t ^ 2 * Real.sin (u t) ^ 2) +
        Real.sin (u t) * (deriv u t * deriv (deriv v) t - deriv (deriv u) t * deriv v t)) /
        sphSpeed γ t ^ 3 :=
  sphCurvature_sphPsi hγ
    (eventually_differentiableAt_of_contDiffAt_two hu).1
    (eventually_differentiableAt_of_contDiffAt_two hv).1
    (eventually_differentiableAt_of_contDiffAt_two hu).2
    (eventually_differentiableAt_of_contDiffAt_two hv).2

/-- Unit tangent vector $\xi(p)$ at $p \in \mathbb{S}^2 \setminus \{N, -N\}$ of the minimizing
geodesic from `sphNorthPole` to $p$. -/
@[expose] noncomputable def sphRayTangent (p : Sphere2) : Euc3 :=
  (Real.sin (dist p sphNorthPole))⁻¹ •
    (⟪(p.val : Euc3), (sphNorthPole.val : Euc3)⟫ • (p.val : Euc3) - (sphNorthPole.val : Euc3))

/-- Definitional unfolding of `sphRayTangent`. -/
theorem sphRayTangent_def (p : Sphere2) :
    sphRayTangent p =
      (Real.sin (dist p sphNorthPole))⁻¹ •
        (⟪(p.val : Euc3), (sphNorthPole.val : Euc3)⟫ • (p.val : Euc3) -
          (sphNorthPole.val : Euc3)) := rfl

/-- Coordinate expression for `sphRayTangent (sphPsi u v)` when $u \in (0, \pi)$. -/
theorem sphRayTangent_sphPsi {u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) (v : ℝ) :
    sphRayTangent (sphPsi u v) =
      !₂[Real.cos u * Real.cos v, Real.cos u * Real.sin v, -Real.sin u] := by
  rw [sphRayTangent_def, dist_sphPsi_northPole hu.1.le hu.2.le, inner_sphNorthPole, coe_sphPsi,
    coe_sphNorthPole, sphPsiVec_apply_two, sphPsiVec_def]
  have hsin : Real.sin u ≠ 0 := (Real.sin_pos_of_mem_Ioo hu).ne'
  ext i
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [Nat.reduceAdd, Fin.isValue, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val,
      smul_eq_mul]
  · field_simp [hsin]
    ring
  · field_simp [hsin]
    ring
  · rw [show Real.cos u * Real.cos u - 1 = -(Real.sin u ^ 2) by
      linarith [Real.sin_sq_add_cos_sq u]]
    field_simp [hsin]

/-- For every $p \in \mathbb{S}^2 \setminus \{N, -N\}$, `sphRayTangent p` is a unit vector. -/
theorem norm_sphRayTangent {p : Sphere2} (hpN : p ≠ sphNorthPole) (hpS : p ≠ -sphNorthPole) :
    ‖sphRayTangent p‖ = 1 := by
  obtain ⟨u, hu, v, rfl⟩ := exists_sphPsi_eq_of_ne_poles hpN hpS
  rw [sphRayTangent_sphPsi hu, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euc3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (Real.cos u * Real.cos v) ^ 2 + (Real.cos u * Real.sin v) ^ 2 + (-Real.sin u) ^ 2
      = Real.cos u ^ 2 * (Real.cos v ^ 2 + Real.sin v ^ 2) + Real.sin u ^ 2 := by ring
    _ = 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq, one_pow]

/-- For every $p \in \mathbb{S}^2$, `sphRayTangent p` is orthogonal to $p \in \mathbb{R}^3$. -/
@[simp, grind =]
theorem inner_sphRayTangent_val (p : Sphere2) :
    ⟪sphRayTangent p, (p.val : Euc3)⟫ = 0 := by
  rw [sphRayTangent_def, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, p.norm_val, one_pow, mul_one,
    real_inner_comm (sphNorthPole.val : Euc3), sub_self, mul_zero]

/-- Coordinate inner product
$\langle \mathbf{n}(t), \xi(\gamma(t)) \rangle = \frac{v'(t) \sin u(t)}{|\gamma'(t)|}$
from a local polar representation. -/
theorem inner_sphNormal_sphRayTangent_sphPsi_of_eventuallyEq
    {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ᶠ s in 𝓝 t, γ s = sphPsi (u s) (v s)) (hu_mem : u t ∈ Set.Ioo 0 Real.pi)
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    ⟪sphNormal γ t, sphRayTangent (γ t)⟫ = (deriv v t * Real.sin (u t)) / sphSpeed γ t := by
  rw [sphNormal_sphPsi_of_eventuallyEq hγ hu hv, hγ.self_of_nhds, sphRayTangent_sphPsi hu_mem,
    inner_euc3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set spd := sphSpeed γ t
  calc ((deriv u t * Real.sin (v t) +
          deriv v t * Real.sin (u t) * Real.cos (u t) * Real.cos (v t)) / spd) *
          (Real.cos (u t) * Real.cos (v t)) +
        ((-deriv u t * Real.cos (v t) +
          deriv v t * Real.sin (u t) * Real.cos (u t) * Real.sin (v t)) / spd) *
          (Real.cos (u t) * Real.sin (v t)) +
        ((-deriv v t * Real.sin (u t) ^ 2) / spd) * (-Real.sin (u t))
      = (deriv v t * Real.sin (u t) *
          (Real.cos (u t) ^ 2 * (Real.cos (v t) ^ 2 + Real.sin (v t) ^ 2) +
            Real.sin (u t) ^ 2)) / spd := by ring
    _ = (deriv v t * Real.sin (u t)) / spd := by
        rw [Real.cos_sq_add_sin_sq (v t), mul_one, Real.cos_sq_add_sin_sq (u t), mul_one]

/-- Coordinate inner product
$\langle \mathbf{n}(t), \xi(\gamma(t)) \rangle = \frac{v'(t) \sin u(t)}{|\gamma'(t)|}$
along $\gamma(t) = \Psi(u(t), v(t))$. -/
theorem inner_sphNormal_sphRayTangent_sphPsi
    {γ : ℝ → Sphere2} {u v : ℝ → ℝ} {t : ℝ}
    (hγ : ∀ s, γ s = sphPsi (u s) (v s)) (hu_mem : u t ∈ Set.Ioo 0 Real.pi)
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    ⟪sphNormal γ t, sphRayTangent (γ t)⟫ = (deriv v t * Real.sin (u t)) / sphSpeed γ t :=
  inner_sphNormal_sphRayTangent_sphPsi_of_eventuallyEq (Eventually.of_forall hγ) hu_mem hu hv

end Papers.arxiv_2510_00544
