module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan O'Loughlin, "Describing the Numerical
   Range and $C$-Numerical Range of Matrices via Their Unitary Orbits and the Joukowsky
   Transform", arXiv:2504.05481, https://arxiv.org/abs/2504.05481. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05481.Defs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The Elliptical Range Theorem via the Joukowsky Transform

For $2 \times 2$ complex matrices, this module establishes the Joukowsky-transform proof of the
Elliptical Range Theorem, characterizes the image of the unit circle under the two-parameter
Joukowsky transform $J_{b,c}(z) = b z + c / z$ as an ellipse boundary, solves the $2 \times 2$
inverse numerical range problem by explicit spherical-angle parametrization, and works out the
concrete benchmark $A = \mathrm{offDiagTwo}(8, 4)$ at $p = 1 + i$.

## Main declarations

- `Complex.image_weightedJoukowsky_eq_ellipseBoundary`,
  `Complex.image_weightedJoukowsky_eq_frontier_ellipseSet`: the unit-circle image of
  `Complex.weightedJoukowsky b c` equals the rotated ellipse boundary with semi-axes
  `‖b‖ + ‖c‖` and `|‖b‖ - ‖c‖|`, and coincides with the topological frontier of the corresponding
  solid ellipse.
- `Matrix.joukowskyUnitVec`, `Matrix.joukowskyUnitVec_def`, `Matrix.joukowskyUnitVec_zero`,
  `Matrix.joukowskyUnitVec_one`, `Matrix.norm_joukowskyUnitVec`,
  `Matrix.inner_offDiagTwo_joukowskyUnitVec`: spherical-angle unit vector
  `(\cos \theta, e^{i\psi} \sin \theta)` in `EuclideanSpace ℂ (Fin 2)` and its quadratic form on
  `Matrix.offDiagTwo b c`.
- `Matrix.numericalRange_offDiagTwo_eq_iUnion`, `Matrix.numericalRange_offDiagTwo`,
  `Matrix.numericalRange_offDiagTwo_eq_ellipseSet`,
  `Matrix.frontier_numericalRange_offDiagTwo_eq_ellipseBoundary`,
  `Matrix.numericalRange_offDiagTwo_ofReal`: concentric Joukowsky-slice union, half-convex-hull,
  solid-ellipse, and boundary formulas for the numerical range of `Matrix.offDiagTwo b c`.
- `Matrix.numericalRange_fin_two_eq_ellipseSet`,
  `Matrix.frontier_numericalRange_fin_two_eq_ellipseBoundary`: the Elliptical Range Theorem and its
  topological boundary formula for an arbitrary $2 \times 2$ complex matrix `A`.
- `Matrix.exists_angles_joukowskyUnitVec_of_mem_numericalRange_offDiagTwo`,
  `Matrix.exists_unit_inner_eq_of_mem_numericalRange_fin_two`: constructive solution of the inverse
  numerical range problem on $2 \times 2$ anti-diagonal and general $2 \times 2$ complex matrices.
- `Matrix.numericalRange_offDiagTwo_eight_four`,
  `Matrix.frontier_numericalRange_offDiagTwo_eight_four`,
  `Matrix.one_add_I_mem_radial_frontier_offDiagTwo_eight_four`,
  `Matrix.inner_offDiagTwo_eight_four_eq_one_add_I`,
  `Matrix.exists_angles_offDiagTwo_eight_four_one_add_I`: explicit concentric-ellipse scaling and
  angle witnesses realizing `1 + I` in the numerical range of `Matrix.offDiagTwo 8 4`.

## Source correspondence

- `main.tex`:
  - Section 2.1 (`\label{2.1n}`, lines 279--365):
    - Theorem 2.1 (`\label{2ndproof}`, `\label{useforC}`, lines 283--324):
      `Matrix.numericalRange_offDiagTwo_ofReal`,
      `Matrix.numericalRange_fin_two_eq_ellipseSet`,
      `Matrix.frontier_numericalRange_fin_two_eq_ellipseBoundary`.
    - Anti-diagonal Joukowsky identities (`\label{Qanswer}`, lines 302--331):
      `Matrix.numericalRange_offDiagTwo_eq_iUnion`,
      `Matrix.numericalRange_offDiagTwo`,
      `Matrix.numericalRange_offDiagTwo_eq_ellipseSet`,
      `Matrix.frontier_numericalRange_offDiagTwo_eq_ellipseBoundary`.
    - Corollary 2.2 (lines 334--336):
      `Complex.image_weightedJoukowsky_eq_ellipseBoundary`,
      `Complex.image_weightedJoukowsky_eq_frontier_ellipseSet`.
    - Question 2.1 and $2 \times 2$ inverse numerical range solution (lines 340--348):
      `Matrix.joukowskyUnitVec`, `Matrix.norm_joukowskyUnitVec`,
      `Matrix.inner_offDiagTwo_joukowskyUnitVec`,
      `Matrix.exists_angles_joukowskyUnitVec_of_mem_numericalRange_offDiagTwo`,
      `Matrix.exists_unit_inner_eq_of_mem_numericalRange_fin_two`.
    - Example 2.1 (lines 351--363):
      `Matrix.numericalRange_offDiagTwo_eight_four`,
      `Matrix.frontier_numericalRange_offDiagTwo_eight_four`,
      `Matrix.one_add_I_mem_radial_frontier_offDiagTwo_eight_four`,
      `Matrix.inner_offDiagTwo_eight_four_eq_one_add_I`,
      `Matrix.exists_angles_offDiagTwo_eight_four_one_add_I`.
-/

public section

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius InnerProductSpace Pointwise ComplexConjugate

section ComplexDecls
open Complex

namespace Papers.arxiv_2504_05481

namespace Complex

/-! ### Unit-Circle Image of the Two-Parameter Joukowsky Transform -/

private lemma norm_exp_I_mul_avg_arg (b c : ℂ) :
    ‖Complex.exp (Complex.I * ((b.arg + c.arg) / 2))‖ = 1 := by
  have hexp : Complex.I * ((b.arg + c.arg) / 2 : ℂ) =
      Complex.I * (((b.arg + c.arg) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_I_mul_ofReal]

/-- For arbitrary complex parameters `b, c : ℂ`, the image of the unit circle under
`Complex.weightedJoukowsky b c` equals the centered ellipse boundary oriented along
`exp (I * ((b.arg + c.arg) / 2))` with semi-axes `‖b‖ + ‖c‖` and `|‖b‖ - ‖c‖|`. -/
theorem image_weightedJoukowsky_eq_ellipseBoundary (b c : ℂ) :
    (Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1 =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * ((b.arg + c.arg) / 2)))
        (‖b‖ + ‖c‖) |‖b‖ - ‖c‖| := by
  rw [image_weightedJoukowsky_sphere_one, ellipseBoundary_def]
  refine Set.image_congr fun s _ ↦ ?_
  rw [ellipseCurve_def, zero_add]

/-- For arbitrary complex parameters `b, c : ℂ`, the image of the unit circle under
`Complex.weightedJoukowsky b c` coincides with the topological frontier of the solid ellipse
`Complex.ellipseSet 0 (exp (I * ((b.arg + c.arg) / 2))) (‖b‖ + ‖c‖) |‖b‖ - ‖c‖|`. -/
theorem image_weightedJoukowsky_eq_frontier_ellipseSet (b c : ℂ) :
    (Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1 =
      frontier (Complex.ellipseSet 0 (Complex.exp (Complex.I * ((b.arg + c.arg) / 2)))
        (‖b‖ + ‖c‖) |‖b‖ - ‖c‖|) := by
  rw [image_weightedJoukowsky_eq_ellipseBoundary,
    frontier_ellipseSet (norm_exp_I_mul_avg_arg b c) (by positivity) (abs_nonneg _)]

end Complex

end Papers.arxiv_2504_05481

end ComplexDecls

section MatrixDecls
open Matrix

namespace Papers.arxiv_2504_05481

namespace Matrix

/-! ### Spherical-Angle Unit Vectors on `EuclideanSpace ℂ (Fin 2)` -/

section JoukowskyUnitVec

private lemma exists_exp_I_mul_eq_of_mem_sphere_one {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * ψ) = z := by
  have hmem : Complex.weightedJoukowsky 1 0 z ∈
      (Complex.weightedJoukowsky 1 0) '' Metric.sphere (0 : ℂ) 1 := mem_image_of_mem _ hz
  rw [Complex.image_weightedJoukowsky_sphere_one_eq_image_Icc] at hmem
  obtain ⟨ψ, hψ, hψ_eq⟩ := hmem
  refine ⟨ψ, hψ, ?_⟩
  simpa only [Complex.weightedJoukowsky_def, one_mul, zero_div, add_zero] using hψ_eq

/-- The unit vector `(cos θ, exp (I * ψ) * sin θ)` in `EuclideanSpace ℂ (Fin 2)` parametrizing the
unit sphere up to a global unimodular phase factor. -/
def joukowskyUnitVec (θ ψ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.cos θ : ℂ), Complex.exp (Complex.I * ψ) * (Real.sin θ : ℂ)]

/-- Definitional expansion of `Matrix.joukowskyUnitVec`. -/
theorem joukowskyUnitVec_def (θ ψ : ℝ) :
    joukowskyUnitVec θ ψ =
      !₂[(Real.cos θ : ℂ), Complex.exp (Complex.I * ψ) * (Real.sin θ : ℂ)] := by rfl

/-- First coordinate of `Matrix.joukowskyUnitVec`. -/
@[simp, grind =]
theorem joukowskyUnitVec_zero (θ ψ : ℝ) :
    joukowskyUnitVec θ ψ 0 = (Real.cos θ : ℂ) := by rfl

/-- Second coordinate of `Matrix.joukowskyUnitVec`. -/
@[simp, grind =]
theorem joukowskyUnitVec_one (θ ψ : ℝ) :
    joukowskyUnitVec θ ψ 1 = Complex.exp (Complex.I * ψ) * (Real.sin θ : ℂ) := by rfl

/-- Every `Matrix.joukowskyUnitVec θ ψ` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_joukowskyUnitVec (θ ψ : ℝ) :
    ‖joukowskyUnitVec θ ψ‖ = 1 := by
  have hsq : ‖joukowskyUnitVec θ ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, joukowskyUnitVec_zero, joukowskyUnitVec_one,
      norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (joukowskyUnitVec θ ψ)]

/-- Quadratic form of the anti-diagonal matrix `Matrix.offDiagTwo b c` on
`Matrix.joukowskyUnitVec θ ψ`, expressed via `Complex.weightedJoukowsky b c (exp (I * ψ))`. -/
theorem inner_offDiagTwo_joukowskyUnitVec (b c : ℂ) (θ ψ : ℝ) :
    ⟪joukowskyUnitVec θ ψ, (offDiagTwo b c).toEuclideanLin (joukowskyUnitVec θ ψ)⟫_ℂ =
      (Real.sin (2 * θ) / 2 : ℝ) * Complex.weightedJoukowsky b c (Complex.exp (Complex.I * ψ)) := by
  have hconj_exp : conj (Complex.exp (Complex.I * ψ)) = Complex.exp (-Complex.I * ψ) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    offDiagTwo_zero_zero, offDiagTwo_zero_one, offDiagTwo_one_zero, offDiagTwo_one_one,
    joukowskyUnitVec_zero, joukowskyUnitVec_one, RCLike.inner_apply, Complex.conj_ofReal,
    map_mul, hconj_exp, zero_mul, zero_add, add_zero]
  rw [Complex.weightedJoukowsky_exp_mul_I, Real.sin_two_mul]
  push_cast
  ring

private lemma exists_unit_smul_joukowskyUnitVec {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∃ ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), u • joukowskyUnitVec θ ψ = x := by
  have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  have hx0_nonneg : 0 ≤ ‖x 0‖ := norm_nonneg (x 0)
  have hx1_nonneg : 0 ≤ ‖x 1‖ := norm_nonneg (x 1)
  have hx0_le_one : ‖x 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖x 1‖]
  let θ : ℝ := Real.arccos ‖x 0‖
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨Real.arccos_nonneg _, by dsimp only [θ]; linarith [Real.arccos_le_pi ‖x 0‖, Real.pi_pos]⟩
  have hcos : Real.cos θ = ‖x 0‖ := Real.cos_arccos (by linarith) hx0_le_one
  have hsin : Real.sin θ = ‖x 1‖ := by
    rw [Real.sin_arccos, show 1 - ‖x 0‖ ^ 2 = ‖x 1‖ ^ 2 by linarith, Real.sqrt_sq hx1_nonneg]
  let u₀ : ℂ := if x 0 = 0 then 1 else x 0 / (‖x 0‖ : ℂ)
  let u₁ : ℂ := if x 1 = 0 then 1 else x 1 / (‖x 1‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    by_cases h0 : x 0 = 0 <;> simp [u₀, h0]
  have hu₁_norm : ‖u₁‖ = 1 := by
    by_cases h1 : x 1 = 0 <;> simp [u₁, h1]
  have hu₀_mul : u₀ * (‖x 0‖ : ℂ) = x 0 := by
    by_cases h0 : x 0 = 0
    · simp [u₀, h0]
    · have hne : (‖x 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      simp [u₀, h0, div_mul_cancel₀ _ hne]
  have hu₁_mul : u₁ * (‖x 1‖ : ℂ) = x 1 := by
    by_cases h1 : x 1 = 0
    · simp [u₁, h1]
    · have hne : (‖x 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1)
      simp [u₁, h1, div_mul_cancel₀ _ hne]
  have hz_sphere : conj u₀ * u₁ ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_mul, RCLike.norm_conj, hu₀_norm, hu₁_norm, mul_one]
  obtain ⟨ψ, hψ_mem, hψ_eq⟩ := exists_exp_I_mul_eq_of_mem_sphere_one hz_sphere
  have hu₀_conj : u₀ * conj u₀ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu₀_norm, one_pow, Complex.ofReal_one]
  refine ⟨u₀, hu₀_norm, θ, hθ_mem, ψ, hψ_mem, ?_⟩
  ext i
  fin_cases i
  · change (u₀ • joukowskyUnitVec θ ψ) 0 = x 0
    rw [PiLp.smul_apply, smul_eq_mul, joukowskyUnitVec_zero, hcos, hu₀_mul]
  · change (u₀ • joukowskyUnitVec θ ψ) 1 = x 1
    rw [PiLp.smul_apply, smul_eq_mul, joukowskyUnitVec_one, hψ_eq, hsin]
    calc u₀ * (conj u₀ * u₁ * (‖x 1‖ : ℂ))
        = (u₀ * conj u₀) * (u₁ * (‖x 1‖ : ℂ)) := by ring
      _ = x 1 := by rw [hu₀_conj, one_mul, hu₁_mul]

end JoukowskyUnitVec

/-! ### Anti-Diagonal $2 \times 2$ Numerical Range Identities -/

section OffDiagTwo

private lemma half_smul_ellipseSet_zero (u : ℂ) (a b : ℝ) :
    (1 / 2 : ℝ) • Complex.ellipseSet 0 u a b = Complex.ellipseSet 0 u (a / 2) (b / 2) := by
  ext z
  rw [Set.mem_smul_set, Complex.mem_ellipseSet_iff_exists_radial]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr, t, ht, rfl⟩ := Complex.mem_ellipseSet_iff_exists_radial.mp hy
    refine ⟨r, hr, t, ht, ?_⟩
    rw [Complex.real_smul]
    push_cast
    ring
  · rintro ⟨r, hr, t, ht, rfl⟩
    refine ⟨0 + (r : ℂ) * (u * ((a * Real.cos t : ℝ) + Complex.I * (b * Real.sin t : ℝ))),
      Complex.mem_ellipseSet_iff_exists_radial.mpr ⟨r, hr, t, ht, rfl⟩, ?_⟩
    rw [Complex.real_smul]
    push_cast
    ring

private lemma iUnion_sin_two_mul_smul_weightedJoukowsky (b c : ℂ) :
    (⋃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (Real.sin (2 * θ) / 2) • ((Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1)) =
      (1 / 2 : ℝ) • convexHull ℝ ((Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1) := by
  let u : ℂ := Complex.exp (Complex.I * ((b.arg + c.arg) / 2))
  let A₁ : ℝ := ‖b‖ + ‖c‖
  let B₁ : ℝ := |‖b‖ - ‖c‖|
  have hS : (Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1 =
      Complex.ellipseBoundary 0 u A₁ B₁ := Complex.image_weightedJoukowsky_eq_ellipseBoundary b c
  have hconv : convexHull ℝ ((Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1) =
      Complex.ellipseSet 0 u A₁ B₁ := by
    rw [hS, Complex.ellipseSet_def]
  rw [hconv]
  ext z
  simp only [mem_iUnion, exists_prop, Set.mem_smul_set]
  constructor
  · rintro ⟨θ, _, w, ⟨ζ, hζ, rfl⟩, rfl⟩
    have habs : |Real.sin (2 * θ)| ≤ 1 := Real.abs_sin_le_one (2 * θ)
    have hrad : ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ w' ∈ (Complex.weightedJoukowsky b c) ''
        Metric.sphere (0 : ℂ) 1,
          (Real.sin (2 * θ) / 2) • Complex.weightedJoukowsky b c ζ = (1 / 2 : ℝ) • (r • w') := by
      by_cases hs : 0 ≤ Real.sin (2 * θ)
      · refine ⟨Real.sin (2 * θ), ⟨hs, (abs_of_nonneg hs) ▸ habs⟩,
          Complex.weightedJoukowsky b c ζ, mem_image_of_mem _ hζ, ?_⟩
        simp only [Complex.real_smul]
        push_cast
        ring
      · push Not at hs
        have hneg_ζ : -ζ ∈ Metric.sphere (0 : ℂ) 1 := by
          simpa [Metric.mem_sphere, dist_zero_right] using hζ
        refine ⟨-Real.sin (2 * θ), ⟨by linarith, (abs_of_neg hs) ▸ habs⟩,
          Complex.weightedJoukowsky b c (-ζ), mem_image_of_mem _ hneg_ζ, ?_⟩
        simp only [Complex.weightedJoukowsky_neg, Complex.real_smul]
        push_cast
        ring
    obtain ⟨r, hr, w', hw', heq⟩ := hrad
    rw [hS, Complex.ellipseBoundary_def] at hw'
    obtain ⟨t, ht, rfl⟩ := hw'
    refine ⟨r • Complex.ellipseCurve 0 u A₁ B₁ t, ?_, heq.symm⟩
    rw [Complex.mem_ellipseSet_iff_exists_radial]
    refine ⟨r, hr, t, ht, ?_⟩
    rw [Complex.ellipseCurve_def, zero_add, zero_add, Complex.real_smul]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, ⟨hr0, hr1⟩, t, ht, rfl⟩ := Complex.mem_ellipseSet_iff_exists_radial.mp hy
    let θ : ℝ := Real.arcsin r / 2
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      dsimp only [θ]
      exact ⟨div_nonneg (Real.arcsin_nonneg.mpr hr0) zero_le_two,
        by linarith [Real.arcsin_le_pi_div_two r, Real.pi_pos]⟩
    have hsin : Real.sin (2 * θ) = r := by
      rw [show 2 * θ = Real.arcsin r by dsimp only [θ]; ring]
      exact Real.sin_arcsin (by linarith) hr1
    have hw_mem : Complex.ellipseCurve 0 u A₁ B₁ t ∈
        (Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1 := by
      rw [hS, Complex.ellipseBoundary_def]
      exact mem_image_of_mem _ ht
    refine ⟨θ, hθ_mem, Complex.ellipseCurve 0 u A₁ B₁ t, hw_mem, ?_⟩
    rw [hsin, Complex.ellipseCurve_def, zero_add, zero_add, Complex.real_smul, Complex.real_smul]
    push_cast
    ring

/-- The numerical range of `Matrix.offDiagTwo b c` equals the union over `θ ∈ [0, 2π]` of the
concentric scaled Joukowsky curves `(sin (2θ) / 2) • J_{b,c}(sphere 0 1)`. -/
theorem numericalRange_offDiagTwo_eq_iUnion (b c : ℂ) :
    (offDiagTwo b c).numericalRange =
      ⋃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (Real.sin (2 * θ) / 2) • ((Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1) := by
  ext p
  rw [mem_numericalRange_iff]
  simp only [mem_iUnion, exists_prop, Set.mem_smul_set]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, θ, hθ, ψ, hψ, rfl⟩ := exists_unit_smul_joukowskyUnitVec hx
    have hu_conj : conj u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
    have hinner : ⟪u • joukowskyUnitVec θ ψ,
        (offDiagTwo b c).toEuclideanLin (u • joukowskyUnitVec θ ψ)⟫_ℂ =
          ⟪joukowskyUnitVec θ ψ, (offDiagTwo b c).toEuclideanLin (joukowskyUnitVec θ ψ)⟫_ℂ := by
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hu_conj, one_mul]
    have hexp_sphere : Complex.exp (Complex.I * ψ) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact Complex.norm_exp_I_mul_ofReal ψ
    refine ⟨θ, hθ, Complex.weightedJoukowsky b c (Complex.exp (Complex.I * ψ)),
      mem_image_of_mem _ hexp_sphere, ?_⟩
    rw [hinner, inner_offDiagTwo_joukowskyUnitVec, Complex.real_smul]
  · rintro ⟨θ, _, _, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨ψ, _, rfl⟩ := exists_exp_I_mul_eq_of_mem_sphere_one hz
    refine ⟨joukowskyUnitVec θ ψ, norm_joukowskyUnitVec θ ψ, ?_⟩
    rw [inner_offDiagTwo_joukowskyUnitVec, Complex.real_smul]

/-- The numerical range of `Matrix.offDiagTwo b c` equals half the convex hull of the unit-circle
image of `Complex.weightedJoukowsky b c`. -/
theorem numericalRange_offDiagTwo (b c : ℂ) :
    (offDiagTwo b c).numericalRange =
      (1 / 2 : ℝ) • convexHull ℝ ((Complex.weightedJoukowsky b c) '' Metric.sphere (0 : ℂ) 1) := by
  rw [numericalRange_offDiagTwo_eq_iUnion, iUnion_sin_two_mul_smul_weightedJoukowsky]

/-- Explicit solid-ellipse formula for the numerical range of `Matrix.offDiagTwo b c` for arbitrary
`b, c : ℂ`: centered at `0`, oriented along `exp (I * ((b.arg + c.arg) / 2))`, with semi-axes
`(‖b‖ + ‖c‖) / 2` and `|‖b‖ - ‖c‖| / 2`. -/
theorem numericalRange_offDiagTwo_eq_ellipseSet (b c : ℂ) :
    (offDiagTwo b c).numericalRange =
      Complex.ellipseSet 0 (Complex.exp (Complex.I * ((b.arg + c.arg) / 2)))
        ((‖b‖ + ‖c‖) / 2) (|‖b‖ - ‖c‖| / 2) := by
  rw [numericalRange_offDiagTwo, Complex.image_weightedJoukowsky_eq_ellipseBoundary,
    ← Complex.ellipseSet_def, half_smul_ellipseSet_zero]

/-- Explicit boundary formula for the numerical range of `Matrix.offDiagTwo b c` for arbitrary
`b, c : ℂ`. -/
theorem frontier_numericalRange_offDiagTwo_eq_ellipseBoundary (b c : ℂ) :
    frontier (offDiagTwo b c).numericalRange =
      Complex.ellipseBoundary 0 (Complex.exp (Complex.I * ((b.arg + c.arg) / 2)))
        ((‖b‖ + ‖c‖) / 2) (|‖b‖ - ‖c‖| / 2) := by
  rw [numericalRange_offDiagTwo_eq_ellipseSet,
    Complex.frontier_ellipseSet (Complex.norm_exp_I_mul_avg_arg b c) (by positivity)
      (by positivity)]

/-- Axis-aligned specialization of `Matrix.numericalRange_offDiagTwo_eq_ellipseSet` for ordered
nonnegative real entries `0 ≤ c ≤ b`. -/
theorem numericalRange_offDiagTwo_ofReal {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) :
    (offDiagTwo (b : ℂ) (c : ℂ)).numericalRange =
      Complex.ellipseSet 0 1 ((b + c) / 2) ((b - c) / 2) := by
  have hb : 0 ≤ b := hc.trans hcb
  rw [numericalRange_offDiagTwo_eq_ellipseSet, Complex.arg_ofReal_of_nonneg hb,
    Complex.arg_ofReal_of_nonneg hc, Complex.norm_of_nonneg hb, Complex.norm_of_nonneg hc,
    abs_of_nonneg (sub_nonneg.mpr hcb)]
  simp

end OffDiagTwo

/-! ### The Elliptical Range Theorem via the Joukowsky Transform -/

section EllipticalRange

/-- **Elliptical Range Theorem**: for every $2 \times 2$ complex matrix `A`, `A.numericalRange` is
the solid planar ellipse centered at `A.trace / 2`, oriented along
`exp (-I * tracelessPhaseAngle A)`, with semi-axes
`√(‖phaseNormalizedTwo A‖ ^ 2 / 4 - (phaseNormalizedTwo A).det.re / 2)` and
`√(‖phaseNormalizedTwo A‖ ^ 2 / 4 + (phaseNormalizedTwo A).det.re / 2)`. -/
theorem numericalRange_fin_two_eq_ellipseSet (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.numericalRange =
      Complex.ellipseSet (A.trace / 2) (Complex.exp (-Complex.I * tracelessPhaseAngle A))
        √(‖phaseNormalizedTwo A‖ ^ 2 / 4 - (phaseNormalizedTwo A).det.re / 2)
        √(‖phaseNormalizedTwo A‖ ^ 2 / 4 + (phaseNormalizedTwo A).det.re / 2) := by
  obtain ⟨b, c, hc, hcb, horb, hsum, hdiff⟩ := phase_normalized_fin_two_spec A
  have hA₀ : (phaseNormalizedTwo A).numericalRange =
      Complex.ellipseSet 0 1
        √(‖phaseNormalizedTwo A‖ ^ 2 / 4 - (phaseNormalizedTwo A).det.re / 2)
        √(‖phaseNormalizedTwo A‖ ^ 2 / 4 + (phaseNormalizedTwo A).det.re / 2) := by
    rw [← numericalRange_eq_of_mem_unitaryOrbit horb, numericalRange_offDiagTwo_ofReal hc hcb,
      hsum, hdiff]
  conv_lhs => rw [eq_exp_neg_smul_phaseNormalizedTwo_add A]
  rw [numericalRange_smul_add_smul_one, hA₀]
  have hcomm : (fun z : ℂ ↦ Complex.exp (-Complex.I * tracelessPhaseAngle A) * z + A.trace / 2) =
      (fun z : ℂ ↦ A.trace / 2 + Complex.exp (-Complex.I * tracelessPhaseAngle A) * z) := by
    funext z
    exact add_comm _ _
  rw [hcomm, Complex.image_add_mul_ellipseSet]
  simp

/-- Topological boundary form of the Elliptical Range Theorem: for every $2 \times 2$ complex
matrix `A`, `frontier A.numericalRange` equals the parametrized ellipse boundary centered at
`A.trace / 2` with direction `exp (-I * tracelessPhaseAngle A)` and semi-axes
`√(‖phaseNormalizedTwo A‖ ^ 2 / 4 - (phaseNormalizedTwo A).det.re / 2)` and
`√(‖phaseNormalizedTwo A‖ ^ 2 / 4 + (phaseNormalizedTwo A).det.re / 2)`. -/
theorem frontier_numericalRange_fin_two_eq_ellipseBoundary (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frontier A.numericalRange =
      Complex.ellipseBoundary (A.trace / 2) (Complex.exp (-Complex.I * tracelessPhaseAngle A))
        √(‖phaseNormalizedTwo A‖ ^ 2 / 4 - (phaseNormalizedTwo A).det.re / 2)
        √(‖phaseNormalizedTwo A‖ ^ 2 / 4 + (phaseNormalizedTwo A).det.re / 2) := by
  have hu : ‖Complex.exp (-Complex.I * tracelessPhaseAngle A)‖ = 1 := by
    rw [show -Complex.I * (tracelessPhaseAngle A : ℂ) =
        Complex.I * ((-tracelessPhaseAngle A : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  rw [numericalRange_fin_two_eq_ellipseSet,
    Complex.frontier_ellipseSet hu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

end EllipticalRange

/-! ### Inverse Numerical Range Problem for $2 \times 2$ Matrices -/

section InverseNumericalRange

/-- Solution of the inverse numerical range problem for `Matrix.offDiagTwo b c`: every point
`p ∈ (offDiagTwo b c).numericalRange` is attained at `Matrix.joukowskyUnitVec θ ψ` for angles
`θ, ψ ∈ [0, 2π]`. -/
theorem exists_angles_joukowskyUnitVec_of_mem_numericalRange_offDiagTwo {b c p : ℂ}
    (hp : p ∈ (offDiagTwo b c).numericalRange) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ⟪joukowskyUnitVec θ ψ, (offDiagTwo b c).toEuclideanLin (joukowskyUnitVec θ ψ)⟫_ℂ = p := by
  rw [numericalRange_offDiagTwo_eq_iUnion] at hp
  simp only [mem_iUnion, exists_prop, Set.mem_smul_set] at hp
  obtain ⟨θ, hθ, _, ⟨z, hz, rfl⟩, rfl⟩ := hp
  obtain ⟨ψ, hψ, rfl⟩ := exists_exp_I_mul_eq_of_mem_sphere_one hz
  refine ⟨θ, hθ, ψ, hψ, ?_⟩
  rw [inner_offDiagTwo_joukowskyUnitVec, Complex.real_smul]

/-- Solution of the inverse numerical range problem for an arbitrary $2 \times 2$ complex matrix `A`
via unitary reduction of `phaseNormalizedTwo A` to `Matrix.offDiagTwo`: for every
`p ∈ A.numericalRange`, there exist a unitary matrix `U ∈ unitaryGroup (Fin 2) ℂ` reducing
`phaseNormalizedTwo A` to `offDiagTwo b c` (`0 ≤ c ≤ b`) and angles `θ, ψ ∈ [0, 2π]` such that the
unit vector `U.toEuclideanLin (joukowskyUnitVec θ ψ)` realizes `p`. -/
theorem exists_unit_inner_eq_of_mem_numericalRange_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} {p : ℂ}
    (hp : p ∈ A.numericalRange) :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∃ ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (∃ b c : ℝ, 0 ≤ c ∧ c ≤ b ∧
          Uᴴ * phaseNormalizedTwo A * U = offDiagTwo (b : ℂ) (c : ℂ)) ∧
        ‖U.toEuclideanLin (joukowskyUnitVec θ ψ)‖ = 1 ∧
        ⟪U.toEuclideanLin (joukowskyUnitVec θ ψ),
          A.toEuclideanLin (U.toEuclideanLin (joukowskyUnitVec θ ψ))⟫_ℂ = p := by
  obtain ⟨b, c, hc, hcb, horb, _, _⟩ := phase_normalized_fin_two_spec A
  obtain ⟨U, hU, hU_eq⟩ := mem_unitaryOrbit_iff.mp horb
  let α : ℂ := Complex.exp (Complex.I * tracelessPhaseAngle A)
  let p₀ : ℂ := α * (p - A.trace / 2)
  have hA₀_eq : phaseNormalizedTwo A =
      α • A + (-α * (A.trace / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [phaseNormalizedTwo_def A, smul_sub, sub_eq_add_neg, smul_smul, neg_mul, ← neg_smul]
  have hp₀_A₀ : p₀ ∈ (phaseNormalizedTwo A).numericalRange := by
    rw [hA₀_eq, numericalRange_smul_add_smul_one]
    refine ⟨p, hp, ?_⟩
    dsimp only [p₀]
    ring
  have hp₀_off : p₀ ∈ (offDiagTwo (b : ℂ) (c : ℂ)).numericalRange := by
    rwa [← hU_eq, numericalRange_conjTranspose_mul_mul_unitary hU]
  obtain ⟨θ, hθ, ψ, hψ, hinner_off⟩ :=
    exists_angles_joukowskyUnitVec_of_mem_numericalRange_offDiagTwo hp₀_off
  let v : EuclideanSpace ℂ (Fin 2) := joukowskyUnitVec θ ψ
  have hUv_norm : ‖U.toEuclideanLin v‖ = 1 := by
    have hiso : U.toEuclideanLin v = UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩ v := by
      rw [UnitaryGroup.toLinearIsometryEquiv_apply, toLpLin_apply]
    rw [hiso, LinearIsometryEquiv.norm_map]
    exact norm_joukowskyUnitVec θ ψ
  refine ⟨U, hU, θ, hθ, ψ, hψ, ⟨b, c, hc, hcb, hU_eq⟩, hUv_norm, ?_⟩
  have hUv_A₀ :
      ⟪U.toEuclideanLin v, (phaseNormalizedTwo A).toEuclideanLin (U.toEuclideanLin v)⟫_ℂ =
        p₀ := by
    rw [U.inner_toEuclideanLin_toEuclideanLin (phaseNormalizedTwo A) v, hU_eq]
    exact hinner_off
  have hUv_self : ⟪U.toEuclideanLin v, U.toEuclideanLin v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hUv_norm, RCLike.ofReal_one, one_pow]
  conv_lhs => rw [eq_exp_neg_smul_phaseNormalizedTwo_add A]
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, inner_smul_right]
  have hid : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin (U.toEuclideanLin v) =
      U.toEuclideanLin v := by simp
  rw [hid, hUv_A₀, hUv_self, mul_one]
  dsimp only [p₀, α]
  rw [← mul_assoc, ← Complex.exp_add,
    show -Complex.I * (tracelessPhaseAngle A : ℂ) + Complex.I * (tracelessPhaseAngle A : ℂ) = 0 by
      ring,
    Complex.exp_zero, one_mul, sub_add_cancel]

end InverseNumericalRange

/-! ### Concrete Benchmark: `Matrix.offDiagTwo 8 4` at `1 + I` -/

section ExampleEightFour

/-- The numerical range of `Matrix.offDiagTwo 8 4` is the centered axis-aligned solid ellipse with
semi-axes `6` and `2`. -/
theorem numericalRange_offDiagTwo_eight_four :
    (offDiagTwo 8 4).numericalRange = Complex.ellipseSet 0 1 6 2 := by
  have h := numericalRange_offDiagTwo_ofReal (b := 8) (c := 4) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The boundary of the numerical range of `Matrix.offDiagTwo 8 4` is the centered axis-aligned
ellipse boundary with semi-axes `6` and `2`. -/
theorem frontier_numericalRange_offDiagTwo_eight_four :
    frontier (offDiagTwo 8 4).numericalRange = Complex.ellipseBoundary 0 1 6 2 := by
  rw [numericalRange_offDiagTwo_eight_four,
    Complex.frontier_ellipseSet norm_one (by norm_num) (by norm_num)]

/-- The interior point `1 + I` lies on the concentric scaled boundary
`(√10 / 6) • frontier (offDiagTwo 8 4).numericalRange`. -/
theorem one_add_I_mem_radial_frontier_offDiagTwo_eight_four :
    (1 + Complex.I : ℂ) ∈ (√10 / 6 : ℝ) • frontier (offDiagTwo 8 4).numericalRange := by
  rw [frontier_numericalRange_offDiagTwo_eight_four, Set.mem_smul_set]
  have hs10_pos : (0 : ℝ) < √10 := by positivity
  have hs10_sq : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  let w : ℂ := ((6 / √10 : ℝ) : ℂ) + Complex.I * ((6 / √10 : ℝ) : ℂ)
  refine ⟨w, ?_, ?_⟩
  · rw [Complex.mem_ellipseBoundary_zero_one_iff (by norm_num) (by norm_num)]
    have hre : w.re = 6 / √10 := by simp [w]
    have him : w.im = 6 / √10 := by simp [w]
    rw [hre, him]
    field_simp [hs10_pos.ne']
    nlinarith [hs10_sq]
  · rw [Complex.real_smul]
    dsimp only [w]
    have hcancel : ((√10 / 6 : ℝ) : ℂ) * ((6 / √10 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp [hs10_pos.ne']
    linear_combination (1 + Complex.I) * hcancel

/-- Whenever `sin (2θ) = √10 / 6` and `exp (I * ψ) = (1 + 3 * I) / √10`, the unit vector
`Matrix.joukowskyUnitVec θ ψ` has norm `1` and maps under the quadratic form of
`Matrix.offDiagTwo 8 4` to `1 + I`. -/
theorem inner_offDiagTwo_eight_four_eq_one_add_I {θ ψ : ℝ}
    (hθ : Real.sin (2 * θ) = √10 / 6)
    (hψ : Complex.exp (Complex.I * ψ) = (1 + 3 * Complex.I) / √10) :
    ‖joukowskyUnitVec θ ψ‖ = 1 ∧
      ⟪joukowskyUnitVec θ ψ,
        (offDiagTwo 8 4).toEuclideanLin (joukowskyUnitVec θ ψ)⟫_ℂ = 1 + Complex.I := by
  refine ⟨norm_joukowskyUnitVec θ ψ, ?_⟩
  rw [inner_offDiagTwo_joukowskyUnitVec, hθ, hψ, Complex.weightedJoukowsky_def]
  set s : ℂ := ((√10 : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs_sq : s ^ 2 = 10 := by
    dsimp only [s]
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hI_sq : Complex.I ^ 2 = -1 := Complex.I_sq
  have h13_mul : (1 + 3 * Complex.I) * (1 - 3 * Complex.I) = 10 := by
    linear_combination -9 * hI_sq
  have h13_ne : 1 + 3 * Complex.I ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at h13_mul
    norm_num at h13_mul
  push_cast
  field_simp [hs_ne, h13_ne]
  linear_combination (4 * s) * hs_sq + (36 * s) * hI_sq

/-- Explicit joint angle witness in `[0, 2π] × [0, 2π]` satisfying `sin (2θ) = √10 / 6`,
`exp (I * ψ) = (1 + 3 * I) / √10`, and
`⟪joukowskyUnitVec θ ψ, (offDiagTwo 8 4).toEuclideanLin (joukowskyUnitVec θ ψ)⟫_ℂ = 1 + I`. -/
theorem exists_angles_offDiagTwo_eight_four_one_add_I :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Real.sin (2 * θ) = √10 / 6 ∧
      Complex.exp (Complex.I * ψ) = (1 + 3 * Complex.I) / √10 ∧
      ⟪joukowskyUnitVec θ ψ,
        (offDiagTwo 8 4).toEuclideanLin (joukowskyUnitVec θ ψ)⟫_ℂ = 1 + Complex.I := by
  have hr_nonneg : 0 ≤ √10 / 6 := by positivity
  have hr_le_one : √10 / 6 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  let θ : ℝ := Real.arcsin (√10 / 6) / 2
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp only [θ]
    exact ⟨div_nonneg (Real.arcsin_nonneg.mpr hr_nonneg) zero_le_two,
      by linarith [Real.arcsin_le_pi_div_two (√10 / 6), Real.pi_pos]⟩
  have hθ : Real.sin (2 * θ) = √10 / 6 := by
    rw [show 2 * θ = Real.arcsin (√10 / 6) by dsimp only [θ]; ring]
    exact Real.sin_arcsin (by linarith) hr_le_one
  have hz_sphere : (1 + 3 * Complex.I) / √10 ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have hnorm_num : ‖(1 + 3 * Complex.I : ℂ)‖ = √10 := by
      have hsq : ‖(1 + 3 * Complex.I : ℂ)‖ ^ 2 = 10 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
          mul_zero, Complex.im_ofNat, Complex.I_im, sub_zero, add_zero, Complex.add_im,
          Complex.one_im, Complex.mul_im, mul_one, zero_add]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg (1 + 3 * Complex.I : ℂ)), hsq]
    rw [hnorm_num, div_self (by positivity)]
  obtain ⟨ψ, hψ_mem, hψ⟩ := exists_exp_I_mul_eq_of_mem_sphere_one hz_sphere
  exact ⟨θ, hθ_mem, ψ, hψ_mem, hθ, hψ, (inner_offDiagTwo_eight_four_eq_one_add_I hθ hψ).2⟩

end ExampleEightFour

end Matrix

end Papers.arxiv_2504_05481

end MatrixDecls
