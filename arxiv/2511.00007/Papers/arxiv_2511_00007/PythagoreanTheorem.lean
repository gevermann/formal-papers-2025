module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Alfonso Arcos Álvarez, Emilio
   González Abril, María-Jesús Vázquez-Gallo, "Pythagorean conics and homothetic triangles",
   arXiv:2511.00007 (v1), https://arxiv.org/abs/2511.00007v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00007.PolarConicArcs
public import Papers.arxiv_2511_00007.PythagoreanCenter

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalised Pythagorean Theorem for Symmetric Conic Arc Lengths

Formalization under standard Lean axioms of the non-focal-axis elliptic arc-length parameterization
and proportionality, the generalised Pythagorean theorem `c₁² = c₂² + c₃²` for symmetric conic arcs
on right triangles, source-errata counterexamples, and concrete `(3, 4, 5)` witnesses.

## Main declarations

* **Non-focal ellipse arc length**: `nonfocalHalfAngle`, `nonfocalHalfAngle_def`,
  `nonfocalEllipseCurve`, `nonfocalEllipseCurve_def`, `nonfocalEllipseScaleFactor`,
  `nonfocalEllipseScaleFactor_def`, `nonfocalEllipseArcLength`, `nonfocalEllipseArcLength_def`,
  `nonfocalEllipseCurve_zero`, `nonfocalEllipseCurve_pi`, `nonfocalEllipseCurve_pi_div_two`,
  `nonfocalEllipseCurve_mem`, `nonfocalEllipseArcLength_eq_mul`, `nonfocalEllipseScaleFactor_pos`.
* **Generalised Pythagorean theorems**: `pythagorean_conic_theorem`,
  `pythagorean_nonfocal_ellipse_theorem`.
* **Source discrepancies & `(3, 4, 5)` witnesses**: `errata_polar_integrand_sqrt_omission`,
  `errata_hyperbola_j_sign`, `witness_pythagorean_conic_theorem_345`,
  `witness_pythagorean_nonfocal_ellipse_theorem_345`.

## Source correspondence

* `Pythagorean_conics_MJVG.tex` (`arXiv:2511.00007v1`, Sec. 2):
  Theorem 2.1 (`\label{teorema}`, generalised Pythagorean theorem `pythagorean_conic_theorem` and
  `pythagorean_nonfocal_ellipse_theorem`, Fig. 8).

## Formalization Notes

* `arXiv:2511.00007v1`, Section 2, proof of Theorem 2.1 (lines 277–281): the polar arc-length
  integrand `√([r(θ)]² + [r'(θ)]²)` is written without the square root as
  `d * e * (1 ± 2 * e * cos θ + e ^ 2) / (1 ∓ e * cos θ) ^ 4`; counterexample in
  `errata_polar_integrand_sqrt_omission`.
* `arXiv:2511.00007v1`, Section 2, proof of Theorem 2.1 (line 289): the hyperbolic semi-transverse
  scale factor `j(x)` is written as `x / (8 * (1 - e ^ 2)) - 1 / (2 * x)` with `1 - e ^ 2` in
  place of `e ^ 2 - 1`; counterexample in `errata_hyperbola_j_sign`.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory Set
open scoped Real InnerProductSpace

namespace Papers.arxiv_2511_00007

/-! ### Non-Focal-Axis Elliptic Arc Length and Proportionality -/

section NonfocalEllipseArcLength

/-- Eccentric-anomaly half-angle `φ₀` of the non-focal-axis symmetric ellipse. -/
noncomputable def nonfocalHalfAngle (e k : ℝ) : ℝ :=
  Real.arcsin ((k ^ 2 * (1 - e ^ 2) - 4) / (k ^ 2 * (1 - e ^ 2) + 4))

/-- Definitional unfolding of `nonfocalHalfAngle`. -/
theorem nonfocalHalfAngle_def (e k : ℝ) :
    nonfocalHalfAngle e k =
      Real.arcsin ((k ^ 2 * (1 - e ^ 2) - 4) / (k ^ 2 * (1 - e ^ 2) + 4)) := rfl

/-- Eccentric-anomaly parameterization over `[0, π]` (`0 ↦ B`, `π ↦ A`) of the non-focal-axis
symmetric ellipse on chord `[A, B]` (`0 < e < 1`, `f > 0`). -/
noncomputable def nonfocalEllipseCurve (A B n : EuclideanSpace ℝ (Fin 2)) (e f θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  nonfocalEllipseCenter A B n e f + (dist A B * nonfocalEllipseMajorAxis 1 e (dist A B / f) *
      Real.cos (nonfocalHalfAngle e (dist A B / f) +
        (1 - 2 * nonfocalHalfAngle e (dist A B / f) / π) * θ)) • chordUnitDir A B +
    (dist A B * nonfocalEllipseMinorAxis 1 e (dist A B / f) *
      Real.sin (nonfocalHalfAngle e (dist A B / f) +
        (1 - 2 * nonfocalHalfAngle e (dist A B / f) / π) * θ)) • n

/-- Definitional unfolding of `nonfocalEllipseCurve`. -/
theorem nonfocalEllipseCurve_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f θ : ℝ) :
    nonfocalEllipseCurve A B n e f θ = nonfocalEllipseCenter A B n e f +
      (dist A B * nonfocalEllipseMajorAxis 1 e (dist A B / f) *
        Real.cos (nonfocalHalfAngle e (dist A B / f) +
          (1 - 2 * nonfocalHalfAngle e (dist A B / f) / π) * θ)) • chordUnitDir A B +
      (dist A B * nonfocalEllipseMinorAxis 1 e (dist A B / f) *
        Real.sin (nonfocalHalfAngle e (dist A B / f) +
          (1 - 2 * nonfocalHalfAngle e (dist A B / f) / π) * θ)) • n := rfl

private noncomputable def nonfocalEllipseUnitCurve (e k θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (nonfocalEllipseMajorAxis 1 e k *
      Real.cos (nonfocalHalfAngle e k + (1 - 2 * nonfocalHalfAngle e k / π) * θ)) •
    EuclideanSpace.basisFun (Fin 2) ℝ 0 +
  (nonfocalEllipseMinorAxis 1 e k *
      Real.sin (nonfocalHalfAngle e k + (1 - 2 * nonfocalHalfAngle e k / π) * θ)) •
    EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- Dimensionless proportionality factor `g_nf(e, k)` relating the non-focal-axis elliptic arc
length `c` to chord length `l` via `c = l * g_nf(e, k)` for `0 < e < 1` and `k = l / f`. -/
noncomputable def nonfocalEllipseScaleFactor (e k : ℝ) : ℝ :=
  (1 - 2 * nonfocalHalfAngle e k / π) * ∫ θ in (0 : ℝ)..π, Real.sqrt
    (nonfocalEllipseMajorAxis 1 e k ^ 2 *
        Real.sin (nonfocalHalfAngle e k + (1 - 2 * nonfocalHalfAngle e k / π) * θ) ^ 2 +
      nonfocalEllipseMinorAxis 1 e k ^ 2 *
        Real.cos (nonfocalHalfAngle e k + (1 - 2 * nonfocalHalfAngle e k / π) * θ) ^ 2)

/-- Definitional unfolding of `nonfocalEllipseScaleFactor`. -/
theorem nonfocalEllipseScaleFactor_def (e k : ℝ) :
    nonfocalEllipseScaleFactor e k =
      (1 - 2 * nonfocalHalfAngle e k / π) * ∫ θ in (0 : ℝ)..π, Real.sqrt
        (nonfocalEllipseMajorAxis 1 e k ^ 2 *
            Real.sin (nonfocalHalfAngle e k + (1 - 2 * nonfocalHalfAngle e k / π) * θ) ^ 2 +
          nonfocalEllipseMinorAxis 1 e k ^ 2 *
            Real.cos (nonfocalHalfAngle e k + (1 - 2 * nonfocalHalfAngle e k / π) * θ) ^ 2) := rfl

/-- Euclidean arc length of the non-focal-axis symmetric ellipse arc on chord `[A, B]` over
`[0, π]`. -/
noncomputable def nonfocalEllipseArcLength (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) : ℝ :=
  curveArcLength (nonfocalEllipseCurve A B n e f) 0 π

/-- Definitional unfolding of `nonfocalEllipseArcLength`. -/
theorem nonfocalEllipseArcLength_def (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    nonfocalEllipseArcLength A B n e f = curveArcLength (nonfocalEllipseCurve A B n e f) 0 π := rfl

private lemma nonfocalEllipse_angle_props {e k : ℝ} (he0 : 0 < e) (he1 : e < 1) (hk : 0 < k) :
    0 < nonfocalEllipseMinorAxis 1 e k ∧ 0 < nonfocalEllipseMajorAxis 1 e k ∧
      0 < 1 - 2 * nonfocalHalfAngle e k / π ∧
      nonfocalEllipseMajorAxis 1 e k * Real.cos (nonfocalHalfAngle e k) = 1 / 2 ∧
      nonfocalEllipseMinorAxis 1 e k * Real.sin (nonfocalHalfAngle e k) =
        nonfocalEllipseMinorAxis 1 e k - 1 / k := by
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  have hden : k ^ 2 * (1 - e ^ 2) + 4 ≠ 0 := by positivity
  have harg1 : -1 < (k ^ 2 * (1 - e ^ 2) - 4) / (k ^ 2 * (1 - e ^ 2) + 4) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith [show 0 < k ^ 2 * (1 - e ^ 2) by positivity])
  have harg2 : (k ^ 2 * (1 - e ^ 2) - 4) / (k ^ 2 * (1 - e ^ 2) + 4) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have homega : 0 < 1 - 2 * nonfocalHalfAngle e k / π := by
    have hlt : nonfocalHalfAngle e k < π / 2 := by
      rw [nonfocalHalfAngle_def]; exact Real.arcsin_lt_pi_div_two.mpr harg2
    have : 2 * nonfocalHalfAngle e k / π < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
    linarith
  have hcos : Real.cos (nonfocalHalfAngle e k) =
      4 * k * Real.sqrt (1 - e ^ 2) / (k ^ 2 * (1 - e ^ 2) + 4) := by
    rw [nonfocalHalfAngle_def, Real.cos_arcsin,
      ← Real.sqrt_sq (by positivity : 0 ≤ 4 * k * Real.sqrt (1 - e ^ 2) / _)]
    congr 1; field_simp [hden]; rw [Real.sq_sqrt h1e.le]; ring
  refine ⟨by rw [nonfocalEllipseMinorAxis_def]; positivity,
    by rw [nonfocalEllipseMajorAxis_def, nonfocalEllipseMinorAxis_def]; positivity, homega, ?_, ?_⟩
  · rw [nonfocalEllipseMajorAxis_def, nonfocalEllipseMinorAxis_def, hcos]
    field_simp [hk.ne', (Real.sqrt_pos.mpr h1e).ne', hden]; ring
  · rw [nonfocalEllipseMinorAxis_def, nonfocalHalfAngle_def, Real.sin_arcsin harg1.le harg2.le]
    field_simp [hk.ne', hden]; ring

private lemma dist_mul_nonfocalMinor_sub (l e f : ℝ) (hl : l ≠ 0) (hf : f ≠ 0) :
    l * (nonfocalEllipseMinorAxis 1 e (l / f) - 1 / (l / f)) =
      nonfocalEllipseMinorAxis l e (l / f) - f := by
  rw [nonfocalEllipseMinorAxis_def, nonfocalEllipseMinorAxis_def]; field_simp [hl, hf]

/-- Right endpoint `nonfocalEllipseCurve A B n e f 0 = B` (`0 < e < 1`, `f > 0`). -/
theorem nonfocalEllipseCurve_zero {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    {e f : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f) :
    nonfocalEllipseCurve A B n e f 0 = B := by
  have hl : 0 < dist A B := dist_pos.mpr hAB
  obtain ⟨_, _, _, ha_cos, hb_sin⟩ := nonfocalEllipse_angle_props he0 he1 (div_pos hl hf)
  rw [nonfocalEllipseCurve_def, mul_zero, add_zero, mul_assoc, ha_cos, mul_assoc, hb_sin,
    dist_mul_nonfocalMinor_sub _ e f hl.ne' hf.ne', nonfocalEllipseCenter_def, sagittaPoint_def]
  conv_rhs => rw [right_eq_chordMidpoint_add hAB]
  module

/-- Left endpoint `nonfocalEllipseCurve A B n e f π = A` (`0 < e < 1`, `f > 0`). -/
theorem nonfocalEllipseCurve_pi {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    {e f : ℝ} (he0 : 0 < e) (he1 : e < 1) (hf : 0 < f) :
    nonfocalEllipseCurve A B n e f π = A := by
  have hl : 0 < dist A B := dist_pos.mpr hAB
  obtain ⟨_, _, _, ha_cos, hb_sin⟩ := nonfocalEllipse_angle_props he0 he1 (div_pos hl hf)
  rw [nonfocalEllipseCurve_def,
    show nonfocalHalfAngle e (dist A B / f) + (1 - 2 * nonfocalHalfAngle e (dist A B / f) / π) * π =
      π - nonfocalHalfAngle e (dist A B / f) by field_simp [Real.pi_ne_zero]; ring,
    Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, mul_assoc, ha_cos, mul_assoc, hb_sin,
    dist_mul_nonfocalMinor_sub _ e f hl.ne' hf.ne', nonfocalEllipseCenter_def, sagittaPoint_def]
  conv_rhs => rw [left_eq_chordMidpoint_sub hAB]
  module

/-- Midpoint sagitta incidence `nonfocalEllipseCurve A B n e f (π / 2) = sagittaPoint A B n f`. -/
theorem nonfocalEllipseCurve_pi_div_two (A B n : EuclideanSpace ℝ (Fin 2)) (e f : ℝ) :
    nonfocalEllipseCurve A B n e f (π / 2) = sagittaPoint A B n f := by
  rw [nonfocalEllipseCurve_def,
    show nonfocalHalfAngle e (dist A B / f) +
        (1 - 2 * nonfocalHalfAngle e (dist A B / f) / π) * (π / 2) = π / 2 by
      field_simp [Real.pi_ne_zero]; ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_smul, add_zero, mul_one,
    show dist A B * nonfocalEllipseMinorAxis 1 e (dist A B / f) =
        nonfocalEllipseMinorAxis (dist A B) e (dist A B / f) by
      rw [nonfocalEllipseMinorAxis_def, nonfocalEllipseMinorAxis_def]; ring,
    nonfocalEllipseCenter_def, sub_add_cancel]

/-- Every point on `nonfocalEllipseCurve A B n e f` lies on the non-focal-axis symmetric
ellipse (`0 < e < 1`, `f > 0`). -/
theorem nonfocalEllipseCurve_mem {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hf : 0 < f) (θ : ℝ) :
    nonfocalEllipseCurve A B n e f θ ∈ focusDirectrixConic
      (nonfocalEllipseFocus A B n e f) (nonfocalEllipseDirectrix A B n e f) e := by
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hu : ‖chordUnitDir A B‖ = 1 := norm_chordUnitDir hAB
  have hun : ⟪n, chordUnitDir A B⟫_ℝ = 0 := inner_chordUnitDir_eq_zero horth
  have h1e : 0 < 1 - e ^ 2 := by nlinarith
  set k := dist A B / f; set b₁ := nonfocalEllipseMinorAxis 1 e k
  set a₁ := nonfocalEllipseMajorAxis 1 e k; set b := nonfocalEllipseMinorAxis (dist A B) e k
  have hb_pos : 0 < b := by dsimp only [b]; rw [nonfocalEllipseMinorAxis_def]; positivity
  have hb₁_pos : 0 < b₁ := by dsimp only [b₁]; rw [nonfocalEllipseMinorAxis_def]; positivity
  have hb_eq : b = dist A B * b₁ := by
    dsimp only [b, b₁]; rw [nonfocalEllipseMinorAxis_def, nonfocalEllipseMinorAxis_def]; ring
  rw [nonfocalEllipseFocus_def, nonfocalEllipseDirectrix_def, nonfocalEllipseMajorAxis_def]
  change nonfocalEllipseCurve A B n e f θ ∈ focusDirectrixConic
    (nonfocalEllipseCenter A B n e f + (e * (b / Real.sqrt (1 - e ^ 2))) • chordUnitDir A B)
    (perpLine (nonfocalEllipseCenter A B n e f +
      ((b / Real.sqrt (1 - e ^ 2)) / e) • chordUnitDir A B) (chordUnitDir A B)) e
  rw [mem_focusDirectrixConic_iff_ellipse hu (div_pos hb_pos (Real.sqrt_pos.mpr h1e)) he0 he1,
    div_pow, Real.sq_sqrt h1e.le, nonfocalEllipseCurve_def]
  set φ := nonfocalHalfAngle e k + (1 - 2 * nonfocalHalfAngle e k / π) * θ
  set x := dist A B * a₁ * Real.cos φ; set y := dist A B * b₁ * Real.sin φ
  set v := x • chordUnitDir A B + y • n
  have hiu : ⟪v, chordUnitDir A B⟫_ℝ = x := by
    dsimp only [v]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hun, mul_zero, add_zero]
  have horth_v : ⟪x • chordUnitDir A B, y • n⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, hun, mul_zero, mul_zero]
  have hrot : ⟪v, rot90 (chordUnitDir A B)⟫_ℝ ^ 2 = y ^ 2 := by
    have h := norm_sq_eq_inner_sq_add_inner_rot90_sq hu v
    rw [show ‖v‖ ^ 2 = x ^ 2 + y ^ 2 by
      dsimp only [v]; rw [norm_add_sq_real, horth_v, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, hu, hn, mul_one, mul_one, sq_abs, sq_abs]; ring, hiu] at h
    linarith
  have ha₁_sq : a₁ ^ 2 * (1 - e ^ 2) = b₁ ^ 2 := by
    change nonfocalEllipseMajorAxis 1 e k ^ 2 * (1 - e ^ 2) = nonfocalEllipseMinorAxis 1 e k ^ 2
    rw [nonfocalEllipseMajorAxis_def, div_pow, Real.sq_sqrt h1e.le]; field_simp [h1e.ne']
  rw [show (nonfocalEllipseCenter A B n e f + x • chordUnitDir A B + y • n) -
      nonfocalEllipseCenter A B n e f = v by dsimp only [v]; abel, hiu, hrot, hb_eq]
  dsimp only [x, y]
  rw [show (dist A B * a₁ * Real.cos φ) ^ 2 / ((dist A B * b₁) ^ 2 / (1 - e ^ 2)) +
      (dist A B * b₁ * Real.sin φ) ^ 2 / ((dist A B * b₁) ^ 2 / (1 - e ^ 2) * (1 - e ^ 2)) =
      (a₁ ^ 2 * (1 - e ^ 2)) / b₁ ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2 by
      field_simp [hl.ne', hb₁_pos.ne', h1e.ne'],
    ha₁_sq, div_self (pow_ne_zero 2 hb₁_pos.ne'), one_mul, Real.cos_sq_add_sin_sq]

private noncomputable def frameIso (u n : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (hn : ‖n‖ = 1) (hun : ⟪u, n⟫_ℝ = 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun x ↦ x 0 • u + x 1 • n
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun x ↦ by
        change ‖x 0 • u + x 1 • n‖ = ‖x‖
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have horth : ⟪x 0 • u, x 1 • n⟫_ℝ = 0 := by
          rw [real_inner_smul_left, real_inner_smul_right, hun, mul_zero, mul_zero]
        rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu, hn, mul_one, mul_one, sq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp; ring } rfl

private lemma frameIso_apply_basis (u n : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (hn : ‖n‖ = 1) (hun : ⟪u, n⟫_ℝ = 0) (x y : ℝ) :
    frameIso u n hu hn hun
        (x • EuclideanSpace.basisFun (Fin 2) ℝ 0 + y • EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      x • u + y • n := by
  change (x • EuclideanSpace.basisFun (Fin 2) ℝ 0 + y • EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 • u +
    (x • EuclideanSpace.basisFun (Fin 2) ℝ 0 + y • EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 • n =
      x • u + y • n
  simp

private lemma curveArcLength_nonfocalEllipseUnitCurve {e k : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hk : 0 < k) :
    curveArcLength (nonfocalEllipseUnitCurve e k) 0 π = nonfocalEllipseScaleFactor e k := by
  obtain ⟨_, _, homega, _, _⟩ := nonfocalEllipse_angle_props he0 he1 hk
  set b := nonfocalEllipseMinorAxis 1 e k; set a := nonfocalEllipseMajorAxis 1 e k
  set phi0 := nonfocalHalfAngle e k; set ω := 1 - 2 * phi0 / π
  set e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0; set e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hderiv : ∀ θ : ℝ, ‖deriv (nonfocalEllipseUnitCurve e k) θ‖ = ω * Real.sqrt
      (a ^ 2 * Real.sin (phi0 + ω * θ) ^ 2 + b ^ 2 * Real.cos (phi0 + ω * θ) ^ 2) := by
    intro θ
    have hphi : HasDerivAt (fun t : ℝ ↦ phi0 + ω * t) ω θ := by
      simpa using ((hasDerivAt_id θ).const_mul ω).const_add phi0
    have hx := ((Real.hasDerivAt_cos (phi0 + ω * θ)).comp θ hphi).const_mul a
    have hy := ((Real.hasDerivAt_sin (phi0 + ω * θ)).comp θ hphi).const_mul b
    have hcurve : HasDerivAt (nonfocalEllipseUnitCurve e k)
        ((a * (-Real.sin (phi0 + ω * θ) * ω)) • e₀ + (b * (Real.cos (phi0 + ω * θ) * ω)) • e₁) θ :=
      (hx.smul_const e₀).add (hy.smul_const e₁)
    rw [hcurve.deriv]
    set S := a ^ 2 * Real.sin (phi0 + ω * θ) ^ 2 + b ^ 2 * Real.cos (phi0 + ω * θ) ^ 2
    have hS : 0 ≤ S := by positivity
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have horth : ⟪(a * (-Real.sin (phi0 + ω * θ) * ω)) • e₀,
        (b * (Real.cos (phi0 + ω * θ) * ω)) • e₁⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right,
        (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero (by decide), mul_zero, mul_zero]
    rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0,
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1,
      mul_one, mul_one, sq_abs, sq_abs, mul_pow ω (√S) 2, Real.sq_sqrt hS]
    dsimp only [S]; ring
  rw [curveArcLength_def, nonfocalEllipseScaleFactor_def,
    intervalIntegral.integral_congr fun θ _ ↦ hderiv θ, intervalIntegral.integral_const_mul]

/-- Exact chord-length proportionality `c = l * g_nf(e, l / f)` for the non-focal-axis
symmetric ellipse (`0 < e < 1`, `f > 0`). -/
theorem nonfocalEllipseArcLength_eq_mul {A B n : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hn : ‖n‖ = 1) (horth : ⟪n, B - A⟫_ℝ = 0) {e f : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hf : 0 < f) :
    nonfocalEllipseArcLength A B n e f =
      dist A B * nonfocalEllipseScaleFactor e (dist A B / f) := by
  have hl : 0 < dist A B := dist_pos.mpr hAB
  have hu : ‖chordUnitDir A B‖ = 1 := norm_chordUnitDir hAB
  have hun : ⟪chordUnitDir A B, n⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_chordUnitDir_eq_zero horth
  set R := frameIso (chordUnitDir A B) n hu hn hun
  have hcurve : nonfocalEllipseCurve A B n e f = fun θ ↦ nonfocalEllipseCenter A B n e f +
      R (dist A B • nonfocalEllipseUnitCurve e (dist A B / f) θ) := by
    funext θ
    rw [nonfocalEllipseCurve_def, nonfocalEllipseUnitCurve, smul_add, smul_smul, smul_smul,
      frameIso_apply_basis, mul_assoc, mul_assoc, add_assoc]
  rw [nonfocalEllipseArcLength_def, hcurve, curveArcLength_const_add_linearIsometry,
    curveArcLength_smul hl.le, curveArcLength_nonfocalEllipseUnitCurve he0 he1 (div_pos hl hf)]

/-- Strict positivity of `nonfocalEllipseScaleFactor e k` for `0 < e < 1` and `0 < k`. -/
theorem nonfocalEllipseScaleFactor_pos {e k : ℝ} (he0 : 0 < e) (he1 : e < 1) (hk : 0 < k) :
    0 < nonfocalEllipseScaleFactor e k := by
  obtain ⟨hb, ha, homega, _, _⟩ := nonfocalEllipse_angle_props he0 he1 hk
  rw [nonfocalEllipseScaleFactor_def]
  set b := nonfocalEllipseMinorAxis 1 e k; set a := nonfocalEllipseMajorAxis 1 e k
  set phi0 := nonfocalHalfAngle e k; set ω := 1 - 2 * phi0 / π
  refine mul_pos homega (intervalIntegral.integral_pos Real.pi_pos
    (Continuous.continuousOn (by fun_prop)) (fun θ _ ↦ Real.sqrt_nonneg _)
    ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, Real.sqrt_pos.mpr ?_⟩)
  rcases le_or_gt (1 / 2 : ℝ) (Real.sin (phi0 + ω * 0) ^ 2) with h1 | h1
  · have : 0 < a ^ 2 * Real.sin (phi0 + ω * 0) ^ 2 := by positivity
    linarith [mul_nonneg (sq_nonneg b) (sq_nonneg (Real.cos (phi0 + ω * 0)))]
  · have : 1 / 2 < Real.cos (phi0 + ω * 0) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (phi0 + ω * 0)]
    have : 0 < b ^ 2 * Real.cos (phi0 + ω * 0) ^ 2 := by positivity
    linarith [mul_nonneg (sq_nonneg a) (sq_nonneg (Real.sin (phi0 + ω * 0)))]

end NonfocalEllipseArcLength

/-! ### Generalised Pythagorean Theorems for Conic Arc Lengths -/

section PythagoreanConicTheorems

private lemma rightTriangle_scale_pythagorean (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    (arc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    {g f₁ f₂ f₃ : ℝ}
    (hscale : ∀ {A B n : EuclideanSpace ℝ (Fin 2)}, A ≠ B → ‖n‖ = 1 → ⟪n, B - A⟫_ℝ = 0 →
      ∀ (f : ℝ), 0 < f → dist A B / f = sideLength1 T / f₁ → arc A B n f = dist A B * g)
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃)
    (hk₁₂ : sideLength1 T / f₁ = sideLength2 T / f₂)
    (hk₂₃ : sideLength2 T / f₂ = sideLength3 T / f₃) :
    arc (T.points 1) (T.points 2) (outwardNormal1 T) f₁ = sideLength1 T * g ∧
      arc (T.points 2) (T.points 0) (outwardNormal2 T) f₂ = sideLength2 T * g ∧
      arc (T.points 0) (T.points 1) (outwardNormal3 T) f₃ = sideLength3 T * g ∧
      arc (T.points 1) (T.points 2) (outwardNormal1 T) f₁ ^ 2 =
        arc (T.points 2) (T.points 0) (outwardNormal2 T) f₂ ^ 2 +
          arc (T.points 0) (T.points 1) (outwardNormal3 T) f₃ ^ 2 := by
  have hc1 := hscale (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (norm_outwardNormal1 T hright) (inner_outwardNormal1_hypotenuse T hright) f₁ hf₁ rfl
  have hc2 := hscale (T.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0))
    (norm_outwardNormal2 T) (inner_outwardNormal2_leg2 T hright) f₂ hf₂ hk₁₂.symm
  have hc3 := hscale (T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (norm_outwardNormal3 T) (inner_outwardNormal3_leg3 T hright) f₃ hf₃ (hk₁₂.trans hk₂₃).symm
  simp only [← sideLength1_def T, ← sideLength2_def T, ← sideLength3_def T] at hc1 hc2 hc3
  refine ⟨hc1, hc2, hc3, ?_⟩
  rw [hc1, hc2, hc3]
  linear_combination g ^ 2 * pythagorean_rightTriangle T hright

/-- Generalised Pythagorean theorem for symmetric conic arcs: for a right triangle `T` with right
angle at vertex `0`, fixed eccentricity `e ≥ 0`, and equal chord-to-sagitta ratio `k = lᵢ / fᵢ`
satisfying the hyperbolic constructibility bound when `e > 1`, the conic arc lengths `c₁, c₂, c₃`
satisfy `c₁ ^ 2 = c₂ ^ 2 + c₃ ^ 2`. -/
theorem pythagorean_conic_theorem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {e f₁ f₂ f₃ : ℝ} (he : 0 ≤ e) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃)
    (hk₁₂ : sideLength1 T / f₁ = sideLength2 T / f₂)
    (hk₂₃ : sideLength2 T / f₂ = sideLength3 T / f₃)
    (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < sideLength1 T / f₁) :
    chordConicArcLength (T.points 1) (T.points 2) (outwardNormal1 T) e f₁ ^ 2 =
      chordConicArcLength (T.points 2) (T.points 0) (outwardNormal2 T) e f₂ ^ 2 +
        chordConicArcLength (T.points 0) (T.points 1) (outwardNormal3 T) e f₃ ^ 2 :=
  (rightTriangle_scale_pythagorean T hright (fun A B n f ↦ chordConicArcLength A B n e f)
    (fun hAB hn horth f hf hk ↦ by
      rw [chordConicArcLength_eq_mul hAB hn horth he hf (fun he1 ↦ hk ▸ hbound he1), hk])
    hf₁ hf₂ hf₃ hk₁₂ hk₂₃).2.2.2

/-- Generalised Pythagorean theorem for non-focal-axis symmetric elliptic arcs: for all `0 < e < 1`
and all `f₁, f₂, f₃ > 0` with equal chord-to-sagitta ratio `lᵢ / fᵢ` (without any lower bound on
the ratio), the non-focal elliptic arc lengths satisfy `c₁ ^ 2 = c₂ ^ 2 + c₃ ^ 2`. -/
theorem pythagorean_nonfocal_ellipse_theorem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hright : angle (T.points 1) (T.points 0) (T.points 2) = π / 2)
    {e f₁ f₂ f₃ : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃)
    (hk₁₂ : sideLength1 T / f₁ = sideLength2 T / f₂)
    (hk₂₃ : sideLength2 T / f₂ = sideLength3 T / f₃) :
    nonfocalEllipseArcLength (T.points 1) (T.points 2) (outwardNormal1 T) e f₁ ^ 2 =
      nonfocalEllipseArcLength (T.points 2) (T.points 0) (outwardNormal2 T) e f₂ ^ 2 +
        nonfocalEllipseArcLength (T.points 0) (T.points 1) (outwardNormal3 T) e f₃ ^ 2 :=
  (rightTriangle_scale_pythagorean T hright (fun A B n f ↦ nonfocalEllipseArcLength A B n e f)
    (fun hAB hn horth f hf hk ↦ by
      rw [nonfocalEllipseArcLength_eq_mul hAB hn horth he0 he1 hf, hk])
    hf₁ hf₂ hf₃ hk₁₂ hk₂₃).2.2.2

end PythagoreanConicTheorems

/-! ### Source-Errata Counterexamples and Concrete `(3, 4, 5)` Witnesses -/

section ErrataAndWitnesses

/-- Counterexample showing that omitting the square root from the polar arc-length integrand
`√([r(θ)]² + [r'(θ)]²)` produces incorrect integrands at `d = 1`, `e = 1 / 2`, `θ = 0`: the
true velocity norm is `1 / 3`, whereas the un-rooted expressions evaluate to `18`, `2 / 81`, and
`2 / 9`. -/
theorem errata_polar_integrand_sqrt_omission :
    let d : ℝ := 1; let e : ℝ := 1 / 2; let θ : ℝ := 0
    ‖deriv (polarConicCurve 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) d e) θ‖ = 1 / 3 ∧
    d * e * (1 + 2 * e * Real.cos θ + e ^ 2) / (1 - e * Real.cos θ) ^ 4 = 18 ∧
    d * e * (1 + 2 * e * Real.cos θ + e ^ 2) / (1 - e * Real.cos θ) ^ 4 ≠ 1 / 3 ∧
    d * e * (1 - 2 * e * Real.cos θ + e ^ 2) / (1 + e * Real.cos θ) ^ 4 = 2 / 81 ∧
    d * e * (1 - 2 * e * Real.cos θ + e ^ 2) / (1 + e * Real.cos θ) ^ 4 ≠ 1 / 3 ∧
    d * e * (1 + 2 * e * Real.cos θ + e ^ 2) / (1 + e * Real.cos θ) ^ 4 = 2 / 9 ∧
    d * e * (1 + 2 * e * Real.cos θ + e ^ 2) / (1 + e * Real.cos θ) ^ 4 ≠ 1 / 3 := by
  intro d e θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_deriv_polarConicCurve_eq ((EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0)
      ((EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1)
      ((EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_zero (by decide))
      zero_le_one (by norm_num) (by simp [e, θ]; norm_num)]
    simp only [e, θ, Real.cos_zero]
    rw [show (1 : ℝ) + 2 * (1 / 2) * 1 + (1 / 2) ^ 2 = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  all_goals · simp only [e, θ, Real.cos_zero]; norm_num

/-- Counterexample showing that the hyperbolic semi-transverse scale factor `j(x)` cannot have
`1 - e ^ 2` in its denominator: for `e = 2` and `k = 5`, `2 * √(e ^ 2 - 1) < k`, the true
semi-transverse axis factor `hyperbolaTransAxis 1 e k` is `13 / 120 > 0`, whereas
`k / (8 * (1 - e ^ 2)) - 1 / (2 * k)` equals `-(37 / 120) < 0`. -/
theorem errata_hyperbola_j_sign :
    let e : ℝ := 2; let k : ℝ := 5
    2 * Real.sqrt (e ^ 2 - 1) < k ∧ hyperbolaTransAxis 1 e k = 13 / 120 ∧
      0 < hyperbolaTransAxis 1 e k ∧ k / (8 * (1 - e ^ 2)) - 1 / (2 * k) = -(37 / 120) ∧
      k / (8 * (1 - e ^ 2)) - 1 / (2 * k) < 0 := by
  intro e k
  refine ⟨(sq_lt_sq₀ (by positivity) (by norm_num [k])).mp ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by norm_num [e])]; norm_num [e, k]
  all_goals · simp only [hyperbolaTransAxis_def, e, k]; norm_num

private lemma rightTriangle345_scale_witness
    (arc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (f₁ f₂ f₃ g : ℝ) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hf₃ : 0 < f₃)
    (hk12 : 5 / f₁ = 4 / f₂) (hk23 : 4 / f₂ = 3 / f₃) (hg : 0 < g)
    (hscale : ∀ {A B n : EuclideanSpace ℝ (Fin 2)}, A ≠ B → ‖n‖ = 1 → ⟪n, B - A⟫_ℝ = 0 →
      ∀ (f : ℝ), 0 < f → dist A B / f = 5 / f₁ → arc A B n f = dist A B * g) :
    let T := rightTriangle345; let c₁ := arc (T.points 1) (T.points 2) (outwardNormal1 T) f₁
    let c₂ := arc (T.points 2) (T.points 0) (outwardNormal2 T) f₂
    let c₃ := arc (T.points 0) (T.points 1) (outwardNormal3 T) f₃
    c₁ ^ 2 = c₂ ^ 2 + c₃ ^ 2 ∧ 0 < c₃ ∧ c₃ < c₂ ∧ c₂ < c₁ := by
  set T := rightTriangle345
  obtain ⟨hc1, hc2, hc3, hpyth⟩ := rightTriangle_scale_pythagorean T rightTriangle345_rightAngle
    arc (fun hAB hn horth f hf hk ↦
      hscale hAB hn horth f hf (by rw [← sideLength1_rightTriangle345]; exact hk)) hf₁ hf₂ hf₃
    (by rw [sideLength1_rightTriangle345, sideLength2_rightTriangle345]; exact hk12)
    (by rw [sideLength2_rightTriangle345, sideLength3_rightTriangle345]; exact hk23)
  dsimp only [T] at hc1 hc2 hc3
  rw [sideLength1_rightTriangle345] at hc1; rw [sideLength2_rightTriangle345] at hc2
  rw [sideLength3_rightTriangle345] at hc3
  exact ⟨hpyth, by linarith, by linarith, by linarith⟩

/-- Concrete non-vacuity witness for `pythagorean_conic_theorem` on `rightTriangle345`
(`l₁ = 5, l₂ = 4, l₃ = 3`) with `f₁ = 1, f₂ = 4 / 5, f₃ = 3 / 5` (`k = 5`), verifying all
hypotheses and strict ordering `0 < c₃ < c₂ < c₁` across circular (`e = 0`), elliptic
(`e = 1 / 2`), parabolic (`e = 1`), and hyperbolic (`e = 2`) cases. -/
theorem witness_pythagorean_conic_theorem_345 :
    let T := rightTriangle345; let f₁ : ℝ := 1; let f₂ : ℝ := 4 / 5; let f₃ : ℝ := 3 / 5
    ∀ e ∈ ({0, 1 / 2, 1, 2} : Set ℝ),
      let c₁ := chordConicArcLength (T.points 1) (T.points 2) (outwardNormal1 T) e f₁
      let c₂ := chordConicArcLength (T.points 2) (T.points 0) (outwardNormal2 T) e f₂
      let c₃ := chordConicArcLength (T.points 0) (T.points 1) (outwardNormal3 T) e f₃
      c₁ ^ 2 = c₂ ^ 2 + c₃ ^ 2 ∧ 0 < c₃ ∧ c₃ < c₂ ∧ c₂ < c₁ := by
  intro T f₁ f₂ f₃ e he_mem c₁ c₂ c₃
  have hcore : ∀ (he : 0 ≤ e) (hbound : 1 < e → 2 * Real.sqrt (e ^ 2 - 1) < 5),
      c₁ ^ 2 = c₂ ^ 2 + c₃ ^ 2 ∧ 0 < c₃ ∧ c₃ < c₂ ∧ c₂ < c₁ := by
    intro he hbound
    refine rightTriangle345_scale_witness (fun A B n f ↦ chordConicArcLength A B n e f)
      f₁ f₂ f₃ (conicArcScaleFactor e 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [f₁, f₂]) (by norm_num [f₂, f₃])
      (conicArcScaleFactor_pos he (by norm_num) hbound) fun hAB hn horth f hf hk ↦ ?_
    rw [chordConicArcLength_eq_mul hAB hn horth he hf
      (fun he1 ↦ hk ▸ by norm_num [f₁]; exact hbound he1), hk,
      show (5 : ℝ) / f₁ = 5 by norm_num [f₁]]
  rcases he_mem with rfl | rfl | rfl | rfl
  · exact hcore le_rfl (fun h ↦ by linarith)
  · exact hcore (by norm_num) (fun h ↦ by linarith)
  · exact hcore zero_le_one (fun h ↦ by linarith)
  · refine hcore (by norm_num) (fun _ ↦ (sq_lt_sq₀ (by positivity) (by norm_num)).mp ?_)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Concrete non-vacuity witness for `pythagorean_nonfocal_ellipse_theorem` on
`rightTriangle345` with `e = 1 / 2` and `f₁ = 2, f₂ = 8 / 5, f₃ = 6 / 5` (`k = 5 / 2`), where
both `c₁² = c₂² + c₃²` and `0 < c₃ < c₂ < c₁` hold. -/
theorem witness_pythagorean_nonfocal_ellipse_theorem_345 :
    let T := rightTriangle345; let e : ℝ := 1 / 2
    let f₁ : ℝ := 2; let f₂ : ℝ := 8 / 5; let f₃ : ℝ := 6 / 5
    let c₁ := nonfocalEllipseArcLength (T.points 1) (T.points 2) (outwardNormal1 T) e f₁
    let c₂ := nonfocalEllipseArcLength (T.points 2) (T.points 0) (outwardNormal2 T) e f₂
    let c₃ := nonfocalEllipseArcLength (T.points 0) (T.points 1) (outwardNormal3 T) e f₃
    c₁ ^ 2 = c₂ ^ 2 + c₃ ^ 2 ∧ 0 < c₃ ∧ c₃ < c₂ ∧ c₂ < c₁ := by
  intro T e f₁ f₂ f₃
  exact rightTriangle345_scale_witness (fun A B n f ↦ nonfocalEllipseArcLength A B n e f)
    f₁ f₂ f₃ (nonfocalEllipseScaleFactor e (5 / 2))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [f₁, f₂]) (by norm_num [f₂, f₃])
    (nonfocalEllipseScaleFactor_pos (by norm_num [e]) (by norm_num [e]) (by norm_num))
    (fun hAB hn horth f hf hk ↦ by
      rw [nonfocalEllipseArcLength_eq_mul hAB hn horth (by norm_num [e]) (by norm_num [e]) hf, hk])

end ErrataAndWitnesses

end Papers.arxiv_2511_00007
