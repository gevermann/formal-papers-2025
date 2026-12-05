module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew D Irving, Ebrahim L Patel, "A
   Kinematic and Geometric Analysis of Trochoidal Waves", arXiv:2512.05353 (v1),
   https://arxiv.org/abs/2512.05353v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2512_05353.Basic

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Trochoidal Wave Crossings, Self-Intersection Nodes, and Cardinal Sine Analysis (Section 6)

This module formalizes the self-intersection (node) theory for trochoidal waves from Section 6
(`Gerstnerarx.tex:10787-11636`) and the node columns of Table 2 (`\label{table:props}`,
`Gerstnerarx.tex:13937-13985`) of Irving and Patel (`arXiv:2512.05353v1`), proved under standard
Lean axioms on `EuclideanSpace ℝ (Fin 2)` using `Real.sinc` and `InnerProductGeometry`.

## Main declarations

- `trochoidCurve_peak_symmetry_x`, `trochoidCurve_peak_symmetry_z`, `trochoidCurve_eq_neg_iff`,
  `trochoidFromOrbit_eq_trochoidCurve_of_peak`, `trochoidFromOrbit_peak_symmetry`: vertical line
  of symmetry through a peak and exact symmetric crossing equation.
- `nodeCond_iff_sinc`, `trochoidCurve_eq_neg_iff_sinc`, `sinc_lt_one_of_ne_zero`,
  `no_self_intersection_symm_of_le_one`, `trochoidCurve_injective_of_le_one`: cardinal sine
  node equation and global injectivity when `r * G ≤ 1`.
- `existsUnique_sinc_eq_Ioo`, `existsUnique_node_Ioo`, `sinc_nonpos_of_mem_Icc_pi_two_pi`,
  `sinc_ne_inv_of_two_pi_le_of_le_two_pi`, `sinc_ne_inv_of_pi_le_of_le_two_pi`,
  `existsUnique_node_pos_of_le_two_pi`, `node_multiplicity_counterexample_five_pi_div_two`,
  `node_multiplicity_counterexample_witness`: existence and uniqueness of the primary node on
  `(0, π / ω)` for `r * G > 1`, global positive uniqueness for `1 < r * G ≤ 2 * π`, and the
  secondary symmetry-line crossing at `r * G = 5 * π / 2` with a zero-hypothesis concrete witness.
- `curveTangent_trochoidCurve_node_vertical`, `node_transverse_tangents_and_nonzero_curvature`:
  regularity, opposite nonzero vertical components of unit tangents, strictly positive Frenet
  curvature, and nonzero tangent derivative at every primary node.
- `nodeGeneral_iff`, `trochoidCurve_node_coords`, `trochoidCurve_node_at_zero_height`,
  `node_altitude_neg_iff`, `node_altitude_neg_iff_of_pos`, `node_table_row_1`,
  `node_table_row_2`, `node_table_row_3`, `node_table_row_4`, `table_node_rows_nonvacuous`:
  general node parameterization, node coordinates,
  negative-altitude criterion, and all four rows of Table 1 together with
  their joint non-vacuity witness.

## Source correspondence

- `Gerstnerarx.tex:11030-11182`: `trochoidCurve_peak_symmetry_x`,
  `trochoidCurve_peak_symmetry_z`, `trochoidCurve_eq_neg_iff`,
  `trochoidFromOrbit_eq_trochoidCurve_of_peak`, `trochoidFromOrbit_peak_symmetry`.
- `\label{nodecond}` & Remark (`Gerstnerarx.tex:11340-11400`): `nodeCond_iff_sinc`,
  `trochoidCurve_eq_neg_iff_sinc`, `sinc_lt_one_of_ne_zero`,
  `no_self_intersection_symm_of_le_one`, `trochoidCurve_injective_of_le_one`.
- `Gerstnerarx.tex:11201-11363` & Table 2 (`\label{table:props}`, `Gerstnerarx.tex:13937-13985`):
  `existsUnique_sinc_eq_Ioo`, `existsUnique_node_Ioo`, `sinc_nonpos_of_mem_Icc_pi_two_pi`,
  `sinc_ne_inv_of_two_pi_le_of_le_two_pi`, `sinc_ne_inv_of_pi_le_of_le_two_pi`,
  `existsUnique_node_pos_of_le_two_pi`, `node_multiplicity_counterexample_five_pi_div_two`,
  `node_multiplicity_counterexample_witness`, `curveTangent_trochoidCurve_node_vertical`,
  `node_transverse_tangents_and_nonzero_curvature`.
- `\label{nodegeneral}`, `\label{table:node}`
  (`Gerstnerarx.tex:11401-11636`): `nodeGeneral_iff`, `trochoidCurve_node_coords`,
  `trochoidCurve_node_at_zero_height`, `node_altitude_neg_iff`,
  `node_altitude_neg_iff_of_pos`, `node_table_row_1`, `node_table_row_2`,
  `node_table_row_3`, `node_table_row_4`, `table_node_rows_nonvacuous`.

## Formalization notes

- `Gerstnerarx.tex:11244-11363`: the prose asserts that no positive parameter other than the single
  node solves `χ(f) = χ(-f)`. This holds unconditionally on `(0, π / ω)` for every `r * G > 1` and
  globally on `(0, ∞)` whenever `1 < r * G ≤ 2 * π`, but fails when `r * G = 5 * π / 2` (see
  `node_multiplicity_counterexample_five_pi_div_two` and
  `node_multiplicity_counterexample_witness`), where `f₂ = 5 * π / (2 * ω)` also gives a
  symmetry-line crossing alongside the primary node in `(0, π / ω)`.
-/

public section

namespace Papers.arxiv_2512_05353

open Real InnerProductGeometry

/-! ### Private Helpers for Second Derivatives and Planar Normal Acceleration -/

private lemma hasDerivAt_phase_mul (ω t : ℝ) :
    HasDerivAt (fun s ↦ ω * s) ω t :=
  ((hasDerivAt_id t).const_mul ω).congr_deriv (by ring)

private lemma hasDerivAt_deriv_trochoidCurve (r G ω b t : ℝ) :
    HasDerivAt (deriv (trochoidCurve r G ω b))
      !₂[r * ω ^ 2 * Real.sin (ω * t), -r * ω ^ 2 * Real.cos (ω * t)] t := by
  have heq : deriv (trochoidCurve r G ω b) =
      fun s ↦ !₂[ω * (1 / G - r * Real.cos (ω * s)), -r * ω * Real.sin (ω * s)] :=
    funext (deriv_trochoidCurve r G ω b)
  rw [heq]
  have hωt := hasDerivAt_phase_mul ω t
  have hx : HasDerivAt (fun s ↦ ω * (1 / G - r * Real.cos (ω * s)))
      (r * ω ^ 2 * Real.sin (ω * t)) t := by
    have hc := ((Real.hasDerivAt_cos (ω * t)).comp t hωt).const_mul r
    exact ((hc.const_sub (1 / G)).const_mul ω).congr_deriv (by ring)
  have hz : HasDerivAt (fun s ↦ -r * ω * Real.sin (ω * s))
      (-r * ω ^ 2 * Real.cos (ω * t)) t :=
    (((Real.hasDerivAt_sin (ω * t)).comp t hωt).const_mul (-r * ω)).congr_deriv (by ring)
  have hvec : (fun s ↦ (!₂[ω * (1 / G - r * Real.cos (ω * s)),
      -r * ω * Real.sin (ω * s)] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ (ω * (1 / G - r * Real.cos (ω * s))) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (-r * ω * Real.sin (ω * s)) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext s i; fin_cases i <;> simp
  rw [hvec]
  exact ((hx.smul_const _).add (hz.smul_const _)).congr_deriv (by ext i; fin_cases i <;> simp)

private lemma deriv_deriv_trochoidCurve (r G ω b t : ℝ) :
    deriv (deriv (trochoidCurve r G ω b)) t =
      !₂[r * ω ^ 2 * Real.sin (ω * t), -r * ω ^ 2 * Real.cos (ω * t)] :=
  (hasDerivAt_deriv_trochoidCurve r G ω b t).deriv

private lemma inner_vec2 (u v : EuclideanSpace ℝ (Fin 2)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma curveNormalAccel_trochoidCurve_ne_zero {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : 1 < r * G) (hω : ω ≠ 0) (t : ℝ) :
    curveNormalAccel (trochoidCurve r G ω b) t ≠ 0 := by
  let γ := trochoidCurve r G ω b
  let w : EuclideanSpace ℝ (Fin 2) := !₂[-(deriv γ t 1), deriv γ t 0]
  have hvw : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (deriv γ t) w = 0 := by
    rw [real_inner_comm, inner_vec2]; simp [w]; ring
  have hwa : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (deriv (deriv γ) t) w =
      r * ω ^ 3 * (r - Real.cos (ω * t) / G) := by
    rw [inner_vec2]
    dsimp only [w, γ]
    rw [deriv_trochoidCurve, deriv_deriv_trochoidCurve]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsc := Real.sin_sq_add_cos_sq (ω * t)
    calc (r * ω ^ 2 * Real.sin (ω * t)) * -(-r * ω * Real.sin (ω * t)) +
          (-r * ω ^ 2 * Real.cos (ω * t)) * (ω * (1 / G - r * Real.cos (ω * t)))
        = r ^ 2 * ω ^ 3 * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) -
            r * ω ^ 3 * Real.cos (ω * t) / G := by ring
      _ = r * ω ^ 3 * (r - Real.cos (ω * t) / G) := by rw [hsc]; ring
  have hnorm : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (curveNormalAccel γ t) w =
      r * ω ^ 3 * (r - Real.cos (ω * t) / G) := by
    rw [curveNormalAccel_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hvw, mul_zero, mul_zero, sub_zero, hwa]
  have hdiff : 0 < r - Real.cos (ω * t) / G :=
    sub_pos.mpr ((div_lt_iff₀ hG).mpr ((Real.cos_le_one _).trans_lt hrG))
  have hne : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (curveNormalAccel γ t) w ≠ 0 := by
    rw [hnorm]
    exact mul_ne_zero (mul_ne_zero hr.ne' (pow_ne_zero 3 hω)) hdiff.ne'
  intro hzero
  rw [hzero, inner_zero_left] at hne
  exact hne rfl

/-! ### Peak Vertical Symmetry -/

/-- Horizontal anti-symmetry of `trochoidCurve` about `x = b` (`Gerstnerarx.tex:11149-11178`):
`χ(f) - b = -(χ(-f) - b)`. -/
theorem trochoidCurve_peak_symmetry_x (r G ω b f : ℝ) :
    trochoidCurve r G ω b f 0 - b = -(trochoidCurve r G ω b (-f) 0 - b) := by
  simp only [trochoidCurve_apply_zero, mul_neg, Real.sin_neg]; ring

/-- Vertical symmetry of `trochoidCurve` about `t = 0` (`Gerstnerarx.tex:11140-11145`):
`z(f) = z(-f)`. -/
theorem trochoidCurve_peak_symmetry_z (r G ω b f : ℝ) :
    trochoidCurve r G ω b f 1 = trochoidCurve r G ω b (-f) 1 := by
  simp only [trochoidCurve_apply_one, mul_neg, Real.cos_neg]

/-- Exact characterization of symmetric self-intersection of `trochoidCurve` at `±f`:
`γ(f) = γ(-f) ↔ (ω / G) * f = r * sin (ω * f)`. -/
theorem trochoidCurve_eq_neg_iff (r G ω b f : ℝ) :
    trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) ↔
      (ω / G) * f = r * Real.sin (ω * f) := by
  constructor
  · intro h
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [trochoidCurve_apply_zero, mul_neg, Real.sin_neg] at hx
    linarith
  · intro h
    have hx : trochoidCurve r G ω b f 0 = trochoidCurve r G ω b (-f) 0 := by
      simp only [trochoidCurve_apply_zero, mul_neg, Real.sin_neg]; linarith
    ext i
    fin_cases i
    · simpa using hx
    · simp

/-- For any integer period `G * b = π / 2 + 2 * π * q`, the orbit-shifted trajectory
`trochoidFromOrbit` coincides identically with `trochoidCurve`. -/
theorem trochoidFromOrbit_eq_trochoidCurve_of_peak {r G ω b : ℝ} {q : ℤ}
    (hb : G * b = Real.pi / 2 + 2 * Real.pi * (q : ℤ)) (t : ℝ) :
    trochoidFromOrbit r G ω b t = trochoidCurve r G ω b t := by
  have hper : ω * t + G * b = (ω * t + Real.pi / 2) + (q : ℤ) * (2 * Real.pi) := by
    rw [hb]; ring
  have hcos : Real.cos (ω * t + G * b) = -Real.sin (ω * t) := by
    rw [hper, Real.cos_add_int_mul_two_pi, Real.cos_add_pi_div_two]
  have hsin : Real.sin (ω * t + G * b) = Real.cos (ω * t) := by
    rw [hper, Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two]
  ext i
  fin_cases i <;> simp [hcos, hsin]

/-- Vertical line of symmetry for `trochoidFromOrbit` whenever the particle starts at any peak
`G * b = π / 2 + 2 * π * q` (`Gerstnerarx.tex:11073-11178`). -/
theorem trochoidFromOrbit_peak_symmetry {r G ω b f : ℝ} {q : ℤ}
    (hb : G * b = Real.pi / 2 + 2 * Real.pi * (q : ℤ)) :
    trochoidFromOrbit r G ω b f 0 - b = -(trochoidFromOrbit r G ω b (-f) 0 - b) ∧
      trochoidFromOrbit r G ω b f 1 = trochoidFromOrbit r G ω b (-f) 1 := by
  rw [trochoidFromOrbit_eq_trochoidCurve_of_peak hb f,
    trochoidFromOrbit_eq_trochoidCurve_of_peak hb (-f)]
  exact ⟨trochoidCurve_peak_symmetry_x r G ω b f, trochoidCurve_peak_symmetry_z r G ω b f⟩

/-! ### Cardinal Sine Node Condition and Injectivity for `r * G ≤ 1` -/

/-- Equivalence between the node crossing equation `(ω / G) * f = r * sin (ω * f)` and the
cardinal sine condition `sinc (ω * f) = 1 / (r * G)` (`\label{nodecond}`,
`Gerstnerarx.tex:11340-11360`). -/
theorem nodeCond_iff_sinc {r G ω f : ℝ} (hr : r ≠ 0) (hG : G ≠ 0) (hω : ω ≠ 0) (hf : f ≠ 0) :
    (ω / G) * f = r * Real.sin (ω * f) ↔ Real.sinc (ω * f) = 1 / (r * G) := by
  rw [Real.sinc_of_ne_zero (mul_ne_zero hω hf)]
  constructor
  · intro h
    field_simp [hr, hG, hω, hf]
    have hmul := congrArg (fun t ↦ t * G) h
    have hl : (ω / G) * f * G = ω * f := by field_simp [hG]
    rw [hl] at hmul
    linarith
  · intro h
    field_simp [hG]
    have h1 := congrArg (fun t ↦ t * ((ω * f) * (r * G))) h
    field_simp [hr, hG, hω, hf] at h1
    linarith [h1]

/-- For `r ≠ 0`, `G ≠ 0`, `ω ≠ 0`, `f ≠ 0`, symmetric self-intersection `γ(f) = γ(-f)` holds if
and only if `Real.sinc (ω * f) = 1 / (r * G)`. -/
theorem trochoidCurve_eq_neg_iff_sinc {r G ω b f : ℝ} (hr : r ≠ 0) (hG : G ≠ 0)
    (hω : ω ≠ 0) (hf : f ≠ 0) :
    trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) ↔
      Real.sinc (ω * f) = 1 / (r * G) :=
  (trochoidCurve_eq_neg_iff r G ω b f).trans (nodeCond_iff_sinc hr hG hω hf)

/-- Strict upper bound `Real.sinc x < 1` for every nonzero `x : ℝ`
(`Gerstnerarx.tex:11389-11393`). -/
theorem sinc_lt_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinc x < 1 := by
  by_cases hle : |x| ≤ Real.pi
  · simpa using Real.sinc_lt_sinc_of_abs_lt (x := 0) (y := x) (by simpa using abs_pos.mpr hx) hle
  · have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    exact (Real.sinc_le_inv_abs hx).trans_lt (inv_lt_one_of_one_lt₀ (hpi1.trans (lt_of_not_ge hle)))

/-- Absence of symmetric self-intersections (`f ≠ 0`) when `0 < r`, `0 < G`, `r * G ≤ 1`, and
`ω ≠ 0` (Remark, `Gerstnerarx.tex:11389-11400`). -/
theorem no_self_intersection_symm_of_le_one {r G ω b : ℝ} (hr : 0 < r) (hG : 0 < G)
    (hrG : r * G ≤ 1) (hω : ω ≠ 0) :
    ∀ f ≠ 0, trochoidCurve r G ω b f ≠ trochoidCurve r G ω b (-f) := by
  intro f hf heq
  have hsinc := (trochoidCurve_eq_neg_iff_sinc hr.ne' hG.ne' hω hf).mp heq
  have hlt := sinc_lt_one_of_ne_zero (mul_ne_zero hω hf)
  have hge : 1 ≤ 1 / (r * G) := (one_le_div (mul_pos hr hG)).mpr hrG
  linarith

/-- Global injectivity of `trochoidCurve r G ω b` on `ℝ` whenever `0 < r`, `0 < G`, `r * G ≤ 1`,
and `ω ≠ 0`: curtate (`r * G < 1`) and cycloidal (`r * G = 1`) trochoidal waves have no
self-intersections anywhere (`Gerstnerarx.tex:11368-11400`). -/
theorem trochoidCurve_injective_of_le_one {r G ω b : ℝ} (hr : 0 < r) (hG : 0 < G)
    (hrG : r * G ≤ 1) (hω : ω ≠ 0) :
    Function.Injective (trochoidCurve r G ω b) := by
  intro t₁ t₂ heq
  by_contra hne
  have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  simp only [trochoidCurve_apply_zero] at hx
  have hdiff : ω * (t₁ - t₂) = (r * G) * (Real.sin (ω * t₁) - Real.sin (ω * t₂)) := by
    have h1 : (ω / G) * (t₁ - t₂) = r * (Real.sin (ω * t₁) - Real.sin (ω * t₂)) := by linarith
    have h2 := congrArg (fun s ↦ G * s) h1
    have hl : G * ((ω / G) * (t₁ - t₂)) = ω * (t₁ - t₂) := by field_simp [hG.ne']
    rw [hl] at h2; linarith
  have hy : ω * t₁ ≠ ω * t₂ := fun h ↦ hne (mul_left_cancel₀ hω h)
  have hsin_lt : |Real.sin (ω * t₁) - Real.sin (ω * t₂)| < |ω * t₁ - ω * t₂| := by
    have hu : (ω * t₁ - ω * t₂) / 2 ≠ 0 := by simp [sub_ne_zero.mpr hy]
    rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos zero_lt_two]
    calc 2 * |Real.sin ((ω * t₁ - ω * t₂) / 2)| * |Real.cos ((ω * t₁ + ω * t₂) / 2)|
        ≤ 2 * |Real.sin ((ω * t₁ - ω * t₂) / 2)| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 2 * |Real.sin ((ω * t₁ - ω * t₂) / 2)| := mul_one _
      _ < 2 * |(ω * t₁ - ω * t₂) / 2| :=
          mul_lt_mul_of_pos_left (Real.abs_sin_lt_abs hu) zero_lt_two
      _ = |ω * t₁ - ω * t₂| := by rw [abs_div, abs_two]; ring
  have habs := congrArg abs hdiff
  rw [abs_mul, abs_mul, abs_of_pos (mul_pos hr hG)] at habs
  have hω_eq : |ω| * |t₁ - t₂| = |ω * t₁ - ω * t₂| := by
    rw [← abs_mul]; congr 1; ring
  have hmul : (r * G) * |Real.sin (ω * t₁) - Real.sin (ω * t₂)| ≤
      1 * |Real.sin (ω * t₁) - Real.sin (ω * t₂)| :=
    mul_le_mul_of_nonneg_right hrG (abs_nonneg _)
  linarith

/-! ### Node Existence, Uniqueness, Multiplicity, and Transversality (`r * G > 1`) -/

private lemma existsUnique_sinc_eq_Ioo_unit {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 Real.pi ∧ Real.sinc x = c := by
  have hmem : c ∈ Set.Icc (Real.sinc Real.pi) (Real.sinc 0) := by
    rw [Real.sinc_pi, Real.sinc_zero]
    exact ⟨hc₀.le, hc₁.le⟩
  obtain ⟨x, hxIcc, hxc⟩ := intermediate_value_Icc' Real.pi_pos.le
    Real.continuous_sinc.continuousOn hmem
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, Real.sinc_zero] at hxc; exact hc₁.ne' hxc
  have hxpi : x ≠ Real.pi := fun h ↦ by rw [h, Real.sinc_pi] at hxc; exact hc₀.ne hxc
  have hxIoo : x ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne hxIcc.1 hx0.symm, lt_of_le_of_ne hxIcc.2 hxpi⟩
  refine ⟨x, ⟨hxIoo, hxc⟩, fun y ⟨hyIoo, hyc⟩ ↦ ?_⟩
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hlt := Real.strictAntiOn_sinc_Icc ⟨hyIoo.1.le, hyIoo.2.le⟩ hxIcc hyx; linarith
  · rfl
  · have hlt := Real.strictAntiOn_sinc_Icc hxIcc ⟨hyIoo.1.le, hyIoo.2.le⟩ hxy; linarith

/-- When `0 < r`, `0 < G`, `1 < r * G`, and `0 < ω`, there exists a unique `f ∈ (0, π / ω)`
satisfying `Real.sinc (ω * f) = 1 / (r * G)` (`Gerstnerarx.tex:11340-11363`). -/
theorem existsUnique_sinc_eq_Ioo {r G ω : ℝ} (hr : 0 < r) (hG : 0 < G)
    (hrG : 1 < r * G) (hω : 0 < ω) :
    ∃! f : ℝ, f ∈ Set.Ioo 0 (Real.pi / ω) ∧ Real.sinc (ω * f) = 1 / (r * G) := by
  have hc₀ : 0 < 1 / (r * G) := div_pos zero_lt_one (mul_pos hr hG)
  have hc₁ : 1 / (r * G) < 1 := (div_lt_one (mul_pos hr hG)).mpr hrG
  obtain ⟨x, ⟨hxIoo, hxc⟩, hxuniq⟩ := existsUnique_sinc_eq_Ioo_unit hc₀ hc₁
  refine ⟨x / ω, ⟨⟨div_pos hxIoo.1 hω, (div_lt_div_iff_of_pos_right hω).mpr hxIoo.2⟩, ?_⟩, ?_⟩
  · rwa [mul_div_cancel₀ _ hω.ne']
  · intro f ⟨hfIoo, hfc⟩
    have hmul : ω * f = x :=
      hxuniq (ω * f) ⟨⟨mul_pos hω hfIoo.1, (lt_div_iff₀' hω).mp hfIoo.2⟩, hfc⟩
    calc f = (ω * f) / ω := by field_simp [hω.ne']
      _ = x / ω := by rw [hmul]

/-- Primary node existence and local uniqueness (`Gerstnerarx.tex:11201-11363`): for `0 < r`,
`0 < G`, `1 < r * G`, and `0 < ω`, there is a unique parameter `f ∈ (0, π / ω)` where
`trochoidCurve r G ω b f = trochoidCurve r G ω b (-f)`. -/
theorem existsUnique_node_Ioo {r G ω b : ℝ} (hr : 0 < r) (hG : 0 < G)
    (hrG : 1 < r * G) (hω : 0 < ω) :
    ∃! f : ℝ, f ∈ Set.Ioo 0 (Real.pi / ω) ∧
      trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) := by
  obtain ⟨f, ⟨hfIoo, hfsinc⟩, hfuniq⟩ := existsUnique_sinc_eq_Ioo hr hG hrG hω
  refine ⟨f, ⟨hfIoo, (trochoidCurve_eq_neg_iff_sinc hr.ne' hG.ne' hω.ne'
    hfIoo.1.ne').mpr hfsinc⟩, fun f' ⟨hf'Ioo, hf'eq⟩ ↦ ?_⟩
  exact hfuniq f' ⟨hf'Ioo,
    (trochoidCurve_eq_neg_iff_sinc hr.ne' hG.ne' hω.ne' hf'Ioo.1.ne').mp hf'eq⟩

/-- On the second half-period `[π, 2 * π]`, `Real.sinc x ≤ 0`. -/
theorem sinc_nonpos_of_mem_Icc_pi_two_pi {x : ℝ}
    (hx : x ∈ Set.Icc Real.pi (2 * Real.pi)) : Real.sinc x ≤ 0 := by
  have hxpos : 0 < x := lt_of_lt_of_le Real.pi_pos hx.1
  rw [Real.sinc_of_ne_zero hxpos.ne']
  have hsin : Real.sin x ≤ 0 := by
    have h := Real.sin_add_two_pi (x - 2 * Real.pi)
    rw [sub_add_cancel] at h
    rw [h]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hx.2) (by linarith [hx.1])
  exact div_nonpos_of_nonpos_of_nonneg hsin hxpos.le

/-- For `0 < r * G ≤ 2 * π` and `2 * π ≤ x`, `Real.sinc x ≠ 1 / (r * G)` (since `sinc (2 * π) = 0`
and `sinc x ≤ 1 / x < 1 / (2 * π) ≤ 1 / (r * G)` for `x > 2 * π`). -/
theorem sinc_ne_inv_of_two_pi_le_of_le_two_pi {r G x : ℝ} (hrG0 : 0 < r * G)
    (hrG : r * G ≤ 2 * Real.pi) (hx : 2 * Real.pi ≤ x) :
    Real.sinc x ≠ 1 / (r * G) := by
  have hinv_pos : 0 < 1 / (r * G) := div_pos zero_lt_one hrG0
  rcases hx.eq_or_lt with rfl | hxlt
  · have h2pi : Real.sinc (2 * Real.pi) = 0 := by
      rw [Real.sinc_of_ne_zero Real.two_pi_pos.ne', Real.sin_two_pi, zero_div]
    rw [h2pi]; exact hinv_pos.ne
  · have hxpos : 0 < x := Real.two_pi_pos.trans hxlt
    have hle : Real.sinc x ≤ x⁻¹ := by
      simpa [abs_of_pos hxpos] using Real.sinc_le_inv_abs hxpos.ne'
    have hlt : x⁻¹ < (2 * Real.pi)⁻¹ := inv_strictAnti₀ Real.two_pi_pos hxlt
    have hle2 : (2 * Real.pi)⁻¹ ≤ 1 / (r * G) := by rw [one_div]; exact inv_anti₀ hrG0 hrG
    exact (hle.trans_lt (hlt.trans_le hle2)).ne

/-- For `0 < r * G ≤ 2 * π` and `π ≤ x`, `Real.sinc x ≠ 1 / (r * G)`. -/
theorem sinc_ne_inv_of_pi_le_of_le_two_pi {r G x : ℝ} (hrG0 : 0 < r * G)
    (hrG : r * G ≤ 2 * Real.pi) (hx : Real.pi ≤ x) :
    Real.sinc x ≠ 1 / (r * G) := by
  by_cases hx2 : x ≤ 2 * Real.pi
  · exact ((sinc_nonpos_of_mem_Icc_pi_two_pi ⟨hx, hx2⟩).trans_lt
      (div_pos zero_lt_one hrG0)).ne
  · exact sinc_ne_inv_of_two_pi_le_of_le_two_pi hrG0 hrG (le_of_not_ge hx2)

/-- Global positive uniqueness (`Gerstnerarx.tex:11201-11363` repair): when `1 < r * G ≤ 2 * π`,
the node parameter in `(0, π / ω)` is the unique `f > 0` solving
`trochoidCurve r G ω b f = trochoidCurve r G ω b (-f)`. -/
theorem existsUnique_node_pos_of_le_two_pi {r G ω b : ℝ} (hr : 0 < r) (hG : 0 < G)
    (hrG₁ : 1 < r * G) (hrG₂ : r * G ≤ 2 * Real.pi) (hω : 0 < ω) :
    ∃! f : ℝ, 0 < f ∧ trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) := by
  obtain ⟨f, ⟨hfIoo, hfeq⟩, hfuniq⟩ := existsUnique_node_Ioo hr hG hrG₁ hω
  refine ⟨f, ⟨hfIoo.1, hfeq⟩, fun f' ⟨hf'pos, hf'eq⟩ ↦ ?_⟩
  have hsinc' : Real.sinc (ω * f') = 1 / (r * G) :=
    (trochoidCurve_eq_neg_iff_sinc hr.ne' hG.ne' hω.ne' hf'pos.ne').mp hf'eq
  have hlt_pi : ω * f' < Real.pi := by
    by_contra hge
    exact sinc_ne_inv_of_pi_le_of_le_two_pi (mul_pos hr hG) hrG₂ (not_lt.mp hge) hsinc'
  exact hfuniq f' ⟨⟨hf'pos, (lt_div_iff₀' hω).mpr hlt_pi⟩, hf'eq⟩

/-- Counterexample showing non-uniqueness of positive solutions to `χ(f) = χ(-f)` beyond
`r * G = 2 * π` (`Gerstnerarx.tex:11244-11363`): when `r * G = 5 * π / 2` and `0 < ω`, BOTH a
primary node `f₁ ∈ (0, π / ω)` AND `f₂ = 5 * π / (2 * ω)` outside `(0, π / ω)` satisfy
`trochoidCurve r G ω b f = trochoidCurve r G ω b (-f)`. -/
theorem node_multiplicity_counterexample_five_pi_div_two {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G = 5 * Real.pi / 2) (hω : 0 < ω) :
    ∃ f₁ ∈ Set.Ioo 0 (Real.pi / ω),
      f₁ ≠ 5 * Real.pi / (2 * ω) ∧
        5 * Real.pi / (2 * ω) ∉ Set.Ioo 0 (Real.pi / ω) ∧
        trochoidCurve r G ω b f₁ = trochoidCurve r G ω b (-f₁) ∧
        trochoidCurve r G ω b (5 * Real.pi / (2 * ω)) =
          trochoidCurve r G ω b (-(5 * Real.pi / (2 * ω))) := by
  have hrG1 : 1 < r * G := by rw [hrG]; linarith [Real.pi_gt_three]
  obtain ⟨f₁, ⟨hf₁Ioo, hf₁eq⟩, _⟩ := existsUnique_node_Ioo hr hG hrG1 hω
  have hlt : Real.pi / ω < 5 * Real.pi / (2 * ω) := by
    rw [show (5 * Real.pi / (2 * ω) : ℝ) = (5 / 2) * (Real.pi / ω) by ring]
    linarith [div_pos Real.pi_pos hω]
  refine ⟨f₁, hf₁Ioo, (hf₁Ioo.2.trans hlt).ne, fun hmem ↦ by linarith [hmem.2], hf₁eq, ?_⟩
  rw [trochoidCurve_eq_neg_iff]
  have hωf₂ : ω * (5 * Real.pi / (2 * ω)) = 5 * Real.pi / 2 := by field_simp [hω.ne']
  have hsin : Real.sin (5 * Real.pi / 2) = 1 := by
    rw [show (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
  have hl : (ω / G) * (5 * Real.pi / (2 * ω)) = (5 * Real.pi / 2) / G := by
    field_simp [hω.ne', hG.ne']
  rw [hωf₂, hsin, mul_one, hl, ← hrG, mul_div_cancel_right₀ _ hG.ne']

/-- Concrete zero-hypothesis witness instantiating
`node_multiplicity_counterexample_five_pi_div_two` at `r = 5 * π / 2`, `G = 1`, `ω = 1`, and
`b = π / 2` (`Gerstnerarx.tex:11244-11363`). -/
theorem node_multiplicity_counterexample_witness :
    let r : ℝ := 5 * Real.pi / 2
    let G : ℝ := 1
    let ω : ℝ := 1
    let b : ℝ := Real.pi / 2
    0 < r ∧ 0 < G ∧ r * G = 5 * Real.pi / 2 ∧ 0 < ω ∧ G * b = Real.pi / 2 ∧
      ∃ f₁ ∈ Set.Ioo 0 (Real.pi / ω),
        f₁ ≠ 5 * Real.pi / (2 * ω) ∧
          5 * Real.pi / (2 * ω) ∉ Set.Ioo 0 (Real.pi / ω) ∧
          trochoidCurve r G ω b f₁ = trochoidCurve r G ω b (-f₁) ∧
          trochoidCurve r G ω b (5 * Real.pi / (2 * ω)) =
            trochoidCurve r G ω b (-(5 * Real.pi / (2 * ω))) := by
  dsimp only
  have hr : (0 : ℝ) < 5 * Real.pi / 2 := by positivity [Real.pi_pos]
  have hG : (0 : ℝ) < 1 := zero_lt_one
  have hrG : (5 * Real.pi / 2 : ℝ) * 1 = 5 * Real.pi / 2 := mul_one _
  have hω : (0 : ℝ) < 1 := zero_lt_one
  have hGb : (1 : ℝ) * (Real.pi / 2) = Real.pi / 2 := one_mul _
  exact ⟨hr, hG, hrG, hω, hGb,
    node_multiplicity_counterexample_five_pi_div_two hr hG hrG hω⟩

/-- On `(0, π / ω)`, the unit tangent of `trochoidCurve r G ω b` has strictly negative vertical
component at `f` and opposite strictly positive vertical component at `-f`. -/
theorem curveTangent_trochoidCurve_node_vertical {r G ω b f : ℝ}
    (hr : 0 < r) (hω : 0 < ω) (hf : f ∈ Set.Ioo 0 (Real.pi / ω)) :
    curveTangent (trochoidCurve r G ω b) f 1 < 0 ∧
      curveTangent (trochoidCurve r G ω b) (-f) 1 =
        -(curveTangent (trochoidCurve r G ω b) f 1) := by
  let γ := trochoidCurve r G ω b
  have hωf : ω * f ∈ Set.Ioo 0 Real.pi := ⟨mul_pos hω hf.1, (lt_div_iff₀' hω).mp hf.2⟩
  have hsin_pos : 0 < Real.sin (ω * f) := Real.sin_pos_of_mem_Ioo hωf
  have hv1_neg : deriv γ f 1 < 0 := by
    rw [deriv_trochoidCurve]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [mul_pos hr hω]
  have hnorm_eq : ‖deriv γ (-f)‖ = ‖deriv γ f‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [γ, deriv_trochoidCurve, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_neg, Real.cos_neg, Real.sin_neg, Real.norm_eq_abs, sq_abs]
    ring
  have hnorm_pos : 0 < ‖deriv γ f‖ := by
    have hne : deriv γ f ≠ 0 := fun h ↦ by rw [h] at hv1_neg; simp at hv1_neg
    exact norm_pos_iff.mpr hne
  constructor
  · rw [curveTangent_def, PiLp.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hnorm_pos) hv1_neg
  · have hneg1 : deriv γ (-f) 1 = -(deriv γ f 1) := by
      simp only [γ, deriv_trochoidCurve, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg,
        Real.sin_neg]
    rw [curveTangent_def, curveTangent_def, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, hnorm_eq, hneg1, mul_neg]

/-- Transversality and non-vanishing curvature at a primary node (Section 6 and Table 2
`\label{table:props}` `r * G > 1` column, `Gerstnerarx.tex:13954-13980`): both branches `±f` are
regular (`γ'(±f) ≠ 0`), have distinct unit tangents `T(f) ≠ T(-f)`, have strictly positive Frenet
curvature `κ(±f) > 0`, and satisfy `T'(±f) ≠ 0`. -/
theorem node_transverse_tangents_and_nonzero_curvature {r G ω b f : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω)
    (hf : f ∈ Set.Ioo 0 (Real.pi / ω))
    (hsinc : Real.sinc (ω * f) = 1 / (r * G)) :
    deriv (trochoidCurve r G ω b) f ≠ 0 ∧
      deriv (trochoidCurve r G ω b) (-f) ≠ 0 ∧
      curveTangent (trochoidCurve r G ω b) f ≠
        curveTangent (trochoidCurve r G ω b) (-f) ∧
      0 < frenetCurvature (trochoidCurve r G ω b) f ∧
      0 < frenetCurvature (trochoidCurve r G ω b) (-f) ∧
      deriv (curveTangent (trochoidCurve r G ω b)) f ≠ 0 ∧
      deriv (curveTangent (trochoidCurve r G ω b)) (-f) ≠ 0 := by
  let γ := trochoidCurve r G ω b
  have hrG : 1 < r * G := (div_lt_one (mul_pos hr hG)).mp
    (hsinc ▸ sinc_lt_one_of_ne_zero (mul_pos hω hf.1).ne')
  obtain ⟨hT1_neg, hT1_opp⟩ := curveTangent_trochoidCurve_node_vertical hr hω hf
  have hT_ne : curveTangent γ f ≠ curveTangent γ (-f) := fun h ↦ by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    rw [hT1_opp] at h1; linarith
  have hsin_pos : 0 < Real.sin (ω * f) :=
    Real.sin_pos_of_mem_Ioo ⟨mul_pos hω hf.1, (lt_div_iff₀' hω).mp hf.2⟩
  have hreg_pos : deriv γ f ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    simp only [γ, deriv_trochoidCurve, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.zero_apply] at h1
    nlinarith [mul_pos hr hω]
  have hreg_neg : deriv γ (-f) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    simp only [γ, deriv_trochoidCurve, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg,
      Real.sin_neg, PiLp.zero_apply] at h1
    nlinarith [mul_pos hr hω]
  have hacc_pos : curveNormalAccel γ f ≠ 0 :=
    curveNormalAccel_trochoidCurve_ne_zero hr hG hrG hω.ne' f
  have hacc_neg : curveNormalAccel γ (-f) ≠ 0 :=
    curveNormalAccel_trochoidCurve_ne_zero hr hG hrG hω.ne' (-f)
  have hc2 : ∀ t : ℝ, ContDiffAt ℝ 2 γ t := fun t ↦
    (contDiff_trochoidCurve r G ω b).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hreg_pos, hreg_neg, hT_ne, frenetCurvature_pos_iff.mpr ⟨hreg_pos, hacc_pos⟩,
    frenetCurvature_pos_iff.mpr ⟨hreg_neg, hacc_neg⟩, ?_, ?_⟩
  · rw [deriv_curveTangent_eq_curveNormalAccel (hc2 f) hreg_pos]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hreg_pos)) hacc_pos
  · rw [deriv_curveTangent_eq_curveNormalAccel (hc2 (-f)) hreg_neg]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hreg_neg)) hacc_neg

/-! ### General Node Parameterization, Altitude Criterion, and Table 1 -/

/-- Rescaled cardinal sine equation (`\label{nodegeneral}`, `Gerstnerarx.tex:11449-11461`):
for `A ≠ 0`, `r ≠ 0`, `G ≠ 0`, `ω ≠ 0`, `f ≠ 0`,
`sinc (ω * f) = 1 / (r * G) ↔ sinc (ω * f) = A / (A * r * G)`. -/
theorem nodeGeneral_iff {A r G ω f : ℝ} (hA : A ≠ 0) (hr : r ≠ 0) (hG : G ≠ 0)
    (hω : ω ≠ 0) (hf : f ≠ 0) :
    Real.sinc (ω * f) = 1 / (r * G) ↔ Real.sinc (ω * f) = A / (A * r * G) := by
  have hfrac : A / (A * r * G) = 1 / (r * G) := by field_simp [hA, hr, hG]
  rw [hfrac, Real.sinc_of_ne_zero (mul_ne_zero hω hf)]

/-- Closed-form node coordinates (`\label{nodecoords}`, `Gerstnerarx.tex:11462-11478`): whenever
`ω * f = A * r * G`, `sin (ω * f) = A`, and `G ≠ 0`, both branches `±f` meet at
`(b, r * cos (A * r * G))`. -/
theorem trochoidCurve_node_coords {A r G ω b f : ℝ} (hG : G ≠ 0)
    (hωf : ω * f = A * r * G) (hsin : Real.sin (ω * f) = A) :
    trochoidCurve r G ω b f = !₂[b, r * Real.cos (A * r * G)] ∧
      trochoidCurve r G ω b (-f) = !₂[b, r * Real.cos (A * r * G)] := by
  have hpos0 : trochoidCurve r G ω b f 0 = b := by
    rw [trochoidCurve_apply_zero, hsin, show (ω / G) * f = (ω * f) / G by ring, hωf]
    field_simp [hG]; ring
  have hpos1 : trochoidCurve r G ω b f 1 = r * Real.cos (A * r * G) := by
    rw [trochoidCurve_apply_one, hωf]
  have hneg0 : trochoidCurve r G ω b (-f) 0 = b := by
    rw [trochoidCurve_apply_zero, mul_neg, Real.sin_neg, hsin,
      show (ω / G) * (-f) = -(ω * f) / G by ring, hωf]
    field_simp [hG]; ring
  have hneg1 : trochoidCurve r G ω b (-f) 1 = r * Real.cos (A * r * G) := by
    rw [trochoidCurve_apply_one, mul_neg, Real.cos_neg, hωf]
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i
    · simpa using hpos0
    · simpa using hpos1
  · ext i; fin_cases i
    · simpa using hneg0
    · simpa using hneg1

/-- Special node at zero rest-level height (`Gerstnerarx.tex:11418-11443`): when
`ω * f = r * G = π / 2` and `G ≠ 0`, the node lies at `(b, 0)`. -/
theorem trochoidCurve_node_at_zero_height {r G ω b f : ℝ} (hG : G ≠ 0)
    (hωf : ω * f = Real.pi / 2) (hrG : r * G = Real.pi / 2) :
    trochoidCurve r G ω b f = !₂[b, 0] ∧ trochoidCurve r G ω b (-f) = !₂[b, 0] := by
  have hArG : ω * f = 1 * r * G := by rw [one_mul, hωf, hrG]
  have hcoords := trochoidCurve_node_coords (A := 1) hG (b := b) hArG
    (by rw [hωf, Real.sin_pi_div_two])
  simpa [one_mul, hrG, Real.cos_pi_div_two] using hcoords

/-- Negative-altitude node criterion (`Gerstnerarx.tex:11556-11563`): for `0 < r` and
`A * r * G ∈ (0, π)`, the node height `r * cos (A * r * G)` is negative if and only if
`π / 2 < A * r * G < π`. -/
theorem node_altitude_neg_iff {A r G : ℝ} (hr : 0 < r)
    (hArG : A * r * G ∈ Set.Ioo 0 Real.pi) :
    r * Real.cos (A * r * G) < 0 ↔ Real.pi / 2 < A * r * G ∧ A * r * G < Real.pi := by
  have hmul : r * Real.cos (A * r * G) < 0 ↔ Real.cos (A * r * G) < 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hr h⟩
  rw [hmul]
  constructor
  · intro hcos
    refine ⟨?_, hArG.2⟩
    by_contra hle
    exact hcos.not_ge (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hArG.1], not_lt.mp hle⟩)
  · intro ⟨hlo, _⟩
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith [Real.pi_pos, hArG.2])

/-- Positive-`A` form of the negative-altitude criterion (`Gerstnerarx.tex:11559-11563`):
for `0 < r`, `0 < A`, and `A * r * G ∈ (0, π)`,
`r * cos (A * r * G) < 0 ↔ π / (2 * A) < r * G ∧ r * G < π / A`. -/
theorem node_altitude_neg_iff_of_pos {A r G : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hArG : A * r * G ∈ Set.Ioo 0 Real.pi) :
    r * Real.cos (A * r * G) < 0 ↔ Real.pi / (2 * A) < r * G ∧ r * G < Real.pi / A := by
  rw [node_altitude_neg_iff hr hArG, div_lt_iff₀ two_pos,
    div_lt_iff₀ (by positivity), lt_div_iff₀ hA]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Table 1, Row 1 (`\label{table:node}`, `Gerstnerarx.tex:11620`): `A = 1 / 2`,
`ω * f = 5 * π / 6`, `r * G = 5 * π / 3`, giving node coordinates
`(x₀, z) = (3 * r / 10, -(√3 * r / 2))`. -/
theorem node_table_row_1 {r G ω b f : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω)
    (hb : G * b = Real.pi / 2) (hωf : ω * f = 5 * Real.pi / 6)
    (hrG : r * G = 5 * Real.pi / 3) :
    0 < b ∧ 0 < f ∧
      Real.sin (ω * f) = 1 / 2 ∧
      Real.sinc (ω * f) = 1 / (r * G) ∧
      trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) ∧
      trochoidCurve r G ω b f = !₂[3 * r / 10, -(Real.sqrt 3 * r / 2)] := by
  have hsin : Real.sin (ω * f) = 1 / 2 := by
    rw [hωf, show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
  have hsinc : Real.sinc (ω * f) = 1 / (r * G) := by
    rw [Real.sinc_of_ne_zero (by rw [hωf]; positivity [Real.pi_pos]), hsin, hωf, hrG]
    field_simp [Real.pi_ne_zero]; norm_num
  have hb_eq : b = 3 * r / 10 := by
    have hb1 : G * b = r * G * (3 / 10) := by rw [hb, hrG]; ring
    nlinarith [hG.ne']
  have hf_pos : 0 < f := (mul_pos_iff_of_pos_left hω).mp (by rw [hωf]; positivity [Real.pi_pos])
  have hcos : Real.cos (1 / 2 * r * G) = -(Real.sqrt 3 / 2) := by
    rw [show (1 / 2 * r * G : ℝ) = 1 / 2 * (r * G) by ring, hrG,
      show 1 / 2 * (5 * Real.pi / 3) = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  have hcoords := trochoidCurve_node_coords (A := 1 / 2) hG.ne' (b := b)
    (by rw [hωf, show (1 / 2 * r * G : ℝ) = 1 / 2 * (r * G) by ring, hrG]; ring) hsin
  have hpt : trochoidCurve r G ω b f = !₂[3 * r / 10, -(Real.sqrt 3 * r / 2)] := by
    rw [hcoords.1, hb_eq, hcos]; ext i; fin_cases i <;> simp; ring
  exact ⟨by rw [hb_eq]; positivity, hf_pos, hsin, hsinc, hcoords.1.trans hcoords.2.symm, hpt⟩

/-- Table 1, Row 2 (`\label{table:node}`, `Gerstnerarx.tex:11624`): `A = 1`, `ω * f = π / 2`,
`r * G = π / 2`, giving node coordinates `(x₀, z) = (r, 0)`. -/
theorem node_table_row_2 {r G ω b f : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω)
    (hb : G * b = Real.pi / 2) (hωf : ω * f = Real.pi / 2)
    (hrG : r * G = Real.pi / 2) :
    0 < b ∧ 0 < f ∧
      Real.sin (ω * f) = 1 ∧
      Real.sinc (ω * f) = 1 / (r * G) ∧
      trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) ∧
      trochoidCurve r G ω b f = !₂[r, 0] := by
  have hsin : Real.sin (ω * f) = 1 := by rw [hωf, Real.sin_pi_div_two]
  have hsinc : Real.sinc (ω * f) = 1 / (r * G) := by
    rw [Real.sinc_of_ne_zero (by rw [hωf]; positivity [Real.pi_pos]), hsin, hωf, hrG]
  have hb_eq : b = r := mul_left_cancel₀ hG.ne' (by linarith)
  have hf_pos : 0 < f := (mul_pos_iff_of_pos_left hω).mp (by rw [hωf]; positivity [Real.pi_pos])
  have hzero := trochoidCurve_node_at_zero_height hG.ne' hωf hrG (b := b)
  exact ⟨hb_eq ▸ hr, hf_pos, hsin, hsinc, hzero.1.trans hzero.2.symm,
    by simpa [hb_eq] using hzero.1⟩

/-- Table 1, Row 3 (`\label{table:node}`, `Gerstnerarx.tex:11627`): `A = √3 / 2`,
`ω * f = π / 3`, `r * G = 2 * π / (3 * √3)`, giving node coordinates
`(x₀, z) = (3 * √3 * r / 4, r / 2)`. -/
theorem node_table_row_3 {r G ω b f : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω)
    (hb : G * b = Real.pi / 2) (hωf : ω * f = Real.pi / 3)
    (hrG : r * G = 2 * Real.pi / (3 * Real.sqrt 3)) :
    0 < b ∧ 0 < f ∧
      Real.sin (ω * f) = Real.sqrt 3 / 2 ∧
      Real.sinc (ω * f) = 1 / (r * G) ∧
      trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) ∧
      trochoidCurve r G ω b f = !₂[3 * Real.sqrt 3 * r / 4, r / 2] := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsin : Real.sin (ω * f) = Real.sqrt 3 / 2 := by rw [hωf, Real.sin_pi_div_three]
  have hsinc : Real.sinc (ω * f) = 1 / (r * G) := by
    rw [Real.sinc_of_ne_zero (by rw [hωf]; positivity [Real.pi_pos]), hsin, hωf, hrG]
    field_simp [Real.pi_ne_zero, hsqrt3_pos.ne']
  have hb_eq : b = 3 * Real.sqrt 3 * r / 4 := by
    have h1 : G * b = r * G * (3 * Real.sqrt 3 / 4) := by
      rw [hb, hrG]; field_simp [hsqrt3_pos.ne']; norm_num
    exact mul_left_cancel₀ hG.ne' (by linarith)
  have hf_pos : 0 < f := (mul_pos_iff_of_pos_left hω).mp (by rw [hωf]; positivity [Real.pi_pos])
  have hArG : Real.sqrt 3 / 2 * r * G = Real.pi / 3 := by
    rw [show (Real.sqrt 3 / 2 * r * G : ℝ) = Real.sqrt 3 / 2 * (r * G) by ring, hrG]
    field_simp [hsqrt3_pos.ne']
  have hcoords := trochoidCurve_node_coords (A := Real.sqrt 3 / 2) hG.ne' (b := b)
    (by rw [hωf, hArG]) hsin
  have hpt : trochoidCurve r G ω b f = !₂[3 * Real.sqrt 3 * r / 4, r / 2] := by
    rw [hcoords.1, hb_eq, hArG, Real.cos_pi_div_three]; ext i; fin_cases i <;> simp; ring
  exact ⟨by rw [hb_eq]; positivity, hf_pos, hsin, hsinc, hcoords.1.trans hcoords.2.symm, hpt⟩

/-- Table 1, Row 4 (`\label{table:node}`, `Gerstnerarx.tex:11628`): `A = √2 / 2`,
`ω * f = π / 4`, `r * G = π / (2 * √2)`, giving node coordinates
`(x₀, z) = (√2 * r, √2 * r / 2)`. -/
theorem node_table_row_4 {r G ω b f : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω)
    (hb : G * b = Real.pi / 2) (hωf : ω * f = Real.pi / 4)
    (hrG : r * G = Real.pi / (2 * Real.sqrt 2)) :
    0 < b ∧ 0 < f ∧
      Real.sin (ω * f) = Real.sqrt 2 / 2 ∧
      Real.sinc (ω * f) = 1 / (r * G) ∧
      trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) ∧
      trochoidCurve r G ω b f = !₂[Real.sqrt 2 * r, Real.sqrt 2 * r / 2] := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsin : Real.sin (ω * f) = Real.sqrt 2 / 2 := by rw [hωf, Real.sin_pi_div_four]
  have hsinc : Real.sinc (ω * f) = 1 / (r * G) := by
    rw [Real.sinc_of_ne_zero (by rw [hωf]; positivity [Real.pi_pos]), hsin, hωf, hrG]
    field_simp [Real.pi_ne_zero, hsqrt2_pos.ne']; ring
  have hb_eq : b = Real.sqrt 2 * r := by
    have h1 : G * b = r * G * Real.sqrt 2 := by
      rw [hb, hrG]; field_simp [hsqrt2_pos.ne']
    exact mul_left_cancel₀ hG.ne' (by linarith)
  have hf_pos : 0 < f := (mul_pos_iff_of_pos_left hω).mp (by rw [hωf]; positivity [Real.pi_pos])
  have hArG : Real.sqrt 2 / 2 * r * G = Real.pi / 4 := by
    rw [show (Real.sqrt 2 / 2 * r * G : ℝ) = Real.sqrt 2 / 2 * (r * G) by ring, hrG]
    field_simp [hsqrt2_pos.ne']; norm_num
  have hcoords := trochoidCurve_node_coords (A := Real.sqrt 2 / 2) hG.ne' (b := b)
    (by rw [hωf, hArG]) hsin
  have hpt : trochoidCurve r G ω b f = !₂[Real.sqrt 2 * r, Real.sqrt 2 * r / 2] := by
    rw [hcoords.1, hb_eq, hArG, Real.cos_pi_div_four]; ext i; fin_cases i <;> simp; ring
  exact ⟨by rw [hb_eq]; positivity, hf_pos, hsin, hsinc, hcoords.1.trans hcoords.2.symm, hpt⟩

/-- Joint non-vacuity of all four rows of Table 1 (`\label{table:node}`,
`Gerstnerarx.tex:11620-11628`): for every `0 < r` and `0 < ω`, each row admits concrete parameters
`G > 0`, `b`, and `f` satisfying all hypotheses and conclusions of `node_table_row_1` through
`node_table_row_4`. -/
theorem table_node_rows_nonvacuous {r ω : ℝ} (hr : 0 < r) (hω : 0 < ω) :
    (∃ G b f : ℝ, 0 < G ∧ G * b = Real.pi / 2 ∧ ω * f = 5 * Real.pi / 6 ∧
      r * G = 5 * Real.pi / 3 ∧ 0 < b ∧ 0 < f ∧ Real.sin (ω * f) = 1 / 2 ∧
      Real.sinc (ω * f) = 1 / (r * G) ∧
      trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) ∧
      trochoidCurve r G ω b f = !₂[3 * r / 10, -(Real.sqrt 3 * r / 2)]) ∧
    (∃ G b f : ℝ, 0 < G ∧ G * b = Real.pi / 2 ∧ ω * f = Real.pi / 2 ∧
      r * G = Real.pi / 2 ∧ 0 < b ∧ 0 < f ∧ Real.sin (ω * f) = 1 ∧
      Real.sinc (ω * f) = 1 / (r * G) ∧
      trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) ∧
      trochoidCurve r G ω b f = !₂[r, 0]) ∧
    (∃ G b f : ℝ, 0 < G ∧ G * b = Real.pi / 2 ∧ ω * f = Real.pi / 3 ∧
      r * G = 2 * Real.pi / (3 * Real.sqrt 3) ∧ 0 < b ∧ 0 < f ∧
      Real.sin (ω * f) = Real.sqrt 3 / 2 ∧ Real.sinc (ω * f) = 1 / (r * G) ∧
      trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) ∧
      trochoidCurve r G ω b f = !₂[3 * Real.sqrt 3 * r / 4, r / 2]) ∧
    (∃ G b f : ℝ, 0 < G ∧ G * b = Real.pi / 2 ∧ ω * f = Real.pi / 4 ∧
      r * G = Real.pi / (2 * Real.sqrt 2) ∧ 0 < b ∧ 0 < f ∧
      Real.sin (ω * f) = Real.sqrt 2 / 2 ∧ Real.sinc (ω * f) = 1 / (r * G) ∧
      trochoidCurve r G ω b f = trochoidCurve r G ω b (-f) ∧
      trochoidCurve r G ω b f = !₂[Real.sqrt 2 * r, Real.sqrt 2 * r / 2]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨5 * Real.pi / (3 * r), 3 * r / 10, 5 * Real.pi / (6 * ω), ?_⟩
    have hG : 0 < 5 * Real.pi / (3 * r) := by positivity [Real.pi_pos]
    have hb : 5 * Real.pi / (3 * r) * (3 * r / 10) = Real.pi / 2 := by
      field_simp [hr.ne']; ring
    have hωf : ω * (5 * Real.pi / (6 * ω)) = 5 * Real.pi / 6 := by field_simp [hω.ne']
    have hrG : r * (5 * Real.pi / (3 * r)) = 5 * Real.pi / 3 := by field_simp [hr.ne']
    exact ⟨hG, hb, hωf, hrG, node_table_row_1 hr hG hω hb hωf hrG⟩
  · refine ⟨Real.pi / (2 * r), r, Real.pi / (2 * ω), ?_⟩
    have hG : 0 < Real.pi / (2 * r) := by positivity [Real.pi_pos]
    have hb : Real.pi / (2 * r) * r = Real.pi / 2 := by field_simp [hr.ne']
    have hωf : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp [hω.ne']
    have hrG : r * (Real.pi / (2 * r)) = Real.pi / 2 := by field_simp [hr.ne']
    exact ⟨hG, hb, hωf, hrG, node_table_row_2 hr hG hω hb hωf hrG⟩
  · have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨2 * Real.pi / (3 * Real.sqrt 3 * r), 3 * Real.sqrt 3 * r / 4,
      Real.pi / (3 * ω), ?_⟩
    have hG : 0 < 2 * Real.pi / (3 * Real.sqrt 3 * r) := by positivity [Real.pi_pos]
    have hb : 2 * Real.pi / (3 * Real.sqrt 3 * r) * (3 * Real.sqrt 3 * r / 4) =
        Real.pi / 2 := by
      field_simp [hr.ne', hsqrt3_pos.ne']; ring
    have hωf : ω * (Real.pi / (3 * ω)) = Real.pi / 3 := by field_simp [hω.ne']
    have hrG : r * (2 * Real.pi / (3 * Real.sqrt 3 * r)) =
        2 * Real.pi / (3 * Real.sqrt 3) := by
      field_simp [hr.ne', hsqrt3_pos.ne']
    exact ⟨hG, hb, hωf, hrG, node_table_row_3 hr hG hω hb hωf hrG⟩
  · have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    refine ⟨Real.pi / (2 * Real.sqrt 2 * r), Real.sqrt 2 * r, Real.pi / (4 * ω), ?_⟩
    have hG : 0 < Real.pi / (2 * Real.sqrt 2 * r) := by positivity [Real.pi_pos]
    have hb : Real.pi / (2 * Real.sqrt 2 * r) * (Real.sqrt 2 * r) = Real.pi / 2 := by
      field_simp [hr.ne', hsqrt2_pos.ne']
    have hωf : ω * (Real.pi / (4 * ω)) = Real.pi / 4 := by field_simp [hω.ne']
    have hrG : r * (Real.pi / (2 * Real.sqrt 2 * r)) =
        Real.pi / (2 * Real.sqrt 2) := by
      field_simp [hr.ne', hsqrt2_pos.ne']
    exact ⟨hG, hb, hωf, hrG, node_table_row_4 hr hG hω hb hωf hrG⟩

end Papers.arxiv_2512_05353
