module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "An improved lower bound
   to Erdos' problem concerning products of distances for fixed diameter", arXiv:2512.14251
   (2025-12-16), https://arxiv.org/abs/2512.14251. Original paper copyright (c) 2025 Nat
   Sothanaphan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2512_14251.VectorFieldFlow

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Diameter Preservation and Flow-Time Asymptotics (`arXiv:2512.14251`)

This module formalizes Section 4.3.3 (*The time to flow*) and the admissible flow-time scale
$t_{\max}(2m) = \frac{\pi^2}{4(2m)}(1 + O(1/m))$ (equivalently $c_{\max}(2m) \to \pi^2/4$ in
Section 3.1) of Nat Sothanaphan, *An improved lower bound to Erdos' problem concerning products
of distances for fixed diameter* (`arXiv:2512.14251`):

1. **Quadratic distance expansion**: `norm_flowVertex_sub_sq` and the unit-circle inner-product
   identity `re_sub_mul_conj_radial_sub`.
2. **Refined velocity bound**: combining antipodal invariance `v(-z) = v(z)` with the
   `2`-Lipschitz bound on the unit circle yields `‖v(z_i) - v(z_j)‖ ≤ 4 φ` where `φ = (π - θ)/2`
   is the complementary half-angle.
3. **Diameter preservation**: `norm_flowVertex_zero_sub_half` (`‖z_0(t) - z_m(t)‖ = 2`),
   `polyRootDiam_flowVertex_eq_two` (`polyRootDiam (rootFamilyPoly (flowVertex m t)) = 2` for
   `0 ≤ t ≤ π^2 / (8 m) - 200 / m^2`, `m ≥ 1000`), and `polyRootDiam_deformedVertex_eq_two`.

## Main declarations

* `tLowerBound`, `tLowerBound_def`, `tLowerBound_pos`, `tLowerBound_le`.
* `norm_flowVertex_sub_sq`, `norm_flowVertex_zero_sub_half`.
* `polyRootDiam_flowVertex_eq_two`, `polyRootDiam_deformedVertex_eq_two`.

## Source correspondence

* `main.tex`, Section 3.1 (line 89) and Section 4.3.3
  (lines 159–168).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate

namespace Papers.arxiv_2512_14251

section FlowTimeBounds

/-- Explicit admissible flow time `t_*(m) = π^2 / (8 * m) - 200 / m^2` for the `2 * m`-gon. -/
noncomputable def tLowerBound (m : ℕ) : ℝ :=
  Real.pi ^ 2 / (8 * (m : ℝ)) - 200 / (m : ℝ) ^ 2

/-- Definitional unfolding of `tLowerBound`. -/
theorem tLowerBound_def (m : ℕ) :
    tLowerBound m = Real.pi ^ 2 / (8 * (m : ℝ)) - 200 / (m : ℝ) ^ 2 :=
  rfl

/-- For `m ≥ 1000`, `tLowerBound m` is strictly positive. -/
theorem tLowerBound_pos {m : ℕ} (hm : 1000 ≤ m) : 0 < tLowerBound m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hm2 : 1000 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  rw [tLowerBound_def, sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hm_pos) (by positivity)]
  nlinarith

/-- Upper bound `tLowerBound m ≤ Real.pi ^ 2 / (8 * m)`. -/
theorem tLowerBound_le (m : ℕ) : tLowerBound m ≤ Real.pi ^ 2 / (8 * (m : ℝ)) := by
  rw [tLowerBound_def]
  have hnonneg : 0 ≤ 200 / (m : ℝ) ^ 2 := by positivity
  linarith

end FlowTimeBounds

section PairwiseDistance

/-- Exact quadratic expansion of `‖z_i(t) - z_j(t)‖ ^ 2` along `flowVertex m t`. -/
theorem norm_flowVertex_sub_sq (m : ℕ) (t : ℝ) (i j : Fin (2 * m)) :
    ‖flowVertex m t i - flowVertex m t j‖ ^ 2 =
      ‖regVertex (2 * m) i - regVertex (2 * m) j‖ ^ 2 +
        2 * t *
          ((regVertex (2 * m) i - regVertex (2 * m) j) *
            starRingEnd ℂ
              (erdosVectorField (regVertex (2 * m) i) -
                erdosVectorField (regVertex (2 * m) j))).re +
        t ^ 2 *
          ‖erdosVectorField (regVertex (2 * m) i) -
            erdosVectorField (regVertex (2 * m) j)‖ ^ 2 := by
  set dz : ℂ := regVertex (2 * m) i - regVertex (2 * m) j
  set dv : ℂ :=
    erdosVectorField (regVertex (2 * m) i) - erdosVectorField (regVertex (2 * m) j)
  have hdiff : flowVertex m t i - flowVertex m t j = dz + (t : ℂ) * dv := by
    simp only [flowVertex_def, dz, dv]
    ring
  rw [hdiff, Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
    ← Complex.sq_norm, ← Complex.sq_norm]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, Complex.conj_re, Complex.conj_im]
  ring

/-- The antipodal diameter pair `(0, m)` maintains Euclidean distance `2` for every `t : ℝ`. -/
theorem norm_flowVertex_zero_sub_half {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ‖flowVertex m t ⟨0, by omega⟩ - flowVertex m t ⟨m, by omega⟩‖ = 2 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz0 : regVertex (2 * m) ⟨0, by omega⟩ = 1 := by simp [regVertex_def]
  have hzm : regVertex (2 * m) ⟨m, by omega⟩ = -1 := by
    rw [regVertex_def]
    have harg : 2 * Real.pi * Complex.I * ((⟨m, by omega⟩ : Fin (2 * m)) : ℕ) / ↑(2 * m) =
        Real.pi * Complex.I := by
      push_cast
      field_simp [hm0]
    rw [harg, Complex.exp_pi_mul_I]
  have hv0 : erdosVectorField (regVertex (2 * m) ⟨0, by omega⟩) = 1 := by
    have h := erdosVectorField_regVertex_lt (m := m) (k := 0) (by omega)
    simpa [hz0] using h
  have hvm : erdosVectorField (regVertex (2 * m) ⟨m, by omega⟩) = 1 := by
    have h := erdosVectorField_regVertex_add_half (m := m) (k := 0) (by omega)
    simpa [hv0] using h
  have hdiff : flowVertex m t ⟨0, by omega⟩ - flowVertex m t ⟨m, by omega⟩ = (2 : ℂ) := by
    rw [flowVertex_def, flowVertex_def, hv0, hvm, hz0, hzm]
    ring
  rw [hdiff]
  norm_num

private noncomputable def radialCoeff (z : ℂ) : ℝ :=
  1 - (2 / Real.pi) * |Complex.arg z|

private lemma erdosVectorField_eq_radialCoeff_mul {z : ℂ} (hz : ‖z‖ = 1) :
    erdosVectorField z = (radialCoeff z : ℂ) * z := by
  rw [erdosVectorField_def, radialCoeff, hz, Complex.ofReal_one, div_one]

private lemma re_sub_mul_conj_radial_sub {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (r1 r2 : ℝ) :
    ((z - w) * starRingEnd ℂ ((r1 : ℂ) * z - (r2 : ℂ) * w)).re =
      ((r1 + r2) / 2) * ‖z - w‖ ^ 2 := by
  have hzz : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, Complex.ofReal_one]
  have hww : w * starRingEnd ℂ w = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hw, one_pow, Complex.ofReal_one]
  have hzw_re : (w * starRingEnd ℂ z).re = (z * starRingEnd ℂ w).re := by
    rw [← Complex.conj_re (z * starRingEnd ℂ w), map_mul, Complex.conj_conj, mul_comm]
  have hnorm_sq : ‖z - w‖ ^ 2 = 2 * (1 - (z * starRingEnd ℂ w).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, hz, hw]
    simp only [one_pow, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hexp : (z - w) * starRingEnd ℂ ((r1 : ℂ) * z - (r2 : ℂ) * w) =
      (r1 : ℂ) * (z * starRingEnd ℂ z) + (r2 : ℂ) * (w * starRingEnd ℂ w) -
        (r1 : ℂ) * (w * starRingEnd ℂ z) - (r2 : ℂ) * (z * starRingEnd ℂ w) := by
    simp only [map_sub, map_mul, Complex.conj_ofReal]
    ring
  rw [hexp, hzz, hww, hnorm_sq]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_one, hzw_re]
  ring

private def halfWeight (m i : ℕ) : ℕ :=
  if i < m then i else 2 * m - i

private lemma regVertex_add_half_eq_neg' {m k : ℕ} (hk : k < m) :
    regVertex (2 * m) ⟨k + m, by omega⟩ = -regVertex (2 * m) ⟨k, by omega⟩ := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [regVertex_def, regVertex_def]
  have harg : 2 * Real.pi * Complex.I * ((⟨k + m, by omega⟩ : Fin (2 * m)) : ℕ) / ↑(2 * m) =
      Real.pi * Complex.I +
        2 * Real.pi * Complex.I * ((⟨k, by omega⟩ : Fin (2 * m)) : ℕ) / ↑(2 * m) := by
    push_cast
    field_simp [hm0]
    ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

private lemma abs_arg_regVertex_eq_halfWeight {m : ℕ} (j : Fin (2 * m)) :
    |Complex.arg (regVertex (2 * m) j)| =
      2 * Real.pi * (halfWeight m (j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
  have hj_lt : (j : ℕ) < 2 * m := j.isLt
  have hm_pos : 0 < m := by omega
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hj : (j : ℕ) < m
  · have hj_eq : j = ⟨(j : ℕ), hj.trans (by omega)⟩ := Fin.ext rfl
    have hv := erdosVectorField_regVertex_lt hj
    rw [erdosVectorField_def, norm_regVertex, Complex.ofReal_one, div_one] at hv
    have hcoeff :
        (1 - (2 / Real.pi) * |Complex.arg (regVertex (2 * m) ⟨(j : ℕ), hj.trans (by omega)⟩)| : ℝ) =
          1 - 4 * ((j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
      have hmul := mul_right_cancel₀ (regVertex_ne_zero (2 * m) ⟨(j : ℕ), hj.trans (by omega)⟩) hv
      exact Complex.ofReal_injective hmul
    rw [hj_eq]
    simp only [halfWeight, hj, ↓reduceIte]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := h2m_pos.ne'
    have hmul_pi : (2 / Real.pi) *
        |Complex.arg (regVertex (2 * m) ⟨(j : ℕ), hj.trans (by omega)⟩)| =
        4 * ((j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by linarith
    have h1 := congrArg (fun x : ℝ ↦ x * (Real.pi / 2)) hmul_pi
    calc
      |Complex.arg (regVertex (2 * m) ⟨(j : ℕ), hj.trans (by omega)⟩)|
          = ((2 / Real.pi) *
              |Complex.arg (regVertex (2 * m) ⟨(j : ℕ), hj.trans (by omega)⟩)|) *
              (Real.pi / 2) := by
            field_simp [hpi_ne]
      _ = (4 * ((j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) * (Real.pi / 2) := h1
      _ = 2 * Real.pi * ((j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
            field_simp [h2m_ne]
            ring
  · set k : ℕ := (j : ℕ) - m
    have hk : k < m := by omega
    have hj_eq : j = ⟨k + m, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
    have hv := erdosVectorField_regVertex_add_half hk
    rw [erdosVectorField_def, norm_regVertex, Complex.ofReal_one, div_one,
      erdosVectorField_regVertex_lt hk] at hv
    have hcoeff :
        (1 - (2 / Real.pi) * |Complex.arg (regVertex (2 * m) ⟨k + m, by omega⟩)| : ℝ) =
          -(1 - 4 * (k : ℝ) / ((2 * m : ℕ) : ℝ)) := by
      have hreg : regVertex (2 * m) ⟨k, by omega⟩ = -regVertex (2 * m) ⟨k + m, by omega⟩ := by
        rw [regVertex_add_half_eq_neg' hk, neg_neg]
      rw [hreg] at hv
      have hv' :
          ((1 - (2 / Real.pi) * |Complex.arg (regVertex (2 * m) ⟨k + m, by omega⟩)| : ℝ) : ℂ) *
              regVertex (2 * m) ⟨k + m, by omega⟩ =
            ((-(1 - 4 * (k : ℝ) / ((2 * m : ℕ) : ℝ)) : ℝ) : ℂ) *
              regVertex (2 * m) ⟨k + m, by omega⟩ := by
        rw [hv]
        push_cast
        ring
      exact Complex.ofReal_injective
        (mul_right_cancel₀ (regVertex_ne_zero (2 * m) ⟨k + m, by omega⟩) hv')
    rw [hj_eq]
    simp only [halfWeight, show ¬(k + m < m) by omega, ↓reduceIte]
    have hsub : 2 * m - (k + m) = m - k := by omega
    rw [hsub, Nat.cast_sub hk.le]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
    have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := h2m_pos.ne'
    have hmul_pi : (2 / Real.pi) * |Complex.arg (regVertex (2 * m) ⟨k + m, by omega⟩)| =
        2 - 4 * (k : ℝ) / ((2 * m : ℕ) : ℝ) := by linarith
    have h1 := congrArg (fun x : ℝ ↦ x * (Real.pi / 2)) hmul_pi
    calc
      |Complex.arg (regVertex (2 * m) ⟨k + m, by omega⟩)|
          = ((2 / Real.pi) * |Complex.arg (regVertex (2 * m) ⟨k + m, by omega⟩)|) *
              (Real.pi / 2) := by
            field_simp [hpi_ne]
      _ = (2 - 4 * (k : ℝ) / ((2 * m : ℕ) : ℝ)) * (Real.pi / 2) := h1
      _ = 2 * Real.pi * ((m : ℝ) - (k : ℝ)) / ((2 * m : ℕ) : ℝ) := by
            push_cast
            field_simp [hm_ne, h2m_ne]
            ring

private lemma cyclicStep_le_halfWeight_add {m i j : ℕ} (hi : i < 2 * m) (hj : j < 2 * m) :
    min (Int.natAbs ((i : ℤ) - (j : ℤ))) (2 * m - Int.natAbs ((i : ℤ) - (j : ℤ))) ≤
      halfWeight m i + halfWeight m j := by
  dsimp only [halfWeight]
  split_ifs <;> omega

private lemma norm_regVertex_sub_eq_two_cos {m : ℕ} (i j : Fin (2 * m)) :
    ‖regVertex (2 * m) i - regVertex (2 * m) j‖ =
      2 *
        Real.cos
          (Real.pi *
              ((m -
                  min (Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)))
                    (2 * m - Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))) : ℕ) : ℝ) /
            ((2 * m : ℕ) : ℝ)) := by
  have hi_lt : (i : ℕ) < 2 * m := i.isLt
  have hj_lt : (j : ℕ) < 2 * m := j.isLt
  set d : ℕ := Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))
  set s : ℕ := min d (2 * m - d)
  set φ : ℝ := Real.pi * ((m - s : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)
  have hm_pos : 0 < m := by omega
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_lt : d < 2 * m := by dsimp only [d]; omega
  have hs_le : s ≤ m := by dsimp only [s]; omega
  rw [norm_regVertex_sub]
  have habs_sin :
      |Real.sin (Real.pi * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ))| =
        Real.sin (Real.pi * (s : ℝ) / ((2 * m : ℕ) : ℝ)) := by
    have hsin_abs :
        |Real.sin (Real.pi * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ))| =
          Real.sin (Real.pi * (d : ℝ) / ((2 * m : ℕ) : ℝ)) := by
      rcases le_total (j : ℕ) (i : ℕ) with hij | hij
      · have hd_eq : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) = (d : ℝ) := by
          have hd_nat : d = (i : ℕ) - (j : ℕ) := by dsimp only [d]; omega
          rw [hd_nat, Nat.cast_sub hij]
        rw [hd_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)]
        rw [div_le_iff₀ h2m_pos]
        have hd_le : (d : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hd_lt.le
        nlinarith [Real.pi_pos]
      · have hd_eq : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) = -(d : ℝ) := by
          have hd_nat : d = (j : ℕ) - (i : ℕ) := by dsimp only [d]; omega
          rw [hd_nat, Nat.cast_sub hij]
          ring
        rw [hd_eq, mul_neg, neg_div, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)]
        rw [div_le_iff₀ h2m_pos]
        have hd_le : (d : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hd_lt.le
        nlinarith [Real.pi_pos]
    rw [hsin_abs]
    dsimp only [s]
    rcases le_total d (2 * m - d) with hle | hgt
    · rw [min_eq_left hle]
    · rw [min_eq_right hgt, ← Real.sin_pi_sub]
      congr 1
      rw [Nat.cast_sub hd_lt.le]
      have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := h2m_pos.ne'
      field_simp [h2m_ne]
  have hangle : Real.pi * (s : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 - φ := by
    dsimp only [φ]
    rw [Nat.cast_sub hs_le]
    have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := h2m_pos.ne'
    push_cast
    field_simp [h2m_ne]
    ring
  rw [habs_sin, hangle, Real.sin_pi_div_two_sub]

private lemma norm_regVertex_add_le_two_mul_angle {m : ℕ} (i j : Fin (2 * m)) :
    ‖regVertex (2 * m) i + regVertex (2 * m) j‖ ≤
      2 *
        (Real.pi *
            ((m -
                min (Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)))
                  (2 * m - Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))) : ℕ) : ℝ) /
          ((2 * m : ℕ) : ℝ)) := by
  have hi_isLt : (i : ℕ) < 2 * m := i.isLt
  have hj_isLt : (j : ℕ) < 2 * m := j.isLt
  set d : ℕ := Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))
  set s : ℕ := min d (2 * m - d)
  set φ : ℝ := Real.pi * ((m - s : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)
  have hm_pos : 0 < m := by omega
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_le : s ≤ m := by dsimp only [s]; omega
  by_cases hsm : s = m
  · have hφ0 : φ = 0 := by dsimp only [φ]; simp [hsm]
    have hd_eq : d = m := by dsimp only [s] at hsm; omega
    have hji : (j : ℕ) = (i : ℕ) + m ∨ (i : ℕ) = (j : ℕ) + m := by
      dsimp only [d] at hd_eq
      omega
    rw [hφ0, mul_zero, norm_le_zero_iff]
    rcases hji with h1 | h2
    · have hi_lt : (i : ℕ) < m := by omega
      have harg : (⟨(i : ℕ) + m, by omega⟩ : Fin (2 * m)) = j := Fin.ext h1.symm
      have harg0 : (⟨(i : ℕ), hi_lt.trans (by omega)⟩ : Fin (2 * m)) = i := Fin.ext rfl
      have hneg := regVertex_add_half_eq_neg' (m := m) hi_lt
      rw [harg, harg0] at hneg
      rw [hneg, add_neg_cancel]
    · have hj_lt : (j : ℕ) < m := by omega
      have harg : (⟨(j : ℕ) + m, by omega⟩ : Fin (2 * m)) = i := Fin.ext h2.symm
      have harg0 : (⟨(j : ℕ), hj_lt.trans (by omega)⟩ : Fin (2 * m)) = j := Fin.ext rfl
      have hneg := regVertex_add_half_eq_neg' (m := m) hj_lt
      rw [harg, harg0] at hneg
      rw [hneg, neg_add_cancel]
  · have hs_lt : s < m := lt_of_le_of_ne hs_le hsm
    have hφ_le_pi2 : φ ≤ Real.pi / 2 := by
      dsimp only [φ]
      rw [div_le_div_iff₀ h2m_pos two_pos]
      have hk_le : ((m - s : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.sub_le m s)
      push_cast
      nlinarith [Real.pi_pos]
    set j' : Fin (2 * m) := ⟨((j : ℕ) + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
    have hj'_eq : regVertex (2 * m) j = -regVertex (2 * m) j' := by
      by_cases hj : (j : ℕ) < m
      · have hmod : ((j : ℕ) + m) % (2 * m) = (j : ℕ) + m := Nat.mod_eq_of_lt (by omega)
        have harg : (⟨(j : ℕ) + m, by omega⟩ : Fin (2 * m)) = j' := Fin.ext (by simp [j', hmod])
        have harg0 : (⟨(j : ℕ), hj.trans (by omega)⟩ : Fin (2 * m)) = j := Fin.ext rfl
        have hneg := regVertex_add_half_eq_neg' (m := m) hj
        rw [harg, harg0] at hneg
        rw [hneg, neg_neg]
      · set k : ℕ := (j : ℕ) - m
        have hk : k < m := by omega
        have hmod : ((j : ℕ) + m) % (2 * m) = k := by
          have : (j : ℕ) + m = k + 2 * m := by dsimp only [k]; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have harg : (⟨k + m, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp only [k]; omega)
        have harg0 : (⟨k, hk.trans (by omega)⟩ : Fin (2 * m)) = j' := Fin.ext (by simp [j', hmod])
        have hneg := regVertex_add_half_eq_neg' (m := m) hk
        rw [harg, harg0] at hneg
        exact hneg
    have hadd_eq : regVertex (2 * m) i + regVertex (2 * m) j =
        regVertex (2 * m) i - regVertex (2 * m) j' := by
      rw [hj'_eq, sub_eq_add_neg]
    rw [hadd_eq, norm_regVertex_sub_eq_two_cos]
    set d' : ℕ := Int.natAbs (((i : ℕ) : ℤ) - ((j' : ℕ) : ℤ))
    set s' : ℕ := min d' (2 * m - d')
    set φ' : ℝ := Real.pi * ((m - s' : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)
    have hj'_val : (j' : ℕ) = if (j : ℕ) < m then (j : ℕ) + m else (j : ℕ) - m := by
      dsimp only [j']
      split_ifs with hj
      · exact Nat.mod_eq_of_lt (by omega)
      · have : (j : ℕ) + m = ((j : ℕ) - m) + 2 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hs'_eq : s' = m - s := by
      dsimp only [s', d', s, d]
      split_ifs at hj'_val with hj <;> omega
    have hangle : Real.pi / 2 - φ' = φ := by
      dsimp only [φ', φ]
      rw [hs'_eq, Nat.cast_sub (Nat.sub_le m s), Nat.cast_sub hs_le]
      push_cast
      field_simp [h2m_pos.ne']
      ring
    have hcos_eq : Real.cos φ' = Real.sin (Real.pi / 2 - φ') :=
      (Real.sin_pi_div_two_sub φ').symm
    rw [hcos_eq, hangle]
    gcongr
    exact Real.sin_le (by dsimp only [φ]; positivity)

private lemma norm_erdosVectorField_sub_le_four_mul_angle {m : ℕ} (i j : Fin (2 * m)) :
    ‖erdosVectorField (regVertex (2 * m) i) - erdosVectorField (regVertex (2 * m) j)‖ ≤
      4 *
        (Real.pi *
            ((m -
                min (Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)))
                  (2 * m - Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))) : ℕ) : ℝ) /
          ((2 * m : ℕ) : ℝ)) := by
  rw [← erdosVectorField_neg (regVertex_ne_zero (2 * m) j)]
  calc
    ‖erdosVectorField (regVertex (2 * m) i) - erdosVectorField (-regVertex (2 * m) j)‖
        ≤ 2 * ‖regVertex (2 * m) i - -regVertex (2 * m) j‖ :=
          norm_erdosVectorField_sub_le (norm_regVertex _ _)
            (by rw [norm_neg]; exact norm_regVertex _ _)
    _ = 2 * ‖regVertex (2 * m) i + regVertex (2 * m) j‖ := by rw [sub_neg_eq_add]
    _ ≤ 2 *
          (2 *
            (Real.pi *
                ((m -
                    min (Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)))
                      (2 * m - Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))) : ℕ) : ℝ) /
              ((2 * m : ℕ) : ℝ))) := by
          gcongr
          exact norm_regVertex_add_le_two_mul_angle i j
    _ = 4 *
          (Real.pi *
              ((m -
                  min (Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)))
                    (2 * m - Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))) : ℕ) : ℝ) /
            ((2 * m : ℕ) : ℝ)) := by ring

private lemma flow_angle_ineq {m k : ℕ} (hm : 1000 ≤ m) (hk_pos : 1 ≤ k) (hk_lt : k < m)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ tLowerBound m) :
    4 * t * ((Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ)) / Real.pi) +
        4 * t ^ 2 * (Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ)) ^ 2 ≤
      Real.sin (Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ)) ^ 2 := by
  set φ : ℝ := Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
  have hφ_pos : 0 < φ := by
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  have hφ_lt_pi2 : φ < Real.pi / 2 := by
    dsimp only [φ]
    rw [div_lt_div_iff₀ h2m_pos two_pos]
    have hk_r : (k : ℝ) < m := by exact_mod_cast hk_lt
    push_cast
    nlinarith
  have hφ_div_pi : φ / Real.pi = (k : ℝ) / (2 * (m : ℝ)) := by
    dsimp only [φ]
    push_cast
    field_simp [hpi_ne, hm_pos.ne']
  have ht_ub : t ≤ Real.pi ^ 2 / (8 * (m : ℝ)) := ht.trans (tLowerBound_le m)
  by_cases hk16 : 16 ≤ k
  · have hk_r : (16 : ℝ) ≤ k := by exact_mod_cast hk16
    have hjordan : (2 / Real.pi) * φ ≤ Real.sin φ :=
      Real.mul_le_sin hφ_pos.le hφ_lt_pi2.le
    have hsin_sq : (4 / Real.pi ^ 2) * φ ^ 2 ≤ Real.sin φ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hjordan 2
      have h2 : ((2 / Real.pi) * φ) ^ 2 = (4 / Real.pi ^ 2) * φ ^ 2 := by ring
      linarith
    have ht_le_φ : t ≤ (Real.pi / 64) * φ := by
      calc
        t ≤ Real.pi ^ 2 / (8 * (m : ℝ)) := ht_ub
        _ = (Real.pi / 64) * (Real.pi * 16 / (2 * (m : ℝ))) := by
              field_simp [hm_pos.ne']
              ring
        _ ≤ (Real.pi / 64) * (Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ)) := by
              push_cast
              gcongr
    have hφ_le_2 : φ ≤ 2 := by linarith
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith
    have hterm1 : 4 * t * (φ / Real.pi) ≤ (1 / 16 : ℝ) * φ ^ 2 := by
      calc
        4 * t * (φ / Real.pi)
            ≤ 4 * ((Real.pi / 64) * φ) * (φ / Real.pi) := by gcongr
        _ = (1 / 16 : ℝ) * φ ^ 2 := by field_simp [hpi_ne]; ring
    have hterm2 : 4 * t ^ 2 * φ ^ 2 ≤ (1 / 16 : ℝ) * φ ^ 2 := by
      have ht_sq : t ^ 2 ≤ ((Real.pi / 64) * φ) ^ 2 :=
        pow_le_pow_left₀ ht0 ht_le_φ 2
      calc
        4 * t ^ 2 * φ ^ 2
            ≤ 4 * (((Real.pi / 64) * φ) ^ 2) * 2 ^ 2 := by gcongr
        _ = (Real.pi ^ 2 / 256) * φ ^ 2 := by ring
        _ ≤ (16 / 256 : ℝ) * φ ^ 2 := by gcongr
        _ = (1 / 16 : ℝ) * φ ^ 2 := by ring
    have h_rhs : (1 / 8 : ℝ) * φ ^ 2 ≤ (4 / Real.pi ^ 2) * φ ^ 2 := by
      have hfrac : (1 / 8 : ℝ) ≤ 4 / Real.pi ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hpi)]
        linarith
      gcongr
    linarith
  · have hk_le15 : (k : ℝ) ≤ 15 := by
      have : k ≤ 15 := by omega
      exact_mod_cast this
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    have hm_ge1000 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
    have hφ_le : φ ≤ 30 / (m : ℝ) := by
      dsimp only [φ]
      push_cast
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      have hpik : Real.pi * (k : ℝ) ≤ 60 := by nlinarith
      nlinarith
    have hsin_ge : φ - φ ^ 3 / 6 ≤ Real.sin φ := Real.sin_ge_sub_cube hφ_pos.le
    have hsin_lhs_nn : 0 ≤ φ - φ ^ 3 / 6 := by nlinarith [sq_nonneg φ]
    have hsin_sq : φ ^ 2 - φ ^ 4 / 3 ≤ Real.sin φ ^ 2 := by
      have h1 := pow_le_pow_left₀ hsin_lhs_nn hsin_ge 2
      have h2 : (φ - φ ^ 3 / 6) ^ 2 - (φ ^ 2 - φ ^ 4 / 3) = φ ^ 6 / 36 := by ring
      have h3 : 0 ≤ φ ^ 6 / 36 := by positivity
      linarith
    have hm3_pos : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
    have hm4_pos : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
    have hφ4_bound : φ ^ 4 / 3 ≤ 270 / (m : ℝ) ^ 3 := by
      have hφ4 : φ ^ 4 ≤ (30 / (m : ℝ)) ^ 4 := pow_le_pow_left₀ hφ_pos.le hφ_le 4
      calc
        φ ^ 4 / 3 ≤ (30 / (m : ℝ)) ^ 4 / 3 := by gcongr
        _ = 270000 / (m : ℝ) ^ 4 := by field_simp [hm_pos.ne']; ring
        _ ≤ 270 / (m : ℝ) ^ 3 := by
              rw [div_le_div_iff₀ hm4_pos hm3_pos]
              have h1 : 270000 * (m : ℝ) ^ 3 ≤ 270 * (m : ℝ) * (m : ℝ) ^ 3 := by
                gcongr
                linarith
              calc
                270000 * (m : ℝ) ^ 3 ≤ 270 * (m : ℝ) * (m : ℝ) ^ 3 := h1
                _ = 270 * (m : ℝ) ^ 4 := by ring
    have hterm1 : 4 * t * (φ / Real.pi) ≤ φ ^ 2 - 400 / (m : ℝ) ^ 3 := by
      rw [tLowerBound_def] at ht
      rw [hφ_div_pi]
      have hprod :
          4 * (Real.pi ^ 2 / (8 * (m : ℝ)) - 200 / (m : ℝ) ^ 2) * ((k : ℝ) / (2 * (m : ℝ))) =
            φ ^ 2 / (k : ℝ) - 400 * (k : ℝ) / (m : ℝ) ^ 3 := by
        dsimp only [φ]
        push_cast
        field_simp [hm_pos.ne', hpi_ne]
        ring
      have h1 : 4 * t * ((k : ℝ) / (2 * (m : ℝ))) ≤
          4 * (Real.pi ^ 2 / (8 * (m : ℝ)) - 200 / (m : ℝ) ^ 2) * ((k : ℝ) / (2 * (m : ℝ))) := by
        gcongr
      have hφ2_le : φ ^ 2 / (k : ℝ) ≤ φ ^ 2 := div_le_self (sq_nonneg φ) hk_ge1
      have hk_term : 400 / (m : ℝ) ^ 3 ≤ 400 * (k : ℝ) / (m : ℝ) ^ 3 := by
        gcongr
        nlinarith
      linarith
    have hterm2 : 4 * t ^ 2 * φ ^ 2 ≤ 15 / (m : ℝ) ^ 3 := by
      have ht_sq : t ^ 2 ≤ (Real.pi ^ 2 / (8 * (m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ ht0 ht_ub 2
      have hφ_sq : φ ^ 2 ≤ (30 / (m : ℝ)) ^ 2 := pow_le_pow_left₀ hφ_pos.le hφ_le 2
      have hpi4 : Real.pi ^ 4 ≤ 256 := by
        have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith
        nlinarith [sq_nonneg (Real.pi ^ 2)]
      calc
        4 * t ^ 2 * φ ^ 2
            ≤ 4 * (Real.pi ^ 2 / (8 * (m : ℝ))) ^ 2 * (30 / (m : ℝ)) ^ 2 := by gcongr
        _ = (225 / 4 : ℝ) * Real.pi ^ 4 / (m : ℝ) ^ 4 := by
              field_simp [hm_pos.ne']
              ring
        _ ≤ 14400 / (m : ℝ) ^ 4 := by
              gcongr
              linarith
        _ ≤ 15 / (m : ℝ) ^ 3 := by
              rw [div_le_div_iff₀ hm4_pos hm3_pos]
              have h1 : 14400 * (m : ℝ) ^ 3 ≤ 15 * (m : ℝ) * (m : ℝ) ^ 3 := by
                gcongr
                linarith
              calc
                14400 * (m : ℝ) ^ 3 ≤ 15 * (m : ℝ) * (m : ℝ) ^ 3 := h1
                _ = 15 * (m : ℝ) ^ 4 := by ring
    have hinv_pos : 0 < ((m : ℝ) ^ 3)⁻¹ := inv_pos.mpr hm3_pos
    have hrem : 270 / (m : ℝ) ^ 3 + 15 / (m : ℝ) ^ 3 ≤ 400 / (m : ℝ) ^ 3 := by
      have : 0 ≤ 115 / (m : ℝ) ^ 3 := by positivity
      linarith [show 400 / (m : ℝ) ^ 3 =
        270 / (m : ℝ) ^ 3 + 15 / (m : ℝ) ^ 3 + 115 / (m : ℝ) ^ 3 by ring]
    linarith

private lemma pairwise_dist_le_two_of_le_tLowerBound {m : ℕ} (hm : 1000 ≤ m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ tLowerBound m) (i j : Fin (2 * m)) :
    ‖flowVertex m t i - flowVertex m t j‖ ≤ 2 := by
  have hi_isLt : (i : ℕ) < 2 * m := i.isLt
  have hj_isLt : (j : ℕ) < 2 * m := j.isLt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := h2m_pos.ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  set d : ℕ := Int.natAbs (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))
  set s : ℕ := min d (2 * m - d)
  have hs_le : s ≤ m := by dsimp only [s]; omega
  by_cases hs0 : s = 0
  · have hij : i = j := by
      dsimp only [s, d] at hs0
      ext
      omega
    subst hij
    simp
  by_cases hsm : s = m
  · have hd_eq : d = m := by dsimp only [s] at hsm; omega
    have hji : (j : ℕ) = (i : ℕ) + m ∨ (i : ℕ) = (j : ℕ) + m := by
      dsimp only [d] at hd_eq
      omega
    rcases hji with h1 | h2
    · have hi_lt : (i : ℕ) < m := by omega
      have harg : (⟨(i : ℕ) + m, by omega⟩ : Fin (2 * m)) = j := Fin.ext h1.symm
      have harg0 : (⟨(i : ℕ), hi_lt.trans (by omega)⟩ : Fin (2 * m)) = i := Fin.ext rfl
      have hv := erdosVectorField_regVertex_add_half (m := m) hi_lt
      have hneg := regVertex_add_half_eq_neg' (m := m) hi_lt
      rw [harg, harg0] at hv hneg
      rw [flowVertex_def, flowVertex_def, hv, hneg]
      have hdiff : regVertex (2 * m) i + (t : ℂ) * erdosVectorField (regVertex (2 * m) i) -
          (-regVertex (2 * m) i + (t : ℂ) * erdosVectorField (regVertex (2 * m) i)) =
          (2 : ℂ) * regVertex (2 * m) i := by ring
      rw [hdiff, norm_mul, norm_regVertex]
      norm_num
    · have hj_lt : (j : ℕ) < m := by omega
      have harg : (⟨(j : ℕ) + m, by omega⟩ : Fin (2 * m)) = i := Fin.ext h2.symm
      have harg0 : (⟨(j : ℕ), hj_lt.trans (by omega)⟩ : Fin (2 * m)) = j := Fin.ext rfl
      have hv := erdosVectorField_regVertex_add_half (m := m) hj_lt
      have hneg := regVertex_add_half_eq_neg' (m := m) hj_lt
      rw [harg, harg0] at hv hneg
      rw [flowVertex_def, flowVertex_def, hv, hneg]
      have hdiff : -regVertex (2 * m) j + (t : ℂ) * erdosVectorField (regVertex (2 * m) j) -
          (regVertex (2 * m) j + (t : ℂ) * erdosVectorField (regVertex (2 * m) j)) =
          -(2 : ℂ) * regVertex (2 * m) j := by ring
      rw [hdiff, norm_mul, norm_neg, norm_regVertex]
      norm_num
  set k : ℕ := m - s
  have hk_pos : 1 ≤ k := by omega
  have hk_lt : k < m := by omega
  set φ : ℝ := Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ)
  have hφ_pos : 0 < φ := by
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  set r1 : ℝ := radialCoeff (regVertex (2 * m) i)
  set r2 : ℝ := radialCoeff (regVertex (2 * m) j)
  have hr_sum_le : r1 + r2 ≤ 4 * φ / Real.pi := by
    have hw_sum : (s : ℝ) ≤ (halfWeight m (i : ℕ) : ℝ) + (halfWeight m (j : ℕ) : ℝ) := by
      dsimp only [s, d]
      exact_mod_cast cyclicStep_le_halfWeight_add hi_isLt hj_isLt
    have harg_sum :
        2 * Real.pi * (s : ℝ) / ((2 * m : ℕ) : ℝ) ≤
          |Complex.arg (regVertex (2 * m) i)| + |Complex.arg (regVertex (2 * m) j)| := by
      rw [abs_arg_regVertex_eq_halfWeight, abs_arg_regVertex_eq_halfWeight, ← add_div, ← mul_add]
      gcongr
    have hs_eq : (s : ℝ) = (m : ℝ) - (k : ℝ) := by
      dsimp only [k]
      rw [Nat.cast_sub hs_le]
      ring
    dsimp only [r1, r2, radialCoeff, φ]
    rw [le_div_iff₀ hpi]
    have hlin : (1 - (2 / Real.pi) * |Complex.arg (regVertex (2 * m) i)| +
        (1 - (2 / Real.pi) * |Complex.arg (regVertex (2 * m) j)|)) * Real.pi =
        2 * Real.pi - 2 * (|Complex.arg (regVertex (2 * m) i)| +
          |Complex.arg (regVertex (2 * m) j)|) := by
      field_simp [hpi_ne]
      ring
    rw [hlin]
    have h2_arg : 4 * Real.pi * (s : ℝ) / ((2 * m : ℕ) : ℝ) ≤
        2 * (|Complex.arg (regVertex (2 * m) i)| + |Complex.arg (regVertex (2 * m) j)|) := by
      calc
        4 * Real.pi * (s : ℝ) / ((2 * m : ℕ) : ℝ)
            = 2 * (2 * Real.pi * (s : ℝ) / ((2 * m : ℕ) : ℝ)) := by ring
        _ ≤ 2 * (|Complex.arg (regVertex (2 * m) i)| +
              |Complex.arg (regVertex (2 * m) j)|) := by gcongr
    have htot : 2 * Real.pi - 4 * Real.pi * (s : ℝ) / ((2 * m : ℕ) : ℝ) =
        4 * Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ) := by
      rw [hs_eq]
      push_cast
      field_simp [h2m_ne]
      ring
    rw [← mul_div_assoc, ← mul_assoc]
    linarith
  have hdz_norm : ‖regVertex (2 * m) i - regVertex (2 * m) j‖ = 2 * Real.cos φ :=
    norm_regVertex_sub_eq_two_cos i j
  have hdv_norm :
      ‖erdosVectorField (regVertex (2 * m) i) - erdosVectorField (regVertex (2 * m) j)‖ ≤
        4 * φ :=
    norm_erdosVectorField_sub_le_four_mul_angle i j
  have hre_eq :
      ((regVertex (2 * m) i - regVertex (2 * m) j) *
        starRingEnd ℂ
          (erdosVectorField (regVertex (2 * m) i) -
            erdosVectorField (regVertex (2 * m) j))).re =
        ((r1 + r2) / 2) * ‖regVertex (2 * m) i - regVertex (2 * m) j‖ ^ 2 := by
    rw [erdosVectorField_eq_radialCoeff_mul (norm_regVertex _ _),
      erdosVectorField_eq_radialCoeff_mul (norm_regVertex _ _)]
    exact re_sub_mul_conj_radial_sub (norm_regVertex _ _) (norm_regVertex _ _) r1 r2
  have hcos_sq_le_one : Real.cos φ ^ 2 ≤ 1 := by
    nlinarith [Real.cos_le_one φ, Real.neg_one_le_cos φ]
  have hsq_le_four : ‖flowVertex m t i - flowVertex m t j‖ ^ 2 ≤ 4 := by
    rw [norm_flowVertex_sub_sq, hre_eq, hdz_norm]
    have hinner_le :
        2 * t * (((r1 + r2) / 2) * (2 * Real.cos φ) ^ 2) ≤
          16 * t * (φ / Real.pi) := by
      calc
        2 * t * (((r1 + r2) / 2) * (2 * Real.cos φ) ^ 2)
            = 4 * t * (r1 + r2) * Real.cos φ ^ 2 := by ring
        _ ≤ 4 * t * (4 * φ / Real.pi) * 1 := by
              have h1 : 4 * t * (r1 + r2) ≤ 4 * t * (4 * φ / Real.pi) := by gcongr
              have h2 : 0 ≤ 4 * t * (4 * φ / Real.pi) := by positivity
              nlinarith [sq_nonneg (Real.cos φ)]
        _ = 16 * t * (φ / Real.pi) := by ring
    have hv_sq_le :
        t ^ 2 *
            ‖erdosVectorField (regVertex (2 * m) i) -
              erdosVectorField (regVertex (2 * m) j)‖ ^ 2 ≤
          16 * t ^ 2 * φ ^ 2 := by
      have h1 :
          ‖erdosVectorField (regVertex (2 * m) i) -
              erdosVectorField (regVertex (2 * m) j)‖ ^ 2 ≤
            (4 * φ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdv_norm 2
      calc
        t ^ 2 *
            ‖erdosVectorField (regVertex (2 * m) i) -
              erdosVectorField (regVertex (2 * m) j)‖ ^ 2
            ≤ t ^ 2 * (4 * φ) ^ 2 := by gcongr
        _ = 16 * t ^ 2 * φ ^ 2 := by ring
    have hpyth : (2 * Real.cos φ) ^ 2 = 4 - 4 * Real.sin φ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    have hang := flow_angle_ineq hm hk_pos hk_lt ht0 ht
    linarith
  nlinarith [norm_nonneg (flowVertex m t i - flowVertex m t j)]

/-- For `m ≥ 1000` and `0 ≤ t ≤ tLowerBound m`, `rootFamilyPoly (flowVertex m t)` has root-set
diameter equal to `2`. -/
theorem polyRootDiam_flowVertex_eq_two {m : ℕ} (hm : 1000 ≤ m) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ tLowerBound m) :
    polyRootDiam (rootFamilyPoly (flowVertex m t)) = 2 := by
  refine (polyRootDiam_rootFamilyPoly_eq_iff (flowVertex m t) (by omega)).mpr ⟨?_, ?_⟩
  · exact pairwise_dist_le_two_of_le_tLowerBound hm ht0 ht
  · exact ⟨⟨0, by omega⟩, ⟨m, by omega⟩, norm_flowVertex_zero_sub_half (by omega) t⟩

/-- For `m ≥ 1000` and `c = (2 * m) * tLowerBound m`, `rootFamilyPoly (deformedVertex m c)` has
root-set diameter equal to `2`. -/
theorem polyRootDiam_deformedVertex_eq_two {m : ℕ} (hm : 1000 ≤ m) :
    polyRootDiam
        (rootFamilyPoly (deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m))) =
      2 := by
  have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hfun : deformedVertex m (((2 * m : ℕ) : ℝ) * tLowerBound m) =
      flowVertex m (tLowerBound m) := by
    ext j
    rw [← flowVertex_eq_deformedVertex, mul_div_cancel_left₀ _ h2m_ne]
  rw [hfun]
  exact polyRootDiam_flowVertex_eq_two hm (tLowerBound_pos hm).le le_rfl

end PairwiseDistance

end Papers.arxiv_2512_14251
