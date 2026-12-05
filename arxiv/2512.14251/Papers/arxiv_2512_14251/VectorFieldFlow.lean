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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2512_14251.Discriminant

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Radial-Push Construction and Piecewise-Linear Vector Field (`arXiv:2512.14251`)

This module formalizes the deformed configuration of Section 3.1 and the autonomous vector field
flow of Section 4.1 in Nat Sothanaphan, *An improved lower bound to Erdos' problem concerning
products of distances for fixed diameter* (`arXiv:2512.14251`):

1. **Radial-push configuration (`Section 3.1`)**: `pushAmount`, `deformedVertex`, and its explicit
   values on the first and second halves of `Fin (2 * m)`.
2. **Vector field and symmetries (`Section 4.1`)**: `erdosVectorField`, antipodal invariance
   `erdosVectorField_neg`, complex-conjugate equivariance `erdosVectorField_conj`, exact
   evaluation on `regVertex (2 * m)`, and exact agreement `flowVertex_eq_deformedVertex` between
   the linear flow `flowVertex m (c / (2 * m))` and `deformedVertex m c`.
3. **Uniform Lipschitz bound on the unit circle (`Section 4.1–4.2`)**:
   `norm_erdosVectorField_sub_le` (`‖v(z) - v(w)‖ ≤ 2 * ‖z - w‖` for `‖z‖ = ‖w‖ = 1`) and the
   uniform difference-quotient bound `norm_vertexRatio_le_two` (`‖ρ_{ij}‖ ≤ 2`).

## Main declarations

* `pushAmount`, `pushAmount_def`, `deformedVertex`, `deformedVertex_def`,
  `deformedVertex_lt`, `deformedVertex_add_half`.
* `erdosVectorField`, `erdosVectorField_def`, `erdosVectorField_neg`, `erdosVectorField_conj`,
  `erdosVectorField_regVertex_lt`, `erdosVectorField_regVertex_add_half`.
* `flowVertex`, `flowVertex_def`, `flowVertex_eq_deformedVertex`.
* `norm_erdosVectorField_sub_le`, `vertexRatio`, `vertexRatio_def`, `norm_vertexRatio_le_two`.

## Source correspondence

* `main.tex`, Section 3.1 (lines 79–92) and Section 4.1–4.2
  (lines 109–124).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate

namespace Papers.arxiv_2512_14251

section Construction

/-- Radial push amount `δ_k = c (1 / n - 4 k / n^2)` in the even-`n` construction. -/
noncomputable def pushAmount (n : ℕ) (c : ℝ) (k : ℕ) : ℝ :=
  c * (1 / (n : ℝ) - 4 * (k : ℝ) / (n : ℝ) ^ 2)

/-- Definitional unfolding of `pushAmount`. -/
theorem pushAmount_def (n : ℕ) (c : ℝ) (k : ℕ) :
    pushAmount n c k = c * (1 / (n : ℝ) - 4 * (k : ℝ) / (n : ℝ) ^ 2) :=
  rfl

/-- The `j`-th point of the deformed `2 * m`-point configuration with parameter `c`. -/
noncomputable def deformedVertex (m : ℕ) (c : ℝ) (j : Fin (2 * m)) : ℂ :=
  if h : (j : ℕ) < m then
    ((1 + pushAmount (2 * m) c (j : ℕ) : ℝ) : ℂ) * regVertex (2 * m) ⟨(j : ℕ), j.isLt⟩
  else
    -((1 - pushAmount (2 * m) c ((j : ℕ) - m) : ℝ) : ℂ) *
      regVertex (2 * m) ⟨(j : ℕ) - m, by omega⟩

/-- Definitional unfolding of `deformedVertex`. -/
theorem deformedVertex_def (m : ℕ) (c : ℝ) (j : Fin (2 * m)) :
    deformedVertex m c j =
      if h : (j : ℕ) < m then
        ((1 + pushAmount (2 * m) c (j : ℕ) : ℝ) : ℂ) * regVertex (2 * m) ⟨(j : ℕ), j.isLt⟩
      else
        -((1 - pushAmount (2 * m) c ((j : ℕ) - m) : ℝ) : ℂ) *
          regVertex (2 * m) ⟨(j : ℕ) - m, by omega⟩ :=
  rfl

/-- Evaluation of `deformedVertex m c` at index `k < m`. -/
theorem deformedVertex_lt {m : ℕ} (c : ℝ) {k : ℕ} (hk : k < m) :
    deformedVertex m c ⟨k, by omega⟩ =
      ((1 + pushAmount (2 * m) c k : ℝ) : ℂ) * regVertex (2 * m) ⟨k, by omega⟩ := by
  simp [deformedVertex_def, hk]

/-- Evaluation of `deformedVertex m c` at antipodal index `k + m` for `k < m`. -/
theorem deformedVertex_add_half {m : ℕ} (c : ℝ) {k : ℕ} (hk : k < m) :
    deformedVertex m c ⟨k + m, by omega⟩ =
      -((1 - pushAmount (2 * m) c k : ℝ) : ℂ) * regVertex (2 * m) ⟨k, by omega⟩ := by
  have hnot : ¬ (k + m < m) := by omega
  simp [deformedVertex_def, hnot]

end Construction

section VectorField

/-- The autonomous radial vector field `v(z) = (1 - (2 / π) |arg z|) (z / ‖z‖)`. -/
noncomputable def erdosVectorField (z : ℂ) : ℂ :=
  ((1 - (2 / Real.pi) * |Complex.arg z| : ℝ) : ℂ) * (z / (‖z‖ : ℂ))

/-- Definitional unfolding of `erdosVectorField`. -/
theorem erdosVectorField_def (z : ℂ) :
    erdosVectorField z = ((1 - (2 / Real.pi) * |Complex.arg z| : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) :=
  rfl

private lemma abs_arg_neg {z : ℂ} (hz : z ≠ 0) :
    |Complex.arg (-z)| = Real.pi - |Complex.arg z| := by
  have hle : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
  have hlt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  rcases lt_trichotomy 0 z.im with him_pos | him_zero | him_neg
  · have harg_pos : 0 < Complex.arg z := by
      by_contra hle0
      push Not at hle0
      have hsin : Real.sin (Complex.arg z) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 hlt.le
      have him_eq : z.im = ‖z‖ * Real.sin (Complex.arg z) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
        simp [Complex.exp_mul_I]
      nlinarith [norm_nonneg z]
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos,
      abs_of_nonpos (sub_nonpos.mpr hle), abs_of_pos harg_pos]
    ring
  · have hre_ne : z.re ≠ 0 := by
      intro hre
      apply hz
      exact Complex.ext hre him_zero.symm
    rcases lt_or_gt_of_ne hre_ne with hre_neg | hre_pos
    · have harg_pi : Complex.arg z = Real.pi :=
        Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him_zero.symm⟩
      have hneg_re : 0 ≤ (-z).re := by simp; linarith
      have hneg_im : (-z).im = 0 := by simp [← him_zero]
      have harg_neg0 : Complex.arg (-z) = 0 := Complex.arg_eq_zero_iff.mpr ⟨hneg_re, hneg_im⟩
      rw [harg_pi, harg_neg0, abs_zero, abs_of_pos Real.pi_pos, sub_self]
    · have harg_0 : Complex.arg z = 0 :=
        Complex.arg_eq_zero_iff.mpr ⟨hre_pos.le, him_zero.symm⟩
      have hneg_re : (-z).re < 0 := by simp [hre_pos]
      have hneg_im : (-z).im = 0 := by simp [← him_zero]
      have harg_negpi : Complex.arg (-z) = Real.pi :=
        Complex.arg_eq_pi_iff.mpr ⟨hneg_re, hneg_im⟩
      rw [harg_0, harg_negpi, abs_zero, abs_of_pos Real.pi_pos, sub_zero]
  · have harg_neg : Complex.arg z < 0 := Complex.arg_neg_iff.mpr him_neg
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg,
      abs_of_pos (by linarith), abs_of_neg harg_neg]
    ring

/-- Antipodal symmetry `v(-z) = v(z)` for every `z ≠ 0`. -/
theorem erdosVectorField_neg {z : ℂ} (hz : z ≠ 0) :
    erdosVectorField (-z) = erdosVectorField z := by
  rw [erdosVectorField_def, erdosVectorField_def, abs_arg_neg hz, norm_neg, neg_div]
  have hcoeff :
      ((1 - (2 / Real.pi) * (Real.pi - |Complex.arg z|) : ℝ) : ℂ) =
        -((1 - (2 / Real.pi) * |Complex.arg z| : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  rw [hcoeff, neg_mul_neg]

/-- Complex-conjugate equivariance `v(conj z) = conj (v(z))`. -/
theorem erdosVectorField_conj (z : ℂ) :
    erdosVectorField (starRingEnd ℂ z) = starRingEnd ℂ (erdosVectorField z) := by
  have habs_conj : |Complex.arg (starRingEnd ℂ z)| = |Complex.arg z| := by
    rw [Complex.arg_conj]
    split_ifs with hpi
    · rw [hpi, abs_of_pos Real.pi_pos]
    · exact abs_neg _
  rw [erdosVectorField_def, erdosVectorField_def, habs_conj, Complex.norm_conj, map_mul,
    map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]

private lemma arg_regVertex_lt {m k : ℕ} (hk : k < m) :
    Complex.arg (regVertex (2 * m) ⟨k, by omega⟩) =
      2 * Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ) := by
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / ((2 * m : ℕ) : ℝ)
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ h2m_pos]
    have hk_lt : (k : ℝ) < m := by exact_mod_cast hk
    push_cast
    nlinarith [Real.pi_pos]
  have hexp : regVertex (2 * m) ⟨k, by omega⟩ =
      Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by
    rw [regVertex_def]
    have harg : 2 * Real.pi * Complex.I * ((⟨k, by omega⟩ : Fin (2 * m)) : ℕ) / ↑(2 * m) =
        (θ : ℂ) * Complex.I := by
      dsimp only [θ]
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
  rw [hexp]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hθ_lt_pi.le⟩

/-- Evaluation of `erdosVectorField` at `regVertex (2 * m) ⟨k, _⟩` for `k < m`. -/
theorem erdosVectorField_regVertex_lt {m k : ℕ} (hk : k < m) :
    erdosVectorField (regVertex (2 * m) ⟨k, by omega⟩) =
      ((1 - 4 * (k : ℝ) / ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) * regVertex (2 * m) ⟨k, by omega⟩ := by
  have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [erdosVectorField_def, norm_regVertex, Complex.ofReal_one, div_one, arg_regVertex_lt hk,
    abs_of_nonneg (by positivity)]
  congr 3
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hpi h2m_ne) h2m_ne]
  ring

private lemma regVertex_add_half_eq_neg {m k : ℕ} (hk : k < m) :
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

/-- Evaluation of `erdosVectorField` at antipodal vertex `regVertex (2 * m) ⟨k + m, _⟩`. -/
theorem erdosVectorField_regVertex_add_half {m k : ℕ} (hk : k < m) :
    erdosVectorField (regVertex (2 * m) ⟨k + m, by omega⟩) =
      erdosVectorField (regVertex (2 * m) ⟨k, by omega⟩) := by
  rw [regVertex_add_half_eq_neg hk]
  exact erdosVectorField_neg (regVertex_ne_zero _ _)

/-- Linear flow `z_j(t) = z_j + t v(z_j)` starting from the regular `2 * m`-gon. -/
noncomputable def flowVertex (m : ℕ) (t : ℝ) (j : Fin (2 * m)) : ℂ :=
  regVertex (2 * m) j + (t : ℂ) * erdosVectorField (regVertex (2 * m) j)

/-- Definitional unfolding of `flowVertex`. -/
theorem flowVertex_def (m : ℕ) (t : ℝ) (j : Fin (2 * m)) :
    flowVertex m t j = regVertex (2 * m) j + (t : ℂ) * erdosVectorField (regVertex (2 * m) j) :=
  rfl

/-- At `t = c / (2 * m)`, `flowVertex m t` coincides identically with `deformedVertex m c`. -/
theorem flowVertex_eq_deformedVertex (m : ℕ) (c : ℝ) (j : Fin (2 * m)) :
    flowVertex m (c / ((2 * m : ℕ) : ℝ)) j = deformedVertex m c j := by
  by_cases hj : (j : ℕ) < m
  · have hj_eq : j = ⟨(j : ℕ), hj.trans (by omega)⟩ := Fin.ext rfl
    rw [hj_eq, flowVertex_def, erdosVectorField_regVertex_lt hj, deformedVertex_lt c hj,
      pushAmount_def]
    push_cast
    ring
  · set k : ℕ := (j : ℕ) - m
    have hk : k < m := by omega
    have hj_eq : j = ⟨k + m, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
    rw [hj_eq, flowVertex_def, erdosVectorField_regVertex_add_half hk,
      erdosVectorField_regVertex_lt hk, regVertex_add_half_eq_neg hk,
      deformedVertex_add_half c hk, pushAmount_def]
    push_cast
    ring

end VectorField

section Lipschitz

private lemma sin_half_abs_le_abs_sin_half {x δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_pi : δ ≤ Real.pi)
    (hδ1 : δ ≤ |x|) (hδ2 : |x| ≤ 2 * Real.pi - δ) :
    Real.sin (δ / 2) ≤ |Real.sin (x / 2)| := by
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_abs : |Real.sin (x / 2)| = Real.sin (|x| / 2) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg hx]))]
    · have hneg : x / 2 = -(|x| / 2) := by
        rw [abs_of_nonpos hx]
        ring
      rw [hneg, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  rw [hsin_abs]
  by_cases hmid : |x| / 2 ≤ Real.pi / 2
  · refine Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, hmid⟩ (by linarith)
  · push Not at hmid
    conv_rhs => rw [← Real.sin_pi_sub]
    refine Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma two_div_pi_mul_abs_arg_sub_le {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (2 / Real.pi) * |(|Complex.arg z| - |Complex.arg w|)| ≤ ‖z - w‖ := by
  set α : ℝ := Complex.arg z
  set β : ℝ := Complex.arg w
  set δ : ℝ := |(|α| - |β|)|
  have hα_rng : -Real.pi ≤ α ∧ α ≤ Real.pi := ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hβ_rng : -Real.pi ≤ β ∧ β ≤ Real.pi := ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
  have hδ_nonneg : 0 ≤ δ := abs_nonneg _
  have hδ_le : δ ≤ Real.pi := by
    dsimp only [δ]
    rw [abs_le]
    constructor <;> linarith [abs_nonneg α, abs_nonneg β,
      abs_le.mpr hα_rng, abs_le.mpr hβ_rng]
  have hz_exp : z = Complex.exp (Complex.I * (α : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  have hw_exp : w = Complex.exp (Complex.I * (β : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  have hnorm_zw : ‖z - w‖ = 2 * |Real.sin ((α - β) / 2)| := by
    rw [hz_exp, hw_exp]
    have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
        Complex.exp (Complex.I * (β : ℂ)) *
          (Complex.exp (Complex.I * (((α - β : ℝ) : ℂ))) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have hbound : δ ≤ |α - β| ∧ |α - β| ≤ 2 * Real.pi - δ := by
    refine ⟨abs_abs_sub_abs_le_abs_sub α β, ?_⟩
    dsimp only [δ]
    rcases le_total 0 α with hα0 | hα0 <;> rcases le_total 0 β with hβ0 | hβ0
    · rw [abs_of_nonneg hα0, abs_of_nonneg hβ0]
      rcases le_total α β with hab | hab
      · rw [abs_of_nonpos (by linarith : α - β ≤ 0)]
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ α - β)]
        linarith
    · rw [abs_of_nonneg hα0, abs_of_nonpos hβ0, abs_of_nonneg (by linarith : 0 ≤ α - β)]
      rcases le_total α (-β) with hab | hab
      · rw [abs_of_nonpos (by linarith : α - -β ≤ 0)]
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ α - -β)]
        linarith
    · rw [abs_of_nonpos hα0, abs_of_nonneg hβ0, abs_of_nonpos (by linarith : α - β ≤ 0)]
      rcases le_total (-α) β with hab | hab
      · rw [abs_of_nonpos (by linarith : -α - β ≤ 0)]
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ -α - β)]
        linarith
    · rw [abs_of_nonpos hα0, abs_of_nonpos hβ0]
      rcases le_total α β with hab | hab
      · rw [abs_of_nonpos (by linarith : α - β ≤ 0), abs_of_nonneg (by linarith : 0 ≤ -α - -β)]
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ α - β), abs_of_nonpos (by linarith : -α - -β ≤ 0)]
        linarith
  have hsin_ge : Real.sin (δ / 2) ≤ |Real.sin ((α - β) / 2)| :=
    sin_half_abs_le_abs_sin_half hδ_nonneg hδ_le hbound.1 hbound.2
  have hjordan := Real.mul_le_sin (by linarith : 0 ≤ δ / 2) (by linarith : δ / 2 ≤ Real.pi / 2)
  rw [hnorm_zw]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlin : (2 / Real.pi) * δ = 2 * ((2 / Real.pi) * (δ / 2)) := by
    field_simp [hpi]
  linarith

/-- On the unit circle, `erdosVectorField` is `2`-Lipschitz:
`‖erdosVectorField z - erdosVectorField w‖ ≤ 2 * ‖z - w‖`. -/
theorem norm_erdosVectorField_sub_le {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖erdosVectorField z - erdosVectorField w‖ ≤ 2 * ‖z - w‖ := by
  set rz : ℝ := 1 - (2 / Real.pi) * |Complex.arg z|
  set rw_ : ℝ := 1 - (2 / Real.pi) * |Complex.arg w|
  have hrz_le : |rz| ≤ 1 := by
    dsimp only [rz]
    rw [abs_le]
    have h1 : 0 ≤ (2 / Real.pi) * |Complex.arg z| := by positivity
    have h2 : (2 / Real.pi) * |Complex.arg z| ≤ 2 := by
      have harg : |Complex.arg z| ≤ Real.pi :=
        abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
      calc
        (2 / Real.pi) * |Complex.arg z| ≤ (2 / Real.pi) * Real.pi := by gcongr
        _ = 2 := by field_simp [Real.pi_ne_zero]
    constructor <;> linarith
  have hvz : erdosVectorField z = (rz : ℂ) * z := by
    rw [erdosVectorField_def, hz, Complex.ofReal_one, div_one]
  have hvw : erdosVectorField w = (rw_ : ℂ) * w := by
    rw [erdosVectorField_def, hw, Complex.ofReal_one, div_one]
  have hsplit : (rz : ℂ) * z - (rw_ : ℂ) * w =
      (rz : ℂ) * (z - w) + ((rz - rw_ : ℝ) : ℂ) * w := by
    push_cast
    ring
  have hdiff_r : |rz - rw_| ≤ ‖z - w‖ := by
    have heq : rz - rw_ = -((2 / Real.pi) * (|Complex.arg z| - |Complex.arg w|)) := by
      dsimp only [rz, rw_]
      ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    exact two_div_pi_mul_abs_arg_sub_le hz hw
  rw [hvz, hvw, hsplit]
  calc
    ‖(rz : ℂ) * (z - w) + ((rz - rw_ : ℝ) : ℂ) * w‖
        ≤ ‖(rz : ℂ) * (z - w)‖ + ‖((rz - rw_ : ℝ) : ℂ) * w‖ := norm_add_le _ _
    _ = |rz| * ‖z - w‖ + |rz - rw_| * ‖w‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 * ‖z - w‖ + ‖z - w‖ * 1 := by
          rw [hw]
          gcongr
    _ = 2 * ‖z - w‖ := by ring

/-- Difference quotient `ρ_{ij} = (v(z_i) - v(z_j)) / (z_i - z_j)` on the regular `2 * m`-gon. -/
noncomputable def vertexRatio (m : ℕ) (i j : Fin (2 * m)) : ℂ :=
  (erdosVectorField (regVertex (2 * m) i) - erdosVectorField (regVertex (2 * m) j)) /
    (regVertex (2 * m) i - regVertex (2 * m) j)

/-- Definitional unfolding of `vertexRatio`. -/
theorem vertexRatio_def (m : ℕ) (i j : Fin (2 * m)) :
    vertexRatio m i j =
      (erdosVectorField (regVertex (2 * m) i) - erdosVectorField (regVertex (2 * m) j)) /
        (regVertex (2 * m) i - regVertex (2 * m) j) :=
  rfl

/-- Uniform bound `‖ρ_{ij}‖ ≤ 2` independent of `m`, `i`, and `j`. -/
theorem norm_vertexRatio_le_two (m : ℕ) (i j : Fin (2 * m)) :
    ‖vertexRatio m i j‖ ≤ 2 := by
  rw [vertexRatio_def, norm_div]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : regVertex (2 * m) i - regVertex (2 * m) j ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hij (regVertex_injective (2 * m) h)
    have hpos : 0 < ‖regVertex (2 * m) i - regVertex (2 * m) j‖ := norm_pos_iff.mpr hne
    rw [div_le_iff₀ hpos]
    exact norm_erdosVectorField_sub_le (norm_regVertex _ _) (norm_regVertex _ _)

end Lipschitz

end Papers.arxiv_2512_14251
