module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changchi Huang, Jigen Peng, Yuchao Tang,
   "Hölder property of the resolvent of a monotone operator in Banach spaces",
   arXiv:2510.03774v1, https://arxiv.org/abs/2510.03774. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.NormedSpace.DualityMap

/-!
# Errata Witnesses and Sharp Repairs for `arxiv-2510.03774`

Formalizes the counterexamples and sharp repairs for Lemma `\label{keylem 1}` in Section 3 of
Changchi Huang, Jigen Peng, and Yuchao Tang, *"Hölder property of the resolvent of a monotone
operator in Banach spaces"* (`arXiv:2510.03774v1`).

As printed (`Holder_property_of_resolvent_of_a_monotone_operator_in_Banach_spaces_2_.tex`, lines
173–179), Lemma `\label{keylem 1}` asserts for every `x, y ∈ E` with `x ≠ y`, `x ≠ 0`, `y ≠ 0`:
`‖J(x) - J(y)‖ ≤ 2 * max ‖x‖ ‖y‖ * ρ_E(2 * ‖x/‖x‖ - y/‖y‖‖) / ‖x/‖x‖ - y/‖y‖‖`.
Two obstructions occur whenever `‖x‖ ≠ ‖y‖`:
1. Collinear vectors (`x = 1`, `y = 2` in `E = ℝ`): `x/‖x‖ = y/‖y‖`, so the denominator
   `‖x/‖x‖ - y/‖y‖‖` vanishes (`0 / 0` singularity) while `‖J(1) - J(2)‖ = 1 > 0`.
2. Non-collinear vectors (`x = !₂[1, 0]`, `y = !₂[9999/100010000, 200/100010000]` in
   `EuclideanSpace ℝ (Fin 2)`): `‖x/‖x‖ - y/‖y‖‖ = √(4/10001) > 0` strictly avoids division by
   zero, yet `‖J(x) - J(y)‖ = ‖x - y‖ ≥ 9999/10000` strictly exceeds
   `2 * max ‖x‖ ‖y‖ * ρ_E(2 * ‖x̂ - ŷ‖) / ‖x̂ - ŷ‖ ≤ 16 / √10001 < 9999/10000`.

This module also formalizes the supporting-functional inequality `\label{j inequal}` (line 183)
and proves the unit-sphere (`keylem_1_unit_sphere`), equal-norm (`keylem_1_norm_eq`), and repaired
two-radius (`keylem_1_general`) bounds directly.

## Main declarations

* `Papers.arxiv_2510_03774.exists_counterexample_keylem1_collinear`
* `Papers.arxiv_2510_03774.exists_counterexample_keylem1_noncollinear`
* `Papers.arxiv_2510_03774.supportingFunctional_apply_le_norm_add_sub`
* `Papers.arxiv_2510_03774.keylem_1_unit_sphere`
* `Papers.arxiv_2510_03774.keylem_1_norm_eq`
* `Papers.arxiv_2510_03774.keylem_1_general`

## Source correspondence

* Compiled TeX file `Holder_property_of_resolvent_of_a_monotone_operator_in_Banach_spaces_2_.tex`:
  - Eq. `\label{j inequal}` (lines 181–185): `supportingFunctional_apply_le_norm_add_sub`.
  - Lemma `\label{keylem 1}` (lines 173–209):
    counterexamples `exists_counterexample_keylem1_collinear`,
    `exists_counterexample_keylem1_noncollinear`; unit-sphere and sharp repairs
    `keylem_1_unit_sphere`, `keylem_1_norm_eq`, `keylem_1_general`.
-/

public section

namespace Papers.arxiv_2510_03774

open NormedSpace
open scoped InnerProductSpace

section KeyLemmaOneErrata

/-- Collinear nonzero distinct vectors (`x = 1`, `y = 2`) in the uniformly smooth Banach space `ℝ`
satisfy `x ≠ y`, `x ≠ 0`, `y ≠ 0`, yet `‖x‖⁻¹ • x - ‖y‖⁻¹ • y = 0` (making the angular denominator
zero) while `‖dualityMap ℝ x - dualityMap ℝ y‖ = 1`. -/
theorem exists_counterexample_keylem1_collinear :
    ∃ x y : ℝ, IsUniformlySmooth ℝ ∧ x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧
      ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = 0 ∧
      ‖dualityMap ℝ x - dualityMap ℝ y‖ = 1 := by
  refine ⟨1, 2, InnerProductSpace.isUniformlySmooth (H := ℝ), by norm_num, by norm_num, by norm_num,
    by simp, ?_⟩
  rw [← dualityMapP_two, ← dualityMapP_two, InnerProductSpace.dualityMapP_two_eq_toDual,
    InnerProductSpace.dualityMapP_two_eq_toDual, ← map_sub,
    (InnerProductSpace.toDual ℝ ℝ).norm_map]
  norm_num

/-- Non-collinear distinct vectors in the uniformly smooth Banach space `EuclideanSpace ℝ (Fin 2)`
satisfy `x ≠ y`, `x ≠ 0`, `y ≠ 0`, and `0 < ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖` (so no division by zero
occurs), yet `‖dualityMap ℝ x - dualityMap ℝ y‖` strictly exceeds
`2 * max ‖x‖ ‖y‖ * modulusOfSmoothness E (2 * ‖x̂ - ŷ‖) / ‖x̂ - ŷ‖`. -/
theorem exists_counterexample_keylem1_noncollinear :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      IsUniformlySmooth (EuclideanSpace ℝ (Fin 2)) ∧
      x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ 0 < ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ∧
      2 * max ‖x‖ ‖y‖ *
          modulusOfSmoothness (EuclideanSpace ℝ (Fin 2)) (2 * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖) /
          ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ <
        ‖dualityMap ℝ x - dualityMap ℝ y‖ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let x : E := !₂[1, 0]
  let y : E := !₂[9999 / 100010000, 200 / 100010000]
  have hx_norm : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x]
  have hy_norm : ‖y‖ = 1 / 10000 := by
    rw [EuclideanSpace.norm_eq]
    simp only [y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    rw [show (9999 / 100010000 : ℝ) ^ 2 + (200 / 100010000) ^ 2 = (1 / 10000 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx_norm
  have hy_ne : y ≠ 0 := fun h ↦ by simp [h] at hy_norm
  let u : E := ‖x‖⁻¹ • x
  let v : E := ‖y‖⁻¹ • y
  have hu : u = !₂[1, 0] := by simp [u, hx_norm, x]
  have hv : v = !₂[9999 / 10001, 200 / 10001] := by
    ext i
    change (‖y‖⁻¹ • y).ofLp i = (!₂[9999 / 10001, 200 / 10001] : E).ofLp i
    rw [hy_norm, PiLp.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [y] <;> norm_num
  have huv_sq : ‖u - v‖ ^ 2 = 4 / 10001 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, hu, hv, Real.norm_eq_abs, sq_abs]
    have h0 : (!₂[1, 0] - !₂[9999 / 10001, 200 / 10001] : E).ofLp 0 = 2 / 10001 := by
      rw [PiLp.sub_apply]; norm_num
    have h1 : (!₂[1, 0] - !₂[9999 / 10001, 200 / 10001] : E).ofLp 1 = -(200 / 10001) := by
      rw [PiLp.sub_apply]; norm_num
    change (!₂[1, 0] - !₂[9999 / 10001, 200 / 10001] : E).ofLp 0 ^ 2 +
        (!₂[1, 0] - !₂[9999 / 10001, 200 / 10001] : E).ofLp 1 ^ 2 = 4 / 10001
    rw [h0, h1]
    norm_num
  have huv_pos : 0 < ‖u - v‖ := by
    have hpos : 0 < ‖u - v‖ ^ 2 := by rw [huv_sq]; norm_num
    exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg (u - v)]
  have hxy_ne : x ≠ y := fun h ↦ by
    have := congrArg norm h
    rw [hx_norm, hy_norm] at this
    norm_num at this
  have hmax : max ‖x‖ ‖y‖ = 1 := by
    rw [hx_norm, hy_norm]
    norm_num
  have hsqrt_ineq : Real.sqrt (1 + 4 * (4 / 10001 : ℝ)) - 1 ≤ 4 * (4 / 10001 : ℝ) := by
    have h1 : 1 ≤ Real.sqrt (1 + 4 * (4 / 10001 : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      norm_num
    have hsq : Real.sqrt (1 + 4 * (4 / 10001 : ℝ)) ^ 2 = 1 + 4 * (4 / 10001 : ℝ) := by
      rw [Real.sq_sqrt (by norm_num)]
    nlinarith
  have hmod_le : modulusOfSmoothness E (2 * ‖u - v‖) ≤ 4 * ‖u - v‖ ^ 2 := by
    have h1 := InnerProductSpace.modulusOfSmoothness_le ℝ (H := E) (2 * ‖u - v‖)
    have h2 : (2 * ‖u - v‖) ^ 2 = 4 * (4 / 10001 : ℝ) := by
      calc
        (2 * ‖u - v‖) ^ 2 = 4 * ‖u - v‖ ^ 2 := by ring
        _ = 4 * (4 / 10001 : ℝ) := by rw [huv_sq]
    rw [h2] at h1
    rw [huv_sq]
    linarith [hsqrt_ineq]
  have hrhs_le : 2 * max ‖x‖ ‖y‖ * modulusOfSmoothness E (2 * ‖u - v‖) / ‖u - v‖ ≤
      8 * ‖u - v‖ := by
    rw [hmax, mul_one]
    have hmul : 2 * modulusOfSmoothness E (2 * ‖u - v‖) ≤ 2 * (4 * ‖u - v‖ ^ 2) := by linarith
    calc
      2 * modulusOfSmoothness E (2 * ‖u - v‖) / ‖u - v‖
          ≤ (2 * (4 * ‖u - v‖ ^ 2)) / ‖u - v‖ := div_le_div_of_nonneg_right hmul huv_pos.le
      _ = 8 * ‖u - v‖ := by field_simp [huv_pos.ne']; ring
  have hupper : 8 * ‖u - v‖ < 9999 / 10000 := by
    have hsq : (8 * ‖u - v‖) ^ 2 < (9999 / 10000 : ℝ) ^ 2 := by
      calc
        (8 * ‖u - v‖) ^ 2 = 64 * ‖u - v‖ ^ 2 := by ring
        _ = 64 * (4 / 10001 : ℝ) := by rw [huv_sq]
        _ < (9999 / 10000 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg (u - v)]
  have hJ_ge : (9999 / 10000 : ℝ) ≤ ‖dualityMap ℝ x - dualityMap ℝ y‖ := by
    have hJ_eq : ‖dualityMap ℝ x - dualityMap ℝ y‖ = ‖x - y‖ := by
      rw [← dualityMapP_two, ← dualityMapP_two, InnerProductSpace.dualityMapP_two_eq_toDual,
        InnerProductSpace.dualityMapP_two_eq_toDual, ← map_sub,
        (InnerProductSpace.toDual ℝ E).norm_map]
    have hxy_ge : (9999 / 10000 : ℝ) ≤ ‖x - y‖ := by
      calc
        (9999 / 10000 : ℝ) = ‖x‖ - ‖y‖ := by rw [hx_norm, hy_norm]; norm_num
        _ ≤ |‖x‖ - ‖y‖| := le_abs_self _
        _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    linarith [hJ_eq]
  refine ⟨x, y, InnerProductSpace.isUniformlySmooth (H := E), hxy_ne, hx_ne, hy_ne, huv_pos, ?_⟩
  change 2 * max ‖x‖ ‖y‖ * modulusOfSmoothness E (2 * ‖u - v‖) / ‖u - v‖ <
    ‖dualityMap ℝ x - dualityMap ℝ y‖
  linarith [hrhs_le, hupper, hJ_ge]

/-- In a real smooth normed space `E`, for every nonzero `u : E` and every `v : E`, the supporting
unit functional `j(u) = dualityMap ℝ (‖u‖⁻¹ • u)` satisfies `(j(u)) v ≤ ‖u + v‖ - ‖u‖`. -/
theorem supportingFunctional_apply_le_norm_add_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsSmoothNorm E] {u : E} (hu : u ≠ 0) (v : E) :
    dualityMap ℝ (‖u‖⁻¹ • u) v ≤ ‖u + v‖ - ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let j := dualityMap ℝ (‖u‖⁻¹ • u)
  have hj_norm : ‖j‖ = 1 := by
    simp [j, norm_dualityMap, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne']
  have hj_u : j u = ‖u‖ := by
    have hu_eq : u = ‖u‖ • (‖u‖⁻¹ • u) := by
      rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    calc
      j u = j (‖u‖ • (‖u‖⁻¹ • u)) := by conv_lhs => rw [hu_eq]
      _ = ‖u‖ * j (‖u‖⁻¹ • u) := by rw [map_smul, smul_eq_mul]
      _ = ‖u‖ * ‖‖u‖⁻¹ • u‖ ^ 2 := by
        simpa [j] using congrArg (‖u‖ * ·) (dualityMap_apply_self (𝕜 := ℝ) (‖u‖⁻¹ • u))
      _ = ‖u‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne', one_pow, mul_one]
  have hle : j (u + v) ≤ ‖u + v‖ :=
    (le_abs_self _).trans (by simpa [hj_norm] using j.le_opNorm (u + v))
  rw [map_add, hj_u] at hle
  linarith

/-- For unit vectors `u, v : E` with `0 < ‖u - v‖` in a smooth real normed space `E`,
`‖dualityMap ℝ u - dualityMap ℝ v‖ ≤ 2 * modulusOfSmoothness E (2 * ‖u - v‖) / ‖u - v‖`. -/
theorem keylem_1_unit_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 0 < ‖u - v‖) :
    ‖dualityMap ℝ u - dualityMap ℝ v‖ ≤
      2 * modulusOfSmoothness E (2 * ‖u - v‖) / ‖u - v‖ := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
  let f : StrongDual ℝ E := dualityMap ℝ u
  let g : StrongDual ℝ E := dualityMap ℝ v
  have hf_eq : dualityMap ℝ (‖u‖⁻¹ • u) = f := by simp [f, hu]
  have hg_eq : dualityMap ℝ (‖v‖⁻¹ • v) = g := by simp [g, hv]
  set r : ℝ := ‖u - v‖
  let B : ℝ := 2 * modulusOfSmoothness E (2 * r) / r
  have hB : 0 ≤ B := div_nonneg
    (mul_nonneg zero_le_two (modulusOfSmoothness_nonneg E (2 * r))) huv.le
  have hdir : ∀ z : E, ‖z‖ ≤ r → (g - f) z ≤ 2 * modulusOfSmoothness E (2 * r) := by
    intro z hz
    have h1 : g z ≤ ‖v + z‖ - 1 := by
      have hsub := supportingFunctional_apply_le_norm_add_sub hv_ne z
      rwa [hg_eq, hv] at hsub
    have h2 : f (u - v - z) ≤ ‖2 • u - v - z‖ - 1 := by
      have hsub := supportingFunctional_apply_le_norm_add_sub hu_ne (u - v - z)
      rw [hf_eq, hu] at hsub
      simpa [two_smul, add_sub_assoc, add_assoc] using hsub
    have hf_sub : -f z = f (u - v - z) - f (u - v) := by
      rw [map_sub]
      ring
    have hf_uv : 0 ≤ f (u - v) := by
      have hfnorm : ‖f‖ = 1 := by simp [f, hu]
      have hfu : f u = 1 := by simp [f, hu]
      have hfv : f v ≤ 1 := (le_abs_self _).trans (by simpa [hfnorm, hv] using f.le_opNorm v)
      rw [map_sub, hfu]
      linarith
    let w : E := (v - u) + z
    have hw_norm : ‖w‖ ≤ 2 * r := by
      calc
        ‖w‖ ≤ ‖v - u‖ + ‖z‖ := norm_add_le _ _
        _ = r + ‖z‖ := by rw [norm_sub_rev]
        _ ≤ 2 * r := by linarith
    have hw1 : v + z = u + w := by dsimp [w]; abel
    have hw2 : 2 • u - v - z = u - w := by dsimp [w]; rw [two_smul]; abel
    have hmod := le_modulusOfSmoothness E (τ := 2 * r) (x := u) (y := (2 * r)⁻¹ • w)
      hu.le (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
          inv_mul_le_iff₀ (by linarith), mul_one]
        exact hw_norm)
    have hsmul_w : (2 * r) • ((2 * r)⁻¹ • w) = w := by
      rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
    rw [hsmul_w] at hmod
    rw [hw1] at h1
    rw [hw2] at h2
    rw [sub_apply]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound (f - g) hB fun w ↦ ?_
  by_cases hw0 : ‖w‖ = 0
  · have hfg0 : (f - g) w = 0 := by
      have hle : |(f - g) w| ≤ 0 := by
        simpa [Real.norm_eq_abs, hw0] using (f - g).le_opNorm w
      exact abs_nonpos_iff.mp hle
    rw [hfg0, norm_zero]
    exact mul_nonneg hB (norm_nonneg w)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    let z : E := (r / ‖w‖) • w
    have hz_norm : ‖z‖ = r := by
      dsimp [z]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg huv.le hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne']
    have hneg_le : (g - f) z ≤ 2 * modulusOfSmoothness E (2 * r) := hdir z hz_norm.le
    have hpos_le : (g - f) (-z) ≤ 2 * modulusOfSmoothness E (2 * r) :=
      hdir (-z) (by simpa [norm_neg] using hz_norm.le)
    have habs : |(f - g) z| ≤ 2 * modulusOfSmoothness E (2 * r) := by
      rw [abs_le]
      have hfg_neg : (f - g) z = -(g - f) z := by simp only [sub_apply]; ring
      have hgf_neg : (g - f) (-z) = (f - g) z := by simp only [sub_apply, map_neg]; ring
      constructor <;> linarith
    have hw_eq : (f - g) w = (‖w‖ / r) * (f - g) z := by
      have h1 : w = (‖w‖ / r) • z := by
        dsimp [z]
        rw [smul_smul]
        have hc : ‖w‖ / r * (r / ‖w‖) = 1 := by field_simp [huv.ne', hw_pos.ne']
        rw [hc, one_smul]
      conv_lhs => rw [h1, map_smul, smul_eq_mul]
    rw [Real.norm_eq_abs, hw_eq, abs_mul, abs_of_pos (div_pos hw_pos huv)]
    calc
      ‖w‖ / r * |(f - g) z| ≤ ‖w‖ / r * (2 * modulusOfSmoothness E (2 * r)) :=
        mul_le_mul_of_nonneg_left habs (div_nonneg hw_pos.le huv.le)
      _ = B * ‖w‖ := by dsimp [B]; ring

/-- For nonzero `x, y : E` in a smooth real normed space `E` with distinct unit directions
`‖x‖⁻¹ • x ≠ ‖y‖⁻¹ • y`, adding the radial difference `|‖x‖ - ‖y‖|` and scaling the angular
term by `min ‖x‖ ‖y‖` bounds `‖dualityMap ℝ x - dualityMap ℝ y‖`. -/
theorem keylem_1_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hdir : ‖x‖⁻¹ • x ≠ ‖y‖⁻¹ • y) :
    ‖dualityMap ℝ x - dualityMap ℝ y‖ ≤
      2 * min ‖x‖ ‖y‖ * modulusOfSmoothness E (2 * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖) /
        ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ + |‖x‖ - ‖y‖| := by
  have hsym : ∀ a b : E, a ≠ 0 → b ≠ 0 → ‖a‖ ≤ ‖b‖ → ‖a‖⁻¹ • a ≠ ‖b‖⁻¹ • b →
      ‖dualityMap ℝ a - dualityMap ℝ b‖ ≤
        2 * ‖a‖ * modulusOfSmoothness E (2 * ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖) /
          ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ + (‖b‖ - ‖a‖) := by
    intro a b ha hb hab hdir'
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    let u : E := ‖a‖⁻¹ • a
    let v : E := ‖b‖⁻¹ • b
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
    have hv : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), inv_mul_cancel₀ hb_pos.ne']
    have ha_eq : a = ‖a‖ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
    have hb_eq : b = ‖b‖ • v := by
      dsimp [v]
      rw [smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]
    have hJa : dualityMap ℝ a = ‖a‖ • dualityMap ℝ u := by
      conv_lhs => rw [ha_eq]
      rw [dualityMap_smul, star_trivial]
    have hJb : dualityMap ℝ b = ‖b‖ • dualityMap ℝ v := by
      conv_lhs => rw [hb_eq]
      rw [dualityMap_smul, star_trivial]
    have hdecomp : dualityMap ℝ a - dualityMap ℝ b =
        ‖a‖ • (dualityMap ℝ u - dualityMap ℝ v) + (‖a‖ - ‖b‖) • dualityMap ℝ v := by
      rw [hJa, hJb, smul_sub, sub_smul]
      abel
    have hnorm_Jv : ‖dualityMap ℝ v‖ = 1 := by rw [norm_dualityMap, hv]
    have hsph := keylem_1_unit_sphere hu hv (norm_pos_iff.mpr (sub_ne_zero.mpr hdir'))
    calc
      ‖dualityMap ℝ a - dualityMap ℝ b‖
          = ‖‖a‖ • (dualityMap ℝ u - dualityMap ℝ v) +
              (‖a‖ - ‖b‖) • dualityMap ℝ v‖ := by rw [hdecomp]
      _ ≤ ‖‖a‖ • (dualityMap ℝ u - dualityMap ℝ v)‖ +
            ‖(‖a‖ - ‖b‖) • dualityMap ℝ v‖ := norm_add_le _ _
      _ = ‖a‖ * ‖dualityMap ℝ u - dualityMap ℝ v‖ + |‖a‖ - ‖b‖| := by
        rw [norm_smul, Real.norm_of_nonneg ha_pos.le, norm_smul, Real.norm_eq_abs, hnorm_Jv,
          mul_one]
      _ ≤ ‖a‖ * (2 * modulusOfSmoothness E (2 * ‖u - v‖) / ‖u - v‖) + (‖b‖ - ‖a‖) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
        gcongr
      _ = 2 * ‖a‖ * modulusOfSmoothness E (2 * ‖u - v‖) / ‖u - v‖ + (‖b‖ - ‖a‖) := by ring
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact hsym x y hx hy hxy hdir
  · rw [min_eq_right hyx, norm_sub_rev (dualityMap ℝ x), norm_sub_rev (‖x‖⁻¹ • x),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hsym y x hy hx hyx hdir.symm

/-- For distinct equal-norm vectors `‖x‖ = ‖y‖`, `x ≠ y` in a smooth real normed space `E`,
the radial difference vanishes and `‖dualityMap ℝ x - dualityMap ℝ y‖` is bounded by
`2 * ‖x‖ * modulusOfSmoothness E (2 * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖) / ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖`. -/
theorem keylem_1_norm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]
    {x y : E} (hnorm : ‖x‖ = ‖y‖) (hne : x ≠ y) :
    ‖dualityMap ℝ x - dualityMap ℝ y‖ ≤
      2 * ‖x‖ * modulusOfSmoothness E (2 * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖) /
        ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hy0 : y = 0 := norm_eq_zero.mp (by simpa using hnorm.symm)
    exact hne hy0.symm
  have hy0 : y ≠ 0 := by
    rintro rfl
    have hx0' : x = 0 := norm_eq_zero.mp (by simpa using hnorm)
    exact hx0 hx0'
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hdir : ‖x‖⁻¹ • x ≠ ‖y‖⁻¹ • y := by
    intro h
    apply hne
    calc
      x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      _ = ‖y‖ • (‖y‖⁻¹ • y) := by rw [h, hnorm]
      _ = y := by rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hy0).ne', one_smul]
  have h := keylem_1_general hx0 hy0 hdir
  simpa [hnorm] using h

end KeyLemmaOneErrata

end Papers.arxiv_2510_03774
