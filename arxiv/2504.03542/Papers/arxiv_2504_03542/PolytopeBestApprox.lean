module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, Grzegorz Lewicki, "$2$-strong
   uniqueness of a best approximation and of minimal projections in complex polytope norms and
   their duals", arXiv:2504.03542, https://arxiv.org/abs/2504.03542, DOI:
   https://doi.org/10.1016/j.jat.2025.106245. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.StrongUniqueness
public import Papers.arxiv_2504_03542.PolytopeNorms

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Best Approximation and $2$-Strong Uniqueness in Complex Polytope Norms and $\ell_1^n$

Formalization of Section 3b (`2StrongUniquenessJATSource.tex`, lines 297–470) of Kobos and
Lewicki: complex modulus bounds (`ineqcompl`, `ineqcompl_eq_iff`, `ineqcompl_eq_imp_im`,
`ineqcompl_eq_imp`, `ineqcompl2`, `ineqcompl2_abs`), best approximation characterizations
(`lemchar_*`), localization (`lemcompact`), $2$-strong and $1$-strong uniqueness in $\ell_1^n$
(`twrl1`, `twrl1_one_iff_criticalSphere_empty`), and sharpness for $n \ge 4$ (`l1Example_*`).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2504_03542

open Set Metric Finset

public section

/-! ### Complex modulus inequalities -/
private lemma star_div_norm_norm {x : ℂ} (hx : x ≠ 0) : ‖star x / (‖x‖ : ℂ)‖ = 1 := by
  rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hx)]
private lemma star_div_norm_mul_self {x : ℂ} (hx : x ≠ 0) :
    (star x / (‖x‖ : ℂ)) * x = (‖x‖ : ℂ) := by
  have hnx : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  rw [div_mul_eq_mul_div, mul_comm (star x) x, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]; push_cast; field_simp [hnx]
private lemma star_div_norm_mul_re (x y : ℂ) :
    ((star x / (‖x‖ : ℂ)) * y).re = (star x * y).re / ‖x‖ := by
  rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
private lemma star_div_norm_mul_im (x y : ℂ) :
    ((star x / (‖x‖ : ℂ)) * y).im = (star x * y).im / ‖x‖ := by
  rw [div_mul_eq_mul_div, Complex.div_ofReal_im]
private lemma norm_sub_eq_norm_ofReal_sub {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    ‖x - y‖ = ‖(‖x‖ : ℂ) - (star x / (‖x‖ : ℂ)) * y‖ := by
  rw [← one_mul ‖x - y‖, ← star_div_norm_norm hx, ← norm_mul, mul_sub, star_div_norm_mul_self hx]
private lemma exists_norm_one_mul_eq_norm (z : ℂ) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  · exact ⟨star z / (‖z‖ : ℂ), star_div_norm_norm hz, star_div_norm_mul_self hz⟩
private lemma norm_sub_smul_le_quad {z : ℂ} (hz : z ≠ 0) (w : ℂ) (t : ℝ) :
    ‖z - (t : ℂ) * w‖ ≤ ‖z‖ - t * (star z * w).re / ‖z‖ + t ^ 2 * ‖w‖ ^ 2 / (2 * ‖z‖) := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : ‖z - (t : ℂ) * w‖ ^ 2 = ‖z‖ ^ 2 - 2 * t * (star z * w).re + t ^ 2 * ‖w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  have hle : 2 * ‖z‖ * ‖z - (t : ℂ) * w‖ ≤ ‖z‖ ^ 2 + ‖z - (t : ℂ) * w‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z‖ - ‖z - (t : ℂ) * w‖)]
  rw [show ‖z‖ - t * (star z * w).re / ‖z‖ + t ^ 2 * ‖w‖ ^ 2 / (2 * ‖z‖) =
      (‖z‖ ^ 2 + (‖z‖ ^ 2 - 2 * t * (star z * w).re + t ^ 2 * ‖w‖ ^ 2)) / (2 * ‖z‖) by
    field_simp [hnz.ne']; ring, le_div_iff₀ (by positivity)]; linarith
/-- First-order lower bound on `‖x - y‖` for complex numbers `x ≠ 0` and `y`. -/
theorem ineqcompl {x : ℂ} (hx : x ≠ 0) (y : ℂ) : ‖x‖ - (star x * y).re / ‖x‖ ≤ ‖x - y‖ := by
  rw [norm_sub_eq_norm_ofReal_sub hx y, ← star_div_norm_mul_re]
  simpa [Complex.sub_re, Complex.ofReal_re] using
    Complex.re_le_norm ((‖x‖ : ℂ) - (star x / (‖x‖ : ℂ)) * y)
/-- Necessary and sufficient condition for equality in `ineqcompl`. -/
theorem ineqcompl_eq_iff {x y : ℂ} (hx : x ≠ 0) :
    ‖x - y‖ = ‖x‖ - (star x * y).re / ‖x‖ ↔
      (star x * y).im = 0 ∧ (star x * y).re ≤ ‖x‖ ^ 2 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx; let w : ℂ := (‖x‖ : ℂ) - (star x / (‖x‖ : ℂ)) * y
  have hw_re : w.re = ‖x‖ - (star x * y).re / ‖x‖ := by
    change ((‖x‖ : ℂ) - (star x / (‖x‖ : ℂ)) * y).re = _
    rw [Complex.sub_re, Complex.ofReal_re, star_div_norm_mul_re]
  have hw_im : w.im = -(star x * y).im / ‖x‖ := by
    change ((‖x‖ : ℂ) - (star x / (‖x‖ : ℂ)) * y).im = _
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, star_div_norm_mul_im, neg_div]
  refine ⟨fun heq ↦ ?_, fun ⟨him, hre⟩ ↦ ?_⟩
  · have hw_norm : ‖w‖ = w.re := by
      change ‖(‖x‖ : ℂ) - (star x / (‖x‖ : ℂ)) * y‖ = w.re
      rw [← norm_sub_eq_norm_ofReal_sub hx y, heq, hw_re]
    have hw_sq : w.re * w.re + w.im * w.im = w.re ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw_norm]
    have hw_im0 : w.im = 0 := by nlinarith [sq_nonneg w.im]
    rw [hw_im, div_eq_zero_iff, neg_eq_zero] at hw_im0
    have hnn : 0 ≤ ‖x‖ - (star x * y).re / ‖x‖ := heq ▸ norm_nonneg (x - y)
    rw [sub_nonneg, div_le_iff₀ hnx] at hnn; exact ⟨hw_im0.resolve_right hnx.ne', by nlinarith⟩
  · have hw_im0 : w.im = 0 := by rw [hw_im, him, neg_zero, zero_div]
    have hw_nn : 0 ≤ w.re := by rw [hw_re, sub_nonneg, div_le_iff₀ hnx]; nlinarith
    rw [norm_sub_eq_norm_ofReal_sub hx y,
      show (‖x‖ : ℂ) - (star x / (‖x‖ : ℂ)) * y = w from rfl,
      Complex.ext (z := w) (w := (w.re : ℂ)) rfl (by simp [hw_im0]), Complex.norm_real,
      Real.norm_of_nonneg hw_nn, hw_re]
/-- If equality holds in `ineqcompl`, then `(star x * y).im = 0`. -/
theorem ineqcompl_eq_imp_im {x y : ℂ} (hx : x ≠ 0)
    (heq : ‖x - y‖ = ‖x‖ - (star x * y).re / ‖x‖) : (star x * y).im = 0 :=
  ((ineqcompl_eq_iff hx).mp heq).1
/-- If equality holds in `ineqcompl`, then `(star x / ‖x‖ * y).im = 0`. -/
theorem ineqcompl_eq_imp {x y : ℂ} (hx : x ≠ 0)
    (heq : ‖x - y‖ = ‖x‖ - (star x * y).re / ‖x‖) : (star x / (‖x‖ : ℂ) * y).im = 0 := by
  rw [star_div_norm_mul_im, ineqcompl_eq_imp_im hx heq, zero_div]
/-- Quantitative quadratic refinement of `ineqcompl` when `‖t * y‖ ≤ ‖x‖ / 2`. -/
theorem ineqcompl2 {x y : ℂ} (hx : x ≠ 0) {t : ℝ} (ht : ‖(t : ℂ) * y‖ ≤ ‖x‖ / 2) :
    ‖x‖ - t * (star x * y).re / ‖x‖ + t ^ 2 * (star x * y).im ^ 2 / (4 * ‖x‖ ^ 3) ≤
      ‖x - (t : ℂ) * y‖ := by
  let r : ℝ := ‖x‖; have hr : 0 < r := norm_pos_iff.mpr hx
  let z : ℂ := (star x / (‖x‖ : ℂ)) * y
  have htz : ‖(t : ℂ) * z‖ ≤ r / 2 := by
    change ‖(t : ℂ) * ((star x / (‖x‖ : ℂ)) * y)‖ ≤ r / 2
    rw [norm_mul, norm_mul, star_div_norm_norm hx, one_mul, ← norm_mul]; exact ht
  let u : ℝ := ((t : ℂ) * z).re; let v : ℝ := ((t : ℂ) * z).im
  have hu_ge : -(r / 2) ≤ u := neg_le_of_abs_le ((Complex.abs_re_le_norm ((t : ℂ) * z)).trans htz)
  have hv_sq : v ^ 2 ≤ (r / 2) ^ 2 := sq_le_sq.mpr
    (((Complex.abs_im_le_norm ((t : ℂ) * z)).trans htz).trans_eq (abs_of_pos (half_pos hr)).symm)
  have hu_eq : u = t * (star x * y).re / r := by
    change ((t : ℂ) * ((star x / (‖x‖ : ℂ)) * y)).re = _
    rw [Complex.re_ofReal_mul, star_div_norm_mul_re, mul_div_assoc]
  have hv_eq : v ^ 2 = t ^ 2 * (star x * y).im ^ 2 / r ^ 2 := by
    have hv1 : v = t * ((star x * y).im / r) := by
      change ((t : ℂ) * ((star x / (‖x‖ : ℂ)) * y)).im = _
      rw [Complex.im_ofReal_mul, star_div_norm_mul_im]
    rw [hv1]; field_simp [hr.ne']
  rw [show ‖x‖ - t * (star x * y).re / ‖x‖ + t ^ 2 * (star x * y).im ^ 2 / (4 * ‖x‖ ^ 3) =
      (4 * r * (r - u) + v ^ 2) / (4 * r) by
    change r - t * (star x * y).re / r + t ^ 2 * (star x * y).im ^ 2 / (4 * r ^ 3) = _
    rw [hu_eq, hv_eq]; field_simp [hr.ne'],
    norm_sub_eq_norm_ofReal_sub hx ((t : ℂ) * y), mul_left_comm, div_le_iff₀ (by positivity)]
  have hsq_rhs :
      (‖(r : ℂ) - (t : ℂ) * z‖ * (4 * r)) ^ 2 = 16 * r ^ 2 * ((r - u) ^ 2 + v ^ 2) := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, u, v,
      zero_sub, neg_mul]; ring
  have haux : 0 ≤ v ^ 2 * (8 * r ^ 2 + 8 * r * u - v ^ 2) :=
    mul_nonneg (sq_nonneg v) (by nlinarith)
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) (by rw [hsq_rhs]; nlinarith)
/-- Variant of `ineqcompl2` stated with `|t| * ‖y‖ ≤ ‖x‖ / 2`. -/
theorem ineqcompl2_abs {x y : ℂ} (hx : x ≠ 0) {t : ℝ} (ht : |t| * ‖y‖ ≤ ‖x‖ / 2) :
    ‖x‖ - t * (star x * y).re / ‖x‖ + t ^ 2 * (star x * y).im ^ 2 / (4 * ‖x‖ ^ 3) ≤
      ‖x - (t : ℂ) * y‖ :=
  ineqcompl2 hx (by simpa [norm_mul, Complex.norm_real] using ht)

/-! ### Characterization of best approximation in complex polytope norms -/
private lemma sum_support_split {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (a : ι → ℂ) (f : ι → M) :
    ∑ j, f j = (∑ j ∈ {j | a j ≠ 0}, f j) + ∑ j ∈ {j | a j = 0}, f j := by
  have h := (sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (fun j ↦ a j ≠ 0) f).symm
  rwa [show Finset.univ.filter (fun j : ι ↦ ¬ a j ≠ 0) =
    Finset.univ.filter (fun j : ι ↦ a j = 0) by ext j; simp] at h
private lemma sum_norm_support_eq {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    ∑ j ∈ {j | a j ≠ 0}, ‖a j‖ = ∑ j, ‖a j‖ := by
  rw [sum_support_split a]; linarith [Finset.sum_eq_zero
    (s := Finset.univ.filter (fun j : ι ↦ a j = 0)) (f := fun j ↦ ‖a j‖) fun j hj ↦ by
      simp [(mem_filter.mp hj).2]]
private lemma sum_norm_sub_smul_eq_zero_part {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ {j | a j = 0}, ‖a j - (t : ℂ) * b j‖ = t * ∑ j ∈ {j | a j = 0}, ‖b j‖ := by
  rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
  rw [(mem_filter.mp hj).2, zero_sub, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht]
private lemma sum_norm_sub_smul_le_quad {ι : Type*} [Fintype ι] (a b : ι → ℂ) (t : ℝ) :
    ∑ j ∈ {j | a j ≠ 0}, ‖a j - (t : ℂ) * b j‖ ≤ (∑ j ∈ {j | a j ≠ 0}, ‖a j‖) -
      t * (∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j).re +
        t ^ 2 * ∑ j ∈ {j | a j ≠ 0}, ‖b j‖ ^ 2 / (2 * ‖a j‖) := by
  refine (sum_le_sum fun j hj ↦ norm_sub_smul_le_quad (mem_filter.mp hj).2 (b j) t).trans_eq ?_
  rw [Complex.re_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [star_div_norm_mul_re]; ring
private lemma sum_ineqcompl_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    (∑ j ∈ {j | a j ≠ 0}, ‖a j‖) -
      (∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j).re ≤
        ∑ j ∈ {j | a j ≠ 0}, ‖a j - b j‖ := by
  rw [Complex.re_sum, ← sum_sub_distrib]
  exact sum_le_sum fun j hj ↦ by rw [star_div_norm_mul_re]; exact ineqcompl (mem_filter.mp hj).2 _
private lemma sum_ineqcompl_sub_le {ι : Type*} [Fintype ι] (a c : ι → ℂ) :
    (∑ j ∈ {j | a j ≠ 0}, ‖a j‖) -
      (∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * (a j - c j)).re ≤
        ∑ j ∈ {j | a j ≠ 0}, ‖c j‖ :=
  (sum_ineqcompl_le a fun j ↦ a j - c j).trans_eq (sum_congr rfl fun j _ ↦ by simp)
private lemma sum_ineqcompl2_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) (t : ℝ)
    (ht : ∀ j ∈ Finset.univ.filter (fun i ↦ a i ≠ 0), ‖(t : ℂ) * b j‖ ≤ ‖a j‖ / 2) :
    (∑ j ∈ {j | a j ≠ 0}, ‖a j‖) -
      t * (∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j).re +
        t ^ 2 * ∑ j ∈ {j | a j ≠ 0}, (star (a j) * b j).im ^ 2 / (4 * ‖a j‖ ^ 3) ≤
          ∑ j ∈ {j | a j ≠ 0}, ‖a j - (t : ℂ) * b j‖ := by
  refine (sum_le_sum fun j hj ↦ ineqcompl2 (mem_filter.mp hj).2 (ht j hj)).trans_eq' ?_
  rw [Complex.re_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [star_div_norm_mul_re]; ring
private lemma le_of_forall_pos_le_add_mul {A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → A ≤ B + t * C) : A ≤ B := by
  by_contra! hgt
  have hD : 0 < A - B := sub_pos.mpr hgt
  let t₀ : ℝ := (A - B) / (2 * (C + 1))
  have htC : t₀ * C < A - B := calc
    t₀ * C = (A - B) * (C / (2 * (C + 1))) := by dsimp [t₀]; ring
    _ < (A - B) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hD
    _ = A - B := mul_one _
  linarith [h t₀ (div_pos hD (by positivity))]
private lemma sub_sum_smul {X : Type*} [AddCommGroup X] [Module ℂ X] {N : ℕ}
    (u : Fin N → X) (a c : Fin N → ℂ) :
    (∑ j, a j • u j) - ∑ j, c j • u j = ∑ j, (a j - c j) • u j := by
  rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
private lemma sub_smul_sum_smul {X : Type*} [AddCommGroup X] [Module ℂ X] {N : ℕ}
    (u : Fin N → X) (a b : Fin N → ℂ) (t : ℂ) :
    (∑ j, a j • u j) - t • ∑ j, b j • u j = ∑ j, (a j - t * b j) • u j := by
  rw [smul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by rw [sub_smul, smul_smul]

/-- Support-indexed characterization of `0 ∈ metricProjSet Y x` with respect to a vertex system
representation `x = ∑ j, a j • u j` attaining `‖x‖ = ∑ j, ‖a j‖`. -/
theorem lemchar_support_bestApprox {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u) (Y : Submodule ℂ X) {x : X}
    {a : Fin N → ℂ} (hx_rep : x = ∑ j, a j • u j) (hx_norm : ‖x‖ = ∑ j, ‖a j‖) :
    (0 : X) ∈ NormedSpace.metricProjSet (Y : Set X) x ↔
      ∀ y ∈ Y, ∀ b : Fin N → ℂ, y = ∑ j, b j • u j →
        ‖∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j‖ ≤ ∑ j ∈ {j | a j = 0}, ‖b j‖ := by
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩]
  simp only [SetLike.mem_coe, Y.zero_mem, sub_zero, true_and]
  have hx_sum : ‖x‖ = ∑ j ∈ {j | a j ≠ 0}, ‖a j‖ := hx_norm.trans (sum_norm_support_eq a).symm
  refine ⟨fun hmin ↦ ?_, fun hcond y hy ↦ ?_⟩
  · have hre_bound : ∀ y ∈ Y, ∀ b : Fin N → ℂ, y = ∑ j, b j • u j →
        (∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j).re ≤
          ∑ j ∈ {j | a j = 0}, ‖b j‖ := fun y hy b hy_rep ↦
      le_of_forall_pos_le_add_mul (C := ∑ j ∈ {j | a j ≠ 0}, ‖b j‖ ^ 2 / (2 * ‖a j‖))
        (sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _)))
        fun t ht ↦ by
          have h1 : ‖x‖ ≤ ∑ j, ‖a j - (t : ℂ) * b j‖ :=
            (hmin ((t : ℂ) • y) (Y.smul_mem (t : ℂ) hy)).trans
              ((by rw [hx_rep, hy_rep, sub_smul_sum_smul] : x - (t : ℂ) • y = _) ▸
                norm_le_sum_of_isVertexSystem hu _)
          rw [sum_support_split a, sum_norm_sub_smul_eq_zero_part a b ht.le] at h1
          have := sum_norm_sub_smul_le_quad a b t
          exact le_of_mul_le_mul_left (a := t) (by linarith) ht
    intro y hy b hy_rep
    let S : ℂ := ∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j
    obtain ⟨ζ, hζ_norm, hζ_mul⟩ := exists_norm_one_mul_eq_norm S
    have h := hre_bound (ζ • y) (Y.smul_mem ζ hy) (fun j ↦ ζ * b j)
      (by rw [hy_rep, smul_sum]; exact sum_congr rfl fun j _ ↦ smul_smul _ _ _)
    have hS_re : (∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * (ζ * b j)).re = ‖S‖ := by
      rw [show ∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * (ζ * b j) = ζ * S by
        dsimp [S]; rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring, hζ_mul, Complex.ofReal_re]
    rwa [hS_re, sum_congr rfl (fun j _ ↦ by rw [norm_mul, hζ_norm, one_mul])] at h
  · obtain ⟨c, hc_rep, hc_norm⟩ := exists_norm_eq_sum_of_isVertexSystem hu (x - y)
    have hy_rep : y = ∑ j, (a j - c j) • u j := by
      rw [← sub_sub_cancel x y, hc_rep, hx_rep, sub_sum_smul]
    have hre_le := (Complex.re_le_norm _).trans (hcond y hy (fun j ↦ a j - c j) hy_rep)
    rw [sum_support_split a] at hc_norm
    have h_eq : ∑ j ∈ {j | a j = 0}, ‖c j‖ = ∑ j ∈ {j | a j = 0}, ‖a j - c j‖ :=
      sum_congr rfl fun j hj ↦ by simp [(mem_filter.mp hj).2]
    linarith [sum_ineqcompl_sub_le a c]
/-- Support-indexed characterization of `metricProjSet Y x = {0}` with respect to a vertex system
representation `x = ∑ j, a j • u j` attaining `‖x‖ = ∑ j, ‖a j‖`. -/
theorem lemchar_support_uniqueBestApprox {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u) (Y : Submodule ℂ X) {x : X}
    {a : Fin N → ℂ} (hx_rep : x = ∑ j, a j • u j) (hx_norm : ‖x‖ = ∑ j, ‖a j‖) :
    NormedSpace.metricProjSet (Y : Set X) x = {0} ↔
      ((0 : X) ∈ NormedSpace.metricProjSet (Y : Set X) x ∧
        ∀ y ∈ Y, y ≠ 0 → ∀ b : Fin N → ℂ, y = ∑ j, b j • u j →
          ∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j =
            (∑ j ∈ {j | a j = 0}, ‖b j‖ : ℂ) →
          ∃ j, a j ≠ 0 ∧ (star (a j) * b j).im ≠ 0) := by
  have hx_sum : ‖x‖ = ∑ j ∈ {j | a j ≠ 0}, ‖a j‖ := hx_norm.trans (sum_norm_support_eq a).symm
  refine ⟨fun huniq ↦ ?_, fun ⟨h0, huniq_cond⟩ ↦ ?_⟩
  · have h0 : (0 : X) ∈ NormedSpace.metricProjSet (Y : Set X) x := huniq ▸ Set.mem_singleton 0
    refine ⟨h0, fun y hy hy_ne b hy_rep hS_eq ↦ ?_⟩; by_contra! him0
    let S_ne : Finset (Fin N) := Finset.univ.filter fun j ↦ a j ≠ 0
    let M : ℝ := (∑ j : Fin N, ‖b j‖) + 1
    have hM_pos : 0 < M := by linarith [sum_nonneg (s := Finset.univ) fun j _ ↦ norm_nonneg (b j)]
    obtain ⟨t, ht_pos, ht_le⟩ : ∃ t > 0, ∀ j ∈ S_ne, t * ‖b j‖ ≤ ‖a j‖ := by
      by_cases hne : S_ne.Nonempty
      · let m₀ : ℝ := S_ne.inf' hne fun j ↦ ‖a j‖
        have hm₀ : 0 < m₀ :=
          (lt_inf'_iff hne).mpr fun j hj ↦ norm_pos_iff.mpr (mem_filter.mp hj).2
        refine ⟨m₀ / M, div_pos hm₀ hM_pos, fun j hj ↦ ?_⟩
        have hbj : ‖b j‖ ≤ M := by
          linarith [single_le_sum (fun i _ ↦ norm_nonneg (b i)) (Finset.mem_univ j)]
        calc (m₀ / M) * ‖b j‖ = m₀ * (‖b j‖ / M) := by ring
          _ ≤ m₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM_pos).mpr hbj) hm₀.le
          _ ≤ ‖a j‖ := by rw [mul_one]; exact inf'_le (fun i ↦ ‖a i‖) hj
      · exact ⟨1, zero_lt_one, fun j hj ↦ (hne ⟨j, hj⟩).elim⟩
    have hle_sum : ‖x - (t : ℂ) • y‖ ≤ ∑ j, ‖a j - (t : ℂ) * b j‖ :=
      (by rw [hx_rep, hy_rep, sub_smul_sum_smul] : x - (t : ℂ) • y = _) ▸
        norm_le_sum_of_isVertexSystem hu _
    rw [sum_support_split a, sum_norm_sub_smul_eq_zero_part a b ht_pos.le] at hle_sum
    have h_ne_part : ∑ j ∈ {j | a j ≠ 0}, ‖a j - (t : ℂ) * b j‖ = (∑ j ∈ {j | a j ≠ 0}, ‖a j‖) -
        t * (∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j).re := by
      rw [show Finset.univ.filter (fun j : Fin N ↦ a j ≠ 0) = S_ne from rfl,
        sum_congr rfl fun j hj ↦ by
          have hja : a j ≠ 0 := (mem_filter.mp hj).2
          have hprod : star (a j) * ((t : ℂ) * b j) = (t : ℂ) * (star (a j) * b j) := by ring
          have hre : (star (a j) * ((t : ℂ) * b j)).re ≤ ‖a j‖ ^ 2 :=
            (Complex.re_le_norm _).trans <| by
              rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
                sq]; exact mul_le_mul_of_nonneg_left (ht_le j hj) (norm_nonneg _)
          rw [(ineqcompl_eq_iff hja).mpr
            ⟨by rw [hprod, Complex.im_ofReal_mul, him0 j hja, mul_zero], hre⟩,
            hprod, Complex.re_ofReal_mul, mul_div_assoc, ← star_div_norm_mul_re],
        sum_sub_distrib, ← mul_sum, Complex.re_sum]
    have hre_S : (∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j).re =
        ∑ j ∈ {j | a j = 0}, ‖b j‖ := by rw [hS_eq, Complex.re_sum]; simp only [Complex.ofReal_re]
    rw [hre_S] at h_ne_part
    have hmin0 := (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mp h0
    have hmem_ty : (t : ℂ) • y ∈ NormedSpace.metricProjSet (Y : Set X) x :=
      (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mpr
        ⟨Y.smul_mem (t : ℂ) hy, fun z hz ↦ (by linarith : ‖x - (t : ℂ) • y‖ ≤ ‖x‖).trans
          (by simpa using hmin0.2 z hz)⟩
    rw [huniq, Set.mem_singleton_iff] at hmem_ty
    exact hy_ne ((smul_eq_zero.mp hmem_ty).resolve_left (Complex.ofReal_ne_zero.mpr ht_pos.ne'))
  · ext y; refine ⟨fun hy_proj ↦ ?_, fun hy0 ↦ hy0 ▸ h0⟩
    rw [Set.mem_singleton_iff]; by_contra hy_ne
    have hy_mem : y ∈ Y := NormedSpace.metricProjSet_subset (Y : Set X) x hy_proj
    have hmin0 := (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mp h0
    have hy_min :=
      (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mp hy_proj
    have hnorm_eq : ‖x - y‖ = ‖x‖ :=
      le_antisymm (by simpa using hy_min.2 0 Y.zero_mem) (by simpa using hmin0.2 y hy_mem)
    obtain ⟨c, hc_rep, hc_norm⟩ := exists_norm_eq_sum_of_isVertexSystem hu (x - y)
    let b : Fin N → ℂ := fun j ↦ a j - c j
    have hy_rep : y = ∑ j, b j • u j := by rw [← sub_sub_cancel x y, hc_rep, hx_rep, sub_sum_smul]
    have hre_le := (Complex.re_le_norm _).trans
      ((lemchar_support_bestApprox hu Y hx_rep hx_norm).mp h0 y hy_mem b hy_rep)
    rw [sum_support_split a] at hc_norm
    have h_eq : ∑ j ∈ {j | a j = 0}, ‖c j‖ = ∑ j ∈ {j | a j = 0}, ‖b j‖ :=
      sum_congr rfl fun j hj ↦ by simp [b, (mem_filter.mp hj).2]
    have hterm_le : ∀ j ∈ Finset.univ.filter (fun i : Fin N ↦ a i ≠ 0),
        ‖a j‖ - ((star (a j) / (‖a j‖ : ℂ)) * b j).re ≤ ‖c j‖ := fun j hj ↦ by
      rw [star_div_norm_mul_re]
      exact (ineqcompl (mem_filter.mp hj).2 (b j)).trans_eq (by simp [b])
    have hsum_ne_le : (∑ j ∈ {j | a j ≠ 0}, ‖a j‖) -
        (∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j).re ≤
          ∑ j ∈ {j | a j ≠ 0}, ‖c j‖ := sum_ineqcompl_sub_le a c
    have hre_eq : (∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j).re =
        ∑ j ∈ {j | a j = 0}, ‖b j‖ := by linarith
    have hsum_diff_zero :
        ∑ j ∈ {j | a j ≠ 0}, (‖c j‖ - (‖a j‖ - ((star (a j) / (‖a j‖ : ℂ)) * b j).re)) = 0 := by
      rw [sum_sub_distrib, sum_sub_distrib, ← Complex.re_sum, hre_eq, ← hx_sum]; linarith
    have him_all : ∀ j ∈ Finset.univ.filter (fun i : Fin N ↦ a i ≠ 0),
        (star (a j) * b j).im = 0 := fun j hj ↦ by
      have hzero := (sum_eq_zero_iff_of_nonneg
        (fun i hi ↦ sub_nonneg.mpr (hterm_le i hi))).mp hsum_diff_zero j hj
      refine ineqcompl_eq_imp_im (mem_filter.mp hj).2 ?_
      rw [show a j - b j = c j by simp [b], ← star_div_norm_mul_re]; linarith
    have hS_complex : ∑ j ∈ {j | a j ≠ 0}, (star (a j) / (‖a j‖ : ℂ)) * b j =
        (∑ j ∈ {j | a j = 0}, ‖b j‖ : ℂ) :=
      Complex.ext (by rw [hre_eq, Complex.re_sum]; simp only [Complex.ofReal_re]) (by
        rw [Complex.im_sum, Complex.im_sum]; simp only [Complex.ofReal_im, sum_const_zero]
        exact sum_eq_zero fun j hj ↦ by rw [star_div_norm_mul_im, him_all j hj, zero_div])
    obtain ⟨j, hja, hj_im⟩ := huniq_cond y hy_mem hy_ne b hy_rep hS_complex
    exact hj_im (him_all j (mem_filter.mpr ⟨Finset.mem_univ j, hja⟩))
private lemma filter_ne_eq_lt {N m : ℕ} {a : Fin N → ℂ}
    (ha_ne : ∀ j : Fin N, j.1 < m → a j ≠ 0) (ha_eq : ∀ j : Fin N, m ≤ j.1 → a j = 0) :
    Finset.univ.filter (fun j : Fin N ↦ a j ≠ 0) =
      Finset.univ.filter (fun j : Fin N ↦ j.1 < m) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ lt_of_not_ge fun hge ↦ h (ha_eq j hge), ha_ne j⟩
private lemma filter_eq_eq_ge {N m : ℕ} {a : Fin N → ℂ}
    (ha_ne : ∀ j : Fin N, j.1 < m → a j ≠ 0) (ha_eq : ∀ j : Fin N, m ≤ j.1 → a j = 0) :
    Finset.univ.filter (fun j : Fin N ↦ a j = 0) =
      Finset.univ.filter (fun j : Fin N ↦ m ≤ j.1) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ le_of_not_gt fun hlt ↦ ha_ne j hlt h, ha_eq j⟩

/-- Ordered-prefix characterization of `0 ∈ metricProjSet Y x` in a complex polytope norm with
essential vertex system `u`. -/
theorem lemchar_bestApprox {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {u : Fin N → X} (hu : IsEssentialVertexSystem u) (Y : Submodule ℂ X) {x : X}
    {a : Fin N → ℂ} (hx_rep : x = ∑ j, a j • u j) (hx_norm : ‖x‖ = ∑ j, ‖a j‖)
    {m : ℕ} (ha_ne : ∀ j : Fin N, j.1 < m → a j ≠ 0) (ha_eq : ∀ j : Fin N, m ≤ j.1 → a j = 0) :
    (0 : X) ∈ NormedSpace.metricProjSet (Y : Set X) x ↔
      ∀ y ∈ Y, ∀ b : Fin N → ℂ, y = ∑ j, b j • u j →
        ‖∑ j ∈ {j : Fin N | j.1 < m}, (star (a j) / (‖a j‖ : ℂ)) * b j‖ ≤
          ∑ j ∈ {j : Fin N | m ≤ j.1}, ‖b j‖ := by
  rw [lemchar_support_bestApprox hu.isVertexSystem Y hx_rep hx_norm,
    filter_ne_eq_lt ha_ne ha_eq, filter_eq_eq_ge ha_ne ha_eq]
/-- Ordered-prefix characterization of `metricProjSet Y x = {0}` in a complex polytope norm with
essential vertex system `u`. -/
theorem lemchar_uniqueBestApprox {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {u : Fin N → X} (hu : IsEssentialVertexSystem u) (Y : Submodule ℂ X) {x : X}
    {a : Fin N → ℂ} (hx_rep : x = ∑ j, a j • u j) (hx_norm : ‖x‖ = ∑ j, ‖a j‖)
    {m : ℕ} (ha_ne : ∀ j : Fin N, j.1 < m → a j ≠ 0) (ha_eq : ∀ j : Fin N, m ≤ j.1 → a j = 0) :
    NormedSpace.metricProjSet (Y : Set X) x = {0} ↔
      ((0 : X) ∈ NormedSpace.metricProjSet (Y : Set X) x ∧
        ∀ y ∈ Y, y ≠ 0 → ∀ b : Fin N → ℂ, y = ∑ j, b j • u j →
          ∑ j ∈ {j : Fin N | j.1 < m}, (star (a j) / (‖a j‖ : ℂ)) * b j =
            (∑ j ∈ {j : Fin N | m ≤ j.1}, ‖b j‖ : ℂ) →
          ∃ j : Fin N, j.1 < m ∧ (star (a j) * b j).im ≠ 0) := by
  rw [lemchar_support_uniqueBestApprox hu.isVertexSystem Y hx_rep hx_norm,
    filter_ne_eq_lt ha_ne ha_eq, filter_eq_eq_ge ha_ne ha_eq]
  refine and_congr_right fun _ ↦ ⟨fun h y hy hne b hb hs ↦ ?_, fun h y hy hne b hb hs ↦ ?_⟩
  · obtain ⟨j, hja, hjim⟩ := h y hy hne b hb hs
    exact ⟨j, lt_of_not_ge fun hge ↦ hja (ha_eq j hge), hjim⟩
  · obtain ⟨j, hjlt, hjim⟩ := h y hy hne b hb hs; exact ⟨j, ha_ne j hjlt, hjim⟩
/-- Specialization of `lemchar_support_bestApprox` when all vertex coordinates `a j` are nonzero
(`m = N`). -/
theorem lemchar_bestApprox_all_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N : ℕ} {u : Fin N → X} (hu : IsVertexSystem u) (Y : Submodule ℂ X) {x : X}
    {a : Fin N → ℂ} (hx_rep : x = ∑ j, a j • u j) (hx_norm : ‖x‖ = ∑ j, ‖a j‖)
    (ha_ne : ∀ j : Fin N, a j ≠ 0) :
    (0 : X) ∈ NormedSpace.metricProjSet (Y : Set X) x ↔
      ∀ y ∈ Y, ∀ b : Fin N → ℂ, y = ∑ j, b j • u j →
        ∑ j, (star (a j) / (‖a j‖ : ℂ)) * b j = 0 := by
  rw [lemchar_support_bestApprox hu Y hx_rep hx_norm,
    show Finset.univ.filter (fun j : Fin N ↦ a j ≠ 0) = Finset.univ by ext j; simp [ha_ne j],
    show Finset.univ.filter (fun j : Fin N ↦ a j = 0) = ∅ by ext j; simp [ha_ne j]]; simp

private lemma piLp_one_norm_eq_sum {n : ℕ} (x : PiLp 1 (fun _ : Fin n ↦ ℂ)) :
    ‖x‖ = ∑ j : Fin n, ‖x j‖ := by rw [PiLp.norm_eq_sum (by norm_num)]; simp
private lemma piLp_one_coord_of_sum_basis {n : ℕ} {y : PiLp 1 (fun _ : Fin n ↦ ℂ)}
    {b : Fin n → ℂ} (hy : y = ∑ j, b j • (PiLp.basisFun 1 ℂ (Fin n) j)) (k : Fin n) :
    b k = y k := by
  rw [hy, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k
    (fun j _ hjk ↦ by simp [PiLp.basisFun_apply, hjk.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp [PiLp.basisFun_apply]

/-- Canonical-basis specialization of `lemchar_support_bestApprox` in complex `ℓ₁^n`. -/
theorem lemchar_piLp_one_bestApprox {n : ℕ}
    (Y : Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))) (x : PiLp 1 (fun _ : Fin n ↦ ℂ)) :
    (0 : PiLp 1 (fun _ : Fin n ↦ ℂ)) ∈ NormedSpace.metricProjSet (Y : Set _) x ↔
      ∀ y ∈ Y, ‖∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y j‖ ≤
        ∑ j ∈ {j | x j = 0}, ‖y j‖ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Subsingleton.elim x 0]; simp [NormedSpace.self_mem_metricProjSet Y.zero_mem]
  · have hu : IsVertexSystem (PiLp.basisFun 1 ℂ (Fin n) : Fin n → PiLp 1 (fun _ : Fin n ↦ ℂ)) :=
      (isEssentialVertexSystem_piLp_one (Nat.pos_of_ne_zero hn0)).isVertexSystem
    rw [lemchar_support_bestApprox hu Y ((PiLp.basisFun 1 ℂ (Fin n)).sum_repr x).symm
      (piLp_one_norm_eq_sum x)]
    refine ⟨fun h y hy ↦ h y hy (fun j ↦ y j) ((PiLp.basisFun 1 ℂ (Fin n)).sum_repr y).symm,
      fun h y hy b hy_rep ↦ ?_⟩
    obtain rfl : b = fun j ↦ y j := funext (piLp_one_coord_of_sum_basis hy_rep); exact h y hy
/-- Canonical-basis specialization of `lemchar_support_uniqueBestApprox` in complex `ℓ₁^n`. -/
theorem lemchar_piLp_one_uniqueBestApprox {n : ℕ}
    (Y : Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))) (x : PiLp 1 (fun _ : Fin n ↦ ℂ)) :
    NormedSpace.metricProjSet (Y : Set _) x = {0} ↔
      ((0 : PiLp 1 (fun _ : Fin n ↦ ℂ)) ∈ NormedSpace.metricProjSet (Y : Set _) x ∧
        ∀ y ∈ Y, y ≠ 0 →
          ∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y j =
            (∑ j ∈ {j | x j = 0}, ‖y j‖ : ℂ) →
          ∃ j, x j ≠ 0 ∧ (star (x j) * y j).im ≠ 0) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Subsingleton.elim x 0]
    refine ⟨fun h ↦ ⟨h ▸ Set.mem_singleton 0, fun y _ hy_ne ↦
      (hy_ne (Subsingleton.elim y 0)).elim⟩,
      fun ⟨h0, _⟩ ↦ by ext y; simp [Subsingleton.elim y 0, h0]⟩
  · have hu : IsVertexSystem (PiLp.basisFun 1 ℂ (Fin n) : Fin n → PiLp 1 (fun _ : Fin n ↦ ℂ)) :=
      (isEssentialVertexSystem_piLp_one (Nat.pos_of_ne_zero hn0)).isVertexSystem
    rw [lemchar_support_uniqueBestApprox hu Y ((PiLp.basisFun 1 ℂ (Fin n)).sum_repr x).symm
      (piLp_one_norm_eq_sum x)]
    refine and_congr_right fun _ ↦ ⟨fun h y hy hy_ne hsum ↦
      h y hy hy_ne (fun j ↦ y j) ((PiLp.basisFun 1 ℂ (Fin n)).sum_repr y).symm hsum,
      fun h y hy hy_ne b hy_rep hsum ↦ ?_⟩
    obtain rfl : b = fun j ↦ y j := funext (piLp_one_coord_of_sum_basis hy_rep)
    exact h y hy hy_ne hsum

/-! ### Finite-dimensional localization lemma -/
/-- Exterior-annulus linear lower bound for a unique best approximation `0` in a
finite-dimensional subspace `Y`. -/
theorem lemcompact {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Y : Submodule 𝕜 X) [FiniteDimensional 𝕜 Y]
    {x : X} (huniq : NormedSpace.metricProjSet (Y : Set X) x = {0}) {d : ℝ} (hd : 0 < d) :
    ∃ r > 0, ∀ y ∈ Y, d ≤ ‖y‖ → ‖x‖ + r * ‖y‖ ≤ ‖x - y‖ :=
  Y.exists_pos_forall_norm_sub_ge_add_mul_norm huniq hd

/-! ### $2$-strong uniqueness and $1$-strong uniqueness characterization in complex $\ell_1^n$ -/
/-- The critical subset of the unit sphere of `Y ⊆ ℓ₁^n` where the best-approximation inequality
for `x` holds with equality. -/
def l1CriticalSphere {n : ℕ} (x : PiLp 1 (fun _ : Fin n ↦ ℂ))
    (Y : Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))) : Set Y :=
  {y : Y | ‖(y : PiLp 1 (fun _ : Fin n ↦ ℂ))‖ = 1 ∧
    ‖∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y.1 j‖ = ∑ j ∈ {j | x j = 0}, ‖y.1 j‖}
/-- Definitional expansion of `l1CriticalSphere`. -/
theorem l1CriticalSphere_def {n : ℕ} (x : PiLp 1 (fun _ : Fin n ↦ ℂ))
    (Y : Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))) :
    l1CriticalSphere x Y = {y : Y | ‖(y : PiLp 1 (fun _ : Fin n ↦ ℂ))‖ = 1 ∧
      ‖∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y.1 j‖ = ∑ j ∈ {j | x j = 0}, ‖y.1 j‖} :=
  by rfl
/-- Membership characterization for `l1CriticalSphere`. -/
@[simp] theorem mem_l1CriticalSphere_iff {n : ℕ} {x : PiLp 1 (fun _ : Fin n ↦ ℂ)}
    {Y : Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))} {y : Y} :
    y ∈ l1CriticalSphere x Y ↔ ‖(y : PiLp 1 (fun _ : Fin n ↦ ℂ))‖ = 1 ∧
      ‖∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y.1 j‖ = ∑ j ∈ {j | x j = 0}, ‖y.1 j‖ :=
  by rfl
private noncomputable def l1Slack {n : ℕ} (x y : PiLp 1 (fun _ : Fin n ↦ ℂ)) : ℝ :=
  (∑ j ∈ {j | x j = 0}, ‖y j‖) - ‖∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y j‖
private lemma continuous_piLp_apply {n : ℕ} (j : Fin n) :
    Continuous (fun y : PiLp 1 (fun _ : Fin n ↦ ℂ) ↦ y j) :=
  (continuous_apply j).comp (PiLp.continuous_ofLp 1 (fun _ : Fin n ↦ ℂ))
private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuous_l1Slack {n : ℕ} (x : PiLp 1 (fun _ : Fin n ↦ ℂ)) :
    Continuous (l1Slack x) := by
  unfold l1Slack; exact (continuous_sum_finset _ _ fun j _ ↦ (continuous_piLp_apply j).norm).sub
    (continuous_sum_finset _ _ fun j _ ↦ continuous_const.mul (continuous_piLp_apply j)).norm
private lemma l1Slack_smul_of_nonneg {n : ℕ} (x y : PiLp 1 (fun _ : Fin n ↦ ℂ))
    {t : ℝ} (ht : 0 ≤ t) : l1Slack x ((t : ℂ) • y) = t * l1Slack x y := by
  unfold l1Slack
  have h1 : ∑ j ∈ {j | x j = 0}, ‖((t : ℂ) • y) j‖ = t * ∑ j ∈ {j | x j = 0}, ‖y j‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖(t : ℂ) * y j‖ = t * ‖y j‖; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have h2 : ‖∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * ((t : ℂ) • y) j‖ =
      t * ‖∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y j‖ := by
    rw [show ∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * ((t : ℂ) • y) j =
        (t : ℂ) * ∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y j by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (star (x j) / (‖x j‖ : ℂ)) * ((t : ℂ) * y j) = _; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  rw [h1, h2, mul_sub]
private lemma piLp_one_norm_sub_ge_add_l1Slack {n : ℕ} (x y : PiLp 1 (fun _ : Fin n ↦ ℂ)) :
    ‖x‖ + l1Slack x y ≤ ‖x - y‖ := by
  rw [piLp_one_norm_eq_sum x, ← sum_norm_support_eq x, piLp_one_norm_eq_sum (x - y),
    sum_support_split x]
  have h_eq : ∑ j ∈ {j | x j = 0}, ‖(x - y) j‖ = ∑ j ∈ {j | x j = 0}, ‖y j‖ :=
    Finset.sum_congr rfl fun j hj ↦ by
      change ‖x j - y j‖ = ‖y j‖; simp [(Finset.mem_filter.mp hj).2]
  have h_ne : (∑ j ∈ {j | x j ≠ 0}, ‖x j‖) -
      (∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y j).re ≤
        ∑ j ∈ {j | x j ≠ 0}, ‖(x - y) j‖ := sum_ineqcompl_le (fun j ↦ x j) (fun j ↦ y j)
  have hre_le := Complex.re_le_norm (∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y j)
  unfold l1Slack; linarith
private lemma inv_norm_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {y : E} (hy : y ≠ 0) : (((‖y‖⁻¹ : ℝ) : ℂ) • y) ∈ Metric.sphere (0 : E) 1 := by
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

/-- For `0 ∈ metricProjSet Y x` in complex `ℓ₁^n`, `0` is a `1`-strongly unique best
approximation to `x` in `Y` if and only if the critical sphere `l1CriticalSphere x Y` is empty. -/
theorem twrl1_one_iff_criticalSphere_empty {n : ℕ}
    {x : PiLp 1 (fun _ : Fin n ↦ ℂ)} {Y : Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ))}
    (h0 : (0 : PiLp 1 (fun _ : Fin n ↦ ℂ)) ∈ NormedSpace.metricProjSet (Y : Set _) x) :
    NormedSpace.IsStronglyUniqueBestApprox 1 (Y : Set _) x 0 ↔ l1CriticalSphere x Y = ∅ := by
  rw [NormedSpace.isStronglyUniqueBestApprox_one_iff]; constructor
  · rintro ⟨-, r, hr_pos, hr_ineq⟩
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy_crit ↦ ?_
    obtain ⟨hy_norm, hy_eq⟩ := mem_l1CriticalSphere_iff.mp hy_crit
    let S : ℂ := ∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y.1 j
    obtain ⟨ζ, hζ_norm, hζ_mul⟩ := exists_norm_one_mul_eq_norm S
    let w : PiLp 1 (fun _ : Fin n ↦ ℂ) := ζ • y.1
    have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, hζ_norm, hy_norm]
    have hw_eq_sum : ∑ j ∈ {j | x j = 0}, ‖w j‖ = ‖S‖ :=
      (Finset.sum_congr rfl fun j _ ↦ by
        change ‖ζ * y.1 j‖ = ‖y.1 j‖; rw [norm_mul, hζ_norm, one_mul]).trans hy_eq.symm
    have hw_re_sum : (∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * w j).re = ‖S‖ := by
      have hmul : ∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * w j = ζ * S := by
        change ∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * (ζ * y.1 j) =
          ζ * ∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y.1 j
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul, hζ_mul, Complex.ofReal_re]
    have hr_le_zero : r ≤ 0 := by
      simpa using le_of_forall_pos_le_add_mul
        (C := ∑ j ∈ {j | x j ≠ 0}, ‖w j‖ ^ 2 / (2 * ‖x j‖))
        (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _)
          (mul_nonneg zero_le_two (norm_nonneg _))) fun t ht ↦ by
          have hlow := hr_ineq ((t : ℂ) • w) (Y.smul_mem (t : ℂ) (Y.smul_mem ζ y.2))
          rw [sub_zero, sub_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le,
            hw_norm, mul_one, piLp_one_norm_eq_sum (x - (t : ℂ) • w), sum_support_split x] at hlow
          have h_eq : ∑ j ∈ {j | x j = 0}, ‖(x - (t : ℂ) • w) j‖ = t * ‖S‖ :=
            hw_eq_sum ▸ sum_norm_sub_smul_eq_zero_part (fun j ↦ x j) (fun j ↦ w j) ht.le
          have h_ne := sum_norm_sub_smul_le_quad (fun j ↦ x j) (fun j ↦ w j) t
          rw [sum_norm_support_eq (fun j ↦ x j), ← piLp_one_norm_eq_sum x, hw_re_sum] at h_ne
          change ∑ j ∈ {j | x j ≠ 0}, ‖(x - (t : ℂ) • w) j‖ ≤ _ at h_ne
          rw [zero_add]; exact le_of_mul_le_mul_right (a := t) (by linarith) ht
    linarith
  · intro hempty; rcases subsingleton_or_nontrivial Y with hsub | hnt
    · exact ⟨Y.zero_mem, 1, zero_lt_one, fun y hy ↦ by
        obtain rfl : y = 0 := congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : Y) 0); simp⟩
    · have : ProperSpace Y := FiniteDimensional.proper_rclike ℂ Y
      obtain ⟨m₀, hm₀_ne⟩ := exists_ne (0 : Y)
      let g : Y → ℝ := fun y ↦ l1Slack x y.1
      obtain ⟨v₀, hv₀_sph, hv₀_min⟩ := (isCompact_sphere (0 : Y) 1).exists_isMinOn
        ⟨_, inv_norm_smul_mem_sphere hm₀_ne⟩
        ((continuous_l1Slack x).comp continuous_subtype_val).continuousOn
      have hg_nn : ∀ y : Y, 0 ≤ g y := fun y ↦
        sub_nonneg.mpr ((lemchar_piLp_one_bestApprox Y x).mp h0 y.1 y.2)
      have hv₀_pos : 0 < g v₀ := lt_of_le_of_ne (hg_nn v₀) fun heq ↦ by
        have hv₀_crit : v₀ ∈ l1CriticalSphere x Y := mem_l1CriticalSphere_iff.mpr
          ⟨by simpa [mem_sphere_zero_iff_norm] using hv₀_sph, by
            change 0 = (∑ j ∈ {j | x j = 0}, ‖v₀.1 j‖) -
              ‖∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * v₀.1 j‖ at heq; linarith⟩
        rw [hempty] at hv₀_crit; exact hv₀_crit
      refine ⟨Y.zero_mem, g v₀, hv₀_pos, fun y hy ↦ ?_⟩; rw [sub_zero, sub_zero]
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let u : Y := ((‖y‖ : ℂ)⁻¹) • ⟨y, hy⟩
        have hu_sph : u ∈ Metric.sphere (0 : Y) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hy_pos.le]; exact inv_mul_cancel₀ hy_pos.ne'
        have hu_val : u.1 = ((‖y‖⁻¹ : ℝ) : ℂ) • y := by
          change ((‖y‖ : ℂ)⁻¹) • y = _; rw [← Complex.ofReal_inv]
        have hmin_u : g v₀ ≤ ‖y‖⁻¹ * l1Slack x y := (hv₀_min hu_sph).trans_eq (by
          change l1Slack x u.1 = _; rw [hu_val]
          exact l1Slack_smul_of_nonneg x y (inv_nonneg.mpr hy_pos.le))
        have hmul : g v₀ * ‖y‖ ≤ l1Slack x y := calc
          g v₀ * ‖y‖ ≤ (‖y‖⁻¹ * l1Slack x y) * ‖y‖ := mul_le_mul_of_nonneg_right hmin_u hy_pos.le
          _ = l1Slack x y := by rw [mul_right_comm, inv_mul_cancel₀ hy_pos.ne', one_mul]
        linarith [piLp_one_norm_sub_ge_add_l1Slack x y]

private lemma metricProjSet_sub_eq_singleton_zero {𝕜 E : Type*} [Ring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (Y : Submodule 𝕜 E) {x y₀ : E}
    (huniq : NormedSpace.metricProjSet (Y : Set E) x = {y₀}) :
    y₀ ∈ Y ∧ NormedSpace.metricProjSet (Y : Set E) (x - y₀) = {0} := by
  have hy₀_proj : y₀ ∈ NormedSpace.metricProjSet (Y : Set E) x := huniq ▸ Set.mem_singleton y₀
  have hy₀ : y₀ ∈ Y := NormedSpace.metricProjSet_subset (Y : Set E) x hy₀_proj
  refine ⟨hy₀, Set.ext fun z ↦ ?_⟩
  rw [Set.mem_singleton_iff, NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩]
  refine ⟨fun ⟨hzY, hz_min⟩ ↦ ?_, ?_⟩
  · have hmem : z + y₀ ∈ NormedSpace.metricProjSet (Y : Set E) x :=
      (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mpr
        ⟨Y.add_mem hzY hy₀, fun w hw ↦ by
          rw [show x - (z + y₀) = (x - y₀) - z by abel, show x - w = (x - y₀) - (w - y₀) by abel]
          exact hz_min (w - y₀) (Y.sub_mem hw hy₀)⟩
    rw [huniq, Set.mem_singleton_iff] at hmem; simpa using congrArg (· - y₀) hmem
  · rintro rfl
    have hy₀_min :=
      (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le ⟨0, Y.zero_mem⟩).mp hy₀_proj
    refine ⟨Y.zero_mem, fun w hw ↦ ?_⟩
    rw [sub_zero, show (x - y₀) - w = x - (w + y₀) by abel]
    exact hy₀_min.2 (w + y₀) (Y.add_mem hw hy₀)
private lemma twrl1_zero {n : ℕ} (Y : Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)))
    {x : PiLp 1 (fun _ : Fin n ↦ ℂ)}
    (huniq0 : NormedSpace.metricProjSet (Y : Set (PiLp 1 (fun _ : Fin n ↦ ℂ))) x = {0}) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set (PiLp 1 (fun _ : Fin n ↦ ℂ))) x 0 := by
  have h0 : (0 : PiLp 1 (fun _ : Fin n ↦ ℂ)) ∈ NormedSpace.metricProjSet (Y : Set _) x :=
    huniq0 ▸ Set.mem_singleton 0
  by_cases hcrit_empty : l1CriticalSphere x Y = ∅
  · exact ((twrl1_one_iff_criticalSphere_empty h0).mpr hcrit_empty).mono_exponent one_le_two
  · obtain ⟨y_crit, hy_crit⟩ := Set.nonempty_iff_ne_empty.mpr hcrit_empty
    have : ProperSpace Y := FiniteDimensional.proper_rclike ℂ Y
    let S_ne : Finset (Fin n) := Finset.univ.filter fun j ↦ x j ≠ 0
    have hS_ne : S_ne.Nonempty := by
      by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
      have hS_eq : Finset.univ.filter (fun j : Fin n ↦ x j = 0) = Finset.univ := by
        ext j; have hj : j ∉ S_ne := hnot ▸ Finset.notMem_empty j; simpa [S_ne] using hj
      obtain ⟨hyn, hyeq⟩ := mem_l1CriticalSphere_iff.mp hy_crit
      change ‖∑ j ∈ S_ne, _‖ = _ at hyeq
      rw [hnot, hS_eq, Finset.sum_empty, norm_zero, ← piLp_one_norm_eq_sum, hyn] at hyeq
      norm_num at hyeq
    let ψ : Y → ℝ := fun y ↦ ∑ j ∈ S_ne, (star (x j) * y.1 j).im ^ 2
    have hψ_cont : Continuous ψ := continuous_sum_finset _ _ fun j _ ↦ (Complex.continuous_im.comp
      (continuous_const.mul ((continuous_piLp_apply j).comp continuous_subtype_val))).pow 2
    let g : Y → ℝ := fun y ↦ l1Slack x y.1
    have hg_cont : Continuous g := (continuous_l1Slack x).comp continuous_subtype_val
    have hg_nn (y : Y) : 0 ≤ g y :=
      sub_nonneg.mpr ((lemchar_piLp_one_bestApprox Y x).mp h0 y.1 y.2)
    have hcrit_eq : l1CriticalSphere x Y = Metric.sphere (0 : Y) 1 ∩ {y : Y | g y = 0} := by
      ext y; simp only [mem_l1CriticalSphere_iff, Set.mem_inter_iff, mem_sphere_zero_iff_norm,
        Set.mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
      change _ ↔ (∑ j ∈ {j | x j = 0}, ‖y.1 j‖) -
        ‖∑ j ∈ {j | x j ≠ 0}, (star (x j) / (‖x j‖ : ℂ)) * y.1 j‖ = 0
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hcrit_compact : IsCompact (l1CriticalSphere x Y) :=
      hcrit_eq ▸ (isCompact_sphere (0 : Y) 1).inter_right (isClosed_eq hg_cont continuous_const)
    obtain ⟨w₀, hw₀_crit, hw₀_min⟩ :=
      hcrit_compact.exists_isMinOn ⟨y_crit, hy_crit⟩ hψ_cont.continuousOn
    have hψ_pos : ∀ y ∈ l1CriticalSphere x Y, 0 < ψ y := fun y hyc ↦ by
      obtain ⟨hy_norm, hy_sum⟩ := mem_l1CriticalSphere_iff.mp hyc
      have hy_ne : y.1 ≠ 0 := fun h0_eq ↦ by rw [h0_eq, norm_zero] at hy_norm; norm_num at hy_norm
      by_contra! hψ_le
      have hψ_zero : ψ y = 0 := le_antisymm hψ_le (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      have him_zero : ∀ j ∈ S_ne, (star (x j) * y.1 j).im = 0 := fun j hj ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hψ_zero j hj)
      let T : ℂ := ∑ j ∈ S_ne, (star (x j) / (‖x j‖ : ℂ)) * y.1 j
      have hT_im : T.im = 0 := by
        change (∑ j ∈ S_ne, (star (x j) / (‖x j‖ : ℂ)) * y.1 j).im = 0; rw [Complex.im_sum]
        exact Finset.sum_eq_zero fun j hj ↦ by rw [star_div_norm_mul_im, him_zero j hj, zero_div]
      have hT_eq_re : T = (T.re : ℂ) := Complex.ext rfl (by simp [hT_im])
      have hT_norm : |T.re| = ∑ j ∈ {j | x j = 0}, ‖y.1 j‖ :=
        (Real.norm_eq_abs T.re).symm.trans
          ((Complex.norm_real T.re).symm.trans (hT_eq_re ▸ hy_sum))
      have huniq_char := ((lemchar_piLp_one_uniqueBestApprox Y x).mp huniq0).2
      rcases eq_or_eq_neg_of_abs_eq hT_norm with hTre | hTre
      · obtain ⟨j, hjx, hjim⟩ := huniq_char y.1 y.2 hy_ne
          (by rw [show ∑ j ∈ {j | x j ≠ 0}, _ = T from rfl, hT_eq_re, hTre, Complex.ofReal_sum])
        exact hjim (him_zero j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjx⟩))
      · have hT_neg : ∑ j ∈ S_ne, (star (x j) / (‖x j‖ : ℂ)) * (-y.1) j =
            (∑ j ∈ {j | x j = 0}, ‖(-y.1) j‖ : ℂ) := by
          have h1 : ∑ j ∈ S_ne, (star (x j) / (‖x j‖ : ℂ)) * (-y.1) j = -T := by
            change ∑ j ∈ S_ne, (star (x j) / (‖x j‖ : ℂ)) * (-y.1 j) = -∑ j ∈ S_ne, _
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ mul_neg _ _
          have h2 : ∑ j ∈ {j | x j = 0}, (‖(-y.1) j‖ : ℂ) = ∑ j ∈ {j | x j = 0}, (‖y.1 j‖ : ℂ) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [WithLp.ofLp_neg, Pi.neg_apply, norm_neg]
          rw [h1, h2, hT_eq_re, hTre, Complex.ofReal_neg, neg_neg, Complex.ofReal_sum]
        obtain ⟨j, hjx, hjim⟩ := huniq_char (-y.1) (Y.neg_mem y.2) (neg_ne_zero.mpr hy_ne) hT_neg
        have hj0 := him_zero j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjx⟩)
        exact hjim (by
          change (star (x j) * (-y.1 j)).im = 0; rw [mul_neg, Complex.neg_im, hj0, neg_zero])
    let c : ℝ := ψ w₀; have hc_pos : 0 < c := hψ_pos w₀ hw₀_crit
    obtain ⟨ε, hε_pos, hε_imp⟩ :
        ∃ ε > 0, ∀ u ∈ Metric.sphere (0 : Y) 1, g u ≤ ε → c / 2 ≤ ψ u := by
      let K : Set Y := Metric.sphere (0 : Y) 1 ∩ {u : Y | ψ u ≤ c / 2}
      by_cases hKne : K.Nonempty
      · obtain ⟨k₀, hk₀K, hk₀_min⟩ := ((isCompact_sphere (0 : Y) 1).inter_right
          (isClosed_le hψ_cont continuous_const)).exists_isMinOn hKne hg_cont.continuousOn
        have hk₀_pos : 0 < g k₀ := lt_of_le_of_ne (hg_nn k₀) fun heq ↦ by
          have hk₀_crit : k₀ ∈ l1CriticalSphere x Y := by rw [hcrit_eq]; exact ⟨hk₀K.1, heq.symm⟩
          have hw₀_le : c ≤ ψ k₀ := hw₀_min hk₀_crit
          have hk₀_le : ψ k₀ ≤ c / 2 := hk₀K.2; linarith
        refine ⟨g k₀ / 2, half_pos hk₀_pos, fun u hu_sph hgu ↦ ?_⟩
        by_contra! hlt; have hk₀_le_u : g k₀ ≤ g u := hk₀_min ⟨hu_sph, hlt.le⟩; linarith
      · refine ⟨1, zero_lt_one, fun u hu_sph _ ↦ ?_⟩
        by_contra! hlt; exact hKne ⟨u, hu_sph, hlt.le⟩
    let d : ℝ := (1 / 2 : ℝ) * S_ne.inf' hS_ne (fun j ↦ ‖x j‖)
    have hd_pos : 0 < d := mul_pos (by norm_num)
      ((Finset.lt_inf'_iff hS_ne).mpr fun j hj ↦ norm_pos_iff.mpr (Finset.mem_filter.mp hj).2)
    let Mx : ℝ := S_ne.sup' hS_ne (fun j ↦ ‖x j‖)
    have hMx_pos : 0 < Mx := let ⟨j₀, hj₀⟩ := hS_ne; (norm_pos_iff.mpr
      (Finset.mem_filter.mp hj₀).2).trans_le (Finset.le_sup' (fun j ↦ ‖x j‖) hj₀)
    let c_loc : ℝ := min (ε / d) (c / (8 * Mx ^ 3))
    have hc_loc_pos : 0 < c_loc := lt_min (div_pos hε_pos hd_pos) (by positivity)
    refine Y.isStronglyUniqueBestApprox_two_of_local_norm_sq huniq0 hd_pos hc_loc_pos
      fun y hy hyd ↦ ?_
    by_cases hy0 : y = 0
    · simp [hy0]
    · let t : ℝ := ‖y‖; have ht_pos : 0 < t := norm_pos_iff.mpr hy0
      let u : Y := ((t : ℂ)⁻¹) • ⟨y, hy⟩
      have hu_sph : u ∈ Metric.sphere (0 : Y) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]; exact inv_mul_cancel₀ ht_pos.ne'
      have hy_eq_tu : y = (t : ℂ) • u.1 := by
        change y = (t : ℂ) • ((t : ℂ)⁻¹ • y)
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne'), one_smul]
      by_cases hgu : g u ≤ ε
      · have hψ_ge : c / 2 ≤ ψ u := hε_imp u hu_sph hgu
        have hu_norm : ‖u.1‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hu_sph
        have htu_le : ∀ j ∈ S_ne, ‖(t : ℂ) * u.1 j‖ ≤ ‖x j‖ / 2 := fun j hj ↦ by
          have huj_le : ‖u.1 j‖ ≤ 1 := by
            rw [← hu_norm, piLp_one_norm_eq_sum]
            exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (u.1 i)) (Finset.mem_univ j)
          have hxj_ge : 2 * d ≤ ‖x j‖ := by
            have := Finset.inf'_le (fun i ↦ ‖x i‖) hj; dsimp [d]; linarith
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          linarith [mul_le_mul hyd huj_le (norm_nonneg _) hd_pos.le]
        have hsplit : ‖x - (t : ℂ) • u.1‖ =
            (∑ j ∈ S_ne, ‖x j - (t : ℂ) * u.1 j‖) + t * ∑ j ∈ {j | x j = 0}, ‖u.1 j‖ := by
          rw [piLp_one_norm_eq_sum, sum_support_split x]
          exact congrArg₂ (· + ·) rfl
            (sum_norm_sub_smul_eq_zero_part (fun j ↦ x j) (fun j ↦ u.1 j) ht_pos.le)
        have h_ne_part := sum_ineqcompl2_le (fun j ↦ x j) (fun j ↦ u.1 j) t htu_le
        have hlin_nn : 0 ≤ t * ((∑ j ∈ {j | x j = 0}, ‖u.1 j‖) -
            (∑ j ∈ S_ne, (star (x j) / (‖x j‖ : ℂ)) * u.1 j).re) :=
          mul_nonneg ht_pos.le (by
            have := Complex.re_le_norm (∑ j ∈ S_ne, (star (x j) / (‖x j‖ : ℂ)) * u.1 j)
            have : 0 ≤ (∑ j ∈ {j | x j = 0}, ‖u.1 j‖) -
                ‖∑ j ∈ S_ne, (star (x j) / (‖x j‖ : ℂ)) * u.1 j‖ := hg_nn u; linarith)
        have hsum_ge : ψ u / (4 * Mx ^ 3) ≤
            ∑ j ∈ S_ne, (star (x j) * u.1 j).im ^ 2 / (4 * ‖x j‖ ^ 3) := by
          rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have : 0 < ‖x j‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hj).2
          have : ‖x j‖ ≤ Mx := Finset.le_sup' (fun i ↦ ‖x i‖) hj
          exact inv_anti₀ (by positivity) (by gcongr)
        have hquad_ge : c_loc * t ^ 2 ≤
            t ^ 2 * ∑ j ∈ S_ne, (star (x j) * u.1 j).im ^ 2 / (4 * ‖x j‖ ^ 3) := calc
          c_loc * t ^ 2 ≤ (c / (8 * Mx ^ 3)) * t ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg t)
          _ = t ^ 2 * ((c / 2) / (4 * Mx ^ 3)) := by ring
          _ ≤ t ^ 2 * (ψ u / (4 * Mx ^ 3)) := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg t)
        have hx_sum : ‖x‖ = ∑ j ∈ S_ne, ‖x j‖ :=
          (piLp_one_norm_eq_sum x).trans (sum_norm_support_eq x).symm
        have hxy_eq : ‖x - y‖ = ‖x - (t : ℂ) • u.1‖ := by rw [hy_eq_tu]
        change ‖x‖ + c_loc * t ^ 2 ≤ ‖x - y‖
        change (∑ j ∈ S_ne, ‖x j‖) - t * (∑ j ∈ S_ne, (star (x j) / (‖x j‖ : ℂ)) * u.1 j).re +
          t ^ 2 * ∑ j ∈ S_ne, (star (x j) * u.1 j).im ^ 2 / (4 * ‖x j‖ ^ 3) ≤
            ∑ j ∈ S_ne, ‖x j - (t : ℂ) * u.1 j‖ at h_ne_part; linarith
      · push Not at hgu
        have hslack_ge : ε * t ≤ l1Slack x y := by
          have : l1Slack x y = t * g u := by
            rw [hy_eq_tu]; exact l1Slack_smul_of_nonneg x u.1 ht_pos.le
          nlinarith
        have hcloc_le : c_loc * t ^ 2 ≤ ε * t := calc
          c_loc * t ^ 2 ≤ (ε / d) * t ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg t)
          _ = (ε * t) * (t / d) := by ring
          _ ≤ (ε * t) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hd_pos).mpr hyd) (by positivity)
          _ = ε * t := mul_one _
        change ‖x‖ + c_loc * t ^ 2 ≤ ‖x - y‖
        linarith [piLp_one_norm_sub_ge_add_l1Slack x y]
/-- Every unique best approximation in a linear subspace `Y` of complex `ℓ₁^n` is automatically a
`2`-strongly unique best approximation. -/
theorem twrl1 {n : ℕ} (Y : Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)))
    {x y₀ : PiLp 1 (fun _ : Fin n ↦ ℂ)}
    (huniq : NormedSpace.metricProjSet (Y : Set (PiLp 1 (fun _ : Fin n ↦ ℂ))) x = {y₀}) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (Y : Set (PiLp 1 (fun _ : Fin n ↦ ℂ))) x y₀ := by
  obtain ⟨hy₀, huniq0⟩ := metricProjSet_sub_eq_singleton_zero Y huniq
  exact (Y.isStronglyUniqueBestApprox_sub_iff 2 x hy₀).mp (twrl1_zero Y huniq0)
/-! ### Sharpness of exponent $2$ in complex $\ell_1^n$ ($n \ge 4$) -/
/-- The generator `y = (1, -1, i, -i, 0, ..., 0)` in complex `ℓ₁^n` (`4 ≤ n`). -/
noncomputable def l1ExampleY (n : ℕ) : PiLp 1 (fun _ : Fin n ↦ ℂ) :=
  WithLp.toLp 1 fun j : Fin n ↦ if j.1 = 0 then 1 else if j.1 = 1 then -1
    else if j.1 = 2 then Complex.I else if j.1 = 3 then -Complex.I else 0
/-- Definitional expansion of `l1ExampleY`. -/
theorem l1ExampleY_def (n : ℕ) :
    l1ExampleY n = WithLp.toLp 1 fun j : Fin n ↦ if j.1 = 0 then 1 else if j.1 = 1 then -1
      else if j.1 = 2 then Complex.I else if j.1 = 3 then -Complex.I else 0 := by rfl
/-- Coordinate evaluation of `l1ExampleY`. -/
@[simp] theorem l1ExampleY_apply (n : ℕ) (j : Fin n) :
    l1ExampleY n j = if j.1 = 0 then 1 else if j.1 = 1 then -1
      else if j.1 = 2 then Complex.I else if j.1 = 3 then -Complex.I else 0 := by rfl
/-- The `1`-dimensional subspace `Y = span_ℂ {l1ExampleY n}` of complex `ℓ₁^n`. -/
noncomputable def l1ExampleSubspace (n : ℕ) :
    Submodule ℂ (PiLp 1 (fun _ : Fin n ↦ ℂ)) := ℂ ∙ l1ExampleY n
/-- Definitional expansion of `l1ExampleSubspace`. -/
theorem l1ExampleSubspace_def (n : ℕ) :
    l1ExampleSubspace n = ℂ ∙ l1ExampleY n := by rfl
/-- Membership characterization for `l1ExampleSubspace`. -/
@[simp] theorem mem_l1ExampleSubspace_iff {n : ℕ} {z : PiLp 1 (fun _ : Fin n ↦ ℂ)} :
    z ∈ l1ExampleSubspace n ↔ ∃ c : ℂ, c • l1ExampleY n = z := Submodule.mem_span_singleton
/-- The target vector `x = (1, 1, 1, 1, 0, ..., 0)` in complex `ℓ₁^n` (`4 ≤ n`). -/
noncomputable def l1ExampleX (n : ℕ) : PiLp 1 (fun _ : Fin n ↦ ℂ) :=
  WithLp.toLp 1 fun j : Fin n ↦ if j.1 < 4 then 1 else 0
/-- Definitional expansion of `l1ExampleX`. -/
theorem l1ExampleX_def (n : ℕ) :
    l1ExampleX n = WithLp.toLp 1 fun j : Fin n ↦ if j.1 < 4 then 1 else 0 := by rfl
/-- Coordinate evaluation of `l1ExampleX`. -/
@[simp] theorem l1ExampleX_apply (n : ℕ) (j : Fin n) :
    l1ExampleX n j = if j.1 < 4 then 1 else 0 := by rfl
private def l1FirstFour (n : ℕ) (hn : 4 ≤ n) : Finset (Fin n) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
private lemma support_l1ExampleX (n : ℕ) (hn : 4 ≤ n) :
    Finset.univ.filter (fun j : Fin n ↦ l1ExampleX n j ≠ 0) = l1FirstFour n hn := by
  ext j; have := j.2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, l1ExampleX_apply,
    ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, l1FirstFour, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]; omega
private lemma sum_l1FirstFour {M : Type*} [AddCommMonoid M] (n : ℕ) (hn : 4 ≤ n) (f : Fin n → M) :
    ∑ j ∈ l1FirstFour n hn, f j =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  dsimp [l1FirstFour]; rw [Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_singleton]; abel
private lemma l1ExampleY_eq_zero_of_four_le {n : ℕ} {j : Fin n} (hj : 4 ≤ j.1) :
    l1ExampleY n j = 0 := by rw [l1ExampleY_apply]; split_ifs <;> first | omega | rfl
/-- `0` is the unique best approximation to `l1ExampleX n` in `l1ExampleSubspace n` (`4 ≤ n`). -/
theorem l1Example_uniqueBestApprox (n : ℕ) (hn : 4 ≤ n) :
    NormedSpace.metricProjSet (l1ExampleSubspace n : Set _) (l1ExampleX n) = {0} := by
  have h0 : (0 : PiLp 1 (fun _ : Fin n ↦ ℂ)) ∈
      NormedSpace.metricProjSet (l1ExampleSubspace n : Set _) (l1ExampleX n) := by
    rw [lemchar_piLp_one_bestApprox]; intro z hz
    obtain ⟨c, rfl⟩ := mem_l1ExampleSubspace_iff.mp hz
    have hsum0 : ∑ j ∈ {j : Fin n | l1ExampleX n j ≠ 0},
        (star (l1ExampleX n j) / (‖l1ExampleX n j‖ : ℂ)) * (c • l1ExampleY n) j = 0 := by
      rw [support_l1ExampleX n hn, sum_l1FirstFour]; simp [l1ExampleX_apply, l1ExampleY_apply]
    rw [hsum0, norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [lemchar_piLp_one_uniqueBestApprox]; refine ⟨h0, fun z hz hz_ne _ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mem_l1ExampleSubspace_iff.mp hz
  have hc_ne : c ≠ 0 := fun hc0 ↦ hz_ne (by simp [hc0])
  by_cases hcim : c.im ≠ 0
  · refine ⟨⟨0, by omega⟩, by simp [l1ExampleX_apply], ?_⟩
    change (star (l1ExampleX n ⟨0, by omega⟩) * (c * l1ExampleY n ⟨0, by omega⟩)).im ≠ 0
    simpa [l1ExampleX_apply, l1ExampleY_apply] using hcim
  · push Not at hcim; have hcre : c.re ≠ 0 := fun hcre0 ↦ hc_ne (Complex.ext hcre0 hcim)
    refine ⟨⟨2, by omega⟩, by simp [l1ExampleX_apply], ?_⟩
    change (star (l1ExampleX n ⟨2, by omega⟩) * (c * l1ExampleY n ⟨2, by omega⟩)).im ≠ 0
    simpa [l1ExampleX_apply, l1ExampleY_apply, Complex.mul_im] using hcre
/-- `0` is a `2`-strongly unique best approximation to `l1ExampleX n` in `l1ExampleSubspace n`
(`4 ≤ n`). -/
theorem l1Example_two_stronglyUnique (n : ℕ) (hn : 4 ≤ n) :
    NormedSpace.IsStronglyUniqueBestApprox 2 (l1ExampleSubspace n : Set _)
      (l1ExampleX n) 0 := twrl1 (l1ExampleSubspace n) (l1Example_uniqueBestApprox n hn)
/-- For every `α < 2`, `0` is **not** an `α`-strongly unique best approximation to `l1ExampleX n`
in `l1ExampleSubspace n` (`4 ≤ n`). -/
theorem l1Example_not_lt_two_stronglyUnique (n : ℕ) (hn : 4 ≤ n) {α : ℝ} (hα : α < 2) :
    ¬ NormedSpace.IsStronglyUniqueBestApprox α (l1ExampleSubspace n : Set _)
      (l1ExampleX n) 0 := by
  intro hstrong
  obtain ⟨hα1, -, r, hr_pos, hr_ineq⟩ := NormedSpace.isStronglyUniqueBestApprox_iff.mp hstrong
  have hnormX : ‖l1ExampleX n‖ = 4 := by
    rw [piLp_one_norm_eq_sum, ← sum_norm_support_eq, support_l1ExampleX n hn, sum_l1FirstFour]
    norm_num [l1ExampleX_apply]
  have hnormY : ‖l1ExampleY n‖ = 4 := by
    rw [piLp_one_norm_eq_sum, sum_support_split (fun j ↦ l1ExampleX n j),
      support_l1ExampleX n hn, sum_l1FirstFour, Finset.sum_eq_zero fun j hj ↦ by
        have hjge : 4 ≤ j.1 := by simpa [l1ExampleX_apply] using (Finset.mem_filter.mp hj).2
        rw [l1ExampleY_eq_zero_of_four_le hjge, norm_zero], add_zero]; norm_num [l1ExampleY_apply]
  have hfor_t : ∀ t : ℝ, 0 < t → t < 1 → r ≤ t ^ (2 - α) := fun t ht0 ht1 ↦ by
    let z : PiLp 1 (fun _ : Fin n ↦ ℂ) := (t : ℂ) • l1ExampleY n
    have hlow := hr_ineq z
      ((l1ExampleSubspace n).smul_mem (t : ℂ) (Submodule.mem_span_singleton_self _))
    rw [sub_zero, sub_zero, hnormX] at hlow
    have hz_norm : ‖z‖ = 4 * t := by simp [z, norm_smul, abs_of_pos ht0, hnormY, mul_comm]
    have hxz_norm : ‖l1ExampleX n - z‖ = 2 + 2 * Real.sqrt (1 + t ^ 2) := by
      rw [piLp_one_norm_eq_sum, sum_support_split (fun j ↦ l1ExampleX n j),
        support_l1ExampleX n hn, sum_l1FirstFour, Finset.sum_eq_zero fun j hj ↦ by
          have hjge : 4 ≤ j.1 := by simpa [l1ExampleX_apply] using (Finset.mem_filter.mp hj).2
          change ‖l1ExampleX n j - (t : ℂ) * l1ExampleY n j‖ = 0
          rw [show l1ExampleX n j = 0 by simp [l1ExampleX_apply, hjge],
            l1ExampleY_eq_zero_of_four_le hjge]; simp, add_zero]
      have h0 : ‖(l1ExampleX n - z) ⟨0, by omega⟩‖ = 1 - t := by
        change ‖l1ExampleX n ⟨0, by omega⟩ - (t : ℂ) * l1ExampleY n ⟨0, by omega⟩‖ = 1 - t
        rw [l1ExampleX_apply, l1ExampleY_apply]; norm_num; rw [← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h1 : ‖(l1ExampleX n - z) ⟨1, by omega⟩‖ = 1 + t := by
        change ‖l1ExampleX n ⟨1, by omega⟩ - (t : ℂ) * l1ExampleY n ⟨1, by omega⟩‖ = 1 + t
        simp only [l1ExampleX_apply, l1ExampleY_apply]; norm_num
        rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      have h23 (k : ℕ) (hk : k = 2 ∨ k = 3) :
          ‖(l1ExampleX n - z) ⟨k, by omega⟩‖ = Real.sqrt (1 + t ^ 2) := by
        change ‖l1ExampleX n ⟨k, by omega⟩ - (t : ℂ) * l1ExampleY n ⟨k, by omega⟩‖ = _
        rcases hk with rfl | rfl <;>
          (simp only [l1ExampleX_apply, l1ExampleY_apply]; norm_num;
           rw [Complex.norm_def, Complex.normSq_apply]; simp [sq])
      rw [h0, h1, h23 2 (Or.inl rfl), h23 3 (Or.inr rfl)]; ring
    have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg t]⟩
    have hrpow_le : ‖l1ExampleX n - z‖ ^ α ≤ (4 : ℝ) ^ α * (1 + t ^ 2 / 4) ^ α :=
      (Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by linarith)).trans_eq
        (Real.mul_rpow (by norm_num) (by positivity))
    have ht2_lt : t ^ 2 < 1 := by nlinarith
    have hexp_le : (1 + t ^ 2 / 4) ^ α ≤ 1 + t ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t]) hα.le).trans
        ((Real.rpow_two _).trans_le (by nlinarith [sq_nonneg t, ht2_lt]))
    have h4pos : 0 < (4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have hcomb : (4 : ℝ) ^ α * (1 + r * t ^ α) ≤ (4 : ℝ) ^ α * (1 + t ^ 2) := calc
      (4 : ℝ) ^ α * (1 + r * t ^ α) = (4 : ℝ) ^ α + r * ‖z‖ ^ α := by
        rw [hz_norm, Real.mul_rpow (by norm_num) ht0.le]; ring
      _ ≤ ‖l1ExampleX n - z‖ ^ α := hlow
      _ ≤ (4 : ℝ) ^ α * (1 + t ^ 2) := hrpow_le.trans (mul_le_mul_of_nonneg_left hexp_le h4pos.le)
    have hrt : t ^ α * r ≤ t ^ α * t ^ (2 - α) := by
      rw [mul_comm (t ^ α) r, ← Real.rpow_add ht0, add_sub_cancel, Real.rpow_two]
      linarith [le_of_mul_le_mul_left hcomb h4pos]
    exact le_of_mul_le_mul_left hrt (Real.rpow_pos_of_pos ht0 α)
  have hp : 0 < 2 - α := sub_pos.mpr hα; let u : ℝ := min (r / 2) (1 / 2)
  have hu_pos : 0 < u := lt_min (half_pos hr_pos) (by norm_num)
  have ht₀_pow : (u ^ (1 / (2 - α))) ^ (2 - α) = u := by
    rw [← Real.rpow_mul hu_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hle := hfor_t (u ^ (1 / (2 - α))) (Real.rpow_pos_of_pos hu_pos _)
    (Real.rpow_lt_one hu_pos.le ((min_le_right _ _).trans_lt (by norm_num)) (one_div_pos.mpr hp))
  linarith [min_le_left (r / 2) (1 / 2)]
end
end Papers.arxiv_2504_03542
