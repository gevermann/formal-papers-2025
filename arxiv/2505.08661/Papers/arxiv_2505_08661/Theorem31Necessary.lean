module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Chen, X. Zhang, "Composition Operators
   on $\bf H^{p,q,s}(B_{n})$ of $\bf \mathbb{C}^{n}$", arXiv:2505.08661,
   https://arxiv.org/abs/2505.08661. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_08661/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2505_08661.Operators
public import Papers.arxiv_2505_08661.Spaces

import PaperLib.Analysis.SeveralComplexVariables.BilinearForelliRudin
import PaperLib.Analysis.SeveralComplexVariables.ForelliRudin
import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2505_08661.Compactness
import Papers.arxiv_2505_08661.Lemmas
import Papers.arxiv_2505_08661.SpaceNorms

/-!
# Theorem 3.1 (2)–(4): Test Kernels and Necessary/Contraction Conditions (`arXiv:2505.08661`)

This module formalizes the normalized test kernels `testKernel`, their uniform `H^{p,q,s}(B_n)`
membership and norm bounds via the six-regime two-point Forelli–Rudin spherical estimates,
their locally uniform convergence to `0` on `B_n`, and parts (2), (3), and (4) of Theorem 3.1
of Hongxin Chen and Xuejun Zhang, *Composition Operators on $H^{p,q,s}(B_n)$ of $\mathbb{C}^n$*
(`arXiv:2505.08661`).

## Main declarations

* `testKernel`, `testKernel_def`, `testKernel_apply`, `testKernel_self`,
  `differentiableOn_testKernel`: normalized test kernels and their holomorphicity and diagonal
  evaluation.
* `memHpqsSpace_testKernel_and_norm_le`: uniform `H^{p,q,s}(B_n)` membership and norm bound for
  `testKernel p q t w` across `w ∈ B_n`.
* `tendstoLocallyUniformlyOn_testKernel_zero`: locally uniform convergence to `0` on `B_n` as
  `‖b j‖ → 1`.
* `theorem_3_1_part2`: compactness of `C_φ` on `H^{p,q,s}(B_n)` (`q + n > 0`) implies the
  boundary condition `(3.1)`.
* `theorem_3_1_part3`: `‖φ‖_∞ < 1` implies compactness of `C_φ` on `H^{p,q,s}(B_n)`.
* `theorem_3_1_part4`: boundedness of `C_φ` on `H^{p,q,s}(B_n)` implies the integral condition
  `(3.2)` for every `t > 0`.

## Source correspondence

Corresponds to `Composition_Operators.tex`, Section 3:
* Theorem 3.1(2) and test functions `g_j` (lines 249, 255–258, 285–301).
* Theorem 3.1(3) (lines 249, 260, 305–313).
* Theorem 3.1(4) and test functions `f_w` (lines 249, 264–267, 315–332).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08661

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### 1. Test kernels and private arithmetic/geometric helpers -/

section TestKernelSection

private lemma neZero_of_lt_natCast {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsn : s < (n : ℝ)) :
    NeZero n :=
  ⟨fun hn ↦ by subst hn; simp only [Nat.cast_zero] at hsn; linarith⟩

private lemma one_sub_norm_sq_pos_t31 {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hz
  nlinarith [norm_nonneg z]

private lemma one_sub_inner_re_pos_t31 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {a z : E} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    0 < (1 - ⟪a, z⟫_ℂ).re := by
  have hcs : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  have hre : (⟪a, z⟫_ℂ).re ≤ ‖⟪a, z⟫_ℂ‖ := Complex.re_le_norm _
  have hmul : ‖a‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg z]
  rw [Complex.sub_re, Complex.one_re]
  linarith

private lemma norm_one_sub_inner_comm_t31 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) : ‖1 - ⟪x, y⟫_ℂ‖ = ‖1 - ⟪y, x⟫_ℂ‖ := by
  have h := Complex.norm_conj (1 - ⟪x, y⟫_ℂ)
  rw [map_sub, map_one, inner_conj_symm] at h
  exact h.symm

private lemma one_sub_norm_le_norm_one_sub_inner_t31 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hy : ‖y‖ ≤ 1) : 1 - ‖x‖ ≤ ‖1 - ⟪x, y⟫_ℂ‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) ⟪x, y⟫_ℂ
  rw [norm_one] at htri
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x y
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma norm_one_sub_inner_pos_t31 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) :
    0 < ‖1 - ⟪x, y⟫_ℂ‖ :=
  lt_of_lt_of_le (sub_pos.mpr hx) (one_sub_norm_le_norm_one_sub_inner_t31 hy)

private lemma norm_one_sub_inner_le_two_t31 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖1 - ⟪x, y⟫_ℂ‖ ≤ 2 := by
  have htri := norm_sub_le (1 : ℂ) ⟪x, y⟫_ℂ
  rw [norm_one] at htri
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x y
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma norm_cpow_ofReal_eq_t31 {z : ℂ} {a : ℝ} (hz : z ≠ 0) :
    ‖z ^ (a : ℂ)‖ = ‖z‖ ^ a := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.log_re, mul_zero, sub_zero,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma norm_cpow_ofReal_of_pos_t31 {z : ℂ} {a : ℝ} (ha : 0 < a) :
    ‖z ^ (a : ℂ)‖ = ‖z‖ ^ a := by
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr ha.ne'), norm_zero, Real.zero_rpow ha.ne']
  · exact norm_cpow_ofReal_eq_t31 hz

private lemma one_le_exp_one : (1 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma log_exp_div_le {ε x : ℝ} (hε : 0 < ε) (hx0 : 0 < x) (hx2 : x ≤ 2) :
    Real.log (Real.exp 1 / x) ≤ (2 ^ ε + 1 / ε) * x ^ (-ε) := by
  have hlog_eq : Real.log (Real.exp 1 / x) = 1 + (1 / ε) * Real.log (x ^ (-ε)) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hx0.ne', Real.log_exp, Real.log_rpow hx0 (-ε)]
    field_simp [hε.ne']
    ring
  have hlog_le : Real.log (x ^ (-ε)) ≤ x ^ (-ε) := by
    have h := Real.add_one_le_exp (Real.log (x ^ (-ε)))
    rw [Real.exp_log (Real.rpow_pos_of_pos hx0 _)] at h
    linarith
  have h1_le : 1 ≤ 2 ^ ε * x ^ (-ε) := by
    have hpow : (2 : ℝ) ^ (-ε) ≤ x ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos hx0 hx2 (neg_nonpos.mpr hε.le)
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg two_pos.le ε)
    rwa [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero] at hmul
  have h2_le : (1 / ε) * Real.log (x ^ (-ε)) ≤ (1 / ε) * x ^ (-ε) :=
    mul_le_mul_of_nonneg_left hlog_le (by positivity)
  rw [hlog_eq]
  linarith

/-- Normalized test kernel `f_w(z) = (1 - ‖w‖²)^{t/p} / (1 - ⟪w, z⟫_ℂ)^{(q+n+t)/p}` on `B_n`.
The variable `z` sits in the second slot of `⟪w, z⟫_ℂ` so that `z ↦ testKernel p q t w z` is
holomorphic on `B_n`. -/
noncomputable def testKernel {n : ℕ} (p q t : ℝ)
    (w z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ ((t / p : ℝ) : ℂ) /
    (1 - ⟪w, z⟫_ℂ) ^ (((q + (n : ℝ) + t) / p : ℝ) : ℂ)

/-- Defining equality for `testKernel`. -/
theorem testKernel_def {n : ℕ} (p q t : ℝ) (w : EuclideanSpace ℂ (Fin n)) :
    testKernel p q t w = fun z ↦
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ ((t / p : ℝ) : ℂ) /
        (1 - ⟪w, z⟫_ℂ) ^ (((q + (n : ℝ) + t) / p : ℝ) : ℂ) := by
  rfl

/-- Evaluation of `testKernel`. -/
@[simp]
theorem testKernel_apply {n : ℕ} (p q t : ℝ) (w z : EuclideanSpace ℂ (Fin n)) :
    testKernel p q t w z =
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ ((t / p : ℝ) : ℂ) /
        (1 - ⟪w, z⟫_ℂ) ^ (((q + (n : ℝ) + t) / p : ℝ) : ℂ) := by
  rfl

/-- Diagonal evaluation of `testKernel` at `z = w ∈ B_n`. -/
theorem testKernel_self {n : ℕ} {p q t : ℝ} (hp : 0 < p)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ∈ Metric.ball 0 1) :
    testKernel p q t w w =
      (((1 - ‖w‖ ^ 2) ^ (-((q + (n : ℝ)) / p)) : ℝ) : ℂ) := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_t31 hw
  have hsub : (1 : ℂ) - ⟪w, w⟫_ℂ = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [testKernel_apply, hsub, ← Complex.ofReal_cpow h1w.le, ← Complex.ofReal_cpow h1w.le,
    ← Complex.ofReal_div, ← Real.rpow_sub h1w]
  congr 2
  field_simp [hp.ne']
  ring

/-- For every `w ∈ B_n`, `z ↦ testKernel p q t w z` is holomorphic on `B_n`. -/
theorem differentiableOn_testKernel {n : ℕ} (p q t : ℝ)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ∈ Metric.ball 0 1) :
    DifferentiableOn ℂ (testKernel p q t w) (Metric.ball 0 1) := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hlin : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ 1 - ⟪w, z⟫_ℂ) :=
    (differentiable_const 1).sub (innerSL ℂ w).differentiable
  have hden_diff : DifferentiableOn ℂ
      (fun z : EuclideanSpace ℂ (Fin n) ↦
        (1 - ⟪w, z⟫_ℂ) ^ (((q + (n : ℝ) + t) / p : ℝ) : ℂ))
      (Metric.ball 0 1) := fun z hz ↦ by
    refine (hlin.differentiableAt.cpow_const ?_).differentiableWithinAt
    exact Complex.mem_slitPlane_iff.mpr
      (Or.inl (one_sub_inner_re_pos_t31 hw_lt (mem_ball_zero_iff.mp hz)))
  have hden_ne : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      (1 - ⟪w, z⟫_ℂ) ^ (((q + (n : ℝ) + t) / p : ℝ) : ℂ) ≠ 0 := fun z hz ↦ by
    have hre := one_sub_inner_re_pos_t31 hw_lt (mem_ball_zero_iff.mp hz)
    have hne : 1 - ⟪w, z⟫_ℂ ≠ 0 := fun h ↦ by simp [h] at hre
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
  exact ((hden_diff.inv hden_ne).const_mul
    (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ ((t / p : ℝ) : ℂ))).congr
    fun _ _ ↦ (div_eq_mul_inv _ _).symm

private lemma norm_testKernel_rpow_eq {n : ℕ} {p q t : ℝ} (hp : 0 < p) (hqnt : 0 < q + n + t)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ∈ Metric.ball 0 1) (z : EuclideanSpace ℂ (Fin n)) :
    ‖testKernel p q t w z‖ ^ p =
      (1 - ‖w‖ ^ 2) ^ t / ‖1 - ⟪w, z⟫_ℂ‖ ^ (q + (n : ℝ) + t) := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_t31 hw
  have hnum_ne : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1w.ne'
  have hden_pos : 0 < (q + (n : ℝ) + t) / p := div_pos hqnt hp
  rw [testKernel_apply, norm_div, norm_cpow_ofReal_eq_t31 hnum_ne,
    norm_cpow_ofReal_of_pos_t31 hden_pos, Complex.norm_real, Real.norm_of_nonneg h1w.le,
    Real.div_rpow (Real.rpow_nonneg h1w.le _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul h1w.le, ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hp.ne',
    div_mul_cancel₀ _ hp.ne']

end TestKernelSection

/-! ### 2. Uniform `H^{p,q,s}` bound for `testKernel` via two-point Forelli–Rudin estimates -/

section TestKernelNormBound

private lemma norm_ofReal_smul_lt_one {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    ‖(r : ℂ) • x‖ < 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg x) hr.2.le).trans_lt (mem_ball_zero_iff.mp hx)

private lemma one_sub_sq_le_one_sub_smul_sq {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    1 - r ^ 2 ≤ 1 - ‖(r : ℂ) • x‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_pow]
  have hx1 : ‖x‖ ^ 2 ≤ 1 := by
    have := (mem_ball_zero_iff.mp hx).le
    nlinarith [norm_nonneg x]
  linarith [mul_le_of_le_one_right (sq_nonneg r) hx1]

private lemma one_sub_norm_sq_le_one_sub_smul_sq {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {x : EuclideanSpace ℂ (Fin n)} :
    1 - ‖x‖ ^ 2 ≤ 1 - ‖(r : ℂ) • x‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1, mul_pow]
  have hr1 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  linarith [mul_le_of_le_one_left (sq_nonneg ‖x‖) hr1]

private lemma one_sub_norm_sq_le_two_inner {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    1 - ‖x‖ ^ 2 ≤ 2 * ‖1 - ⟪x, y⟫_ℂ‖ := by
  have h1 := one_sub_norm_le_norm_one_sub_inner_t31 (x := x) (y := y) hy.le
  nlinarith [norm_nonneg x]

private lemma prod_weight_le_u {n : ℕ} {q s t r : ℝ} (hqs : 0 ≤ q + s) (ht : 0 < t)
    {a w : EuclideanSpace ℂ (Fin n)} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    let u : EuclideanSpace ℂ (Fin n) := (r : ℂ) • w
    (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t ≤
      (1 - ‖u‖ ^ 2) ^ (q + s + t) * (1 - ‖a‖ ^ 2) ^ s := by
  intro u
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_t31 hw
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_t31 ha
  have h1ru : 1 - r ^ 2 ≤ 1 - ‖u‖ ^ 2 := one_sub_sq_le_one_sub_smul_sq hr hw
  have h1wu : 1 - ‖w‖ ^ 2 ≤ 1 - ‖u‖ ^ 2 := one_sub_norm_sq_le_one_sub_smul_sq hr
  have h1u : 0 < 1 - ‖u‖ ^ 2 := lt_of_lt_of_le h1r h1ru
  calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t
      = ((1 - r ^ 2) ^ (q + s) * (1 - ‖w‖ ^ 2) ^ t) * (1 - ‖a‖ ^ 2) ^ s := by ring
    _ ≤ ((1 - ‖u‖ ^ 2) ^ (q + s) * (1 - ‖u‖ ^ 2) ^ t) * (1 - ‖a‖ ^ 2) ^ s :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.rpow_le_rpow h1r.le h1ru hqs)
            (Real.rpow_le_rpow h1w.le h1wu ht.le)
            (Real.rpow_nonneg h1w.le _) (Real.rpow_nonneg h1u.le _))
          (Real.rpow_nonneg h1a.le _)
    _ = (1 - ‖u‖ ^ 2) ^ (q + s + t) * (1 - ‖a‖ ^ 2) ^ s := by
        rw [← Real.rpow_add h1u]

private lemma prod_weight_le_v {n : ℕ} {q s t r : ℝ} (hs0 : 0 < s) (hqs : 0 ≤ q + s)
    {a w : EuclideanSpace ℂ (Fin n)} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    let v : EuclideanSpace ℂ (Fin n) := (r : ℂ) • a
    (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t ≤
      (1 - ‖v‖ ^ 2) ^ (q + 2 * s) * (1 - ‖w‖ ^ 2) ^ t := by
  intro v
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_t31 ha
  have h1w : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_t31 hw
  have h1rv : 1 - r ^ 2 ≤ 1 - ‖v‖ ^ 2 := one_sub_sq_le_one_sub_smul_sq hr ha
  have h1av : 1 - ‖a‖ ^ 2 ≤ 1 - ‖v‖ ^ 2 := one_sub_norm_sq_le_one_sub_smul_sq hr
  have h1v : 0 < 1 - ‖v‖ ^ 2 := lt_of_lt_of_le h1r h1rv
  calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t
      ≤ ((1 - ‖v‖ ^ 2) ^ (q + s) * (1 - ‖v‖ ^ 2) ^ s) * (1 - ‖w‖ ^ 2) ^ t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.rpow_le_rpow h1r.le h1rv hqs)
            (Real.rpow_le_rpow h1a.le h1av hs0.le)
            (Real.rpow_nonneg h1a.le _) (Real.rpow_nonneg h1v.le _))
          (Real.rpow_nonneg h1w.le _)
    _ = (1 - ‖v‖ ^ 2) ^ (q + 2 * s) * (1 - ‖w‖ ^ 2) ^ t := by
        rw [← Real.rpow_add h1v, show q + s + s = q + 2 * s by ring]

private lemma one_sub_norm_sq_smul_pos {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    0 < 1 - ‖(r : ℂ) • x‖ ^ 2 :=
  one_sub_norm_sq_pos_t31 (mem_ball_zero_iff.mpr (norm_ofReal_smul_lt_one hr hx))

private lemma one_sub_norm_sq_le_two_inner_smul {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {a w : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    1 - ‖a‖ ^ 2 ≤ 2 * ‖1 - ⟪(r : ℂ) • w, (r : ℂ) • a⟫_ℂ‖ := by
  have hu_lt := norm_ofReal_smul_lt_one hr hw
  have hv_lt := norm_ofReal_smul_lt_one hr ha
  have h2 := one_sub_norm_sq_le_two_inner hv_lt hu_lt
  rw [norm_one_sub_inner_comm_t31 ((r : ℂ) • a) ((r : ℂ) • w)] at h2
  exact (one_sub_norm_sq_le_one_sub_smul_sq hr).trans h2

private lemma twoPoint_term_left_le {n : ℕ} {q s t r : ℝ} (hs0 : 0 < s) (hqs : 0 ≤ q + s)
    (ht : 0 < t) {a w : EuclideanSpace ℂ (Fin n)} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    let u : EuclideanSpace ℂ (Fin n) := (r : ℂ) • w
    let v : EuclideanSpace ℂ (Fin n) := (r : ℂ) • a
    (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
        ((1 - ‖u‖ ^ 2) ^ ((n : ℝ) - (q + (n : ℝ) + t)) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s)) ≤
      (2 : ℝ) ^ (2 * s) := by
  intro u v
  have h1u : 0 < 1 - ‖u‖ ^ 2 := one_sub_norm_sq_smul_pos hr hw
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_t31 ha
  have hd : 0 < ‖1 - ⟪u, v⟫_ℂ‖ :=
    norm_one_sub_inner_pos_t31 (norm_ofReal_smul_lt_one hr hw) (norm_ofReal_smul_lt_one hr ha).le
  have h1u_2d : 1 - ‖u‖ ^ 2 ≤ 2 * ‖1 - ⟪u, v⟫_ℂ‖ :=
    one_sub_norm_sq_le_two_inner (norm_ofReal_smul_lt_one hr hw) (norm_ofReal_smul_lt_one hr ha)
  have h1a_2d : 1 - ‖a‖ ^ 2 ≤ 2 * ‖1 - ⟪u, v⟫_ℂ‖ := one_sub_norm_sq_le_two_inner_smul hr ha hw
  have hP := prod_weight_le_u hqs ht hr ha hw
  dsimp only at hP
  have hexp : (1 - ‖u‖ ^ 2) ^ (q + s + t) * (1 - ‖u‖ ^ 2) ^ ((n : ℝ) - (q + (n : ℝ) + t)) =
      (1 - ‖u‖ ^ 2) ^ s := by
    rw [← Real.rpow_add h1u]; congr 1; ring
  have hcomb : (1 - ‖u‖ ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s ≤ (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ (2 * s) := by
    calc (1 - ‖u‖ ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s
        ≤ (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ s * (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ s :=
          mul_le_mul (Real.rpow_le_rpow h1u.le h1u_2d hs0.le)
            (Real.rpow_le_rpow h1a.le h1a_2d hs0.le) (Real.rpow_nonneg h1a.le _)
            (Real.rpow_nonneg (by positivity) _)
      _ = (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ (2 * s) := by
          rw [← Real.rpow_add (by positivity : 0 < 2 * ‖1 - ⟪u, v⟫_ℂ‖), ← two_mul]
  have hden_pos : 0 < ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s) := Real.rpow_pos_of_pos hd _
  calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          ((1 - ‖u‖ ^ 2) ^ ((n : ℝ) - (q + (n : ℝ) + t)) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s))
      ≤ ((1 - ‖u‖ ^ 2) ^ (q + s + t) * (1 - ‖a‖ ^ 2) ^ s) *
          ((1 - ‖u‖ ^ 2) ^ ((n : ℝ) - (q + (n : ℝ) + t)) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s)) :=
        mul_le_mul_of_nonneg_right hP
          (div_nonneg (Real.rpow_nonneg h1u.le _) hden_pos.le)
    _ = ((1 - ‖u‖ ^ 2) ^ (q + s + t) * (1 - ‖u‖ ^ 2) ^ ((n : ℝ) - (q + (n : ℝ) + t)) *
          (1 - ‖a‖ ^ 2) ^ s) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s) := by ring
    _ = ((1 - ‖u‖ ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s) := by rw [hexp]
    _ ≤ (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ (2 * s) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s) :=
        div_le_div_of_nonneg_right hcomb hden_pos.le
    _ = (2 : ℝ) ^ (2 * s) := by
        rw [Real.mul_rpow zero_le_two hd.le, mul_div_cancel_right₀ _ hden_pos.ne']

private lemma twoPoint_term_right_le {n : ℕ} {q s t r : ℝ} (hs0 : 0 < s) (hqs : 0 ≤ q + s)
    (hqn : 0 ≤ q + (n : ℝ)) (ht : 0 < t) {a w : EuclideanSpace ℂ (Fin n)}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    let u : EuclideanSpace ℂ (Fin n) := (r : ℂ) • w
    let v : EuclideanSpace ℂ (Fin n) := (r : ℂ) • a
    (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
        ((1 - ‖v‖ ^ 2) ^ ((n : ℝ) - 2 * s) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t)) ≤
      (2 : ℝ) ^ (q + (n : ℝ) + t) := by
  intro u v
  have hu_lt : ‖u‖ < 1 := norm_ofReal_smul_lt_one hr hw
  have hv_lt : ‖v‖ < 1 := norm_ofReal_smul_lt_one hr ha
  have h1v : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_t31 hw
  have hd : 0 < ‖1 - ⟪u, v⟫_ℂ‖ := norm_one_sub_inner_pos_t31 hu_lt hv_lt.le
  have h1v_2d : 1 - ‖v‖ ^ 2 ≤ 2 * ‖1 - ⟪u, v⟫_ℂ‖ := by
    have h1 := one_sub_norm_sq_le_two_inner hv_lt hu_lt
    rwa [norm_one_sub_inner_comm_t31 v u] at h1
  have h1w_2d : 1 - ‖w‖ ^ 2 ≤ 2 * ‖1 - ⟪u, v⟫_ℂ‖ :=
    (one_sub_norm_sq_le_one_sub_smul_sq hr).trans (one_sub_norm_sq_le_two_inner hu_lt hv_lt)
  have hP := prod_weight_le_v (t := t) hs0 hqs hr ha hw
  dsimp only at hP
  have hexp : (1 - ‖v‖ ^ 2) ^ (q + 2 * s) * (1 - ‖v‖ ^ 2) ^ ((n : ℝ) - 2 * s) =
      (1 - ‖v‖ ^ 2) ^ (q + (n : ℝ)) := by
    rw [← Real.rpow_add h1v]; congr 1; ring
  have hcomb : (1 - ‖v‖ ^ 2) ^ (q + (n : ℝ)) * (1 - ‖w‖ ^ 2) ^ t ≤
      (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ (q + (n : ℝ) + t) := by
    calc (1 - ‖v‖ ^ 2) ^ (q + (n : ℝ)) * (1 - ‖w‖ ^ 2) ^ t
        ≤ (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ (q + (n : ℝ)) * (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ t :=
          mul_le_mul (Real.rpow_le_rpow h1v.le h1v_2d hqn)
            (Real.rpow_le_rpow h1w.le h1w_2d ht.le) (Real.rpow_nonneg h1w.le _)
            (Real.rpow_nonneg (by positivity) _)
      _ = (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ (q + (n : ℝ) + t) := by
          rw [← Real.rpow_add (by positivity : 0 < 2 * ‖1 - ⟪u, v⟫_ℂ‖)]
  have hden_pos : 0 < ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t) := Real.rpow_pos_of_pos hd _
  calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          ((1 - ‖v‖ ^ 2) ^ ((n : ℝ) - 2 * s) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t))
      ≤ ((1 - ‖v‖ ^ 2) ^ (q + 2 * s) * (1 - ‖w‖ ^ 2) ^ t) *
          ((1 - ‖v‖ ^ 2) ^ ((n : ℝ) - 2 * s) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t)) :=
        mul_le_mul_of_nonneg_right hP (div_nonneg (Real.rpow_nonneg h1v.le _) hden_pos.le)
    _ = ((1 - ‖v‖ ^ 2) ^ (q + 2 * s) * (1 - ‖v‖ ^ 2) ^ ((n : ℝ) - 2 * s) *
          (1 - ‖w‖ ^ 2) ^ t) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t) := by ring
    _ = ((1 - ‖v‖ ^ 2) ^ (q + (n : ℝ)) * (1 - ‖w‖ ^ 2) ^ t) /
          ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t) := by rw [hexp]
    _ ≤ (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ (q + (n : ℝ) + t) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t) :=
        div_le_div_of_nonneg_right hcomb hden_pos.le
    _ = (2 : ℝ) ^ (q + (n : ℝ) + t) := by
        rw [Real.mul_rpow zero_le_two hd.le, mul_div_cancel_right₀ _ hden_pos.ne']

private lemma twoPoint_eq_log_le {n : ℕ} {q s t r : ℝ} (hs0 : 0 < s) (hqs : 0 ≤ q + s)
    (ht : 0 < t) (hqt : q + t = 0) {a w : EuclideanSpace ℂ (Fin n)}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    let u : EuclideanSpace ℂ (Fin n) := (r : ℂ) • w
    let v : EuclideanSpace ℂ (Fin n) := (r : ℂ) • a
    (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
        (Real.log (Real.exp 1 / (1 - ‖Complex.ballAutomorphism u v‖ ^ 2)) /
          ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s)) ≤
      2 ^ s + 1 / s := by
  intro u v
  have hu_lt : ‖u‖ < 1 := norm_ofReal_smul_lt_one hr hw
  have hv_lt : ‖v‖ < 1 := norm_ofReal_smul_lt_one hr ha
  have h1u : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h1v : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_t31 ha
  have hd : 0 < ‖1 - ⟪u, v⟫_ℂ‖ := norm_one_sub_inner_pos_t31 hu_lt hv_lt.le
  set y : ℝ := 1 - ‖Complex.ballAutomorphism u v‖ ^ 2
  have hy_eq : y = (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) / ‖1 - ⟪u, v⟫_ℂ‖ ^ 2 :=
    Complex.one_sub_norm_sq_ballAutomorphism hu_lt hv_lt
  have hy_pos : 0 < y := by rw [hy_eq]; positivity
  have hy_le2 : y ≤ 2 := by
    have hba : ‖Complex.ballAutomorphism u v‖ < 1 :=
      mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism
        (mem_ball_zero_iff.mpr hu_lt) (mem_ball_zero_iff.mpr hv_lt))
    dsimp [y]; nlinarith [norm_nonneg (Complex.ballAutomorphism u v)]
  have hlog := log_exp_div_le hs0 hy_pos hy_le2
  have hy_pow : y ^ (-s) =
      (1 - ‖u‖ ^ 2) ^ (-s) * (1 - ‖v‖ ^ 2) ^ (-s) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s) := by
    rw [hy_eq, Real.div_rpow (mul_nonneg h1u.le h1v.le) (sq_nonneg _),
      Real.mul_rpow h1u.le h1v.le, ← Real.rpow_natCast ‖1 - ⟪u, v⟫_ℂ‖ 2,
      ← Real.rpow_mul hd.le, Nat.cast_ofNat, div_eq_mul_inv, ← Real.rpow_neg hd.le]
    ring_nf
  have hP := prod_weight_le_u hqs ht hr ha hw
  dsimp only at hP
  rw [show q + s + t = s by linarith] at hP
  have h1av : 1 - ‖a‖ ^ 2 ≤ 1 - ‖v‖ ^ 2 := one_sub_norm_sq_le_one_sub_smul_sq hr
  have hP_uv : (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t ≤
      (1 - ‖u‖ ^ 2) ^ s * (1 - ‖v‖ ^ 2) ^ s :=
    hP.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1a.le h1av hs0.le)
      (Real.rpow_nonneg h1u.le _))
  have hden_pos : 0 < ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s) := Real.rpow_pos_of_pos hd _
  have hcancel : (1 - ‖u‖ ^ 2) ^ s * (1 - ‖v‖ ^ 2) ^ s *
      ((1 - ‖u‖ ^ 2) ^ (-s) * (1 - ‖v‖ ^ 2) ^ (-s) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s)) /
      ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s) = 1 := by
    have hu_c : (1 - ‖u‖ ^ 2) ^ s * (1 - ‖u‖ ^ 2) ^ (-s) = 1 := by
      rw [← Real.rpow_add h1u, add_neg_cancel, Real.rpow_zero]
    have hv_c : (1 - ‖v‖ ^ 2) ^ s * (1 - ‖v‖ ^ 2) ^ (-s) = 1 := by
      rw [← Real.rpow_add h1v, add_neg_cancel, Real.rpow_zero]
    calc (1 - ‖u‖ ^ 2) ^ s * (1 - ‖v‖ ^ 2) ^ s *
          ((1 - ‖u‖ ^ 2) ^ (-s) * (1 - ‖v‖ ^ 2) ^ (-s) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s)) /
          ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s)
        = ((1 - ‖u‖ ^ 2) ^ s * (1 - ‖u‖ ^ 2) ^ (-s)) *
            ((1 - ‖v‖ ^ 2) ^ s * (1 - ‖v‖ ^ 2) ^ (-s)) *
            (‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s)) := by ring
      _ = 1 := by rw [hu_c, hv_c, div_self hden_pos.ne', mul_one, mul_one]
  have hy_le1 : y ≤ 1 := by dsimp [y]; nlinarith [norm_nonneg (Complex.ballAutomorphism u v)]
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / y) :=
    Real.log_nonneg ((one_le_div hy_pos).mpr (hy_le1.trans one_le_exp_one))
  calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          (Real.log (Real.exp 1 / y) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s))
      ≤ ((1 - ‖u‖ ^ 2) ^ s * (1 - ‖v‖ ^ 2) ^ s) *
          (((2 ^ s + 1 / s) * y ^ (-s)) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s)) :=
        mul_le_mul hP_uv (div_le_div_of_nonneg_right hlog hden_pos.le)
          (div_nonneg hlog_nn hden_pos.le)
          (mul_nonneg (Real.rpow_nonneg h1u.le _) (Real.rpow_nonneg h1v.le _))
    _ = (2 ^ s + 1 / s) * (((1 - ‖u‖ ^ 2) ^ s * (1 - ‖v‖ ^ 2) ^ s *
          ((1 - ‖u‖ ^ 2) ^ (-s) * (1 - ‖v‖ ^ 2) ^ (-s) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s))) /
          ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * s)) := by rw [hy_pow]; ring
    _ = 2 ^ s + 1 / s := by rw [hcancel, mul_one]

private lemma twoPoint_eq_lt_log_le {n : ℕ} {q s t r : ℝ} (hs0 : 0 < s) (hqs : 0 ≤ q + s)
    (ht : 0 < t) (hqt : q + t = 0) {a w : EuclideanSpace ℂ (Fin n)}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    let u : EuclideanSpace ℂ (Fin n) := (r : ℂ) • w
    let v : EuclideanSpace ℂ (Fin n) := (r : ℂ) • a
    (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
        (‖1 - ⟪u, v⟫_ℂ‖ ^ (-(2 * s)) *
          Real.log (Real.exp 1 / ‖1 - ⟪u, Complex.ballAutomorphism u v⟫_ℂ‖)) ≤
      2 ^ s * (2 ^ s + 1 / s) := by
  intro u v
  have hu_lt : ‖u‖ < 1 := norm_ofReal_smul_lt_one hr hw
  have hv_lt : ‖v‖ < 1 := norm_ofReal_smul_lt_one hr ha
  have h1u : 0 < 1 - ‖u‖ ^ 2 := one_sub_norm_sq_smul_pos hr hw
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_t31 ha
  have hd : 0 < ‖1 - ⟪u, v⟫_ℂ‖ := norm_one_sub_inner_pos_t31 hu_lt hv_lt.le
  set x : ℝ := ‖1 - ⟪u, Complex.ballAutomorphism u v⟫_ℂ‖
  have hx_eq : x = (1 - ‖u‖ ^ 2) / ‖1 - ⟪u, v⟫_ℂ‖ := by
    have hid := Complex.one_sub_inner_ballAutomorphism_self hu_lt hv_lt.le
    change ‖1 - ⟪u, Complex.ballAutomorphism u v⟫_ℂ‖ = _
    rw [hid, norm_div, Complex.norm_real, Real.norm_of_nonneg h1u.le]
  have hx_pos : 0 < x := by rw [hx_eq]; positivity
  have hx_le2 : x ≤ 2 := by
    rw [hx_eq, div_le_iff₀ hd]
    exact one_sub_norm_sq_le_two_inner hu_lt hv_lt
  have hlog := log_exp_div_le hs0 hx_pos hx_le2
  have hx_pow : x ^ (-s) = (1 - ‖u‖ ^ 2) ^ (-s) * ‖1 - ⟪u, v⟫_ℂ‖ ^ s := by
    rw [hx_eq, Real.div_rpow h1u.le hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le]
    ring_nf
  have h1a_2d : 1 - ‖a‖ ^ 2 ≤ 2 * ‖1 - ⟪u, v⟫_ℂ‖ := one_sub_norm_sq_le_two_inner_smul hr ha hw
  have hP := prod_weight_le_u hqs ht hr ha hw
  dsimp only at hP
  rw [show q + s + t = s by linarith] at hP
  have hP_bd : (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t ≤
      (1 - ‖u‖ ^ 2) ^ s * (2 ^ s * ‖1 - ⟪u, v⟫_ℂ‖ ^ s) :=
    hP.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow h1a.le h1a_2d hs0.le).trans_eq (Real.mul_rpow zero_le_two hd.le))
      (Real.rpow_nonneg h1u.le _))
  have hx_le_exp : x ≤ Real.exp 1 := hx_le2.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / x) :=
    Real.log_nonneg ((one_le_div hx_pos).mpr hx_le_exp)
  have hu_c : (1 - ‖u‖ ^ 2) ^ s * (1 - ‖u‖ ^ 2) ^ (-s) = 1 := by
    rw [← Real.rpow_add h1u, add_neg_cancel, Real.rpow_zero]
  have hd_c : ‖1 - ⟪u, v⟫_ℂ‖ ^ s * ‖1 - ⟪u, v⟫_ℂ‖ ^ (-(2 * s)) * ‖1 - ⟪u, v⟫_ℂ‖ ^ s = 1 := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]
    convert Real.rpow_zero ‖1 - ⟪u, v⟫_ℂ‖ using 2; ring
  calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          (‖1 - ⟪u, v⟫_ℂ‖ ^ (-(2 * s)) * Real.log (Real.exp 1 / x))
      ≤ ((1 - ‖u‖ ^ 2) ^ s * (2 ^ s * ‖1 - ⟪u, v⟫_ℂ‖ ^ s)) *
          (‖1 - ⟪u, v⟫_ℂ‖ ^ (-(2 * s)) * ((2 ^ s + 1 / s) * x ^ (-s))) :=
        mul_le_mul hP_bd (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hd.le _))
          (mul_nonneg (Real.rpow_nonneg hd.le _) hlog_nn)
          (mul_nonneg (Real.rpow_nonneg h1u.le _) (by positivity))
    _ = 2 ^ s * (2 ^ s + 1 / s) *
          (((1 - ‖u‖ ^ 2) ^ s * (1 - ‖u‖ ^ 2) ^ (-s)) *
            (‖1 - ⟪u, v⟫_ℂ‖ ^ s * ‖1 - ⟪u, v⟫_ℂ‖ ^ (-(2 * s)) * ‖1 - ⟪u, v⟫_ℂ‖ ^ s)) := by
        rw [hx_pow]; ring
    _ = 2 ^ s * (2 ^ s + 1 / s) := by rw [hu_c, hd_c, mul_one, mul_one]

private lemma twoPoint_lt_eq_log_le {n : ℕ} {q s t r : ℝ} (hs0 : 0 < s) (hqs : 0 ≤ q + s)
    (ht : 0 < t) (h2s : 2 * s = (n : ℝ)) {a w : EuclideanSpace ℂ (Fin n)}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    let u : EuclideanSpace ℂ (Fin n) := (r : ℂ) • w
    let v : EuclideanSpace ℂ (Fin n) := (r : ℂ) • a
    (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
        (‖1 - ⟪v, u⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
          Real.log (Real.exp 1 / ‖1 - ⟪v, Complex.ballAutomorphism v u⟫_ℂ‖)) ≤
      2 ^ (q + s + t) * (2 ^ s + 1 / s) := by
  intro u v
  have hu_lt : ‖u‖ < 1 := norm_ofReal_smul_lt_one hr hw
  have hv_lt : ‖v‖ < 1 := norm_ofReal_smul_lt_one hr ha
  have h1v : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_t31 hw
  have hd : 0 < ‖1 - ⟪v, u⟫_ℂ‖ := norm_one_sub_inner_pos_t31 hv_lt hu_lt.le
  set x : ℝ := ‖1 - ⟪v, Complex.ballAutomorphism v u⟫_ℂ‖
  have hx_eq : x = (1 - ‖v‖ ^ 2) / ‖1 - ⟪v, u⟫_ℂ‖ := by
    have hid := Complex.one_sub_inner_ballAutomorphism_self hv_lt hu_lt.le
    change ‖1 - ⟪v, Complex.ballAutomorphism v u⟫_ℂ‖ = _
    rw [hid, norm_div, Complex.norm_real, Real.norm_of_nonneg h1v.le]
  have hx_pos : 0 < x := by rw [hx_eq]; positivity
  have hx_le2 : x ≤ 2 := by
    rw [hx_eq, div_le_iff₀ hd]
    exact one_sub_norm_sq_le_two_inner hv_lt hu_lt
  have hlog := log_exp_div_le hs0 hx_pos hx_le2
  have hx_pow : x ^ (-s) = (1 - ‖v‖ ^ 2) ^ (-s) * ‖1 - ⟪v, u⟫_ℂ‖ ^ s := by
    rw [hx_eq, Real.div_rpow h1v.le hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le]
    ring_nf
  have h1v_2d : 1 - ‖v‖ ^ 2 ≤ 2 * ‖1 - ⟪v, u⟫_ℂ‖ := one_sub_norm_sq_le_two_inner hv_lt hu_lt
  have h1w_2d : 1 - ‖w‖ ^ 2 ≤ 2 * ‖1 - ⟪v, u⟫_ℂ‖ := by
    have h1 := one_sub_norm_sq_le_one_sub_smul_sq hr (x := w)
    have h2 := one_sub_norm_sq_le_two_inner hu_lt hv_lt
    rw [norm_one_sub_inner_comm_t31 u v] at h2
    exact h1.trans h2
  have hP := prod_weight_le_v (t := t) hs0 hqs hr ha hw
  dsimp only at hP
  have hsplit_v : (1 - ‖v‖ ^ 2) ^ (q + 2 * s) = (1 - ‖v‖ ^ 2) ^ s * (1 - ‖v‖ ^ 2) ^ (q + s) := by
    rw [← Real.rpow_add h1v]; congr 1; ring
  have hP_bd : (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t ≤
      (1 - ‖v‖ ^ 2) ^ s * (2 ^ (q + s + t) * ‖1 - ⟪v, u⟫_ℂ‖ ^ (q + s + t)) := by
    calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t
        ≤ (1 - ‖v‖ ^ 2) ^ s * ((1 - ‖v‖ ^ 2) ^ (q + s) * (1 - ‖w‖ ^ 2) ^ t) :=
          hP.trans_eq (by rw [hsplit_v]; ring)
      _ ≤ (1 - ‖v‖ ^ 2) ^ s *
            ((2 * ‖1 - ⟪v, u⟫_ℂ‖) ^ (q + s) * (2 * ‖1 - ⟪v, u⟫_ℂ‖) ^ t) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.rpow_le_rpow h1v.le h1v_2d hqs)
              (Real.rpow_le_rpow h1w.le h1w_2d ht.le)
              (Real.rpow_nonneg h1w.le _) (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg h1v.le _)
      _ = (1 - ‖v‖ ^ 2) ^ s * (2 ^ (q + s + t) * ‖1 - ⟪v, u⟫_ℂ‖ ^ (q + s + t)) := by
          rw [← Real.rpow_add (by positivity : 0 < 2 * ‖1 - ⟪v, u⟫_ℂ‖),
            Real.mul_rpow zero_le_two hd.le]
  have hx_le_exp : x ≤ Real.exp 1 := hx_le2.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / x) :=
    Real.log_nonneg ((one_le_div hx_pos).mpr hx_le_exp)
  have hv_c : (1 - ‖v‖ ^ 2) ^ s * (1 - ‖v‖ ^ 2) ^ (-s) = 1 := by
    rw [← Real.rpow_add h1v, add_neg_cancel, Real.rpow_zero]
  have hd_c :
      ‖1 - ⟪v, u⟫_ℂ‖ ^ (q + s + t) * ‖1 - ⟪v, u⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
          ‖1 - ⟪v, u⟫_ℂ‖ ^ s = 1 := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd, ← h2s]
    convert Real.rpow_zero ‖1 - ⟪v, u⟫_ℂ‖ using 2; ring
  calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          (‖1 - ⟪v, u⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) * Real.log (Real.exp 1 / x))
      ≤ ((1 - ‖v‖ ^ 2) ^ s * (2 ^ (q + s + t) * ‖1 - ⟪v, u⟫_ℂ‖ ^ (q + s + t))) *
          (‖1 - ⟪v, u⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) * ((2 ^ s + 1 / s) * x ^ (-s))) :=
        mul_le_mul hP_bd (mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hd.le _))
          (mul_nonneg (Real.rpow_nonneg hd.le _) hlog_nn)
          (mul_nonneg (Real.rpow_nonneg h1v.le _) (by positivity))
    _ = 2 ^ (q + s + t) * (2 ^ s + 1 / s) *
          (((1 - ‖v‖ ^ 2) ^ s * (1 - ‖v‖ ^ 2) ^ (-s)) *
            (‖1 - ⟪v, u⟫_ℂ‖ ^ (q + s + t) * ‖1 - ⟪v, u⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
              ‖1 - ⟪v, u⟫_ℂ‖ ^ s)) := by
        rw [hx_pow]; ring
    _ = 2 ^ (q + s + t) * (2 ^ s + 1 / s) := by rw [hv_c, hd_c, mul_one, mul_one]

private lemma twoPoint_gt_eq_log_le {n : ℕ} {q s t r : ℝ} (hs0 : 0 < s) (hqs : 0 ≤ q + s)
    (ht : 0 < t) (h2s : 2 * s = (n : ℝ)) {a w : EuclideanSpace ℂ (Fin n)}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    let u : EuclideanSpace ℂ (Fin n) := (r : ℂ) • w
    let v : EuclideanSpace ℂ (Fin n) := (r : ℂ) • a
    let ε : ℝ := min s t / 2
    (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
        (Real.log (Real.exp 1 / (1 - ‖Complex.ballAutomorphism v u‖ ^ 2)) /
          ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t)) ≤
      2 ^ (q + (n : ℝ) + t - 2 * ε) * (2 ^ ε + 1 / ε) := by
  intro u v ε
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hqn_ge : ε ≤ q + (n : ℝ) := by
    have : (n : ℝ) = 2 * s := h2s.symm
    have h1 : ε ≤ s := by dsimp only [ε]; linarith [min_le_left s t]
    linarith
  have ht_ge : ε ≤ t := by dsimp only [ε]; linarith [min_le_right s t]
  have hu_lt : ‖u‖ < 1 := norm_ofReal_smul_lt_one hr hw
  have hv_lt : ‖v‖ < 1 := norm_ofReal_smul_lt_one hr ha
  have h1u : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h1v : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_t31 hw
  have hd : 0 < ‖1 - ⟪u, v⟫_ℂ‖ := norm_one_sub_inner_pos_t31 hu_lt hv_lt.le
  set y : ℝ := 1 - ‖Complex.ballAutomorphism v u‖ ^ 2
  have hy_eq : y = (1 - ‖v‖ ^ 2) * (1 - ‖u‖ ^ 2) / ‖1 - ⟪u, v⟫_ℂ‖ ^ 2 := by
    have h := Complex.one_sub_norm_sq_ballAutomorphism hv_lt hu_lt
    rwa [norm_one_sub_inner_comm_t31 v u] at h
  have hy_pos : 0 < y := by rw [hy_eq]; positivity
  have hy_le1 : y ≤ 1 := by
    have hba : ‖Complex.ballAutomorphism v u‖ < 1 :=
      mem_ball_zero_iff.mp (Complex.mapsTo_ballAutomorphism
        (mem_ball_zero_iff.mpr hv_lt) (mem_ball_zero_iff.mpr hu_lt))
    dsimp [y]; nlinarith [norm_nonneg (Complex.ballAutomorphism v u)]
  have hlog := log_exp_div_le hε hy_pos (hy_le1.trans one_le_two)
  have hy_pow : y ^ (-ε) =
      (1 - ‖v‖ ^ 2) ^ (-ε) * (1 - ‖u‖ ^ 2) ^ (-ε) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * ε) := by
    rw [hy_eq, Real.div_rpow (mul_nonneg h1v.le h1u.le) (sq_nonneg _),
      Real.mul_rpow h1v.le h1u.le, ← Real.rpow_natCast ‖1 - ⟪u, v⟫_ℂ‖ 2,
      ← Real.rpow_mul hd.le, Nat.cast_ofNat, div_eq_mul_inv, ← Real.rpow_neg hd.le]
    ring_nf
  have h1u_2d : 1 - ‖u‖ ^ 2 ≤ 2 * ‖1 - ⟪u, v⟫_ℂ‖ := one_sub_norm_sq_le_two_inner hu_lt hv_lt
  have h1v_2d : 1 - ‖v‖ ^ 2 ≤ 2 * ‖1 - ⟪u, v⟫_ℂ‖ := by
    have h1 := one_sub_norm_sq_le_two_inner hv_lt hu_lt
    rwa [norm_one_sub_inner_comm_t31 v u] at h1
  have h1wu : 1 - ‖w‖ ^ 2 ≤ 1 - ‖u‖ ^ 2 := one_sub_norm_sq_le_one_sub_smul_sq hr
  have hP := prod_weight_le_v (t := t) hs0 hqs hr ha hw
  dsimp only at hP
  rw [h2s] at hP
  have hP_uv : (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t ≤
      (1 - ‖v‖ ^ 2) ^ (q + (n : ℝ)) * (1 - ‖u‖ ^ 2) ^ t :=
    hP.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1w.le h1wu ht.le)
      (Real.rpow_nonneg h1v.le _))
  have hv_split : (1 - ‖v‖ ^ 2) ^ (q + (n : ℝ)) =
      (1 - ‖v‖ ^ 2) ^ ε * (1 - ‖v‖ ^ 2) ^ (q + (n : ℝ) - ε) := by
    rw [← Real.rpow_add h1v]; congr 1; ring
  have hu_split : (1 - ‖u‖ ^ 2) ^ t = (1 - ‖u‖ ^ 2) ^ ε * (1 - ‖u‖ ^ 2) ^ (t - ε) := by
    rw [← Real.rpow_add h1u]; congr 1; ring
  have hP_bd : (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t ≤
      ((1 - ‖v‖ ^ 2) ^ ε * (1 - ‖u‖ ^ 2) ^ ε) *
        (2 ^ (q + (n : ℝ) + t - 2 * ε) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t - 2 * ε)) := by
    calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t
        ≤ ((1 - ‖v‖ ^ 2) ^ ε * (1 - ‖u‖ ^ 2) ^ ε) *
            ((1 - ‖v‖ ^ 2) ^ (q + (n : ℝ) - ε) * (1 - ‖u‖ ^ 2) ^ (t - ε)) := by
          refine hP_uv.trans_eq ?_; rw [hv_split, hu_split]; ring
      _ ≤ ((1 - ‖v‖ ^ 2) ^ ε * (1 - ‖u‖ ^ 2) ^ ε) *
            ((2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ (q + (n : ℝ) - ε) * (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ (t - ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.rpow_le_rpow h1v.le h1v_2d (sub_nonneg.mpr hqn_ge))
              (Real.rpow_le_rpow h1u.le h1u_2d (sub_nonneg.mpr ht_ge))
              (Real.rpow_nonneg h1u.le _) (Real.rpow_nonneg (by positivity) _))
            (mul_nonneg (Real.rpow_nonneg h1v.le _) (Real.rpow_nonneg h1u.le _))
      _ = ((1 - ‖v‖ ^ 2) ^ ε * (1 - ‖u‖ ^ 2) ^ ε) *
            (2 ^ (q + (n : ℝ) + t - 2 * ε) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t - 2 * ε)) := by
          rw [← Real.rpow_add (by positivity : 0 < 2 * ‖1 - ⟪u, v⟫_ℂ‖),
            Real.mul_rpow zero_le_two hd.le]
          congr 2 <;> (congr 1; ring)
  have hden_pos : 0 < ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t) := Real.rpow_pos_of_pos hd _
  have hv_c : (1 - ‖v‖ ^ 2) ^ ε * (1 - ‖v‖ ^ 2) ^ (-ε) = 1 := by
    rw [← Real.rpow_add h1v, add_neg_cancel, Real.rpow_zero]
  have hu_c : (1 - ‖u‖ ^ 2) ^ ε * (1 - ‖u‖ ^ 2) ^ (-ε) = 1 := by
    rw [← Real.rpow_add h1u, add_neg_cancel, Real.rpow_zero]
  have hd_c :
      ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t - 2 * ε) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * ε) /
        ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t) = 1 := by
    rw [← Real.rpow_add hd, show q + (n : ℝ) + t - 2 * ε + 2 * ε = q + (n : ℝ) + t by ring,
      div_self hden_pos.ne']
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / y) :=
    Real.log_nonneg ((one_le_div hy_pos).mpr (hy_le1.trans one_le_exp_one))
  calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          (Real.log (Real.exp 1 / y) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t))
      ≤ (((1 - ‖v‖ ^ 2) ^ ε * (1 - ‖u‖ ^ 2) ^ ε) *
            (2 ^ (q + (n : ℝ) + t - 2 * ε) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t - 2 * ε))) *
          (((2 ^ ε + 1 / ε) * y ^ (-ε)) / ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t)) :=
        mul_le_mul hP_bd (div_le_div_of_nonneg_right hlog hden_pos.le)
          (div_nonneg hlog_nn hden_pos.le)
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg h1v.le _) (Real.rpow_nonneg h1u.le _))
            (by positivity))
    _ = 2 ^ (q + (n : ℝ) + t - 2 * ε) * (2 ^ ε + 1 / ε) *
          (((1 - ‖v‖ ^ 2) ^ ε * (1 - ‖v‖ ^ 2) ^ (-ε)) *
            ((1 - ‖u‖ ^ 2) ^ ε * (1 - ‖u‖ ^ 2) ^ (-ε)) *
            (‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t - 2 * ε) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (2 * ε) /
              ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + (n : ℝ) + t))) := by
        rw [hy_pow]; ring
    _ = 2 ^ (q + (n : ℝ) + t - 2 * ε) * (2 ^ ε + 1 / ε) := by
        rw [hv_c, hu_c, hd_c, mul_one, mul_one, mul_one]

private lemma twoPoint_lt_lt_le {n : ℕ} {q s t r : ℝ} (hs0 : 0 < s) (hqs : 0 ≤ q + s)
    (ht : 0 < t) {a w : EuclideanSpace ℂ (Fin n)}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    let u : EuclideanSpace ℂ (Fin n) := (r : ℂ) • w
    let v : EuclideanSpace ℂ (Fin n) := (r : ℂ) • a
    (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
        ‖1 - ⟪u, v⟫_ℂ‖ ^ (-(q + (n : ℝ) + t + 2 * s - (n : ℝ))) ≤
      (2 : ℝ) ^ (q + 2 * s + t) := by
  intro u v
  have h1u : 0 < 1 - ‖u‖ ^ 2 := one_sub_norm_sq_smul_pos hr hw
  have h1a : 0 < 1 - ‖a‖ ^ 2 := one_sub_norm_sq_pos_t31 ha
  have hd : 0 < ‖1 - ⟪u, v⟫_ℂ‖ :=
    norm_one_sub_inner_pos_t31 (norm_ofReal_smul_lt_one hr hw) (norm_ofReal_smul_lt_one hr ha).le
  have h1u_2d : 1 - ‖u‖ ^ 2 ≤ 2 * ‖1 - ⟪u, v⟫_ℂ‖ :=
    one_sub_norm_sq_le_two_inner (norm_ofReal_smul_lt_one hr hw) (norm_ofReal_smul_lt_one hr ha)
  have h1a_2d : 1 - ‖a‖ ^ 2 ≤ 2 * ‖1 - ⟪u, v⟫_ℂ‖ := one_sub_norm_sq_le_two_inner_smul hr ha hw
  have hP := prod_weight_le_u hqs ht hr ha hw
  dsimp only at hP
  have hP_bd : (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t ≤
      (2 : ℝ) ^ (q + 2 * s + t) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + 2 * s + t) := by
    calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t
        ≤ (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ (q + s + t) * (2 * ‖1 - ⟪u, v⟫_ℂ‖) ^ s :=
          hP.trans (mul_le_mul (Real.rpow_le_rpow h1u.le h1u_2d (by linarith))
            (Real.rpow_le_rpow h1a.le h1a_2d hs0.le) (Real.rpow_nonneg h1a.le _)
            (Real.rpow_nonneg (by positivity) _))
      _ = (2 : ℝ) ^ (q + 2 * s + t) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + 2 * s + t) := by
          rw [← Real.rpow_add (by positivity : 0 < 2 * ‖1 - ⟪u, v⟫_ℂ‖),
            Real.mul_rpow zero_le_two hd.le]
          congr 2 <;> ring
  have hd_c : ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + 2 * s + t) *
      ‖1 - ⟪u, v⟫_ℂ‖ ^ (-(q + (n : ℝ) + t + 2 * s - (n : ℝ))) = 1 := by
    rw [← Real.rpow_add hd]
    convert Real.rpow_zero ‖1 - ⟪u, v⟫_ℂ‖ using 2; ring
  calc (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          ‖1 - ⟪u, v⟫_ℂ‖ ^ (-(q + (n : ℝ) + t + 2 * s - (n : ℝ)))
      ≤ ((2 : ℝ) ^ (q + 2 * s + t) * ‖1 - ⟪u, v⟫_ℂ‖ ^ (q + 2 * s + t)) *
          ‖1 - ⟪u, v⟫_ℂ‖ ^ (-(q + (n : ℝ) + t + 2 * s - (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hP_bd (Real.rpow_nonneg hd.le _)
    _ = (2 : ℝ) ^ (q + 2 * s + t) *
          (‖1 - ⟪u, v⟫_ℂ‖ ^ (q + 2 * s + t) *
            ‖1 - ⟪u, v⟫_ℂ‖ ^ (-(q + (n : ℝ) + t + 2 * s - (n : ℝ)))) := by ring
    _ = (2 : ℝ) ^ (q + 2 * s + t) := by rw [hd_c, mul_one]

private lemma smul_mem_ball_of_Ico {n : ℕ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    (r : ℂ) • x ∈ Metric.ball 0 1 :=
  mem_ball_zero_iff.mpr (norm_ofReal_smul_lt_one hr hx)

private lemma prod_weight_nonneg {n : ℕ} {q s t r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {a w : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) (hw : w ∈ Metric.ball 0 1) :
    0 ≤ (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
    (Real.rpow_nonneg (one_sub_norm_sq_pos_t31 ha).le _))
    (Real.rpow_nonneg (one_sub_norm_sq_pos_t31 hw).le _)

private lemma integral_twoPoint_swap {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) (a b : ℝ) :
    ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ a *
        ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), v⟫_ℂ‖ ^ b ∂(Complex.unitSphereMeasure n) =
      ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), v⟫_ℂ‖ ^ b *
        ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ a ∂(Complex.unitSphereMeasure n) :=
  integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma mul_integral_le_of_mul_bound {P I C₂ Φ K : ℝ} (hP : 0 ≤ P) (hC₂ : 0 ≤ C₂)
    (hI : I ≤ C₂ * Φ) (hPK : P * Φ ≤ K) : P * I ≤ C₂ * K :=
  calc P * I ≤ P * (C₂ * Φ) := mul_le_mul_of_nonneg_left hI hP
    _ = C₂ * (P * Φ) := by ring
    _ ≤ C₂ * K := mul_le_mul_of_nonneg_left hPK hC₂

private lemma mul_integral_le_of_add_bound {P I C₂ T₁ T₂ K₁ K₂ : ℝ} (hP : 0 ≤ P) (hC₂ : 0 ≤ C₂)
    (hI : I ≤ C₂ * (T₁ + T₂)) (h1 : P * T₁ ≤ K₁) (h2 : P * T₂ ≤ K₂) :
    P * I ≤ C₂ * (K₁ + K₂) :=
  mul_integral_le_of_mul_bound hP hC₂ hI (by rw [mul_add]; exact add_le_add h1 h2)

private lemma twoPoint_weighted_sphere_bound_lt {n : ℕ} [NeZero n] {q s t : ℝ}
    (hs0 : 0 < s) (hqs : 0 ≤ q + s) (hqn : 0 ≤ q + (n : ℝ)) (ht : 0 < t)
    (hδn : q + (n : ℝ) + t < (n : ℝ)) :
    ∃ C > 0, ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n) ≤ C := by
  have hδ0 : 0 < q + (n : ℝ) + t := by linarith
  have hl0 : 0 < 2 * s := by linarith
  have hsum : (n : ℝ) < (q + (n : ℝ) + t) + 2 * s := by linarith
  rcases lt_trichotomy (2 * s) (n : ℝ) with hln | hle | hlg
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ :=
      Complex.twoPointForelliRudin_sphere_lt_lt (n := n) hδ0 hl0 hδn hln hsum
    refine ⟨C₂ * (2 : ℝ) ^ (q + 2 * s + t), by positivity, fun r hr a ha w hw ↦ ?_⟩
    have hI := (hFR ((r : ℂ) • w) (smul_mem_ball_of_Ico hr hw)
      ((r : ℂ) • a) (smul_mem_ball_of_Ico hr ha)).2
    exact mul_integral_le_of_mul_bound (prod_weight_nonneg hr ha hw) hC₂.le hI
      (twoPoint_lt_lt_le hs0 hqs ht hr ha hw)
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ :=
      Complex.twoPointForelliRudin_sphere_eq_lt (n := n) hδ0 hδn
    refine ⟨C₂ * ((2 : ℝ) ^ (q + s + t) * (2 ^ s + 1 / s)), by positivity,
      fun r hr a ha w hw ↦ ?_⟩
    have hI := (hFR ((r : ℂ) • a) (smul_mem_ball_of_Ico hr ha)
      ((r : ℂ) • w) (smul_mem_ball_of_Ico hr hw)).2
    have hI_eq :
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n) =
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(n : ℝ)) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t))
            ∂(Complex.unitSphereMeasure n) := by
      rw [hle]; exact integral_twoPoint_swap _ _ _ _
    rw [hI_eq]
    exact mul_integral_le_of_mul_bound (prod_weight_nonneg hr ha hw) hC₂.le hI
      (twoPoint_lt_eq_log_le hs0 hqs ht hle hr ha hw)
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ :=
      Complex.twoPointForelliRudin_sphere_gt_lt (n := n) hlg hδ0.le hδn
    refine ⟨C₂ * (2 : ℝ) ^ (q + (n : ℝ) + t), by positivity, fun r hr a ha w hw ↦ ?_⟩
    have hI := (hFR ((r : ℂ) • a) (smul_mem_ball_of_Ico hr ha)
      ((r : ℂ) • w) (smul_mem_ball_of_Ico hr hw)).2
    rw [norm_one_sub_inner_comm_t31 ((r : ℂ) • a) ((r : ℂ) • w), integral_twoPoint_swap] at hI
    exact mul_integral_le_of_mul_bound (prod_weight_nonneg hr ha hw) hC₂.le hI
      (twoPoint_term_right_le hs0 hqs hqn ht hr ha hw)

private lemma twoPoint_weighted_sphere_bound_eq {n : ℕ} [NeZero n] {q s t : ℝ}
    (hs0 : 0 < s) (hqs : 0 ≤ q + s) (hqn : 0 ≤ q + (n : ℝ)) (ht : 0 < t)
    (hde : q + (n : ℝ) + t = (n : ℝ)) :
    ∃ C > 0, ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n) ≤ C := by
  have hqt : q + t = 0 := by linarith
  have hl0 : 0 < 2 * s := by linarith
  rcases lt_trichotomy (2 * s) (n : ℝ) with hln | hle | hlg
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.twoPointForelliRudin_sphere_eq_lt (n := n) hl0 hln
    refine ⟨C₂ * ((2 : ℝ) ^ s * (2 ^ s + 1 / s)), by positivity, fun r hr a ha w hw ↦ ?_⟩
    have hI := (hFR ((r : ℂ) • w) (smul_mem_ball_of_Ico hr hw)
      ((r : ℂ) • a) (smul_mem_ball_of_Ico hr ha)).2
    have hI_eq :
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n) =
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(n : ℝ)) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n) := by rw [hde]
    rw [hI_eq]
    exact mul_integral_le_of_mul_bound (prod_weight_nonneg hr ha hw) hC₂.le hI
      (twoPoint_eq_lt_log_le hs0 hqs ht hqt hr ha hw)
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.twoPointForelliRudin_sphere_eq_eq (n := n)
    refine ⟨C₂ * (2 ^ s + 1 / s), by positivity, fun r hr a ha w hw ↦ ?_⟩
    have hI := (hFR ((r : ℂ) • w) (smul_mem_ball_of_Ico hr hw)
      ((r : ℂ) • a) (smul_mem_ball_of_Ico hr ha)).2
    have hI_eq :
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n) =
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(n : ℝ)) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(n : ℝ))
            ∂(Complex.unitSphereMeasure n) := by rw [hde, hle]
    have hd_nn : 0 ≤ ‖1 - ⟪(r : ℂ) • w, (r : ℂ) • a⟫_ℂ‖ := norm_nonneg _
    have hpow_n : ‖1 - ⟪(r : ℂ) • w, (r : ℂ) • a⟫_ℂ‖ ^ (-(n : ℝ)) =
        (‖1 - ⟪(r : ℂ) • w, (r : ℂ) • a⟫_ℂ‖ ^ (2 * s))⁻¹ := by
      rw [← hle, Real.rpow_neg hd_nn]
    rw [hpow_n, mul_comm (‖1 - ⟪(r : ℂ) • w, (r : ℂ) • a⟫_ℂ‖ ^ (2 * s))⁻¹,
      ← div_eq_mul_inv] at hI
    rw [hI_eq]
    exact mul_integral_le_of_mul_bound (prod_weight_nonneg hr ha hw) hC₂.le hI
      (twoPoint_eq_log_le hs0 hqs ht hqt hr ha hw)
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.twoPointForelliRudin_sphere_gt_eq (n := n) hlg
    refine ⟨C₂ * ((2 : ℝ) ^ (q + (n : ℝ) + t) + (2 ^ s + 1 / s)), by positivity,
      fun r hr a ha w hw ↦ ?_⟩
    have hI := (hFR ((r : ℂ) • a) (smul_mem_ball_of_Ico hr ha)
      ((r : ℂ) • w) (smul_mem_ball_of_Ico hr hw)).2
    have hI_eq :
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n) =
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s)) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(n : ℝ))
            ∂(Complex.unitSphereMeasure n) := by
      rw [hde]; exact integral_twoPoint_swap _ _ _ _
    have hpow_n : ‖1 - ⟪(r : ℂ) • w, (r : ℂ) • a⟫_ℂ‖ ^ n =
        ‖1 - ⟪(r : ℂ) • w, (r : ℂ) • a⟫_ℂ‖ ^ (q + (n : ℝ) + t) := by
      rw [← Real.rpow_natCast _ n, hde]
    rw [norm_one_sub_inner_comm_t31 ((r : ℂ) • a) ((r : ℂ) • w), hpow_n] at hI
    rw [hI_eq]
    exact mul_integral_le_of_add_bound (prod_weight_nonneg hr ha hw) hC₂.le hI
      (twoPoint_term_right_le hs0 hqs hqn ht hr ha hw)
      (twoPoint_eq_log_le hs0 hqs ht hqt hr ha hw)

private lemma twoPoint_weighted_sphere_bound_gt {n : ℕ} [NeZero n] {q s t : ℝ}
    (hs0 : 0 < s) (hqs : 0 ≤ q + s) (hqn : 0 ≤ q + (n : ℝ)) (ht : 0 < t)
    (hδgt : (n : ℝ) < q + (n : ℝ) + t) :
    ∃ C > 0, ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n) ≤ C := by
  have hl0 : 0 < 2 * s := by linarith
  rcases lt_trichotomy (2 * s) (n : ℝ) with hln | hle | hlg
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ :=
      Complex.twoPointForelliRudin_sphere_gt_lt (n := n) hδgt hl0.le hln
    refine ⟨C₂ * (2 : ℝ) ^ (2 * s), by positivity, fun r hr a ha w hw ↦ ?_⟩
    have hI := (hFR ((r : ℂ) • w) (smul_mem_ball_of_Ico hr hw)
      ((r : ℂ) • a) (smul_mem_ball_of_Ico hr ha)).2
    exact mul_integral_le_of_mul_bound (prod_weight_nonneg hr ha hw) hC₂.le hI
      (twoPoint_term_left_le hs0 hqs ht hr ha hw)
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.twoPointForelliRudin_sphere_gt_eq (n := n) hδgt
    set ε : ℝ := min s t / 2
    have hε : 0 < ε := by dsimp only [ε]; positivity
    refine ⟨C₂ * ((2 : ℝ) ^ (2 * s) + (2 : ℝ) ^ (q + (n : ℝ) + t - 2 * ε) * (2 ^ ε + 1 / ε)),
      by positivity, fun r hr a ha w hw ↦ ?_⟩
    have hI := (hFR ((r : ℂ) • w) (smul_mem_ball_of_Ico hr hw)
      ((r : ℂ) • a) (smul_mem_ball_of_Ico hr ha)).2
    have hI_eq :
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n) =
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(n : ℝ))
            ∂(Complex.unitSphereMeasure n) := by rw [hle]
    have hpow_n : ‖1 - ⟪(r : ℂ) • w, (r : ℂ) • a⟫_ℂ‖ ^ n =
        ‖1 - ⟪(r : ℂ) • w, (r : ℂ) • a⟫_ℂ‖ ^ (2 * s) := by
      rw [← Real.rpow_natCast _ n, hle]
    rw [hpow_n] at hI
    rw [hI_eq]
    exact mul_integral_le_of_add_bound (prod_weight_nonneg hr ha hw) hC₂.le hI
      (twoPoint_term_left_le hs0 hqs ht hr ha hw)
      (twoPoint_gt_eq_log_le hs0 hqs ht hle hr ha hw)
  · obtain ⟨_, _, C₂, hC₂, hFR⟩ := Complex.twoPointForelliRudin_sphere_gt_gt (n := n) hδgt hlg
    refine ⟨C₂ * ((2 : ℝ) ^ (2 * s) + (2 : ℝ) ^ (q + (n : ℝ) + t)), by positivity,
      fun r hr a ha w hw ↦ ?_⟩
    have hI := (hFR ((r : ℂ) • w) (smul_mem_ball_of_Ico hr hw)
      ((r : ℂ) • a) (smul_mem_ball_of_Ico hr ha)).2
    exact mul_integral_le_of_add_bound (prod_weight_nonneg hr ha hw) hC₂.le hI
      (twoPoint_term_left_le hs0 hqs ht hr ha hw)
      (twoPoint_term_right_le hs0 hqs hqn ht hr ha hw)

private lemma twoPoint_weighted_sphere_bound {n : ℕ} {q s t : ℝ} (hs0 : 0 < s)
    (hsn : s < (n : ℝ)) (hqs : 0 ≤ q + s) (hqn : 0 ≤ q + (n : ℝ)) (ht : 0 < t) :
    ∃ C > 0, ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t *
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^ (-(q + (n : ℝ) + t)) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
            ∂(Complex.unitSphereMeasure n) ≤ C := by
  have _ : NeZero n := neZero_of_lt_natCast hs0 hsn
  rcases lt_trichotomy (q + (n : ℝ) + t) (n : ℝ) with hδn | hde | hδgt
  · exact twoPoint_weighted_sphere_bound_lt hs0 hqs hqn ht hδn
  · exact twoPoint_weighted_sphere_bound_eq hs0 hqs hqn ht hde
  · exact twoPoint_weighted_sphere_bound_gt hs0 hqs hqn ht hδgt

private lemma norm_one_sub_inner_smul_sphere_eq {n : ℕ} (w : EuclideanSpace ℂ (Fin n))
    (r : ℝ) (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ‖1 - ⟪w, r • (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ =
      ‖1 - ⟪(ξ : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ := by
  have hinner : ⟪w, r • (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ =
      ⟪(r : ℂ) • w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
    calc ⟪w, r • (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ
        = ⟪w, (r : ℂ) • (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := by rw [← Complex.coe_smul]
      _ = (r : ℂ) * ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := inner_smul_right _ _ _
      _ = starRingEnd ℂ (r : ℂ) * ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
          rw [Complex.conj_ofReal]
      _ = ⟪(r : ℂ) • w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := (inner_smul_left _ _ _).symm
  rw [hinner, norm_one_sub_inner_comm_t31]

/-- Uniform `H^{p,q,s}(B_n)` membership and norm bound for the normalized test kernels
`testKernel p q t w` across all `w ∈ B_n`. -/
theorem memHpqsSpace_testKernel_and_norm_le {n : ℕ} {p q s t : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ))
    (hqs : 0 ≤ q + s) (hqn : 0 ≤ q + (n : ℝ)) (ht : 0 < t) :
    ∃ C > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      MemHpqsSpace p q s (testKernel p q t w) ∧ lpqsNorm p q s (testKernel p q t w) ≤ C := by
  obtain ⟨K, hK, hbd⟩ := twoPoint_weighted_sphere_bound (n := n) hs0 hsn hqs hqn ht
  set C : ℝ := K ^ (1 / p)
  have hC : 0 < C := Real.rpow_pos_of_pos hK (1 / p)
  have hCp : C ^ p = K := by
    dsimp only [C]
    rw [← Real.rpow_mul hK.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨C, hC, fun w hw ↦ ?_⟩
  have hw_diff : DifferentiableOn ℂ (testKernel p q t w) (Metric.ball 0 1) :=
    differentiableOn_testKernel p q t hw
  have hqnt : 0 < q + (n : ℝ) + t := by linarith
  have hslice : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      (1 - r ^ 2) ^ q *
        ∫ ξ, ‖testKernel p q t w (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
          ∂(Complex.unitSphereMeasure n) ≤ C ^ p := by
    intro r hr a ha
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hint_eq :
        ∫ ξ, ‖testKernel p q t w (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
          ∂(Complex.unitSphereMeasure n) =
          ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t) *
            ∫ ξ, ‖1 - ⟪(ξ : EuclideanSpace ℂ (Fin n)), (r : ℂ) • w⟫_ℂ‖ ^
                  (-(q + (n : ℝ) + t)) *
                ‖1 - ⟪(ξ : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ ^ (-(2 * s))
              ∂(Complex.unitSphereMeasure n) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [norm_testKernel_rpow_eq hp hqnt hw _,
        one_sub_norm_sq_ballAutomorphism_rpow_eq ha hr s ξ,
        norm_one_sub_inner_smul_sphere_eq w r ξ]
      have ha_eq : ‖1 - ⟪r • (ξ : EuclideanSpace ℂ (Fin n)), a⟫_ℂ‖ =
          ‖1 - ⟪(ξ : EuclideanSpace ℂ (Fin n)), (r : ℂ) • a⟫_ℂ‖ := by
        rw [norm_one_sub_inner_comm_t31, norm_one_sub_inner_smul_sphere_eq a r ξ,
          norm_one_sub_inner_comm_t31]
      rw [ha_eq, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _),
        ← Real.rpow_neg (norm_nonneg _)]
      ring
    have hexp : (1 - r ^ 2) ^ q * ((1 - r ^ 2) ^ s * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t) =
        (1 - r ^ 2) ^ (q + s) * (1 - ‖a‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ t := by
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add h1r]
    rw [hint_eq, ← mul_assoc, hexp, hCp]
    exact hbd r hr a ha w hw
  have hen : lpqsENorm p q s (testKernel p q t w) ≤ ENNReal.ofReal C :=
    lpqsENorm_le_of_forall_slice_le hp hC.le hw_diff.continuousOn hslice
  refine ⟨memHpqsSpace_iff.mpr ⟨hw_diff, hen.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  simpa only [lpqsNorm_def, ENNReal.toReal_ofReal hC.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hen

end TestKernelNormBound

/-! ### 3. Locally uniform convergence of test kernels and Theorem 3.1 (2)–(4) -/

section MainTheorems

/-- As `‖b j‖ → 1` inside `B_n`, the normalized test kernels `testKernel p q t (b j)` converge
locally uniformly to `0` on `B_n`. -/
theorem tendstoLocallyUniformlyOn_testKernel_zero {n : ℕ} {p q t : ℝ}
    (hp : 0 < p) (ht : 0 < t) {b : ℕ → EuclideanSpace ℂ (Fin n)}
    (hb_ball : ∀ j, b j ∈ Metric.ball 0 1)
    (hb_tend : Tendsto (fun j ↦ ‖b j‖) atTop (𝓝 1)) :
    TendstoLocallyUniformlyOn (fun j ↦ testKernel p q t (b j)) 0 atTop (Metric.ball 0 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_cpct
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hK_ne : K.Nonempty
  · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hK_cpct.exists_isMaxOn hK_ne continuous_norm.continuousOn
    set r : ℝ := ‖z₀‖
    have hr_lt : r < 1 := mem_ball_zero_iff.mp (hK_sub hz₀_mem)
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    set e : ℝ := (q + (n : ℝ) + t) / p
    set M_K : ℝ := max ((1 - r) ^ (-e)) (2 ^ (-e))
    have hM_pos : 0 < M_K := lt_max_of_lt_left (Real.rpow_pos_of_pos h1r_pos _)
    have hden_bd : ∀ j : ℕ, ∀ z ∈ K, ‖1 - ⟪b j, z⟫_ℂ‖ ^ (-e) ≤ M_K := fun j z hz ↦ by
      have hz_le : ‖z‖ ≤ r := hz₀_max hz
      have hbj_lt : ‖b j‖ < 1 := mem_ball_zero_iff.mp (hb_ball j)
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz)
      have h1r_le : 1 - r ≤ ‖1 - ⟪b j, z⟫_ℂ‖ := by
        have h1 := one_sub_norm_le_norm_one_sub_inner_t31 (x := z) (y := b j) hbj_lt.le
        rw [norm_one_sub_inner_comm_t31 z (b j)] at h1
        linarith
      have h_le2 : ‖1 - ⟪b j, z⟫_ℂ‖ ≤ 2 := norm_one_sub_inner_le_two_t31 hbj_lt.le hz_lt.le
      by_cases he : 0 ≤ -e
      · exact (Real.rpow_le_rpow (norm_nonneg _) h_le2 he).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos h1r_pos h1r_le (le_of_not_ge he)).trans
          (le_max_left _ _)
    have htp : 0 < t / p := div_pos ht hp
    have h_lim_1b : Tendsto (fun j ↦ 1 - ‖b j‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hb_tend.pow 2)
    have h_lim_pow : Tendsto (fun j ↦ M_K * (1 - ‖b j‖ ^ 2) ^ (t / p)) atTop (𝓝 0) := by
      have hcomp := (Real.continuous_rpow_const htp.le).continuousAt.tendsto.comp h_lim_1b
      simpa [Function.comp_def, Real.zero_rpow htp.ne'] using hcomp.const_mul M_K
    have hj_ev := h_lim_pow.eventually (gt_mem_nhds hε)
    filter_upwards [hj_ev] with j hj z hz
    have hbj_lt : ‖b j‖ < 1 := mem_ball_zero_iff.mp (hb_ball j)
    have h1bj : 0 < 1 - ‖b j‖ ^ 2 := one_sub_norm_sq_pos_t31 (hb_ball j)
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz)
    have hnum_ne : ((1 - ‖b j‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1bj.ne'
    have hden_ne : 1 - ⟪b j, z⟫_ℂ ≠ 0 :=
      norm_pos_iff.mp (norm_one_sub_inner_pos_t31 hbj_lt hz_lt.le)
    rw [Pi.zero_apply, dist_zero_left, testKernel_apply, norm_div,
      norm_cpow_ofReal_eq_t31 hnum_ne, norm_cpow_ofReal_eq_t31 hden_ne, Complex.norm_real,
      Real.norm_of_nonneg h1bj.le, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), mul_comm]
    calc ‖1 - ⟪b j, z⟫_ℂ‖ ^ (-e) * (1 - ‖b j‖ ^ 2) ^ (t / p)
        ≤ M_K * (1 - ‖b j‖ ^ 2) ^ (t / p) :=
          mul_le_mul_of_nonneg_right (hden_bd j z hz) (Real.rpow_nonneg h1bj.le _)
      _ < ε := hj
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    exact Eventually.of_forall fun _ _ h ↦ False.elim h

/-- **Theorem 3.1(2)** (`arXiv:2505.08661`): if `q + n > 0` and `C_φ` is compact on
`H^{p,q,s}(B_n)`, then `(1 - ‖w‖²) / (1 - ‖φ(w)‖²) → 0` as `‖w‖ → 1⁻`. -/
theorem theorem_3_1_part2 {n : ℕ} {p q s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ))
    (hqs : 0 ≤ q + s) (hqn_pos : 0 < q + (n : ℝ))
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : IsHolomorphicSelfMap φ)
    (hcomp : IsCompactCompOpOnHpqs p q s φ) :
    CompactBoundaryCondition φ := by
  have _ : NeZero n := neZero_of_lt_natCast hs0 hsn
  rw [compactBoundaryCondition_iff]
  by_contra! hnot
  obtain ⟨ε, hε, hcontra⟩ := hnot
  have hr_mem : ∀ j : ℕ, 1 - 1 / ((j : ℝ) + 2) ∈ Set.Ico (0 : ℝ) 1 := fun j ↦ by
    have hj2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hinv_pos : 0 < ((j : ℝ) + 2)⁻¹ := by positivity
    have hinv_le : ((j : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]; exact one_div_le_one_div_of_le two_pos hj2
    simp only [one_div]
    exact ⟨by linarith, by linarith⟩
  choose w hw_ball hw_norm hw_ratio using fun j : ℕ ↦ hcontra (1 - 1 / ((j : ℝ) + 2)) (hr_mem j)
  have hφ_tend : Tendsto (fun j ↦ ‖φ (w j)‖) atTop (𝓝 1) := by
    have h1_nonneg : ∀ j : ℕ, 0 ≤ 1 - ‖φ (w j)‖ := fun j ↦
      sub_nonneg.mpr (mem_ball_zero_iff.mp (hφ.mapsTo (hw_ball j))).le
    have h1_le : ∀ j : ℕ, 1 - ‖φ (w j)‖ ≤ (2 / ε) / ((j : ℝ) + 2) := fun j ↦ by
      have hw_lt : ‖w j‖ < 1 := mem_ball_zero_iff.mp (hw_ball j)
      have hφ_lt : ‖φ (w j)‖ < 1 := mem_ball_zero_iff.mp (hφ.mapsTo (hw_ball j))
      have h1φ : 0 < 1 - ‖φ (w j)‖ ^ 2 := by nlinarith [norm_nonneg (φ (w j))]
      have h1w_bd : 1 - ‖w j‖ ^ 2 ≤ 2 / ((j : ℝ) + 2) := by
        have hnw := hw_norm j
        simp only [div_eq_mul_inv] at hnw ⊢
        nlinarith [norm_nonneg (w j)]
      have hε_mul : ε * (1 - ‖φ (w j)‖ ^ 2) ≤ 1 - ‖w j‖ ^ 2 := (le_div_iff₀ h1φ).mp (hw_ratio j)
      have h1φ_sq : 1 - ‖φ (w j)‖ ^ 2 ≤ (2 / ε) / ((j : ℝ) + 2) := by
        calc 1 - ‖φ (w j)‖ ^ 2 ≤ (1 - ‖w j‖ ^ 2) / ε := (le_div_iff₀' hε).mpr hε_mul
          _ ≤ (2 / ((j : ℝ) + 2)) / ε := div_le_div_of_nonneg_right h1w_bd hε.le
          _ = (2 / ε) / ((j : ℝ) + 2) := by ring
      have h1φ_le : 1 - ‖φ (w j)‖ ≤ 1 - ‖φ (w j)‖ ^ 2 := by nlinarith [norm_nonneg (φ (w j))]
      exact h1φ_le.trans h1φ_sq
    have h_lim_rhs : Tendsto (fun j : ℕ ↦ (2 / ε) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have h_sub_zero : Tendsto (fun j ↦ 1 - ‖φ (w j)‖) atTop (𝓝 0) :=
      squeeze_zero h1_nonneg h1_le h_lim_rhs
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_sub_zero
  set t : ℝ := |q| + p
  have ht : 0 < t := by positivity
  let g : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun j ↦ testKernel p q t (φ (w j))
  obtain ⟨Cg, _, hCg⟩ := memHpqsSpace_testKernel_and_norm_le hp hs0 hsn hqs hqn_pos.le ht
  have hg_mem : ∀ j, MemHpqsSpace p q s (g j) := fun j ↦
    (hCg (φ (w j)) (hφ.mapsTo (hw_ball j))).1
  have hg_norm : ∀ j, lpqsNorm p q s (g j) ≤ Cg := fun j ↦
    (hCg (φ (w j)) (hφ.mapsTo (hw_ball j))).2
  have hg_loc : TendstoLocallyUniformlyOn g 0 atTop (Metric.ball 0 1) :=
    tendstoLocallyUniformlyOn_testKernel_zero hp ht (fun j ↦ hφ.mapsTo (hw_ball j)) hφ_tend
  have hcomp_lim : Tendsto (fun j ↦ lpqsNorm p q s (compOp φ (g j))) atTop (𝓝 0) :=
    isCompactCompOpOnHpqs_tendsto_zero_of_isCompact hp hs0.le hφ.mapsTo hcomp hg_mem ⟨Cg, hg_norm⟩
      hg_loc
  obtain ⟨Cpt, _, hpt⟩ := hpqs_pointwise_eval_bound (n := n) (q := q) hp hs0.le
  obtain ⟨_, _, hbdd_op⟩ := isBoundedCompOpOnHpqs_iff.mp hcomp.isBounded
  set e : ℝ := (q + (n : ℝ)) / p
  have he_pos : 0 < e := div_pos hqn_pos hp
  have h_eps_le : ∀ j : ℕ, ε ^ e ≤ Cpt * lpqsNorm p q s (compOp φ (g j)) := fun j ↦ by
    have h1w : 0 < 1 - ‖w j‖ ^ 2 := one_sub_norm_sq_pos_t31 (hw_ball j)
    have h1φ : 0 < 1 - ‖φ (w j)‖ ^ 2 := one_sub_norm_sq_pos_t31 (hφ.mapsTo (hw_ball j))
    have heval := hpt (hbdd_op _ (hg_mem j)).1 (w j) (hw_ball j)
    have hdiag : ‖compOp φ (g j) (w j)‖ = (1 - ‖φ (w j)‖ ^ 2) ^ (-e) := by
      rw [compOp_apply]
      dsimp only [g]
      rw [testKernel_self hp (hφ.mapsTo (hw_ball j)), Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg h1φ.le _)]
    rw [hdiag] at heval
    have h1w_pos : 0 < (1 - ‖w j‖ ^ 2) ^ e := Real.rpow_pos_of_pos h1w e
    have hmul := mul_le_mul_of_nonneg_right heval h1w_pos.le
    rw [div_mul_cancel₀ _ h1w_pos.ne'] at hmul
    have hlhs : ((1 - ‖w j‖ ^ 2) / (1 - ‖φ (w j)‖ ^ 2)) ^ e =
        (1 - ‖φ (w j)‖ ^ 2) ^ (-e) * (1 - ‖w j‖ ^ 2) ^ e := by
      rw [Real.div_rpow h1w.le h1φ.le, div_eq_mul_inv, ← Real.rpow_neg h1φ.le, mul_comm]
    have hε_pow : ε ^ e ≤ ((1 - ‖w j‖ ^ 2) / (1 - ‖φ (w j)‖ ^ 2)) ^ e :=
      Real.rpow_le_rpow hε.le (hw_ratio j) he_pos.le
    exact hε_pow.trans (hlhs ▸ hmul)
  have hrhs_lim : Tendsto (fun j ↦ Cpt * lpqsNorm p q s (compOp φ (g j))) atTop (𝓝 0) := by
    simpa using hcomp_lim.const_mul Cpt
  have hle_zero : ε ^ e ≤ 0 := ge_of_tendsto hrhs_lim (Eventually.of_forall h_eps_le)
  exact not_le.mpr (Real.rpow_pos_of_pos hε e) hle_zero

/-- **Theorem 3.1(3)** (`arXiv:2505.08661`): if `‖φ‖_∞ < 1`, then `C_φ` is compact on
`H^{p,q,s}(B_n)`. -/
theorem theorem_3_1_part3 {n : ℕ} {p q s : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ))
    (hqs : 0 ≤ q + s) (hqn : 0 ≤ q + (n : ℝ))
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : IsHolomorphicSelfMap φ)
    (hinf : symbolSupNorm φ < 1) :
    IsCompactCompOpOnHpqs p q s φ := by
  have _ : NeZero n := neZero_of_lt_natCast hs0 hsn
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hφ_le⟩ := (symbolSupNorm_lt_one_iff hφ.mapsTo).mp hinf
  obtain ⟨Cw, hCw, hw_bd⟩ := hpqs_slice_weight_sup_bound (n := n) hs0.le hqs hqn
  have hCw_pow : (Cw ^ (1 / p)) ^ p = Cw := by
    rw [← Real.rpow_mul hCw.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have lpqsNorm_compOp_le_of_closedBall_bound :
      ∀ {h : EuclideanSpace ℂ (Fin n) → ℂ}, MemHpqsSpace p q s h →
        ∀ {M : ℝ}, 0 ≤ M → (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) ρ, ‖h z‖ ≤ M) →
          MemHpqsSpace p q s (compOp φ h) ∧
            lpqsNorm p q s (compOp φ h) ≤ M * Cw ^ (1 / p) := by
    intro h hh M hM hh_bd
    have hdiff_c : DifferentiableOn ℂ (compOp φ h) (Metric.ball 0 1) :=
      hφ.compOp_differentiableOn (memHpqsSpace_iff.mp hh).1
    have hslice : ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (1 - r ^ 2) ^ q *
          ∫ ξ, ‖compOp φ h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
              (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
            ∂(Complex.unitSphereMeasure n) ≤ (M * Cw ^ (1 / p)) ^ p := by
      intro r hr a ha
      have h1r_nn : 0 ≤ (1 - r ^ 2) ^ q := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) q
      have hint1 := integrable_hpqs_slice hp s hr ha hdiff_c.continuousOn
      have hint2 := integrable_hpqs_slice hp s hr ha (continuousOn_const (c := (1 : ℂ)))
      have hint_w : Integrable
          (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
            M ^ p * (1 - ‖Complex.ballAutomorphism a
              (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
          (Complex.unitSphereMeasure n) := by
        simpa only [norm_one, Real.one_rpow, one_mul] using hint2.const_mul (M ^ p)
      have hpt_le : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ‖compOp φ h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
              (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s ≤
            M ^ p * (1 - ‖Complex.ballAutomorphism a
              (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s := by
        intro ξ
        have hmem_ball : r • (ξ : EuclideanSpace ℂ (Fin n)) ∈ Metric.ball 0 1 := by
          rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
            Real.norm_of_nonneg hr.1]
          exact hr.2
        have hmem_cball : φ (r • (ξ : EuclideanSpace ℂ (Fin n))) ∈
            Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) ρ :=
          mem_closedBall_zero_iff.mpr (hφ_le _ hmem_ball)
        have hba_nn : 0 ≤ (1 - ‖Complex.ballAutomorphism a
            (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s :=
          Real.rpow_nonneg
            (one_sub_norm_sq_pos_t31 (Complex.mapsTo_ballAutomorphism ha hmem_ball)).le s
        rw [compOp_apply]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hh_bd _ hmem_cball) hp.le) hba_nn
      have hint_le := integral_mono hint1 hint_w hpt_le
      rw [integral_const_mul] at hint_le
      calc (1 - r ^ 2) ^ q *
            ∫ ξ, ‖compOp φ h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
                (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
              ∂(Complex.unitSphereMeasure n)
          ≤ (1 - r ^ 2) ^ q * (M ^ p *
              ∫ ξ, (1 - ‖Complex.ballAutomorphism a
                  (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
                ∂(Complex.unitSphereMeasure n)) := mul_le_mul_of_nonneg_left hint_le h1r_nn
        _ = M ^ p * ((1 - r ^ 2) ^ q *
              ∫ ξ, (1 - ‖Complex.ballAutomorphism a
                  (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
                ∂(Complex.unitSphereMeasure n)) := by ring
        _ ≤ M ^ p * Cw := mul_le_mul_of_nonneg_left (hw_bd r hr a ha) (Real.rpow_nonneg hM p)
        _ = (M * Cw ^ (1 / p)) ^ p := by
            rw [Real.mul_rpow hM (Real.rpow_nonneg hCw.le _), hCw_pow]
    have hen := lpqsENorm_le_of_forall_slice_le hp (by positivity) hdiff_c.continuousOn hslice
    refine ⟨memHpqsSpace_iff.mpr ⟨hdiff_c, hen.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
    simpa only [lpqsNorm_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ M * Cw ^ (1 / p))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hen
  have hbdd : IsBoundedCompOpOnHpqs p q s φ := by
    obtain ⟨Cpt, hCpt, hpt⟩ := hpqs_pointwise_eval_bound (n := n) (q := q) hp hs0.le
    have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
    set e : ℝ := (q + (n : ℝ)) / p
    set denom : ℝ := min 1 ((1 - ρ ^ 2) ^ e)
    have hdenom : 0 < denom := lt_min zero_lt_one (Real.rpow_pos_of_pos h1ρ e)
    refine (isBoundedCompOpOnHpqs_iff).mpr ⟨(Cpt / denom) * Cw ^ (1 / p), by positivity,
      fun g hg ↦ ?_⟩
    have hg_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) ρ,
        ‖g z‖ ≤ (Cpt / denom) * lpqsNorm p q s g := fun z hz ↦ by
      have hz_ball := closedBall_subset_ball hρ1 hz
      have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_t31 hz_ball
      have h1z_le1 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      have h1ρ_le : 1 - ρ ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
        have := mem_closedBall_zero_iff.mp hz
        nlinarith [norm_nonneg z]
      have hden_le : denom ≤ (1 - ‖z‖ ^ 2) ^ e := by
        by_cases he : 0 ≤ e
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow h1ρ.le h1ρ_le he)
        · exact (min_le_left _ _).trans (by
            simpa using Real.rpow_le_rpow_of_nonpos h1z h1z_le1 (le_of_not_ge he))
      calc ‖g z‖ ≤ Cpt * lpqsNorm p q s g / (1 - ‖z‖ ^ 2) ^ e := hpt hg z hz_ball
        _ ≤ Cpt * lpqsNorm p q s g / denom := by
            gcongr; exact mul_nonneg hCpt.le (lpqsNorm_nonneg p q s g)
        _ = (Cpt / denom) * lpqsNorm p q s g := by ring
    have hres := lpqsNorm_compOp_le_of_closedBall_bound hg
      (mul_nonneg (div_nonneg hCpt.le hdenom.le) (lpqsNorm_nonneg p q s g)) hg_bd
    refine ⟨hres.1, hres.2.trans_eq (by ring)⟩
  refine isCompactCompOpOnHpqs_of_tendsto hp hs0.le hbdd fun h hh _ hloc ↦ ?_
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
    hloc (Metric.closedBall 0 ρ) (closedBall_subset_ball hρ1) (isCompact_closedBall 0 ρ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * Cw ^ (1 / p))
  have hδ : 0 < δ := by positivity
  have h_ev := Metric.tendstoUniformlyOn_iff.mp hunif δ hδ
  filter_upwards [h_ev] with k hk
  have hk_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) ρ, ‖h k z‖ ≤ δ :=
    fun z hz ↦ by
      have hdist : dist ((0 : EuclideanSpace ℂ (Fin n) → ℂ) z) (h k z) < δ := hk z hz
      rw [Pi.zero_apply, dist_zero_left] at hdist
      exact hdist.le
  have hres := (lpqsNorm_compOp_le_of_closedBall_bound (hh k) hδ.le hk_bd).2
  have hlt : lpqsNorm p q s (compOp φ (h k)) < ε := by
    calc lpqsNorm p q s (compOp φ (h k)) ≤ δ * Cw ^ (1 / p) := hres
      _ = ε / 2 := by dsimp only [δ]; field_simp [(Real.rpow_pos_of_pos hCw (1 / p)).ne']
      _ < ε := half_lt_self hε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lpqsNorm_nonneg p q s _)]
  exact hlt

/-- **Theorem 3.1(4)** (`arXiv:2505.08661`): if `C_φ` is bounded on `H^{p,q,s}(B_n)`, then
the weighted spherical Carleson-type condition `(3.2)` holds for every `t > 0`. -/
theorem theorem_3_1_part4 {n : ℕ} {p q s t : ℝ}
    (hp : 0 < p) (hs0 : 0 < s) (hsn : s < (n : ℝ))
    (hqs : 0 ≤ q + s) (hqn : 0 ≤ q + (n : ℝ)) (ht : 0 < t)
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hbdd : IsBoundedCompOpOnHpqs p q s φ) :
    ∃ C > 0, ∀ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (1 - ρ ^ 2) ^ q *
          ∫ ξ, ((1 - ‖w‖ ^ 2) ^ t *
              (1 - ‖Complex.ballAutomorphism a (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s) /
            ‖1 - ⟪φ (ρ • (ξ : EuclideanSpace ℂ (Fin n))), w⟫_ℂ‖ ^ (q + (n : ℝ) + t)
            ∂(Complex.unitSphereMeasure n) ≤ C := by
  obtain ⟨Cop, hCop, hbd⟩ := (isBoundedCompOpOnHpqs_iff).mp hbdd
  obtain ⟨Ck, hCk, hkern⟩ := memHpqsSpace_testKernel_and_norm_le hp hs0 hsn hqs hqn ht
  have hqnt : 0 < q + (n : ℝ) + t := by linarith
  refine ⟨(Cop * Ck) ^ p, by positivity, fun ρ hρ a ha w hw ↦ ?_⟩
  obtain ⟨hw_mem, hw_norm⟩ := hkern w hw
  obtain ⟨hCf_mem, hCf_norm⟩ := hbd (testKernel p q t w) hw_mem
  have hslice := slice_integral_le_lpqsNorm_rpow hp
    (memHpqsSpace_iff.mp hCf_mem).1.continuousOn (memHpqsSpace_iff.mp hCf_mem).2 hρ ha
  have hint_eq :
      ∫ ξ, ((1 - ‖w‖ ^ 2) ^ t *
          (1 - ‖Complex.ballAutomorphism a (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s) /
        ‖1 - ⟪φ (ρ • (ξ : EuclideanSpace ℂ (Fin n))), w⟫_ℂ‖ ^ (q + (n : ℝ) + t)
        ∂(Complex.unitSphereMeasure n) =
      ∫ ξ, ‖compOp φ (testKernel p q t w) (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
          (1 - ‖Complex.ballAutomorphism a (ρ • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s
        ∂(Complex.unitSphereMeasure n) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [compOp_apply, norm_testKernel_rpow_eq hp hqnt hw _, norm_one_sub_inner_comm_t31 w]
    ring
  rw [hint_eq]
  have hnorm_le : lpqsNorm p q s (compOp φ (testKernel p q t w)) ≤ Cop * Ck :=
    hCf_norm.trans (mul_le_mul_of_nonneg_left hw_norm hCop.le)
  exact hslice.trans (Real.rpow_le_rpow (lpqsNorm_nonneg p q s _) hnorm_le hp.le)

end MainTheorems

end Papers.arxiv_2505_08661
