module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giuseppe Toscani,
   "Energy distance and evolution problems: a promising tool for kinetic equations",
   arXiv:2510.09123, https://arxiv.org/abs/2510.09123v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Singular Riesz Kernel Derivatives and Slice Integration by Parts

This module formalizes the singular kernel derivative formulas and regularized slice integration by
parts identities against `‖x - y‖^α` (`0 < α < 2`) needed for Section 4 of Auricchio and Toscani,
*"Energy distance and evolution problems: a promising tool for kinetic equations"*
(`arXiv:2510.09123`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_09123.hasFDerivAt_norm_sub_rpow`,
  `Papers.arxiv_2510_09123.laplacian_norm_sub_rpow`: Fréchet derivative and Laplacian of
  `x ↦ ‖x - y‖^α` away from the singularity `x = y`.
* `Papers.arxiv_2510_09123.drift_ibp_slice`,
  `Papers.arxiv_2510_09123.laplacian_ibp_slice`: regularized slice integration-by-parts
  identities against `‖x - y‖^α` via smooth cutoffs and `(‖x - y‖² + ε)^{α/2}`.

## Source correspondence

- `Energy-RM.tex`, Section 4 (`\label{sec:RN}`, lines 489–518):
  - Eq. `(4.5)`–`(4.6)`: `hasFDerivAt_norm_sub_rpow`,
    `drift_ibp_slice`.
  - Eq. `(4.8)`–`(4.9)`: `laplacian_norm_sub_rpow`,
    `laplacian_ibp_slice`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Metric Set Filter InnerProductSpace Laplacian
open scoped Real ENNReal RealInnerProductSpace Topology Gradient ContDiff Distributions

namespace Papers.arxiv_2510_09123

noncomputable section

section KernelAndIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Gradient of `x ↦ ‖x - y‖ ^ α` away from `y` (`x ≠ y`):
`fderiv ℝ (fun x ↦ ‖x - y‖ ^ α) x v = α * ‖x - y‖ ^ (α - 2) * ⟪x - y, v⟫_ℝ`. -/
theorem hasFDerivAt_norm_sub_rpow {α : ℝ} {x y : E} (hxy : x ≠ y) :
    HasFDerivAt (fun z : E ↦ ‖z - y‖ ^ α)
      ((α * ‖x - y‖ ^ (α - 2)) • (innerSL ℝ (x - y))) x := by
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hd := (TauCeti.hasFDerivAt_norm_rpow_of_ne α hne).comp x ((hasFDerivAt_id x).sub_const y)
  refine hd.congr_fderiv ?_
  ext v; simp [smul_apply, innerSL_apply_apply]

/-- Laplacian of `x ↦ ‖x - y‖ ^ α` away from `y` (`x ≠ y`):
`Δ (fun x ↦ ‖x - y‖ ^ α) x = α * (dim E - 2 + α) * ‖x - y‖ ^ (-(2 - α))`. -/
theorem laplacian_norm_sub_rpow {α : ℝ} {x y : E} (hxy : x ≠ y) :
    Δ (fun z : E ↦ ‖z - y‖ ^ α) x =
      α * ((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ (-(2 - α)) := by
  have heq : (fun z : E ↦ ‖z - y‖ ^ α) = fun z : E ↦ ‖z + (-y)‖ ^ α := by
    ext z; simp [sub_eq_add_neg]
  have htrans := congrFun (TauCeti.laplacian_comp_add_right (fun z : E ↦ ‖z‖ ^ α) (-y)) x
  have hxy' : x + -y ≠ 0 := by simpa [← sub_eq_add_neg, sub_ne_zero] using hxy
  rw [heq, htrans, TauCeti.laplacian_norm_rpow_of_ne α hxy']
  simp only [← sub_eq_add_neg]
  rw [show α - 2 = -(2 - α) by ring]
  ring

private def regKernel (ε α : ℝ) (y x : E) : ℝ :=
  (‖x - y‖ ^ 2 + ε) ^ (α / 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma regKernel_nonneg {ε α : ℝ} (hε : 0 < ε) (y x : E) : 0 ≤ regKernel ε α y x :=
  Real.rpow_nonneg (by positivity) _

omit [FiniteDimensional ℝ E] in
private lemma contDiff_regKernel {ε α : ℝ} (hε : 0 < ε) (y : E) :
    ContDiff ℝ ∞ (regKernel ε α y) := by
  have hq : ContDiff ℝ ∞ fun x : E ↦ ‖x - y‖ ^ 2 + ε :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  exact hq.rpow_const_of_ne (fun x ↦ (by positivity : 0 < ‖x - y‖ ^ 2 + ε).ne')

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_regKernel {ε α : ℝ} (hε : 0 < ε) (y x : E) :
    HasFDerivAt (regKernel ε α y)
      ((α * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1)) • innerSL ℝ (x - y)) x := by
  have hq : HasFDerivAt (fun z : E ↦ ‖z - y‖ ^ 2 + ε) ((2 : ℝ) • innerSL ℝ (x - y)) x := by
    have hd := ((hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y)).add_const ε
    refine hd.congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  have hpow := hq.rpow_const (p := α / 2) (Or.inl (by positivity : ‖x - y‖ ^ 2 + ε ≠ 0))
  refine hpow.congr_fderiv ?_
  ext v; simp [smul_apply, innerSL_apply_apply]; ring

private lemma laplacian_regKernel {ε α : ℝ} (hε : 0 < ε) (y x : E) :
    Δ (regKernel ε α y) x = α * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 2) *
      (((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ 2 + (Module.finrank ℝ E : ℝ) * ε) := by
  let q : E → ℝ := fun z ↦ ‖z - y‖ ^ 2 + ε
  let F : ℝ → ℝ := fun s ↦ s ^ (α / 2)
  have hq_cd : ContDiffAt ℝ 2 q x :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add
      contDiff_const).contDiffAt
  have hqx_pos : 0 < q x := by positivity
  have hF_cd : ContDiffAt ℝ 2 F (q x) := Real.contDiffAt_rpow_const_of_ne hqx_pos.ne'
  have hgrad_q : ‖∇ q x‖ ^ 2 = 4 * ‖x - y‖ ^ 2 := by
    have hqd : HasFDerivAt q ((2 : ℝ) • innerSL ℝ (x - y)) x := by
      have hd := ((hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)).add_const ε
      refine hd.congr_fderiv ?_
      ext v; simp [innerSL_apply_apply]
    rw [TauCeti.norm_gradient_eq_norm_fderiv, hqd.fderiv, norm_smul,
      Real.norm_of_nonneg zero_le_two, innerSL_apply_norm]
    ring
  have hΔ_q : Δ q x = 2 * (Module.finrank ℝ E : ℝ) := by
    have hq_eq : q = fun z : E ↦ (fun w : E ↦ ‖w‖ ^ 2 + ε) (z + (-y)) := by
      ext z; simp [q, sub_eq_add_neg]
    have hconst : (fun w : E ↦ ‖w‖ ^ 2 + ε) = (fun w : E ↦ ‖w‖ ^ 2) + fun _ ↦ ε := rfl
    have htrans := congrFun (TauCeti.laplacian_comp_add_right (fun w : E ↦ ‖w‖ ^ 2 + ε) (-y)) x
    rw [hq_eq, htrans]
    have hd1 : ContDiffAt ℝ 2 (fun w : E ↦ ‖w‖ ^ 2) (x + (-y)) :=
      (contDiff_norm_sq ℝ).contDiffAt
    have hd2 : ContDiffAt ℝ 2 (fun _ : E ↦ ε) (x + (-y)) := contDiffAt_const
    rw [hconst, hd1.laplacian_add hd2, TauCeti.laplacian_norm_sq, laplacian_const, Pi.zero_apply,
      add_zero]
  have hF1 : deriv F (q x) = α / 2 * (q x) ^ (α / 2 - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hqx_pos.ne')).deriv
  have hF2 : deriv (deriv F) (q x) = α / 2 * (α / 2 - 1) * (q x) ^ (α / 2 - 2) := by
    have heq : deriv F =ᶠ[𝓝 (q x)] fun s ↦ α / 2 * s ^ (α / 2 - 1) := by
      filter_upwards [Ioi_mem_nhds hqx_pos] with s (hs : 0 < s)
      exact (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).deriv
    have hd : HasDerivAt (fun s ↦ α / 2 * s ^ (α / 2 - 1))
        (α / 2 * ((α / 2 - 1) * (q x) ^ (α / 2 - 1 - 1))) (q x) :=
      (Real.hasDerivAt_rpow_const (Or.inl hqx_pos.ne')).const_mul (α / 2)
    rw [heq.deriv_eq, hd.deriv]
    ring_nf
  have hcomp : regKernel ε α y = F ∘ q := rfl
  rw [hcomp, hF_cd.laplacian_comp hq_cd, hF1, hF2, hgrad_q, hΔ_q]
  have hsplit : (q x) ^ (α / 2 - 1) = (q x) ^ (α / 2 - 2) * (‖x - y‖ ^ 2 + ε) := by
    calc (q x) ^ (α / 2 - 1) = (q x) ^ ((α / 2 - 2) + 1) := by ring_nf
      _ = (q x) ^ (α / 2 - 2) * (q x) ^ (1 : ℝ) := Real.rpow_add hqx_pos _ _
      _ = (q x) ^ (α / 2 - 2) * (‖x - y‖ ^ 2 + ε) := by rw [Real.rpow_one]
  rw [hsplit]
  simp only [q]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma regKernel_le {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hα0 : 0 < α) (hα2 : α < 2) (y x : E) :
    regKernel ε α y x ≤ 2 * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
  have hq1 : 1 ≤ ‖x - y‖ ^ 2 + 1 := by linarith [sq_nonneg ‖x - y‖]
  have h1 : regKernel ε α y x ≤ (‖x - y‖ ^ 2 + 1) ^ (α / 2) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have h2 : (‖x - y‖ ^ 2 + 1) ^ (α / 2) ≤ ‖x - y‖ ^ 2 + 1 :=
    Real.rpow_le_self_of_one_le hq1 (by linarith)
  have htri : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have hn : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have hsq : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
      nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖, mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖x‖)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma rpow_sq_add_eps_mul_le {ε α t : ℝ} (hε : 0 < ε) (hα2 : α < 2)
    {y x : E} (hxy : x ≠ y) (ht : t ≤ ‖x - y‖ ^ 2 + ε) :
    (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 2) * t ≤ ‖x - y‖ ^ (-(2 - α)) := by
  have hpos_r : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hq_pos : 0 < ‖x - y‖ ^ 2 + ε := by positivity
  have hle1 : (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 2) * t ≤
      (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 2) * (‖x - y‖ ^ 2 + ε) :=
    mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hq_pos.le _)
  have heq1 : (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 2) * (‖x - y‖ ^ 2 + ε) =
      (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) := by
    calc (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 2) * (‖x - y‖ ^ 2 + ε)
        = (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 2) * (‖x - y‖ ^ 2 + ε) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) := by rw [← Real.rpow_add hq_pos]; ring_nf
  have hle2 : (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) ≤ (‖x - y‖ ^ 2) ^ (α / 2 - 1) :=
    Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpos_r) (by linarith) (by linarith)
  have heq2 : (‖x - y‖ ^ 2) ^ (α / 2 - 1) = ‖x - y‖ ^ (-(2 - α)) := by
    rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hpos_r.le, Nat.cast_ofNat]; congr 1; ring
  exact hle1.trans (heq1.trans_le (hle2.trans_eq heq2))

private lemma abs_laplacian_regKernel_le (hn : 2 ≤ Module.finrank ℝ E)
    {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hα2 : α < 2) {y x : E} (hxy : x ≠ y) :
    |Δ (regKernel ε α y) x| ≤
      α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ (-(2 - α)) := by
  have hn2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hq_pos : 0 < ‖x - y‖ ^ 2 + ε := by positivity
  have h_nn : 0 ≤ Δ (regKernel ε α y) x := by
    rw [laplacian_regKernel hε y x]
    exact mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hq_pos.le _)) (by positivity)
  rw [abs_of_nonneg h_nn, laplacian_regKernel hε y x]
  have h1 := rpow_sq_add_eps_mul_le hε hα2 hxy (t := ‖x - y‖ ^ 2) (by linarith)
  have h2 := rpow_sq_add_eps_mul_le hε hα2 hxy (t := ε) (by linarith [sq_nonneg ‖x - y‖])
  calc α * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 2) *
        (((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ 2 + (Module.finrank ℝ E : ℝ) * ε)
      = α * (((Module.finrank ℝ E : ℝ) - 2 + α) *
            ((‖x - y‖ ^ 2 + ε) ^ (α / 2 - 2) * ‖x - y‖ ^ 2) +
          (Module.finrank ℝ E : ℝ) * ((‖x - y‖ ^ 2 + ε) ^ (α / 2 - 2) * ε)) := by ring
    _ ≤ α * (((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ (-(2 - α)) +
          (Module.finrank ℝ E : ℝ) * ‖x - y‖ ^ (-(2 - α))) := by gcongr
    _ = α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ (-(2 - α)) := by ring

omit [FiniteDimensional ℝ E] in
private lemma regKernel_inner_le {ε α : ℝ} (hε : 0 < ε) (hα2 : α < 2) (x y : E) :
    (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * |⟪x, x - y⟫_ℝ| ≤ ‖x - y‖ ^ (α - 1) * ‖x‖ := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, inner_zero_right, abs_zero, mul_zero]
    positivity
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hq : (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) ≤ ‖x - y‖ ^ (α - 2) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpos)
        (le_add_of_nonneg_right hε.le) (by linarith : α / 2 - 1 ≤ 0)
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hpos.le, Nat.cast_ofNat]
      congr 1; ring
    calc (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * |⟪x, x - y⟫_ℝ|
        ≤ ‖x - y‖ ^ (α - 2) * (‖x‖ * ‖x - y‖) :=
          mul_le_mul hq (abs_real_inner_le_norm x (x - y)) (abs_nonneg _)
            (Real.rpow_nonneg hpos.le _)
      _ = (‖x - y‖ ^ (α - 2) * ‖x - y‖ ^ (1 : ℝ)) * ‖x‖ := by rw [Real.rpow_one]; ring
      _ = ‖x - y‖ ^ (α - 1) * ‖x‖ := by rw [← Real.rpow_add hpos]; ring_nf

private lemma grad_regKernel_norm_le {ε α : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hα0 : 0 < α) (hα2 : α < 2) (y x : E) :
    ‖∇ (regKernel ε α y) x‖ ≤ α * (ε ^ ((α - 1) / 2) + 1 + ‖y‖ + ‖x‖) := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv, (hasFDerivAt_regKernel hε y x).fderiv, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (by positivity) _)),
    innerSL_apply_norm]
  have hnr : (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ‖x - y‖ ≤
      (‖x - y‖ ^ 2 + ε) ^ ((α - 1) / 2) := by
    have hq : 0 < ‖x - y‖ ^ 2 + ε := by positivity
    have hle : ‖x - y‖ ≤ (‖x - y‖ ^ 2 + ε) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    calc (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ‖x - y‖
        ≤ (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * (‖x - y‖ ^ 2 + ε) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hq.le _)
      _ = (‖x - y‖ ^ 2 + ε) ^ ((α - 1) / 2) := by rw [← Real.rpow_add hq]; ring_nf
  have hpow_b : (‖x - y‖ ^ 2 + ε) ^ ((α - 1) / 2) ≤ ε ^ ((α - 1) / 2) + 1 + ‖x - y‖ := by
    by_cases hq1 : ‖x - y‖ ^ 2 + ε ≤ 1
    · rcases le_or_gt ((α - 1) / 2) 0 with hexp | hexp
      · have h_e := Real.rpow_le_rpow_of_nonpos hε (le_add_of_nonneg_left (sq_nonneg ‖x - y‖)) hexp
        linarith [norm_nonneg (x - y)]
      · have h_1 := Real.rpow_le_one (by positivity) hq1 hexp.le
        linarith [Real.rpow_nonneg hε.le ((α - 1) / 2), norm_nonneg (x - y)]
    · rw [not_le] at hq1
      have h_s : (‖x - y‖ ^ 2 + ε) ^ ((α - 1) / 2) ≤ (‖x - y‖ ^ 2 + ε) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
      have h_sq : (‖x - y‖ ^ 2 + ε) ^ ((1 : ℝ) / 2) ≤ ‖x - y‖ + 1 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [norm_nonneg (x - y)]
      linarith [Real.rpow_nonneg hε.le ((α - 1) / 2)]
  have hxy : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  calc α * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ‖x - y‖
      ≤ α * (‖x - y‖ ^ 2 + ε) ^ ((α - 1) / 2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnr hα0.le
    _ ≤ α * (ε ^ ((α - 1) / 2) + 1 + ‖x - y‖) := mul_le_mul_of_nonneg_left hpow_b hα0.le
    _ ≤ α * (ε ^ ((α - 1) / 2) + 1 + (‖x‖ + ‖y‖)) := by gcongr
    _ = α * (ε ^ ((α - 1) / 2) + 1 + ‖y‖ + ‖x‖) := by ring

omit [FiniteDimensional ℝ E] in
private lemma cutoff_fderiv_self_le {χ : E → ℝ} {R C : ℝ} (hR : 0 < R)
    (h1 : ∀ x, ‖x‖ < R → χ =ᶠ[𝓝 x] fun _ ↦ 1)
    (h0 : ∀ x, 2 * R < ‖x‖ → χ =ᶠ[𝓝 x] fun _ ↦ 0)
    (hd : ∀ x, ‖fderiv ℝ χ x‖ ≤ C / R) (x : E) :
    |(fderiv ℝ χ x) x| ≤ 2 * max C 0 := by
  by_cases hx1 : ‖x‖ < R
  · rw [(h1 x hx1).fderiv_eq, fderiv_const_apply, zero_apply, abs_zero]
    positivity
  · by_cases hx2 : 2 * R < ‖x‖
    · rw [(h0 x hx2).fderiv_eq, fderiv_const_apply, zero_apply, abs_zero]
      positivity
    · rw [← Real.norm_eq_abs]
      calc ‖(fderiv ℝ χ x) x‖ ≤ ‖fderiv ℝ χ x‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C / R) * (2 * R) := mul_le_mul (hd x) (not_lt.mp hx2) (norm_nonneg _) (by
            have : 0 ≤ ‖fderiv ℝ χ x‖ := norm_nonneg _
            linarith [hd x])
        _ = 2 * C := by field_simp
        _ ≤ 2 * max C 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two

private lemma cutoff_laplacian_mul_regKernel_le {χ : E → ℝ} {R C ε α : ℝ}
    (hR1 : 1 ≤ R) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα2 : α < 2)
    (h1 : ∀ x, ‖x‖ < R → χ =ᶠ[𝓝 x] fun _ ↦ 1)
    (h0 : ∀ x, 2 * R < ‖x‖ → χ =ᶠ[𝓝 x] fun _ ↦ 0)
    (hΔ : ∀ x, ‖Δ χ x‖ ≤ C / R ^ 2) (y x : E) :
    |Δ χ x| * regKernel ε α y x ≤ 10 * max C 0 * (1 + ‖y‖ ^ 2) := by
  by_cases hx1 : ‖x‖ < R
  · have hΔ_eq : Δ χ x = 0 := by
      have hfd : fderiv ℝ χ =ᶠ[𝓝 x] fun _ ↦ (0 : E →L[ℝ] ℝ) :=
        ((h1 x hx1).fderiv (𝕜 := ℝ)).mono fun z hz ↦ by
          dsimp only at hz ⊢; rw [hz, fderiv_const_apply]
      rw [TauCeti.laplacian_eq_traceL, hfd.fderiv_eq]
      simp
    rw [hΔ_eq, abs_zero, zero_mul]
    have : 0 ≤ max C 0 := le_max_right _ _
    positivity
  · by_cases hx2 : 2 * R < ‖x‖
    · have hΔ_eq : Δ χ x = 0 := by
        have hfd : fderiv ℝ χ =ᶠ[𝓝 x] fun _ ↦ (0 : E →L[ℝ] ℝ) :=
          ((h0 x hx2).fderiv (𝕜 := ℝ)).mono fun z hz ↦ by
            dsimp only at hz ⊢; rw [hz, fderiv_const_apply]
        rw [TauCeti.laplacian_eq_traceL, hfd.fderiv_eq]
        simp
      rw [hΔ_eq, abs_zero, zero_mul]
      have : 0 ≤ max C 0 := le_max_right _ _
      positivity
    · have hle : ‖x‖ ≤ 2 * R := not_lt.mp hx2
      have hRpos : 0 < R := by linarith
      have hxR : (1 + ‖x‖ ^ 2) / R ^ 2 ≤ 5 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg R]
      have hC' : ‖Δ χ x‖ ≤ max C 0 / R ^ 2 :=
        (hΔ x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      calc |Δ χ x| * regKernel ε α y x
          ≤ (max C 0 / R ^ 2) * (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2)) :=
            mul_le_mul hC' (regKernel_le hε0 hε1 hα0 hα2 y x) (regKernel_nonneg hε0 y x)
              (by positivity)
        _ = 2 * max C 0 * (1 + ‖y‖ ^ 2) * ((1 + ‖x‖ ^ 2) / R ^ 2) := by ring
        _ ≤ 2 * max C 0 * (1 + ‖y‖ ^ 2) * 5 := by gcongr
        _ = 10 * max C 0 * (1 + ‖y‖ ^ 2) := by ring

private lemma cutoff_grad_inner_regKernel_le {χ : E → ℝ} {R C ε α : ℝ}
    (hR1 : 1 ≤ R) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα2 : α < 2)
    (h1 : ∀ x, ‖x‖ < R → χ =ᶠ[𝓝 x] fun _ ↦ 1)
    (h0 : ∀ x, 2 * R < ‖x‖ → χ =ᶠ[𝓝 x] fun _ ↦ 0)
    (hd : ∀ x, ‖fderiv ℝ χ x‖ ≤ C / R) (y x : E) :
    2 * |⟪∇ χ x, ∇ (regKernel ε α y) x⟫_ℝ| ≤
      2 * (3 * max C 0 * (α * (ε ^ ((α - 1) / 2) + 1 + ‖y‖ + 1))) := by
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  by_cases hx1 : ‖x‖ < R
  · have hzero : ∇ χ x = 0 := by
      rw [TauCeti.gradient_eq_zero_iff, (h1 x hx1).fderiv_eq]; simp
    rw [hzero, inner_zero_left, abs_zero, mul_zero]; positivity
  · by_cases hx2 : 2 * R < ‖x‖
    · have hzero : ∇ χ x = 0 := by
        rw [TauCeti.gradient_eq_zero_iff, (h0 x hx2).fderiv_eq]; simp
      rw [hzero, inner_zero_left, abs_zero, mul_zero]; positivity
    · have hle : ‖x‖ ≤ 2 * R := not_lt.mp hx2
      have hRpos : 0 < R := by linarith
      have hdiv : (ε ^ ((α - 1) / 2) + 1 + ‖y‖ + ‖x‖) / R ≤
          3 * (ε ^ ((α - 1) / 2) + 1 + ‖y‖ + 1) := by
        rw [div_le_iff₀ hRpos]
        have : 0 ≤ ε ^ ((α - 1) / 2) + ‖y‖ := by positivity
        nlinarith
      have hcs := abs_real_inner_le_norm (∇ χ x) (∇ (regKernel ε α y) x)
      rw [TauCeti.norm_gradient_eq_norm_fderiv] at hcs
      have hχd' : ‖fderiv ℝ χ x‖ ≤ max C 0 / R :=
        (hd x).trans (div_le_div_of_nonneg_right (le_max_left _ _) hRpos.le)
      have hgk := grad_regKernel_norm_le hε0 hε1 hα0 hα2 y x
      calc 2 * |⟪∇ χ x, ∇ (regKernel ε α y) x⟫_ℝ|
          ≤ 2 * ((max C 0 / R) * (α * (ε ^ ((α - 1) / 2) + 1 + ‖y‖ + ‖x‖))) := by
            gcongr; exact hcs.trans (mul_le_mul hχd' hgk (norm_nonneg _) (by positivity))
        _ = 2 * (max C 0 * α * ((ε ^ ((α - 1) / 2) + 1 + ‖y‖ + ‖x‖) / R)) := by ring
        _ ≤ 2 * (max C 0 * α * (3 * (ε ^ ((α - 1) / 2) + 1 + ‖y‖ + 1))) := by gcongr
        _ = 2 * (3 * max C 0 * (α * (ε ^ ((α - 1) / 2) + 1 + ‖y‖ + 1))) := by ring

variable [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_sub_rpow_mul_single {s : ℝ}
    (hs_lo : -(Module.finrank ℝ E : ℝ) < s) (hs_hi : s ≤ 0) {h : E → ℝ}
    (hh : Integrable h) (hbd : ∃ M : ℝ, ∀ x : E, |h x| ≤ M) (y : E) :
    Integrable (fun x : E ↦ ‖x - y‖ ^ s * |h x|) := by
  obtain ⟨M, hM⟩ := hbd
  have hM0 : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0)
  have hball : IntegrableOn (fun x : E ↦ ‖x - y‖ ^ s * |h x|) (ball y 1) := by
    have hb := (TauCeti.integrableOn_norm_sub_rpow_ball (E := E) (mu := volume)
      hs_lo y (R := 1)).const_mul M
    refine hb.mono' (((continuous_id.sub continuous_const).norm.measurable.pow_const
      s).aestronglyMeasurable.mul hh.norm.aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) s) (abs_nonneg _)),
      mul_comm M, norm_sub_rev y x]
    exact mul_le_mul_of_nonneg_left (hM x) (Real.rpow_nonneg (norm_nonneg _) s)
  have hcompl : IntegrableOn (fun x : E ↦ ‖x - y‖ ^ s * |h x|) (ball y 1)ᶜ := by
    refine hh.norm.integrableOn.mono'
      (((continuous_id.sub continuous_const).norm.measurable.pow_const
        s).aestronglyMeasurable.mul hh.norm.aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    rw [mem_compl_iff, mem_ball_iff_norm, not_lt] at hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) s) (abs_nonneg _))]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hx hs_hi)
  rw [← integrableOn_univ, ← union_compl_self (ball y 1)]
  exact hball.union hcompl

/-- Slice integration by parts for the linear drift operator against `‖x - y‖ ^ α` (`0 < α < 2`,
`dim E ≥ 1`). Proved via smooth cutoffs `χ_R` and regularized kernels `(‖x - y‖² + ε)^{α/2}`. -/
theorem drift_ibp_slice (hn : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {h : E → ℝ} {hx : E → (E →L[ℝ] ℝ)}
    (hh_der : ∀ x : E, HasFDerivAt h (hx x) x) (hh_cont : Continuous hx)
    (hh_bd : ∃ M : ℝ, ∀ x : E, (1 + ‖x‖) * |h x| ≤ M)
    (hh_mom : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |h x|))
    (hdiv_mom : Integrable (fun x : E ↦
      (1 + ‖x‖ ^ 2) * |(Module.finrank ℝ E : ℝ) * h x + hx x x|))
    (y : E) :
    ∫ x : E, ‖x - y‖ ^ α * ((Module.finrank ℝ E : ℝ) * h x + hx x x) =
      -(α * ∫ x : E, ‖x - y‖ ^ (α - 2) * ⟪x, x - y⟫_ℝ * h x) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  let b := stdOrthonormalBasis ℝ E
  have hh_cd : ContDiff ℝ 1 h := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hh_der x).differentiableAt, ?_⟩
    have heq : fderiv ℝ h = hx := funext fun x ↦ (hh_der x).fderiv
    rwa [heq]
  have hh_cont_f : Continuous h := hh_cd.continuous
  have hh_int : Integrable h := by
    refine hh_mom.mono' hh_cont_f.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [sq_nonneg ‖x‖])
  obtain ⟨M, hM⟩ := hh_bd
  have hM0 : 0 ≤ M := (mul_nonneg (by positivity) (abs_nonneg (h 0))).trans (hM 0)
  have hdom_grad : Integrable (fun x : E ↦ α * (‖x - y‖ ^ (α - 1) * (‖x‖ * |h x|))) := by
    refine Integrable.const_mul ?_ α
    rcases le_or_gt 1 α with hα1 | hα1
    · refine (hh_mom.const_mul (2 * (1 + ‖y‖))).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (((continuous_id.sub continuous_const).norm.rpow_const (fun _ ↦ Or.inr
          (by linarith))).mul (continuous_norm.mul hh_cont_f.abs)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (mul_nonneg (norm_nonneg _) (abs_nonneg _)))]
        have hp : ‖x - y‖ ^ (α - 1) ≤ 1 + ‖x - y‖ := by
          rcases le_total ‖x - y‖ 1 with hle | hle
          · exact le_add_of_le_of_nonneg (Real.rpow_le_one (norm_nonneg _) hle (by linarith))
              (norm_nonneg _)
          · exact le_add_of_nonneg_of_le zero_le_one
              (Real.rpow_le_self_of_one_le hle (by linarith))
        have hn1 : (1 + ‖x - y‖) * ‖x‖ ≤ 2 * (1 + ‖y‖) * (1 + ‖x‖ ^ 2) := by
          have ht : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x, norm_nonneg y]
        calc ‖x - y‖ ^ (α - 1) * (‖x‖ * |h x|)
            ≤ (1 + ‖x - y‖) * (‖x‖ * |h x|) := by gcongr
          _ = ((1 + ‖x - y‖) * ‖x‖) * |h x| := by ring
          _ ≤ (2 * (1 + ‖y‖) * (1 + ‖x‖ ^ 2)) * |h x| := by gcongr
          _ = 2 * (1 + ‖y‖) * ((1 + ‖x‖ ^ 2) * |h x|) := by ring
    · have hbd_xh : ∃ M' : ℝ, ∀ x : E, |‖x‖ * h x| ≤ M' := ⟨M, fun x ↦ by
        rw [abs_mul, abs_norm]
        exact (mul_le_mul_of_nonneg_right (by linarith : ‖x‖ ≤ 1 + ‖x‖) (abs_nonneg _)).trans
          (hM x)⟩
      have h_int_xh : Integrable (fun x : E ↦ ‖x‖ * h x) := by
        refine hh_mom.mono' (continuous_norm.mul hh_cont_f).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_norm]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖x‖ - 1)]) (abs_nonneg _)
      have hn1 : -(Module.finrank ℝ E : ℝ) < α - 1 := by
        have : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
        linarith
      refine (integrable_norm_sub_rpow_mul_single hn1 (by linarith) h_int_xh hbd_xh y).congr
        (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [abs_mul, abs_norm]
  have h_reg (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
      ∫ x : E, regKernel ε α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x) =
        -(α * ∫ x : E, (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x) := by
    obtain ⟨C, hC⟩ := TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
    let C' := max C 0
    have hcut (k : ℕ) : ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ x, ‖x‖ < (k + 1 : ℝ) → χ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
        (∀ x, 2 * (k + 1 : ℝ) < ‖x‖ → χ =ᶠ[𝓝 x] fun _ ↦ 0) ∧
        (∀ x, ‖fderiv ℝ χ x‖ ≤ C / (k + 1 : ℝ)) ∧
        (∀ x, χ x ∈ Icc (0 : ℝ) 1) := by
      obtain ⟨χ, h1, h2, h3, h4, h5, _, h7⟩ := hC (k + 1 : ℝ) (by positivity)
      exact ⟨χ, h1, h2, h3, h4, h5, h7⟩
    choose χ hχ_cd hχ_supp hχ1 hχ0 hχ_fderiv hχ_mem using hcut
    have h_div_eq (k : ℕ) :
        ∫ x : E, χ k x * regKernel ε α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x) =
          -(∫ x : E, fderiv ℝ (χ k) x x * regKernel ε α y x * h x) -
          α * ∫ x : E, χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x := by
      let v : Fin (Module.finrank ℝ E) → E → ℝ := fun i x ↦
        χ k x * regKernel ε α y x * h x * ⟪b i, x⟫_ℝ
      have hv_cd (i) : ContDiff ℝ 1 (v i) :=
        ((((hχ_cd k).of_le (by simp)).mul ((contDiff_regKernel hε0 y).of_le (by simp))).mul
          hh_cd).mul (innerSL ℝ (b i)).contDiff
      have hv_supp (i) : HasCompactSupport (v i) :=
        (((hχ_supp k).mul_right).mul_right).mul_right
      have hsum_zero : ∫ x : E, ∑ i, fderiv ℝ (v i) x (b i) = 0 := by
        rw [integral_finsetSum _ fun i _ ↦
          TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hv_cd i) (hv_supp i) (b i)]
        refine Finset.sum_eq_zero fun i _ ↦
          TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hv_cd i) (hv_supp i) (b i)
      have hpoint (x : E) : ∑ i, fderiv ℝ (v i) x (b i) =
          fderiv ℝ (χ k) x x * regKernel ε α y x * h x +
          α * χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x +
          χ k x * regKernel ε α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x) := by
        have hterm (i) : fderiv ℝ (v i) x (b i) =
            fderiv ℝ (χ k) x (b i) * ⟪x, b i⟫_ℝ * (regKernel ε α y x * h x) +
            χ k x * fderiv ℝ (regKernel ε α y) x (b i) * ⟪x, b i⟫_ℝ * h x +
            χ k x * regKernel ε α y x * (hx x (b i) * ⟪x, b i⟫_ℝ + h x * ⟪b i, b i⟫_ℝ) := by
          have hd1 : HasFDerivAt (χ k) (fderiv ℝ (χ k) x) x :=
            ((hχ_cd k).differentiable (by simp) x).hasFDerivAt
          have hd2 : HasFDerivAt (regKernel ε α y) (fderiv ℝ (regKernel ε α y) x) x :=
            (((contDiff_regKernel hε0 y).differentiable (by simp) x)).hasFDerivAt
          have hd3 : HasFDerivAt h (hx x) x := hh_der x
          have hd4 : HasFDerivAt (fun z : E ↦ ⟪b i, z⟫_ℝ) (innerSL ℝ (b i)) x :=
            (innerSL ℝ (b i)).hasFDerivAt
          have hvi := ((hd1.mul hd2).mul hd3).mul hd4
          change fderiv ℝ (v i) x (b i) = _
          have hv_eq : v i = (χ k * regKernel ε α y * h) * (fun z : E ↦ ⟪b i, z⟫_ℝ) := rfl
          rw [hv_eq, hvi.fderiv]
          simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul, innerSL_apply_apply,
            real_inner_comm (b i)]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hx_repr : ∑ i, ⟪b i, x⟫_ℝ • b i = x := by
          simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x
        have hs1 : (∑ i, fderiv ℝ (χ k) x (b i) * ⟪x, b i⟫_ℝ * (regKernel ε α y x * h x)) =
            fderiv ℝ (χ k) x x * regKernel ε α y x * h x := by
          have hs' : (∑ i, fderiv ℝ (χ k) x (b i) * ⟪x, b i⟫_ℝ) = fderiv ℝ (χ k) x x := by
            have heq : (∑ i, fderiv ℝ (χ k) x (b i) * ⟪x, b i⟫_ℝ) =
                ∑ i, fderiv ℝ (χ k) x (⟪b i, x⟫_ℝ • b i) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [map_smul, smul_eq_mul, real_inner_comm (b i) x, mul_comm]
            rw [heq, ← map_sum, hx_repr]
          rw [← Finset.sum_mul, hs', mul_assoc]
        have hs2 : (∑ i, χ k x * fderiv ℝ (regKernel ε α y) x (b i) * ⟪x, b i⟫_ℝ * h x) =
            α * χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x := by
          have hfk (i) : fderiv ℝ (regKernel ε α y) x (b i) =
              α * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x - y, b i⟫_ℝ := by
            rw [(hasFDerivAt_regKernel hε0 y x).fderiv]
            simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
          simp_rw [hfk]
          have hpull : (∑ i, χ k x * (α * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x - y, b i⟫_ℝ) *
                ⟪x, b i⟫_ℝ * h x) =
              α * χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) *
                (∑ i, ⟪x, b i⟫_ℝ * ⟪x - y, b i⟫_ℝ) * h x := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          rw [hpull, show ∑ i, ⟪x, b i⟫_ℝ * ⟪x - y, b i⟫_ℝ = ⟪x, x - y⟫_ℝ from by
            simpa only [real_inner_comm] using b.sum_inner_mul_inner x (x - y)]
        have hs3 : (∑ i, χ k x * regKernel ε α y x *
              (hx x (b i) * ⟪x, b i⟫_ℝ + h x * ⟪b i, b i⟫_ℝ)) =
            χ k x * regKernel ε α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          have hgrad : (∑ i, hx x (b i) * ⟪x, b i⟫_ℝ) = hx x x := by
            have hsmul : (∑ i, hx x (b i) * ⟪x, b i⟫_ℝ) = ∑ i, hx x (⟪b i, x⟫_ℝ • b i) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [map_smul, smul_eq_mul, real_inner_comm (b i) x, mul_comm]
            rw [hsmul, ← map_sum, hx_repr]
          have htrace : (∑ i, h x * ⟪b i, b i⟫_ℝ) = (Module.finrank ℝ E : ℝ) * h x := by
            simp_rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow, mul_one,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            rw [nsmul_eq_mul, mul_comm]
          rw [hgrad, htrace]; ring
        rw [hs1, hs2, hs3]
      have hi1 : Integrable (fun x : E ↦ fderiv ℝ (χ k) x x * regKernel ε α y x * h x) := by
        refine (hh_mom.const_mul (2 * C' * (2 * (1 + ‖y‖ ^ 2)))).mono' ?_
          (ae_of_all _ fun x ↦ ?_)
        · exact (((((hχ_cd k).continuous_fderiv (by simp)).clm_apply continuous_id).mul
            (contDiff_regKernel hε0 y).continuous).mul hh_cont_f).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (regKernel_nonneg hε0 y x)]
          have hfd_bd := cutoff_fderiv_self_le (R := (k + 1 : ℝ)) (C := C) (by positivity)
            (hχ1 k) (hχ0 k) (hχ_fderiv k) x
          calc |fderiv ℝ (χ k) x x| * regKernel ε α y x * |h x|
              ≤ (2 * C') * (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2)) * |h x| :=
                mul_le_mul_of_nonneg_right (mul_le_mul hfd_bd
                  (regKernel_le hε0 hε1 hα0 hα2 y x) (regKernel_nonneg hε0 y x) (by positivity))
                  (abs_nonneg _)
            _ = 2 * C' * (2 * (1 + ‖y‖ ^ 2)) * ((1 + ‖x‖ ^ 2) * |h x|) := by ring
      have hi2 : Integrable (fun x : E ↦
          α * χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x) := by
        refine hdom_grad.mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · have hq_cont : Continuous fun x : E ↦ (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) :=
            Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)
          exact (((((continuous_const.mul (hχ_cd k).continuous).mul hq_cont).mul
            (continuous_id.inner (continuous_id.sub continuous_const))).mul
            hh_cont_f)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hα0,
            abs_of_nonneg (hχ_mem k x).1, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          have hpow_le := regKernel_inner_le hε0 hα2 x y
          calc α * χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * |⟪x, x - y⟫_ℝ| * |h x|
              ≤ α * 1 * (‖x - y‖ ^ (α - 1) * ‖x‖) * |h x| := by
                have hle1 : χ k x ≤ 1 := (hχ_mem k x).2
                rw [mul_assoc (α * χ k x)]
                exact mul_le_mul_of_nonneg_right (mul_le_mul
                  (mul_le_mul_of_nonneg_left hle1 hα0.le) hpow_le (by positivity) (by positivity))
                  (abs_nonneg _)
            _ = α * (‖x - y‖ ^ (α - 1) * (‖x‖ * |h x|)) := by ring
      have hi3 : Integrable (fun x : E ↦
          χ k x * regKernel ε α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x)) := by
        refine (hdiv_mom.const_mul (2 * (1 + ‖y‖ ^ 2))).mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact ((((hχ_cd k).continuous.mul (contDiff_regKernel hε0 y).continuous).mul
            ((continuous_const.mul hh_cont_f).add
              (hh_cont.clm_apply continuous_id)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hχ_mem k x).1,
            abs_of_nonneg (regKernel_nonneg hε0 y x)]
          have hle1 : χ k x ≤ 1 := (hχ_mem k x).2
          have hle2 := regKernel_le hε0 hε1 hα0 hα2 y x
          calc χ k x * regKernel ε α y x * |(Module.finrank ℝ E : ℝ) * h x + hx x x|
              ≤ (1 * (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2))) *
                  |(Module.finrank ℝ E : ℝ) * h x + hx x x| :=
                mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 (regKernel_nonneg hε0 y x)
                  zero_le_one) (abs_nonneg _)
            _ = 2 * (1 + ‖y‖ ^ 2) * ((1 + ‖x‖ ^ 2) *
                  |(Module.finrank ℝ E : ℝ) * h x + hx x x|) := by ring
      have h_split_sum :
          (∫ x : E, fderiv ℝ (χ k) x x * regKernel ε α y x * h x) +
            (∫ x : E, α * χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x) +
            (∫ x : E, χ k x * regKernel ε α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x)) =
          0 := by
        have hi12 : Integrable (fun x : E ↦ fderiv ℝ (χ k) x x * regKernel ε α y x * h x +
            α * χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x) := hi1.add hi2
        have h123 : (fun x : E ↦ fderiv ℝ (χ k) x x * regKernel ε α y x * h x +
              α * χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x +
              χ k x * regKernel ε α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x)) =
            fun x ↦ ∑ i, fderiv ℝ (v i) x (b i) := funext fun x ↦ (hpoint x).symm
        change (∫ x : E, (fun x ↦ fderiv ℝ (χ k) x x * regKernel ε α y x * h x) x) +
            (∫ x : E, (fun x ↦ α * χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x)
              x) +
            (∫ x : E, (fun x ↦ χ k x * regKernel ε α y x *
              ((Module.finrank ℝ E : ℝ) * h x + hx x x)) x) = 0
        rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
        simpa only [h123] using hsum_zero
      have hpull :
          ∫ x : E, α * χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x =
          α * ∫ x : E, χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x := by
        rw [← integral_const_mul]; congr 1 with x; ring
      linarith [h_split_sum, hpull]
    have h_lim1 : Tendsto (fun k : ℕ ↦ ∫ x : E, fderiv ℝ (χ k) x x * regKernel ε α y x * h x)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := (integral_zero (G := ℝ) (μ := volume)).symm
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ 2 * C' * (2 * (1 + ‖y‖ ^ 2)) * ((1 + ‖x‖ ^ 2) * |h x|)) ?_
        (hh_mom.const_mul _) (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · intro k
        exact (((((hχ_cd k).continuous_fderiv (by simp)).clm_apply continuous_id).mul
          (contDiff_regKernel hε0 y).continuous).mul hh_cont_f).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (regKernel_nonneg hε0 y x)]
        have hfd_bd := cutoff_fderiv_self_le (C := C) (by positivity : (0 : ℝ) < k + 1)
          (hχ1 k) (hχ0 k) (hχ_fderiv k) x
        calc |fderiv ℝ (χ k) x x| * regKernel ε α y x * |h x|
            ≤ (2 * C') * (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2)) * |h x| :=
              mul_le_mul_of_nonneg_right (mul_le_mul hfd_bd (regKernel_le hε0 hε1 hα0 hα2 y x)
                (regKernel_nonneg hε0 y x) (by positivity)) (abs_nonneg _)
          _ = 2 * C' * (2 * (1 + ‖y‖ ^ 2)) * ((1 + ‖x‖ ^ 2) * |h x|) := by ring
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with k hk
        have hlt : ‖x‖ < (k + 1 : ℝ) := by
          have : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _; have : (⌈‖x‖⌉₊ : ℝ) < k := Nat.cast_lt.mpr hk
          linarith
        rw [(hχ1 k x hlt).fderiv_eq]; simp
    have h_lim2 : Tendsto (fun k : ℕ ↦
          ∫ x : E, χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x)
        atTop (𝓝 (∫ x : E, (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖x - y‖ ^ (α - 1) * (‖x‖ * |h x|)) ?_ ?_ (fun k ↦ ae_of_all _ fun x ↦ ?_)
        (ae_of_all _ fun x ↦ ?_)
      · intro k
        have hq_cont : Continuous fun x : E ↦ (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) :=
          Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)
        exact (((((hχ_cd k).continuous.mul hq_cont).mul
          (continuous_id.inner (continuous_id.sub continuous_const))).mul
          hh_cont_f)).aestronglyMeasurable
      · simpa only [← mul_assoc] using (hdom_grad.div_const α).congr (ae_of_all _ fun x ↦ by
          field_simp [hα0.ne'])
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hχ_mem k x).1,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        have hpow_le := regKernel_inner_le hε0 hα2 x y
        have hχ_le : χ k x * ((‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * |⟪x, x - y⟫_ℝ|) ≤
            1 * (‖x - y‖ ^ (α - 1) * ‖x‖) :=
          mul_le_mul (hχ_mem k x).2 hpow_le (by positivity) zero_le_one
        calc χ k x * (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * |⟪x, x - y⟫_ℝ| * |h x|
            = χ k x * ((‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * |⟪x, x - y⟫_ℝ|) * |h x| := by ring
          _ ≤ (1 * (‖x - y‖ ^ (α - 1) * ‖x‖)) * |h x| :=
              mul_le_mul_of_nonneg_right hχ_le (abs_nonneg _)
          _ = ‖x - y‖ ^ (α - 1) * (‖x‖ * |h x|) := by ring
      · have h_tend_χ : Tendsto (fun n : ℕ ↦ χ n x) atTop (𝓝 1) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with k hk
          have hlt : ‖x‖ < (k + 1 : ℝ) := by
            have : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _; have : (⌈‖x‖⌉₊ : ℝ) < k := Nat.cast_lt.mpr hk
            linarith
          exact (hχ1 k x hlt).eq_of_nhds.symm
        simpa only [one_mul] using ((h_tend_χ.mul_const
          ((‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1))).mul_const ⟪x, x - y⟫_ℝ).mul_const (h x)
    have h_lim3 : Tendsto (fun k : ℕ ↦
          ∫ x : E, χ k x * regKernel ε α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x))
        atTop (𝓝 (∫ x : E, regKernel ε α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ 2 * (1 + ‖y‖ ^ 2) *
          ((1 + ‖x‖ ^ 2) * |(Module.finrank ℝ E : ℝ) * h x + hx x x|))
        ?_ (hdiv_mom.const_mul _) (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · intro k
        exact ((((hχ_cd k).continuous.mul (contDiff_regKernel hε0 y).continuous).mul
          ((continuous_const.mul hh_cont_f).add
            (hh_cont.clm_apply continuous_id)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hχ_mem k x).1,
          abs_of_nonneg (regKernel_nonneg hε0 y x)]
        have hle1 : χ k x ≤ 1 := (hχ_mem k x).2
        have hle2 := regKernel_le hε0 hε1 hα0 hα2 y x
        calc χ k x * regKernel ε α y x * |(Module.finrank ℝ E : ℝ) * h x + hx x x|
            ≤ (1 * (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2))) *
                |(Module.finrank ℝ E : ℝ) * h x + hx x x| :=
              mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 (regKernel_nonneg hε0 y x)
                zero_le_one) (abs_nonneg _)
          _ = 2 * (1 + ‖y‖ ^ 2) *
                ((1 + ‖x‖ ^ 2) * |(Module.finrank ℝ E : ℝ) * h x + hx x x|) := by ring
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with k hk
        have hlt : ‖x‖ < (k + 1 : ℝ) := by
          have : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _; have : (⌈‖x‖⌉₊ : ℝ) < k := Nat.cast_lt.mpr hk
          linarith
        rw [(hχ1 k x hlt).eq_of_nhds, one_mul]
    have h_rhs_tend : Tendsto (fun k : ℕ ↦
          ∫ x : E, χ k x * regKernel ε α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x))
        atTop (𝓝 (-0 - α * ∫ x : E, (‖x - y‖ ^ 2 + ε) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x)) :=
      (h_lim1.neg.sub (h_lim2.const_mul α)).congr (fun k ↦ (h_div_eq k).symm)
    simpa only [neg_zero, zero_sub] using tendsto_nhds_unique h_lim3 h_rhs_tend
  have h_eps_lhs : Tendsto (fun k : ℕ ↦
        ∫ x : E, regKernel (1 / (k + 1 : ℝ)) α y x *
          ((Module.finrank ℝ E : ℝ) * h x + hx x x))
      atTop (𝓝 (∫ x : E, ‖x - y‖ ^ α * ((Module.finrank ℝ E : ℝ) * h x + hx x x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * (1 + ‖y‖ ^ 2) * ((1 + ‖x‖ ^ 2) * |(Module.finrank ℝ E : ℝ) * h x + hx x x|))
      ?_ (hdiv_mom.const_mul _) (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · intro k
      exact ((contDiff_regKernel (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)) y).continuous.mul
        ((continuous_const.mul hh_cont_f).add
          (hh_cont.clm_apply continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (regKernel_nonneg (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)) y x)]
      have hle1 : (1 / (k + 1 : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      calc regKernel (1 / (k + 1 : ℝ)) α y x * |(Module.finrank ℝ E : ℝ) * h x + hx x x|
          ≤ (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2)) *
              |(Module.finrank ℝ E : ℝ) * h x + hx x x| :=
            mul_le_mul_of_nonneg_right (regKernel_le (by positivity) hle1 hα0 hα2 y x)
              (abs_nonneg _)
        _ = 2 * (1 + ‖y‖ ^ 2) *
              ((1 + ‖x‖ ^ 2) * |(Module.finrank ℝ E : ℝ) * h x + hx x x|) := by ring
    · have hbase : Tendsto (fun k : ℕ ↦ ‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) atTop
          (𝓝 (‖x - y‖ ^ 2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hbase
      have hcr : Continuous (fun s : ℝ ↦ s ^ (α / 2)) :=
        continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith : 0 ≤ α / 2))
      have hrpow : Tendsto (fun k : ℕ ↦ (‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) ^ (α / 2)) atTop
          (𝓝 ((‖x - y‖ ^ 2) ^ (α / 2))) := hcr.continuousAt.tendsto.comp hbase
      have heq_p : (‖x - y‖ ^ 2) ^ (α / 2) = ‖x - y‖ ^ α := by
        rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          mul_div_cancel₀ _ two_ne_zero]
      rw [heq_p] at hrpow
      exact hrpow.mul_const _
  have h_eps_rhs : Tendsto (fun k : ℕ ↦
        -(α * ∫ x : E, (‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x))
      atTop (𝓝 (-(α * ∫ x : E, ‖x - y‖ ^ (α - 2) * ⟪x, x - y⟫_ℝ * h x))) := by
    refine ((tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖x - y‖ ^ (α - 1) * (‖x‖ * |h x|)) ?_ ?_ (fun k ↦ ae_of_all _ fun x ↦ ?_)
      ?_).const_mul α).neg
    · intro k
      exact ((((continuous_id.sub continuous_const).norm.pow 2 |>.add continuous_const).rpow_const
        (fun x ↦ Or.inl (by positivity : ‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ) ≠ 0))).mul
        (continuous_id.inner (continuous_id.sub continuous_const))).mul
        hh_cont_f |>.aestronglyMeasurable
    · simpa only [← mul_assoc] using (hdom_grad.div_const α).congr (ae_of_all _ fun x ↦ by
        field_simp [hα0.ne'])
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hpow_le := regKernel_inner_le (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)) hα2 x y
      calc (‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) ^ (α / 2 - 1) * |⟪x, x - y⟫_ℝ| * |h x|
          ≤ (‖x - y‖ ^ (α - 1) * ‖x‖) * |h x| := mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
        _ = ‖x - y‖ ^ (α - 1) * (‖x‖ * |h x|) := by ring
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton y)] with x (hxy : x ≠ y)
      have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
      have hbase : Tendsto (fun k : ℕ ↦ ‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) atTop
          (𝓝 (‖x - y‖ ^ 2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hbase
      have hcont : ContinuousAt (fun s : ℝ ↦ s ^ (α / 2 - 1)) (‖x - y‖ ^ 2) :=
        Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')
      have heq_p : (‖x - y‖ ^ 2) ^ (α / 2 - 1) = ‖x - y‖ ^ (α - 2) := by
        rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
        congr 1; ring
      have hr : Tendsto (fun k : ℕ ↦ (‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) ^ (α / 2 - 1)) atTop
          (𝓝 (‖x - y‖ ^ (α - 2))) := by
        simpa only [Function.comp_def, heq_p] using hcont.tendsto.comp hbase
      exact (hr.mul_const _).mul_const _
  have heq_k : ∀ k : ℕ,
      ∫ x : E, regKernel (1 / (k + 1 : ℝ)) α y x * ((Module.finrank ℝ E : ℝ) * h x + hx x x) =
        -(α * ∫ x : E, (‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) ^ (α / 2 - 1) * ⟪x, x - y⟫_ℝ * h x) :=
    fun k ↦ h_reg (1 / (k + 1 : ℝ)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))
  exact tendsto_nhds_unique (h_eps_lhs.congr heq_k) h_eps_rhs

/-- Slice integration by parts for the Laplacian against `‖x - y‖ ^ α` (`0 < α < 2`, `dim E ≥ 2`):
`∫ ‖x - y‖ ^ α Δh(x) dx = α (n - 2 + α) ∫ ‖x - y‖ ^ (-(2 - α)) h(x) dx`. -/
theorem laplacian_ibp_slice (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {h : E → ℝ} (hh_cd : ContDiff ℝ 2 h)
    (hh_bd : ∃ M : ℝ, ∀ x : E, |h x| ≤ M)
    (hh_int : Integrable h)
    (hΔ_mom : Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) * |Δ h x|))
    (y : E) :
    ∫ x : E, ‖x - y‖ ^ α * Δ h x =
      α * ((Module.finrank ℝ E : ℝ) - 2 + α) * ∫ x : E, ‖x - y‖ ^ (-(2 - α)) * h x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hn2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn_pos : -(Module.finrank ℝ E : ℝ) < -(2 - α) := by linarith
  have hdom_neg : Integrable (fun x : E ↦ ‖x - y‖ ^ (-(2 - α)) * |h x|) :=
    integrable_norm_sub_rpow_mul_single hn_pos (by linarith) hh_int hh_bd y
  have h_reg (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
      ∫ x : E, regKernel ε α y x * Δ h x = ∫ x : E, Δ (regKernel ε α y) x * h x := by
    obtain ⟨C, hC⟩ := TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
    let C' := max C 0
    have hcut (k : ℕ) : ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ x, ‖x‖ < (k + 1 : ℝ) → χ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
        (∀ x, 2 * (k + 1 : ℝ) < ‖x‖ → χ =ᶠ[𝓝 x] fun _ ↦ 0) ∧
        (∀ x, ‖fderiv ℝ χ x‖ ≤ C / (k + 1 : ℝ)) ∧
        (∀ x, ‖Δ χ x‖ ≤ C / (k + 1 : ℝ) ^ 2) ∧
        (∀ x, χ x ∈ Icc (0 : ℝ) 1) := hC (k + 1 : ℝ) (by positivity)
    choose χ hχ_cd hχ_supp hχ1 hχ0 hχ_fderiv hχ_Δ hχ_mem using hcut
    have h_green (k : ℕ) :
        ∫ x : E, χ k x * regKernel ε α y x * Δ h x =
          (∫ x : E, Δ (χ k) x * regKernel ε α y x * h x) +
          (∫ x : E, 2 * ⟪∇ (χ k) x, ∇ (regKernel ε α y) x⟫_ℝ * h x) +
          (∫ x : E, χ k x * Δ (regKernel ε α y) x * h x) := by
      let φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
        ⟨fun x ↦ χ k x * regKernel ε α y x,
          (hχ_cd k).mul (contDiff_regKernel hε0 y),
          (hχ_supp k).mul_right, subset_univ _⟩
      have hsec := (hh_cd.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
        (μ := volume) φ).symm
      change ∫ x : E, χ k x * regKernel ε α y x * Δ h x =
          ∫ x : E, Δ (fun z ↦ χ k z * regKernel ε α y z) x * h x at hsec
      have hleib (x : E) : Δ (fun z ↦ χ k z * regKernel ε α y z) x * h x =
          Δ (χ k) x * regKernel ε α y x * h x +
          2 * ⟪∇ (χ k) x, ∇ (regKernel ε α y) x⟫_ℝ * h x +
          χ k x * Δ (regKernel ε α y) x * h x := by
        have h1 : ContDiffAt ℝ 2 (χ k) x := ((hχ_cd k).of_le (by simp)).contDiffAt
        have h2 : ContDiffAt ℝ 2 (regKernel ε α y) x :=
          ((contDiff_regKernel hε0 y).of_le (by simp)).contDiffAt
        rw [h1.laplacian_fun_mul h2]; ring
      have hi1 : Integrable (fun x : E ↦ Δ (χ k) x * regKernel ε α y x * h x) := by
        refine (hh_int.norm.const_mul (10 * C' * (1 + ‖y‖ ^ 2))).mono' ?_
          (ae_of_all _ fun x ↦ ?_)
        · exact ((((hχ_cd k).of_le (by simp)).continuous_laplacian.mul
            (contDiff_regKernel hε0 y).continuous).mul hh_cd.continuous).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (regKernel_nonneg hε0 y x)]
          have hbd := cutoff_laplacian_mul_regKernel_le (by linarith : (1 : ℝ) ≤ (k + 1 : ℝ))
            hε0 hε1 hα0 hα2 (hχ1 k) (hχ0 k) (hχ_Δ k) y x
          exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      have hi2 : Integrable (fun x : E ↦
          2 * ⟪∇ (χ k) x, ∇ (regKernel ε α y) x⟫_ℝ * h x) := by
        refine (hh_int.norm.const_mul
          (2 * (3 * C' * (α * (ε ^ ((α - 1) / 2) + 1 + ‖y‖ + 1))))).mono' ?_
          (ae_of_all _ fun x ↦ ?_)
        · have hcg1 : Continuous (fun x : E ↦ ∇ (χ k) x) :=
            (InnerProductSpace.toDual ℝ E).symm.continuous.comp
              (((hχ_cd k).of_le (by simp)).continuous_fderiv one_ne_zero)
          have hcg2 : Continuous (fun x : E ↦ ∇ (regKernel ε α y) x) :=
            (InnerProductSpace.toDual ℝ E).symm.continuous.comp
              (((contDiff_regKernel hε0 y).of_le (by simp)).continuous_fderiv one_ne_zero)
          exact ((continuous_const.mul (hcg1.inner hcg2)).mul
            hh_cd.continuous).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
          have hbd := cutoff_grad_inner_regKernel_le (by linarith : (1 : ℝ) ≤ (k + 1 : ℝ))
            hε0 hε1 hα0 hα2 (hχ1 k) (hχ0 k) (hχ_fderiv k) y x
          exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      have hi3 : Integrable (fun x : E ↦ χ k x * Δ (regKernel ε α y) x * h x) := by
        refine (hdom_neg.const_mul (α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α))).mono' ?_ ?_
        · exact ((((hχ_cd k).continuous.mul
            ((contDiff_regKernel hε0 y).of_le (by simp)).continuous_laplacian).mul
            hh_cd.continuous)).aestronglyMeasurable
        · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton y)] with x (hxy : x ≠ y)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hχ_mem k x).1]
          have hle1 : χ k x ≤ 1 := (hχ_mem k x).2
          have hle2 := abs_laplacian_regKernel_le hn hε0 hα0 hα2 hxy
          calc χ k x * |Δ (regKernel ε α y) x| * |h x|
              ≤ (1 * (α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ (-(2 - α)))) *
                  |h x| :=
                mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 (abs_nonneg _) zero_le_one)
                  (abs_nonneg _)
            _ = α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α) *
                  (‖x - y‖ ^ (-(2 - α)) * |h x|) := by ring
      have hi12 : Integrable (fun x : E ↦
          Δ (χ k) x * regKernel ε α y x * h x +
            2 * ⟪∇ (χ k) x, ∇ (regKernel ε α y) x⟫_ℝ * h x) := hi1.add hi2
      have h_split : (fun x : E ↦ Δ (fun z ↦ χ k z * regKernel ε α y z) x * h x) =
          fun x : E ↦
            (Δ (χ k) x * regKernel ε α y x * h x +
              2 * ⟪∇ (χ k) x, ∇ (regKernel ε α y) x⟫_ℝ * h x) +
            χ k x * Δ (regKernel ε α y) x * h x := by
        ext x; exact hleib x
      rw [hsec, h_split, integral_add hi12 hi3, integral_add hi1 hi2]
    have h_lhs_lim : Tendsto (fun k : ℕ ↦ ∫ x : E, χ k x * regKernel ε α y x * Δ h x)
        atTop (𝓝 (∫ x : E, regKernel ε α y x * Δ h x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ 2 * (1 + ‖y‖ ^ 2) * ((1 + ‖x‖ ^ 2) * |Δ h x|)) ?_
        (hΔ_mom.const_mul _) (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · intro k
        exact (((hχ_cd k).continuous.mul (contDiff_regKernel hε0 y).continuous).mul
          (hh_cd.continuous_laplacian)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hχ_mem k x).1,
          abs_of_nonneg (regKernel_nonneg hε0 y x)]
        have hle1 : χ k x ≤ 1 := (hχ_mem k x).2
        have hle2 := regKernel_le hε0 hε1 hα0 hα2 y x
        calc χ k x * regKernel ε α y x * |Δ h x|
            ≤ (1 * (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2))) * |Δ h x| :=
              mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 (regKernel_nonneg hε0 y x)
                zero_le_one) (abs_nonneg _)
          _ = 2 * (1 + ‖y‖ ^ 2) * ((1 + ‖x‖ ^ 2) * |Δ h x|) := by ring
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with k hk
        have hlt : ‖x‖ < (k + 1 : ℝ) := by
          have : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _; have : (⌈‖x‖⌉₊ : ℝ) < k := Nat.cast_lt.mpr hk
          linarith
        rw [(hχ1 k x hlt).eq_of_nhds, one_mul]
    have h_t1 : Tendsto (fun k : ℕ ↦ ∫ x : E, Δ (χ k) x * regKernel ε α y x * h x)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := (integral_zero (G := ℝ) (μ := volume)).symm
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ 10 * C' * (1 + ‖y‖ ^ 2) * |h x|) ?_ (hh_int.norm.const_mul _)
        (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · intro k
        exact ((((hχ_cd k).of_le (by simp)).continuous_laplacian.mul
          (contDiff_regKernel hε0 y).continuous).mul hh_cd.continuous).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (regKernel_nonneg hε0 y x)]
        have hbd := cutoff_laplacian_mul_regKernel_le (by linarith : (1 : ℝ) ≤ (k + 1 : ℝ))
          hε0 hε1 hα0 hα2 (hχ1 k) (hχ0 k) (hχ_Δ k) y x
        exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with k hk
        have hlt : ‖x‖ < (k + 1 : ℝ) := by
          have : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _; have : (⌈‖x‖⌉₊ : ℝ) < k := Nat.cast_lt.mpr hk
          linarith
        have hΔ_eq : Δ (χ k) x = 0 := by
          have hfd : fderiv ℝ (χ k) =ᶠ[𝓝 x] fun _ ↦ (0 : E →L[ℝ] ℝ) :=
            ((hχ1 k x hlt).fderiv (𝕜 := ℝ)).mono fun z hz ↦ by
              dsimp only at hz ⊢; rw [hz, fderiv_const_apply]
          rw [TauCeti.laplacian_eq_traceL, hfd.fderiv_eq]; simp
        rw [hΔ_eq, zero_mul, zero_mul]
    have h_t2 : Tendsto (fun k : ℕ ↦
          ∫ x : E, 2 * ⟪∇ (χ k) x, ∇ (regKernel ε α y) x⟫_ℝ * h x)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := (integral_zero (G := ℝ) (μ := volume)).symm
      rw [h0]
      let K2 : ℝ := 2 * (3 * C' * (α * (ε ^ ((α - 1) / 2) + 1 + ‖y‖ + 1)))
      refine tendsto_integral_of_dominated_convergence (fun x ↦ K2 * |h x|) ?_
        (hh_int.norm.const_mul _) (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · intro k
        have hcg1 : Continuous (fun x : E ↦ ∇ (χ k) x) :=
          (InnerProductSpace.toDual ℝ E).symm.continuous.comp
            (((hχ_cd k).of_le (by simp)).continuous_fderiv one_ne_zero)
        have hcg2 : Continuous (fun x : E ↦ ∇ (regKernel ε α y) x) :=
          (InnerProductSpace.toDual ℝ E).symm.continuous.comp
            (((contDiff_regKernel hε0 y).of_le (by simp)).continuous_fderiv one_ne_zero)
        exact ((continuous_const.mul (hcg1.inner hcg2)).mul hh_cd.continuous).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
        have hbd := cutoff_grad_inner_regKernel_le (by linarith : (1 : ℝ) ≤ (k + 1 : ℝ))
          hε0 hε1 hα0 hα2 (hχ1 k) (hχ0 k) (hχ_fderiv k) y x
        exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with k hk
        have hlt : ‖x‖ < (k + 1 : ℝ) := by
          have : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _; have : (⌈‖x‖⌉₊ : ℝ) < k := Nat.cast_lt.mpr hk
          linarith
        have hzero : ∇ (χ k) x = 0 := by
          rw [TauCeti.gradient_eq_zero_iff, (hχ1 k x hlt).fderiv_eq]; simp
        rw [hzero, inner_zero_left, mul_zero, zero_mul]
    have h_t3 : Tendsto (fun k : ℕ ↦ ∫ x : E, χ k x * Δ (regKernel ε α y) x * h x)
        atTop (𝓝 (∫ x : E, Δ (regKernel ε α y) x * h x)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α) * (‖x - y‖ ^ (-(2 - α)) * |h x|))
        ?_ (hdom_neg.const_mul _) (fun k ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · intro k
        exact ((((hχ_cd k).continuous.mul
          ((contDiff_regKernel hε0 y).of_le (by simp)).continuous_laplacian).mul
          hh_cd.continuous)).aestronglyMeasurable
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton y)] with x (hxy : x ≠ y)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hχ_mem k x).1]
        have hle1 : χ k x ≤ 1 := (hχ_mem k x).2
        have hle2 := abs_laplacian_regKernel_le hn hε0 hα0 hα2 hxy
        calc χ k x * |Δ (regKernel ε α y) x| * |h x|
            ≤ (1 * (α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ (-(2 - α)))) *
                |h x| :=
              mul_le_mul_of_nonneg_right (mul_le_mul hle1 hle2 (abs_nonneg _) zero_le_one)
                (abs_nonneg _)
          _ = α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α) * (‖x - y‖ ^ (-(2 - α)) * |h x|) := by
              ring
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ⌈‖x‖⌉₊] with k hk
        have hlt : ‖x‖ < (k + 1 : ℝ) := by
          have : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _; have : (⌈‖x‖⌉₊ : ℝ) < k := Nat.cast_lt.mpr hk
          linarith
        rw [(hχ1 k x hlt).eq_of_nhds, one_mul]
    have h_rhs_lim : Tendsto (fun k : ℕ ↦
          (∫ x : E, Δ (χ k) x * regKernel ε α y x * h x) +
            (∫ x : E, 2 * ⟪∇ (χ k) x, ∇ (regKernel ε α y) x⟫_ℝ * h x) +
            (∫ x : E, χ k x * Δ (regKernel ε α y) x * h x))
        atTop (𝓝 (0 + 0 + ∫ x : E, Δ (regKernel ε α y) x * h x)) :=
      (h_t1.add h_t2).add h_t3
    have h_lhs_lim' := h_rhs_lim.congr (fun k ↦ (h_green k).symm)
    simpa only [zero_add] using tendsto_nhds_unique h_lhs_lim h_lhs_lim'
  have h_eps_lhs : Tendsto (fun k : ℕ ↦ ∫ x : E, regKernel (1 / (k + 1 : ℝ)) α y x * Δ h x)
      atTop (𝓝 (∫ x : E, ‖x - y‖ ^ α * Δ h x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * (1 + ‖y‖ ^ 2) * ((1 + ‖x‖ ^ 2) * |Δ h x|)) ?_ (hΔ_mom.const_mul _)
      (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · intro k
      exact ((contDiff_regKernel (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)) y).continuous.mul
        hh_cd.continuous_laplacian).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (regKernel_nonneg (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)) y x)]
      have hle1 : (1 / (k + 1 : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      calc regKernel (1 / (k + 1 : ℝ)) α y x * |Δ h x|
          ≤ (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2)) * |Δ h x| :=
            mul_le_mul_of_nonneg_right (regKernel_le (by positivity) hle1 hα0 hα2 y x)
              (abs_nonneg _)
        _ = 2 * (1 + ‖y‖ ^ 2) * ((1 + ‖x‖ ^ 2) * |Δ h x|) := by ring
    · have hbase : Tendsto (fun k : ℕ ↦ ‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) atTop
          (𝓝 (‖x - y‖ ^ 2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hbase
      have hcr : Continuous (fun s : ℝ ↦ s ^ (α / 2)) :=
        continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith : 0 ≤ α / 2))
      have hrpow : Tendsto (fun k : ℕ ↦ (‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) ^ (α / 2)) atTop
          (𝓝 ((‖x - y‖ ^ 2) ^ (α / 2))) := hcr.continuousAt.tendsto.comp hbase
      have heq_p : (‖x - y‖ ^ 2) ^ (α / 2) = ‖x - y‖ ^ α := by
        rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          mul_div_cancel₀ _ two_ne_zero]
      rw [heq_p] at hrpow
      exact hrpow.mul_const _
  have h_eps_rhs : Tendsto (fun k : ℕ ↦ ∫ x : E, Δ (regKernel (1 / (k + 1 : ℝ)) α y) x * h x)
      atTop (𝓝 (α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
        ∫ x : E, ‖x - y‖ ^ (-(2 - α)) * h x)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α) * (‖x - y‖ ^ (-(2 - α)) * |h x|))
      ?_ (hdom_neg.const_mul _) (fun k ↦ ?_) ?_
    · intro k
      exact (((contDiff_regKernel (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)) y).of_le
        (by simp)).continuous_laplacian.mul hh_cd.continuous).aestronglyMeasurable
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton y)] with x (hxy : x ≠ y)
      rw [Real.norm_eq_abs, abs_mul]
      calc |Δ (regKernel (1 / (k + 1 : ℝ)) α y) x| * |h x|
          ≤ (α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ (-(2 - α))) * |h x| :=
            mul_le_mul_of_nonneg_right
              (abs_laplacian_regKernel_le hn (by positivity) hα0 hα2 hxy) (abs_nonneg _)
        _ = α * (2 * (Module.finrank ℝ E : ℝ) - 2 + α) * (‖x - y‖ ^ (-(2 - α)) * |h x|) := by
            ring
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton y)] with x (hxy : x ≠ y)
      have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
      have hbase : Tendsto (fun k : ℕ ↦ ‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) atTop
          (𝓝 (‖x - y‖ ^ 2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at hbase
      have ht1 : Tendsto (fun k : ℕ ↦ (‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) ^ (α / 2 - 2)) atTop
          (𝓝 ((‖x - y‖ ^ 2) ^ (α / 2 - 2))) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).tendsto.comp hbase
      have ht2 : Tendsto (fun k : ℕ ↦ ((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ 2 +
            (Module.finrank ℝ E : ℝ) * (1 / (k + 1 : ℝ))) atTop
          (𝓝 (((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ 2 + 0)) := by
        simpa only [mul_zero] using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Module.finrank ℝ E : ℝ))
      rw [add_zero] at ht2
      have hlim_Δ : Tendsto (fun k : ℕ ↦ Δ (regKernel (1 / (k + 1 : ℝ)) α y) x) atTop
          (𝓝 (α * ((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ (-(2 - α)))) := by
        have h_rw : (fun k : ℕ ↦ Δ (regKernel (1 / (k + 1 : ℝ)) α y) x) =
            fun k : ℕ ↦ α * (‖x - y‖ ^ 2 + 1 / (k + 1 : ℝ)) ^ (α / 2 - 2) *
              (((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ 2 +
                (Module.finrank ℝ E : ℝ) * (1 / (k + 1 : ℝ))) := by
          ext k; exact laplacian_regKernel (by positivity) y x
        rw [h_rw]
        have heq_p : α * (‖x - y‖ ^ 2) ^ (α / 2 - 2) *
              (((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ 2) =
            α * ((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ (-(2 - α)) := by
          have hr1 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
          have hp2 : (‖x - y‖ ^ 2) ^ (α / 2 - 2) * ‖x - y‖ ^ 2 = ‖x - y‖ ^ (-(2 - α)) := by
            rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hr1.le, Nat.cast_ofNat,
              ← Real.rpow_add hr1]
            congr 1; ring
          calc α * (‖x - y‖ ^ 2) ^ (α / 2 - 2) *
                (((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ 2)
              = α * ((Module.finrank ℝ E : ℝ) - 2 + α) *
                  ((‖x - y‖ ^ 2) ^ (α / 2 - 2) * ‖x - y‖ ^ 2) := by ring
            _ = α * ((Module.finrank ℝ E : ℝ) - 2 + α) * ‖x - y‖ ^ (-(2 - α)) := by rw [hp2]
        rw [← heq_p]
        exact (ht1.const_mul α).mul ht2
      simpa only [mul_assoc] using hlim_Δ.mul_const (h x)
  have heq_k : ∀ k : ℕ,
      ∫ x : E, regKernel (1 / (k + 1 : ℝ)) α y x * Δ h x =
        ∫ x : E, Δ (regKernel (1 / (k + 1 : ℝ)) α y) x * h x :=
    fun k ↦ h_reg (1 / (k + 1 : ℝ)) (by positivity)
      (div_le_one_of_le₀ (by linarith) (by positivity))
  exact tendsto_nhds_unique (h_eps_lhs.congr heq_k) h_eps_rhs

end KernelAndIBP

end

end Papers.arxiv_2510_09123
