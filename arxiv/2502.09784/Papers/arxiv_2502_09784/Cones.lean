module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.AcuteAngles
public import Papers.arxiv_2502_09784.ParamJordanCurves
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Planar Cones and Section 4 Geometric Lemmas (`arXiv:2502.09784v1`)

Closed cones bounded by uniquely intersecting planar lines (`\label{nov04l1}`), symmetric
axis-angle cones with half-cone convexity, side-line uniqueness, and normal-axis distance
formulas, and the Section 4 lemmas (`\label{feb01l1}`, `\label{may23l2}`, `\label{feb12l1}`)
from Douglas S. Bridges, *On the Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`),
proved under standard Lean axioms on canonical `Mathlib` carriers.

## Source correspondence

- `main.tex` (Section 4, lines 1748–1939):
  `\label{feb01l1}` (`IsParamJordanCurve.exists_mem_Ioo_norm_sub_le_imp_mem_Icc`),
  `\label{may23l2}` (`IsDiffPath.exists_mem_Ioo_acuteAngle_deriv_lt` and variants),
  `\label{feb12l1}` (`acuteAngleWithLine_sub_le_of_infDist_segment_le`),
  `\label{nov04l1}` (`closedConePos`, `closedConeNeg`,
  `exists_closedCones_of_intersectsUniquelyAt`), and symmetric axis-angle cones (`axisCone`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Metric Set Topology
open scoped ComplexConjugate

private lemma im_mul_star_self (v : ℂ) : (v * star v).im = 0 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]

private lemma im_mul_star_swap (v₁ v₂ : ℂ) : (v₂ * star v₁).im = -(v₁ * star v₂).im := by
  have h : star (v₁ * star v₂) = v₂ * star v₁ := by simp [mul_comm]
  rw [← h, Complex.star_def, Complex.conj_im]

private lemma im_mul_star_neg_ne_zero {v₁ v₂ : ℂ} (him : (v₁ * star v₂).im ≠ 0) :
    (v₁ * star (-v₂)).im ≠ 0 := by
  rw [star_neg, mul_neg, Complex.neg_im, neg_ne_zero]; exact him

private lemma sin_cos_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < Real.sin θ ∧ 0 < Real.cos θ :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩⟩

/-! ### 1. Cones bounded by uniquely intersecting lines (`\label{nov04l1}`) -/

/-- Closed cone $\{z \in \mathbb{C} : 0 \le \mathrm{Im}((z - \zeta_0)\overline{v_1}) \cdot
\mathrm{Im}((z - \zeta_0)\overline{v_2})\}$. -/
def closedConePos (ζ₀ v₁ v₂ : ℂ) : Set ℂ :=
  {z : ℂ | 0 ≤ ((z - ζ₀) * star v₁).im * ((z - ζ₀) * star v₂).im}

/-- Complementary closed cone $\{z \in \mathbb{C} : \mathrm{Im}((z - \zeta_0)\overline{v_1})
\cdot \mathrm{Im}((z - \zeta_0)\overline{v_2}) \le 0\}$. -/
def closedConeNeg (ζ₀ v₁ v₂ : ℂ) : Set ℂ :=
  {z : ℂ | ((z - ζ₀) * star v₁).im * ((z - ζ₀) * star v₂).im ≤ 0}

/-- Definitional equation for `closedConePos`. -/
theorem closedConePos_def (ζ₀ v₁ v₂ : ℂ) :
    closedConePos ζ₀ v₁ v₂ =
      {z : ℂ | 0 ≤ ((z - ζ₀) * star v₁).im * ((z - ζ₀) * star v₂).im} := by rfl

/-- Definitional equation for `closedConeNeg`. -/
theorem closedConeNeg_def (ζ₀ v₁ v₂ : ℂ) :
    closedConeNeg ζ₀ v₁ v₂ =
      {z : ℂ | ((z - ζ₀) * star v₁).im * ((z - ζ₀) * star v₂).im ≤ 0} := by rfl

/-- Membership characterization for `closedConePos`. -/
@[simp, grind =]
theorem mem_closedConePos_iff {ζ₀ v₁ v₂ z : ℂ} :
    z ∈ closedConePos ζ₀ v₁ v₂ ↔
      0 ≤ ((z - ζ₀) * star v₁).im * ((z - ζ₀) * star v₂).im := Iff.rfl

/-- Membership characterization for `closedConeNeg`. -/
@[simp, grind =]
theorem mem_closedConeNeg_iff {ζ₀ v₁ v₂ z : ℂ} :
    z ∈ closedConeNeg ζ₀ v₁ v₂ ↔
      ((z - ζ₀) * star v₁).im * ((z - ζ₀) * star v₂).im ≤ 0 := Iff.rfl

/-- Negating the second direction swaps `closedConePos` and `closedConeNeg`. -/
theorem closedConeNeg_eq_closedConePos_neg (ζ₀ v₁ v₂ : ℂ) :
    closedConeNeg ζ₀ v₁ v₂ = closedConePos ζ₀ v₁ (-v₂) := by
  ext z; rw [mem_closedConeNeg_iff, mem_closedConePos_iff, star_neg, mul_neg, Complex.neg_im,
    mul_neg, neg_nonneg]

/-- `closedConePos ζ₀ v₁ v₂` is closed in $\mathbb{C}$. -/
theorem isClosed_closedConePos (ζ₀ v₁ v₂ : ℂ) : IsClosed (closedConePos ζ₀ v₁ v₂) :=
  isClosed_le continuous_const
    ((Complex.continuous_im.comp ((continuous_id.sub continuous_const).mul continuous_const)).mul
      (Complex.continuous_im.comp ((continuous_id.sub continuous_const).mul continuous_const)))

/-- `closedConeNeg ζ₀ v₁ v₂` is closed in $\mathbb{C}$. -/
theorem isClosed_closedConeNeg (ζ₀ v₁ v₂ : ℂ) : IsClosed (closedConeNeg ζ₀ v₁ v₂) := by
  rw [closedConeNeg_eq_closedConePos_neg]; exact isClosed_closedConePos ζ₀ v₁ (-v₂)

/-- Every `closedConePos ζ₀ v₁ v₂` is located in $\mathbb{C}$. -/
theorem isLocated_closedConePos (ζ₀ v₁ v₂ : ℂ) : IsLocated (closedConePos ζ₀ v₁ v₂) :=
  IsLocated.of_nonempty ⟨ζ₀, by simp⟩

/-- Every `closedConeNeg ζ₀ v₁ v₂` is located in $\mathbb{C}$. -/
theorem isLocated_closedConeNeg (ζ₀ v₁ v₂ : ℂ) : IsLocated (closedConeNeg ζ₀ v₁ v₂) :=
  IsLocated.of_nonempty ⟨ζ₀, by simp⟩

private def coneHomeomorph (ζ₀ v₁ v₂ : ℂ) (him : (v₁ * star v₂).im ≠ 0) : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (((z - ζ₀) * star v₁).im, ((z - ζ₀) * star v₂).im)
  invFun p := ζ₀ + (p.2 / (v₁ * star v₂).im) • v₁ - (p.1 / (v₁ * star v₂).im) • v₂
  left_inv z := by
    have hd : ((v₁ * star v₂).im : ℂ) ≠ 0 := by exact_mod_cast him
    apply mul_left_cancel₀ hd
    have hmul (r : ℝ) (v : ℂ) :
        ((v₁ * star v₂).im : ℂ) * ((r / (v₁ * star v₂).im) • v) = (r : ℂ) * v := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ him]
    rw [mul_sub, mul_add, hmul, hmul]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im] <;> ring
  right_inv p := by
    have hsub : ζ₀ + (p.2 / (v₁ * star v₂).im) • v₁ - (p.1 / (v₁ * star v₂).im) • v₂ - ζ₀ =
        (p.2 / (v₁ * star v₂).im) • v₁ - (p.1 / (v₁ * star v₂).im) • v₂ := by abel
    ext <;> dsimp only <;> rw [hsub, sub_mul, smul_mul_assoc, smul_mul_assoc, Complex.sub_im,
      Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    · rw [im_mul_star_self, im_mul_star_swap v₁ v₂, mul_zero, zero_sub, mul_neg, neg_neg,
        div_mul_cancel₀ _ him]
    · rw [im_mul_star_self, mul_zero, sub_zero, div_mul_cancel₀ _ him]
  continuous_toFun :=
    (Complex.continuous_im.comp ((continuous_id.sub continuous_const).mul continuous_const)).prodMk
      (Complex.continuous_im.comp ((continuous_id.sub continuous_const).mul continuous_const))
  continuous_invFun := by fun_prop

private lemma interior_quadrantPos :
    interior {p : ℝ × ℝ | 0 ≤ p.1 * p.2} = {p : ℝ × ℝ | 0 < p.1 * p.2} := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (interior_maximal (fun p (h : 0 < p.1 * p.2) ↦ show 0 ≤ p.1 * p.2 from h.le)
      (isOpen_lt continuous_const (continuous_fst.mul continuous_snd)))
  have hle : 0 ≤ p.1 * p.2 := interior_subset hp
  rcases hle.eq_or_lt with h0 | hpos
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hmem (u v : ℝ) (hu : |u| < ε) (hv : |v| < ε) : 0 ≤ (p.1 + u) * (p.2 + v) := by
      have h : (p.1 + u, p.2 + v) ∈ {q : ℝ × ℝ | 0 ≤ q.1 * q.2} := interior_subset (hball <| by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by simpa using hu, by simpa using hv⟩)
      exact h
    have hh : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
    have hnh : |-(ε / 2)| < ε := by rw [abs_neg]; exact hh
    have hz : |(0 : ℝ)| < ε := by simpa using hε
    rcases mul_eq_zero.mp h0.symm with hp1 | hp2
    · rcases le_or_gt 0 p.2 with h | h
      · have := hmem (-(ε / 2)) (ε / 2) hnh hh; rw [hp1] at this; nlinarith
      · have := hmem (ε / 2) 0 hh hz; rw [hp1] at this; nlinarith
    · rcases le_or_gt 0 p.1 with h | h
      · have := hmem (ε / 2) (-(ε / 2)) hh hnh; rw [hp2] at this; nlinarith
      · have := hmem 0 (ε / 2) hz hh; rw [hp2] at this; nlinarith
  · exact hpos

private lemma closure_quadrantPos_open :
    closure {p : ℝ × ℝ | 0 < p.1 * p.2} = {p : ℝ × ℝ | 0 ≤ p.1 * p.2} := by
  refine Subset.antisymm
    (closure_minimal (fun p (h : 0 < p.1 * p.2) ↦ show 0 ≤ p.1 * p.2 from h.le)
      (isClosed_le continuous_const (continuous_fst.mul continuous_snd)))
    fun p (hp : 0 ≤ p.1 * p.2) ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hh : 0 < ε / 2 := half_pos hε
  have hdist (s : ℝ) (hs : |s| = ε / 2) : dist p (p.1 + s, p.2 + s) < ε := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨by rw [sub_add_cancel_left, abs_neg, hs]; linarith,
      by rw [sub_add_cancel_left, abs_neg, hs]; linarith⟩
  rcases le_or_gt 0 (p.1 + p.2) with h | h
  · exact ⟨(p.1 + ε / 2, p.2 + ε / 2), by change 0 < _; nlinarith, hdist _ (abs_of_pos hh)⟩
  · exact ⟨(p.1 + -(ε / 2), p.2 + -(ε / 2)), by change 0 < _; nlinarith,
      hdist _ (by rw [abs_neg, abs_of_pos hh])⟩

/-- Interior characterization of `closedConePos` for non-collinear directions. -/
theorem mem_interior_closedConePos_iff {ζ₀ v₁ v₂ z : ℂ} (him : (v₁ * star v₂).im ≠ 0) :
    z ∈ interior (closedConePos ζ₀ v₁ v₂) ↔
      0 < ((z - ζ₀) * star v₁).im * ((z - ζ₀) * star v₂).im := by
  let e := coneHomeomorph ζ₀ v₁ v₂ him
  have hpre : closedConePos ζ₀ v₁ v₂ = e ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 * p.2} := rfl
  rw [hpre, ← e.preimage_interior, interior_quadrantPos]; rfl

/-- Interior characterization of `closedConeNeg` for non-collinear directions. -/
theorem mem_interior_closedConeNeg_iff {ζ₀ v₁ v₂ z : ℂ} (him : (v₁ * star v₂).im ≠ 0) :
    z ∈ interior (closedConeNeg ζ₀ v₁ v₂) ↔
      ((z - ζ₀) * star v₁).im * ((z - ζ₀) * star v₂).im < 0 := by
  rw [closedConeNeg_eq_closedConePos_neg,
    mem_interior_closedConePos_iff (im_mul_star_neg_ne_zero him),
    star_neg, mul_neg, Complex.neg_im, mul_neg, neg_pos]

/-- `interior (closedConePos ζ₀ v₁ v₂) = closedConePos ζ₀ v₁ v₂ \ (L₁ ∪ L₂)`. -/
theorem interior_closedConePos_eq_diff {ζ₀ v₁ v₂ : ℂ} (him : (v₁ * star v₂).im ≠ 0) :
    interior (closedConePos ζ₀ v₁ v₂) =
      closedConePos ζ₀ v₁ v₂ \ (lineThrough ζ₀ v₁ ∪ lineThrough ζ₀ v₂) := by
  have hv₁ : v₁ ≠ 0 := by rintro rfl; simp at him
  have hv₂ : v₂ ≠ 0 := by rintro rfl; simp at him
  ext z
  rw [mem_interior_closedConePos_iff him, mem_sdiff, mem_closedConePos_iff, mem_union,
    mem_lineThrough_iff_im_mul_star_eq_zero hv₁, mem_lineThrough_iff_im_mul_star_eq_zero hv₂]
  refine ⟨fun hpos ↦ ⟨hpos.le, fun hor ↦ ?_⟩,
    fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle fun h0 ↦ hne (mul_eq_zero.mp h0.symm)⟩
  rcases hor with h | h <;> rw [h] at hpos <;> simp at hpos

/-- `interior (closedConeNeg ζ₀ v₁ v₂) = closedConeNeg ζ₀ v₁ v₂ \ (L₁ ∪ L₂)`. -/
theorem interior_closedConeNeg_eq_diff {ζ₀ v₁ v₂ : ℂ} (him : (v₁ * star v₂).im ≠ 0) :
    interior (closedConeNeg ζ₀ v₁ v₂) =
      closedConeNeg ζ₀ v₁ v₂ \ (lineThrough ζ₀ v₁ ∪ lineThrough ζ₀ v₂) := by
  rw [closedConeNeg_eq_closedConePos_neg,
    interior_closedConePos_eq_diff (im_mul_star_neg_ne_zero him), lineThrough_neg]

/-- Union of the two open cones equals `metricCompl (lineThrough ζ₀ v₁ ∪ lineThrough ζ₀ v₂)`. -/
theorem interior_closedConePos_union_interior_closedConeNeg {ζ₀ v₁ v₂ : ℂ}
    (him : (v₁ * star v₂).im ≠ 0) :
    interior (closedConePos ζ₀ v₁ v₂) ∪ interior (closedConeNeg ζ₀ v₁ v₂) =
      metricCompl (lineThrough ζ₀ v₁ ∪ lineThrough ζ₀ v₂) := by
  have hv₁ : v₁ ≠ 0 := by rintro rfl; simp at him
  have hv₂ : v₂ ≠ 0 := by rintro rfl; simp at him
  rw [metricCompl_eq_compl_closure,
    ((isClosed_lineThrough hv₁).union (isClosed_lineThrough hv₂)).closure_eq]
  ext z
  rw [mem_union, mem_interior_closedConePos_iff him, mem_interior_closedConeNeg_iff him,
    mem_compl_iff, mem_union, mem_lineThrough_iff_im_mul_star_eq_zero hv₁,
    mem_lineThrough_iff_im_mul_star_eq_zero hv₂, ← mul_eq_zero, ← ne_eq, ne_iff_lt_or_gt, or_comm]

/-- `interior (closedConePos ζ₀ v₁ v₂)` is dense in `closedConePos ζ₀ v₁ v₂`. -/
theorem closure_interior_closedConePos {ζ₀ v₁ v₂ : ℂ} (him : (v₁ * star v₂).im ≠ 0) :
    closure (interior (closedConePos ζ₀ v₁ v₂)) = closedConePos ζ₀ v₁ v₂ := by
  let e := coneHomeomorph ζ₀ v₁ v₂ him
  have hpre : interior (closedConePos ζ₀ v₁ v₂) = e ⁻¹' {p : ℝ × ℝ | 0 < p.1 * p.2} := by
    ext z; exact mem_interior_closedConePos_iff him
  rw [hpre, ← e.preimage_closure, closure_quadrantPos_open]; rfl

/-- `interior (closedConeNeg ζ₀ v₁ v₂)` is dense in `closedConeNeg ζ₀ v₁ v₂`. -/
theorem closure_interior_closedConeNeg {ζ₀ v₁ v₂ : ℂ} (him : (v₁ * star v₂).im ≠ 0) :
    closure (interior (closedConeNeg ζ₀ v₁ v₂)) = closedConeNeg ζ₀ v₁ v₂ := by
  rw [closedConeNeg_eq_closedConePos_neg,
    closure_interior_closedConePos (im_mul_star_neg_ne_zero him)]

/-- `interior (closedConePos ζ₀ v₁ v₂) = metricCompl (closedConeNeg ζ₀ v₁ v₂)`. -/
theorem interior_closedConePos_eq_metricCompl_closedConeNeg {ζ₀ v₁ v₂ : ℂ}
    (him : (v₁ * star v₂).im ≠ 0) :
    interior (closedConePos ζ₀ v₁ v₂) = metricCompl (closedConeNeg ζ₀ v₁ v₂) := by
  rw [metricCompl_eq_compl_closure, (isClosed_closedConeNeg ζ₀ v₁ v₂).closure_eq]
  ext z; rw [mem_interior_closedConePos_iff him, mem_compl_iff, mem_closedConeNeg_iff, not_le]

/-- `interior (closedConeNeg ζ₀ v₁ v₂) = metricCompl (closedConePos ζ₀ v₁ v₂)`. -/
theorem interior_closedConeNeg_eq_metricCompl_closedConePos {ζ₀ v₁ v₂ : ℂ}
    (him : (v₁ * star v₂).im ≠ 0) :
    interior (closedConeNeg ζ₀ v₁ v₂) = metricCompl (closedConePos ζ₀ v₁ v₂) := by
  rw [metricCompl_eq_compl_closure, (isClosed_closedConePos ζ₀ v₁ v₂).closure_eq]
  ext z; rw [mem_interior_closedConeNeg_iff him, mem_compl_iff, mem_closedConePos_iff, not_le]

/-- `interior (closedConePos ζ₀ v₁ v₂) = metricCompl (metricCompl (closedConePos ζ₀ v₁ v₂))`. -/
theorem interior_closedConePos_eq_metricCompl_metricCompl {ζ₀ v₁ v₂ : ℂ}
    (him : (v₁ * star v₂).im ≠ 0) :
    interior (closedConePos ζ₀ v₁ v₂) = metricCompl (metricCompl (closedConePos ζ₀ v₁ v₂)) := by
  rw [← interior_closedConeNeg_eq_metricCompl_closedConePos him, ← metricCompl_closure,
    closure_interior_closedConeNeg him, interior_closedConePos_eq_metricCompl_closedConeNeg him]

/-- `interior (closedConeNeg ζ₀ v₁ v₂) = metricCompl (metricCompl (closedConeNeg ζ₀ v₁ v₂))`. -/
theorem interior_closedConeNeg_eq_metricCompl_metricCompl {ζ₀ v₁ v₂ : ℂ}
    (him : (v₁ * star v₂).im ≠ 0) :
    interior (closedConeNeg ζ₀ v₁ v₂) = metricCompl (metricCompl (closedConeNeg ζ₀ v₁ v₂)) := by
  rw [← interior_closedConePos_eq_metricCompl_closedConeNeg him, ← metricCompl_closure,
    closure_interior_closedConePos him, interior_closedConeNeg_eq_metricCompl_closedConePos him]

/-- **Lemma `\label{nov04l1}`**: uniquely intersecting planar lines $L_1, L_2$ bound two closed
located cones $C_0, C_1$ satisfying $C_k^\circ = C_k \setminus (L_1 \cup L_2)$,
$C_0^\circ \cup C_1^\circ = -(L_1 \cup L_2)$, and $C_k^\circ = -C_{1-k} = -(-C_k)$. -/
theorem exists_closedCones_of_intersectsUniquelyAt {L₁ L₂ : Set ℂ} {ζ₀ : ℂ}
    (h₁ : IsLine L₁) (h₂ : IsLine L₂) (h_int : IntersectsUniquelyAt L₁ L₂ ζ₀) :
    ∃ C₀ C₁ : Set ℂ,
      IsClosed C₀ ∧ IsClosed C₁ ∧ IsLocated C₀ ∧ IsLocated C₁ ∧
      interior C₀ = C₀ \ (L₁ ∪ L₂) ∧ interior C₁ = C₁ \ (L₁ ∪ L₂) ∧
      interior C₀ ∪ interior C₁ = metricCompl (L₁ ∪ L₂) ∧
      interior C₀ = metricCompl C₁ ∧ interior C₁ = metricCompl C₀ ∧
      interior C₀ = metricCompl (metricCompl C₀) ∧
      interior C₁ = metricCompl (metricCompl C₁) := by
  have hmem := (intersectsUniquelyAt_iff.mp h_int).1
  obtain ⟨v₁, hv₁, hL₁⟩ := h₁.exists_mem_eq_lineThrough hmem.1
  obtain ⟨v₂, hv₂, hL₂⟩ := h₂.exists_mem_eq_lineThrough hmem.2
  have him : (v₁ * star v₂).im ≠ 0 :=
    (intersectsUniquelyAt_lineThrough_iff hv₁ hv₂).mp (by rwa [← hL₁, ← hL₂])
  exact ⟨closedConePos ζ₀ v₁ v₂, closedConeNeg ζ₀ v₁ v₂, isClosed_closedConePos _ _ _,
    isClosed_closedConeNeg _ _ _, isLocated_closedConePos _ _ _, isLocated_closedConeNeg _ _ _,
    hL₁ ▸ hL₂ ▸ interior_closedConePos_eq_diff him, hL₁ ▸ hL₂ ▸ interior_closedConeNeg_eq_diff him,
    hL₁ ▸ hL₂ ▸ interior_closedConePos_union_interior_closedConeNeg him,
    interior_closedConePos_eq_metricCompl_closedConeNeg him,
    interior_closedConeNeg_eq_metricCompl_closedConePos him,
    interior_closedConePos_eq_metricCompl_metricCompl him,
    interior_closedConeNeg_eq_metricCompl_metricCompl him⟩

/-! ### 2. Symmetric axis-angle cones -/

/-- Closed symmetric cone with vertex $\zeta_0$, sides making angle $\theta$ with direction $u$,
and axis along the normal direction $i u$. -/
def axisCone (ζ₀ u : ℂ) (θ : ℝ) : Set ℂ :=
  closedConePos ζ₀ (u * Complex.exp (θ * Complex.I)) (u * Complex.exp (-θ * Complex.I))

/-- Definitional equation for `axisCone`. -/
theorem axisCone_def (ζ₀ u : ℂ) (θ : ℝ) :
    axisCone ζ₀ u θ =
      closedConePos ζ₀ (u * Complex.exp (θ * Complex.I)) (u * Complex.exp (-θ * Complex.I)) := by
  rfl

/-- `axisCone ζ₀ u θ` is closed in $\mathbb{C}$. -/
theorem isClosed_axisCone (ζ₀ u : ℂ) (θ : ℝ) : IsClosed (axisCone ζ₀ u θ) :=
  isClosed_closedConePos _ _ _

/-- `axisCone ζ₀ u θ` is located in $\mathbb{C}$. -/
theorem isLocated_axisCone (ζ₀ u : ℂ) (θ : ℝ) : IsLocated (axisCone ζ₀ u θ) :=
  isLocated_closedConePos _ _ _

private lemma axisCone_im_left (ζ₀ u z : ℂ) (θ : ℝ) :
    ((z - ζ₀) * star (u * Complex.exp (θ * Complex.I))).im =
      ((z - ζ₀) * star u).im * Real.cos θ - ((z - ζ₀) * star u).re * Real.sin θ := by
  have hexp : star (Complex.exp ((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.star_def, map_add, map_mul, Complex.conj_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal, Complex.conj_ofReal]; ring
  rw [star_mul', ← mul_assoc, hexp]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma axisCone_prod_im (ζ₀ u z : ℂ) (θ : ℝ) :
    ((z - ζ₀) * star (u * Complex.exp (θ * Complex.I))).im *
        ((z - ζ₀) * star (u * Complex.exp (-θ * Complex.I))).im =
      (((z - ζ₀) * star u).im * Real.cos θ) ^ 2 -
        (((z - ζ₀) * star u).re * Real.sin θ) ^ 2 := by
  have hr : ((z - ζ₀) * star (u * Complex.exp (-θ * Complex.I))).im =
      ((z - ζ₀) * star u).im * Real.cos θ + ((z - ζ₀) * star u).re * Real.sin θ := by
    rw [← Complex.ofReal_neg, axisCone_im_left, Real.cos_neg, Real.sin_neg]; ring
  rw [axisCone_im_left, hr]; ring

private lemma axisCone_sides_im_ne_zero {u : ℂ} {θ : ℝ} (hu : u ≠ 0)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    ((u * Complex.exp (θ * Complex.I)) * star (u * Complex.exp (-θ * Complex.I))).im ≠ 0 := by
  obtain ⟨hsin, hcos⟩ := sin_cos_pos hθ
  have hr : ((u * Complex.exp (θ * Complex.I)) * star (u * Complex.exp (-θ * Complex.I))).im =
      ((u * Complex.exp (θ * Complex.I)) * star u).im * Real.cos θ +
        ((u * Complex.exp (θ * Complex.I)) * star u).re * Real.sin θ := by
    have h := axisCone_im_left 0 u (u * Complex.exp (θ * Complex.I)) (-θ)
    rw [sub_zero, Complex.ofReal_neg, Real.cos_neg, Real.sin_neg] at h; linarith
  have hmul : (u * Complex.exp ((θ : ℂ) * Complex.I)) * star u =
      ((‖u‖ ^ 2 : ℝ) : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    have hu_sq : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) * hu_sq
  rw [hr, hmul, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
  have hri : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I).re = Real.cos θ ∧
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I).im = Real.sin θ := by
    constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [hri.1, hri.2]
  exact ne_of_gt (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hu), mul_pos hsin hcos])

/-- Coordinate characterization of `axisCone ζ₀ u θ` for $\theta \in (0, \pi/2)$. -/
theorem mem_axisCone_iff {ζ₀ u z : ℂ} {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    z ∈ axisCone ζ₀ u θ ↔
      |((z - ζ₀) * star u).re| * Real.sin θ ≤ |((z - ζ₀) * star u).im| * Real.cos θ := by
  obtain ⟨hsin, hcos⟩ := sin_cos_pos hθ
  rw [axisCone_def, mem_closedConePos_iff, axisCone_prod_im, sub_nonneg, sq_le_sq,
    abs_mul, abs_mul, abs_of_pos hsin, abs_of_pos hcos]

/-- Coordinate characterization of `interior (axisCone ζ₀ u θ)` for $u \ne 0$,
$\theta \in (0, \pi/2)$. -/
theorem mem_interior_axisCone_iff {ζ₀ u z : ℂ} {θ : ℝ} (hu : u ≠ 0)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    z ∈ interior (axisCone ζ₀ u θ) ↔
      |((z - ζ₀) * star u).re| * Real.sin θ < |((z - ζ₀) * star u).im| * Real.cos θ := by
  obtain ⟨hsin, hcos⟩ := sin_cos_pos hθ
  rw [axisCone_def, mem_interior_closedConePos_iff (axisCone_sides_im_ne_zero hu hθ),
    axisCone_prod_im, sub_pos, sq_lt_sq, abs_mul, abs_mul, abs_of_pos hsin, abs_of_pos hcos]

/-- Coordinate characterization of `metricCompl (axisCone ζ₀ u θ)` for $\theta \in (0, \pi/2)$. -/
theorem mem_metricCompl_axisCone_iff {ζ₀ u z : ℂ} {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    z ∈ metricCompl (axisCone ζ₀ u θ) ↔
      |((z - ζ₀) * star u).im| * Real.cos θ < |((z - ζ₀) * star u).re| * Real.sin θ := by
  rw [metricCompl_eq_compl_closure, (isClosed_axisCone ζ₀ u θ).closure_eq, mem_compl_iff,
    mem_axisCone_iff hθ, not_le]

/-- For $u \ne 0$ and $\theta \in (0, \pi/2)$, `metricCompl (axisCone ζ₀ u θ)` is located. -/
theorem isLocated_metricCompl_axisCone {ζ₀ u : ℂ} {θ : ℝ} (hu : u ≠ 0)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : IsLocated (metricCompl (axisCone ζ₀ u θ)) := by
  refine IsLocated.of_nonempty ⟨ζ₀ + u, (mem_metricCompl_axisCone_iff hθ).mpr ?_⟩
  have hu_sq : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [add_sub_cancel_left, hu_sq, Complex.ofReal_im, Complex.ofReal_re, abs_zero, zero_mul,
    abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hu))]
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu)) (sin_cos_pos hθ).1

/-- `interior (axisCone ζ₀ u θ)` lies in `posHalfPlane ζ₀ u ∪ negHalfPlane ζ₀ u`. -/
theorem interior_axisCone_subset_halfPlanes {ζ₀ u : ℂ} {θ : ℝ} (hu : u ≠ 0)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    interior (axisCone ζ₀ u θ) ⊆ posHalfPlane ζ₀ u ∪ negHalfPlane ζ₀ u := by
  intro z hz
  have hlt := (mem_interior_axisCone_iff hu hθ).mp hz
  rw [posHalfPlane_union_negHalfPlane hu, mem_compl_iff, mem_lineThrough_iff_im_mul_star_eq_zero hu]
  intro h0; rw [h0, abs_zero, zero_mul] at hlt
  exact not_lt_of_ge (mul_nonneg (abs_nonneg _) (sin_cos_pos hθ).1.le) hlt

private lemma axisCone_neg (ζ₀ u : ℂ) (θ : ℝ) : axisCone ζ₀ (-u) θ = axisCone ζ₀ u θ := by
  ext z; rw [axisCone_def, axisCone_def, mem_closedConePos_iff, mem_closedConePos_iff,
    axisCone_prod_im, axisCone_prod_im, star_neg, mul_neg, Complex.neg_re, Complex.neg_im]; ring_nf

private lemma negHalfPlane_eq_posHalfPlane_neg (ζ₀ u : ℂ) :
    negHalfPlane ζ₀ u = posHalfPlane ζ₀ (-u) := by
  ext z; rw [mem_negHalfPlane_iff, mem_posHalfPlane_iff, star_neg, mul_neg, Complex.neg_im, neg_pos]

private lemma affine_comb_sub_mul_star (ζ₀ u w₁ w₂ : ℂ) {a b : ℝ} (hab : a + b = 1) :
    ((a • w₁ + b • w₂) - ζ₀) * star u =
      a • ((w₁ - ζ₀) * star u) + b • ((w₂ - ζ₀) * star u) := by
  have habC : (a : ℂ) + b = 1 := by exact_mod_cast hab
  simp only [Complex.real_smul]; linear_combination (ζ₀ * star u) * habC

private lemma halfPlane_affine_bounds (ζ₀ u w₁ w₂ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    |(((a • w₁ + b • w₂) - ζ₀) * star u).re| ≤
        a * |((w₁ - ζ₀) * star u).re| + b * |((w₂ - ζ₀) * star u).re| ∧
      (((a • w₁ + b • w₂) - ζ₀) * star u).im =
        a * ((w₁ - ζ₀) * star u).im + b * ((w₂ - ζ₀) * star u).im := by
  rw [affine_comb_sub_mul_star ζ₀ u w₁ w₂ hab, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_re, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  refine ⟨(abs_add_le _ _).trans_eq ?_, rfl⟩
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The positive half-cone `axisCone ζ₀ u θ ∩ posHalfPlane ζ₀ u` is convex over $\mathbb{R}$. -/
theorem convex_axisCone_inter_posHalfPlane (ζ₀ u : ℂ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    Convex ℝ (axisCone ζ₀ u θ ∩ posHalfPlane ζ₀ u) := by
  have hsin := (sin_cos_pos hθ).1
  rintro w₁ ⟨hw₁c, hw₁p⟩ w₂ ⟨hw₂c, hw₂p⟩ a b ha hb hab
  have hp := convex_posHalfPlane ζ₀ u hw₁p hw₂p ha hb hab
  refine ⟨(mem_axisCone_iff hθ).mpr ?_, hp⟩
  have h₁ := (mem_axisCone_iff hθ).mp hw₁c; have h₂ := (mem_axisCone_iff hθ).mp hw₂c
  rw [mem_posHalfPlane_iff] at hw₁p hw₂p hp
  rw [abs_of_pos hw₁p] at h₁; rw [abs_of_pos hw₂p] at h₂; rw [abs_of_pos hp]
  obtain ⟨htri, him⟩ := halfPlane_affine_bounds ζ₀ u w₁ w₂ ha hb hab
  rw [him]; nlinarith

/-- The negative half-cone `axisCone ζ₀ u θ ∩ negHalfPlane ζ₀ u` is convex over $\mathbb{R}$. -/
theorem convex_axisCone_inter_negHalfPlane (ζ₀ u : ℂ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    Convex ℝ (axisCone ζ₀ u θ ∩ negHalfPlane ζ₀ u) := by
  rw [← axisCone_neg, negHalfPlane_eq_posHalfPlane_neg]
  exact convex_axisCone_inter_posHalfPlane ζ₀ (-u) hθ

/-- The positive open half-cone `interior (axisCone ζ₀ u θ) ∩ posHalfPlane ζ₀ u` is convex. -/
theorem convex_interior_axisCone_inter_posHalfPlane (ζ₀ u : ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    Convex ℝ (interior (axisCone ζ₀ u θ) ∩ posHalfPlane ζ₀ u) := by
  by_cases hu : u = 0
  · subst hu; have : interior (axisCone ζ₀ 0 θ) ∩ posHalfPlane ζ₀ 0 = ∅ := by ext z; simp
    rw [this]; exact convex_empty
  have hsin := (sin_cos_pos hθ).1
  rintro w₁ ⟨hw₁c, hw₁p⟩ w₂ ⟨hw₂c, hw₂p⟩ a b ha hb hab
  have hp := convex_posHalfPlane ζ₀ u hw₁p hw₂p ha hb hab
  refine ⟨(mem_interior_axisCone_iff hu hθ).mpr ?_, hp⟩
  have h₁ := (mem_interior_axisCone_iff hu hθ).mp hw₁c
  have h₂ := (mem_interior_axisCone_iff hu hθ).mp hw₂c
  rw [mem_posHalfPlane_iff] at hw₁p hw₂p hp
  rw [abs_of_pos hw₁p] at h₁; rw [abs_of_pos hw₂p] at h₂; rw [abs_of_pos hp]
  obtain ⟨htri, him⟩ := halfPlane_affine_bounds ζ₀ u w₁ w₂ ha hb hab
  rw [him]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; nlinarith
  · nlinarith

/-- The negative open half-cone `interior (axisCone ζ₀ u θ) ∩ negHalfPlane ζ₀ u` is convex. -/
theorem convex_interior_axisCone_inter_negHalfPlane (ζ₀ u : ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    Convex ℝ (interior (axisCone ζ₀ u θ) ∩ negHalfPlane ζ₀ u) := by
  rw [← axisCone_neg, negHalfPlane_eq_posHalfPlane_neg]
  exact convex_interior_axisCone_inter_posHalfPlane ζ₀ (-u) hθ

private lemma acuteAngle_mul_exp_ofReal_I {u : ℂ} {θ : ℝ} (hu : u ≠ 0)
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    acuteAngle (u * Complex.exp ((θ : ℂ) * Complex.I)) u = |θ| := by
  rw [show acuteAngle (u * Complex.exp ((θ : ℂ) * Complex.I)) u =
      acuteAngle (Complex.exp ((θ : ℂ) * Complex.I)) 1 from by
    simpa only [mul_one] using acuteAngle_mul_left (u := Complex.exp ((θ : ℂ) * Complex.I))
      (v := 1) hu]
  apply Real.injOn_sin
    ⟨(neg_nonpos.mpr (by positivity)).trans (acuteAngle_nonneg _ _), acuteAngle_le_pi_div_two _ _⟩
    ⟨(neg_nonpos.mpr (by positivity)).trans (abs_nonneg θ), abs_le.mpr hθ⟩
  rw [sin_acuteAngle (Complex.exp_ne_zero _) one_ne_zero, star_one, mul_one,
    Complex.norm_exp_ofReal_mul_I, norm_one, mul_one, div_one, Complex.exp_mul_I]
  have him : (Complex.cos θ + Complex.sin θ * Complex.I).im = Real.sin θ := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  rw [him]
  rcases le_or_gt 0 θ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
      (by linarith [hθ.2, Real.pi_pos]))]
  · have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h.le)
      (by linarith [hθ.1, Real.pi_pos])
    rw [Real.sin_neg, neg_nonneg] at hpos
    rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos hpos]

/-- For $u \ne 0$ and $\theta \in (0, \pi/2)$, the two sides of `axisCone ζ₀ u θ` are distinct
lines intersecting uniquely at $\zeta_0$ and each making acute angle $\theta$ with
`lineThrough ζ₀ u`. -/
theorem axisCone_sides_properties (ζ₀ : ℂ) {u : ℂ} {θ : ℝ} (hu : u ≠ 0)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    let L₁ := lineThrough ζ₀ (u * Complex.exp (θ * Complex.I))
    let L₂ := lineThrough ζ₀ (u * Complex.exp (-θ * Complex.I))
    L₁ ≠ L₂ ∧ IntersectsUniquelyAt L₁ L₂ ζ₀ ∧
      acuteAngleOfLines L₁ (lineThrough ζ₀ u) = θ ∧
      acuteAngleOfLines L₂ (lineThrough ζ₀ u) = θ := by
  have hv₁ : u * Complex.exp (θ * Complex.I) ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
  have hv₂ : u * Complex.exp (-θ * Complex.I) ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
  have hint := (intersectsUniquelyAt_lineThrough_iff (ζ := ζ₀) hv₁ hv₂).mpr
    (axisCone_sides_im_ne_zero hu hθ)
  refine ⟨fun heq ↦ ?_, hint, ?_, ?_⟩
  · have hmem : ζ₀ + u * Complex.exp (θ * Complex.I) ∈ ({ζ₀} : Set ℂ) := by
      rw [← hint.inter_eq_singleton, ← heq, inter_self]; exact add_mem_lineThrough _ _
    simp [hv₁] at hmem
  · rw [acuteAngleOfLines_lineThrough hv₁ hu,
      acuteAngle_mul_exp_ofReal_I hu ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩, abs_of_pos hθ.1]
  · rw [acuteAngleOfLines_lineThrough hv₂ hu, ← Complex.ofReal_neg,
      acuteAngle_mul_exp_ofReal_I hu ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩,
      abs_neg, abs_of_pos hθ.1]

/-- For $u \ne 0$, any planar line $L$ through $\zeta_0$ making acute angle $\theta$ with
`lineThrough ζ₀ u` equals one of the two bounding sides of `axisCone ζ₀ u θ`. -/
theorem eq_axisCone_side_of_acuteAngleOfLines_eq {L : Set ℂ} {ζ₀ u : ℂ} {θ : ℝ}
    (hL : IsLine L) (hζ₀ : ζ₀ ∈ L) (hu : u ≠ 0)
    (hang : acuteAngleOfLines L (lineThrough ζ₀ u) = θ) :
    L = lineThrough ζ₀ (u * Complex.exp (θ * Complex.I)) ∨
      L = lineThrough ζ₀ (u * Complex.exp (-θ * Complex.I)) := by
  obtain ⟨w, hw, rfl⟩ := hL.exists_mem_eq_lineThrough hζ₀
  rw [acuteAngleOfLines_lineThrough hw hu] at hang
  have hv₁ : u * Complex.exp (θ * Complex.I) ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
  have hv₂ : u * Complex.exp (-θ * Complex.I) ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
  have hprod_ne : ‖w‖ * ‖u‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hu)
  have hsq : ((w * star u).im * Real.cos θ) ^ 2 - ((w * star u).re * Real.sin θ) ^ 2 = 0 := by
    rw [← hang, sin_acuteAngle hw hu, cos_acuteAngle hw hu]
    field_simp [hprod_ne]; nlinarith [sq_abs (w * star u).im, sq_abs (w * star u).re]
  have hzero : (w * star (u * Complex.exp (θ * Complex.I))).im *
      (w * star (u * Complex.exp (-θ * Complex.I))).im = 0 := by
    have h := axisCone_prod_im ζ₀ u (ζ₀ + w) θ; rw [add_sub_cancel_left] at h; exact h.trans hsq
  have hline (v : ℂ) (hv : v ≠ 0) (h0 : (w * star v).im = 0) :
      lineThrough ζ₀ w = lineThrough ζ₀ v := by
    rcases mem_lineThrough_iff.mp ((mem_lineThrough_iff_im_mul_star_eq_zero hv).mpr
      (by simpa using h0) : ζ₀ + w ∈ lineThrough ζ₀ v) with ⟨t, ht⟩
    have hw_eq : w = t • v := add_left_cancel ht
    have ht_ne : t ≠ 0 := by rintro rfl; rw [zero_smul] at hw_eq; exact hw hw_eq
    rw [hw_eq, lineThrough_smul ζ₀ v ht_ne]
  exact (mul_eq_zero.mp hzero).imp (hline _ hv₁) (hline _ hv₂)

private lemma normal_re_im (u : ℂ) (t : ℝ) :
    ((t • (Complex.I * u)) * star u).re = 0 ∧
      ((t • (Complex.I * u)) * star u).im = t * ‖u‖ ^ 2 := by
  have hmul : (t • (Complex.I * u)) * star u = ((t * ‖u‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    have hu_sq : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    linear_combination (t : ℂ) * Complex.I * hu_sq
  rw [hmul]; constructor <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] <;> ring

/-- Every point $z \ne \zeta_0$ on `lineThrough ζ₀ (Complex.I * u)` lies in
`interior (axisCone ζ₀ u θ)` for $u \ne 0$, $\theta \in (0, \pi/2)$. -/
theorem mem_interior_axisCone_of_mem_normal {ζ₀ u z : ℂ} {θ : ℝ} (hu : u ≠ 0)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hz : z ∈ lineThrough ζ₀ (Complex.I * u)) (hne : z ≠ ζ₀) :
    z ∈ interior (axisCone ζ₀ u θ) := by
  rcases mem_lineThrough_iff.mp hz with ⟨t, rfl⟩
  have ht : t ≠ 0 := by rintro rfl; simp at hne
  rw [mem_interior_axisCone_iff hu hθ, add_sub_cancel_left, (normal_re_im u t).1,
    (normal_re_im u t).2, abs_zero, zero_mul, abs_mul,
    abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hu))]
  exact mul_pos (mul_pos (abs_pos.mpr ht) (sq_pos_of_pos (norm_pos_iff.mpr hu))) (sin_cos_pos hθ).2

/-- Exact distance from any point $z$ on `lineThrough ζ₀ (Complex.I * u)` to
`metricCompl (axisCone ζ₀ u θ)`. -/
theorem infDist_metricCompl_axisCone_of_mem_normal {ζ₀ u z : ℂ} {θ : ℝ} (hu : u ≠ 0)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hz : z ∈ lineThrough ζ₀ (Complex.I * u)) :
    Metric.infDist z (metricCompl (axisCone ζ₀ u θ)) = ‖z - ζ₀‖ * Real.cos θ := by
  have hcos := (sin_cos_pos hθ).2; have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rcases mem_lineThrough_iff.mp hz with ⟨t, rfl⟩
  have hz_re : (((ζ₀ + t • (Complex.I * u)) - ζ₀) * star u).re = 0 := by
    rw [add_sub_cancel_left]; exact (normal_re_im u t).1
  have hz_im : (((ζ₀ + t • (Complex.I * u)) - ζ₀) * star u).im = t * ‖u‖ ^ 2 := by
    rw [add_sub_cancel_left]; exact (normal_re_im u t).2
  have hnorm_z : ‖(ζ₀ + t • (Complex.I * u)) - ζ₀‖ = |t| * ‖u‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
  apply le_antisymm
  · let v₁ := u * Complex.exp (θ * Complex.I)
    have hv₁ : v₁ ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
    have him := axisCone_sides_im_ne_zero hu hθ
    rw [← Metric.infDist_closure, axisCone_def,
      ← interior_closedConeNeg_eq_metricCompl_closedConePos him, closure_interior_closedConeNeg him]
    have hp_mem : lineProj ζ₀ v₁ (ζ₀ + t • (Complex.I * u)) ∈
        closedConeNeg ζ₀ v₁ (u * Complex.exp (-θ * Complex.I)) := by
      rw [mem_closedConeNeg_iff,
        (mem_lineThrough_iff_im_mul_star_eq_zero hv₁).mp (lineProj_mem_lineThrough _ _ _), zero_mul]
    calc
      Metric.infDist _ _ ≤ dist _ (lineProj ζ₀ v₁ (ζ₀ + t • (Complex.I * u))) :=
        Metric.infDist_le_dist_of_mem hp_mem
      _ = |(((ζ₀ + t • (Complex.I * u)) - ζ₀) * star v₁).im| / ‖v₁‖ := by
        rw [dist_eq_norm, norm_sub_lineProj hv₁]
      _ = |t * ‖u‖ ^ 2 * Real.cos θ| / ‖u‖ := by
        rw [axisCone_im_left, hz_im, hz_re, zero_mul, sub_zero, norm_mul,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      _ = ‖(ζ₀ + t • (Complex.I * u)) - ζ₀‖ * Real.cos θ := by
        rw [hnorm_z, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hu_pos), abs_of_pos hcos]
        field_simp [hu_pos.ne']
  · rw [Metric.le_infDist (isLocated_metricCompl_axisCone hu hθ).nonempty]
    intro w hw
    have hw_ineq := (mem_metricCompl_axisCone_iff hθ).mp hw
    set a := ((w - ζ₀) * star u).re; set b := ((w - ζ₀) * star u).im; set y₀ := t * ‖u‖ ^ 2
    have hzw_norm_sq : ‖((ζ₀ + t • (Complex.I * u)) - w) * star u‖ ^ 2 = a ^ 2 + (y₀ - b) ^ 2 := by
      have hzw : ((ζ₀ + t • (Complex.I * u)) - w) * star u =
          (((ζ₀ + t • (Complex.I * u)) - ζ₀) * star u) - ((w - ζ₀) * star u) := by ring
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hzw, Complex.sub_re,
        Complex.sub_im, hz_re, hz_im]; ring
    have htri : |y₀| ≤ |y₀ - b| + |b| := by simpa [sub_add_cancel] using abs_add_le (y₀ - b) b
    have hcs : (|y₀ - b| * Real.cos θ + |a| * Real.sin θ) ^ 2 ≤
        ‖((ζ₀ + t • (Complex.I * u)) - w) * star u‖ ^ 2 := by
      rw [hzw_norm_sq]
      nlinarith only [sq_nonneg (|y₀ - b| * Real.sin θ - |a| * Real.cos θ),
        Real.sin_sq_add_cos_sq θ, sq_abs (y₀ - b), sq_abs a]
    have hbound : |y₀| * Real.cos θ ≤ ‖((ζ₀ + t • (Complex.I * u)) - w) * star u‖ :=
      (by nlinarith only [htri, hw_ineq, hcos] :
        |y₀| * Real.cos θ ≤ |y₀ - b| * Real.cos θ + |a| * Real.sin θ).trans
        (le_of_sq_le_sq hcs (norm_nonneg _))
    rw [norm_mul, norm_star] at hbound; rw [dist_eq_norm, hnorm_z]
    have hy₀ : |y₀| = |t| * ‖u‖ * ‖u‖ := by
      dsimp only [y₀]; rw [abs_mul, abs_of_pos (sq_pos_of_pos hu_pos), sq, mul_assoc]
    rw [hy₀] at hbound; nlinarith only [hbound, hu_pos]

/-- Lower bound form of `infDist_metricCompl_axisCone_of_mem_normal`. -/
theorem mul_cos_le_infDist_metricCompl_axisCone_of_mem_normal {ζ₀ u z : ℂ} {θ : ℝ} (hu : u ≠ 0)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hz : z ∈ lineThrough ζ₀ (Complex.I * u)) :
    ‖z - ζ₀‖ * Real.cos θ ≤ Metric.infDist z (metricCompl (axisCone ζ₀ u θ)) :=
  (infDist_metricCompl_axisCone_of_mem_normal hu hθ hz).ge

/-! ### 3. Local parameter localization on a Jordan curve (`\label{feb01l1}`) -/

/-- **Lemma `\label{feb01l1}`**: for a parameterized Jordan curve $\gamma : [a, b] \to \mathbb{C}$,
$t_0 \in (a, b)$, and $0 < r < \min(t_0 - a, b - t_0)$, there exists $\alpha \in (0, r)$ such that
$t \in [a, b]$ and $\lVert \gamma(t) - \gamma(t_0) \rVert \le \alpha$ imply
$t \in [t_0 - r, t_0 + r]$. -/
theorem IsParamJordanCurve.exists_mem_Ioo_norm_sub_le_imp_mem_Icc {γ : ℝ → ℂ} {a b t₀ r : ℝ}
    (hγ : IsParamJordanCurve γ a b) (ht₀ : t₀ ∈ Ioo a b) (hr0 : 0 < r)
    (hr_lt : r < min (t₀ - a) (b - t₀)) :
    ∃ α ∈ Ioo 0 r, ∀ t ∈ Icc a b, ‖γ t - γ t₀‖ ≤ α → t ∈ Icc (t₀ - r) (t₀ + r) := by
  have hlo : a < t₀ - r := by linarith [lt_min_iff.mp hr_lt]
  have hhi : t₀ + r < b := by linarith [lt_min_iff.mp hr_lt]
  let K : Set ℝ := Icc a (t₀ - r) ∪ Icc (t₀ + r) b
  have hK_sub : K ⊆ Icc a b :=
    union_subset (Icc_subset_Icc_right (by linarith)) (Icc_subset_Icc_left (by linarith))
  obtain ⟨t₁, ht₁K, hmin⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMinOn
    ⟨a, Or.inl (left_mem_Icc.mpr hlo.le)⟩
    (continuous_norm.comp_continuousOn ((hγ.isParamPath.continuousOn.mono hK_sub).sub
      continuousOn_const))
  have ht₁_ne : t₁ ≠ t₀ := by rcases ht₁K with h | h <;> linarith [h.1, h.2]
  have hm_pos : 0 < ‖γ t₁ - γ t₀‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr ((satisfiesJ1_iff.mp hγ.satisfiesJ1) t₁ (hK_sub ht₁K) t₀ ht₀ ht₁_ne))
  refine ⟨min (‖γ t₁ - γ t₀‖ / 2) (r / 2),
    ⟨lt_min (half_pos hm_pos) (half_pos hr0), (min_le_right _ _).trans_lt (half_lt_self hr0)⟩,
    fun t ht hnorm ↦ ?_⟩
  by_contra ht_not
  have htK : t ∈ K := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht_not
    exact ht_not.imp (fun h ↦ ⟨ht.1, h.le⟩) (fun h ↦ ⟨h.le, ht.2⟩)
  have hle : ‖γ t₁ - γ t₀‖ ≤ ‖γ t - γ t₀‖ := hmin htK
  linarith [min_le_left (‖γ t₁ - γ t₀‖ / 2) (r / 2)]

/-! ### 4. Mean-value acute-angle lemma for differentiable paths (`\label{may23l2}`) -/

/-- Exact Rolle-theorem strengthening of `\label{may23l2}`: if $\gamma$ is differentiable on
$[a, b]$ with $\gamma(a) \ne \gamma(b)$ and $\gamma'(t) \ne 0$ on $(a, b)$, then some
$t \in (a, b)$ has `acuteAngle (deriv γ t) (γ b - γ a) = 0`. -/
theorem IsDiffPath.exists_mem_Ioo_acuteAngle_deriv_eq_zero {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsDiffPath γ a b) (hne : γ a ≠ γ b) (hd : ∀ t ∈ Ioo a b, deriv γ t ≠ 0) :
    ∃ t ∈ Ioo a b, acuteAngle (deriv γ t) (γ b - γ a) = 0 := by
  obtain ⟨hab, hdiff⟩ := isDiffPath_iff.mp hγ
  obtain ⟨g, hg⟩ := isBishopDifferentiableOnCompact_iff.mp hdiff
  let v := γ b - γ a
  let φ : ℝ → ℝ := fun t ↦ ((γ t - γ a) * star v).im
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    Complex.continuous_im.comp_continuousOn
      ((hdiff.continuousOn.sub continuousOn_const).mul continuousOn_const)
  have hφ_eq : φ a = φ b := by
    change ((γ a - γ a) * star v).im = ((γ b - γ a) * star v).im
    rw [sub_self, zero_mul, Complex.zero_im, im_mul_star_self]
  have hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ ((deriv γ t * star v).im) t := fun t ht ↦ by
    have hdγ : HasDerivAt γ (deriv γ t) t := by
      rw [← hg.eq_deriv_of_mem_Ioo ht]
      exact (hg.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa only [φ, Function.comp_def, Complex.imCLM_apply] using
      HasFDerivAt.comp_hasDerivAt t Complex.imCLM.hasFDerivAt
        ((hdγ.sub_const (γ a)).mul_const (star v))
  obtain ⟨t, ht, ht0⟩ := exists_hasDerivAt_eq_zero hab hφ_cont hφ_eq hφ_deriv
  refine ⟨t, ht, le_antisymm ?_ (acuteAngle_nonneg _ _)⟩
  by_contra hpos; push Not at hpos
  exact (acuteAngle_pos_iff (hd t ht) (sub_ne_zero.mpr hne.symm)).mp hpos ht0

/-- **Lemma `\label{may23l2}`** (interior derivative bound). -/
theorem IsDiffPath.exists_mem_Ioo_acuteAngle_deriv_lt_of_Ioo {γ : ℝ → ℂ} {a b m ε : ℝ}
    (hγ : IsDiffPath γ a b) (hne : γ a ≠ γ b) (hm0 : 0 < m)
    (hm : ∀ t ∈ Ioo a b, m ≤ ‖deriv γ t‖) (hε : ε ∈ Ioo 0 (Real.pi / 2)) :
    ∃ t ∈ Ioo a b, acuteAngle (deriv γ t) (γ b - γ a) < ε := by
  obtain ⟨t, ht, hang⟩ := hγ.exists_mem_Ioo_acuteAngle_deriv_eq_zero hne fun s hs ↦
    norm_pos_iff.mp (hm0.trans_le (hm s hs))
  exact ⟨t, ht, hang.symm ▸ hε.1⟩

/-- **Lemma `\label{may23l2}`** (`derivWithin` bound on `[a, b]`). -/
theorem IsDiffPath.exists_mem_Ioo_acuteAngle_deriv_lt {γ : ℝ → ℂ} {a b m ε : ℝ}
    (hγ : IsDiffPath γ a b) (hne : γ a ≠ γ b) (hm0 : 0 < m)
    (hm : ∀ t ∈ Icc a b, m ≤ ‖derivWithin γ (Icc a b) t‖) (hε : ε ∈ Ioo 0 (Real.pi / 2)) :
    ∃ t ∈ Ioo a b, acuteAngle (deriv γ t) (γ b - γ a) < ε :=
  hγ.exists_mem_Ioo_acuteAngle_deriv_lt_of_Ioo hne hm0 (fun t ht ↦ by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]; exact hm t (Ioo_subset_Icc_self ht)) hε

/-- **Lemma `\label{may23l2}`** (`sInf` form on `[a, b]`). -/
theorem IsDiffPath.exists_mem_Ioo_acuteAngle_deriv_lt_of_sInf {γ : ℝ → ℂ} {a b ε : ℝ}
    (hγ : IsDiffPath γ a b) (hne : γ a ≠ γ b)
    (hm : 0 < sInf ((fun t ↦ ‖derivWithin γ (Icc a b) t‖) '' Icc a b))
    (hε : ε ∈ Ioo 0 (Real.pi / 2)) :
    ∃ t ∈ Ioo a b, acuteAngle (deriv γ t) (γ b - γ a) < ε :=
  hγ.exists_mem_Ioo_acuteAngle_deriv_lt hne hm
    (fun t ht ↦ csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩ (mem_image_of_mem _ ht))
    hε

/-! ### 5. Segment-neighborhood chord angle bound (`\label{feb12l1}`) -/

private lemma isCompact_segment_complex (z w : ℂ) : IsCompact (segment ℝ z w) := by
  rw [segment_eq_image_Icc]; exact isCompact_Icc.image_of_continuousOn (by fun_prop)

private lemma chord_coord_ineq {D d δ ε a₁ b₁ a₂ b₂ : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (hε : ε ∈ Ioo 0 (Real.pi / 2)) (h2δ : 2 * δ = d * Real.sin ε)
    (h1 : a₁ ^ 2 + b₁ ^ 2 ≤ δ ^ 2) (h2 : a₂ ^ 2 + b₂ ^ 2 ≤ δ ^ 2) :
    0 < D + a₂ - a₁ ∧
      (b₂ - b₁) ^ 2 ≤ Real.sin ε ^ 2 * ((D + a₂ - a₁) ^ 2 + (b₂ - b₁) ^ 2) := by
  obtain ⟨hsin, hcos⟩ := sin_cos_pos hε
  have hsin_lt : Real.sin ε < 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq ε, sq_pos_of_pos hcos]
  have hδ : 0 ≤ δ := by nlinarith only [h2δ, hd, hsin]
  have hcs (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ δ ^ 2) : b * Real.cos ε - a * Real.sin ε ≤ δ :=
    le_of_sq_le_sq (by nlinarith only [hab, sq_nonneg (b * Real.sin ε + a * Real.cos ε),
      Real.sin_sq_add_cos_sq ε]) hδ
  have ha₁ : a₁ ≤ δ := le_of_sq_le_sq (by nlinarith only [h1, sq_nonneg b₁]) hδ
  have ha₂ : -δ ≤ a₂ := by
    have : -a₂ ≤ δ := le_of_sq_le_sq (by nlinarith only [h2, sq_nonneg b₂]) hδ; linarith
  have hX : 0 < D + a₂ - a₁ := by nlinarith only [hd, hD, h2δ, hsin_lt, ha₁, ha₂]
  have hDsin : 2 * δ ≤ D * Real.sin ε := by rw [h2δ]; exact mul_le_mul_of_nonneg_right hD hsin.le
  have hc1 := hcs a₂ b₂ h2; have hc2 := hcs (-a₁) (-b₁) (by simpa only [neg_sq] using h1)
  have hc3 := hcs a₂ (-b₂) (by simpa only [neg_sq] using h2)
  have hc4 := hcs (-a₁) b₁ (by simpa only [neg_sq] using h1)
  have habs : |b₂ - b₁| * Real.cos ε ≤ (D + a₂ - a₁) * Real.sin ε := by
    rcases le_or_gt 0 (b₂ - b₁) with h | h
    · rw [abs_of_nonneg h]; linarith [hc1, hc2, hDsin]
    · rw [abs_of_neg h]; linarith [hc3, hc4, hDsin]
  have hsq : (|b₂ - b₁| * Real.cos ε) ^ 2 ≤ ((D + a₂ - a₁) * Real.sin ε) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hcos.le) habs 2
  rw [mul_pow, mul_pow, sq_abs] at hsq
  exact ⟨hX, by nlinarith only [hsq, Real.sin_sq_add_cos_sq ε]⟩

/-- **Lemma `\label{feb12l1}`**: if $\xi_1, \eta_1, \eta_2, \xi_2 \in N$ on a planar line $N$ with
$\eta_1 \ne \eta_2$, $\eta_1 \in (\xi_1, \eta_2)$, $\eta_2 \in (\eta_1, \xi_2)$,
$\varepsilon \in (0, \pi/2)$, and $w_1, w_2 \in \mathbb{C}$ lie within distance
$\frac{1}{2} \lVert \eta_1 - \eta_2 \rVert \sin \varepsilon$ of $[\xi_1, \eta_1]$ and
$[\xi_2, \eta_2]$, then $w_2 \ne w_1$ and $\mathrm{acuteAngleWithLine}(w_2 - w_1, N) \le
\varepsilon$. -/
theorem acuteAngleWithLine_sub_le_of_infDist_segment_le {N : Set ℂ} {ξ₁ η₁ η₂ ξ₂ w₁ w₂ : ℂ}
    {ε : ℝ} (hN : IsLine N) (hξ₁ : ξ₁ ∈ N) (hη₁ : η₁ ∈ N) (hη₂ : η₂ ∈ N) (hξ₂ : ξ₂ ∈ N)
    (hne : η₁ ≠ η₂) (h₁ : η₁ ∈ openSegment ℝ ξ₁ η₂) (h₂ : η₂ ∈ openSegment ℝ η₁ ξ₂)
    (hε : ε ∈ Ioo 0 (Real.pi / 2))
    (hw₁ : Metric.infDist w₁ (segment ℝ ξ₁ η₁) ≤ (1 / 2) * ‖η₁ - η₂‖ * Real.sin ε)
    (hw₂ : Metric.infDist w₂ (segment ℝ ξ₂ η₂) ≤ (1 / 2) * ‖η₁ - η₂‖ * Real.sin ε) :
    w₂ ≠ w₁ ∧ acuteAngleWithLine (w₂ - w₁) N ≤ ε := by
  have hd_pos : 0 < ‖η₂ - η₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let e : ℂ := (‖η₂ - η₁‖⁻¹ : ℝ) • (η₂ - η₁)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
  have he_ne : e ≠ 0 := norm_pos_iff.mp (by rw [he_norm]; exact one_pos)
  have hN_eq : N = lineThrough η₁ e := by
    obtain ⟨v, -, hNv⟩ := hN.exists_mem_eq_lineThrough hη₁
    rw [hNv] at hη₂ ⊢
    rcases mem_lineThrough_iff.mp hη₂ with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by rintro rfl; simp at hc; exact hne hc.symm
    have he_eq : e = (‖η₂ - η₁‖⁻¹ * c) • v := by
      rw [mul_smul, ← add_sub_cancel_left η₁ (c • v), ← hc]
    rw [he_eq, lineThrough_smul η₁ v (mul_ne_zero (inv_ne_zero hd_pos.ne') hc_ne)]
  have hη₂_coord : ((η₂ - η₁) * star e).re = ‖η₂ - η₁‖ := by
    have hmul : (η₂ - η₁) * star e = ((‖η₂ - η₁‖ : ℝ) : ℂ) := by
      dsimp only [e]
      rw [star_smul, star_trivial, mul_smul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.real_smul, ← Complex.ofReal_mul]
      congr 1; field_simp [hd_pos.ne']
    rw [hmul, Complex.ofReal_re]
  have haff_re (u v : ℂ) (t : ℝ) :
      ((((1 - t) • u + t • v) - η₁) * star e).re =
        (1 - t) * ((u - η₁) * star e).re + t * ((v - η₁) * star e).re := by
    rw [affine_comb_sub_mul_star η₁ e u v (by ring), Complex.add_re, Complex.smul_re,
      Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have hξ₁_re : ((ξ₁ - η₁) * star e).re < 0 := by
    rw [openSegment_eq_image_Ioo] at h₁; rcases h₁ with ⟨s, ⟨hs0, hs1⟩, hs⟩; dsimp only at hs
    have h0 : (((1 - s) • ξ₁ + s • η₂ - η₁) * star e).re = 0 := by rw [hs, sub_self, zero_mul]; rfl
    rw [haff_re, hη₂_coord] at h0; nlinarith only [h0, hs0, hs1, hd_pos]
  have hξ₂_re : ‖η₂ - η₁‖ < ((ξ₂ - η₁) * star e).re := by
    rw [openSegment_eq_image_Ioo] at h₂; rcases h₂ with ⟨t, ⟨ht0, ht1⟩, ht⟩; dsimp only at ht
    have h0 : (((1 - t) • η₁ + t • ξ₂ - η₁) * star e).re = ‖η₂ - η₁‖ := by rw [ht, hη₂_coord]
    rw [haff_re, sub_self, zero_mul, Complex.zero_re] at h0; nlinarith only [h0, ht0, ht1, hd_pos]
  obtain ⟨p₁, hp₁_seg, hp₁_dist⟩ :=
    (isCompact_segment_complex ξ₁ η₁).exists_infDist_eq_dist ⟨ξ₁, left_mem_segment ℝ ξ₁ η₁⟩ w₁
  obtain ⟨p₂, hp₂_seg, hp₂_dist⟩ :=
    (isCompact_segment_complex ξ₂ η₂).exists_infDist_eq_dist ⟨ξ₂, left_mem_segment ℝ ξ₂ η₂⟩ w₂
  have hp₁_im : ((p₁ - η₁) * star e).im = 0 :=
    (mem_lineThrough_iff_im_mul_star_eq_zero he_ne).mp
      (hN_eq ▸ hN.convex.segment_subset hξ₁ hη₁ hp₁_seg)
  have hp₂_im : ((p₂ - η₁) * star e).im = 0 :=
    (mem_lineThrough_iff_im_mul_star_eq_zero he_ne).mp
      (hN_eq ▸ hN.convex.segment_subset hξ₂ hη₂ hp₂_seg)
  have hp₁_re : ((p₁ - η₁) * star e).re ≤ 0 := by
    rw [segment_eq_image_Icc] at hp₁_seg; rcases hp₁_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rw [haff_re, sub_self, zero_mul, Complex.zero_re]; nlinarith only [hs0, hs1, hξ₁_re]
  have hp₂_re : ‖η₂ - η₁‖ ≤ ((p₂ - η₁) * star e).re := by
    rw [segment_eq_image_Icc] at hp₂_seg; rcases hp₂_seg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [haff_re, hη₂_coord]; nlinarith only [ht0, ht1, hξ₂_re]
  set δ := (1 / 2) * ‖η₁ - η₂‖ * Real.sin ε
  have hsq_of (w p : ℂ) (hle : dist w p ≤ δ) :
      ((w - p) * star e).re ^ 2 + ((w - p) * star e).im ^ 2 ≤ δ ^ 2 := by
    have h1 : ‖(w - p) * star e‖ ≤ δ := by
      rw [norm_mul, norm_star, he_norm, mul_one, ← dist_eq_norm]; exact hle
    rw [show ((w - p) * star e).re ^ 2 + ((w - p) * star e).im ^ 2 = ‖(w - p) * star e‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨hX_pos, hY_sq⟩ := chord_coord_ineq
    (D := ((p₂ - η₁) * star e).re - ((p₁ - η₁) * star e).re)
    hd_pos (by linarith) hε (by dsimp only [δ]; rw [norm_sub_rev]; ring)
    (hsq_of w₁ p₁ (hp₁_dist ▸ hw₁)) (hsq_of w₂ p₂ (hp₂_dist ▸ hw₂))
  have hdecomp : (w₂ - w₁) * star e = ((p₂ - η₁) * star e - (p₁ - η₁) * star e) +
      ((w₂ - p₂) * star e - (w₁ - p₁) * star e) := by ring
  have hX : ((w₂ - w₁) * star e).re = (((p₂ - η₁) * star e).re - ((p₁ - η₁) * star e).re) +
      ((w₂ - p₂) * star e).re - ((w₁ - p₁) * star e).re := by
    rw [hdecomp]; simp only [Complex.add_re, Complex.sub_re]; ring
  have hY : ((w₂ - w₁) * star e).im = ((w₂ - p₂) * star e).im - ((w₁ - p₁) * star e).im := by
    rw [hdecomp]; simp only [Complex.add_im, Complex.sub_im, hp₁_im, hp₂_im]; ring
  have hw_ne : w₂ ≠ w₁ := fun heq ↦ by
    have h0 : ((w₂ - w₁) * star e).re = 0 := by rw [heq, sub_self, zero_mul, Complex.zero_re]
    linarith
  refine ⟨hw_ne, ?_⟩
  rw [hN_eq, acuteAngleWithLine_lineThrough he_ne]
  have hnorm_sq : ‖w₂ - w₁‖ ^ 2 =
      ((w₂ - w₁) * star e).re ^ 2 + ((w₂ - w₁) * star e).im ^ 2 := by
    rw [show ‖w₂ - w₁‖ = ‖(w₂ - w₁) * star e‖ by rw [norm_mul, norm_star, he_norm, mul_one],
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsin_le : Real.sin (acuteAngle (w₂ - w₁) e) ≤ Real.sin ε := by
    rw [sin_acuteAngle (sub_ne_zero.mpr hw_ne) he_ne, he_norm, mul_one]
    have hw_pos : 0 < ‖w₂ - w₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne)
    rw [div_le_iff₀ hw_pos]
    refine le_of_sq_le_sq ?_ (mul_nonneg (sin_cos_pos hε).1.le hw_pos.le)
    rw [mul_pow, hnorm_sq, sq_abs, hX, hY]; exact hY_sq
  by_contra hgt; push Not at hgt
  have hstrict := Real.strictMonoOn_sin ⟨by linarith [hε.1, Real.pi_pos], hε.2.le⟩
    ⟨(neg_nonpos.mpr (by positivity)).trans (acuteAngle_nonneg _ _),
      acuteAngle_le_pi_div_two _ _⟩ hgt
  linarith

end Papers.arxiv_2502_09784

end

end
