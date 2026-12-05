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

public import Papers.arxiv_2502_09784.PlanarLines
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Unoriented Acute Angles between Vectors and Planar Lines

This module formalizes unoriented acute angles in `[0, π / 2]` between complex vectors and planar
lines in `ℂ`, together with trigonometric formulas, quarter-turn rotation identities, triangle
inequalities, and the angle criterion for unique line intersection from Section 4 of Douglas S.
Bridges, *On the Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`), proved in Lean with
standard Lean axioms on canonical `Mathlib` inner-product geometry carriers.

## Main declarations

- **Acute angle between vectors**: `acuteAngle`, `acuteAngle_comm`, `acuteAngle_self`,
  `acuteAngle_zero_left`, `acuteAngle_zero_right`, `acuteAngle_neg_left`, `acuteAngle_neg_right`,
  `acuteAngle_smul_left`, `acuteAngle_smul_right`, `acuteAngle_mul_left`, `acuteAngle_nonneg`,
  `acuteAngle_le_pi_div_two`, `sin_acuteAngle`, `cos_acuteAngle`, `acuteAngle_pos_iff`,
  `acuteAngle_mul_I_right`, `acuteAngle_triangle`.
- **Acute angle between a vector and a line**: `acuteAngleWithLine`,
  `acuteAngleWithLine_lineThrough`, `acuteAngleWithLine_nonneg`,
  `acuteAngleWithLine_le_pi_div_two`, `acuteAngleWithLine_neg`, `acuteAngleWithLine_smul`,
  `acuteAngleWithLine_triangle`.
- **Acute angle between two planar lines**: `acuteAngleOfLines`, `acuteAngleOfLines_lineThrough`,
  `acuteAngleOfLines_comm`, `acuteAngleOfLines_nonneg`, `acuteAngleOfLines_le_pi_div_two`, and
  `intersectsUniquelyAt_iff_pos_acuteAngleOfLines`.

## Source correspondence

- Section 4 (`main.tex`, lines 1689–1743): angle between lines and
  the unique-intersection angle criterion (`intersectsUniquelyAt_iff_pos_acuteAngleOfLines`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open scoped ComplexConjugate InnerProductSpace

/-! ### 1. Acute angle between vectors in `ℂ` -/

/-- The unoriented acute angle in $[0, \pi / 2]$ between two complex vectors
$u, v \in \mathbb{C}$, defined as $\min(\theta, \pi - \theta)$ where
$\theta = \mathrm{angle}\ u\ v$. -/
def acuteAngle (u v : ℂ) : ℝ :=
  min (InnerProductGeometry.angle u v) (Real.pi - InnerProductGeometry.angle u v)

theorem acuteAngle_def (u v : ℂ) :
    acuteAngle u v =
      min (InnerProductGeometry.angle u v) (Real.pi - InnerProductGeometry.angle u v) := by rfl

/-- Symmetry of `acuteAngle`. -/
theorem acuteAngle_comm (u v : ℂ) : acuteAngle u v = acuteAngle v u := by
  rw [acuteAngle_def, acuteAngle_def, InnerProductGeometry.angle_comm]

@[simp]
theorem acuteAngle_self {u : ℂ} (hu : u ≠ 0) : acuteAngle u u = 0 := by
  rw [acuteAngle_def, InnerProductGeometry.angle_self hu, sub_zero, min_eq_left Real.pi_nonneg]

@[simp]
theorem acuteAngle_zero_left (v : ℂ) : acuteAngle 0 v = Real.pi / 2 := by
  rw [acuteAngle_def, InnerProductGeometry.angle_zero_left, sub_half, min_self]

@[simp]
theorem acuteAngle_zero_right (u : ℂ) : acuteAngle u 0 = Real.pi / 2 := by
  rw [acuteAngle_def, InnerProductGeometry.angle_zero_right, sub_half, min_self]

@[simp]
theorem acuteAngle_neg_left (u v : ℂ) : acuteAngle (-u) v = acuteAngle u v := by
  rw [acuteAngle_def, acuteAngle_def, InnerProductGeometry.angle_neg_left, sub_sub_cancel,
    min_comm]

@[simp]
theorem acuteAngle_neg_right (u v : ℂ) : acuteAngle u (-v) = acuteAngle u v := by
  rw [acuteAngle_def, acuteAngle_def, InnerProductGeometry.angle_neg_right, sub_sub_cancel,
    min_comm]

/-- Scaling the first vector by a nonzero real scalar preserves `acuteAngle`. -/
theorem acuteAngle_smul_left {u v : ℂ} {c : ℝ} (hc : c ≠ 0) :
    acuteAngle (c • u) v = acuteAngle u v := by
  rcases hc.lt_or_gt with hc_neg | hc_pos
  · rw [acuteAngle_def, InnerProductGeometry.angle_smul_left_of_neg u v hc_neg, ← acuteAngle_def,
      acuteAngle_neg_left]
  · rw [acuteAngle_def, InnerProductGeometry.angle_smul_left_of_pos u v hc_pos, ← acuteAngle_def]

/-- Scaling the second vector by a nonzero real scalar preserves `acuteAngle`. -/
theorem acuteAngle_smul_right {u v : ℂ} {c : ℝ} (hc : c ≠ 0) :
    acuteAngle u (c • v) = acuteAngle u v := by
  rw [acuteAngle_comm, acuteAngle_smul_left hc, acuteAngle_comm]

/-- Multiplying both vectors by $w \ne 0$ preserves `acuteAngle`. -/
theorem acuteAngle_mul_left {w u v : ℂ} (hw : w ≠ 0) :
    acuteAngle (w * u) (w * v) = acuteAngle u v := by
  have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hangle : InnerProductGeometry.angle (w * u) (w * v) = InnerProductGeometry.angle u v := by
    rw [InnerProductGeometry.angle, InnerProductGeometry.angle]
    congr 1
    have hinner : ⟪w * u, w * v⟫_ℝ = ‖w‖ ^ 2 * ⟪u, v⟫_ℝ := by
      simp only [Complex.inner]
      have hmul : w * v * conj (w * u) = ((‖w‖ ^ 2 : ℝ) : ℂ) * (v * conj u) := by
        calc
          w * v * conj (w * u) = (w * conj w) * (v * conj u) := by rw [map_mul]; ring
          _ = ((‖w‖ ^ 2 : ℝ) : ℂ) * (v * conj u) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, Complex.re_ofReal_mul]
    have hnorm : ‖w * u‖ * ‖w * v‖ = ‖w‖ ^ 2 * (‖u‖ * ‖v‖) := by rw [norm_mul, norm_mul]; ring
    rw [hinner, hnorm, mul_div_mul_left _ _ hw_sq]
  rw [acuteAngle_def, acuteAngle_def, hangle]

/-- `acuteAngle u v` is nonnegative. -/
theorem acuteAngle_nonneg (u v : ℂ) : 0 ≤ acuteAngle u v := by
  rw [acuteAngle_def]
  exact le_min (InnerProductGeometry.angle_nonneg u v)
    (sub_nonneg.mpr (InnerProductGeometry.angle_le_pi u v))

/-- `acuteAngle u v` is at most $\pi / 2$. -/
theorem acuteAngle_le_pi_div_two (u v : ℂ) : acuteAngle u v ≤ Real.pi / 2 := by
  rw [acuteAngle_def]
  have h₁ := min_le_left (InnerProductGeometry.angle u v)
    (Real.pi - InnerProductGeometry.angle u v)
  have h₂ := min_le_right (InnerProductGeometry.angle u v)
    (Real.pi - InnerProductGeometry.angle u v)
  linarith

/-- For nonzero $u, v \in \mathbb{C}$,
$\sin(\mathrm{acuteAngle}\ u\ v) = \lvert \mathrm{Im}(u \overline{v}) \rvert /
(\lVert u \rVert \lVert v \rVert)$. -/
theorem sin_acuteAngle {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (acuteAngle u v) = |(u * star v).im| / (‖u‖ * ‖v‖) := by
  have hsin_eq : Real.sin (acuteAngle u v) = Real.sin (InnerProductGeometry.angle u v) := by
    rw [acuteAngle_def]
    rcases le_total (InnerProductGeometry.angle u v)
      (Real.pi - InnerProductGeometry.angle u v) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, Real.sin_pi_sub]
  rw [hsin_eq, InnerProductGeometry.sin_angle hu hv]
  congr 1
  have hrad : ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ = ((u * star v).im) ^ 2 := by
    simp only [Complex.inner, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hrad, Real.sqrt_sq_eq_abs]

/-- For nonzero $u, v \in \mathbb{C}$,
$\cos(\mathrm{acuteAngle}\ u\ v) = \lvert \mathrm{Re}(u \overline{v}) \rvert /
(\lVert u \rVert \lVert v \rVert)$. -/
theorem cos_acuteAngle {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.cos (acuteAngle u v) = |(u * star v).re| / (‖u‖ * ‖v‖) := by
  have hprod_ne : ‖u‖ * ‖v‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
  refine (eq_div_iff hprod_ne).mpr ?_
  have hre : ⟪u, v⟫_ℝ = (u * star v).re := by
    simp only [Complex.inner, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hcos_nonneg : 0 ≤ Real.cos (acuteAngle u v) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr (by positivity)).trans (acuteAngle_nonneg u v),
        acuteAngle_le_pi_div_two u v⟩
  have hprod_nonneg : 0 ≤ Real.cos (acuteAngle u v) * (‖u‖ * ‖v‖) :=
    mul_nonneg hcos_nonneg (by positivity)
  rw [acuteAngle_def] at hprod_nonneg ⊢
  rcases le_total (InnerProductGeometry.angle u v)
    (Real.pi - InnerProductGeometry.angle u v) with hle | hle
  · rw [min_eq_left hle] at hprod_nonneg ⊢
    rw [InnerProductGeometry.cos_angle_mul_norm_mul_norm, hre] at hprod_nonneg ⊢
    exact (abs_of_nonneg hprod_nonneg).symm
  · rw [min_eq_right hle] at hprod_nonneg ⊢
    rw [Real.cos_pi_sub, neg_mul, InnerProductGeometry.cos_angle_mul_norm_mul_norm, hre]
      at hprod_nonneg ⊢
    exact (abs_of_nonpos (by linarith)).symm

/-- For nonzero $u, v \in \mathbb{C}$, $0 < \mathrm{acuteAngle}\ u\ v$ iff
$\mathrm{Im}(u \overline{v}) \ne 0$. -/
theorem acuteAngle_pos_iff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < acuteAngle u v ↔ (u * star v).im ≠ 0 := by
  have hsin_pos_iff : 0 < acuteAngle u v ↔ 0 < Real.sin (acuteAngle u v) := by
    refine ⟨fun hpos ↦ Real.sin_pos_of_pos_of_lt_pi hpos
      (lt_of_le_of_lt (acuteAngle_le_pi_div_two u v) (by linarith [Real.pi_pos])), fun hsin ↦ ?_⟩
    by_contra hle
    push Not at hle
    rw [le_antisymm hle (acuteAngle_nonneg u v), Real.sin_zero] at hsin
    exact lt_irrefl 0 hsin
  rw [hsin_pos_iff, sin_acuteAngle hu hv,
    div_pos_iff_of_pos_right (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)), abs_pos]

/-- Rotating $v \ne 0$ by $\pi / 2$ sends `acuteAngle u v` ($u \ne 0$) to
$\pi / 2 - \mathrm{acuteAngle}\ u\ v$. -/
theorem acuteAngle_mul_I_right {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    acuteAngle u (Complex.I * v) = Real.pi / 2 - acuteAngle u v := by
  have hIv : Complex.I * v ≠ 0 := mul_ne_zero Complex.I_ne_zero hv
  apply Real.injOn_sin
  · exact ⟨(neg_nonpos.mpr (by positivity)).trans (acuteAngle_nonneg u (Complex.I * v)),
      acuteAngle_le_pi_div_two u (Complex.I * v)⟩
  · exact ⟨by linarith [acuteAngle_le_pi_div_two u v, Real.pi_pos],
      by linarith [acuteAngle_nonneg u v]⟩
  · rw [sin_acuteAngle hu hIv, Real.sin_pi_div_two_sub, cos_acuteAngle hu hv,
      norm_mul, Complex.norm_I, one_mul]
    congr 1
    have him : (u * star (Complex.I * v)).im = -(u * star v).re := by
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im]
      ring
    rw [him, abs_neg]

private lemma acuteAngle_triangle_unit (z₁ z₂ : ℂ) :
    acuteAngle z₁ z₂ ≤ acuteAngle z₁ 1 + acuteAngle 1 z₂ := by
  rw [acuteAngle_def z₁ z₂, acuteAngle_def z₁ 1, acuteAngle_def 1 z₂]
  rcases le_total (InnerProductGeometry.angle z₁ 1)
    (Real.pi - InnerProductGeometry.angle z₁ 1) with h₁ | h₁ <;>
    rcases le_total (InnerProductGeometry.angle 1 z₂)
      (Real.pi - InnerProductGeometry.angle 1 z₂) with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂]
    exact (min_le_left _ _).trans (InnerProductGeometry.angle_le_angle_add_angle z₁ 1 z₂)
  · rw [min_eq_left h₁, min_eq_right h₂]
    calc
      min (InnerProductGeometry.angle z₁ z₂) (Real.pi - InnerProductGeometry.angle z₁ z₂)
          ≤ Real.pi - InnerProductGeometry.angle z₁ z₂ := min_le_right _ _
      _ = InnerProductGeometry.angle z₁ (-z₂) := (InnerProductGeometry.angle_neg_right z₁ z₂).symm
      _ ≤ InnerProductGeometry.angle z₁ 1 + InnerProductGeometry.angle 1 (-z₂) :=
        InnerProductGeometry.angle_le_angle_add_angle z₁ 1 (-z₂)
      _ = InnerProductGeometry.angle z₁ 1 + (Real.pi - InnerProductGeometry.angle 1 z₂) := by
        rw [InnerProductGeometry.angle_neg_right]
  · rw [min_eq_right h₁, min_eq_left h₂]
    calc
      min (InnerProductGeometry.angle z₁ z₂) (Real.pi - InnerProductGeometry.angle z₁ z₂)
          ≤ Real.pi - InnerProductGeometry.angle z₁ z₂ := min_le_right _ _
      _ = InnerProductGeometry.angle (-z₁) z₂ := (InnerProductGeometry.angle_neg_left z₁ z₂).symm
      _ ≤ InnerProductGeometry.angle (-z₁) 1 + InnerProductGeometry.angle 1 z₂ :=
        InnerProductGeometry.angle_le_angle_add_angle (-z₁) 1 z₂
      _ = (Real.pi - InnerProductGeometry.angle z₁ 1) + InnerProductGeometry.angle 1 z₂ := by
        rw [InnerProductGeometry.angle_neg_left]
  · rw [min_eq_right h₁, min_eq_right h₂]
    calc
      min (InnerProductGeometry.angle z₁ z₂) (Real.pi - InnerProductGeometry.angle z₁ z₂)
          ≤ InnerProductGeometry.angle z₁ z₂ := min_le_left _ _
      _ ≤ InnerProductGeometry.angle z₁ (-1) + InnerProductGeometry.angle (-1) z₂ :=
        InnerProductGeometry.angle_le_angle_add_angle z₁ (-1) z₂
      _ = (Real.pi - InnerProductGeometry.angle z₁ 1) +
            (Real.pi - InnerProductGeometry.angle 1 z₂) := by
        rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left]

/-- Triangle inequality for `acuteAngle` through any nonzero intermediate vector $v \ne 0$. -/
theorem acuteAngle_triangle {u v w : ℂ} (hv : v ≠ 0) :
    acuteAngle u w ≤ acuteAngle u v + acuteAngle v w := by
  have hvinv : v⁻¹ ≠ 0 := inv_ne_zero hv
  rw [← acuteAngle_mul_left (u := u) (v := w) hvinv,
    ← acuteAngle_mul_left (u := u) (v := v) hvinv,
    ← acuteAngle_mul_left (u := v) (v := w) hvinv,
    inv_mul_cancel₀ hv]
  exact acuteAngle_triangle_unit (v⁻¹ * u) (v⁻¹ * w)

/-! ### 2. Acute angle between a vector and a planar line -/

/-- The unoriented acute angle in $[0, \pi / 2]$ between a complex vector $u \in \mathbb{C}$ and a
planar line $L \subseteq \mathbb{C}$ (taking value $0$ if $L$ is not a line). -/
def acuteAngleWithLine (u : ℂ) (L : Set ℂ) : ℝ := by
  classical
  exact if hL : IsLine L then acuteAngle u (isLine_iff.mp hL).choose_spec.choose else 0

theorem acuteAngleWithLine_def (u : ℂ) (L : Set ℂ) :
    acuteAngleWithLine u L =
      @dite ℝ (IsLine L) (Classical.propDecidable (IsLine L))
        (fun hL ↦ acuteAngle u (isLine_iff.mp hL).choose_spec.choose) (fun _ ↦ 0) := by rfl

@[simp]
theorem acuteAngleWithLine_lineThrough {u z₀ v : ℂ} (hv : v ≠ 0) :
    acuteAngleWithLine u (lineThrough z₀ v) = acuteAngle u v := by
  classical
  rw [acuteAngleWithLine_def]
  split_ifs with hL
  · obtain ⟨-, hL_eq⟩ := (isLine_iff.mp hL).choose_spec.choose_spec
    obtain ⟨c, hc, hvc⟩ := exists_smul_eq_of_lineThrough_eq hv hL_eq
    exact (acuteAngle_smul_right hc).symm.trans (congr_arg (acuteAngle u) hvc.symm)
  · exact absurd (isLine_lineThrough hv) hL

/-- `acuteAngleWithLine u L` is nonnegative. -/
theorem acuteAngleWithLine_nonneg (u : ℂ) (L : Set ℂ) : 0 ≤ acuteAngleWithLine u L := by
  classical
  rw [acuteAngleWithLine_def]
  split_ifs with hL
  · exact acuteAngle_nonneg u _
  · exact le_rfl

/-- `acuteAngleWithLine u L` is at most $\pi / 2$. -/
theorem acuteAngleWithLine_le_pi_div_two (u : ℂ) (L : Set ℂ) :
    acuteAngleWithLine u L ≤ Real.pi / 2 := by
  classical
  rw [acuteAngleWithLine_def]
  split_ifs with hL
  · exact acuteAngle_le_pi_div_two u _
  · positivity

@[simp]
theorem acuteAngleWithLine_neg (u : ℂ) (L : Set ℂ) :
    acuteAngleWithLine (-u) L = acuteAngleWithLine u L := by
  classical
  rw [acuteAngleWithLine_def, acuteAngleWithLine_def]
  split_ifs with hL
  · exact acuteAngle_neg_left u _
  · rfl

/-- Scaling $u$ by a nonzero real scalar preserves `acuteAngleWithLine u L`. -/
theorem acuteAngleWithLine_smul {u : ℂ} {c : ℝ} (hc : c ≠ 0) (L : Set ℂ) :
    acuteAngleWithLine (c • u) L = acuteAngleWithLine u L := by
  classical
  rw [acuteAngleWithLine_def, acuteAngleWithLine_def]
  split_ifs with hL
  · exact acuteAngle_smul_left hc
  · rfl

/-- Triangle inequality for `acuteAngleWithLine` through $v \ne 0$ and a planar line $L$. -/
theorem acuteAngleWithLine_triangle {u v : ℂ} {L : Set ℂ} (hv : v ≠ 0) (hL : IsLine L) :
    acuteAngleWithLine u L ≤ acuteAngle u v + acuteAngleWithLine v L := by
  rcases isLine_iff.mp hL with ⟨z₀, w, hw, rfl⟩
  rw [acuteAngleWithLine_lineThrough hw, acuteAngleWithLine_lineThrough hw]
  exact acuteAngle_triangle hv

/-! ### 3. Acute angle between two planar lines -/

/-- The unoriented acute angle in $[0, \pi / 2]$ between two planar lines $L_1, L_2 \subseteq
\mathbb{C}$ (taking value $0$ if either set is not a line). -/
def acuteAngleOfLines (L₁ L₂ : Set ℂ) : ℝ := by
  classical
  exact if h₁ : IsLine L₁ then
    acuteAngleWithLine (isLine_iff.mp h₁).choose_spec.choose L₂
  else 0

theorem acuteAngleOfLines_def (L₁ L₂ : Set ℂ) :
    acuteAngleOfLines L₁ L₂ =
      @dite ℝ (IsLine L₁) (Classical.propDecidable (IsLine L₁))
        (fun h₁ ↦ acuteAngleWithLine (isLine_iff.mp h₁).choose_spec.choose L₂)
        (fun _ ↦ 0) := by rfl

@[simp]
theorem acuteAngleOfLines_lineThrough {z₁ v₁ z₂ v₂ : ℂ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    acuteAngleOfLines (lineThrough z₁ v₁) (lineThrough z₂ v₂) = acuteAngle v₁ v₂ := by
  classical
  rw [acuteAngleOfLines_def]
  split_ifs with h₁
  · rw [acuteAngleWithLine_lineThrough hv₂]
    obtain ⟨-, hL₁_eq⟩ := (isLine_iff.mp h₁).choose_spec.choose_spec
    obtain ⟨c, hc, hvc⟩ := exists_smul_eq_of_lineThrough_eq hv₁ hL₁_eq
    exact (acuteAngle_smul_left hc).symm.trans (congr_arg (acuteAngle · v₂) hvc.symm)
  · exact absurd (isLine_lineThrough hv₁) h₁

/-- Symmetry of `acuteAngleOfLines`. -/
theorem acuteAngleOfLines_comm (L₁ L₂ : Set ℂ) :
    acuteAngleOfLines L₁ L₂ = acuteAngleOfLines L₂ L₁ := by
  classical
  by_cases h₁ : IsLine L₁ <;> by_cases h₂ : IsLine L₂
  · rcases isLine_iff.mp h₁ with ⟨z₁, v₁, hv₁, rfl⟩
    rcases isLine_iff.mp h₂ with ⟨z₂, v₂, hv₂, rfl⟩
    rw [acuteAngleOfLines_lineThrough hv₁ hv₂, acuteAngleOfLines_lineThrough hv₂ hv₁,
      acuteAngle_comm]
  all_goals
    rw [acuteAngleOfLines_def, acuteAngleOfLines_def]
    split_ifs; simp [acuteAngleWithLine_def, *]

/-- `acuteAngleOfLines L₁ L₂` is nonnegative. -/
theorem acuteAngleOfLines_nonneg (L₁ L₂ : Set ℂ) : 0 ≤ acuteAngleOfLines L₁ L₂ := by
  classical
  rw [acuteAngleOfLines_def]
  split_ifs with h₁
  · exact acuteAngleWithLine_nonneg _ L₂
  · exact le_rfl

/-- `acuteAngleOfLines L₁ L₂` is at most $\pi / 2$. -/
theorem acuteAngleOfLines_le_pi_div_two (L₁ L₂ : Set ℂ) :
    acuteAngleOfLines L₁ L₂ ≤ Real.pi / 2 := by
  classical
  rw [acuteAngleOfLines_def]
  split_ifs with h₁
  · exact acuteAngleWithLine_le_pi_div_two _ L₂
  · positivity

/-- Two planar lines $L_1, L_2$ passing through $\zeta \in L_1 \cap L_2$ intersect uniquely at
$\zeta$ if and only if `acuteAngleOfLines L₁ L₂` is strictly positive. -/
theorem intersectsUniquelyAt_iff_pos_acuteAngleOfLines {L₁ L₂ : Set ℂ}
    (h₁ : IsLine L₁) (h₂ : IsLine L₂) {ζ : ℂ} (hζ : ζ ∈ L₁ ∩ L₂) :
    IntersectsUniquelyAt L₁ L₂ ζ ↔ 0 < acuteAngleOfLines L₁ L₂ := by
  obtain ⟨v₁, hv₁, hL₁⟩ := h₁.exists_mem_eq_lineThrough hζ.1
  obtain ⟨v₂, hv₂, hL₂⟩ := h₂.exists_mem_eq_lineThrough hζ.2
  rw [hL₁, hL₂, intersectsUniquelyAt_lineThrough_iff hv₁ hv₂,
    acuteAngleOfLines_lineThrough hv₁ hv₂, acuteAngle_pos_iff hv₁ hv₂]

end Papers.arxiv_2502_09784

end

end
